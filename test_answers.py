"""Tests for answers.py, compare_results.py and the request handling of
replay_sparql.py. Run with: python3 -m unittest -v"""

import argparse
import contextlib
import http.client
import http.server
import io
import json
import os
import re
import sys
import threading
import tempfile
import time
import unittest
import urllib.request
from unittest import mock

import answers
import compare_results
import replay_sparql
import scope

X = answers.XSD
JSON = "application/sparql-results+json"


def lit(value, datatype=None, lang=None, kind="literal"):
    term = {"type": kind, "value": value}
    if datatype:
        term["datatype"] = datatype
    if lang:
        term["xml:lang"] = lang
    return term


def iri(value):
    return {"type": "uri", "value": value}


def bnode(label):
    return {"type": "bnode", "value": label}


def select(rows, variables=("x",)):
    return json.dumps({"head": {"vars": list(variables)}, "results": {"bindings": rows}}).encode()


def signature(rows, variables=("x",)):
    return answers.answer_signature("select", 200, JSON, select(rows, variables))


class ValueTerms(unittest.TestCase):
    def assert_same_value(self, first, second, strict_equal=False):
        a, b = answers.strict_term(first), answers.strict_term(second)
        self.assertEqual(answers.value_term(a), answers.value_term(b))
        (self.assertEqual if strict_equal else self.assertNotEqual)(a, b)

    def assert_different_value(self, first, second):
        self.assertNotEqual(answers.value_term(answers.strict_term(first)),
                            answers.value_term(answers.strict_term(second)))

    def test_integer_family_is_one_value(self):
        # what Virtuoso, Oxigraph and QLever return for the same stored 7
        self.assert_same_value(lit("7", X + "integer", kind="typed-literal"), lit("7", X + "int"))
        self.assert_same_value(lit("01", X + "integer"), lit("1", X + "int"))
        self.assert_same_value(lit("+5", X + "long"), lit("5", X + "nonNegativeInteger"))

    def test_numbers_compare_by_value_across_types(self):
        self.assert_same_value(lit("1.50", X + "decimal"), lit("1.5", X + "decimal"))
        self.assert_same_value(lit("1", X + "integer"), lit("1.0", X + "decimal"))
        self.assert_same_value(lit("1", X + "integer"), lit("1.0E0", X + "double"))
        self.assert_same_value(lit("-0.0", X + "double"), lit("0", X + "integer"))
        self.assert_same_value(lit("100", X + "integer"), lit("1E2", X + "double"))
        self.assert_different_value(lit("1", X + "integer"), lit("2", X + "integer"))
        self.assert_different_value(lit("1.5", X + "decimal"), lit("1.6", X + "decimal"))

    def test_float_is_compared_in_single_precision(self):
        # Virtuoso widens a stored 0.7 float to a double and prints all its digits
        self.assert_same_value(lit("0.69999998807907104492", X + "float"), lit("0.7", X + "float"))
        self.assert_same_value(lit("0.7", X + "float"), lit("0.7", X + "decimal"))  # QLever
        self.assert_different_value(lit("1.0000001", X + "float"), lit("1", X + "float"))
        term = answers.strict_term(lit("1e39", X + "float"))  # beyond single precision
        self.assertEqual(answers.value_term(term)[0], "literal")

    def test_computed_numbers_are_rounded(self):
        # the same AVG as printed by Virtuoso, Oxigraph and QLever
        self.assert_same_value(lit("27.666666666666667", X + "decimal"), lit("27.666666666666666666", X + "decimal"))
        self.assert_same_value(lit("27.666666666666667", X + "decimal"), lit("27.66666666667", X + "decimal"))
        self.assert_same_value(lit("1.666666666666667", X + "decimal"), lit("1.6666666666666667", X + "double"))
        self.assert_same_value(lit("0.1428571428571", X + "decimal"), lit("0.14285714285714285", X + "double"))
        self.assert_different_value(lit("27.6666", X + "decimal"), lit("27.6667", X + "decimal"))

    def test_integers_are_exact_at_any_size(self):
        self.assert_different_value(lit("1234567890123456789012345678901", X + "integer"),
                                    lit("1234567890123456789012345678902", X + "integer"))
        self.assert_different_value(lit("1234567890123456789012345678.9", X + "decimal"),
                                    lit("1234567890123456789012345679", X + "integer"))
        self.assert_same_value(lit("123456789012345678901234567890", X + "integer"),
                               lit("123456789012345678901234567890.0", X + "decimal"))

    def test_special_floats(self):
        self.assert_same_value(lit("NaN", X + "double"), lit("nan", X + "float"))
        self.assert_same_value(lit("INF", X + "double"), lit("+INF", X + "double"))
        self.assert_different_value(lit("INF", X + "double"), lit("-INF", X + "double"))

    def test_text_that_is_not_a_number_is_kept(self):
        term = answers.strict_term(lit("abc", X + "integer"))
        self.assertEqual(answers.value_term(term), ("literal", "abc", X + "integer", ""))

    def test_datetime_zone_and_fraction(self):
        self.assert_same_value(lit("2026-01-01T00:00:00+00:00", X + "dateTime"),
                               lit("2026-01-01T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T02:00:00+02:00", X + "dateTime"),
                               lit("2026-01-01T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2025-12-31T22:30:00-01:30", X + "dateTime"),
                               lit("2026-01-01T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T00:00:00.000Z", X + "dateTime"),
                               lit("2026-01-01T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T00:00:00.250Z", X + "dateTimeStamp"),
                               lit("2026-01-01T00:00:00.25Z", X + "dateTime"))
        self.assert_different_value(lit("2026-01-01T00:00:00.25Z", X + "dateTime"),
                                    lit("2026-01-01T00:00:00Z", X + "dateTime"))

    def test_datetime_without_zone_is_not_utc(self):
        self.assert_different_value(lit("2026-01-01T00:00:00", X + "dateTime"),
                                    lit("2026-01-01T00:00:00Z", X + "dateTime"))

    def test_end_of_day_is_the_next_midnight(self):
        # Oxigraph rewrites 24:00:00, Virtuoso returns it as written
        self.assert_same_value(lit("2026-01-01T24:00:00Z", X + "dateTime"), lit("2026-01-02T00:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-12-31T24:00:00+02:00", X + "dateTime"),
                               lit("2026-12-31T22:00:00Z", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T24:00:00", X + "dateTime"), lit("2026-01-02T00:00:00", X + "dateTime"))
        self.assert_same_value(lit("2026-01-01T24:00:00.000Z", X + "dateTime"),
                               lit("2026-01-02T00:00:00Z", X + "dateTime"))

    def test_datetime_out_of_range_is_kept(self):
        term = answers.strict_term(lit("0000-01-01T00:00:00Z", X + "dateTime"))
        self.assertEqual(answers.value_term(term)[0], "literal")
        term = answers.strict_term(lit("2026-01-01T25:00:00Z", X + "dateTime"))
        self.assertEqual(answers.value_term(term)[0], "literal")

    def test_date(self):
        self.assert_same_value(lit("2026-01-01+00:00", X + "date"), lit("2026-01-01Z", X + "date"))
        self.assert_different_value(lit("2026-01-01", X + "date"), lit("2026-01-01Z", X + "date"))

    def test_boolean(self):
        self.assert_same_value(lit("1", X + "boolean"), lit("true", X + "boolean"))
        self.assert_same_value(lit("0", X + "boolean"), lit("false", X + "boolean"))
        self.assert_different_value(lit("1", X + "boolean"), lit("false", X + "boolean"))

    def test_string_and_language(self):
        self.assert_same_value(lit("abc", X + "string"), lit("abc"))
        self.assert_same_value(lit("hallo", lang="NL"), lit("hallo", lang="nl"))
        self.assert_different_value(lit("hallo", lang="nl"), lit("hallo", lang="fr"))
        self.assert_different_value(lit("hallo", lang="nl"), lit("hallo"))
        self.assert_different_value(lit("1"), lit("1", X + "integer"))

    def test_json_dialect_is_not_a_difference(self):
        virtuoso = {"type": "typed-literal", "value": "7", "datatype": X + "integer"}
        self.assert_same_value(virtuoso, lit("7", X + "integer"), strict_equal=True)
        self.assert_same_value({"type": "literal", "value": "a", "lang": "nl"}, lit("a", lang="nl"),
                               strict_equal=True)
        self.assertEqual(answers.strict_term({"type": "literal", "value": 7}), ("literal", "7", "", ""))
        # Virtuoso writes blank nodes of graph answers as IRIs that start with "_:"
        self.assertEqual(answers.strict_term(iri("_:vb10006")), ("bnode", "_:vb10006"))

    def test_iris(self):
        self.assert_different_value(iri("http://ex/a"), lit("http://ex/a"))
        self.assert_different_value(iri("http://ex/a"), iri("http://ex/b"))


class Signatures(unittest.TestCase):
    def test_row_order_is_ignored(self):
        first = signature([{"x": iri("http://ex/a")}, {"x": iri("http://ex/b")}])
        second = signature([{"x": iri("http://ex/b")}, {"x": iri("http://ex/a")}])
        self.assertEqual(first, second)
        self.assertEqual(first["rows"], 2)
        self.assertEqual(first["answer"], "rows")

    def test_notation_changes_strict_hash_only(self):
        first = signature([{"x": lit("7", X + "integer", kind="typed-literal")}])
        second = signature([{"x": lit("7", X + "int")}])
        self.assertNotEqual(first["strict_hash"], second["strict_hash"])
        self.assertEqual(first["value_hash"], second["value_hash"])

    def test_duplicates_change_value_hash_but_not_set_hash(self):
        once = signature([{"x": iri("http://ex/a")}])
        twice = signature([{"x": iri("http://ex/a")}, {"x": iri("http://ex/a")}])
        self.assertNotEqual(once["value_hash"], twice["value_hash"])
        self.assertEqual(once["set_hash"], twice["set_hash"])
        self.assertEqual((twice["rows"], twice["distinct_rows"]), (2, 1))

    def test_empty_answers_are_equal(self):
        self.assertEqual(signature([]), signature([]))
        self.assertEqual(signature([])["rows"], 0)
        self.assertNotEqual(signature([])["value_hash"], signature([{"x": lit("")}])["value_hash"])

    def test_unbound_variables(self):
        first = signature([{"x": iri("http://ex/a")}], ("x", "y"))
        second = signature([{"x": iri("http://ex/a"), "y": lit("1")}], ("x", "y"))
        self.assertNotEqual(first["value_hash"], second["value_hash"])

    def test_blank_nodes(self):
        two = signature([{"x": bnode("b1")}, {"x": bnode("b2")}])
        other_labels = signature([{"x": bnode("n7")}, {"x": bnode("n8")}])
        same_twice = signature([{"x": bnode("b1")}, {"x": bnode("b1")}])
        one = signature([{"x": bnode("x")}])
        self.assertEqual(two, other_labels)                        # labels do not matter across answers
        self.assertEqual((two["rows"], two["distinct_rows"]), (2, 2))  # ... but tell rows apart within one
        self.assertEqual((same_twice["rows"], same_twice["distinct_rows"]), (2, 1))
        self.assertNotEqual(two["set_hash"], one["set_hash"])
        self.assertEqual(same_twice["set_hash"], one["set_hash"])
        self.assertEqual(two["strict_hash"], same_twice["strict_hash"])  # by position only

    def test_ask(self):
        body = json.dumps({"head": {"link": []}, "boolean": True}).encode()
        self.assertEqual(answers.answer_signature("ask", 200, JSON, body), {"answer": "boolean", "boolean": True})

    def test_construct_as_json_rows_equals_ntriples(self):
        rows = [{"s": iri("http://ex/s"), "p": iri("http://ex/p"),
                 "o": {"type": "typed-literal", "value": "1", "datatype": X + "integer"}},
                {"s": iri("http://ex/s"), "p": iri("http://ex/label"), "o": {"type": "literal", "value": "é \"q\"", "lang": "nl"}},
                {"s": iri("http://ex/s"), "p": iri("http://ex/has"), "o": iri("_:vb10006")},
                {"s": iri("_:vb10006"), "p": iri("http://ex/label"), "o": lit("x")}]
        virtuoso = answers.answer_signature("construct", 200, JSON, select(rows, ("s", "p", "o")))
        ntriples = ('<http://ex/s> <http://ex/label> "\\u00E9 \\"q\\""@NL .\r\n'
                    '<http://ex/s> <http://ex/p> "1"^^<%sint> .\r\n'
                    '<http://ex/s> <http://ex/has> _:b0 .\n'
                    '_:b0 <http://ex/label> "x" .\n' % X).encode()
        other = answers.answer_signature("construct", 200, "application/n-triples", ntriples)
        self.assertEqual(virtuoso["answer"], "triples")
        self.assertEqual(other["answer"], "triples")
        self.assertEqual(virtuoso["rows"], 4)
        self.assertEqual(virtuoso["value_hash"], other["value_hash"])
        self.assertNotEqual(virtuoso["strict_hash"], other["strict_hash"])

    def test_json_numbers_keep_their_digits(self):
        body = ('{"head": {"vars": ["x"]}, "results": {"bindings": [{"x": {"type": "typed-literal", '
                '"datatype": "%sdecimal", "value": 1.50}}]}}' % X).encode()
        self.assertEqual(answers.answer_signature("select", 200, JSON, body)["value_hash"],
                         signature([{"x": lit("1.5", X + "decimal")}])["value_hash"])

    def test_ntriples_terms(self):
        text = ('_:b0 <http://ex/p> _:b1 .\n'
                '# a comment\n\n'
                '<http://ex/s> <http://ex/p> "line\\nbreak \\\\ slash" .\n'
                '<http://ex/s> <http://ex/p> <http://ex/o> <http://ex/graph> .\n')
        rows = list(answers.triple_rows(text))
        self.assertEqual(len(rows), 3)
        self.assertEqual(rows[0], (("o", ("bnode", "b1")), ("p", ("iri", "http://ex/p")), ("s", ("bnode", "b0"))))
        self.assertEqual(rows[1][0], ("o", ("literal", "line\nbreak \\ slash", "", "")))
        self.assertEqual(rows[2][0], ("o", ("iri", "http://ex/o")))

    def test_ntriples_lines_end_at_line_feed_only(self):
        for separator in ("\u2028", "\u2029", "\x85", "\x0b", "\x0c", "\x1c"):
            body = ('<http://ex/s> <http://ex/p> "a%sb" .\n' % separator).encode()
            result = answers.answer_signature("construct", 200, "application/n-triples", body)
            self.assertEqual(result.get("rows"), 1, repr(separator))

    def test_body_that_is_not_an_answer(self):
        cut_off = b'{"head": {"vars": ["x"]}, "results": {"bindings": [{"x": {"type": "uri", "va'
        result = answers.answer_signature("select", 200, JSON, cut_off)
        self.assertIn("body_error", result)
        self.assertNotIn("rows", result)
        self.assertEqual(answers.error_class(200, None, result["body_error"]), "invalid-body")
        turtle = b"@prefix ex: <http://ex/> .\nex:s ex:p ex:o .\n"
        result = answers.answer_signature("construct", 200, "text/turtle", turtle)
        self.assertEqual(result["body_error"], "line 1 is not a plain triple")  # no data in the message
        self.assertIn("body_error", answers.answer_signature("select", 200, "text/html", b"<html>error</html>"))
        self.assertIn("body_error", answers.answer_signature("select", 200, "application/json", b'{"status": "ERROR"}'))
        self.assertIn("body_error", answers.answer_signature("select", 200, JSON, b"[1, 2]"))
        self.assertIn("body_error", answers.answer_signature("select", 200, JSON, b""))

    def test_timeout_reported_inside_the_body(self):
        qlever = (b'{"head": {"vars": ["x"]}, "results": {"bindings": [{"x": {"type": "uri", "value": "http://ex/a"}},\n'
                  b' !!!!>># An error has occurred while exporting. The error message was:\nOperation timed out.')
        result = answers.answer_signature("select", 200, JSON, qlever)
        self.assertIn(answers.TIMEOUT_IN_BODY, result["body_error"])
        self.assertEqual(answers.error_class(200, None, result["body_error"]), "timeout")
        self.assertNotIn("http://ex/a", result["body_error"])

    def test_large_answers_are_skipped(self):
        body = select([{"x": iri("http://ex/a")}])
        result = answers.answer_signature("select", 200, JSON, body, max_bytes=10)
        self.assertEqual(list(result), ["answer_skipped"])
        self.assertIn("rows", answers.answer_signature("select", 200, JSON, body, max_bytes=0))

    def test_failed_request_has_no_signature(self):
        self.assertEqual(answers.answer_signature("select", 400, "text/plain", b"syntax error"), {})
        self.assertEqual(answers.answer_signature("select", None, None, b""), {})

    def test_error_class(self):
        self.assertIsNone(answers.error_class(200, None))
        self.assertEqual(answers.error_class(200, None, "not json"), "invalid-body")
        self.assertEqual(answers.error_class(None, "timed out"), "timeout")
        self.assertEqual(answers.error_class(None, "Connection refused"), "connection")
        self.assertEqual(answers.error_class(None, "incomplete response: IncompleteRead(46 bytes read)"), "incomplete")
        self.assertEqual(answers.error_class(429, '{ "exception": "Operation timed out.", "query": "SELECT"'), "timeout")
        self.assertEqual(answers.error_class(400, "error at 1:23: expected ..."), "rejected")
        self.assertEqual(answers.error_class(403, "requires a valid access token"), "auth")
        self.assertEqual(answers.error_class(406, "accept header"), "not-acceptable")
        self.assertEqual(answers.error_class(500, "custom function is not supported"), "server-error")
        self.assertEqual(answers.error_class(500, "Virtuoso 42000 Error The estimated execution time 900 (sec) "
                                                  "exceeds the limit of 400 (sec). SPARQL query: select"), "timeout")

    def test_error_class_ignores_the_echoed_query(self):
        virtuoso = ("Virtuoso 37000 Error SP030: SPARQL compiler, line 3: syntax error at ')' "
                    "SPARQL query: SELECT ?job WHERE { ?job ext:timeout ?t . ?x ext:cancelled ?y FILTER(?t > ) }")
        qlever = ('{ "exception": "Invalid SPARQL query: mismatched input", "query": "SELECT ?job WHERE '
                  '{ ?job ext:timed out", "status": "ERROR" }')
        self.assertEqual(answers.error_class(400, virtuoso), "rejected")
        self.assertEqual(answers.error_class(400, qlever), "rejected")

    def test_result_cut(self):
        cut = answers.result_cut
        self.assertEqual(cut("SELECT ?s WHERE { ?s ?p ?o } LIMIT 10"), {"limit": 10, "offset": 0, "inner": False})
        self.assertEqual(cut("select ?s where { ?s ?p ?o } offset 5"), {"limit": None, "offset": 5, "inner": False})
        self.assertEqual(cut("SELECT ?s WHERE { ?s ?p ?o } GROUP BY ?s LIMIT 20 OFFSET 0"),
                         {"limit": 20, "offset": 0, "inner": False})
        self.assertIsNone(cut("SELECT ?s WHERE { ?s ?p ?o } ORDER BY ?s LIMIT 10"))
        self.assertIsNone(cut("SELECT ?s WHERE { ?s ?p ?o }"))
        self.assertIsNone(cut(None))
        self.assertIsNone(cut("DESCRIBE <http://ex/a>"))
        # an ORDER BY inside a subquery does not order the outer LIMIT
        self.assertEqual(cut("SELECT ?s ?l WHERE { { SELECT ?s WHERE { ?s a ?t } ORDER BY DESC(?s) } ?s ?p ?l } LIMIT 3"),
                         {"limit": 3, "offset": 0, "inner": False})
        # an unordered LIMIT inside a subquery, also under an outer ORDER BY
        self.assertEqual(cut("SELECT ?m WHERE { { SELECT ?m WHERE { ?m a ?t } LIMIT 30 } ?m ?p ?o } ORDER BY ?m"),
                         {"limit": None, "offset": 0, "inner": True})
        self.assertIsNone(cut("SELECT ?m WHERE { { SELECT ?m WHERE { ?m a ?t } ORDER BY ?m LIMIT 30 } ?m ?p ?o }"))
        # the words inside strings, IRIs and comments do not count
        self.assertIsNone(cut('SELECT ?s WHERE { ?s <http://ex/limit> "at most limit 5 } here" } # limit 3'))
        self.assertIsNone(cut("# limit 5\nSELECT ?s WHERE { ?s ?p '''limit 7 } offset 2''' }"))


class Verdicts(unittest.TestCase):
    def record(self, rows=None, sparql="SELECT ?x WHERE { ?s ?p ?x }", status=200, error=None, kind="select", **extra):
        record = {"seq": 1, "_id": "a", "kind": kind, "status": status, "error": error,
                  "sparql": sparql, "duration_ms": 1.0}
        answer = {}
        if rows is not None:
            answer = signature(rows)
        record.update(answer)
        record["error_class"] = answers.error_class(status, error, answer.get("body_error"))
        record.update(extra)
        return record

    def verdict(self, first, second, sparql="SELECT ?x WHERE { ?s ?p ?x }"):
        return compare_results.verdict(self.record(first, sparql=sparql), self.record(second, sparql=sparql))

    def test_reads(self):
        a, b = {"x": iri("http://ex/a")}, {"x": iri("http://ex/b")}
        self.assertEqual(self.verdict([a], [a]), compare_results.IDENTICAL)
        self.assertEqual(self.verdict([{"x": lit("7", X + "integer")}], [{"x": lit("7", X + "int")}]),
                         compare_results.NOTATION)
        self.assertEqual(self.verdict([a, a], [a]), compare_results.DUPLICATES)
        self.assertEqual(self.verdict([a], [b]), compare_results.DIFFERENT)
        self.assertEqual(self.verdict([a], []), compare_results.DIFFERENT)
        self.assertEqual(self.verdict([{"x": bnode("b1")}, {"x": bnode("b2")}], [{"x": bnode("x")}]),
                         compare_results.DIFFERENT)
        self.assertEqual(self.verdict([{"x": bnode("b1")}, {"x": bnode("b1")}], [{"x": bnode("x")}]),
                         compare_results.DUPLICATES)

    def test_limit_without_order(self):
        a, b = {"x": iri("http://ex/a")}, {"x": iri("http://ex/b")}
        cut_applied = "SELECT ?x WHERE { ?s ?p ?x } LIMIT 1"
        self.assertEqual(self.verdict([a], [b], cut_applied), compare_results.UNORDERED)
        self.assertEqual(self.verdict([a], [], cut_applied), compare_results.DIFFERENT)
        # fewer rows than the LIMIT came back: the whole result, so the difference is real
        self.assertEqual(self.verdict([a], [b], "SELECT ?x WHERE { ?s ?p ?x } LIMIT 100"), compare_results.DIFFERENT)
        self.assertEqual(self.verdict([a], [b], "SELECT ?x WHERE { ?s ?p ?x } GROUP BY ?x LIMIT 20 OFFSET 0"),
                         compare_results.DIFFERENT)
        self.assertEqual(self.verdict([a], [b], "SELECT ?x WHERE { ?s ?p ?x } LIMIT 20 OFFSET 20"),
                         compare_results.UNORDERED)
        # a cut inside a subquery: the outer row count says nothing
        inner = "SELECT ?x WHERE { { SELECT ?x WHERE { ?x a ?t } LIMIT 30 } ?x ?p ?o }"
        self.assertEqual(self.verdict([a], [b], inner), compare_results.UNORDERED)
        self.assertEqual(self.verdict([a, b], [b], inner), compare_results.UNORDERED)
        self.assertEqual(self.verdict([a], [a], inner), compare_results.IDENTICAL)
        self.assertEqual(self.verdict([a], [b], "SELECT ?x WHERE { ?s ?p ?x } ORDER BY ?x LIMIT 1"),
                         compare_results.DIFFERENT)

    def test_failures(self):
        ok = self.record([{"x": iri("http://ex/a")}])
        bad = self.record(status=400, error="syntax error")
        self.assertEqual(compare_results.verdict(ok, bad), compare_results.FAILED_CANDIDATE)
        self.assertEqual(compare_results.verdict(bad, ok), compare_results.FAILED_BASELINE)
        self.assertEqual(compare_results.verdict(bad, bad), compare_results.FAILED_BOTH)
        broken = self.record(body_error="cut off", error_class="invalid-body")
        self.assertEqual(compare_results.verdict(ok, broken), compare_results.FAILED_CANDIDATE)

    def test_updates_and_unchecked(self):
        done = self.record(kind="update", sparql="INSERT DATA { }")
        refused = self.record(kind="update", status=403, error="no token")
        self.assertEqual(compare_results.verdict(done, done), compare_results.UPDATE_OK)
        self.assertEqual(compare_results.verdict(done, refused), compare_results.FAILED_CANDIDATE)
        old = {"seq": 1, "_id": "a", "kind": "select", "status": 200, "error": None, "sparql": "SELECT * WHERE {}"}
        self.assertEqual(compare_results.verdict(old, old), compare_results.NOT_CHECKED)
        skipped = self.record(answer_skipped="body of 9 bytes is above the limit of 1")
        self.assertEqual(compare_results.verdict(self.record([]), skipped), compare_results.NOT_CHECKED)

    def test_ask(self):
        yes = {"kind": "select", "status": 200, "error": None, "error_class": None, "answer": "boolean", "boolean": True}
        no = dict(yes, boolean=False)
        self.assertEqual(compare_results.verdict(yes, yes), compare_results.IDENTICAL)
        self.assertEqual(compare_results.verdict(yes, no), compare_results.DIFFERENT)


class StateDivergence(unittest.TestCase):
    def read(self, key, seq, count):
        record = {"seq": seq, "_id": key, "kind": "select", "status": 200, "error": None, "error_class": None,
                  "sparql": "SELECT (COUNT(*) AS ?c) WHERE { ?s ?p ?o }", "duration_ms": 1.0}
        record.update(signature([{"x": lit(str(count), X + "integer")}]))
        return record

    def update(self, key, seq, status=200):
        return {"seq": seq, "_id": key, "kind": "update", "status": status, "error": None if status == 200 else "refused",
                "error_class": None if status == 200 else "rejected", "sparql": "INSERT DATA { }", "duration_ms": 1.0}

    def files(self, baseline, candidate):
        return ({record["_id"]: record for record in baseline}, {record["_id"]: record for record in candidate})

    def test_update_failed_on_one_side(self):
        result = compare_results.compare(*self.files(
            [self.update("u", 1), self.read("r", 2, 101)],
            [self.update("u", 1, status=400), self.read("r", 2, 100)]))
        self.assertEqual(result["state_divergence"]["seq"], 1)
        self.assertEqual(result["state_divergence"]["cause"], compare_results.FAILED_CANDIDATE)
        self.assertEqual(result["different_after_divergence"], 1)
        self.assertEqual(result["reads"][compare_results.DIFFERENT], 1)
        self.assertIsNone(result["timing"])

    def test_update_only_in_baseline(self):
        result = compare_results.compare(*self.files(
            [self.update("es-1", 1), self.read("es-2", 2, 101), self.read("es-3", 3, 101)],
            [self.read("es-2", 1, 100), self.read("es-3", 2, 100), self.read("es-4", 3, 100)]))
        self.assertEqual(result["state_divergence"]["_id"], "es-1")
        self.assertIn("baseline only", result["state_divergence"]["cause"])
        self.assertEqual(result["different_after_divergence"], 2)

    def test_update_only_in_candidate(self):
        result = compare_results.compare(*self.files(
            [self.read("a", 1, 100), self.read("b", 2, 100)],
            [self.read("a", 1, 100), self.update("extra", 2), self.read("b", 3, 101)]))
        self.assertEqual(result["state_divergence"]["_id"], "extra")
        self.assertEqual(result["state_divergence"]["file"], "candidate")
        self.assertEqual(result["different_after_divergence"], 1)

    def test_unmatched_updates_that_change_nothing(self):
        # a failed extra update, and one after the last matched request
        result = compare_results.compare(*self.files(
            [self.update("failed", 1, status=400), self.read("a", 2, 100)],
            [self.read("a", 1, 100), self.update("late", 2)]))
        self.assertIsNone(result["state_divergence"])
        self.assertEqual(result["reads"][compare_results.IDENTICAL], 1)

    def test_same_id_with_another_query_is_refused(self):
        first, second = self.read("w-1", 1, 100), self.read("w-1", 1, 100)
        second["sparql"] = "ASK { ?s ?p ?o }"
        with self.assertRaises(SystemExit):
            compare_results.compare({"w-1": first}, {"w-1": second})

    def report(self, result, baseline_meta=None, candidate_meta=None):
        result["baseline_meta"], result["candidate_meta"] = baseline_meta, candidate_meta
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            compare_results.print_report(argparse.Namespace(baseline="a.jsonl", candidate="b.jsonl",
                                                             examples=0, preview=0), result)
        return output.getvalue()

    def test_two_files_without_updates(self):
        # the same reads before and after a run that writes: no update is in either file
        text = self.report(compare_results.compare(*self.files(
            [self.read("a", 1, 100), self.read("b", 2, 100)], [self.read("a", 1, 100), self.read("b", 2, 101)])))
        self.assertIn("State: neither file contains updates.", text)
        self.assertNotIn("missed write", text)
        text = self.report(compare_results.compare(*self.files(
            [self.update("u", 1), self.read("b", 2, 100)], [self.update("u", 1), self.read("b", 2, 101)])))
        self.assertIn("not explained by a missed write", text)
        # an update that only one file holds and that changed nothing: the files do contain updates
        for baseline, candidate in (([self.update("u", 1, status=400), self.read("b", 2, 100)], [self.read("b", 1, 101)]),
                                    ([self.read("b", 1, 100)], [self.read("b", 1, 101), self.update("late", 2)])):
            text = self.report(compare_results.compare(*self.files(baseline, candidate)))
            self.assertNotIn("neither file contains updates", text)
            self.assertIn("State: no update took effect on one store only before the reads compared here", text)

    def test_replay_without_answer_check_is_named(self):
        unchecked = {"seq": 1, "_id": "a", "kind": "select", "status": 200, "error": None, "error_class": None,
                     "sparql": "ASK { ?s ?p ?o }", "duration_ms": 1.0}
        result = compare_results.compare({"a": self.read("a", 1, 100)}, {"a": dict(unchecked, sparql=self.read("a", 1, 1)["sparql"])})
        self.assertEqual(result["reads"][compare_results.NOT_CHECKED], 1)
        self.assertIsNone(result["timing"])
        text = self.report(result, {"answer_check": True}, {"answer_check": False})
        self.assertIn("Note      : the candidate replay ran with --no-answer-check.", text)
        self.assertNotIn("Note      :", self.report(result, {"answer_check": True}, {}))

    def test_reads_with_another_scope_get_their_own_timing(self):
        def read(key, seq, milliseconds, **marks):
            return dict(self.read(key, seq, 100), duration_ms=milliseconds, **marks)
        baseline = [read("scoped-1", 1, 10.0), read("scoped-2", 2, 20.0), read("sudo", 3, 500.0),
                    read("refused", 4, 30.0, scope="unsupported: SELECT *", padded=True)]
        candidate = [read("scoped-1", 1, 40.0, padded=True), read("scoped-2", 2, 100.0, padded=True, scope="rewritten"),
                     read("sudo", 3, 500.0), read("refused", 4, 30.0, scope="unsupported: SELECT *", padded=True)]
        result = compare_results.compare(*self.files(baseline, candidate))
        self.assertEqual(result["timing"]["reads"], 4)
        self.assertEqual(result["timing_other_scope"]["reads"], 2)  # not the read without FROM, nor the one padded in both
        self.assertEqual(result["timing_other_scope"]["baseline"]["total_ms"], 30.0)
        self.assertEqual(result["timing_other_scope"]["candidate"]["total_ms"], 140.0)
        text = self.report(result, {"pad_scope": 0}, {"pad_scope": 100, "pad_graphs": "known.txt"})
        self.assertIn("scope padded with 100 graphs from known.txt", text)
        self.assertIn("Of those, the 2 reads whose scope was sent differently in the two replays:", text)
        # every timed read changed, or none did: one table says it all
        self.assertIsNone(compare_results.compare(*self.files(baseline[:2], candidate[:2]))["timing_other_scope"])
        self.assertIsNone(compare_results.compare(*self.files(baseline, baseline))["timing_other_scope"])

    def test_the_scope_is_compared_as_it_was_sent(self):
        scoped = "SELECT ?s FROM <http://g/1> WHERE { ?s ?p ?o }"

        def read(key, seq, sparql, **marks):
            return dict(self.read(key, seq, 100), sparql=sparql, **marks)

        def other_scope(baseline, candidate, baseline_meta, candidate_meta):
            result = compare_results.compare(*self.files(baseline, candidate), baseline_meta, candidate_meta)
            return result["timing_other_scope"] and result["timing_other_scope"]["reads"]
        sudo = read("sudo", 2, "SELECT ?s WHERE { ?s ?p ?o }")
        padded = [read("scoped", 1, scoped, padded=True), sudo]
        hundred = {"pad_scope": 100, "pad_graphs": None, "scope_encoding": "from"}
        # both replays padded the read, but not with the same graphs
        self.assertEqual(other_scope(padded, padded, dict(hundred, pad_scope=20), hundred), 1)
        self.assertEqual(other_scope(padded, padded, hundred, dict(hundred, pad_graphs="/data/known.txt")), 1)
        self.assertIsNone(other_scope(padded, padded, dict(hundred, pad_graphs="known.txt"),
                                      dict(hundred, pad_graphs="/data/known.txt")))
        self.assertIsNone(other_scope(padded, padded, hundred, dict(hundred)))
        # both rewrote it, in another encoding
        rewritten = [read("scoped", 1, scoped, scope="rewritten"), sudo]
        plain = {"pad_scope": 0, "pad_graphs": None}
        self.assertEqual(other_scope(rewritten, rewritten, dict(plain, scope_encoding="filter"),
                                     dict(plain, scope_encoding="union")), 1)
        self.assertIsNone(other_scope(rewritten, rewritten, dict(plain, scope_encoding="filter"),
                                      dict(plain, scope_encoding="filter")))
        self.assertEqual(other_scope([read("scoped", 1, scoped), sudo], rewritten, None, None), 1)  # files without a header


class Replay(unittest.TestCase):
    def test_query_form(self):
        prologue = "# comment\nBASE <http://ex/> PREFIX ex: <http://ex/> "
        self.assertEqual(replay_sparql.first_keyword(prologue + "CONSTRUCT { ?s ?p ?o } WHERE { ?s ?p ?o }"), "construct")
        self.assertEqual(replay_sparql.classify(prologue + "ask { ?s ?p ?o }"), "select")
        self.assertEqual(replay_sparql.classify("WITH <http://ex/g> DELETE { ?s ?p ?o } WHERE { ?s ?p ?o }"), "update")
        self.assertEqual(replay_sparql.classify("define sql:big-data-const 0 SELECT * WHERE {}"), "other")

    def test_report_keeps_failures_out_of_the_durations(self):
        def record(number, seconds, error_class=None):
            return {"_id": "r%d" % number, "event_start": None, "duration": seconds, "status": 200 if not error_class else 400,
                    "error": None if not error_class else "refused", "error_class": error_class,
                    "sparql": "SELECT * WHERE {}"}
        records = [record(1, 0.001), record(2, 0.002), record(3, 0.010),
                   record(4, 0.0005, "rejected"), record(5, 30.0, "timeout")]
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            replay_sparql.print_kind_report("SELECT", records, 40)
        lines = [line.strip() for line in output.getvalue().splitlines()]
        self.assertIn("total duration : 30013.5 ms", lines)
        self.assertIn("succeeded      : 3 in 13.0 ms", lines)
        self.assertIn("failed         : 2 in 30000.5 ms (rejected=1, timeout=1)", lines)
        self.assertIn("median       : 2.0 ms", lines)
        self.assertIn("p95          : 10.0 ms", lines)
        self.assertIn("max duration : 10.0 ms", lines)

    def test_percentiles_are_nearest_rank(self):
        ten = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
        self.assertEqual(answers.percentile(ten, 0.5), 5)  # an even number of values: the lower middle one
        self.assertEqual(answers.percentile([1, 2, 3, 4], 0.5), 2)
        self.assertEqual(answers.percentile([1, 2, 3], 0.5), 2)
        self.assertEqual(answers.percentile(ten, 0.95), 10)
        self.assertEqual(answers.percentile([7], 0.99), 7)
        sixty = list(range(1, 61))
        self.assertEqual(answers.percentile(sixty, 0.95), 57)
        self.assertEqual(answers.percentile(sixty, 0.99), 60)  # fewer than 100 values: the largest
        self.assertEqual(answers.percentile(list(range(1, 201)), 0.99), 198)

    def test_reports_use_the_nearest_rank(self):
        def record(number):
            return {"seq": number, "_id": "r%d" % number, "event_start": None, "duration": number / 1000, "status": 200,
                    "error": None, "error_class": None, "sparql": "ASK {}", "kind": "select"}

        def lines(records):
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                replay_sparql.print_kind_report("SELECT", records, 40)
            return [line.strip() for line in output.getvalue().splitlines()]
        four = [record(number) for number in (1, 2, 3, 4)]
        self.assertIn("median       : 2.0 ms", lines(four))
        self.assertIn("p99          : 60.0 ms", lines([record(number) for number in range(1, 61)]))
        self.assertEqual(replay_sparql.timeline(four, 1)[0]["read_median"], 0.002)
        self.assertEqual(compare_results.timing([(n, n) for n in (1, 2, 3, 4)])["baseline"]["median_ms"], 2)
        rows = compare_results.timeline_rows([(False, compare_results.IDENTICAL, n, n) for n in (1, 2, 3, 4)], 1)
        self.assertEqual(rows[0]["baseline_median_ms"], 2)

    def test_incomplete_response_is_a_failed_request(self):
        with mock.patch.object(urllib.request, "urlopen", side_effect=http.client.IncompleteRead(b"partial", 100)):
            duration, status, error, content_type, body = replay_sparql.replay_query(
                "http://store.invalid/sparql", "SELECT * WHERE {}", "select", 5)
        self.assertIsNone(status)
        self.assertEqual(body, b"")
        self.assertEqual(answers.error_class(status, error), "incomplete")

    def test_queries_file(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "list.jsonl")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(json.dumps({"_id": "a", "sparql": "ASK {}", "original_method": "POST"}) + "\n\n")
                handle.write(json.dumps({"sparql": "SELECT * WHERE {}"}) + "\n")
            records = replay_sparql.load_queries_file(path)
            self.assertEqual([record["_id"] for record in records], ["a", "line-3"])
            self.assertEqual(records[0]["method"], "POST")
            with open(path, "a", encoding="utf-8") as handle:
                handle.write(json.dumps({"_id": "a", "sparql": "ASK {}"}) + "\n")
            with self.assertRaises(SystemExit):
                replay_sparql.load_queries_file(path)


class FakeServices(http.server.BaseHTTPRequestHandler):
    """Elasticsearch as the tool uses it (index list, point in time, paged search)
    plus a SPARQL endpoint that answers every request with an empty result."""
    hits = []
    searches = []
    sparql_requests = 0
    sparql_bodies = []

    def log_message(self, *args):
        pass

    def reply(self, payload, content_type="application/json"):
        body = json.dumps(payload).encode()
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        self.reply([{"index": "http-log-2026.10.13", "creation.date": "1"},
                    {"index": "http-log-2026.10.14", "creation.date": "2"},
                    {"index": "stats-2026.10.14", "creation.date": "3"}])

    def do_DELETE(self):
        self.rfile.read(int(self.headers.get("Content-Length", 0)))
        self.reply({"succeeded": True})

    def do_POST(self):
        body = self.rfile.read(int(self.headers.get("Content-Length", 0)))
        if self.path.startswith("/sparql"):
            type(self).sparql_requests += 1
            type(self).sparql_bodies.append(urllib.parse.parse_qs(body.decode()))
            self.reply({"head": {"vars": ["x"]}, "results": {"bindings": []}}, JSON)
        elif "/_pit" in self.path:
            self.reply({"id": "pit-1"})
        else:
            request = json.loads(body)
            type(self).searches.append(request)
            start = request.get("search_after", [0])[0]
            page = type(self).hits[start:start + request["size"]]
            self.reply({"hits": {"hits": [dict(hit, sort=[start + number])
                                          for number, hit in enumerate(page, 1)]}})


def captured(number, method="POST", sparql=None, url_query=None):
    source = {"event": {"start": "2026-10-14T11:52:%02d.000Z" % number}, "http": {"request": {"method": method}}}
    if sparql is not None:
        source["http"]["request"]["sparql"] = sparql
    if url_query is not None:
        source["url"] = {"query": url_query}
    return {"_id": "es-%d" % number, "_source": source}


class FrozenWorkload(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        FakeServices.hits = [
            captured(1, "GET", ["SELECT * WHERE { ?s ?p ?o }"], "query=SELECT+%2A+WHERE+%7B+%3Fs+%3Fp+%3Fo+%7D"),
            captured(2, sparql="ASK { ?s ?p ?o }"),
            captured(3, sparql={"content": "INSERT DATA { }", "bytes": 15}),
            captured(4, url_query="update=DELETE%20DATA%20%7B%20%7D"),
            captured(5, "GET", url_query="query=SELECT%20%3Fs%20WHERE%20%7B%20%3Fs%20a%20%3Ft%20%7D"),
        ]
        cls.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), FakeServices)
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()
        cls.url = "http://127.0.0.1:%d" % cls.server.server_address[1]
        cls.folder = tempfile.TemporaryDirectory()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()
        cls.folder.cleanup()

    def run_tool(self, *arguments):
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", *arguments]), contextlib.redirect_stdout(output):
            replay_sparql.main()
        return output.getvalue()

    def lines(self, path):
        with open(path, encoding="utf-8") as handle:
            return [json.loads(line) for line in handle]

    def test_fetch_pages_through_the_capture(self):
        FakeServices.searches.clear()
        records = replay_sparql.fetch_queries(self.url, "http-log-2026.10.14", "virtuoso",
                                              "2026-10-14T12:00:00.000Z", 2, from_iso="2026-10-14T07:00:00.000Z")
        self.assertEqual([record["_id"] for record in records], ["es-1", "es-2", "es-3", "es-4", "es-5"])
        self.assertEqual([record["sparql"] for record in records],
                         ["SELECT * WHERE { ?s ?p ?o }", "ASK { ?s ?p ?o }", "INSERT DATA { }",
                          "DELETE DATA { }", "SELECT ?s WHERE { ?s a ?t }"])
        self.assertEqual(len(FakeServices.searches), 4)  # three pages and the empty one
        filters = FakeServices.searches[0]["query"]["bool"]["filter"]
        self.assertIn({"range": {"event.start": {"lte": "2026-10-14T12:00:00.000Z",
                                                 "gte": "2026-10-14T07:00:00.000Z"}}}, filters)
        self.assertIn({"term": {"fields.compose_service.keyword": "virtuoso"}}, filters)
        self.assertNotIn("search_after", FakeServices.searches[0])
        self.assertEqual(FakeServices.searches[1]["search_after"], [2])

    def test_export_then_replay_the_same_list(self):
        export = os.path.join(self.folder.name, "requests.jsonl")
        FakeServices.sparql_requests = 0
        output = self.run_tool("--es", self.url, "--from", "2026-10-14T07:00:00", "--until", "2026-10-14T12:00:00",
                               "--export-queries", export, "--target", "http://127.0.0.1:1/unreachable")
        self.assertEqual(FakeServices.sparql_requests, 0)  # nothing was replayed
        exported = self.lines(export)
        meta = exported[0]["_meta"]
        self.assertEqual(meta["source"], {"elasticsearch": self.url, "index": "http-log-*",
                                          "service": "virtuoso", "from": "2026-10-14T07:00:00.000Z",
                                          "until": "2026-10-14T12:00:00.000Z"})
        self.assertEqual(meta["requests"], 5)
        self.assertEqual(len(exported), 6)
        self.assertIn(meta["request_list"], output)

        first = os.path.join(self.folder.name, "first.jsonl")
        second = os.path.join(self.folder.name, "second.jsonl")
        self.run_tool("--queries-file", export, "--target", self.url + "/sparql", "--results-file", first,
                      "--label", "store A 1.0")
        self.run_tool("--queries-file", first, "--target", self.url + "/sparql", "--results-file", second)
        self.assertEqual(FakeServices.sparql_requests, 2 * (5 + 1))  # five requests and the availability probe
        records, first_meta = compare_results.load(first)
        _, second_meta = compare_results.load(second)
        self.assertEqual(list(records), ["es-1", "es-2", "es-3", "es-4", "es-5"])
        self.assertEqual([record["kind"] for record in records.values()],
                         ["select", "select", "update", "update", "select"])
        self.assertEqual(first_meta["label"], "store A 1.0")
        self.assertEqual(first_meta["target"], self.url + "/sparql")
        self.assertEqual(first_meta["request_list"], meta["request_list"])
        self.assertEqual(second_meta["request_list"], meta["request_list"])  # a results file is a request list too

    def test_until_bounds_a_relative_from(self):
        FakeServices.searches.clear()
        export = os.path.join(self.folder.name, "window.jsonl")
        self.run_tool("--es", self.url, "--index", "http-log-*", "--from", "5h", "--until", "2026-10-14T12:06:30",
                      "--limit", "2", "--export-queries", export)
        window = FakeServices.searches[0]["query"]["bool"]["filter"][1]["range"]["event.start"]
        self.assertEqual(window, {"lte": "2026-10-14T12:06:30.000Z", "gte": "2026-10-14T07:06:30.000Z"})
        exported = self.lines(export)
        self.assertEqual(exported[0]["_meta"]["source"]["index"], "http-log-*")
        self.assertEqual(len(exported), 3)

    def test_the_window_decides_which_indices_are_read(self):
        export = os.path.join(self.folder.name, "indices.jsonl")
        self.run_tool("--es", self.url, "--export-queries", export)
        self.assertEqual(self.lines(export)[0]["_meta"]["source"]["index"], "http-log-2026.10.14")  # the most recent
        output = self.run_tool("--es", self.url, "--from", "2026-10-13T23:00:00+02:00", "--until", "2026-10-14T12:00:00",
                               "--export-queries", export)
        source = self.lines(export)[0]["_meta"]["source"]
        self.assertEqual((source["index"], source["from"]), ("http-log-*", "2026-10-13T21:00:00.000Z"))
        self.assertIn("searching http-log-*", output)
        self.run_tool("--es", self.url, "--index", "http-log-2026.10.13", "--from", "1d", "--export-queries", export)
        self.assertEqual(self.lines(export)[0]["_meta"]["source"]["index"], "http-log-2026.10.13")

    def test_a_bad_timestamp_names_its_option(self):
        for option in ("--until", "--from"):
            with self.assertRaises(SystemExit) as stopped:
                self.run_tool("--es", self.url, "--index", "http-log-*", option, "yesterday",
                              "--export-queries", os.path.join(self.folder.name, "never.jsonl"))
            self.assertIn("Invalid %s timestamp 'yesterday'" % option, str(stopped.exception))

    def test_until_alone_warns_about_the_earlier_indices(self):
        export = os.path.join(self.folder.name, "until.jsonl")
        output = self.run_tool("--es", self.url, "--until", "2026-10-14T12:00:00", "--export-queries", export)
        self.assertIn("Warning: requests before the first one in http-log-2026.10.14 are not read", output)
        self.assertNotIn("are not read", self.run_tool("--es", self.url, "--export-queries", export))

    def scoped_list(self):
        listing = os.path.join(self.folder.name, "scoped.jsonl")
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write(json.dumps({"_id": "scoped", "sparql": "SELECT ?s FROM <http://g/1> WHERE { ?s ?p ?o }"}) + "\n")
            handle.write(json.dumps({"_id": "sudo", "sparql": "SELECT ?s WHERE { ?s ?p ?o }"}) + "\n")
        return listing

    def test_a_file_is_replayed_as_a_whole(self):
        for option, value in (("--from", "1h"), ("--until", "yesterday"), ("--index", "http-log-*")):
            with self.assertRaises(SystemExit) as stopped:
                self.run_tool("--queries-file", self.scoped_list(), option, value,
                              "--export-queries", os.path.join(self.folder.name, "never.jsonl"))
            self.assertIn("%s: not possible with --queries-file" % option, str(stopped.exception))

    def test_an_unreadable_padding_file_is_reported(self):
        with self.assertRaises(SystemExit) as stopped:
            self.run_tool("--queries-file", self.scoped_list(), "--target", self.url + "/sparql",
                          "--pad-scope", "1", "--pad-graphs", os.path.join(self.folder.name, "missing.txt"))
        self.assertIn("--pad-graphs: [Errno 2]", str(stopped.exception))

    def test_reads_that_name_a_padding_graph_are_not_padded(self):
        graphs = os.path.join(self.folder.name, "two.txt")
        with open(graphs, "w", encoding="utf-8") as handle:
            handle.write("http://g/1\nhttp://ex/known\n")
        results = os.path.join(self.folder.name, "fewer.jsonl")
        output = self.run_tool("--queries-file", self.scoped_list(), "--target", self.url + "/sparql",
                               "--results-file", results, "--pad-scope", "2", "--pad-graphs", graphs)
        self.assertIn("added to the FROM list of 0 reads (1 reads have no FROM list)", output)
        self.assertIn("1 reads were sent as captured: too few padding graphs left, the query names some already", output)
        scoped, sudo = self.lines(results)[1:]
        self.assertEqual((scoped.get("padded"), scoped.get("pad_note")), (None, scope.TOO_FEW))
        self.assertEqual((sudo.get("padded"), sudo.get("pad_note")), (None, None))

    def test_failed_rewritten_reads_are_counted(self):
        send = replay_sparql.replay_query

        def reject_rewritten(target, sparql, *arguments, **options):
            if "?__g" in sparql:
                return 0.001, 400, "rejected", "text/plain", b""
            return send(target, sparql, *arguments, **options)
        with mock.patch.object(replay_sparql, "replay_query", side_effect=reject_rewritten):
            output = self.run_tool("--queries-file", self.scoped_list(), "--target", self.url + "/sparql",
                                   "--scope-encoding", "filter")
        self.assertIn("1 of the rewritten reads failed", output)

    def test_rewriting_is_not_in_the_wall_time(self):
        rewrite = scope.rewrite_scope

        def slow(*arguments):
            time.sleep(0.25)
            return rewrite(*arguments)
        with mock.patch.object(scope, "rewrite_scope", side_effect=slow):
            output = self.run_tool("--queries-file", self.scoped_list(), "--target", self.url + "/sparql",
                                   "--scope-encoding", "filter")
        seconds = {name: float(value) for name, value in re.findall(r"(Wall time|Scope rewrite) +: ([\d.]+) s", output)}
        self.assertGreaterEqual(seconds["Scope rewrite"], 0.5)  # two reads
        self.assertLess(seconds["Wall time"], 0.4)

    def test_an_empty_list_is_reported(self):
        empty = os.path.join(self.folder.name, "empty.jsonl")
        open(empty, "w", encoding="utf-8").close()
        output = self.run_tool("--queries-file", empty, "--export-queries", os.path.join(self.folder.name, "none.jsonl"))
        self.assertIn("Warning: the request list is empty.", output)

    def test_results_are_on_disk_while_the_replay_runs(self):
        results = os.path.join(self.folder.name, "live.jsonl")
        listing = os.path.join(self.folder.name, "three.jsonl")
        with open(listing, "w", encoding="utf-8") as handle:
            for number in (1, 2, 3):
                handle.write(json.dumps({"_id": "q-%d" % number, "sparql": "ASK { ?s ?p ?o }"}) + "\n")
        on_disk, send = [], replay_sparql.replay_query

        def spy(*arguments, **options):
            if os.path.exists(results):
                with open(results, encoding="utf-8") as handle:
                    on_disk.append(len(handle.readlines()))
            return send(*arguments, **options)

        with mock.patch.object(replay_sparql, "replay_query", side_effect=spy):
            self.run_tool("--queries-file", listing, "--target", self.url + "/sparql", "--results-file", results)
        # the header, then one more line with every request: a replay that is killed keeps them
        self.assertEqual(on_disk, [1, 2, 3])

    def test_reads_only_leaves_the_updates_out(self):
        listing = os.path.join(self.folder.name, "mixed.jsonl")
        unrecognised = "DEFINE sql:log-enable 3 WITH <http://g/1> DELETE { ?s ?p ?o } WHERE { ?s ?p ?o }"
        with open(listing, "w", encoding="utf-8") as handle:
            for number, sparql in enumerate(["ASK { ?s ?p ?o }", "INSERT DATA { }", "SELECT * WHERE { ?s ?p ?o }",
                                             unrecognised], 1):
                handle.write(json.dumps({"_id": "m-%d" % number, "sparql": sparql}) + "\n")
        full = os.path.join(self.folder.name, "full.jsonl")
        reads = os.path.join(self.folder.name, "reads.jsonl")
        self.run_tool("--queries-file", listing, "--target", self.url + "/sparql", "--results-file", full)
        FakeServices.sparql_bodies.clear()
        output = self.run_tool("--queries-file", listing, "--target", self.url + "/sparql", "--results-file", reads,
                               "--reads-only")
        self.assertIn("left out 1 updates and 1 requests of another kind", output)
        self.assertNotIn(unrecognised, [body.get("query", [None])[0] for body in FakeServices.sparql_bodies])
        full_records, full_meta = compare_results.load(full)
        read_records, read_meta = compare_results.load(reads)
        self.assertEqual(list(full_records), ["m-1", "m-2", "m-3", "m-4"])
        self.assertEqual(full_records["m-4"]["kind"], "other")
        self.assertEqual(list(read_records), ["m-1", "m-3"])
        self.assertTrue(read_meta["reads_only"])
        self.assertFalse(full_meta["reads_only"])
        self.assertNotEqual(read_meta["request_list"], full_meta["request_list"])
        self.assertRegex(read_records["m-1"]["replayed_at"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{3}Z$")

    def test_request_list_id(self):
        a, b = {"_id": "1", "sparql": "ASK {}"}, {"_id": "2", "sparql": "ASK {}"}
        self.assertEqual(replay_sparql.request_list_id([a, b]), replay_sparql.request_list_id([dict(a), dict(b)]))
        self.assertNotEqual(replay_sparql.request_list_id([a, b]), replay_sparql.request_list_id([b, a]))
        self.assertNotEqual(replay_sparql.request_list_id([a, b]), replay_sparql.request_list_id([a]))

    def test_compare_warns_about_different_lists(self):
        result = compare_results.compare({}, {})
        result["baseline_meta"] = {"request_list": "aaaa", "label": "virtuoso 1.3.1"}
        result["candidate_meta"] = {"request_list": "bbbb", "target": "http://store/sparql"}
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            compare_results.print_report(argparse.Namespace(baseline="a.jsonl", candidate="b.jsonl",
                                                             examples=0, preview=0), result)
        self.assertIn("a.jsonl (0 requests; virtuoso 1.3.1)", output.getvalue())
        self.assertIn("not replayed from the same request list", output.getvalue())


class Timelines(unittest.TestCase):
    def test_replay_timeline(self):
        def record(seq, kind, seconds, error_class=None):
            return {"seq": seq, "kind": kind, "duration": seconds, "error_class": error_class,
                    "replayed_at": "2026-12-09T12:00:%02d.000Z" % seq}
        records = [record(1, "select", 0.001), record(2, "select", 0.003), record(3, "update", 0.002),
                   record(4, "select", 0.010), record(5, "select", 0.5, "timeout"), record(6, "select", 0.020)]
        rows = replay_sparql.timeline(records, 2)
        self.assertEqual([(row["first"], row["last"], row["reads"], row["updates"], row["failed"]) for row in rows],
                         [(1, 3, 2, 1, 0), (4, 6, 3, 0, 1)])
        self.assertEqual([row["read_median"] for row in rows], [0.001, 0.010])  # the timed-out read is left out
        self.assertEqual(rows[1]["started"], "2026-12-09T12:00:04.000Z")
        self.assertEqual(replay_sparql.timeline(records, 0), [])
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            replay_sparql.print_timeline(records, 2)
        self.assertIn("4-6", output.getvalue())
        self.assertIn("12:00:04", output.getvalue())

    def test_compare_timeline(self):
        sequence = [(False, compare_results.IDENTICAL, 1.0, 2.0), (False, compare_results.NOTATION, 3.0, 9.0),
                    (True, compare_results.UPDATE_OK, 1.0, 1.0), (False, compare_results.DIFFERENT, 1.0, 1.0),
                    (False, compare_results.IDENTICAL, 4.0, 4.0)]
        rows = compare_results.timeline_rows(sequence, 2)
        self.assertEqual([(row["first"], row["last"], row["updates"], row["comparable_reads"], row["other_reads"])
                          for row in rows], [(1, 3, 1, 2, 0), (4, 5, 0, 1, 1)])
        self.assertEqual((rows[0]["baseline_median_ms"], rows[0]["candidate_median_ms"]), (1.0, 2.0))
        self.assertEqual((rows[1]["baseline_median_ms"], rows[1]["candidate_median_ms"]), (4.0, 4.0))
        self.assertEqual(compare_results.timeline_rows([], 5), [])


G1, G2 = "<http://g/1>", "<http://g/2>"


class ScopeEncoding(unittest.TestCase):
    def rewritten(self, query, encoding="filter"):
        text, note = scope.rewrite_scope(query, encoding)
        self.assertEqual(note, "rewritten")
        return text

    def test_filter_encoding(self):
        query = ("PREFIX ex: <http://ex/> SELECT ?s ?o FROM <http://g/1> FROM <http://g/2> WHERE "
                 "{ ?s a ex:T ; ex:p ?o , ?o2 . FILTER(?o > 1) OPTIONAL { ?s ex:q ?q } } ORDER BY ?s LIMIT 3")
        allowed = "(<http://g/1>, <http://g/2>)"
        self.assertEqual(self.rewritten(query), (
            "PREFIX ex: <http://ex/> SELECT ?s ?o WHERE "
            "{ VALUES ?__g1 { <http://g/1> <http://g/2> } GRAPH ?__g1 { ?s a ex:T . }"
            " GRAPH ?__g2 { ?s ex:p ?o . } FILTER(?__g2 IN " + allowed + ")"
            " GRAPH ?__g3 { ?s ex:p ?o2 . } FILTER(?__g3 IN " + allowed + ")"
            " FILTER (?o > 1)"
            " OPTIONAL { GRAPH ?__g4 { ?s ex:q ?q . } FILTER(?__g4 IN " + allowed + ") } }"
            " ORDER BY ?s LIMIT 3"))

    def test_filter_encoding_looks_up_per_graph_what_starts_from_nothing(self):
        def forms(where):
            text = self.rewritten("SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE " + where)
            return "".join("V" if part.startswith("VALUES ?__g") else "F"
                           for part in re.findall(r"VALUES \?__g\d+ \{[^}]*\} GRAPH|GRAPH \?__g", text))

        # V: the graph comes from VALUES; F: any graph, filtered afterwards
        self.assertEqual(forms("{ ?s a ex:T ; ex:p ?o . ?o ex:q ?v }"), "VFF")
        # groups that join the rows of the patterns before them
        self.assertEqual(forms("{ ?s a ex:T OPTIONAL { ?s ex:p ?o . ?o ex:q ?v } }"), "VFF")
        self.assertEqual(forms("{ ?s a ex:T FILTER NOT EXISTS { ?s ex:p ?o } }"), "VF")
        self.assertEqual(forms("{ FILTER EXISTS { ?s ex:p ?o } ?s a ex:T }"), "FV")
        self.assertEqual(forms("{ ?s a ex:T BIND(EXISTS { ?s ex:p ?o } AS ?has) }"), "VF")
        self.assertEqual(forms("{ ?s a ex:T { ?s ex:p ?o } UNION { ?s ex:q ?o } }"), "VFF")
        self.assertEqual(forms("{ ?s a ex:T { { ?s ex:p ?o } } }"), "VF")
        # parts that are evaluated on their own
        self.assertEqual(forms("{ ?s a ex:T MINUS { ?s ex:p ?o . ?o ex:q ?v } }"), "VVF")
        self.assertEqual(forms("{ ?s a ex:T { SELECT ?s WHERE { ?s ex:p ?o ; ex:q ?v } LIMIT 3 } }"), "VVF")
        self.assertEqual(forms("{ ?s a ex:T OPTIONAL { SELECT ?s WHERE { ?s ex:p ?o } LIMIT 3 } }"), "VV")
        self.assertEqual(forms("{ ?s a ex:T FILTER NOT EXISTS { SELECT ?s WHERE { ?s ex:p ?o } LIMIT 3 } }"), "VV")
        # a group that stands first in its group; what follows it joins its rows
        self.assertEqual(forms("{ { ?s a ex:T } UNION { ?s a ex:U ; ex:p ?o } ?s ex:q ?v }"), "VVFF")
        self.assertEqual(forms("{ { SELECT ?s WHERE { ?s ex:p ?o } LIMIT 3 } ?s ex:q ?v }"), "VF")
        self.assertEqual(forms("{ { { ?s a ex:T } } ?s ex:q ?v }"), "VF")
        self.assertEqual(forms("{ OPTIONAL { ?s ex:p ?o } ?s a ex:T }"), "VV")
        self.assertEqual(forms("{ ?s a ex:T MINUS { { ?s ex:p ?o } UNION { ?s ex:q ?o } ?s ex:r ?v } }"), "VVVF")
        # VALUES, BIND and FILTER produce no rows to look a pattern up with
        self.assertEqual(forms("{ VALUES ?t { ex:T ex:U } BIND(1 AS ?one) FILTER(?one = 1) ?s a ?t ; ex:p ?o }"), "VF")

    def test_union_encoding(self):
        self.assertEqual(self.rewritten("ASK FROM <http://g/1> FROM <http://g/2> { ?s ?p ?o }", "union"),
                         "ASK { { GRAPH <http://g/1> { ?s ?p ?o . } } UNION { GRAPH <http://g/2> { ?s ?p ?o . } } }")
        self.assertEqual(self.rewritten("ASK FROM <http://g/1> { ?s ?p ?o }", "union"),
                         "ASK { GRAPH <http://g/1> { ?s ?p ?o . } }")

    def test_paths_become_single_triples(self):
        self.assertEqual(self.rewritten("SELECT ?o FROM <http://g/1> WHERE { ?s ex:a/^ex:b/ex:c ?o }", "union"),
                         "SELECT ?o WHERE { GRAPH <http://g/1> { ?s ex:a ?__p1 . } GRAPH <http://g/1> { ?__p2 ex:b ?__p1 . }"
                         " GRAPH <http://g/1> { ?__p2 ex:c ?o . } }")

    def test_every_construct_keeps_its_place(self):
        query = ('SELECT ?uuid (COUNT(?x) AS ?n) FROM <http://g/1> WHERE { ?m a ex:M ; ex:uuid ?uuid . '
                 'VALUES ?c { ex:a ex:b } { ?m ex:r ?c } UNION { ?m ex:s ?c } MINUS { ?m ex:gone true } '
                 'FILTER NOT EXISTS { ?m ex:hidden "yes"@en } '
                 'FILTER(?uuid != "x" && NOT EXISTS { ?m ex:t "1"^^ex:int }) BIND(STR(?c) AS ?label) '
                 '{ SELECT ?m WHERE { ?m ex:start ?d } ORDER BY ?d LIMIT 5 } } GROUP BY ?uuid')
        text = self.rewritten(query)
        self.assertNotIn("FROM", text)
        self.assertEqual(text.count("GRAPH ?__g"), 8)
        for part in ("SELECT ?uuid (COUNT(?x) AS ?n) WHERE { VALUES ?__g1 { <http://g/1> } GRAPH ?__g1 { ?m a ex:M . }",
                     "VALUES ?c { ex:a ex:b }", "} UNION {",
                     "MINUS { VALUES ?__g5 { <http://g/1> } GRAPH ?__g5 { ?m ex:gone true . } }",
                     'FILTER NOT EXISTS { GRAPH ?__g6 { ?m ex:hidden "yes"@en . }',
                     '&& NOT EXISTS { GRAPH ?__g7 { ?m ex:t "1"^^ex:int . }', "BIND(STR(?c) AS ?label)",
                     "{ SELECT ?m WHERE { VALUES ?__g8 { <http://g/1> } GRAPH ?__g8 { ?m ex:start ?d . } }",
                     "ORDER BY ?d LIMIT 5 }"):
            self.assertIn(part, text)
        self.assertTrue(text.endswith("} GROUP BY ?uuid"))
        # one graph: the union encoding writes plain GRAPH blocks, around every pattern as well
        self.assertEqual(self.rewritten(query, "union").count("GRAPH <http://g/1>"), 8)
        # more graphs: it leaves MINUS and EXISTS alone; the rest is rewritten the same way
        query = query.replace("FROM <http://g/1>", "FROM <http://g/1> FROM <http://g/2>")
        self.assertEqual(scope.rewrite_scope(query, "union"), (None, "unsupported: MINUS in the union encoding"))
        plain = query.replace("MINUS { ?m ex:gone true } ", "").replace('FILTER NOT EXISTS { ?m ex:hidden "yes"@en } ', "")
        plain = plain.replace(' && NOT EXISTS { ?m ex:t "1"^^ex:int }', "")
        self.assertNotIn("EXISTS", plain)
        self.assertEqual(self.rewritten(plain, "union").count("GRAPH <http://g/1>"), 5)

    def test_union_encoding_leaves_out_what_virtuoso_answers_wrongly(self):
        scoped = "SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE { ?s a ex:T . %s }"
        for inner, construct in (("OPTIONAL { ?s ex:p ?o }", "OPTIONAL"), ("MINUS { ?s ex:p ?o }", "MINUS"),
                                 ("FILTER EXISTS { ?s ex:p ?o }", "EXISTS"), ("FILTER NOT EXISTS { ?s ex:p ?o }", "EXISTS"),
                                 ("FILTER(?s != ex:a && EXISTS { ?s ex:p ?o })", "EXISTS"),
                                 ("BIND(EXISTS { ?s ex:p ?o } AS ?has)", "EXISTS"),
                                 ("{ ?s ex:q ?o } UNION { ?s ex:r ?o OPTIONAL { ?s ex:p ?o } }", "OPTIONAL")):
            self.assertEqual(scope.rewrite_scope(scoped % inner, "union"),
                             (None, "unsupported: %s in the union encoding" % construct), inner)
            self.assertEqual(scope.rewrite_scope(scoped % inner, "filter")[1], "rewritten", inner)
        # with one graph no UNION is written, and Virtuoso answers these correctly
        single = ("SELECT ?s FROM <http://g/1> WHERE { ?s a ex:T . OPTIONAL { ?s ex:p ?o } "
                  "FILTER NOT EXISTS { ?s ex:q ?o } MINUS { ?s ex:r ?o } }")
        self.assertEqual(self.rewritten(single, "union"),
                         "SELECT ?s WHERE { GRAPH <http://g/1> { ?s a ex:T . } OPTIONAL { GRAPH <http://g/1> { ?s ex:p ?o . } } "
                         "FILTER NOT EXISTS { GRAPH <http://g/1> { ?s ex:q ?o . } } MINUS { GRAPH <http://g/1> { ?s ex:r ?o . } } }")

    def test_exists_outside_the_where_group_is_left_alone(self):
        # its group would keep its bare patterns and lose the scope with the FROM list
        cases = [("SELECT ?m (EXISTS { ?x ex:holds ?m } AS ?held) FROM <http://g/1> WHERE { ?m a ex:M }", "in a SELECT clause"),
                 ("SELECT ?m FROM <http://g/1> WHERE { ?m a ex:M } GROUP BY ?m HAVING (EXISTS { ?x ex:holds ?m })",
                  "after the WHERE group"),
                 ("SELECT ?m FROM <http://g/1> WHERE { ?m a ex:M } ORDER BY DESC(NOT EXISTS { ?x ex:holds ?m }) LIMIT 3",
                  "after the WHERE group"),
                 ("SELECT ?m FROM <http://g/1> WHERE { { SELECT ?m (exists { ?x ex:holds ?m } AS ?held) WHERE { ?m a ex:M } } }",
                  "in a SELECT clause"),
                 ("SELECT ?m FROM <http://g/1> WHERE { { SELECT ?m WHERE { ?m a ex:M } GROUP BY ?m "
                  "HAVING (EXISTS { ?x ex:holds ?m }) } }", "braces in the solution modifiers")]
        for query, reason in cases:
            for encoding in scope.ENCODINGS:
                text, note = scope.rewrite_scope(query, encoding)
                self.assertIsNone(text, query)
                self.assertIn(reason, note, query)
        # only the keyword: a variable, a prefixed name or a string with that name is something else
        named = 'SELECT ?exists FROM <http://g/1> WHERE { ?exists ex:exists "exists" } ORDER BY ?exists'
        self.assertEqual(scope.rewrite_scope(named, "filter")[1], "rewritten")
        # a read without a FROM list has no scope to rewrite, whatever else it holds
        for query in ("SELECT ?m (EXISTS { ?x ex:holds ?m } AS ?held) WHERE { ?m a ex:M }", "SELECT * WHERE { ?s ?p ?o }"):
            self.assertEqual(scope.rewrite_scope(query, "filter"), (None, "no FROM list"), query)

    def test_count_distinct_star_is_left_alone(self):
        # it counts over every variable in scope, and the rewrite adds variables
        path = "SELECT (COUNT(DISTINCT *) AS ?n) FROM <http://g/1> FROM <http://g/2> WHERE { ?s ex:a/ex:b ?o }"
        plain = ("SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE { ?s ex:a ?o } GROUP BY ?s HAVING (COUNT(DISTINCT *) > 1)",
                 "SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE { { SELECT ?s WHERE { ?s ex:a ?o } GROUP BY ?s "
                 "HAVING (count(distinct *) > 1) } }")
        for query in (path, *plain):
            self.assertEqual(scope.rewrite_scope(query, "filter"), (None, "unsupported: COUNT(DISTINCT *)"), query)
        self.assertEqual(scope.rewrite_scope(path, "union"), (None, "unsupported: COUNT(DISTINCT *)"))
        for query in plain:  # the union encoding adds a variable for a sequence path only
            self.assertEqual(scope.rewrite_scope(query, "union")[1], "rewritten", query)
        counted = "SELECT (COUNT(*) AS ?n) (SUM(?a * 2) AS ?b) (COUNT(DISTINCT ?s) AS ?c) FROM <http://g/1> WHERE { ?s ex:a ?a }"
        self.assertEqual(scope.rewrite_scope(counted, "filter")[1], "rewritten")
        self.assertEqual(scope.rewrite_scope("SELECT DISTINCT * FROM <http://g/1> WHERE { ?s ?p ?o }", "filter")[1],
                         "unsupported: SELECT *")
        self.assertEqual(scope.rewrite_scope("SELECT (COUNT(DISTINCT *) AS ?n) WHERE { ?s ?p ?o }", "filter")[1], "no FROM list")

    def test_a_graph_named_twice_counts_once(self):
        query = "ASK FROM <http://g/1> FROM <http://g/2> FROM <http://g/1> { ?s ?p ?o }"
        self.assertEqual(self.rewritten(query, "union"),
                         "ASK { { GRAPH <http://g/1> { ?s ?p ?o . } } UNION { GRAPH <http://g/2> { ?s ?p ?o . } } }")
        self.assertEqual(self.rewritten(query), "ASK { VALUES ?__g1 { <http://g/1> <http://g/2> } GRAPH ?__g1 { ?s ?p ?o . } }")

    def test_subqueries_wherever_a_group_can_stand(self):
        inner = "{ SELECT ?s (COUNT(?x) AS ?n) WHERE { ?s ex:p ?x } GROUP BY ?s }"
        self.assertEqual(self.rewritten("SELECT ?s ?n FROM <http://g/1> WHERE " + inner),
                         "SELECT ?s ?n WHERE { SELECT ?s (COUNT(?x) AS ?n) WHERE "
                         "{ VALUES ?__g1 { <http://g/1> } GRAPH ?__g1 { ?s ex:p ?x . } } GROUP BY ?s }")
        for keyword in ("OPTIONAL", "MINUS", "FILTER NOT EXISTS"):
            text = self.rewritten("SELECT ?s FROM <http://g/1> WHERE { ?s a ex:T %s %s }" % (keyword, inner))
            self.assertIn(keyword + " { SELECT ?s (COUNT(?x) AS ?n) WHERE { VALUES ?__g2 { <http://g/1> } "
                          "GRAPH ?__g2 { ?s ex:p ?x . } }", text)
            self.assertTrue(text.endswith("} GROUP BY ?s } }"), text)
        # a subquery may end in a VALUES block
        text = self.rewritten("SELECT ?s FROM <http://g/1> WHERE { { SELECT ?s WHERE { ?s ex:p ?x } "
                              "ORDER BY ?s LIMIT 5 VALUES ?x { ex:a ex:b } } }", "union")
        self.assertEqual(text, "SELECT ?s WHERE { { SELECT ?s WHERE { GRAPH <http://g/1> { ?s ex:p ?x . } } "
                               "ORDER BY ?s LIMIT 5 VALUES ?x { ex:a ex:b } } }")

    def test_construct_and_other_text(self):
        text = self.rewritten('CONSTRUCT { ?s ?p ?o } FROM <http://g/1> WHERE { ?s ex:uuid "u" . ?s ?p ?o . }')
        self.assertTrue(text.startswith("CONSTRUCT { ?s ?p ?o } WHERE { VALUES ?__g1"))
        text = self.rewritten('SELECT ?s FROM <http://g/1> WHERE { ?s ex:label "a { FROM <x> } b" . # FILTER\n ?s ex:other ?o }')
        self.assertIn('?s ex:label "a { FROM <x> } b" .', text)
        self.assertEqual(text.count("GRAPH ?__g"), 2)
        text = self.rewritten("SELECT ?__g1 FROM <http://g/1> WHERE { ?__g1 ?p ?o }")
        self.assertIn("VALUES ?__g2 { <http://g/1> } GRAPH ?__g2 { ?__g1 ?p ?o . }", text)

    def test_padding_the_scope(self):
        padded = " FROM <http://padding.invalid/graph/1> FROM <http://padding.invalid/graph/2>"
        self.assertEqual(scope.pad_scope("SELECT ?s FROM <http://g/1> FROM <http://g/2> WHERE { ?s ?p ?o }", 2),
                         ("SELECT ?s FROM <http://g/1> FROM <http://g/2>" + padded + " WHERE { ?s ?p ?o }", "padded"))
        self.assertEqual(scope.pad_scope("CONSTRUCT { ?s ?p ?o } FROM <http://g/1> WHERE { ?s ?p ?o }", 2)[0],
                         "CONSTRUCT { ?s ?p ?o } FROM <http://g/1>" + padded + " WHERE { ?s ?p ?o }")
        self.assertEqual(scope.pad_scope("DESCRIBE <http://ex/a> FROM <http://g/1>", 1)[0],
                         "DESCRIBE <http://ex/a> FROM <http://g/1> FROM <http://padding.invalid/graph/1>")
        self.assertEqual(scope.pad_scope('SELECT ?s WHERE { ?s ?p "FROM <http://x>" }', 3), (None, "no FROM list"))
        self.assertEqual(scope.pad_scope("SELECT ?s WHERE { { SELECT ?s WHERE { ?s ?p ?o } } }", 3), (None, "no FROM list"))
        # the padding graphs take part in a rewritten scope as well
        text = self.rewritten(scope.pad_scope("ASK FROM <http://g/1> { ?s ?p ?o }", 1)[0], "union")
        self.assertEqual(text, "ASK { { GRAPH <http://g/1> { ?s ?p ?o . } } UNION "
                               "{ GRAPH <http://padding.invalid/graph/1> { ?s ?p ?o . } } }")

    def test_padding_with_graphs_from_a_file(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "graphs.txt")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write("# IRIs the store knows; none of them names a graph\n<http://ex/p1>\nhttp://g/1\n\n"
                             "http://ex/ns#p2\n<http://ex/p1>\nhttp://ex/p3\n")
            graphs = scope.read_padding_graphs(path)
            self.assertEqual(graphs, ["<http://ex/p1>", "<http://g/1>", "<http://ex/ns#p2>", "<http://ex/p3>"])
            # a graph the query names already is passed over, so that no graph is listed twice
            self.assertEqual(scope.pad_scope("ASK FROM <http://g/1> { ?s ?p ?o }", 2, graphs)[0],
                             "ASK FROM <http://g/1> FROM <http://ex/p1> FROM <http://ex/ns#p2> { ?s ?p ?o }")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write("http://ex/p1\nnot an iri\n")
            with self.assertRaisesRegex(ValueError, "line 2 is not an IRI"):
                scope.read_padding_graphs(path)
            # fewer graphs are left than asked for: a shorter list would not compare, so the query stays as it is
            self.assertEqual(scope.pad_scope("ASK FROM <http://g/1> FROM <http://ex/p1> { ?s ?p ?o }", 3, graphs[:3]),
                             (None, scope.TOO_FEW))
            # the header line of a saved query result is no IRI; a byte order mark is not part of one
            for header in ("s", "?s", '"s"'):
                with open(path, "w", encoding="utf-8") as handle:
                    handle.write(header + "\nhttp://ex/p1\n")
                with self.assertRaisesRegex(ValueError, "line 1 is not an IRI"):
                    scope.read_padding_graphs(path)
            with open(path, "w", encoding="utf-8-sig") as handle:
                handle.write("http://ex/p1\n<http://ex/p2>\n")
            self.assertEqual(scope.read_padding_graphs(path), ["<http://ex/p1>", "<http://ex/p2>"])

    def test_what_is_left_alone(self):
        self.assertEqual(scope.rewrite_scope("SELECT ?s WHERE { ?s ?p ?o }", "filter"), (None, "no FROM list"))
        cases = [
            ("SELECT * FROM <http://g/1> WHERE { ?s ?p ?o }", "SELECT *"),
            ("SELECT ?s FROM <http://g/1> WHERE { GRAPH ?g { ?s ?p ?o } }", "GRAPH pattern"),
            ("SELECT ?s FROM <http://g/1> WHERE { ?s ex:p* ?o }", "property path"),
            ("SELECT ?s FROM <http://g/1> WHERE { ?s ex:p|ex:q ?o }", "property path"),
            ("SELECT ?s FROM <http://g/1> WHERE { ?s ex:p [ ex:q ?o ] }", "blank node"),
            ("SELECT ?s FROM <http://g/1> WHERE { _:b ex:p ?s }", "blank node"),
            ("SELECT ?s FROM <http://g/1> FROM NAMED <http://g/2> WHERE { ?s ?p ?o }", "FROM NAMED"),
            ("SELECT ?s FROM <http://g/1> WHERE { { SELECT * WHERE { ?s ?p ?o } } }", "SELECT * in a subquery"),
            ("DESCRIBE <http://ex/a> FROM <http://g/1>", "not a SELECT"),
            ("CONSTRUCT FROM <http://g/1> WHERE { ?s ?p ?o }", "CONSTRUCT WHERE"),
            ("SELECT ?s FROM <http://g/1> WHERE { ?s ?p ?o ", "unexpected end"),
        ]
        for query, reason in cases:
            text, note = scope.rewrite_scope(query, "filter")
            self.assertIsNone(text, query)
            self.assertTrue(note.startswith("unsupported: "), note)
            self.assertIn(reason, note, query)

    def test_replay_sends_the_rewritten_query(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), FakeServices)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        requests = [{"_id": "scoped", "sparql": "SELECT ?s FROM <http://g/1> WHERE { ?s a <http://ex/T> }"},
                    {"_id": "sudo", "sparql": "SELECT ?s WHERE { ?s a <http://ex/T> }"},
                    {"_id": "star", "sparql": "SELECT * FROM <http://g/1> WHERE { ?s ?p ?o }"},
                    {"_id": "write", "sparql": "INSERT DATA { GRAPH <http://g/1> { <http://ex/s> a <http://ex/T> } }"}]
        listing = os.path.join(folder.name, "list.jsonl")
        with open(listing, "w", encoding="utf-8") as handle:
            handle.write("".join(json.dumps(request) + "\n" for request in requests))
        results = os.path.join(folder.name, "results.jsonl")
        FakeServices.sparql_bodies.clear()
        output = io.StringIO()
        target = "http://127.0.0.1:%d/sparql" % server.server_address[1]
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", target,
                                             "--results-file", results, "--scope-encoding", "filter"]), \
                contextlib.redirect_stdout(output):
            replay_sparql.main()
        sent = [body.get("query", body.get("update"))[0] for body in FakeServices.sparql_bodies[1:]]  # after the probe
        self.assertEqual(sent[0], "SELECT ?s WHERE { VALUES ?__g1 { <http://g/1> } GRAPH ?__g1 { ?s a <http://ex/T> . } }")
        self.assertEqual(sent[1:], [request["sparql"] for request in requests[1:]])
        records, meta = compare_results.load(results)
        self.assertEqual(meta["scope_encoding"], "filter")
        self.assertEqual([record["sparql"] for record in records.values()], [request["sparql"] for request in requests])
        self.assertEqual([record.get("scope") for record in records.values()],
                         ["rewritten", "no FROM list", "unsupported: SELECT *", None])
        self.assertIn("Scope encoding: filter (1 rewritten, 1 no FROM list, 1 unsupported: SELECT *)", output.getvalue())

        FakeServices.sparql_bodies.clear()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", target,
                                             "--results-file", results, "--pad-scope", "2"]), \
                contextlib.redirect_stdout(io.StringIO()):
            replay_sparql.main()
        sent = [body.get("query", body.get("update"))[0] for body in FakeServices.sparql_bodies[1:]]
        self.assertEqual(sent[0], "SELECT ?s FROM <http://g/1> FROM <http://padding.invalid/graph/1> "
                                  "FROM <http://padding.invalid/graph/2> WHERE { ?s a <http://ex/T> }")
        self.assertEqual(sent[1], requests[1]["sparql"])  # no FROM list: nothing to pad
        self.assertEqual(sent[3], requests[3]["sparql"])  # updates are never padded
        records, meta = compare_results.load(results)
        self.assertEqual(meta["pad_scope"], 2)
        self.assertEqual(records["scoped"]["sparql"], requests[0]["sparql"])
        self.assertEqual([record.get("padded") for record in records.values()], [True, None, True, None])

        # graphs to pad with from a file, another encoding, and no answer check
        graphs = os.path.join(folder.name, "graphs.txt")
        with open(graphs, "w", encoding="utf-8") as handle:
            handle.write("http://ex/known-1\nhttp://ex/known-2\n")
        FakeServices.sparql_bodies.clear()
        output = io.StringIO()
        with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", target,
                                             "--results-file", results, "--pad-scope", "1", "--pad-graphs", graphs,
                                             "--scope-encoding", "union", "--no-answer-check"]), \
                contextlib.redirect_stdout(output):
            replay_sparql.main()
        sent = [body.get("query", body.get("update"))[0] for body in FakeServices.sparql_bodies[1:]]
        self.assertEqual(sent[0], "SELECT ?s WHERE { { GRAPH <http://g/1> { ?s a <http://ex/T> . } } UNION "
                                  "{ GRAPH <http://ex/known-1> { ?s a <http://ex/T> . } } }")
        self.assertEqual(sent[2], "SELECT * FROM <http://g/1> FROM <http://ex/known-1> WHERE { ?s ?p ?o }")
        records, meta = compare_results.load(results)
        self.assertEqual((meta["pad_scope"], meta["pad_graphs"], meta["answer_check"]), (1, graphs, False))
        self.assertEqual([(record.get("padded"), record.get("scope")) for record in records.values()],
                         [(True, "rewritten"), (None, "no FROM list"), (True, "unsupported: SELECT *"), (None, None)])
        self.assertIn("Scope padding : the first 1 graphs of %s added to the FROM list of 2 reads "
                      "(1 reads have no FROM list)" % graphs, output.getvalue())
        self.assertIn("Scope rewrite : ", output.getvalue())
        self.assertNotIn("Answer check", output.getvalue())

        for arguments, message in ((["--pad-graphs", graphs], "needs --pad-scope"),
                                   (["--pad-graphs", graphs, "--pad-scope", "3"], "lists 2 graphs")):
            with mock.patch.object(sys, "argv", ["replay_sparql.py", "--queries-file", listing, "--target", target,
                                                 *arguments]), self.assertRaises(SystemExit) as stopped:
                replay_sparql.main()
            self.assertIn(message, str(stopped.exception))


if __name__ == "__main__":
    unittest.main()
