#!/usr/bin/env python3
"""Tests of the certificate checker: what is true must pass, and what is false must be refused.

    python3 certificate/test_certify.py
"""
import copy
import json
import math
import unittest
from pathlib import Path

from certify import certify
from exact_knot import classify

HERE = Path(__file__).resolve().parent


def load(name):
    return json.loads((HERE / name).read_text())


def closed_curve(f, n, size=10**6):
    return [tuple(round(size * c) for c in f(2 * math.pi * i / n + 0.01)) for i in range(n)]


def torus_knot(p, q):
    return lambda t: ((2 + math.cos(q * t)) * math.cos(p * t), (2 + math.cos(q * t)) * math.sin(p * t), math.sin(q * t))


def figure_eight(t):
    return (2 + math.cos(2 * t)) * math.cos(3 * t), (2 + math.cos(2 * t)) * math.sin(3 * t), math.sin(4 * t)


class KnotRecognition(unittest.TestCase):
    def test_known_knots(self):
        self.assertEqual(classify(closed_curve(torus_knot(1, 3), 90))["name"], "unknot")
        self.assertEqual(classify(closed_curve(torus_knot(2, 3), 90))["name"], "trefoil")
        for curve in (figure_eight, torus_knot(2, 5)):
            knot = classify(closed_curve(curve, 120))
            self.assertEqual((knot["name"], knot["determinant"]), ("knotted, type not determined", 5))


class Certificates(unittest.TestCase):
    def assert_refused(self, data, reason):
        report, failures = certify(data, max_failures=1000)
        self.assertFalse(report["CERTIFIED"])
        self.assertTrue(any(reason in text for text in failures), failures[:3])

    def test_both_curves_pass_with_the_recorded_output(self):
        for number in (48, 61):
            report, failures = certify(load(f"cone_{number}.json"))
            self.assertEqual(failures, [])
            lines = [f"{name}: {value}" for name, value in report.items()]
            self.assertEqual(lines, (HERE / f"expected_{number}.txt").read_text().splitlines())

    def test_a_slightly_larger_taper_is_refused(self):
        data = load("cone_48.json")
        data["k"] = [161, 1000]
        self.assert_refused(data, "curvature")
        self.assert_refused(data, "neither far, near nor middle")

    def test_a_moved_vertex_is_refused(self):
        data = load("cone_48.json")
        data["V"][150][0] += data["s0"] // 20
        self.assert_refused(data, "curvature")
        data["V"][150][0] += data["s0"]
        self.assert_refused(data, "right angle")

    def test_an_end_that_is_not_exposed_is_refused(self):
        data = load("cone_48.json")
        data["E0"] = [-c for c in data["E0"]]
        self.assert_refused(data, "not exposed")

    def test_an_unknotted_cone_is_refused(self):
        data = copy.deepcopy(load("cone_48.json"))
        steps = [math.dist(a, b) for a, b in zip(data["V"], data["V"][1:])]
        x, data["V"] = 0, [[0, 0, 0]]
        for step in steps:
            x += round(step)
            data["V"].append([x, 0, 0])
        data["E0"], data["E1"] = [-1, 0, 1], [1, 0, 1]
        report, failures = certify(data)
        self.assertEqual(len(failures), 1, failures)       # it is a cone tube; only the knot is missing
        self.assertIn("not a trefoil", failures[0])


if __name__ == "__main__":
    unittest.main()
