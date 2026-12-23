#!/usr/bin/env python3
"""Exact check of a knotted cone (Theorem D of the paper).

    python3 certificate/certify.py certificate/cone_48.json

Input: the vertices V[0..n] of a polygon and two directions E0, E1 (all integers), the arc length s0 at V[0], and the
taper k as a fraction. The curve is the polygon with every inner corner replaced by the circular arc that is tangent to
both edges at a distance of half the shorter edge from the corner. If the program prints CERTIFIED, then

  (C) curvature   the radius of curvature at arc length s is at least k*s/2;
  (F) far pairs   for these pairs of edges, balls of diameter k*s and k*t about any two of their points are disjoint;
  (N) near pairs  the curve turns by at most pi/2 between any two points of the pair;
  (M) middle      every sub-piece of the pair is far or near, or the curve turns by at most pi - psi on it, where
                  sin(psi) >= k, and t < E*s with E = exp(pi*k/2);
                  every pair of different edges is of one of these three kinds;
  (X) ends        each end is the only point of the curve on some plane;
  (K) knot        the polygon, closed far away along two rays that leave from the ends, is a trefoil.

By Lemma 7.1 of the paper, (C), (F), (N) and (M) imply that the curve is a cone tube and a solid cone tube of taper k.

Every decision is made with integers and fractions; square roots are replaced by rational bounds on the safe side.
Floating-point numbers are used only to propose a direction in which two pieces might be separated. The separation is
then verified exactly. Only the Python standard library is needed.
"""
import argparse
import json
import math
import sys
from fractions import Fraction
from math import isqrt

from exact_knot import add, classify, dot, sub

HALF_PI_LOW = Fraction(157079632679, 10**11)      # a rational number below pi/2
MAX_SUBDIVISION = 4


# ---------------------------------------------------------------------------------------------- rational bounds

def round_up(x, grid=10**9):
    """A multiple of 1/grid that is larger than x."""
    return Fraction(math.floor(x * grid) + 1, grid)


def round_down(x, grid=10**9):
    """A multiple of 1/grid that is at most x."""
    return Fraction(math.floor(x * grid), grid)


def sqrt_low(x, grid=10**12):
    x = Fraction(x)
    return Fraction(isqrt(x.numerator * x.denominator * grid**2), x.denominator * grid)


def sqrt_high(x, grid=10**12):
    x = Fraction(x)
    return Fraction(isqrt(x.numerator * x.denominator * grid**2) + 1, x.denominator * grid)


def tan_half_angle_high(a, b):
    """Upper bound for tan(theta/2), theta the angle between a and b: tan^2 = (|a||b| - a.b) / (|a||b| + a.b)."""
    product, inner = sqrt_high(dot(a, a) * dot(b, b)), dot(a, b)
    if product + inner <= 0:
        raise ValueError("the polygon turns back on itself")
    return round_up(sqrt_high(Fraction(product - inner) / Fraction(product + inner)))


def angle_high(tan_half):
    """Upper bound for theta = 2 arctan(x), from arctan x <= x - x^3/3 + x^5/5 for 0 <= x <= 1."""
    if tan_half > 1:
        raise ValueError("a corner turns by more than a right angle")
    return round_up(2 * (tan_half - tan_half**3 / 3 + tan_half**5 / 5))


# ---------------------------------------------------------------------------------------------- the curve

class Curve:
    """The smoothed polygon, with rational bounds for everything the tests need.

    A point of a circular arc is assigned to the point of the polygon on the same ray from the centre of the arc.
    """

    def __init__(self, data):
        self.V = V = [tuple(int(c) for c in v) for v in data["V"]]
        self.rays = [tuple(int(c) for c in data[name]) for name in ("E0", "E1")]
        self.start = int(data["s0"])
        self.k = Fraction(*data["k"])
        self.n = n = len(V) - 1                                       # number of edges
        self.edge = [sub(V[i + 1], V[i]) for i in range(n)]
        self.length_low = [round_down(sqrt_low(dot(e, e))) for e in self.edge]
        self.length_high = [round_up(sqrt_high(dot(e, e))) for e in self.edge]

        zero = Fraction(0)
        self.tan_half = [zero] * (n + 1)      # tan(theta_i/2) from above, theta_i the turning angle at corner i
        self.tangent = [zero] * (n + 1)       # distance from corner i to the ends of its arc
        self.offset = [zero] * (n + 1)        # distance from a point of the arc to its assigned point, from above
        self.angle = [zero] * (n + 1)         # theta_i from above
        saved = [zero] * (n + 1)              # length saved by the arc at corner i, from above
        for i in range(1, n):
            x = self.tan_half[i] = tan_half_angle_high(self.edge[i - 1], self.edge[i])
            r = self.tangent[i] = min(self.length_low[i - 1], self.length_low[i]) / 2
            self.offset[i] = round_up(r * x / 2)                      # r tan(theta/4) <= (r/2) tan(theta/2)
            self.angle[i] = angle_high(x)
            saved[i] = round_up(2 * r * x**2 / 3)                     # 2r - (r/x) 2 arctan(x), and arctan x >= x - x^3/3

        self.S = [Fraction(self.start)]       # arc length of the polygon at the corners, from above
        for length in self.length_high:
            self.S.append(round_up(self.S[-1] + length))
        # the arc length of the curve at a point assigned to edge i is at least that of the polygon minus slack[i]
        self.slack = [zero]
        for i in range(1, n + 1):
            self.slack.append(self.slack[-1] + saved[i] + self.S[i] - self.S[i - 1] - self.length_low[i - 1])
        self.slack = self.slack[1:]
        self.end_low = self.start + sum(self.length_low) - sum(saved)  # arc length of the curve at its end, from below

        self.total_angle = [zero]             # total_angle[j] = theta_0 + ... + theta_(j-1)
        for theta in self.angle:
            self.total_angle.append(self.total_angle[-1] + theta)
        self.edge_offset = [max(self.offset[i], self.offset[i + 1]) for i in range(n)]

    def point(self, i, a):
        """The point V[i] + a*edge[i] and the arc length of the polygon there."""
        p = tuple(self.V[i][c] + a * self.edge[i][c] for c in range(3))
        return p, self.S[i] + a * (self.S[i + 1] - self.S[i])

    def turning(self, i, j, whole_i=True, whole_j=True):
        """Upper bound for the turning between a point of edge i and one of edge j > i.

        Half of the arc at a corner belongs to each of its edges. whole_i: the piece of edge i reaches its first half;
        whole_j: the piece of edge j reaches its second half.
        """
        total = self.total_angle[j + 1] - self.total_angle[i + 1]
        if whole_i and i > 0:
            total += self.angle[i] / 2
        if whole_j and j < self.n - 1:
            total += self.angle[j + 1] / 2
        return total


# ---------------------------------------------------------------------------------------------- separation of two pieces

def proposed_direction(P, Q, k):
    """An integer vector along which two segments might be separated. A guess in floating point; it proves nothing.

    It joins the points p of P and q of Q that minimise |p - q| minus the two radii, which grow at the rate k/2.
    """
    p, q = [[float(c) for c in x[0]] for x in (P, Q)]
    u, v = [[float(c) for c in sub(x[1], x[0])] for x in (P, Q)]
    length_u, length_v = math.sqrt(dot(u, u)), math.sqrt(dot(v, v))
    u, v = [c / length_u for c in u], [c / length_v for c in v]
    slope = float(k) / 2 / math.sqrt(1 - float(k)**2 / 4)

    def nearest(point, start, unit, length):
        """The parameter on a segment that minimises the distance to point minus the radius there."""
        z = [point[c] - start[c] for c in range(3)]
        along = dot(z, unit)
        across = math.sqrt(max(dot(z, z) - along * along, 0))
        return min(max(along + slope * across, 0), length)

    a = length_u / 2
    for _ in range(30):                        # alternate between the two segments
        b = nearest([p[c] + a * u[c] for c in range(3)], q, v, length_v)
        a = nearest([q[c] + b * v[c] for c in range(3)], p, u, length_u)
    z = [p[c] + a * u[c] - q[c] - b * v[c] for c in range(3)]
    size = math.sqrt(dot(z, z))
    return tuple(round(c / size * 10**9) for c in z) if size > 0 else None


def separation(normal, P, radii_p, Q, radii_q):
    """Exact lower bound for (normal.(p - q)) / |normal| - r(p) - r(q) over two segments with affine radii.

    An affine function on a product of segments has its minimum at one of the four pairs of end points.
    """
    size = round_up(sqrt_high(dot(normal, normal)), 1)
    return min((dot(normal, sub(p, q)) - size * (rp + rq)) / size
               for p, rp in zip(P, radii_p) for q, rq in zip(Q, radii_q))


# ---------------------------------------------------------------------------------------------- the tests

def check_curvature(c, failures):
    """(C) Returns the smallest ratio of the radius of an arc to the radius needed at its far end."""
    worst = None
    for i in range(1, c.n):
        if c.tan_half[i] == 0:
            continue
        ratio = c.tangent[i] / c.tan_half[i] / (c.k * (c.S[i] + c.tangent[i]) / 2)
        worst = ratio if worst is None else min(worst, ratio)
        if ratio < 1:
            failures.append(f"curvature at corner {i}: ratio {float(ratio):.6f}")
    return worst


def check_middle_pair(c, i, j, psi):
    """(M) Subdivides the pair of edges until every sub-piece is near, inside the zone t < E*s, or far."""
    offset = c.edge_offset[i] + c.edge_offset[j]
    y = HALF_PI_LOW * c.k / 2
    tanh_low = y - y**3 / 3                    # at most tanh(pi*k/4); t - s < tanh(pi*k/4) (t + s) means t < E*s

    def ok(a0, a1, b0, b1, depth):
        (p0, s0), (p1, s1) = c.point(i, a0), c.point(i, a1)
        (q0, t0), (q1, t1) = c.point(j, b0), c.point(j, b1)
        turning = c.turning(i, j, 2 * a0 < 1, 2 * b1 > 1)
        if turning <= HALF_PI_LOW:
            return True
        if turning <= 2 * HALF_PI_LOW - psi and t1 - s0 < tanh_low * (s0 + t1 - c.slack[i] - c.slack[j]):
            return True
        normal = proposed_direction((p0, p1), (q0, q1), c.k)
        if normal and separation(normal, (p0, p1), (c.k * s0 / 2 + offset, c.k * s1 / 2 + offset),
                                 (q0, q1), (c.k * t0 / 2, c.k * t1 / 2)) > 0:
            return True
        if depth == 0:
            return False
        am, bm = (a0 + a1) / 2, (b0 + b1) / 2
        return all(ok(*a, *b, depth - 1) for a in ((a0, am), (am, a1)) for b in ((b0, bm), (bm, b1)))

    return ok(Fraction(0), Fraction(1), Fraction(0), Fraction(1), MAX_SUBDIVISION)


def check_pairs(c, failures, max_failures):
    """(F), (N), (M) Sorts every pair of different edges into one of the three kinds."""
    psi = round_up(c.k * (1 + c.k**2 / 2))
    assert psi - psi**3 / 6 >= c.k             # so sin(psi) >= k
    radius = [c.k * s / 2 for s in c.S]
    count = {"far": 0, "near": 0, "middle": 0}
    closest = None
    for i in range(c.n):
        P = (c.V[i], c.V[i + 1])
        for j in range(i + 1, c.n):
            Q = (c.V[j], c.V[j + 1])
            offset = c.edge_offset[i] + c.edge_offset[j]
            normal = proposed_direction(P, Q, c.k)
            gap = separation(normal, P, (radius[i] + offset, radius[i + 1] + offset),
                             Q, (radius[j], radius[j + 1])) if normal else -1
            if gap > 0:
                count["far"] += 1
                relative = gap / (radius[i] + radius[j])
                closest = relative if closest is None else min(closest, relative)
            elif c.turning(i, j) <= HALF_PI_LOW:
                count["near"] += 1
            elif check_middle_pair(c, i, j, psi):
                count["middle"] += 1
            else:
                failures.append(f"edges {i} and {j} are neither far, near nor middle")
                if len(failures) >= max_failures:
                    return count, closest
    return count, closest


def check_ends_and_knot(c, failures):
    """(X), (K) The ends are exposed, and the closed polygon is a trefoil. Returns the description of the knot."""
    distance = 20 * int(c.S[-1])
    tips = []
    for end, others, ray in ((c.V[0], c.V[1:], c.rays[0]), (c.V[-1], c.V[:-1], c.rays[1])):
        size = isqrt(dot(ray, ray))
        tip = tuple(end[a] + distance * ray[a] // size for a in range(3))
        tips.append(tip)
        # both the given direction and that of the rounded closing edge expose the end
        for direction in (ray, sub(tip, end)):
            if max(dot(direction, sub(v, end)) for v in others) >= 0:
                failures.append("an end is not exposed")
    # the edge that joins the two tips stays outside the ball of radius 2*S about V[0], which contains the curve
    join, back = sub(tips[1], tips[0]), sub(c.V[0], tips[0])
    a = min(max(Fraction(dot(back, join), dot(join, join)), Fraction(0)), Fraction(1))
    foot = sub(add(tips[0], tuple(a * x for x in join)), c.V[0])
    if dot(foot, foot) < 4 * c.S[-1]**2:
        failures.append("the closing edge comes too near")
    knot = classify([tips[0]] + c.V + [tips[1]])
    if knot["name"] != "trefoil":
        failures.append(f"the knot is not a trefoil: {knot}")
    return knot


def certify(data, max_failures=20):
    """Runs all tests. Returns (report, failures); the curve is certified if there are no failures."""
    try:
        c, failures = Curve(data), []
    except ValueError as error:                # a corner of more than a right angle
        return {"CERTIFIED": False}, [str(error)]
    report = {"edges": c.n, "taper k": f"{c.k} = {float(c.k)}",
              "opening angle, balls (degrees)": 2 * math.degrees(math.asin(c.k / 2)),
              "opening angle, discs (degrees)": 2 * math.degrees(math.atan(c.k / 2)),
              "end-width ratio, at least": float(round_down(c.end_low / c.start)),
              "polygon length": int(c.S[-1] - c.start),
              "curve length, at least": int(c.end_low - c.start),
              "largest corner angle (degrees)": math.degrees(max(c.angle))}
    report["smallest curvature radius / radius needed"] = float(check_curvature(c, failures))
    knot = check_ends_and_knot(c, failures)
    report["knot"] = f"{knot['name']} ({knot['crossings']} crossings, determinant {knot['determinant']}, " \
                     f"{knot['edges']} edges after simplification)"
    if len(failures) < max_failures:
        count, closest = check_pairs(c, failures, max_failures)
        report["pairs of edges"] = ", ".join(f"{v} {name}" for name, v in count.items())
        report["smallest relative gap of a far pair"] = float(closest) if closest is not None else None
    report["CERTIFIED"] = not failures
    return report, failures


def main():
    parser = argparse.ArgumentParser(description="Exact check of a knotted cone (Theorem D).")
    parser.add_argument("curve", help="JSON file with V, E0, E1, s0 and k")
    with open(parser.parse_args().curve) as f:
        report, failures = certify(json.load(f))
    for name, value in report.items():
        print(f"{name}: {value}")
    for text in failures:
        print("FAILED:", text)
    return 0 if report["CERTIFIED"] else 1


if __name__ == "__main__":
    sys.exit(main())
