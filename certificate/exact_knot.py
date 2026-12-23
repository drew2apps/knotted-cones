"""Exact recognition of small knots from a closed polygon with integer vertices.

1. simplify    removes a vertex b with neighbours a, c whenever no other edge meets the triangle abc.
               Each removal is an isotopy, so the knot type does not change.
2. crossings   projects the polygon along a random integer direction and finds all crossings with fractions.
3. determinant computes the knot determinant from the crossings (minor of the colouring matrix).

A knot with a diagram of three crossings and determinant 3 is a trefoil. Other knots are reported by their determinant
only. No floating-point number is used. Only the Python standard library is needed.
"""
import random
from fractions import Fraction


# ---------------------------------------------------------------------------------------------- vectors

def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def sign(x):
    return (x > 0) - (x < 0)


def orientation(a, b, c, d):
    """Sign of the volume of the tetrahedron abcd; 0 if the four points lie in a plane."""
    return sign(dot(cross(sub(b, a), sub(c, a)), sub(d, a)))


# ---------------------------------------------------------------------------------------------- triangle moves

def may_meet_triangle(p, q, a, b, c):
    """False only if the segment pq certainly misses the closed triangle abc; degenerate cases count as meeting."""
    side_p, side_q = orientation(a, b, c, p), orientation(a, b, c, q)
    if side_p == side_q != 0:
        return False
    if side_p == 0 or side_q == 0:
        return True
    around = {orientation(p, q, a, b), orientation(p, q, b, c), orientation(p, q, c, a)}
    return not (1 in around and -1 in around)


def removable(P, i):
    """Whether vertex i can be removed without passing through another edge."""
    m = len(P)
    before, after = (i - 1) % m, (i + 1) % m
    a, b, c = P[before], P[i], P[after]
    if cross(sub(b, a), sub(c, a)) == (0, 0, 0):
        return dot(sub(b, a), sub(c, b)) > 0           # b lies on the segment ac
    for s in range(m):
        e = (s + 1) % m
        if s in (before, i) or (s, e) == (after, before):
            continue
        if s == after:                                 # the edge that leaves c
            if orientation(a, b, c, P[e]) == 0:
                return False
        elif e == before:                              # the edge that enters a
            if orientation(a, b, c, P[s]) == 0:
                return False
        elif may_meet_triangle(P[s], P[e], a, b, c):
            return False
    return True


def simplify(P):
    """Removes vertices as long as possible."""
    P, changed = list(P), True
    while changed and len(P) > 3:
        changed, i = False, 0
        while i < len(P) and len(P) > 3:
            if removable(P, i):
                P.pop(i)
                changed = True
            else:
                i += 1
    return P


# ---------------------------------------------------------------------------------------------- diagrams

def crossings(P, seed):
    """The crossings of one projection as (i, a, j, b, over), or None if the projection is degenerate.

    Edge i at parameter a crosses edge j at parameter b; over says whether edge i is the upper one.
    """
    rng = random.Random(seed)
    M = [tuple(rng.randint(-999, 999) for _ in range(3)) for _ in range(3)]
    if dot(cross(M[0], M[1]), M[2]) <= 0:
        return None
    Y = [tuple(dot(row, p) for row in M) for p in P]
    m, found = len(Y), []
    for i in range(m):
        for j in range(i + 2, m):
            if i == 0 and j == m - 1:
                continue
            p, p2, q, q2 = Y[i], Y[(i + 1) % m], Y[j], Y[(j + 1) % m]
            u, v, w = (p2[0] - p[0], p2[1] - p[1]), (q2[0] - q[0], q2[1] - q[1]), (q[0] - p[0], q[1] - p[1])
            D = u[0] * v[1] - u[1] * v[0]
            if D == 0:
                return None
            a, b = Fraction(w[0] * v[1] - w[1] * v[0], D), Fraction(w[0] * u[1] - w[1] * u[0], D)
            if a in (0, 1) or b in (0, 1):
                return None
            if 0 < a < 1 and 0 < b < 1:
                height_i, height_j = p[2] + a * (p2[2] - p[2]), q[2] + b * (q2[2] - q[2])
                if height_i == height_j:
                    return None
                found.append((i, a, j, b, height_i > height_j))
    return found


def determinant(diagram):
    """The knot determinant: a minor of the matrix with rows 2*(over arc) - (arc in) - (arc out)."""
    n = len(diagram)
    if n < 3:
        return 1
    passages = []                                       # all passages through crossings, in order along the knot
    for c, (i, a, j, b, over) in enumerate(diagram):
        passages += [(i + a, c, over), (j + b, c, not over)]
    A, arc, rows = [[Fraction(0)] * n for _ in range(n)], 0, [[0, 0, 0] for _ in range(n)]
    for _, c, over in sorted(passages):
        if over:
            rows[c][0] = arc
        else:
            rows[c][1], arc = arc, (arc + 1) % n
            rows[c][2] = arc
    for c, (top, arc_in, arc_out) in enumerate(rows):
        A[c][top] += 2
        A[c][arc_in] -= 1
        A[c][arc_out] -= 1

    A = [row[:-1] for row in A[:-1]]
    m, det = n - 1, Fraction(1)
    for c in range(m):
        pivot = next((r for r in range(c, m) if A[r][c] != 0), None)
        if pivot is None:
            return 0
        if pivot != c:
            A[c], A[pivot], det = A[pivot], A[c], -det
        det *= A[c][c]
        for r in range(c + 1, m):
            f = A[r][c] / A[c][c]
            if f:
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return abs(int(det))


# ---------------------------------------------------------------------------------------------- recognition

def classify(P, projections=400):
    """Names the knot of the closed polygon P if it is recognised as an unknot or a trefoil."""
    R = simplify(P)
    if len(R) <= 5:                                     # every polygon with at most five edges is unknotted
        return {"name": "unknot", "crossings": 0, "determinant": 1, "edges": len(R)}
    best, determinants = None, set()
    for seed in range(projections):
        diagram = crossings(R, seed)
        if diagram is None:
            continue
        if seed < 8:
            determinants.add(determinant(diagram))
        if best is None or len(diagram) < len(best):
            best = diagram
        if len(best) <= 3 and seed > 8:
            break
    det = determinant(best)
    if determinants - {det}:
        raise ArithmeticError("two projections give different determinants")
    if len(best) <= 2:
        name = "unknot"
    elif det == 3 and len(best) == 3:
        name = "trefoil"
    else:
        name = "knotted, type not determined" if det != 1 else "not determined"
    return {"name": name, "crossings": len(best), "determinant": det, "edges": len(R)}
