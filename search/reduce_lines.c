/* Tries to remove the 3142 lines of a knotted polygon by random deformations (section 7 of the paper).

   usage: reduce_lines KNOT MOVES SEED          KNOT: trefoil, figure-eight, 8_2 or trefoil+figure-eight

   The knot is a closed polygon that is cut open at a vertex P[0], which stays its extreme point in a fixed direction, so
   the ends of the arc are exposed. A move shifts one vertex inside a fixed ball and is allowed only if no edge is crossed. It is accepted if
   the number of lines does not grow, and sometimes if it grows. At every step the signed number of lines is compared with
   the second Conway coefficient c2 of the knot. Numerical evidence only. */
#include "lines.h"

#define MAX_POINTS 601
#define MAX_LINES 4096

static const struct { const char *name; int strands, length, braid[12]; } KNOTS[] = {
    {"trefoil", 2, 3, {1, 1, 1}},
    {"figure-eight", 3, 4, {1, -2, 1, -2}},
    {"8_2", 3, 8, {1, 1, 1, 1, 1, -2, 1, -2}},
    {"trefoil+figure-eight", 4, 7, {1, 1, 1, 2, -3, 2, -3}},
};

static const Vec EXPOSED = {1, 0.1, 0.05};
static double radius;                       /* of the ball that contains the polygon */

/* The closed braid around the z-axis as a polygon with slightly disturbed vertices. Returns the number of vertices. */
static int closed_braid(const int *braid, int length, Vec *P) {
    const int pieces = 2;
    int n = 0, strand = 0;
    do for (int i = 0; i < length; i++) {
        int g = abs(braid[i]) - 1, side = braid[i] > 0 ? 1 : -1, next = strand, height = 0;
        if (strand == g) { next = g + 1; height = side; } else if (strand == g + 1) { next = g; height = -side; }
        for (int q = 0; q < pieces; q++) {
            double u = (double)q/pieces, r = 2 + strand + (next - strand)*u, angle = 2*M_PI*(i + u)/length;
            P[n][0] = r*cos(angle); P[n][1] = r*sin(angle); P[n][2] = 0.6*height*sin(M_PI*u);
            for (int c = 0; c < 3; c++) P[n][c] += 0.02*gaussian();
            n++;
        }
        strand = next;
    } while (strand != 0);
    return n;
}

/* Whether the segment pq meets the triangle abc (with a small margin). */
static int meets_triangle(const double *p, const double *q, const double *a, const double *b, const double *c) {
    Vec u, v, n, pa, qa, w;
    sub(b, a, u); sub(c, a, v); cross(u, v, n); sub(p, a, pa); sub(q, a, qa);
    double hp = dot(pa, n), hq = dot(qa, n);
    if (hp*hq > 0) return 0;
    for (int i = 0; i < 3; i++) w[i] = pa[i] + hp/(hp - hq)*(qa[i] - pa[i]);
    double uu = dot(u, u), uv = dot(u, v), vv = dot(v, v), wu = dot(w, u), wv = dot(w, v), D = uv*uv - uu*vv;
    double s = (uv*wv - vv*wu)/D, t = (uv*wu - uu*wv)/D;
    return s >= -1e-9 && t >= -1e-9 && s + t <= 1 + 1e-9;
}

/* Removes vertices of the closed polygon where this crosses no edge. */
static int simplify(Vec *P, int n) {
    for (int rep = 0; rep < 400; rep++) {
        int m = n - 1, i = 1 + random_below(n - 2), before = i - 1, after = (i + 1) % m, blocked = 0;
        for (int j = 0; j < m && !blocked; j++) {
            int j2 = (j + 1) % m;
            if (j == before || j == i || j == after || j2 == before) continue;
            blocked = meets_triangle(P[j], P[j2], P[before], P[i], P[after]);
        }
        if (!blocked && n > 5) { memmove(P[i], P[i + 1], sizeof(Vec)*(n - 1 - i)); n--; }
    }
    return n;
}

/* Whether vertex i can move to q inside the ball without crossing an edge and without hiding the ends. */
static int allowed(Vec *P, int n, int i, const double *q) {
    int m = n - 1, before = (i + m - 1) % m, after = (i + 1) % m;
    if (norm(q) > radius) return 0;
    if (i == 0) { for (int j = 1; j < m; j++) if (dot(P[j], EXPOSED) >= dot(q, EXPOSED) - 0.02) return 0; }
    else if (dot(q, EXPOSED) >= dot(P[0], EXPOSED) - 0.02) return 0;
    for (int j = 0; j < m; j++) {
        int j2 = (j + 1) % m;
        if (j == before || j == i) continue;
        if (j2 != before && meets_triangle(P[j], P[j2], P[before], P[i], q)) return 0;
        if (j != after && meets_triangle(P[j], P[j2], P[after], P[i], q)) return 0;
    }
    return 1;
}

static int count(Vec *P, int n, int *signed_count) {
    static Line lines[MAX_LINES];
    int m = lines_3142(P, n, lines, MAX_LINES);
    if (m > MAX_LINES) { fprintf(stderr, "too many lines\n"); exit(2); }
    *signed_count = 0;
    for (int i = 0; i < m; i++) *signed_count += lines[i].sign;
    return m;
}

int main(int argc, char **argv) {
    static Vec Q[MAX_POINTS], P[MAX_POINTS];
    int knot = -1;
    for (int i = 0; argc == 4 && i < 4; i++) if (!strcmp(argv[1], KNOTS[i].name)) knot = i;
    if (knot < 0) { fprintf(stderr, "usage: reduce_lines trefoil|figure-eight|8_2|trefoil+figure-eight MOVES SEED\n"); return 2; }
    int moves = atoi(argv[2]);
    seed_random(strtoull(argv[3], 0, 10));

    int m = closed_braid(KNOTS[knot].braid, KNOTS[knot].length, Q), top = 0;
    for (int i = 1; i < m; i++) if (dot(Q[i], EXPOSED) > dot(Q[top], EXPOSED)) top = i;
    for (int i = 0; i <= m; i++) copy(Q[(top + i) % m], P[i]);
    for (int i = 0; i < m; i++) radius = fmax(radius, 1.2*norm(Q[i]));
    int n = simplify(P, m + 1), c2 = second_conway_coefficient(P, n), signed_count;
    int lines = count(P, n, &signed_count), fewest = lines, accepted = 0, disagreements = signed_count != c2;
    printf("%s: %d vertices, c2 = %d, %d lines at the start\n", KNOTS[knot].name, n - 1, c2, lines);

    for (int move = 0; move < moves && fewest > 0; move++) {
        int i = random_below(n - 1);
        double size = 1.5*pow(uniform(), 3);
        Vec old, q;
        copy(P[i], old);
        for (int c = 0; c < 3; c++) q[c] = old[c] + size*gaussian();
        if (!allowed(P, n, i, q)) continue;
        copy(q, P[i]);
        if (i == 0) copy(q, P[n - 1]);
        int new_lines = count(P, n, &signed_count);
        disagreements += signed_count != c2;
        if (new_lines <= lines || uniform() < exp((lines - new_lines)/0.4)) {
            lines = new_lines; accepted++;
            if (lines < fewest) fewest = lines;
        } else {
            copy(old, P[i]);
            if (i == 0) copy(old, P[n - 1]);
        }
    }
    printf("after %d accepted moves: fewest lines %d, c2 = %d, signed count different from c2 in %d cases\n",
           accepted, fewest, second_conway_coefficient(P, n), disagreements);
    return 0;
}
