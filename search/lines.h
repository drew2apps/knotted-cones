/* 3142 lines of a polygonal arc, and the invariant c2 of the knot. */
#ifndef LINES_H
#define LINES_H
#include "common.h"

#define MAX_CROSSINGS 20000

typedef struct { int edge[4]; double at[4]; int sign; } Line;  /* point i lies on edge[i] at the fraction at[i] */

/* Lines that meet the four edges in their interiors, as fractions along the edges. Returns their number (0, 1 or 2). */
static int common_transversals(Vec *P, const int *edge, double out[2][4]) {
    Vec p[4], d[4];
    for (int i = 0; i < 4; i++) { copy(P[edge[i]], p[i]); sub(P[edge[i] + 1], P[edge[i]], d[i]); }
    /* The line through p0 + s d0 and p1 + t d1 meets edge 2 (or 3) if a s t + b s + c t + e = 0. */
    double C[2][4];
    for (int m = 0; m < 2; m++) {
        double F[2][2];
        for (int s = 0; s < 2; s++) for (int t = 0; t < 2; t++) {
            Vec x, y, u, w;
            for (int c = 0; c < 3; c++) { x[c] = p[0][c] + s*d[0][c]; y[c] = p[1][c] + t*d[1][c]; }
            sub(y, x, u); sub(p[2 + m], x, w);
            F[s][t] = det3(u, d[2 + m], w);
        }
        C[m][0] = F[1][1] - F[1][0] - F[0][1] + F[0][0];
        C[m][1] = F[1][0] - F[0][0]; C[m][2] = F[0][1] - F[0][0]; C[m][3] = F[0][0];
    }
    double *A = C[0], *B = C[1];
    double q2 = B[1]*A[0] - B[0]*A[1], q1 = B[1]*A[2] + B[3]*A[0] - B[0]*A[3] - B[2]*A[1], q0 = B[3]*A[2] - B[2]*A[3];
    double disc = q1*q1 - 4*q2*q0;
    if (disc <= 0) return 0;
    double z = -0.5*(q1 + (q1 > 0 ? sqrt(disc) : -sqrt(disc))), root[2] = {z/q2, q0/z};
    int found = 0;
    for (int r = 0; r < 2; r++) {
        double s = root[r];
        if (!(s > 0 && s < 1)) continue;
        double da = A[0]*s + A[2], db = B[0]*s + B[2], size_a = 0, size_b = 0;
        for (int c = 0; c < 4; c++) { size_a += fabs(A[c]); size_b += fabs(B[c]); }
        double t = fabs(da)*size_b > fabs(db)*size_a ? -(A[1]*s + A[3])/da : -(B[1]*s + B[3])/db;
        if (!(t > 0 && t < 1)) continue;
        Vec x, y, u;
        for (int c = 0; c < 3; c++) { x[c] = p[0][c] + s*d[0][c]; y[c] = p[1][c] + t*d[1][c]; }
        sub(y, x, u);
        out[found][0] = s; out[found][1] = t;
        int ok = 1;
        for (int m = 2; m < 4 && ok; m++) {
            Vec n, w, h; sub(x, p[m], w); cross(d[m], u, n); cross(w, u, h);
            double v = dot(h, n)/dot(n, n);
            ok = v > 0 && v < 1;
            out[found][m] = v;
        }
        found += ok;
    }
    return found;
}

/* All lines that meet the arc P[0..n-1] in four points whose order on the line is 3, 1, 4, 2. Stores at most room of them. */
static int lines_3142(Vec *P, int n, Line *store, int room) {
    int found = 0, e[4];
    for (e[0] = 0; e[0] < n - 1; e[0]++) for (e[1] = e[0] + 1; e[1] < n - 1; e[1]++)
    for (e[2] = e[1] + 1; e[2] < n - 1; e[2]++) for (e[3] = e[2] + 1; e[3] < n - 1; e[3]++) {
        double at[2][4];
        int m = common_transversals(P, e, at);
        for (int r = 0; r < m; r++) {
            Vec x[4], d[4], v, w;
            for (int i = 0; i < 4; i++) {
                sub(P[e[i] + 1], P[e[i]], d[i]);
                for (int c = 0; c < 3; c++) x[i][c] = P[e[i]][c] + at[r][i]*d[i][c];
            }
            sub(x[1], x[0], v);                             /* position on the line: point 1 at 0, point 2 at 1 */
            sub(x[2], x[0], w); double third = dot(w, v)/dot(v, v);
            sub(x[3], x[0], w); double fourth = dot(w, v)/dot(v, v);
            if (!(third < 0 && 0 < fourth && fourth < 1)) continue;
            if (found < room) {
                Line *line = &store[found];
                memcpy(line->edge, e, sizeof line->edge);
                memcpy(line->at, at[r], sizeof line->at);
                double D = (1 - third)*fourth*det3(v, d[0], d[2])*det3(v, d[1], d[3])
                         - third*(1 - fourth)*det3(v, d[1], d[2])*det3(v, d[0], d[3]);
                line->sign = D > 0 ? 1 : -1;
            }
            found++;
        }
    }
    return found;
}

/* The second Conway coefficient of the closed polygon P[0..n-1], P[n-1] = P[0], from one random projection. */
static inline int second_conway_coefficient(Vec *P, int n) {
    static double over[MAX_CROSSINGS], under[MAX_CROSSINGS];
    static int sign[MAX_CROSSINGS];
    double f[3][3];
    random_frame(f);
    if (det3(f[0], f[1], f[2]) < 0) for (int c = 0; c < 3; c++) f[2][c] = -f[2][c];
    int m = 0, sum = 0;
    for (int i = 0; i < n - 1; i++) for (int j = i + 2; j < n - 1; j++) {
        if (i == 0 && j == n - 2) continue;
        Vec u, v, w; sub(P[i + 1], P[i], u); sub(P[j + 1], P[j], v); sub(P[j], P[i], w);
        double D = dot(f[0], u)*dot(f[1], v) - dot(f[1], u)*dot(f[0], v);
        double a = (dot(f[0], w)*dot(f[1], v) - dot(f[1], w)*dot(f[0], v))/D;
        double b = (dot(f[0], w)*dot(f[1], u) - dot(f[1], w)*dot(f[0], u))/D;
        if (!(a > 0 && a < 1 && b > 0 && b < 1)) continue;
        if (m == MAX_CROSSINGS) { fprintf(stderr, "too many crossings\n"); exit(2); }
        int upper = dot(f[2], P[i]) + a*dot(f[2], u) > dot(f[2], P[j]) + b*dot(f[2], v);
        over[m] = upper ? i + a : j + b; under[m] = upper ? j + b : i + a;
        sign[m++] = (D > 0) == upper ? 1 : -1;
    }
    for (int i = 0; i < m; i++) for (int j = 0; j < m; j++)     /* Gauss diagram formula of Polyak and Viro */
        if (over[i] < under[j] && under[j] < under[i] && under[i] < over[j]) sum += sign[i]*sign[j];
    return sum;
}
#endif
