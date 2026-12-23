/* Vectors and random numbers shared by the search programs. */
#ifndef COMMON_H
#define COMMON_H
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef double Vec[3];

static inline double dot(const double *a, const double *b) { return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]; }
static inline double norm(const double *a) { return sqrt(dot(a, a)); }
static inline void sub(const double *a, const double *b, double *out) { for (int c = 0; c < 3; c++) out[c] = a[c] - b[c]; }
static inline void copy(const double *a, double *out) { memcpy(out, a, sizeof(Vec)); }
static inline void cross(const double *a, const double *b, double *out) {
    double x = a[1]*b[2] - a[2]*b[1], y = a[2]*b[0] - a[0]*b[2], z = a[0]*b[1] - a[1]*b[0];
    out[0] = x; out[1] = y; out[2] = z;
}
static inline double det3(const double *a, const double *b, const double *c) { Vec n; cross(b, c, n); return dot(a, n); }

/* splitmix64: the same sequence on every machine for a given seed */
static uint64_t random_state;
static inline void seed_random(uint64_t seed) { random_state = seed * 0x9E3779B97F4A7C15ull + 1; }
static inline double uniform(void) {
    uint64_t z = (random_state += 0x9E3779B97F4A7C15ull);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
    return (double)((z ^ (z >> 31)) >> 11) / 9007199254740992.0;
}
static inline double gaussian(void) { double r = sqrt(-2*log(uniform() + 1e-300)); return r*cos(2*M_PI*uniform()); }
static inline int random_below(int n) { return (int)(uniform()*n); }

/* the rows of A become a random orthonormal basis */
static inline void random_frame(double A[3][3]) {
    for (int r = 0; r < 3; r++) {
        for (int c = 0; c < 3; c++) A[r][c] = gaussian();
        for (int s = 0; s < r; s++) { double p = dot(A[r], A[s]); for (int c = 0; c < 3; c++) A[r][c] -= p*A[s][c]; }
        double size = norm(A[r]);
        for (int c = 0; c < 3; c++) A[r][c] /= size;
    }
}
#endif
