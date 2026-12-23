/* Numerical search for steep knotted cones (Table 2 of the paper).

   usage: cone_search START ATTEMPTS SEED OUT [TOLERANCE]

   START and OUT are text files: a line "N k", then N lines "s x y z" (arc length and position of each vertex), then two
   lines with the directions in which the two ends are exposed. The last line printed is "k <taper> determinant <d>";
   k = 0 means that no admissible knotted shape was found. The results are numerical and are not used in any proof.

   A polygon with prescribed arc lengths S[i] at its vertices is a discrete cone tube of taper k if
     (1) its edges have the prescribed lengths S[i+1] - S[i];
     (2) its curvature at S[i] is at most 2/(k S[i]);
     (3) vertices i, j with S[j] - S[i] >= pi k (S[i] + S[j])/4 are at distance at least k (S[i] + S[j])/2;
     (4) each end is the extreme vertex in some direction.
   The program minimises the sum of the squares of the violations. In turn it raises k and shakes the shape, and it accepts
   a new shape if all violations are below TOLERANCE (0.002) and the determinant of the knot is unchanged and not 1. */
#include "common.h"

#define MAX_N 640
#define MAX_DIM (3*MAX_N + 6)               /* 3 coordinates for each vertex, then the two directions */
#define MEMORY 14
#define MAX_CROSSINGS 600

static int N;
static double k, S[MAX_N], violation;       /* violation: the largest violation at the last evaluated shape */

/* ------------------------------------------------------------------------------------------------ penalty function */

static void note(double v) { if (v > violation) violation = v; }

static double edge_lengths(const double *x, double *g, Vec *unit, double *length) {
    const double weight = 20;
    double E = 0;
    for (int i = 0; i < N - 1; i++) {
        double wanted = S[i + 1] - S[i];
        Vec d; sub(x + 3*i + 3, x + 3*i, d);
        length[i] = norm(d) + 1e-12;
        for (int c = 0; c < 3; c++) unit[i][c] = d[c]/length[i];
        double v = (length[i] - wanted)/wanted;
        note(fabs(v));
        E += weight*v*v;
        for (int c = 0; c < 3; c++) { double f = 2*weight*v/wanted*unit[i][c]; g[3*i + 3 + c] += f; g[3*i + c] -= f; }
    }
    return E;
}

static double curvature(double *g, Vec *unit, const double *length) {
    const double weight = 20;
    double E = 0;
    for (int i = 1; i < N - 1; i++) {
        double shorter = fmin(S[i] - S[i - 1], S[i + 1] - S[i]);
        double limit = 2*sin(atan(shorter/(k*S[i])));       /* an arc of radius k S/2 over half of each edge */
        Vec d; sub(unit[i], unit[i - 1], d);
        double size = norm(d) + 1e-15, v = (size - limit)/limit;
        if (v <= 0) continue;
        note(v);
        E += weight*v*v;
        for (int c = 0; c < 3; c++) d[c] *= 2*weight*v/limit/size;
        double along_next = dot(d, unit[i]), along_last = dot(d, unit[i - 1]);
        for (int c = 0; c < 3; c++) {
            double f = (d[c] - along_next*unit[i][c])/length[i], h = (d[c] - along_last*unit[i - 1][c])/length[i - 1];
            g[3*i + 3 + c] += f; g[3*i + c] -= f + h; g[3*i - 3 + c] += h;
        }
    }
    return E;
}

static double distances(const double *x, double *g) {
    const double weight = 4;
    double E = 0;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) {
        double wanted = k*(S[i] + S[j])/2;
        if (S[j] - S[i] < M_PI*wanted/2) continue;
        Vec d; sub(x + 3*j, x + 3*i, d);
        double square = dot(d, d);
        if (square >= wanted*wanted) continue;
        double size = sqrt(square) + 1e-12, v = 1 - size/wanted;
        note(v);
        E += weight*v*v;
        for (int c = 0; c < 3; c++) { double f = -2*weight*v/wanted/size*d[c]; g[3*j + c] += f; g[3*i + c] -= f; }
    }
    return E;
}

static double exposed_ends(const double *x, double *g) {
    const double weight = 4, margin = 0.01;
    double E = 0;
    for (int end = 0; end < 2; end++) {
        int o = end ? N - 1 : 0, b = 3*N + 3*end;
        double size = norm(x + b) + 1e-12;
        Vec n; for (int c = 0; c < 3; c++) n[c] = x[b + c]/size;
        for (int i = 0; i < N; i++) {
            if (i == o) continue;
            double scale = k*(S[i] + S[o])/2;
            Vec d; sub(x + 3*i, x + 3*o, d);
            double height = dot(n, d), v = height/scale + (fabs(S[i] - S[o]) > scale ? margin : 0);
            if (v <= 0) continue;
            note(v - margin);
            E += weight*v*v;
            double a = 2*weight*v/scale;
            for (int c = 0; c < 3; c++) {
                g[3*i + c] += a*n[c]; g[3*o + c] -= a*n[c]; g[b + c] += a*(d[c] - height*n[c])/size;
            }
        }
    }
    return E;
}

static double penalty(const double *x, double *g) {
    static Vec unit[MAX_N];
    static double length[MAX_N];
    memset(g, 0, sizeof(double)*(3*N + 6));
    violation = 0;
    double E = edge_lengths(x, g, unit, length);
    E += curvature(g, unit, length);
    E += distances(x, g);
    return E + exposed_ends(x, g);
}

/* ------------------------------------------------------------------------------- limited-memory quasi-Newton method */

static double inner(const double *a, const double *b, int n) { double z = 0; for (int i = 0; i < n; i++) z += a[i]*b[i]; return z; }

/* Minimises the penalty from x until all violations are below tolerance or nothing improves. */
static void minimise(double *x, int iterations, double tolerance) {
    static double steps[MEMORY][MAX_DIM], changes[MEMORY][MAX_DIM], rho[MEMORY], alpha[MEMORY];
    static double g[MAX_DIM], new_g[MAX_DIM], d[MAX_DIM], new_x[MAX_DIM], scale[MAX_DIM];
    int n = 3*N + 6, stored = 0;
    for (int i = 0; i < n; i++) scale[i] = i < 3*N ? 2e-4*S[i/3]*S[i/3] : 2e-3;      /* natural size of each variable, squared */
    double E = penalty(x, g);
    for (int it = 0; it < iterations && violation >= tolerance; it++) {
        int m = stored < MEMORY ? stored : MEMORY;
        for (int i = 0; i < n; i++) d[i] = -g[i];
        for (int a = 0; a < m; a++) {
            int j = (stored - 1 - a) % MEMORY;
            alpha[j] = rho[j]*inner(steps[j], d, n);
            for (int i = 0; i < n; i++) d[i] -= alpha[j]*changes[j][i];
        }
        double factor = 1;
        if (m) {
            int j = (stored - 1) % MEMORY;
            double z = 0; for (int i = 0; i < n; i++) z += changes[j][i]*changes[j][i]*scale[i];
            factor = 1/(rho[j]*z);
        }
        for (int i = 0; i < n; i++) d[i] *= factor*scale[i];
        for (int a = m - 1; a >= 0; a--) {
            int j = (stored - 1 - a) % MEMORY;
            double beta = rho[j]*inner(changes[j], d, n);
            for (int i = 0; i < n; i++) d[i] += steps[j][i]*(alpha[j] - beta);
        }
        double slope = inner(g, d, n), largest = 0;
        if (slope >= 0) { if (!stored) break; stored = 0; continue; }
        for (int i = 0; i < N; i++) largest = fmax(largest, norm(d + 3*i)/(k*S[i]));  /* move at most 0.15 widths at once */
        double t = largest > 0.15 ? 0.15/largest : 1, new_E = 0;
        int accepted = 0;
        for (int b = 0; b < 25 && !accepted; b++) {
            for (int i = 0; i < n; i++) new_x[i] = x[i] + t*d[i];
            new_E = penalty(new_x, new_g);
            accepted = new_E <= E + 1e-4*t*slope;
            t *= 0.4;
        }
        if (!accepted) { if (!stored) break; stored = 0; continue; }
        int j = stored % MEMORY;
        for (int i = 0; i < n; i++) { steps[j][i] = new_x[i] - x[i]; changes[j][i] = new_g[i] - g[i]; }
        double z = inner(steps[j], changes[j], n), gain = E - new_E;
        if (z > 1e-18) { rho[j] = 1/z; stored++; }
        memcpy(x, new_x, sizeof(double)*n);
        memcpy(g, new_g, sizeof(double)*n);
        E = new_E;
        if (gain < 1e-12*(1 + E)) break;
    }
    penalty(x, g);
}

/* ------------------------------------------------------------------------------------------------ knot determinant */

static const int64_t PRIME = 2147483629;    /* determinants are computed modulo this prime and are far below it */

static int64_t inverse(int64_t b) {
    int64_t r = 1;
    for (int64_t e = PRIME - 2; e; e >>= 1, b = b*b % PRIME) if (e & 1) r = r*b % PRIME;
    return r;
}

/* Determinant of the knot closed far away along the two directions, from one random projection; -1 if it has too many crossings. */
static int64_t knot_determinant(const double *x) {
    static Vec C[MAX_N + 3], Y[MAX_N + 3];
    static double over[MAX_CROSSINGS], under[MAX_CROSSINGS];
    static int64_t A[MAX_CROSSINGS][MAX_CROSSINGS];
    int n = N + 3;
    Vec centre = {0, 0, 0}, normal;
    double far = 0;
    const double *first = x + 3*N, *last = x + 3*N + 3;
    for (int i = 0; i < 3*N; i++) centre[i % 3] += x[i]/N;
    for (int i = 0; i < 3*N; i++) far = fmax(far, 500*fabs(x[i] - centre[i % 3]));
    cross(first, last, normal);
    memcpy(C, x, sizeof(Vec)*N);
    for (int c = 0; c < 3; c++) {
        C[N][c] = x[3*N - 3 + c] + far*last[c]/norm(last);
        C[N + 1][c] = centre[c] + 5*far*normal[c]/(norm(normal) + 1e-12);
        C[N + 2][c] = x[c] + far*first[c]/norm(first);
    }
    double frame[3][3];
    random_frame(frame);
    for (int i = 0; i < n; i++) for (int r = 0; r < 3; r++) Y[i][r] = dot(frame[r], C[i]);

    int m = 0;
    for (int i = 0; i < n; i++) for (int j = i + 2; j < n; j++) {
        if (i == 0 && j == n - 1) continue;
        Vec u, v, w; sub(Y[i + 1], Y[i], u); sub(Y[(j + 1) % n], Y[j], v); sub(Y[j], Y[i], w);
        double D = u[0]*v[1] - u[1]*v[0];
        if (D == 0) continue;
        double a = (w[0]*v[1] - w[1]*v[0])/D, b = (w[0]*u[1] - w[1]*u[0])/D;
        if (a <= 0 || a >= 1 || b <= 0 || b >= 1) continue;
        if (m == MAX_CROSSINGS) return -1;
        int upper = Y[i][2] + a*u[2] > Y[j][2] + b*v[2];
        over[m] = upper ? i + a : j + b;
        under[m++] = upper ? j + b : i + a;
    }
    if (m < 3) return 1;
    for (int r = 0; r < m; r++) {                       /* arcs are numbered by the under-passages before them */
        int arc_in = 0, arc_over = 0;
        for (int i = 0; i < m; i++) { arc_in += under[i] < under[r]; arc_over += under[i] < over[r]; }
        memset(A[r], 0, sizeof(int64_t)*m);
        A[r][arc_over % m] += 2; A[r][arc_in] -= 1; A[r][(arc_in + 1) % m] -= 1;
        for (int c = 0; c < m; c++) A[r][c] = (A[r][c] + PRIME) % PRIME;
    }
    int64_t det = 1;
    for (int c = 0; c < m - 1; c++) {
        int p = c;
        while (p < m - 1 && !A[p][c]) p++;
        if (p == m - 1) return 0;
        if (p != c) {
            for (int j = c; j < m - 1; j++) { int64_t z = A[c][j]; A[c][j] = A[p][j]; A[p][j] = z; }
            det = PRIME - det;
        }
        det = det*A[c][c] % PRIME;
        int64_t inv = inverse(A[c][c]);
        for (int r = c + 1; r < m - 1; r++) {
            if (!A[r][c]) continue;
            int64_t f = A[r][c]*inv % PRIME;
            for (int j = c; j < m - 1; j++) A[r][j] = (A[r][j] + PRIME - f*A[c][j] % PRIME) % PRIME;
        }
    }
    return det < PRIME - det ? det : PRIME - det;
}

/* The determinant if x is admissible and two projections agree on a determinant other than 1; otherwise 0. */
static int64_t knotted(const double *x, double tolerance) {
    if (violation >= tolerance) return 0;
    int64_t d = knot_determinant(x);
    return d > 1 && knot_determinant(x) == d ? d : 0;
}

/* ------------------------------------------------------------------------------------------------ files and search */

static void read_curve(const char *name, double *x) {
    FILE *f = fopen(name, "r");
    int ok = f && fscanf(f, "%d %lf", &N, &k) == 2 && N >= 4 && N <= MAX_N;
    for (int i = 0; ok && i < N; i++) ok = fscanf(f, "%lf %lf %lf %lf", &S[i], x + 3*i, x + 3*i + 1, x + 3*i + 2) == 4;
    for (int i = 0; ok && i < 6; i++) ok = fscanf(f, "%lf", x + 3*N + i) == 1;
    if (!ok) { fprintf(stderr, "cannot read a curve with 4 to %d vertices from %s\n", MAX_N, name); exit(2); }
    fclose(f);
}

static void write_curve(const char *name, const double *x, double taper) {
    FILE *f = fopen(name, "w");
    if (!f) { fprintf(stderr, "cannot write %s\n", name); exit(2); }
    fprintf(f, "%d %.6f\n", N, taper);
    for (int i = 0; i < N; i++) fprintf(f, "%.12g %.12g %.12g %.12g\n", S[i], x[3*i], x[3*i + 1], x[3*i + 2]);
    for (int e = 0; e < 2; e++) fprintf(f, "%.9g %.9g %.9g\n", x[3*N + 3*e], x[3*N + 3*e + 1], x[3*N + 3*e + 2]);
    fclose(f);
}

/* Adds a random displacement that is smooth in log(s) and proportional to the width of the tube. */
static void shake(double *x) {
    double size = 0.24*k*pow(uniform(), 2), range = log(S[N - 1]/S[0]);
    for (int wave = 0; wave < 6; wave++) {
        double phase = 2*M_PI*uniform(), frequency = 2*M_PI*(0.3 + 4*uniform())/range;
        Vec w; for (int c = 0; c < 3; c++) w[c] = gaussian();
        for (int i = 0; i < N; i++) {
            double z = size*S[i]*sin(frequency*log(S[i]/S[0]) + phase);
            for (int c = 0; c < 3; c++) x[3*i + c] += z*w[c];
        }
    }
}

int main(int argc, char **argv) {
    static double x[MAX_DIM], y[MAX_DIM];
    if (argc < 5) { fprintf(stderr, "usage: cone_search START ATTEMPTS SEED OUT [TOLERANCE]\n"); return 2; }
    read_curve(argv[1], x);
    int attempts = atoi(argv[2]);
    seed_random(strtoull(argv[3], 0, 10));
    double tolerance = argc > 5 ? atof(argv[5]) : 0.002;

    double best = 0;                                    /* the taper of the shape x, once one has been found */
    int64_t det = 0;
    for (double first = k; first > 0.004 && !det; first *= 0.95) {
        k = first;
        memcpy(y, x, sizeof y);
        minimise(y, 3000, tolerance);
        if ((det = knotted(y, tolerance))) { best = k; memcpy(x, y, sizeof x); write_curve(argv[4], x, best); }
    }
    double step = 0.012*best;                           /* at most 0.002 for the tapers that occur */
    for (int attempt = 0, failures = 0; det && attempt < attempts; attempt++) {
        memcpy(y, x, sizeof y);
        k = best;
        if (failures >= 2) shake(y);
        k = best + step;
        minimise(y, 2500, tolerance);
        if (knotted(y, tolerance) == det) {
            best = k; failures = 0; step = fmin(1.5*step, 0.012*best);
            memcpy(x, y, sizeof x);
            write_curve(argv[4], x, best);
        } else { failures++; step = fmax(0.6*step, 0.0012*best); }
    }
    printf("k %.5f determinant %lld\n", best, (long long)det);
    return 0;
}
