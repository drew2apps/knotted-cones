/* All 3142 lines of a polygonal arc.   usage: lines_of_curve < FILE

   Input: lines "x y z". Output: for each 3142 line, its sign, the four edges and the fractions along them. */
#include "lines.h"

#define MAX_POINTS 2000
#define MAX_LINES 4096

int main(void) {
    static Vec P[MAX_POINTS];
    static Line lines[MAX_LINES];
    int n = 0;
    while (n < MAX_POINTS && scanf("%lf %lf %lf", &P[n][0], &P[n][1], &P[n][2]) == 3) n++;
    int m = lines_3142(P, n, lines, MAX_LINES);
    for (int r = 0; r < m && r < MAX_LINES; r++) {
        printf("%d", lines[r].sign);
        for (int i = 0; i < 4; i++) printf(" %d %.9f", lines[r].edge[i], lines[r].at[i]);
        printf("\n");
    }
    return m > MAX_LINES;
}
