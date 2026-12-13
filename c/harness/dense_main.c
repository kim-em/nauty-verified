/* Dense nauty on one coloured graph, read and reported through the
   verified buffered I/O of nv_io.h.

   Input:  n, then n colours (each >= 0), then the edge count, then each
           edge as two endpoints.
   Output: for each emitted generator, the tag 1 and the n images, in
           emission order; then the tag 2 and the canonical labelling; the
           tag 3 and the n orbit representatives; the tag 4 and the m*n
           setwords of the canonical graph; the tag 5 and the statistics
           numorbits, numgenerators, numnodes, numbadleaves, maxlevel,
           tctotal, canupdates, errstatus.
   The configuration is the one pinned by HexGraphIso: getcanon, caller
   partition, all other options at their defaults. */
#include "nauty.h"
#include "nv_io.h"

static void emit_generator(int count, int *perm, int *orbits, int numorbits,
                           int stabvertex, int n) {
  int op;
  op = nv_put(0, 1);
  op = nv_put_ints(op, perm, n);
  nv_flush(op);
}

int main(void) {
  static DEFAULTOPTIONS_GRAPH(options);
  static char dummyfile;
  statsblk stats;
  long st;
  int op;
  int n, m, i, j, c, maxc, pos, ne;
  int *colour, *lab, *ptn, *orbits;
  graph *g, *canong;

  st = nv_read(0);
  n = (int)st;
  if (n <= 0) { nv_flush(nv_put(0, -1)); return 0; }
  m = SETWORDSNEEDED(n);
  colour = malloc((size_t)n * sizeof(int));
  lab = malloc((size_t)n * sizeof(int));
  ptn = malloc((size_t)n * sizeof(int));
  orbits = malloc((size_t)n * sizeof(int));
  g = malloc((size_t)m * (size_t)n * sizeof(graph));
  canong = malloc((size_t)m * (size_t)n * sizeof(graph));

  maxc = 0;
  st = nv_read_ints(st, colour, n);
  for (i = 0; i < n; ++i) {
    if (colour[i] > maxc) maxc = colour[i];
  }
  st = nv_read(st);
  ne = (int)st;
  EMPTYGRAPH(g, m, n);
  for (i = 0; i < ne; ++i) {
    int a, b;
    st = nv_read(st);
    a = (int)st;
    st = nv_read(st);
    b = (int)st;
    ADDONEEDGE(g, a, b, m);
  }

  /* Cells in increasing colour order, vertices increasing within a cell. */
  pos = 0;
  for (c = 0; c <= maxc; ++c)
    for (j = 0; j < n; ++j)
      if (colour[j] == c) { lab[pos] = j; ptn[pos] = 1; ++pos; }
  for (i = 0; i < n; ++i)
    if (i == n - 1 || colour[lab[i]] != colour[lab[i + 1]]) ptn[i] = 0;

  options.getcanon = TRUE;
  options.defaultptn = FALSE;
  options.userautomproc = emit_generator;
  options.outfile = (FILE *)&dummyfile;  /* never written: writeautoms is off */

  densenauty(g, lab, ptn, orbits, &options, &stats, m, n, canong);

  op = 0;
  op = nv_put(op, 2);
  op = nv_put_ints(op, lab, n);
  op = nv_put(op, 3);
  op = nv_put_ints(op, orbits, n);
  op = nv_put(op, 4);
  for (i = 0; i < m * n; ++i) op = nv_put(op, (long)canong[i]);
  op = nv_put(op, 5);
  op = nv_put(op, stats.numorbits);
  op = nv_put(op, stats.numgenerators);
  op = nv_put(op, (long)stats.numnodes);
  op = nv_put(op, (long)stats.numbadleaves);
  op = nv_put(op, stats.maxlevel);
  op = nv_put(op, (long)stats.tctotal);
  op = nv_put(op, (long)stats.canupdates);
  op = nv_put(op, stats.errstatus);
  nv_flush(op);
  return 0;
}
