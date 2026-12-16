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
#include "nv_sys.h"

static void emit_generator(int count, int *perm, int *orbits, int numorbits,
                           int stabvertex, int n) {
  int op;
  op = nv_put(0, 1);
  op = nv_put_ints(op, perm, n);
  nv_flush(op);
}

/* nv_read_edges(st, g, m, ne): the edge loop of main, for (i = 0; i < ne; ++i)
   { a = nv_read; b = nv_read; ADDONEEDGE(g, a, b, m); }, with each number read by nv_read's
   fast path (see c/opt/nv_io.c) inline and otherwise by nv_read itself, called on the cursor
   (pos, len). The fast path loads only nv_inbuf[pos .. pos + 11) inside [pos, len), by volatile
   byte loads, never calls nv_sysread and never stores to nv_inbuf; so the nv_sysread calls are
   exactly the original's. Returns the cursor (pos, len) with bits 0..31 zero. */
static long nv_read_edges(long st, graph *g, int m, int ne) {
  unsigned long u, v;
  long pos, len, i;
  int d, j, a, b;
  volatile unsigned char *q;
  u = (unsigned long)st;
  pos = (long)((u >> 32) & 65535UL);
  len = (long)(u >> 48);
  for (j = 0; j < ne; ++j) {
    i = 0;
    if (len - pos >= 12) {
      q = nv_inbuf + pos;
      d = q[0] - 48;
      if ((unsigned int)d <= 9U) {
        v = (unsigned long)d;
        d = q[1] - 48;
        if ((unsigned int)d > 9U) i = 1;
        else {
          v = v * 10 + (unsigned long)d;
            d = q[2] - 48;
            if ((unsigned int)d > 9U) i = 2;
            else {
              v = v * 10 + (unsigned long)d;
                d = q[3] - 48;
                if ((unsigned int)d > 9U) i = 3;
                else {
                  v = v * 10 + (unsigned long)d;
                    d = q[4] - 48;
                    if ((unsigned int)d > 9U) i = 4;
                    else {
                      v = v * 10 + (unsigned long)d;
                        d = q[5] - 48;
                        if ((unsigned int)d > 9U) i = 5;
                        else {
                          v = v * 10 + (unsigned long)d;
                            d = q[6] - 48;
                            if ((unsigned int)d > 9U) i = 6;
                            else {
                              v = v * 10 + (unsigned long)d;
                                d = q[7] - 48;
                                if ((unsigned int)d > 9U) i = 7;
                                else {
                                  v = v * 10 + (unsigned long)d;
                                    d = q[8] - 48;
                                    if ((unsigned int)d > 9U) i = 8;
                                    else {
                                      v = v * 10 + (unsigned long)d;
                                        d = q[9] - 48;
                                        if ((unsigned int)d > 9U) i = 9;
                                        else {
                                          v = v * 10 + (unsigned long)d;
                                            d = q[10] - 48;
                                            if ((unsigned int)d > 9U) i = 10;
                                            else {
                                              v = v * 10 + (unsigned long)d;
                            i = 0;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
      }
    }
    if (i > 0) {
      a = (int)v;
      pos = pos + i + 1;
    } else {
      st = nv_read((long)(((unsigned long)len << 48) | ((unsigned long)pos << 32)));
      a = (int)st;
      u = (unsigned long)st;
      pos = (long)((u >> 32) & 65535UL);
      len = (long)(u >> 48);
    }
    i = 0;
    if (len - pos >= 12) {
      q = nv_inbuf + pos;
      d = q[0] - 48;
      if ((unsigned int)d <= 9U) {
        v = (unsigned long)d;
        d = q[1] - 48;
        if ((unsigned int)d > 9U) i = 1;
        else {
          v = v * 10 + (unsigned long)d;
            d = q[2] - 48;
            if ((unsigned int)d > 9U) i = 2;
            else {
              v = v * 10 + (unsigned long)d;
                d = q[3] - 48;
                if ((unsigned int)d > 9U) i = 3;
                else {
                  v = v * 10 + (unsigned long)d;
                    d = q[4] - 48;
                    if ((unsigned int)d > 9U) i = 4;
                    else {
                      v = v * 10 + (unsigned long)d;
                        d = q[5] - 48;
                        if ((unsigned int)d > 9U) i = 5;
                        else {
                          v = v * 10 + (unsigned long)d;
                            d = q[6] - 48;
                            if ((unsigned int)d > 9U) i = 6;
                            else {
                              v = v * 10 + (unsigned long)d;
                                d = q[7] - 48;
                                if ((unsigned int)d > 9U) i = 7;
                                else {
                                  v = v * 10 + (unsigned long)d;
                                    d = q[8] - 48;
                                    if ((unsigned int)d > 9U) i = 8;
                                    else {
                                      v = v * 10 + (unsigned long)d;
                                        d = q[9] - 48;
                                        if ((unsigned int)d > 9U) i = 9;
                                        else {
                                          v = v * 10 + (unsigned long)d;
                                            d = q[10] - 48;
                                            if ((unsigned int)d > 9U) i = 10;
                                            else {
                                              v = v * 10 + (unsigned long)d;
                            i = 0;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
      }
    }
    if (i > 0) {
      b = (int)v;
      pos = pos + i + 1;
    } else {
      st = nv_read((long)(((unsigned long)len << 48) | ((unsigned long)pos << 32)));
      b = (int)st;
      u = (unsigned long)st;
      pos = (long)((u >> 32) & 65535UL);
      len = (long)(u >> 48);
    }
    ADDONEEDGE(g, a, b, m);
  }
  return (long)(((unsigned long)len << 48) | ((unsigned long)pos << 32));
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
  st = nv_read_edges(st, g, m, ne);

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
