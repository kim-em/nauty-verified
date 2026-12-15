/* nv_read, nv_read_ints, nv_put, nv_put_ints and nv_flush in the verified
   program (see nv_io.h), over the shim's buffers and block calls (nv_sys.h).

   The input cursor st holds the position in nv_inbuf in bits 32..47 and the
   length of nv_inbuf's contents in bits 48..63; nv_read puts the number it
   read in bits 0..31. A number is white space, an optional sign and decimal
   digits; the one byte after it is consumed. */
#include "nv_io.h"
#include "nv_sys.h"

/* Fast path, in nv_read and for each number of nv_read_ints. It applies when
   len - pos >= 12 and nv_inbuf[pos] is a digit. It reads nv_inbuf[pos + k] for k = 0, 1, ...
   up to the first non-digit at pos + i, accumulating v = 10 v + d as the original does.
   If 1 <= i <= 10, the number is taken: its value is v and the new position is pos + i + 1,
   so the terminator byte (any non-digit) is consumed, as in the original. Otherwise the
   original code runs from the unchanged entry state (pos, len, v = 0): when the first byte
   is not a digit (white space, a sign or a bad byte), or when pos..pos+10 are all digits
   (11 or more digits). It may re-read bytes the fast path loaded. Every byte read is in
   [pos, pos + 11), inside [pos, len).
   I/O ASSERTION (constraint (c)): the fast path never calls nv_sysread. So these functions
   make exactly the nv_sysread calls the original makes, with the same arguments, at the
   same points. An eager refill would make the result depend on input after the last
   number, which Tokens leaves arbitrary. Every access to nv_inbuf is a volatile byte load
   at an offset in [pos, len) of the current chunk; there are no stores to nv_inbuf. */
long nv_read(long st) {
  unsigned long u, v;
  long pos, len, i;
  int c, k, d;
  volatile unsigned char *q;
  u = (unsigned long)st;
  pos = (long)((u >> 32) & 65535UL);
  len = (long)(u >> 48);
  /* fast path (see above) */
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
      if (i > 0)
        return (long)(((unsigned long)len << 48) | ((unsigned long)(pos + i + 1) << 32) | (v & 4294967295UL));
    }
  }
  k = 0;
  v = 0;
  for (;;) {
    if (pos == len) {
      len = nv_sysread(nv_inbuf, NV_CAP);
      pos = 0;
      if (len <= 0) nv_fail();
    }
    c = nv_inbuf[pos];
    pos++;
    if (!(c == ' ' || (c >= 9 && c <= 13))) break;
  }
  if (c == '-' || c == '+') {
    k = c == '-';
    if (pos == len) {
      len = nv_sysread(nv_inbuf, NV_CAP);
      pos = 0;
      if (len <= 0) nv_fail();
    }
    c = nv_inbuf[pos];
    pos++;
  }
  if ((unsigned int)(c - '0') > 9U) nv_fail();
  for (;;) {
    v = v * 10 + (unsigned long)(c - '0');
    if (pos == len) {
      len = nv_sysread(nv_inbuf, NV_CAP);
      pos = 0;
      if (len <= 0) { len = 0; break; }
    }
    c = nv_inbuf[pos];
    pos++;
    if ((unsigned int)(c - '0') > 9U) break;
  }
  if (k) v = 0UL - v;
  return (long)(((unsigned long)len << 48) | ((unsigned long)pos << 32) | (v & 4294967295UL));
}

/* nv_read's loop over n numbers, storing each (as an int) in a[j]. */
long nv_read_ints(long st, int *a, long n) {
  unsigned long u, v;
  long pos, len, j, i;
  volatile unsigned char *q;
  int c, k, d;
  u = (unsigned long)st;
  pos = (long)((u >> 32) & 65535UL);
  len = (long)(u >> 48);
  j = 0;
  while (j < n) {
    /* fast path (see above) */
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
        if (i > 0) {
          a[j] = (int)v;
          j++;
          pos = pos + i + 1;
          continue;
        }
      }
    }
    /* slow path: one number, the original code verbatim */
    k = 0;
    v = 0;
    for (;;) {
      if (pos == len) {
        len = nv_sysread(nv_inbuf, NV_CAP);
        pos = 0;
        if (len <= 0) nv_fail();
      }
      c = nv_inbuf[pos];
      pos++;
      if (!(c == ' ' || (c >= 9 && c <= 13))) break;
    }
    if (c == '-' || c == '+') {
      k = c == '-';
      if (pos == len) {
        len = nv_sysread(nv_inbuf, NV_CAP);
        pos = 0;
        if (len <= 0) nv_fail();
      }
      c = nv_inbuf[pos];
      pos++;
    }
    if ((unsigned int)(c - '0') > 9U) nv_fail();
    for (;;) {
      v = v * 10 + (unsigned long)(c - '0');
      if (pos == len) {
        len = nv_sysread(nv_inbuf, NV_CAP);
        pos = 0;
        if (len <= 0) { len = 0; break; }
      }
      c = nv_inbuf[pos];
      pos++;
      if ((unsigned int)(c - '0') > 9U) break;
    }
    if (k) v = 0UL - v;
    a[j] = (int)v;
    j++;
  }
  return (long)(((unsigned long)len << 48) | ((unsigned long)pos << 32));
}

/* The decimal form of x and a newline at nv_outbuf[pos..]: the sign, then
   the len digits of the magnitude w (counted first, then stored from the
   last). At most 21 bytes, so a position above NV_CAP - 24 is written out
   first. */
int nv_put(int pos, long x) {
  unsigned long w, t;
  int len, i;
  if (pos > NV_CAP - 24) {
    nv_syswrite(nv_outbuf, pos);
    pos = 0;
  }
  if (x < 0) {
    nv_outbuf[pos] = '-';
    pos++;
    w = 0UL - (unsigned long)x;
  } else {
    w = (unsigned long)x;
  }
  len = 1;
  t = 10;
  while (len < 19 && w >= t) {
    t = t * 10;
    len++;
  }
  i = pos + len;
  nv_outbuf[i] = '\n';
  do {
    i--;
    nv_outbuf[i] = (unsigned char)('0' + w % 10);
    w = w / 10;
  } while (i > pos);
  return pos + len + 1;
}

/* The decimal text of a[j], a[j+1], ... (each number's digits without leading zeros, then
   '\n') into buf, for numbers in [0, 9999]: it stops before the first a[j+k] outside [0, 9999],
   at j + k = n, or once pos plus the text's length exceeds NV_CAP - 24. Each number is the
   word v, whose low bytes are its text and the rest zero, stored as 8 bytes. Requires
   0 <= j < n, 0 <= a[j] <= 9999, 0 <= pos <= NV_CAP - 24 and buf of NV_CAP bytes; returns
   (k << 32) | len (the count and the text's length). */
long nv_put_core(int *a, long n, long j, long pos, unsigned char *buf) {
  unsigned long w, hi, m, t, v;
  long k, len, z8, b;
  k = 0;
  len = 0;
  for (;;) {
    w = (unsigned long)(long)a[j + k];
    if (w > 9999UL) break;
    hi = (w * 5243UL) >> 19;
    m = (w << 16) + hi - hi * 6553600UL;
    t = ((m * 103UL) >> 10) & 0x000F000FUL;
    v = (m << 8) + t - t * 2560UL;
    z8 = 8 * ((w < 1000UL) + (w < 100UL) + (w < 10UL));
    v = (v + 0x0A30303030UL) >> z8;
    for (b = 0; b < 8; b++)
      buf[len + b] = (unsigned char)(v >> (8 * b));
    len = len + 5 - z8 / 8;
    k++;
    if (pos + len > NV_CAP - 24) break;
    if (j + k >= n) break;
  }
  return (k << 32) | len;
}

static unsigned char nv_pis[NV_CAP];

/* nv_put's body for each of a[0..n); runs of numbers in [0, 9999] go through nv_put_core
   and are copied from nv_pis into nv_outbuf, one volatile byte store per byte. */
int nv_put_ints(int pos, int *a, long n) {
  unsigned long w, t;
  int len, i;
  long x, j, r, m;
  volatile unsigned char *o;
  unsigned char *p, *e;
  j = 0;
  while (j < n) {
    x = a[j];
    if (pos > NV_CAP - 24) {
      nv_syswrite(nv_outbuf, pos);
      pos = 0;
    }
    if ((unsigned long)x <= 9999UL) {
      r = nv_put_core(a, n, j, (long)pos, nv_pis);
      m = r & 4294967295L;
      j = j + (r >> 32);
      o = nv_outbuf + pos;
      p = nv_pis;
      e = nv_pis + (m & ~3L);
      while (p < e) {
        o[0] = p[0];
        o[1] = p[1];
        o[2] = p[2];
        o[3] = p[3];
        o = o + 4;
        p = p + 4;
      }
      e = nv_pis + m;
      while (p < e) {
        *o = *p;
        o++;
        p++;
      }
      pos = (int)(pos + m);
      continue;
    }
    if (x < 0) {
      nv_outbuf[pos] = '-';
      pos++;
      w = 0UL - (unsigned long)x;
    } else {
      w = (unsigned long)x;
    }
    len = 1;
    t = 10;
    while (len < 19 && w >= t) {
      t = t * 10;
      len++;
    }
    i = pos + len;
    nv_outbuf[i] = '\n';
    do {
      i--;
      nv_outbuf[i] = (unsigned char)('0' + w % 10);
      w = w / 10;
    } while (i > pos);
    pos = pos + len + 1;
    j++;
  }
  return pos;
}

void nv_flush(int pos) {
  if (pos > 0) nv_syswrite(nv_outbuf, pos);
}
