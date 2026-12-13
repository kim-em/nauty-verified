/* Input and output of the verified harness (c/harness/nv_io.c), over the
   trusted shim's block read and write (nv_sys.h).

   Neither side keeps state in memory. The input cursor st (the position in
   nv_inbuf and the length of its current contents) and the output position
   (the number of bytes waiting in nv_outbuf) are passed in and returned.

   nv_read(st) reads one number and returns the new cursor, with the number,
   as an int, in its low 32 bits. nv_read_ints(st, a, n) reads n numbers into
   a[0..n). The first cursor is 0.

   nv_put(pos, x) appends the decimal form of x and a newline, and returns the
   new position. nv_put_ints(pos, a, n) does the same for a[0..n). Both write
   the waiting bytes out first when the buffer is nearly full. nv_flush(pos)
   writes them out. */
#ifndef NV_IO_H
#define NV_IO_H
long nv_read(long st);
long nv_read_ints(long st, int *a, long n);
int nv_put(int pos, long x);
int nv_put_ints(int pos, int *a, long n);
void nv_flush(int pos);
#endif
