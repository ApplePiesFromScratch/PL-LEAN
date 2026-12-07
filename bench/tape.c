/* tape.c: our own version. One graph as a tape in post-order; int64 readings; no heap, no float.
   forward: values, then a reading (value, rate) per pin by the diary's rules (add channels; mix for x).
   backward: one sweep from the last node with seed 1; each node sends its seed to its inputs (unchanged through +,
   scaled by the other input's value through x); pins collect. Leaving the int64 alphabet is refused by its own name
   ("overflow"), never wrapped. It is not theta: theta is a ratio with no anchor, overflow is a value outside the
   alphabet.
   With -DCOUNT it prints multiplications done by the forward passes (all pins) and by the backward route (K8). */
#include <stdint.h>
#include <stdio.h>
#include "cases.h"

static int overflow;   /* set when an int64 step would leave the alphabet */
static long long nmul;  /* multiplications done, for the cost reading */
static int64_t addc(int64_t a, int64_t b) { int64_t r; if (__builtin_add_overflow(a, b, &r)) overflow = 1; return r; }
static int64_t mulc(int64_t a, int64_t b) { int64_t r; nmul++; if (__builtin_mul_overflow(a, b, &r)) overflow = 1; return r; }

#define MAXN 256
int main(void) {
  static int64_t val[MAXN], rv[MAXN], rr[MAXN], adj[MAXN];
  long long tot_fwd = 0, tot_back = 0;
  for (int c = 0; c < NCASES; c++) {
    int s = START[c], n = START[c + 1] - s;
    if (n > MAXN) { printf("%d overflow\n", c); continue; }
    overflow = 0;
    nmul = 0;
    for (int k = 0; k < n; k++) {             /* values (counted with the backward route) */
      int o = OP[s + k];
      val[k] = o == 0 ? ENV[c][K[s + k]] : o == 1 ? K[s + k]
             : o == 2 ? addc(val[A[s + k] - s], val[B[s + k] - s]) : mulc(val[A[s + k] - s], val[B[s + k] - s]);
    }
    long long val_muls = nmul; nmul = 0;
    int64_t fr[3], br[3] = {0, 0, 0};
    for (int i = 0; i < 3; i++) {             /* forward: one pass per pin */
      for (int k = 0; k < n; k++) {
        int o = OP[s + k], a = A[s + k] - s, b = B[s + k] - s;
        if (o == 0) { rv[k] = ENV[c][K[s + k]]; rr[k] = K[s + k] == i; }
        else if (o == 1) { rv[k] = K[s + k]; rr[k] = 0; }
        else if (o == 2) { rv[k] = addc(rv[a], rv[b]); rr[k] = addc(rr[a], rr[b]); }
        else { rv[k] = mulc(rv[a], rv[b]); rr[k] = addc(mulc(rr[a], rv[b]), mulc(rv[a], rr[b])); }
      }
      fr[i] = rr[n - 1];
    }
    long long fwd_muls = nmul; nmul = 0;
    for (int k = 0; k < n; k++) adj[k] = 0;   /* backward: one sweep */
    adj[n - 1] = 1;
    for (int k = n - 1; k >= 0; k--) {
      int o = OP[s + k], a = A[s + k] - s, b = B[s + k] - s;
      if (o == 0) br[K[s + k]] = addc(br[K[s + k]], adj[k]);
      else if (o == 2) { adj[a] = addc(adj[a], adj[k]); adj[b] = addc(adj[b], adj[k]); }
#ifdef PLANT   /* planted fault: both inputs scaled by the same value */
      else if (o == 3) { adj[a] = addc(adj[a], mulc(adj[k], val[b])); adj[b] = addc(adj[b], mulc(adj[k], val[b])); }
#else
      else if (o == 3) { adj[a] = addc(adj[a], mulc(adj[k], val[b])); adj[b] = addc(adj[b], mulc(adj[k], val[a])); }
#endif
    }
    tot_fwd += fwd_muls; tot_back += val_muls + nmul;
    if (overflow) { printf("%d overflow\n", c); continue; }
    printf("%d %lld %lld %lld %lld %lld %lld %lld\n", c, (long long)val[n - 1], (long long)fr[0], (long long)fr[1],
           (long long)fr[2], (long long)br[0], (long long)br[1], (long long)br[2]);
  }
#ifdef COUNT
  fprintf(stderr, "multiplications: forward over 3 pins %lld, backward route (values + seeds) %lld\n", tot_fwd, tot_back);
#endif
  (void)tot_fwd; (void)tot_back;
  return 0;
}
