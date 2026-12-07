/* tape_div.c: our own version with division. Each node carries two channels, a numerator N and a denominator D,
   both division-free; a division swaps channels: (a/b) = (Na*Db) over (Da*Nb). Shared nodes, one tape.
   - per division node: if the divisor's N value is 0 the graph refuses ("refuse"), checked where it happens;
   - forward: readings (value, rate) for N and D per pin; the one ratio is read at the end:
       value N over D; rate (N'D - ND') over (D D);
   - backward: one sweep from N's root and one from D's root over the stored channel values.
   Leaving int64 is "overflow", never wrapped. Variants: -DNOCHECK drops the per-node check; -DREDUCE divides each
   node's four channels (N, N', D, D' in that pass) by their gcd (forward only) and prints ratios reduced. */
#include <stdint.h>
#include <stdio.h>
#include "casesdiv.h"

static int over;
static int64_t ad(int64_t a, int64_t b) { int64_t r; if (__builtin_add_overflow(a, b, &r)) over = 1; return r; }
static int64_t mu(int64_t a, int64_t b) { int64_t r; if (__builtin_mul_overflow(a, b, &r)) over = 1; return r; }
static int64_t ng(int64_t a) { if (a == INT64_MIN) over = 1; return -a; }
#ifdef REDUCE
static int64_t g2(int64_t a, int64_t b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { int64_t t = a % b; a = b; b = t; } return a; }
#endif

#define MAXN 256
static int64_t Nv[MAXN], Dv[MAXN], Nr[MAXN], Dr[MAXN], aN[MAXN], aD[MAXN];

/* one forward pass for pin i (i = -1: values only). Returns 0 if a division node refuses. */
static int forward(int c, int i) {
  int s = START[c], n = START[c + 1] - s;
  for (int k = 0; k < n; k++) {
    int o = OP[s + k], a = A[s + k] - s, b = B[s + k] - s;
    if (o == 0) { Nv[k] = ENV[c][K[s + k]]; Dv[k] = 1; Nr[k] = K[s + k] == i; Dr[k] = 0; }
    else if (o == 1) { Nv[k] = K[s + k]; Dv[k] = 1; Nr[k] = 0; Dr[k] = 0; }
    else {
      int64_t na = Nv[a], da = Dv[a], nb = Nv[b], db = Dv[b], ra = Nr[a], sa = Dr[a], rb = Nr[b], sb = Dr[b];
      if (o == 4) {
#ifndef NOCHECK
        if (nb == 0) return 0;
#endif
#ifdef PLANT_DIV   /* planted fault: values swapped, rate channels not */
        int64_t t = nb; nb = db; db = t;
#else
        int64_t t = nb; nb = db; db = t; t = rb; rb = sb; sb = t;   /* a/b = a * (Db over Nb): swap b's channels */
#endif
      }
      if (o == 2) {        /* N = na db + nb da ; D = da db */
        Nv[k] = ad(mu(na, db), mu(nb, da));
        Nr[k] = ad(ad(mu(ra, db), mu(na, sb)), ad(mu(rb, da), mu(nb, sa)));
      } else {             /* mul (and div after the swap): N = na nb ; D = da db */
        Nv[k] = mu(na, nb);
        Nr[k] = ad(mu(ra, nb), mu(na, rb));
      }
      Dv[k] = mu(da, db);
      Dr[k] = ad(mu(sa, db), mu(da, sb));
#ifdef REDUCE
      int64_t g = g2(g2(Nv[k], Dv[k]), g2(Nr[k], Dr[k]));
      if (g > 1) { Nv[k] /= g; Dv[k] /= g; Nr[k] /= g; Dr[k] /= g; }
#endif
    }
  }
  return 1;
}

/* backward: seed one channel of the root, sweep down over stored channel values, collect at pins */
static void backward(int c, int rootN, int64_t g[3]) {
  int s = START[c], n = START[c + 1] - s;
  for (int k = 0; k < n; k++) aN[k] = aD[k] = 0;
  g[0] = g[1] = g[2] = 0;
  if (rootN) aN[n - 1] = 1; else aD[n - 1] = 1;
  for (int k = n - 1; k >= 0; k--) {
    int o = OP[s + k], a = A[s + k] - s, b = B[s + k] - s;
    if (o == 0) { g[K[s + k]] = ad(g[K[s + k]], aN[k]); continue; }   /* D of a pin is the constant 1 */
    if (o == 1) continue;
    int64_t *bN = &aN[b], *bD = &aD[b];
    int64_t nb = Nv[b], db = Dv[b];
    if (o == 4) { int64_t *t = bN; bN = bD; bD = t; int64_t u = nb; nb = db; db = u; }
    if (o == 2) {          /* N = na db + nb da */
      aN[a] = ad(aN[a], mu(aN[k], db)); *bD = ad(*bD, mu(aN[k], Nv[a]));
      *bN = ad(*bN, mu(aN[k], Dv[a])); aD[a] = ad(aD[a], mu(aN[k], nb));
    } else {               /* N = na nb */
      aN[a] = ad(aN[a], mu(aN[k], nb)); *bN = ad(*bN, mu(aN[k], Nv[a]));
    }
    aD[a] = ad(aD[a], mu(aD[k], db)); *bD = ad(*bD, mu(aD[k], Dv[a]));   /* D = da db */
  }
}

int main(void) {
  int refused = 0, overflowed = 0;
  for (int c = 0; c < NCASES; c++) {
    int n = START[c + 1] - START[c];
    over = 0;
    if (n > MAXN) { printf("%d overflow\n", c); overflowed++; continue; }
    if (!forward(c, -1)) { printf("%d refuse\n", c); refused++; continue; }
    int64_t V = Nv[n - 1], W = Dv[n - 1];
    char buf[1024]; int len = sprintf(buf, "%d ok %lld %lld", c, (long long)V, (long long)W);
    int64_t ft[3], fb[3];
    for (int i = 0; i < 3; i++) {
      forward(c, i);
      ft[i] = ad(mu(Nr[n - 1], Dv[n - 1]), ng(mu(Nv[n - 1], Dr[n - 1]))); fb[i] = mu(Dv[n - 1], Dv[n - 1]);
      len += sprintf(buf + len, " %lld %lld", (long long)ft[i], (long long)fb[i]);
    }
#ifndef REDUCE
    forward(c, -1);
    int64_t gN[3], gD[3];
    backward(c, 1, gN); backward(c, 0, gD);
    for (int i = 0; i < 3; i++)
      len += sprintf(buf + len, " %lld %lld", (long long)ad(mu(gN[i], Dv[n - 1]), ng(mu(Nv[n - 1], gD[i]))),
                     (long long)mu(Dv[n - 1], Dv[n - 1]));
#endif
    if (over) { printf("%d overflow\n", c); overflowed++; continue; }
    puts(buf);
  }
  fprintf(stderr, "refused %d, overflow %d\n", refused, overflowed);
  return 0;
}
