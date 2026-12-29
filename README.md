# A five-bit proof for OEIS A403651

[English proof](Proof.md) · [中文证明](Proof.zh.md) · [Lean 4 source](Greedy.lean) · [Prior work](PriorArt.md) · [Verification log](verification.txt)

Start with 1 and 2. Always choose the smallest possible next integer such that for every three consecutive terms $a<b<c$, the number $2(c+b-a)$ never occurs. This is [Hoang Xuan Thanh's A403651](https://oeis.org/A403651).

Let $B(x)$ count selected positive integers **strictly below** $x$. Let $F_0=0$, $F_1=1$, $F_{m+2}=F_{m+1}+F_m$. Put $E(x)=3x-4B(x)$.

## Results checked in Lean

**OEIS cutoff.** For every $m\ge0$,

$$B(12\cdot2^m)=9\cdot2^m-F_m.$$

**A uniform recurrence.** For every positive integer $j$,

$$E(256j)=E(128j)+E(64j).$$

In fact, the relation $E(4x)=E(2x)+E(x)$ holds at **all** positive multiples of $2^d$ if and only if $d\ge6$. The failure at $x=32$ excludes every smaller power of two.

| $x$ | $B(x)$ | $E(x)$ |
|---:|---:|---:|
| 32 | 23 | 4 |
| 64 | 46 | 8 |
| 128 | 94 | 8 |
| 256 | 188 | 16 |

**Every integer cutoff.** Whenever $12\cdot2^m\le x<12\cdot2^{m+1}$,

$$4F_m-2\le E(x)\le4F_{m+1}+3.$$

The real-variable implication for the order of growth is explained in the written proof. The Lean theorem is the exact integer inequality.

**Related result.** The project also recovers $B(100\cdot2^m)=75\cdot2^m-F_{m+3}$, previously supported by Thanh's machine certificate.

## Reproduction

Use Lean 4.19.0 with its bundled Std. No Mathlib or network access is needed once Lean is installed. Run from this directory.

~~~sh
lean --version
lean Greedy.lean
~~~

The Python 3.9+ checker inspects the axiom reports and runs an independent greedy simulation. Set LEAN_EXE to the absolute Lean executable if it is not on PATH.

~~~sh
python verify.py
~~~

To repeat the table comparison, save the [OEIS reference data](https://oeis.org/A403651/b403651.txt) separately and run the following command. For numerical checks alone add the flag --examples-only.

~~~sh
python verify.py --oeis b403651.txt
~~~

The reference data are not redistributed. The local run included this comparison.

## Guide to the formalization

| Lean declarations in GreedyFibonacci | Purpose |
|---|---|
| Next, Blocked, chosen, rule | Consecutive triples and well-founded membership |
| earliest, avoids, odd, small | Greedy minimality, legality, odd terms and initial conditions |
| paired, children | Binary recurrence and both child windows |
| seed_identity, mass_fib | Check on 32 windows followed by induction |
| count_loss, block | Prefix counting and dyadic intervals |
| oeis_A403651, book_cutoff, envelope | Two exact families and all integer cutoffs |
| universal, sharp_values, sharp_stride | Uniform law, counterexample and optimal power-of-two stride |

## Scope

The sequence, OEIS questions and earlier machine certificate are due to Hoang Xuan Thanh. This project presents an AI-assisted proof using five bits and a sharp stride theorem. Historical priority has not been established. The full 37-state spectral problem in Thanh's book is outside the claims here.
