# Proof of the counting laws

Let $B(x)$ count terms of A403651 strictly below $x$, and let $E(x)=3x-4B(x)$. Use $F_0=0,F_1=1$ for Fibonacci numbers.

## From the greedy rule to bits

The forbidden output on consecutive terms $a<b<c$ is $2(c+b-a)>c$. Thus a decision at $x$ depends only on earlier choices. Accepting every unblocked positive number yields a legal set, and no legal competitor with the same earlier membership can accept a number it skips. All odds occur, so gaps have size 1 or 2.

Write $b_j$ for the membership bit of $2j$, with $b_0=0$. Then $b_1,\ldots,b_5=1,1,1,0,0$. An obstruction at $2s$ has last term $c=s-1$ or $s-2$, according as the gap between the two terms before $c$ is 1 or 2. For $j\ge3$, put $(u,v,w)=(b_{j-2},b_{j-1},b_j)$. Tracing the preceding terms gives the following exhaustive cases.

| $s$ | $c$ | Required gap | Obstruction exists iff |
|---|---|---:|---|
| $2j$ | $2j-1$ | 1 | $u=1$ or $v=1$ |
| $2j$ | $2j-2$ | 2 | $v=1$ and $u=0$ |
| $2j+1$ | $2j$ | 1 | $v=w=1$ |
| $2j+1$ | $2j-1$ | 2 | $u=v=0$ |

For example, if the last term is $2j-1$, its predecessor is either $2j-2$ when $v=1$, or $2j-3$ otherwise. The former is preceded by an odd integer one step away. In the latter case the preceding gap is one precisely when $u=1$.

Consequently the pair $P(u,v,w)=(b_{2j},b_{2j+1})$ is 10 if $u=v=0$, 00 if $v=w=1$, and 01 otherwise. Direct inspection gives the same rule at $j=2$. The four integers in $[4j,4j+4)$ contain three hits except for output 00, which gives two. With

$$H(q)=\sum_{2\le j<q} b_{j-1}b_j,$$

summing from $B(8)=7$ gives

$$B(4q)+H(q)=3q+1\quad(q\ge2). \tag{1}$$

## A finite identity valid at every depth

Set $S_j=(b_{j-4},\ldots,b_j)$. Given a window $s=abcde$, concatenate the three pairs $P(a,b,c),P(b,c,d),P(c,d,e)$. Call the first and last five bits of this string $L(s)$ and $R(s)$. At $j\ge4$ these are exactly $S_{2j}$ and $S_{2j+1}$ when $s=S_j$.

Put $M_0(abcde)=d\cdot e$ and $M_{r+1}(s)=M_r(L(s))+M_r(R(s))$. Splitting a dyadic interval into its two halves proves

$$H((j+1)2^r)-H(j2^r)=M_r(S_j)\qquad(j\ge4). \tag{2}$$

Here is the entire finite calculation. Directly $M_1=1$ iff $bcd=100$. Subsequent columns do not depend on $e$, since the first four digits of either child are independent of $e$. Lean checks both choices of the last digit separately.

| $abcd$ | $M_1$ | $M_2$ | $M_3$ | $M_4$ | $M_5$ | $M_6$ |
|---|---:|---:|---:|---:|---:|---:|
| 0000 | 0 | 0 | 0 | 0 | 0 | 0 |
| 0001 | 0 | 1 | 0 | 1 | 0 | 1 |
| 0010 | 0 | 0 | 1 | 1 | 3 | 4 |
| 0011 | 0 | 0 | 0 | 0 | 1 | 1 |
| 0100 | 1 | 0 | 1 | 0 | 1 | 1 |
| 0101 | 0 | 0 | 0 | 0 | 0 | 0 |
| 0110 | 0 | 0 | 1 | 1 | 2 | 3 |
| 0111 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1000 | 0 | 0 | 0 | 1 | 1 | 2 |
| 1001 | 0 | 1 | 0 | 2 | 1 | 3 |
| 1010 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1011 | 0 | 1 | 0 | 1 | 1 | 2 |
| 1100 | 1 | 0 | 1 | 0 | 1 | 1 |
| 1101 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1110 | 0 | 0 | 1 | 1 | 2 | 3 |
| 1111 | 0 | 0 | 0 | 0 | 0 | 0 |

Every row satisfies $M_6=M_5+M_4$. The operator $Tf=f\circ L+f\circ R$ preserves addition. Applying it repeatedly proves

$$M_{r+2}=M_{r+1}+M_r\qquad(r\ge4). \tag{3}$$

## Exact counts

The windows from 6 through 11 are 11000, 10000, 00000, 00001, 00010 and 00101. Their aggregate masses for $r=0,\ldots,5$ are $0,1,1,2,3,5$. By (3) the aggregate is $F_r$ for all $r$. Telescoping (2) now gives

$$H(12\cdot2^r)-H(6\cdot2^r)=F_r.$$

Start with $H(6)=2$ to get $H(6\cdot2^r)=F_{r+1}+1$. With $H(3)=1$ this becomes $H(3\cdot2^m)=F_m+1$ for all $m\ge0$. Equation (1) gives the OEIS formula

$$B(12\cdot2^m)=9\cdot2^m-F_m.$$

Also $S_{24}=01010$. The two alternating windows map only to alternating windows, with zero initial mass. Hence $H(25\cdot2^m)=H(24\cdot2^m)=F_{m+3}+1$, recovering Thanh's $B(100\cdot2^m)=75\cdot2^m-F_{m+3}$.

## All cutoffs

For $12\cdot2^m\le x<12\cdot2^{m+1}$ and $q=\lfloor x/4\rfloor$ we have

$$F_m+1\le H(q)\le H(q+1)\le F_{m+1}+1.$$

Now $E(4q)=4H(q)-4$. Moving one, two or three places past $4q$ changes this by $(-1,-2,1)$ for pair 10, by $(3,2,1)$ for 01, or by $(3,2,5)$ for 00. In the last case $H(q+1)=H(q)+1$. Thus

$$4F_m-2\le E(x)\le 4F_{m+1}+3.$$

**Analytic consequence outside the Lean file.** By the Fibonacci closed form, $F_m=\Theta(\varphi^m)$ with $\varphi=(1+\sqrt5)/2$. Since $x$ is comparable to $2^m$, the error has order $x^{\log_2\varphi}$. For the inclusive count $A(N)=B(N+1)$ the deficit $3N/4-A(N)=(E(N+1)-3)/4$ is eventually positive and has this same order. In particular the density tends to $3/4$.

## Sharp dyadic stride

Set $D_m(j)=H(j2^m)-1$ for $j\ge1$. By (2) and (3) the expression $D_{m+2}(j)-D_{m+1}(j)-D_m(j)$ is constant in $j\ge4$ for each $m\ge4$. At $j=6$ it vanishes by the exact counts. The case $j=3$ is also known. For $j=1,2$ use $D_{m+1}(j)=D_m(2j)$ to shift to $j=4$ whenever possible. The two leftover identities follow from $H(16),H(32),H(64),H(128)=3,3,5,7$, obtained by adding the two blocks at 6 and 7 to the known prefix.

Take $m=4$ and use (1). This proves $E(256j)=E(128j)+E(64j)$ for all positive integers $j$. The values $E(32),E(64),E(128)=4,8,8$ violate the analogous relation at 32. Every power of two smaller than 64 divides 32. Thus 64 is the smallest power-of-two stride on whose positive multiples the relation always holds.

See [PriorArt.md](PriorArt.md) for attribution and limits.
