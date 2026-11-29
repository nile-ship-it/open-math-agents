# Complete balanced-semiprime ratio criterion

Ordinary mathematical proof, not yet Lean-verified. This is not a complete proof of Erdős 396.

Fix m>=1 and 1<=a<=m. Let p<q be distinct primes, p>4m^2, and n=a*p*q+a-1. Then both p and q divide centralBinom n if and only if floor(2*a*q/p) and floor(2*a*p/q) are odd.

Proof: the units digit of n in either base is a-1, with twice that digit below the prime, hence no carry at the first position. If q>2*a*p, then q^2-2*n=q*(q-2*a*p)-2*(a-1)>0, so q is not supplied. In that case floor(2*a*p/q)=0. Equality q=2*a*p is impossible for distinct primes. Thus we may restrict to q<2*a*p. Now 2*n=2*a*p*q+2*(a-1)<4*a^2*p^2+2*(a-1)<p^3, since p>4*m^2 and 2*(a-1)<p^2. Therefore both primes can generate carries only at their second positions. For b=p or q, a carry at b^2 occurs exactly when floor(2*n/b^2) is odd, since floor(2*n/b^2)-2*floor(n/b^2) is the carry bit. Since b>2*a and p!=q, the rational 2*a*(other prime)/b is not integral, and is at least 1/b below the next integer. The perturbation 2*(a-1)/b^2 is smaller than 1/b, so the floor is unchanged. This proves the criterion.

## Uniform logarithmic measure

Let R_a={r in (1,2a): floor(2ar) and floor(2a/r) are odd}, excluding the rational endpoints (which cannot be ratios of the qualifying distinct primes). On a<r<2a the second floor is always 1. Partition (a,2a) into 2a^2 consecutive intervals of width 1/(2a). Exactly a^2 alternate intervals have first floor odd. The resulting total ordinary length is a/2. Since 1/r>=1/(2a) on the whole region, integral over R_a of dr/r >=1/4 for every a. Thus the allowed logarithmic ratio volume does not collapse as a grows, unlike the original single interval.

If M is divisible by each p^((m+1)^2) for p<=2m, take n=M*t-1 and assume each L_a(t)=(M/a)*t-1=p_a*q_a with distinct p_a<q_a, p_a>4m^2, and q_a/p_a in R_a. The verified small_prime_control_of_modulus covers p<=2m. Each other prime occurs exactly once in the product: it cannot divide a, and it cannot divide two different window factors since their difference is <m. The exact criterion supplies it. Therefore the entire product divides centralBinom n. The admissible linear forms have no finite local obstruction, since t=0 modulo any given prime makes them all -1 modulo that prime. The missing statement is simultaneous balanced semiprime values in every one of these forms; local admissibility does not prove it.

## Exact computational check
C++ smallest-prime-factor sieve up to 90,000,000; t=1..200,000 with m=2, M=12 and t=1..500,000 with m=3, M=180. Both smaller moduli are sufficient by local_window_supply: m=2, p=2,3 and L=2,1; m=3, p=2,3,5 and L=2,2,1 respectively. Tested only semiprime forms with p>4*m^2, p<q. Direct carry count against criterion:
- m=2: 110,942 comparisons, zero disagreements, 3 original and 23 expanded constructions.
- m=3: 420,991 comparisons, zero disagreements, 0 original and 1 expanded construction.
- m=3 example t=14964, n=2693519. Factors: n=1321*2039, n-1=2*691*1949, n-2=3*401*2239. Exact Kummer supplies: p=2 -> 11, p=3 -> 10, all six large primes -> 1 each.

Reference: Goldston, Graham, Pintz and Yildirim, Small gaps between products of two primes, https://arxiv.org/abs/math/0609615. Their results do not imply simultaneous balanced semiprime values for every form of a prescribed tuple. No originality claim.
