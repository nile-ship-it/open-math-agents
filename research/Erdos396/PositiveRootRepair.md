# Repair of the positive-root factor using balanced prime products

Ordinary mathematical proof, not Lean-verified; no claim of novelty or of a full solution to Erdős 396.

## Statement

For any fixed positive integers a,d and integer r>=2, there exist arbitrarily large squarefree integers S with exactly r prime factors such that S divides B(a*(1+S)^d-1), where B(n)=binomial(2n,n). In particular this completely supplies the factor y-1=S in the expression a*y^d-1, but says nothing automatically about the other factors of y^d-1.

## Proof

Let L=((2a+1)/(2a))^(1/(d*(r-1))) and U=min(((2a+2)/(2a))^(1/(d*(r-1))), (2a/(2a-1))^(1/d)). We have L<U: the first candidate upper endpoint is strictly greater by monotonicity; for the second use 1+1/(2a)<1+1/(2a-1), and r-1>=1. Choose lambda strictly between L and U.

Choose distinct primes p_1,...,p_r with p_1/X tending to 1 and p_j/X tending to lambda for j>=2, as X tends to infinity; the prime number theorem gives this, or fixed sufficiently narrow relative intervals around these ratios suffice. Let S=product_j p_j and n=a*(1+S)^d-1. Then

2*n/p_1^(rd) tends to 2*a*lambda^(d*(r-1)), strictly between 2*a+1 and 2*a+2;
2*n/p_j^(rd) tends to 2*a/lambda^d for j>=2, strictly between 2*a-1 and 2*a.

Thus the floor of each of these quotients is odd for sufficiently large X. By Legendre's formula (or Kummer), floor(2n/p_j^(rd))-2*floor(n/p_j^(rd))=1, so p_j divides B(n). Since the primes are distinct, S divides B(n).

For r=2 the condition reduces to 1+1/(2a)<(q/p)^d<1+1/(2a-1), with a fixed positive margin from the endpoints for the asymptotic argument. This is a nonlinear extension of the balanced-semiprime carry construction, not a proof of simultaneous polynomial almost-prime values.

## Exact computational tests

Python with sympy.primerange and nextprime. Direct carry count for each prime p uses exact integer arithmetic: initialize q=p, C=0, and while q<=2*n, add 1 if 2*(n mod q)>=q and multiply q by p. No floating-point arithmetic is used in carry validation.

Test A: a=1..5, d=2..8, all primes 101<=p<q<6000 with q<2p and (2a+1)*p^d < 2a*q^d and (2a-1)*q^d < 2a*p^d. 163,315 tuples, no prime supply failures. These raw ratio tests include points near the boundary; the proof only claims sufficiently large primes with a fixed interior margin, not a finite guarantee at every endpoint.

Test B: Python random.Random(396); a=1..8, d=2..8, r=2..6, 20 trials each. lambda=(L+U)/2, w=(U-L)/(50*r). X uniformly chosen by randrange(10**7,10**9); choose p_1=nextprime(int(X*(1+uniform(-w,w)))) and p_j=nextprime(int(X*(lambda+uniform(-w,w)))) for j>=2, advancing to nextprime(p_j) until distinct. Test floor(2*n/p_j^(rd)) against [2a+1]+[2a-1]*(r-1) and exact carry supply at each prime. 5,600 tuples, 22,400 individual prime checks, zero disagreements or failures. Example a=1,d=2,r=2,p=64142753,q=84647483, top quotients 3,1; exact carries 2,3. Floating-point values were used only in candidate generation.

## Remaining obstruction

In the simultaneous power-ratio construction X=a*y_a^d_a for every a<=m, the y_a are tied to the same X. The theorem gives infinite independent choices of y_a, but cannot select them simultaneously. Even if every y_a-1 were supplied, the other cyclotomic factors of y_a^d_a-1 would still need full coverage including multiplicity. Existing almost-prime tuple and smooth-number results do not establish this stronger joint condition. No unconditional arbitrary-length witness follows. Prior 24 Lean-verified supporting theorems are unchanged.
