# Balanced semiprime construction for arbitrary block length

Status: sufficient condition established by an elementary argument using Kummer's theorem and the verified local_window_supply theorem. The existence hypothesis is unproved. This is not a solution to Erdős #396 and no originality claim is made.

For a fixed positive integer m, choose M divisible by every prime power p^L for p<=2m, with L=(m+1)^2. Then each a<=m divides M. Let n=M*t-1, t>=1. Assume each linear form L_a(t)=(M/a)*t-1 is a product p_a*q_a of distinct primes exceeding 2m, and
(2a+1)p_a < 2a*q_a,
(2a-1)q_a < 2a*p_a.
Equivalently 1+1/(2a) < q_a/p_a < 1+1/(2a-1).

Then (n-a+1)=a*p_a*q_a. Every small prime is supplied by small_prime_control_of_modulus. A prime greater than 2m appears in at most one factor, exactly once, since it cannot divide a and the two primes in each factor are distinct.

For p=p_a and q=q_a, n=a*p*q+a-1. The first inequality gives 2n>(2a+1)p^2. The second inequality implies a*q < (a+1)*p: indeed 2a/(2a-1) <= (a+1)/a for a>=1. The strict integral inequality (a+1)*p-a*q>=1 implies (a+1)*p^2-n>=p-(a-1)>0. Therefore n lies strictly between (a+1/2)*p^2 and (a+1)*p^2, and Kummer's carry condition holds at p^2.
Likewise 2n>(2a-1)q^2 by the second ratio inequality, and a*q^2-n=a*q*(q-p)-(a-1)>0 since q>p. Therefore n lies strictly between (a-1/2)*q^2 and a*q^2; the carry condition holds at q^2.
This supplies all prime factors of the descending product with their full multiplicities. Hence the entire window divides centralBinom n.

The missing existence theorem: for every m, some t makes all m admissible linear forms balanced semiprimes with the above prescribed ratios and both factors exceeding 2m. This is not a known consequence of small-gap results for E2 numbers (which select subsets of forms and do not guarantee prescribed near-square-root factor ratios). See Goldston–Graham–Pintz–Yildirim, https://arxiv.org/abs/0803.2636. Pomerance's single-factor construction https://www.math.dartmouth.edu/~carlp/catalan5.pdf motivates the approach.

Computational check: exact smallest-prime-factor sieve over t<=200000 for m=2, M=12 (a smaller modulus suffices here by local_window_supply). Individual form counts: 1808 and 447; simultaneous count: 3, at t=8524,41017,101462. Witnesses n=102287,492203,1217543. At n=102287, n=233*439, n-1=2*199*257; v_2(centralBinom n)=11 and the four odd primes each have valuation 1. For m=3, M=180 (also sufficient by local_window_supply), t<=100000, individual counts 852,202,92; one parameter passed first two forms, none passed all three. Finite negative results do not refute the existence hypothesis.
