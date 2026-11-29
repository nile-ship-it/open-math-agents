# Beyond semiprimes: carry-producing almost-prime tuples

Research note; ordinary mathematical proof and finite computation, not kernel-verified and not a solution of Erdős 396. No novelty claim.

## Deterministic sufficient criterion
Fix m>=1 and M divisible by p^((m+1)^2) for every prime p<=2m. Set n=Mt-1. Suppose for every 1<=a<=m, (M/a)t-1 is a squarefree product of r_a>=2 distinct primes, all >2m. For each such prime p, require at least one integer j>=2 such that floor(2n/p^j) is odd. One sufficient, more structured version is to use j=r_a for all primes in form a.

Indeed Legendre's formula gives v_p(B(n)) as a sum over j>=1 of floor(2n/p^j)-2floor(n/p^j). Each summand is 0 or 1, and it equals 1 exactly when floor(2n/p^j) is odd. Every required prime >2m appears exactly once because the shifted factors differ by less than m and their small multiplier a cannot contain it. All small primes are supplied by the verified modulus theorem. Therefore the whole descending product divides B(n).

## Nonempty top-carry ratio boxes for every r>=2
Fix a>=1 and r>=2. Choose lambda strictly between
((2a+1)/(2a))^(1/(r-1))
and
min(((2a+2)/(2a))^(1/(r-1)), 2a/(2a-1)).
This interval is nonempty: the lower endpoint is at most 1+1/(2a), which is strictly less than 2a/(2a-1), and the other upper endpoint is strictly larger by monotonicity.

Take distinct primes p_1,...,p_r with p_1 near X, and the other r-1 primes near lambda X (in fixed relative intervals, as X tends to infinity). Put n=a*product(p_j)+a-1. At the limiting ratios, 2n/p_1^r tends to 2a*lambda^(r-1), strictly between 2a+1 and 2a+2; for each other prime it tends to 2a/lambda, strictly between 2a-1 and 2a. Continuity gives an open box of ratios with the desired odd floors, and the additive offset is negligible for large X. The prime number theorem gives arbitrarily large examples for one form. It does NOT give simultaneous examples of all the shifted forms at a single n.

## Computation
Exact C++ smallest prime factor sieve up to 90,000,000, testing t=1..500,000 for (m,M)=(2,12) and (3,180). These smaller moduli satisfy the local supply conditions (see CompleteRatioCriterion.md). A form is qualifying if its quotient is squarefree, has 2..10 prime factors, and all are greater than 2m. Direct carry checks use exact integer division and remainders. The top test uses floor(2n/p^r) odd at every prime. Individual qualifying forms checked:

m=2: r=2: 403968, r=3: 241047, r=4: 51970, r=5: 3190, r=6: 19.
m=3: r=2: 634746, r=3: 369150, r=4: 78085, r=5: 4835, r=6: 42.
Total 1,787,052. Zero top-test successes that failed the direct carry check.

m=2: 2650 complete direct successes, 51 complete top-carry successes (45 all-semiprime and 6 mixed).
m=3: 263 complete direct successes, 1 complete top-carry success (all-semiprime).

Example m=2, n=130463=283*461 and n-1=2*37*41*43. Required exponents are all 1. Exact binomial valuations for primes 2,283,461,37,41,43 respectively are 14,1,1,1,2,2.

## Exact unresolved implication
Standard simultaneous almost-prime results, e.g. Maynard (https://arxiv.org/abs/1205.4610), bound the total number of prime factors of the tuple. Such a bound does not imply each form is composite, squarefree with at least two primes, nor that every prime meets a specified carry criterion. Even the joint Dickman law for two consecutive integers determines the normalized logarithms of largest prime factors, not all the required carry events, and does not provide arbitrary-length shifted correlations. Neither is enough to establish the existence hypothesis above. The main conjecture remains open.
