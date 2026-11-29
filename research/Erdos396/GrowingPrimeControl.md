# Growing-prime control in a power-ratio family

Research note (ordinary mathematical argument; not Lean-verified). This is not a solution to Erdős 396. No originality claim.

Fix a positive window length m and positive integers C,D, with C>m. Require that C is divisible by D and by every p^((m+1)^2) for primes p<=2m. Such a C is compatible with simultaneous_power_ratios by including D and these prime powers in the prescribed modulus, and taking a common multiple D of the chosen exponents. Put n(t)=C*t^D-1, t>=1. All small primes p<=2m are covered by small_prime_control_of_modulus (already verified).

Claim: for every eta>0 there is delta>0 such that for all sufficiently large T, at least (1-eta)T integers 1<=t<=T satisfy the full window's prime valuation inequalities for every prime p<=T^delta. This is a growing prime bound, not full divisibility.

Proof. If p>2m divides C, it cannot divide any C*t^D-i, 1<=i<=m. Otherwise p does not divide D. The congruence C*t^D=i mod p has at most D roots, all units, and the derivative D*C*t^(D-1) is nonzero at each. Each root lifts uniquely to a root for every specified target congruent to i mod p, modulo p^J (elementary Hensel lifting). Thus within each root class, the higher J-1 base-p digits of n(t) are jointly uniform over residues modulo p^J.

Set J=floor(log T/log p), choose delta<=1/16, and let a=ceil(J/8). Each residue class modulo p^j for j<=J is hit at most 2T/p^j times by 1<=t<=T. For each i the proportion with v_p(n(t)-(i-1))>=a is at most 2D/p^a. If the valuation is smaller than a, the demand at p is at most J/8 (p>2m divides at most one factor). Every digit >=ceil(p/2) generates a carry, whatever the incoming carry. If H counts such digits among the J-1 higher digits, a failure requires H<J/8. For independent uniform digits the high-digit probability r=(p-1)/(2p)>=1/3. Markov's inequality gives
P(H<J/8) <= 2^(J/8)*(1-r/2)^(J-1) <= (6/5)*exp(-cJ),
c=log(6/5)-log(2)/8>0.
Multiplying by the at most D root classes and the residue counting factor 2, then summing over i, bounds the fraction of failures at p by
2mD/p^a + (12/5)mD*exp(-cJ)/p.

Sum over p<=T^delta. The first sum tends to zero by dominated convergence (a>=2, a tends to infinity for every fixed p). For the second, partition p into bands T^(delta/2^(j+1)) < p <= T^(delta/2^j), j>=0. The sum of reciprocal primes in each band is bounded by an absolute constant, by the standard Mertens bound for reciprocal primes (the bottom band can be truncated at 2). On each band J>=2^j/delta-1. Hence the limsup of the fraction of bad parameters is O(mD*exp(-c/delta)) as delta tends to zero. Choose delta small enough to make this < eta. End proof.

Remaining obstruction: the algebraic smoothness bound on C*t^D-i does not generally imply that every prime factor is <=T^delta for this small delta. No joint distribution theorem for the remaining primes is established here. The new claim is not a sufficient unconditional existence argument for the full problem.

## Exact computational checks
A small instance uses m=2, C=47775744=16*12^6, D=6. It has the perfect-power ratios X=y_1^2=2*y_2^3, and the modulus 12 suffices for the local small-prime budgets (this instance does not use the larger uniform modulus in the claim).

At t=1, n=47775743; 6911 divides n and 83233 divides n-1. Both have zero carry supply. This explicitly disproves automatic full divisibility from the ratio construction.

For t=1..20000, tested all primes up to 97 using exact integer arithmetic and Kummer carry counts, against valuations of n and n-1. Numbers of parameters with any failure up to each cutoff:
5: 0; 11: 0; 23: 0; 47: 3; 97: 7.
The tests do not check primes above 97 or prove the asymptotic claim.

Reference: Ford and Konyagin, Divisibility of the central binomial coefficient, arXiv:1909.03903, Section 2 (related digit-counting argument for unrestricted integers).
