import Mathlib

/-!
Auxiliary research for Erdős 396. Not a solution to the conjecture.
Signed polynomial carry criteria and a prime-power block extension.
The first thirteen theorems were verified in CI run 46203117907.
The sufficient window criterion is pending verification.
-/

namespace SignedCarries

theorem signed_remainder (q s : ℤ) (hq : 0 < q)
    (hl : -q < 2 * s) (hu : 2 * s < q) :
    q ≤ 2 * (s % q) ↔ s < 0 := by
  by_cases hs : 0 ≤ s
  · have he : s % q = s := Int.emod_eq_of_lt hs (by omega)
    rw [he]
    omega
  · have he : (s + q) % q = s + q :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have he' : s % q = s + q := by
      simpa [Int.add_emod] using he
    rw [he']
    omega

end SignedCarries

#print axioms SignedCarries.signed_remainder

namespace SignedCarries

/-- Truncated integer polynomial, with coefficients in ascending order. -/
def polyPrefix (p : ℤ) (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => polyPrefix p c j + c j * p ^ j

/-- Most recent nonzero coefficient (or zero). -/
def lastCoeff (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => if c j = 0 then lastCoeff c j else c j

/-- A uniform signed digit bound gives a strict half-modulus bound. -/
theorem prefix_bound (p : ℤ) (c : ℕ → ℤ) (hp : 2 ≤ p)
    (hc : ∀ j, -(p-2) ≤ 2*c j ∧ 2*c j ≤ p-2) (j : ℕ) :
    -(p^j) < 2*polyPrefix p c j ∧ 2*polyPrefix p c j < p^j := by
  induction j with
  | zero => simp [polyPrefix]
  | succ j ih =>
    have hpos : 0 < p^j := pow_pos (by omega) _
    have hlo := mul_le_mul_of_nonneg_right (hc j).1 hpos.le
    have hhi := mul_le_mul_of_nonneg_right (hc j).2 hpos.le
    simp only [polyPrefix, pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]

/-- The sign of the polyPrefix is the sign of its highest nonzero coefficient. -/
theorem prefix_negative (p : ℤ) (c : ℕ → ℤ) (hp : 2 ≤ p)
    (hc : ∀ j, -(p-2) ≤ 2*c j ∧ 2*c j ≤ p-2) (j : ℕ) :
    polyPrefix p c j < 0 ↔ lastCoeff c j < 0 := by
  induction j with
  | zero => simp [polyPrefix, lastCoeff]
  | succ j ih =>
    have hpos : 0 < p^j := pow_pos (by omega) _
    have hb := prefix_bound p c hp hc j
    simp only [polyPrefix, lastCoeff]
    by_cases hz : c j = 0
    · simpa [hz] using ih
    · rw [if_neg hz]
      by_cases hn : c j < 0
      · have hm : c j ≤ -1 := by omega
        have hh := mul_le_mul_of_nonneg_right hm hpos.le
        have hs : polyPrefix p c j + c j * p^j < 0 := by nlinarith [hb.2]
        simp [hs, hn]
      · have hm : 1 ≤ c j := by omega
        have hh := mul_le_mul_of_nonneg_right hm hpos.le
        have hs : ¬ polyPrefix p c j + c j * p^j < 0 := by
          have h : 0 ≤ polyPrefix p c j + c j * p^j := by nlinarith [hb.1]
          omega
        simp [hs, hn]

/-- Higher coefficients do not change lower modular residues. -/
theorem prefix_mod (p : ℤ) (c : ℕ → ℤ) {j b : ℕ} (h : j ≤ b) :
    polyPrefix p c b % p^j = polyPrefix p c j % p^j := by
  induction b with
  | zero =>
    have he : j = 0 := by omega
    subst j
    rfl
  | succ b ih =>
    by_cases he : j = b+1
    · subst j
      rfl
    · have hj : j ≤ b := by omega
      have hpw : p^b = p^(b-j)*p^j := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      have hz : (c b * p^b) % p^j = 0 := by
        rw [hpw, ← mul_assoc, Int.mul_emod]
        simp
      rw [polyPrefix, Int.add_emod, ih hj, hz]
      simp

/-- Exact carry criterion at any positive digit position. -/
theorem polynomial_position (p : ℤ) (c : ℕ → ℤ) (hp : 2 ≤ p)
    (hc : ∀ j, -(p-2) ≤ 2*c j ∧ 2*c j ≤ p-2)
    {j b : ℕ} (hj : j ≤ b) :
    p^j ≤ 2*(polyPrefix p c b % p^j) ↔ lastCoeff c j < 0 := by
  rw [prefix_mod p c hj]
  have hb := prefix_bound p c hp hc j
  exact (signed_remainder _ _ (pow_pos (by omega) _) hb.1 hb.2).trans
    (prefix_negative p c hp hc j)

/-- Global Kummer count, with an explicit logarithmic cutoff. -/
theorem polynomial_valuation (p n b : ℕ) (c : ℕ → ℤ)
    (hp : p.Prime) (hn : (n : ℤ) = polyPrefix (p : ℤ) c b)
    (hc : ∀ j, -((p : ℤ)-2) ≤ 2*c j ∧ 2*c j ≤ (p : ℤ)-2)
    (hb : Nat.log p (n+n) < b) :
    n.centralBinom.factorization p =
      (Finset.filter (fun j => lastCoeff c j < 0) (Finset.Ico 1 b)).card := by
  classical
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hjb : j ≤ b := (Finset.mem_Ico.mp hj).2.le
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have he := polynomial_position (p : ℤ) c hpz hc hjb
  rw [← hn] at he
  have he' : p^j ≤ n % p^j + n % p^j ↔
      (p : ℤ)^j ≤ 2*((n : ℤ) % (p : ℤ)^j) := by
    rw [two_mul]
    exact_mod_cast (Iff.rfl : p^j ≤ n % p^j + n % p^j ↔ p^j ≤ n % p^j + n % p^j)
  exact he'.trans he

end SignedCarries

#print axioms SignedCarries.prefix_bound
#print axioms SignedCarries.prefix_negative
#print axioms SignedCarries.prefix_mod
#print axioms SignedCarries.polynomial_position
#print axioms SignedCarries.polynomial_valuation

namespace SignedCarries

/-- Every ordinary base-p position inside a p^e block has the same carry
    sign, provided coefficients satisfy the bound in p, not just p^e. -/
theorem prime_power_position (p : ℤ) (c : ℕ → ℤ)
    (hp : 2 ≤ p) (hc : ∀ j, -(p-2) ≤ 2*c j ∧ 2*c j ≤ p-2)
    {e j r b : ℕ} (hr : 1 ≤ r) (hre : r ≤ e) (hjb : j+1 ≤ b) :
    p^(e*j+r) ≤ 2*(polyPrefix (p^e) c b % p^(e*j+r)) ↔
      lastCoeff c (j+1) < 0 := by
  have hpe : p ≤ p^e := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ p by omega) (show 1 ≤ e by omega))
  have hpr : p ≤ p^r := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ p by omega) hr)
  have hq : 2 ≤ p^e := hp.trans hpe
  have hcoeff : ∀ i, -(p^e-2) ≤ 2*c i ∧ 2*c i ≤ p^e-2 := by
    intro i
    have hh := hc i
    constructor <;> omega
  have hh := prefix_bound (p^e) c hq hcoeff j
  have hpos : 0 < (p^e)^j := pow_pos (by omega) _
  have hlow := mul_le_mul_of_nonneg_right (hc j).1 hpos.le
  have hhigh := mul_le_mul_of_nonneg_right (hc j).2 hpos.le
  have hm : p^(e*j+r) = (p^e)^j * p^r := by rw [pow_add, pow_mul]
  have hcompare := mul_le_mul_of_nonneg_left hpr hpos.le
  have hsmall : -(p^(e*j+r)) < 2*polyPrefix (p^e) c (j+1) ∧
      2*polyPrefix (p^e) c (j+1) < p^(e*j+r) := by
    rw [hm]
    simp only [polyPrefix]
    constructor <;> nlinarith [hh.1, hh.2]
  have hdvd : p^(e*j+r) ∣ (p^e)^(j+1) := by
    rw [← pow_mul]
    have heq : e*(j+1) = (e*j+r)+(e-r) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [heq, pow_add]
    exact ⟨p^(e-r), by simp only [pow_add]⟩
  have hmod := congrArg (fun x : ℤ => x % p^(e*j+r))
    (prefix_mod (p^e) c hjb)
  simp only [Int.emod_emod_of_dvd _ hdvd] at hmod
  rw [hmod]
  exact (signed_remainder _ _ (pow_pos (by omega) _) hsmall.1 hsmall.2).trans
    (prefix_negative (p^e) c hq hcoeff (j+1))

/-- A negative signed block guarantees at least e copies of the underlying
    prime in the central binomial coefficient. The cutoff B must contain
    the entire block. -/
theorem prime_power_supply (p n B b : ℕ) (c : ℕ → ℤ)
    (hp : p.Prime) (hc : ∀ j, -((p : ℤ)-2) ≤ 2*c j ∧ 2*c j ≤ (p : ℤ)-2)
    {e j : ℕ} (he : 0 < e) (hjb : j+1 ≤ b)
    (hn : (n : ℤ) = polyPrefix ((p : ℤ)^e) c b)
    (hB : Nat.log p (n+n) < B) (hblock : e*j+e < B)
    (hneg : lastCoeff c (j+1) < 0) :
    p^e ∣ n.centralBinom := by
  classical
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hB]
  let T := Finset.Ico (e*j+1) (e*j+e+1)
  have hcard : T.card = e := by
    simp [T, Nat.card_Ico]
  have hsub : T ⊆ (Finset.Ico 1 B).filter
      (fun k => p^k ≤ n % p^k + n % p^k) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    let r := k - e*j
    have hr : 1 ≤ r := by dsimp [r]; omega
    have hre : r ≤ e := by dsimp [r]; omega
    have hkr : e*j+r = k := by dsimp [r]; omega
    have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hcarry := (prime_power_position (p : ℤ) c hpz hc hr hre hjb).mpr hneg
    rw [hkr, ← hn, two_mul] at hcarry
    exact_mod_cast hcarry
  rw [← hcard]
  exact Finset.card_le_card hsub

end SignedCarries

#print axioms SignedCarries.prime_power_position
#print axioms SignedCarries.prime_power_supply

namespace SignedCarries

/-- If a+b is divisible by p^L and 0<b<p^L, their p-adic valuations agree. -/
theorem complement_valuation (p a b L : ℕ) (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : b < p^L)
    (hd : p^L ∣ a+b) :
    a.factorization p = b.factorization p := by
  have hbL : b.factorization p < L := by
    by_contra! h
    have hdiv := (hp.pow_dvd_iff_le_factorization hb).mpr h
    exact (not_le_of_gt hs) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdiv)
  have haL : a.factorization p < L := by
    by_contra! h
    have hdiv := (hp.pow_dvd_iff_le_factorization ha).mpr h
    have hsub : p^L ∣ b := by
      simpa using Nat.dvd_sub hd hdiv
    exact (not_le_of_gt hs) (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hsub)
  apply le_antisymm
  · have hd1 := Nat.pow_dvd_of_le_of_pow_dvd haL.le hd
    have hd2 := (hp.pow_dvd_iff_le_factorization ha).mpr (le_refl (a.factorization p))
    apply (hp.pow_dvd_iff_le_factorization hb).mp
    simpa using Nat.dvd_sub hd1 hd2
  · have hd1 := Nat.pow_dvd_of_le_of_pow_dvd hbL.le hd
    have hd2 := (hp.pow_dvd_iff_le_factorization hb).mpr (le_refl (b.factorization p))
    apply (hp.pow_dvd_iff_le_factorization ha).mp
    simpa using Nat.dvd_sub hd1 hd2

/-- A prescribed prime can be fully supplied for an arbitrary-length window
    by requiring a sufficiently large prime power to divide n+1. -/
theorem local_window_supply (p n m L : ℕ) (hp : p.Prime)
    (hm : m ≤ n) (hsize : m < p^L)
    (hd : p^L ∣ n+1)
    (hbudget : (∑ i ∈ Finset.range m, (i+1).factorization p) ≤ L) :
    (∏ i ∈ Finset.range m, (n-i)).factorization p ≤ n.centralBinom.factorization p := by
  rw [Nat.factorization_prod_apply (fun i hi => by
    have := Finset.mem_range.mp hi
    omega)]
  have heq : (∑ i ∈ Finset.range m, (n-i).factorization p) =
      ∑ i ∈ Finset.range m, (i+1).factorization p := by
    apply Finset.sum_congr rfl
    intro i hi
    have hil := Finset.mem_range.mp hi
    apply complement_valuation p (n-i) (i+1) L hp (by omega) (by omega) (by omega)
    rwa [show n-i+(i+1) = n+1 by omega]
  rw [heq]
  have hdiv : p^L ∣ n.centralBinom := hd.trans (Nat.succ_dvd_centralBinom n)
  exact hbudget.trans ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hdiv)

/-- Simultaneous finite-prime control, for every window length. This does not
    control primes outside S and does not assert Erdos 396. -/
theorem finite_prime_control (m : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∃ n : ℕ, m ≤ n ∧ ∀ p ∈ S,
      (∏ i ∈ Finset.range m, (n-i)).factorization p ≤ n.centralBinom.factorization p := by
  let L := (m+1)^2
  let M := ∏ p ∈ S, p^L
  have hM : 0 < M := by
    dsimp [M]
    exact Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  let n := (m+1)*M-1
  have hn : n+1 = (m+1)*M := by
    dsimp [n]
    have h : 0 < (m+1)*M := Nat.mul_pos (by omega) hM
    omega
  have hmn : m ≤ n := by
    have h : (m+1)*1 ≤ (m+1)*M := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨n, hmn, ?_⟩
  intro p hp
  have hprime := hS p hp
  have hdiv : p^L ∣ n+1 := by
    rw [hn]
    have h : p^L ∣ M := Finset.dvd_prod_of_mem (fun p => p^L) hp
    exact h.trans (dvd_mul_left M (m+1))
  have hsize : m < p^L := by
    have h1 : m < 2^m := Nat.lt_two_pow_self
    have h2 : 2^m ≤ p^m := Nat.pow_le_pow_left hprime.two_le _
    have h3 : m ≤ L := by dsimp [L]; nlinarith
    have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hprime.two_le
    have h4 : p^m ≤ p^L := pow_le_pow_right₀ hp1 h3
    omega
  have hbudget : (∑ i ∈ Finset.range m, (i+1).factorization p) ≤ L := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, m := by
        apply Finset.sum_le_sum
        intro i hi
        have hil := Finset.mem_range.mp hi
        have hval := Nat.factorization_lt p (show i+1 ≠ 0 by omega)
        omega
      _ = m*m := by simp
      _ ≤ L := by dsimp [L]; nlinarith
  exact local_window_supply p n m L hprime hmn hsize hdiv hbudget

end SignedCarries

#print axioms SignedCarries.complement_valuation
#print axioms SignedCarries.local_window_supply
#print axioms SignedCarries.finite_prime_control

namespace SignedCarries

/-- A prime above the square-root carry frontier cannot supply itself
    when it divides a near-terminal factor and its residue is below half. -/
theorem large_prime_obstruction (p n i : ℕ) (hp : p.Prime)
    (hi : i ≤ n) (hsmall : 2*i < p) (hlarge : n+n < p^2)
    (hd : p ∣ n-i) :
    ¬ p ∣ n.centralBinom := by
  have hip : i < p := by omega
  have hmod : n % p = i := by
    calc
      n % p = (n-i+i) % p := by rw [Nat.sub_add_cancel hi]
      _ = i := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add]
        simp [Nat.mod_eq_of_lt hip]
  have hlog : Nat.log p (n+n) < 2 :=
    Nat.log_lt_of_lt_pow' (by decide : (2 : ℕ) ≠ 0) hlarge
  have hzero : n.centralBinom.factorization p = 0 := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
    have hf : (Finset.Ico 1 2).filter
        (fun j => p^j ≤ n % p^j + n % p^j) = ∅ := by
      ext j
      constructor
      · intro hj
        have h := Finset.mem_filter.mp hj
        have hj' := Finset.mem_Ico.mp h.1
        have hje : j = 1 := by omega
        have hcarry := h.2
        rw [hje, pow_one, hmod] at hcarry
        exact False.elim (by omega)
      · intro hj
        simp at hj
    rw [hf]
    simp
  intro hdiv
  have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hdiv
  omega

/-- Necessary condition for any successful positive descending window:
    every prime above twice its maximal offset must lie below the
    square-root carry frontier. -/
theorem window_prime_frontier (p n m i : ℕ) (hp : p.Prime)
    (hm : m ≤ n) (hi : i < m) (hsmall : 2*(m-1) < p)
    (hd : p ∣ n-i)
    (hwin : (∏ j ∈ Finset.range m, (n-j)) ∣ n.centralBinom) :
    p^2 ≤ n+n := by
  by_contra! hlarge
  have hsmall' : 2*i < p := by omega
  have hfactor : (n-i) ∣ (∏ j ∈ Finset.range m, (n-j)) :=
    Finset.dvd_prod_of_mem (fun j => n-j) (Finset.mem_range.mpr hi)
  exact (large_prime_obstruction p n i hp (by omega) hsmall' hlarge hd)
    (hd.trans (hfactor.trans hwin))

end SignedCarries

#print axioms SignedCarries.large_prime_obstruction
#print axioms SignedCarries.window_prime_frontier

namespace SignedCarries

/-- A short shift cannot change a carry at a prime dividing the unshifted
    integer. This is the local mechanism of the known small-prime barrier
    (Dehorty, erdos396); no originality is claimed for this mechanism. -/
theorem carry_shift_invariant (p t i j : ℕ) (hp : 0 < p)
    (hd : p ∣ t) (hi : 2*i < p) (hj : 0 < j) :
    p^j ≤ (t+i)%p^j + (t+i)%p^j ↔ p^j ≤ t%p^j + t%p^j := by
  obtain ⟨u, rfl⟩ := hd
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let a := u % p^j
  have ha : a < p^j := Nat.mod_lt _ (pow_pos hp _)
  have hbound : p*(a+1) ≤ p*p^j := Nat.mul_le_mul_left p (by omega)
  have hsum : p*a+i < p*p^j := by nlinarith
  have hiq : i < p*p^j := by omega
  have hrem : (p*u+i) % (p*p^j) = p*a+i := by
    rw [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hiq]
    change (p*a+i) % (p*p^j) = p*a+i
    exact Nat.mod_eq_of_lt hsum
  simp only [pow_succ', Nat.mul_mod_mul_left, hrem]
  change p*p^j ≤ (p*a+i)+(p*a+i) ↔ p*p^j ≤ p*a+p*a
  constructor
  · intro h
    by_contra! h'
    have hgap : 2*a+1 ≤ p^j := by
      by_contra! hh
      have hh' : p*p^j ≤ p*(2*a) :=
        Nat.mul_le_mul_left p (by omega)
      nlinarith
    have hh := Nat.mul_le_mul_left p hgap
    nlinarith
  · intro h
    omega

/-- Exact invariance of prime valuations under a short shift. -/
theorem binomial_shift_invariant (p t i : ℕ) (hp : p.Prime)
    (hd : p ∣ t) (hi : 2*i < p) :
    (t+i).centralBinom.factorization p = t.centralBinom.factorization p := by
  classical
  let B := max (Nat.log p ((t+i)+(t+i))) (Nat.log p (t+t)) + 1
  have hB1 : Nat.log p ((t+i)+(t+i)) < B := by
    dsimp [B]
    omega
  have hB2 : Nat.log p (t+t) < B := by
    dsimp [B]
    omega
  simp only [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [Nat.factorization_choose' hp hB1, Nat.factorization_choose' hp hB2]
  congr 1
  apply Finset.filter_congr
  intro j hj
  exact carry_shift_invariant p t i j hp.pos hd hi (by
    have := (Finset.mem_Ico.mp hj).1
    omega)

/-- Sufficient condition: an individually admissible window whose small
    prime demands are also covered is a full product-divisibility witness. -/
theorem window_of_individual_admissibility (n m : ℕ)
    (hm : m ≤ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2*m →
      (∏ i ∈ Finset.range m, (n-i)).factorization p ≤ n.centralBinom.factorization p)
    (hindividual : ∀ i < m, n-i ∣ (n-i).centralBinom) :
    (∏ i ∈ Finset.range m, (n-i)) ∣ n.centralBinom := by
  classical
  have hnz : ∀ i ∈ Finset.range m, n-i ≠ 0 := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  have hprod : (∏ i ∈ Finset.range m, (n-i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hnz
  apply (Nat.factorization_le_iff_dvd hprod (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hps : p ≤ 2*m
    · exact hsmall p hp hps
    · rw [Nat.factorization_prod_apply hnz]
      by_cases hex : ∃ i ∈ Finset.range m, p ∣ n-i
      · obtain ⟨i, hi, hdi⟩ := hex
        have hil := Finset.mem_range.mp hi
        have hsingle : ∀ j ∈ Finset.range m, j ≠ i → ¬ p ∣ n-j := by
          intro j hj hne hdj
          have hjl := Finset.mem_range.mp hj
          by_cases hji : j ≤ i
          · have hd := Nat.dvd_sub hdj hdi
            have heq : n-j-(n-i) = i-j := by omega
            rw [heq] at hd
            have hh := Nat.le_of_dvd (show 0 < i-j by omega) hd
            omega
          · have hd := Nat.dvd_sub hdi hdj
            have heq : n-i-(n-j) = j-i := by omega
            rw [heq] at hd
            have hh := Nat.le_of_dvd (show 0 < j-i by omega) hd
            omega
        rw [Finset.sum_eq_single i]
        · have hle := (Nat.factorization_le_iff_dvd (hnz i hi)
              (Nat.centralBinom_ne_zero (n-i))).mpr (hindividual i hil)
          have he := binomial_shift_invariant p (n-i) i hp hdi (by omega)
          rw [Nat.sub_add_cancel (show i ≤ n by omega)] at he
          rw [he]
          exact hle p
        · intro j hj hne
          exact Nat.factorization_eq_zero_of_not_dvd (hsingle j hj hne)
        · intro h
          exact (h hi).elim
      · have hz : ∀ i ∈ Finset.range m, (n-i).factorization p = 0 := by
          intro i hi
          apply Nat.factorization_eq_zero_of_not_dvd
          exact fun hd => hex ⟨i, hi, hd⟩
        rw [Finset.sum_eq_zero hz]
        exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end SignedCarries

#print axioms SignedCarries.carry_shift_invariant
#print axioms SignedCarries.binomial_shift_invariant
#print axioms SignedCarries.window_of_individual_admissibility

namespace SignedCarries

/-- A sufficiently long run of individually admissible positive integers
    contains a full window witness. No density or distribution within
    the run is required. -/
theorem admissible_run_reduction
    (hRuns : ∀ R : ℕ, ∃ a : ℕ, 0 < a ∧
      ∀ t : ℕ, a ≤ t → t < a+R → t ∣ t.centralBinom) :
    ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      (∏ i ∈ Finset.range m, (n-i)) ∣ n.centralBinom := by
  classical
  intro m
  let L := (m+1)^2
  let S := (Finset.range (2*m+1)).filter Nat.Prime
  let M := ∏ p ∈ S, p^L
  have hM : 0 < M := by
    dsimp [M]
    exact Finset.prod_pos fun p hp =>
      pow_pos (Finset.mem_filter.mp hp).2.pos _
  obtain ⟨a, ha, hall⟩ := hRuns (m+M)
  let N := ((a+m)/M+1)*M
  let n := N-1
  have hqr := Nat.mod_add_div (a+m) M
  have hrem := Nat.mod_lt (a+m) hM
  have hN : N = (a+m)/M*M+M := by
    dsimp [N]
    rw [Nat.add_mul, Nat.one_mul]
  have hdiv : (a+m)/M*M = M*((a+m)/M) := Nat.mul_comm _ _
  have hlo : a+m ≤ N := by omega
  have hhi : N ≤ a+m+M := by omega
  have hn : n+1 = N := by dsimp [n]; omega
  have hmn : m ≤ n := by omega
  refine ⟨n, hmn, window_of_individual_admissibility n m hmn ?_ ?_⟩
  · intro p hp hps
    have hpS : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp⟩
    have hpd : p^L ∣ M := Finset.dvd_prod_of_mem (fun p => p^L) hpS
    have hMd : M ∣ N := by
      dsimp [N]
      exact ⟨(a+m)/M+1, Nat.mul_comm _ _⟩
    have hnd : p^L ∣ n+1 := by
      rw [hn]
      exact hpd.trans hMd
    have hsize : m < p^L := by
      have h1 : m < 2^m := Nat.lt_two_pow_self
      have h2 : 2^m ≤ p^m := Nat.pow_le_pow_left hp.two_le _
      have h3 : m ≤ L := by dsimp [L]; nlinarith
      have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hp.two_le
      have h4 : p^m ≤ p^L := pow_le_pow_right₀ hp1 h3
      omega
    have hbudget : (∑ i ∈ Finset.range m, (i+1).factorization p) ≤ L := by
      calc
        _ ≤ ∑ _i ∈ Finset.range m, m := by
          apply Finset.sum_le_sum
          intro i hi
          have hil := Finset.mem_range.mp hi
          have hval := Nat.factorization_lt p (show i+1 ≠ 0 by omega)
          omega
        _ = m*m := by simp
        _ ≤ L := by dsimp [L]; nlinarith
    exact local_window_supply p n m L hp hmn hsize hnd hbudget
  · intro i hi
    apply hall (n-i) <;> omega

end SignedCarries

#print axioms SignedCarries.admissible_run_reduction

namespace SignedCarries

/-- Chinese remainder construction of simultaneous perfect-power ratios,
    with an independently prescribed modulus. This is an algebraic
    variant of the Balog--Wooley smooth-number construction, not a proof
    that its outputs satisfy the remaining large-prime carry conditions. -/
theorem simultaneous_power_ratios (m M : ℕ) (hM : m < M)
    (d : ℕ → ℕ) (hd : ∀ i < m, 1 < d i)
    (hcop : (↑(Finset.range m) : Set ℕ).Pairwise
      (Function.onFun Nat.Coprime d)) :
    ∃ X : ℕ, m < X ∧ M ∣ X ∧
      ∀ i < m, ∃ y : ℕ, X = (i+1)*y^(d i) := by
  classical
  let S := Finset.range m
  have hd0 : ∀ i ∈ S, d i ≠ 0 := by
    intro i hi
    have hh := hd i (Finset.mem_range.mp hi)
    omega
  let D := ∏ i ∈ S, d i
  let E (i : ℕ) := (Nat.chineseRemainderOfFinset
    (fun j => if i = j then 1 else 0) d S hd0 hcop).1
  let X := M^D * (∏ i ∈ S, (i+1)^E i)
  have hD : 0 < D := Finset.prod_pos (fun i hi => Nat.pos_of_ne_zero (hd0 i hi))
  have hX : 0 < X := by
    dsimp only [X]
    exact Nat.mul_pos (pow_pos (by omega) _)
      (Finset.prod_pos fun i _ => pow_pos (by omega) _)
  have hMX : M ∣ X := by
    have hpow : M ∣ M^D := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hD)
      rw [hk, pow_succ]
      exact ⟨M^k, mul_comm _ _⟩
    exact hpow.trans (dvd_mul_right _ _)
  have hle : M ≤ X := Nat.le_of_dvd hX hMX
  refine ⟨X, lt_of_lt_of_le hM hle, hMX, ?_⟩
  intro j hj
  have hjS : j ∈ S := Finset.mem_range.mpr hj
  have hjd := hd j hj
  have hmod (i : ℕ) : E i % d j = if i = j then 1 else 0 := by
    have hh := (Nat.chineseRemainderOfFinset
      (fun k => if i = k then 1 else 0) d S hd0 hcop).2 j hjS
    change E i % d j = (if i = j then 1 else 0) % d j at hh
    exact hh.trans (Nat.mod_eq_of_lt (by split <;> omega))
  have heq (i : ℕ) : E i = d j * (E i / d j) + (if i = j then 1 else 0) := by
    have hh := Nat.mod_add_div (E i) (d j)
    rw [hmod i] at hh
    omega
  let Y := ∏ i ∈ S, (i+1)^(E i / d j)
  have hpowers : (∏ i ∈ S, (i+1)^E i) =
      (∏ i ∈ S, ((i+1)^(E i / d j))^(d j)) *
      (∏ i ∈ S, (i+1)^(if i = j then 1 else 0)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    calc
      (i+1)^E i = (i+1)^(d j * (E i / d j) + (if i = j then 1 else 0)) :=
        congrArg (fun e : ℕ => (i+1)^e) (heq i)
      _ = ((i+1)^(E i / d j))^(d j) * (i+1)^(if i = j then 1 else 0) := by
        rw [pow_add, Nat.mul_comm (d j) (E i / d j), pow_mul]
  have hY : (∏ i ∈ S, ((i+1)^(E i / d j))^(d j)) = Y^(d j) := by
    dsimp only [Y]
    simp only [Finset.prod_pow]
  have hsingle : (∏ i ∈ S, (i+1)^(if i = j then 1 else 0)) = j+1 := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i hi hne
      simp [hne]
    · intro h
      exact (h hjS).elim
  have hDj : d j ∣ D := Finset.dvd_prod_of_mem d hjS
  obtain ⟨v,hv⟩ := hDj
  have hMD : M^D = (M^v)^(d j) := by
    rw [hv, Nat.mul_comm (d j) v, pow_mul]
  refine ⟨M^v*Y, ?_⟩
  change M^D * (∏ i ∈ S, (i+1)^E i) = (j+1)*(M^v*Y)^(d j)
  rw [hMD, hpowers, hY, hsingle, mul_pow]
  ac_rfl

/-- If the prescribed modulus contains all the required prime powers,
    every prime in the finite set is covered. -/
theorem small_prime_control_of_modulus (n m : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hm : m ≤ n)
    (hM : (∏ p ∈ S, p^((m+1)^2)) ∣ n+1) :
    ∀ p ∈ S, (∏ i ∈ Finset.range m, (n-i)).factorization p ≤
      n.centralBinom.factorization p := by
  intro p hpS
  have hp := hS p hpS
  let L := (m+1)^2
  have hpd : p^L ∣ n+1 :=
    (Finset.dvd_prod_of_mem (fun q => q^L) hpS).trans hM
  have hsize : m < p^L := by
    have h1 : m < 2^m := Nat.lt_two_pow_self
    have h2 : 2^m ≤ p^m := Nat.pow_le_pow_left hp.two_le _
    have h3 : m ≤ L := by dsimp [L]; nlinarith
    have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hp.two_le
    have h4 : p^m ≤ p^L := pow_le_pow_right₀ hp1 h3
    omega
  have hbudget : (∑ i ∈ Finset.range m, (i+1).factorization p) ≤ L := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, m := by
        apply Finset.sum_le_sum
        intro i hi
        have hil := Finset.mem_range.mp hi
        have hval := Nat.factorization_lt p (show i+1 ≠ 0 by omega)
        omega
      _ = m*m := by simp
      _ ≤ L := by dsimp [L]; nlinarith
  exact local_window_supply p n m L hp hm hsize hpd hbudget

end SignedCarries

#print axioms SignedCarries.simultaneous_power_ratios
#print axioms SignedCarries.small_prime_control_of_modulus

namespace SignedCarries

/-- A signed negative block guarantees carries at every position inside
    the next p^e block, irrespective of all higher coefficients. -/
theorem negative_linear_block_carry (p : ℤ) (a c z : ℤ) (e r : ℕ)
    (hp : 2 ≤ p) (hr : 1 ≤ r) (hre : r ≤ e)
    (ha : 0 ≤ a) (hab : a < p^e) (hc : 1 ≤ c) (hcb : 2*c < p) :
    p^(e+r) ≤ 2*((a-c*p^e+z*p^(e+e)) % p^(e+r)) := by
  have hpos : 0 < p^e := pow_pos (by omega) _
  have hpr : p ≤ p^r := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ p by omega) hr)
  have hq : 0 < p^(e+r) := pow_pos (by omega) _
  have hcmp := mul_le_mul_of_nonneg_left hpr hpos.le
  have hgap := mul_lt_mul_of_pos_right hcb hpos
  have hc' := mul_le_mul_of_nonneg_right hc hpos.le
  have hs : a-c*p^e < 0 := by nlinarith
  have hl : -(p^(e+r)) < 2*(a-c*p^e) := by
    rw [pow_add]
    nlinarith
  have hu : 2*(a-c*p^e) < p^(e+r) := by omega
  have hpow : p^(e+e) = p^(e+r)*p^(e-r) := by
    rw [← pow_add]
    congr 1
    omega
  have hz : (z*p^(e+e)) % p^(e+r) = 0 := by
    rw [hpow, show z*(p^(e+r)*p^(e-r)) = (z*p^(e-r))*p^(e+r) by ring, Int.mul_emod]
    simp
  have hmod : (a-c*p^e+z*p^(e+e)) % p^(e+r) =
      (a-c*p^e) % p^(e+r) := by
    rw [Int.add_emod, hz]
    simp
  rw [hmod]
  exact (signed_remainder _ _ hq hl hu).mpr hs

/-- A negative linear block supplies p^e even if its higher coefficient
    is arbitrarily large. -/
theorem negative_linear_block_supply (p n e : ℕ) (a c z : ℤ)
    (hp : p.Prime) (he : 0 < e)
    (ha : 0 ≤ a) (hab : a < (p : ℤ)^e)
    (hc : 1 ≤ c) (hcb : 2*c < (p : ℤ))
    (hn : (n : ℤ) = a-c*(p : ℤ)^e+z*(p : ℤ)^(e+e)) :
    p^e ∣ n.centralBinom := by
  classical
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr
  let B := max (Nat.log p (n+n)) (e+e)+1
  have hB : Nat.log p (n+n) < B := by dsimp [B]; omega
  have hblock : e+e < B := by dsimp [B]; omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hB]
  let T := Finset.Ico (e+1) (e+e+1)
  have hcard : T.card = e := by simp [T, Nat.card_Ico]
  have hsub : T ⊆ (Finset.Ico 1 B).filter
      (fun k => p^k ≤ n % p^k + n % p^k) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    let r := k-e
    have hr : 1 ≤ r := by dsimp [r]; omega
    have hre : r ≤ e := by dsimp [r]; omega
    have hkr : e+r = k := by dsimp [r]; omega
    have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    have hcarry := negative_linear_block_carry (p : ℤ) a c z e r hpz hr hre ha hab hc hcb
    rw [hkr, ← hn, two_mul] at hcarry
    exact_mod_cast hcarry
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- Large prime powers in the positive-shift factor of a square are
    automatically supplied, when the cofactor is small enough. -/
theorem square_plus_factor_supply (p n e a y h : ℕ)
    (hp : p.Prime) (he : 0 < e) (ha : 0 < a) (hh : 0 < h)
    (hy : y+1 = p^e*h) (hn : n+1 = a*y^2)
    (hsmall : 4*a*h < p) :
    p^e ∣ n.centralBinom := by
  have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hp.two_le
  have hpe : p ≤ p^e := by
    simpa only [pow_one] using (pow_le_pow_right₀ hp1 (show 1 ≤ e by omega))
  have hpa : a < p := by nlinarith
  have haz : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have hhz : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
  have hsmallz : 4*(a : ℤ)*(h : ℤ) < (p : ℤ) := by exact_mod_cast hsmall
  have hpez : (p : ℤ) ≤ (p : ℤ)^e := by exact_mod_cast hpe
  have hpaz : (a : ℤ) < (p : ℤ) := by exact_mod_cast hpa
  have hyz : (y : ℤ) + 1 = (p : ℤ)^e*(h : ℤ) := by exact_mod_cast hy
  have hnz : (n : ℤ) + 1 = (a : ℤ)*(y : ℤ)^2 := by exact_mod_cast hn
  apply negative_linear_block_supply p n e ((a : ℤ)-1) (2*(a : ℤ)*(h : ℤ))
    ((a : ℤ)*(h : ℤ)^2) hp he
  · omega
  · omega
  · nlinarith
  · nlinarith
  · have hy' : (y : ℤ) = (p : ℤ)^e*(h : ℤ)-1 := by omega
    rw [hy'] at hnz
    rw [pow_add]
    linarith [show (a : ℤ)*((p : ℤ)^e*(h : ℤ)-1)^2 =
      ((a : ℤ)-1)-2*(a : ℤ)*(h : ℤ)*(p : ℤ)^e+
      (a : ℤ)*(h : ℤ)^2*((p : ℤ)^e*(p : ℤ)^e)+1 by ring]

end SignedCarries

#print axioms SignedCarries.negative_linear_block_carry
#print axioms SignedCarries.negative_linear_block_supply
#print axioms SignedCarries.square_plus_factor_supply

namespace SignedCarries

/-- Strengthened prime-power frontier: if a required prime power divides
    a near-terminal factor, the carry positions below that power cannot
    supply it. At least as many further positions must be available. -/
theorem prime_power_frontier (p n i e : ℕ) (hp : p.Prime)
    (he : 0 < e) (hi : i ≤ n) (hsmall : 2*i < p)
    (hd : p^e ∣ n-i) (hs : p^e ∣ n.centralBinom) :
    p^(2*e) ≤ n+n := by
  by_contra! hlarge
  have hlog : Nat.log p (n+n) < 2*e :=
    Nat.log_lt_of_lt_pow' (by omega : 2*e ≠ 0) hlarge
  have hsupply := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hs
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog] at hsupply
  classical
  have hsub : ((Finset.Ico 1 (2*e)).filter
      (fun j => p^j ≤ n % p^j + n % p^j)) ⊆ Finset.Ico (e+1) (2*e) := by
    intro j hj
    have h := Finset.mem_filter.mp hj
    have hj' := Finset.mem_Ico.mp h.1
    apply Finset.mem_Ico.mpr
    refine ⟨?_, hj'.2⟩
    by_contra! hje
    have hdj : p^j ∣ n-i := Nat.pow_dvd_of_le_of_pow_dvd (by omega : j ≤ e) hd
    have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hp.two_le
    have hpp : p ≤ p^j := by
      simpa only [pow_one] using (pow_le_pow_right₀ hp1 hj'.1)
    have hij : i < p^j := by omega
    have hmod : n % p^j = i := by
      calc
        n % p^j = (n-i+i) % p^j := by rw [Nat.sub_add_cancel hi]
        _ = i := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdj, zero_add]
          simp [Nat.mod_eq_of_lt hij]
    have hc := h.2
    rw [hmod] at hc
    omega
  have hcard := Finset.card_le_card hsub
  have hsz : (Finset.Ico (e+1) (2*e)).card = 2*e-(e+1) := by
    simp [Nat.card_Ico]
  rw [hsz] at hcard
  omega

/-- The strengthened frontier is necessary for a full window witness. -/
theorem window_prime_power_frontier (p n m i e : ℕ) (hp : p.Prime)
    (hm : m ≤ n) (hi : i < m) (he : 0 < e)
    (hsmall : 2*i < p) (hd : p^e ∣ n-i)
    (hw : (∏ j ∈ Finset.range m, (n-j)) ∣ n.centralBinom) :
    p^(2*e) ≤ n+n := by
  have hf : (n-i) ∣ (∏ j ∈ Finset.range m, (n-j)) :=
    Finset.dvd_prod_of_mem (fun j => n-j) (Finset.mem_range.mpr hi)
  exact prime_power_frontier p n i e hp he (by omega) hsmall hd
    (hd.trans (hf.trans hw))

end SignedCarries

#print axioms SignedCarries.prime_power_frontier
#print axioms SignedCarries.window_prime_power_frontier
