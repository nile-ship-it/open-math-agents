import Mathlib

/-!
Auxiliary research for Erdős 396. Not a solution to the conjecture.
This draft proves the local signed-remainder criterion underlying the
polynomial carry argument. The global polynomial and valuation theorem
is not yet formalized.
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
