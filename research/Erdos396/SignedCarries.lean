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
