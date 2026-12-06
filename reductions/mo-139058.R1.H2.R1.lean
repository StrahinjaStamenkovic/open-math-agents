import OMAReductions.R_mo_139058_R1

-- Reduction mo-139058.R1.H2.R1 of step mo-139058.R1.H2
-- Credit: @StrahinjaStamenkovic

/-!
# Bounded gaps versus large gaps

`f(p, q)` depends only on the gap `D = |q − p|` and on the residue `p mod D`. For `p < q`,
`A(p, q)` is the class `{s : s p ≡ 1 (mod D)}`. Hence all pairs of primes at distance at most `58`
map in one step into finitely many explicit pairs: the two least primes of each unit class
modulo each `D ≤ 58`. Their orbits can be followed to a repetition, and a computation shows all
`1,028` of them repeat, with every number below `2^52`.

* `H1`: pairs of distinct primes at distance at most `58` have a repeating orbit. This is a
  finite certificate, independent of the size of `p`.
* `H2`: pairs at distance more than `58`, which is the remaining open core.
-/

namespace OMA.R_mo_139058_R1_H2_R1

/-- Pairs of distinct primes at distance at most `58` have a repeating orbit. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → q ≤ p + 58 → p ≤ q + 58 →
    ∃ i j : ℕ, i < j ∧ OMA.S_mo_139058.f^[i] (p, q) = OMA.S_mo_139058.f^[j] (p, q)

/-- Pairs of primes at distance more than `58` have a repeating orbit. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → (p + 58 < q ∨ q + 58 < p) →
    ∃ i j : ℕ, i < j ∧ OMA.S_mo_139058.f^[i] (p, q) = OMA.S_mo_139058.f^[j] (p, q)

theorem main : H1 → H2 → OMA.R_mo_139058_R1.H2 := by
  intro h1 h2
  unfold OMA.R_mo_139058_R1.H2
  intro p q hp hq hpq _
  by_cases h : q ≤ p + 58 ∧ p ≤ q + 58
  · exact h1 p q hp hq hpq h.1 h.2
  · exact h2 p q hp hq (by omega)

end OMA.R_mo_139058_R1_H2_R1
