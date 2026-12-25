import Arche.Lessons.First.W1Numbers.Recursion

set_option autoImplicit false

namespace Arche.Developments.Postman.Claim2

/-!
Certificate for the claim `m2` of `dev.set.numbers.recursion.postman`, the proof from above in the
section "Why does the order succeed?". The two halves of the proof are the lemmas `forced_exists` and
`forced_unique` of the certificate of `set.numbers.recursion.proof`: they follow the same argument, a
pair that no other pair requires can be struck out.
-/

open Arche.Lessons.First.W1Numbers.Recursion

/-- The claim `m2`. -/
theorem certificate (N Y : Type*) (zero : N) (s : N → N) (c : Y) (g : N × Y → Y) (R : Set (N × Y))
    -- `R` is the intersection of all closed sets of pairs
    (hR : R = ⋂₀ {S | (zero, c) ∈ S ∧ ∀ n y, (n, y) ∈ S → (s n, g (n, y)) ∈ S}) :
    -- `R` is closed, and it lies in every closed set; no postulate is used
    (((zero, c) ∈ R ∧ ∀ n y, (n, y) ∈ R → (s n, g (n, y)) ∈ R) ∧
      ∀ S : Set (N × Y), (zero, c) ∈ S → (∀ n y, (n, y) ∈ S → (s n, g (n, y)) ∈ S) → R ⊆ S) ∧
    -- by the third postulate alone every `n` has at least one value in `R`
    (SubsetInduction zero s → ∀ n, ∃ y, (n, y) ∈ R) ∧
    -- by the three postulates every `n` has at most one
    (Postulates zero s → ∀ n y y', (n, y) ∈ R → (n, y') ∈ R → y = y') ∧
    -- so there is exactly one map with the two equations, and `R` consists of its pairs
    (Postulates zero s → ∃! r : N → Y, r zero = c ∧ ∀ n, r (s n) = g (n, r n)) ∧
    (Postulates zero s → ∀ r : N → Y, (r zero = c ∧ ∀ n, r (s n) = g (n, r n)) →
      ∀ n y, (n, y) ∈ R ↔ r n = y) := by
  obtain rfl : R = Forced zero s c g := hR
  refine ⟨⟨forced_least.1, fun S h0 hs => forced_least.2 ⟨h0, hs⟩⟩, forced_exists, forced_unique,
    fun h => recursion h c g, fun h r hr n y => ?_⟩
  have mem : (n, r n) ∈ Forced zero s c g :=
    h.subset_induction.prop (P := fun n => (n, r n) ∈ Forced zero s c g)
      (hr.1.symm ▸ forced_least.1.1) (fun n ih => hr.2 n ▸ forced_least.1.2 n _ ih) n
  exact ⟨fun hy => forced_unique h n _ _ mem hy, fun e => e ▸ mem⟩

end Arche.Developments.Postman.Claim2
