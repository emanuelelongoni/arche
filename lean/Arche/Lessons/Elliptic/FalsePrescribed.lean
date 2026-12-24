import Mathlib
import Arche.Lessons.Elliptic.Liouville

/-!
`ana.elliptic.false-prescribed`: zeros and poles in a parallelogram, equal in number, cannot be
prescribed freely. One zero and one pole are a counterexample.
-/

noncomputable section
namespace Arche.Lessons.Elliptic.FalsePrescribed
open GoodCorner LocalResidue ResidueSum CountValues ZeroPoleSum

/-- The false claim for a lattice `L`: if `A` and `B` are lists of `n` points of `P_a` without a
common member, there is an elliptic function whose zeros in `P_a` are listed by `A` and whose poles
in `P_a` are listed by `B`, with their orders. -/
def Claim (L : PeriodPair) : Prop :=
  ∀ (a : ℂ) (A B : Multiset ℂ), A.card = B.card → (∀ z ∈ A, z ∈ cell L a) →
    (∀ z ∈ B, z ∈ cell L a) → (∀ z ∈ A, z ∉ B) →
    ∃ f, IsElliptic L f ∧ Lists (values L f 0 a) (analyticOrderNatAt f) A ∧
      Lists (poles L f a) (poleOrder f) B

/-- With one simple pole in `P_a` there is exactly one residue. It is not `0`, but the sum of the
residues is `0` by `ana.elliptic.liouville` (b). -/
lemma onePole (L : PeriodPair) (f : ℂ → ℂ) (a b : ℂ) (h : IsElliptic L f) :
    ¬ Lists (poles L f a) (poleOrder f) {b} := by
  intro hB
  have hb : b ∈ poles L f a := hB.1 b (Multiset.mem_singleton_self b)
  have only : poles L f a = {b} := by
    ext z
    refine ⟨fun hz => ?_, fun hz => hz ▸ hb⟩
    by_contra n
    have c := hB.2 z hz
    rw [Multiset.count_singleton, ite_eq_right (show z ≠ b from n)] at c
    exact absurd c.symm (poleOrder_pos.mpr hz.2).ne'
  have simple : meromorphicOrderAt f b = -1 := by
    have c := hB.2 b hb
    rw [Multiset.count_singleton_self, poleOrder] at c
    cases k : meromorphicOrderAt f b with
    | top => simp [k] at c
    | coe n =>
      rw [k, WithTop.untop₀_coe] at c
      rw [show n = -1 by omega]
      rfl
  have zero := ((Liouville.liouville L f h).2.1.1 a).2
  rw [only, finsum_mem_singleton] at zero
  exact res_simplePole (h.mer b) simple zero

/-- `ana.elliptic.false-prescribed.witness`. The claim fails for every lattice, with `n = 1`: for
different points `p, q` of any `P_a` there is no elliptic function with the only zero `p` and the
only pole `q`, both simple. The condition `∑ aᵢ - ∑ bᵢ ∈ Λ` is needed for every `n`, and for `n = 1`
it says that the two points are equivalent. -/
theorem witness (L : PeriodPair) :
    ¬ Claim L ∧
    (∀ a, ∀ p ∈ cell L a, ∀ q ∈ cell L a, p ≠ q → ¬ ∃ f, IsElliptic L f ∧
      Lists (values L f 0 a) (analyticOrderNatAt f) {p} ∧ Lists (poles L f a) (poleOrder f) {q}) ∧
    (∀ a f A B, IsElliptic L f → (¬ ∃ k, ∀ z, f z = k) →
      Lists (values L f 0 a) (analyticOrderNatAt f) A → Lists (poles L f a) (poleOrder f) B →
      A.sum - B.sum ∈ L.lattice) ∧
    ∀ p q : ℂ, ({p} : Multiset ℂ).sum - ({q} : Multiset ℂ).sum ∈ L.lattice ↔ p - q ∈ L.lattice := by
  have no : ∀ a, ∀ p ∈ cell L a, ∀ q ∈ cell L a, p ≠ q → ¬ ∃ f, IsElliptic L f ∧
      Lists (values L f 0 a) (analyticOrderNatAt f) {p} ∧
      Lists (poles L f a) (poleOrder f) {q} :=
    fun a _ _ q _ _ ⟨f, h, _, hB⟩ => onePole L f a q h hB
  refine ⟨fun claim => ?_, no, fun a f A B h nc hA hB =>
    (((Liouville.liouville L f h).2.2.2 nc a).2.2 A B hA hB).2.2, fun p q => by simp⟩
  -- the corner of `P_0` and the middle of a side
  have h0 : (0 : ℂ) ∈ cell L 0 := ⟨0, by simp, 0, by simp, by simp⟩
  have h1 : L.ω₁ / 2 ∈ cell L 0 :=
    ⟨1/2, by norm_num, 0, by simp, by push_cast; ring⟩
  have ne : (0 : ℂ) ≠ L.ω₁ / 2 := fun k =>
    L.ω₁_div_two_notMem_lattice (k ▸ L.lattice.zero_mem)
  exact no 0 _ h0 _ h1 ne (claim 0 {0} {L.ω₁ / 2} (by simp) (by simpa using h0)
    (by simpa using h1) (by simpa using ne))

end Arche.Lessons.Elliptic.FalsePrescribed
