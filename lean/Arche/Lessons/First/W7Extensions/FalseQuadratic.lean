import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! The field with four elements has degree 2 over the field with two elements and is not generated
by a square root. -/

namespace Arche.Lessons.First.W7Extensions.FalseQuadratic

open Module IntermediateField Polynomial

noncomputable section

/-- The field with two elements. -/
abbrev K := ZMod 2

/-- The polynomial `X² + X + 1`. -/
def f : K[X] := X ^ 2 + X + 1

theorem f_degree : f.natDegree = 2 := by unfold f; compute_degree!

theorem f_monic : f.Monic := by unfold f; monicity!

/-- It has the value 1 at 0 and at 1. -/
theorem f_values : ∀ x : K, f.eval x = 1 := by
  have : ∀ x : K, x ^ 2 + x + 1 = 1 := by decide
  intro x
  simpa [f] using this x

/-- It has degree 2 and no root, so it is irreducible. -/
theorem f_irreducible : Irreducible f := by
  rw [f_monic.irreducible_iff_roots_eq_zero_of_degree_le_three f_degree.ge
    (f_degree.le.trans (by norm_num))]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have h := (mem_roots'.mp hx).2
  rw [IsRoot, f_values] at h
  exact one_ne_zero h

instance : Fact (Irreducible f) := ⟨f_irreducible⟩

/-- The field `L = K[X]/(X² + X + 1)`. -/
abbrev L := AdjoinRoot f

/-- The class of `X`. -/
def w : L := AdjoinRoot.root f

/-- `1, w` is a basis of `L`. -/
theorem basis : ∃ b : Basis (Fin 2) K L, b 0 = 1 ∧ b 1 = w := by
  let P := AdjoinRoot.powerBasis f_irreducible.ne_zero
  have dim : P.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, f_degree]
  refine ⟨P.basis.reindex (finCongr dim), ?_, ?_⟩
  · simp [P]
  · simp [P, w]

theorem degree : finrank K L = 2 := by
  obtain ⟨b, -⟩ := basis
  rw [finrank_eq_card_basis b, Fintype.card_fin]

/-- The four elements are `0, 1, w, w + 1`. -/
theorem elements (z : L) : z = 0 ∨ z = 1 ∨ z = w ∨ z = w + 1 := by
  obtain ⟨b, h0, h1⟩ := basis
  have hz := b.sum_repr z
  rw [Fin.sum_univ_two, h0, h1] at hz
  have two : ∀ x : K, x = 0 ∨ x = 1 := by decide
  rcases two (b.repr z 0) with h | h <;> rcases two (b.repr z 1) with h' | h' <;>
    rw [h, h'] at hz <;> simp only [zero_smul, one_smul, zero_add, add_zero] at hz
  · exact Or.inl hz.symm
  · exact Or.inr (Or.inr (Or.inl hz.symm))
  · exact Or.inr (Or.inl hz.symm)
  · exact Or.inr (Or.inr (Or.inr (by rw [← hz, add_comm])))

/-- `w` is not in `K`, since `1, w` are independent. -/
theorem w_not_mem : w ∉ Set.range (algebraMap K L) := by
  rintro ⟨c, hc⟩
  obtain ⟨b, h0, h1⟩ := basis
  have h : b 1 = c • b 0 := by rw [h0, h1, ← hc, Algebra.smul_def, mul_one]
  have := congrArg (fun z => b.repr z 1) h
  simp at this

theorem two_zero : (2 : L) = 0 := by
  have := map_ofNat (algebraMap K L) 2
  rw [← this, show (OfNat.ofNat 2 : K) = 0 from rfl, map_zero]

theorem w_root : w ^ 2 + w + 1 = 0 := by
  have h : eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) (X ^ 2 + X + 1) = 0 :=
    AdjoinRoot.eval₂_root f
  rwa [eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at h

/-- `w² = w + 1`. -/
theorem w_sq : w ^ 2 = w + 1 := by linear_combination w_root - (w + 1) * two_zero

/-- `(w + 1)² = w² + 1 = w`. -/
theorem w1_sq : (w + 1) ^ 2 = w := by linear_combination w_sq + (w + 1) * two_zero

/-- Only `0` and `1` have a square in `K`. -/
theorem squares (z : L) (hz : z ^ 2 ∈ Set.range (algebraMap K L)) : z = 0 ∨ z = 1 := by
  rcases elements z with h | h | rfl | rfl
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨c, hc⟩ := hz
    refine absurd ⟨c - 1, ?_⟩ w_not_mem
    rw [map_sub, hc, w_sq, map_one, add_sub_cancel_right]
  · rw [w1_sq] at hz
    exact absurd hz w_not_mem

/-- `K(0) = K(1) = K ≠ L`. -/
theorem small : K⟮(0 : L)⟯ = ⊥ ∧ K⟮(1 : L)⟯ = ⊥ ∧ (⊥ : IntermediateField K L) ≠ ⊤ := by
  refine ⟨adjoin_zero, adjoin_one, fun h => w_not_mem ?_⟩
  exact mem_bot.mp (h ▸ mem_top)

/-- The construction, its squares, and the failure of the claim for this extension. -/
theorem four_elements :
    finrank K L = 2 ∧ (∃ b : Basis (Fin 2) K L, b 0 = 1 ∧ b 1 = w) ∧
    (∀ z : L, z = 0 ∨ z = 1 ∨ z = w ∨ z = w + 1) ∧ Nat.card L = 4 ∧
    w ^ 2 = w + 1 ∧ (w + 1) ^ 2 = w ∧
    (∀ z : L, z ^ 2 ∈ Set.range (algebraMap K L) ↔ z = 0 ∨ z = 1) ∧
    ¬ ∃ s : L, K⟮s⟯ = ⊤ ∧ s ^ 2 ∈ Set.range (algebraMap K L) := by
  refine ⟨degree, basis, elements, ?_, w_sq, w1_sq, fun z => ⟨squares z, ?_⟩, ?_⟩
  · obtain ⟨b, -⟩ := basis
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  · rintro ⟨s, top, hs⟩
    obtain ⟨h0, h1, ne⟩ := small
    rcases squares s hs with rfl | rfl
    · exact ne (h0.symm.trans top)
    · exact ne (h1.symm.trans top)

/-- `fld.extensions.false-quadratic.witness`. It is false that for every field `K` and every
extension `L` of degree 2 there is `s ∈ L` with `L = K(s)` and `s² ∈ K`. -/
theorem refutation :
    ¬ ∀ (K L : Type) [Field K] [Field L] [Algebra K L], finrank K L = 2 →
      ∃ s : L, K⟮s⟯ = ⊤ ∧ s ^ 2 ∈ Set.range (algebraMap K L) :=
  fun claim => four_elements.2.2.2.2.2.2.2 (claim K L degree)

end

end Arche.Lessons.First.W7Extensions.FalseQuadratic
