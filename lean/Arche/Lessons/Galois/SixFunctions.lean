import Mathlib
namespace Arche.Lessons.Galois.SixFunctions
noncomputable section
open IntermediateField Polynomial Module
variable {k : Type*} [Field k]

def j (x : RatFunc k) := (x^2-x+1)^3 / (x^2*(x-1)^2)

lemma invariant (x : RatFunc k) (hx : x ≠ 0) (_hy : x-1 ≠ 0) :
    j (1-x) = j x ∧ j (1/x) = j x := by
  constructor
  · unfold j
    congr 1 <;> ring
  · have a : (1/x)^2-1/x+1 = (x^2-x+1)/x^2 := by field_simp; ring
    have b : (1/x)^2*(1/x-1)^2 = x^2*(x-1)^2/x^6 := by field_simp; ring
    unfold j
    rw [a,b,div_pow, ← pow_mul, div_div_div_cancel_right₀ (pow_ne_zero 6 hx)]

lemma bound (x : RatFunc k) (hx : x = RatFunc.X) (h : x ≠ 0) (h' : x-1 ≠ 0) :
    0 < finrank k⟮j x⟯ (RatFunc k) ∧ finrank k⟮j x⟯ (RatFunc k) ≤ 6 := by
  let E := k⟮j x⟯
  let u : E := ⟨j x, mem_adjoin_simple_self _ _⟩
  let P : E[X] := (X^2-X+1)^3-C u*X^2*(X-1)^2
  have hm : P.Monic := by unfold P; monicity!
  have hd : P.natDegree = 6 := by unfold P; compute_degree!
  have hr : aeval x P = 0 := by
    simp only [P,map_sub,map_pow,map_add,aeval_X,map_one,map_mul,aeval_C]
    change (x^2-x+1)^3-j x*x^2*(x-1)^2 = 0
    rw [mul_assoc, j, div_mul_cancel₀ _ (by positivity), sub_self]
  have hi : IsIntegral E x := ⟨P,hm,hr⟩
  have he : finrank E (RatFunc k) = (minpoly E x).natDegree := by
    rw [← adjoin.finrank hi]
    subst x
    exact (RatFunc.IntermediateField.adjoinXEquiv E).symm.toLinearEquiv.finrank_eq
  rw [show k⟮j x⟯ = E from rfl, he]
  exact ⟨minpoly.natDegree_pos hi, (natDegree_le_natDegree (minpoly.min E x hm hr)).trans hd.le⟩

/-- x.fld.galois.six-functions.solution for the given six-element substitution group. -/
theorem fixed (G : Subgroup (RatFunc k ≃ₐ[k] RatFunc k)) (size : Nat.card G = 6)
    (images : ∀ σ ∈ G, let x := (RatFunc.X : RatFunc k)
      σ x ∈ ({x,1-x,1/x,1/(1-x),(x-1)/x,x/(x-1)} : Set (RatFunc k))) :
    fixedField G = k⟮j RatFunc.X⟯ := by
  let x := (RatFunc.X : RatFunc k)
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hy : x-1 ≠ 0 := sub_ne_zero.mpr fun e =>
    RatFunc.transcendental_X (e.symm ▸ (isAlgebraic_one : IsAlgebraic k (1 : RatFunc k)))
  have inv := invariant x hx hy
  have h1 : 1-x ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hy).symm
  have h2 : 1/x-1 ≠ 0 := by rw [div_sub_one hx]; exact div_ne_zero h1 hx
  have h3 := (invariant (1-x) h1 (by simpa using neg_ne_zero.mpr hx)).2.trans inv.1
  have h4 := (invariant (1/x) (by simp [hx]) h2).1.trans inv.2
  rw [one_sub_div hx] at h4
  have h5 := (invariant ((x-1)/x) (div_ne_zero hy hx)
    (by rw [div_sub_one hx]; simp [hx])).2.trans h4
  rw [one_div, inv_div] at h5
  have inc : k⟮j x⟯ ≤ fixedField G := by
    apply adjoin_simple_le_iff.mpr
    apply (mem_fixedField_iff _ _).mpr
    intro σ hs
    have eq : σ (j x) = j (σ x) := by simp [j]
    rw [eq]
    have hm := images σ hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with e|e|e|e|e|e <;> rw [show σ x = _ from e] <;>
      first | exact inv.1 | exact inv.2 | exact h3 | exact h4 | exact h5
  obtain ⟨pos,le⟩ := bound x rfl hx hy
  let := FiniteDimensional.of_finrank_pos pos
  let := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by omega)
  let := Fintype.ofFinite G
  have art : finrank (fixedField G) (RatFunc k) = 6 := by
    rw [← size, Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card G (RatFunc k)
  exact (eq_of_le_of_finrank_le' inc (le.trans art.ge)).symm
