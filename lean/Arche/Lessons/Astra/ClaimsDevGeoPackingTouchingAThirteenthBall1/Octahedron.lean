import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Tight

open Set Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Octahedron
open Shared
noncomputable section

private def c (k : ℕ) : ℝ := if k = 0 then 1/3 else if k = 1 then 1 else 2/3

private lemma finite_bound {N : ℕ} (x : Fin N → E 3) (hx : ∀ i, ‖x i‖ = 1)
    (sep : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 0) :
    N ≤ 6 ∧ (N = 6 → ∀ i j, i ≠ j → ⟪x i, x j⟫ = 0 ∨ x i = -x j) := by
  have hp : ∀ k ≤ 2, Slices.IsP 3 k (P k) := fun k h => isP_P k (by omega)
  have hc : ∀ k ≤ 2, 0 ≤ c k := by intro k hk; interval_cases k <;> norm_num [c]
  have h0 : 0 < c 0 := by norm_num [c]
  have e : X * (X + 1) = ∑ k ∈ Finset.range (2 + 1), C (c k) * P k := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [P, c]
    rw [← sub_eq_add_neg, mul_sub, ← mul_assoc, ← map_mul, ← map_mul]
    norm_num
    ring
  have neg : ∀ t : ℝ, -1 ≤ t → t ≤ 0 → eval t (X * (X+1)) ≤ 0 := by
    intro t ht ht'
    simpa using mul_nonpos_of_nonpos_of_nonneg ht' (by linarith : 0 ≤ t+1)
  have b := Delsarte.bound (by decide : 3 ≤ 3) (by norm_num) (by norm_num) x hx sep hp h0 hc e neg
  norm_num [c] at b
  refine ⟨by exact_mod_cast b, fun hN i j hij => ?_⟩
  have z := Tight.tight (by decide : 3 ≤ 3) (by norm_num) (by norm_num) x hx sep hp h0 hc e neg
    (by norm_num [c, hN]) i j hij
  simp only [eval_mul, eval_add, eval_X, eval_one, mul_eq_zero] at z
  refine z.imp_right fun h => ?_
  have eq := norm_add_sq_real (x i) (x j)
  rw [hx, hx] at eq
  have zero : ‖x i + x j‖ = 0 := by nlinarith
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp zero)

/-- Choose one representative on each occupied axis, keeping a singleton
even if its opposite is missing. -/
private lemma classify (A : Set (E 3)) (fin : A.Finite) (card : A.ncard = 6)
    (unit : ∀ x ∈ A, ‖x‖ = 1)
    (axes : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ⟪x, y⟫ = 0 ∨ x = -y) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (E 3), A = range b ∪ range (fun i => -b i) := by
  classical
  let ord : LinearOrder (E 3) := linearOrderOfSTO WellOrderingRel
  let B := {x ∈ A | -x ∉ A ∨ ord.le x (-x)}
  have sub : B ⊆ A := fun _ h => h.1
  have cover : A ⊆ B ∪ Neg.neg '' B := by
    intro x hx
    by_cases h : -x ∈ A
    · rcases ord.le_total x (-x) with l | l
      · exact Or.inl ⟨hx, Or.inr l⟩
      · exact Or.inr ⟨-x, ⟨h, Or.inr (by simpa using l)⟩, neg_neg x⟩
    · exact Or.inl ⟨hx, Or.inl h⟩
  have bf := fin.subset sub
  let := bf.fintype
  have ortho : Orthonormal ℝ (fun x : B => x.val) := by
    refine ⟨fun x => unit _ (sub x.property), fun x y h => ?_⟩
    rcases axes x (sub x.property) y (sub y.property) (fun e => h (Subtype.ext e)) with z | e
    · exact z
    have q : -x.val = y.val := by rw [e, neg_neg]
    have l := x.property.2.resolve_left (by rw [q]; exact not_not.mpr (sub y.property))
    have r := y.property.2.resolve_left (by rw [← e]; exact not_not.mpr (sub x.property))
    rw [q] at l
    rw [← e] at r
    exact (h (Subtype.ext (ord.le_antisymm _ _ l r))).elim
  have upper : B.ncard ≤ 3 := by
    simpa [fintypeCard_eq_ncard] using ortho.linearIndependent.fintype_card_le_finrank
  have bf' := bf.union (bf.image Neg.neg)
  have le := ncard_le_ncard cover bf'
  have bound := (ncard_union_le B (Neg.neg '' B)).trans
    (Nat.add_le_add_left (ncard_image_le (f := Neg.neg) bf) _)
  have size : Fintype.card B = 3 := by rw [fintypeCard_eq_ncard]; omega
  let e := (Fintype.equivFinOfCardEq size).symm
  have hon := ortho.comp e e.injective
  let b := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have ran : range b = B := by
    simp only [b, OrthonormalBasis.coe_mk]
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  refine ⟨b, ?_⟩
  change A = range b ∪ range (Neg.neg ∘ b)
  rw [range_comp, ran]
  exact eq_of_subset_of_ncard_le cover (by omega) bf'

/-- The score t(t+1) gives at most six points, with equality only on the
three pairs of opposite vectors of an orthonormal basis. -/
theorem m12 (A : Set (E 3)) (unit : ∀ x ∈ A, ‖x‖ = 1)
    (sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ⟪x, y⟫ ≤ 0) :
    A.Finite ∧ A.ncard ≤ 6 ∧ (A.ncard = 6 →
      ∃ b : OrthonormalBasis (Fin 3) ℝ (E 3), A = range b ∪ range (fun i => -b i)) := by
  classical
  have bd {N : ℕ} (e : Fin N ↪ A) := finite_bound (fun i => (e i).val)
    (fun i => unit _ (e i).property)
    (fun i j h => sep _ (e i).property _ (e j).property (fun eq => h (e.injective (Subtype.ext eq))))
  have fin : A.Finite := by
    by_contra h
    let e := Set.Infinite.natEmbedding A h
    have := (bd ((Fin.valEmbedding : Fin 7 ↪ ℕ).trans e)).1
    omega
  let := fin.fintype
  let e := (Fintype.equivFinOfCardEq (fintypeCard_eq_ncard (s := A))).symm
  refine ⟨fin, (bd e.toEmbedding).1, fun h => classify A fin h unit ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨y,hy⟩
  have ne : i ≠ j := by
    rintro rfl
    exact hxy (congrArg Subtype.val (hi.symm.trans hj))
  simpa [hi,hj] using (bd e.toEmbedding).2 h i j ne

end
end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Octahedron
