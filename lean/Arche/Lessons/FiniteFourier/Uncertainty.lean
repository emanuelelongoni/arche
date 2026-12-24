import Mathlib

noncomputable section
open Module Module.End Finset ComplexConjugate
open scoped InnerProductSpace

namespace Arche.Lessons.FiniteFourier.Uncertainty

variable {G : Type*} [AddCommGroup G] [Fintype G]

def ft (f : G → ℂ) (χ : AddChar G ℂ) : ℂ := ∑ x, f x * conj (χ x)

lemma inversion (f : G → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, ft f χ * χ x = Fintype.card G * f x := by
  classical
  unfold ft
  simp_rw [sum_mul, mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, neg_add_eq_zero]
  simp [mul_ite, mul_comm]

open scoped Classical

def supp {ι : Type*} [Fintype ι] (f : ι → ℂ) := univ.filter (fun i => f i ≠ 0)

lemma bound {ι : Type*} [Fintype ι] (f u : ι → ℂ) (M : ℝ)
    (h : ∀ i, ‖f i‖ ≤ M) (hu : ∀ i, ‖u i‖ = 1) :
    ‖∑ i, f i * u i‖ ≤ (supp f).card * M := by
  calc
    _ ≤ ∑ i, ‖f i * u i‖ := norm_sum_le _ _
    _ = ∑ i ∈ supp f, ‖f i‖ := by
      simp [supp, sum_filter, hu, ite_not]
      exact sum_congr rfl fun i _ => by split <;> simp_all only [norm_zero]
    _ ≤ ∑ _i ∈ supp f, M := sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- ana.finfourier.uncertainty.proof-by-largest-values -/
theorem largest (f : G → ℂ) (hf : f ≠ 0) :
    Fintype.card G ≤ (supp f).card * (supp (ft f)).card := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun i => ‖f i‖) univ_nonempty
  have pos : 0 < ‖f x‖ := by
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hf
    exact (norm_pos_iff.mpr hy).trans_le (hx y (mem_univ _))
  have forward (χ : AddChar G ℂ) : ‖ft f χ‖ ≤ (supp f).card * ‖f x‖ :=
    bound f (fun i => conj (χ i)) _ (fun i => hx i (mem_univ _))
      (fun i => by simp [χ.norm_apply])
  have back := bound (ft f) (fun χ => χ x) _ forward (fun χ => χ.norm_apply _)
  rw [inversion, norm_mul, Complex.norm_natCast, ← mul_assoc, mul_comm
    ((supp (ft f)).card : ℝ)] at back
  exact_mod_cast (le_of_mul_le_mul_right back pos)

def C (f : G → ℂ) : Matrix G G ℂ := Matrix.of fun x y => f (x-y)

lemma rankFourier (f : G → ℂ) : (C f).rank = (supp (ft f)).card := by
  let b := AddChar.complexBasis G
  let T := Matrix.toLin' (C f)
  have eigen (χ : AddChar G ℂ) : T (b χ) = ft f χ • b χ := by
    funext x
    simp only [T, b, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, C, Matrix.of_apply,
      AddChar.complexBasis_apply, Pi.smul_apply, smul_eq_mul, ft, sum_mul]
    refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => ?_
    change f (x-y) * χ y = f (x-y) * conj (χ (x-y)) * χ x
    rw [mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    simp
  have diag : LinearMap.toMatrix b b T = Matrix.diagonal (ft f) := by
    ext i j
    rw [LinearMap.toMatrix_apply, eigen, map_smul, Basis.repr_self]
    simp [Finsupp.single_apply, Matrix.diagonal_apply, eq_comm]
    split <;> simp_all only
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℂ G) (Pi.basisFun ℂ G)]
  change finrank ℂ (LinearMap.range T) = _
  have h := Matrix.rank_eq_finrank_range_toLin (LinearMap.toMatrix b b T) b b
  rw [Matrix.toLin_toMatrix, diag, Matrix.rank_diagonal, Fintype.card_subtype] at h
  exact h.symm

/-- ana.finfourier.uncertainty.proof-by-rank -/
theorem byRank (f : G → ℂ) (hf : f ≠ 0) :
    Fintype.card G ≤ (supp f).card * (supp (ft f)).card := by
  rw [← rankFourier]
  obtain ⟨s,hs,ht,hi⟩ := exists_linearIndependent ℂ (Set.range (C f).row)
  have : Finite s := (Set.finite_range (C f).row).subset hs
  let := Fintype.ofFinite s
  have size : (C f).rank = Fintype.card s := by
    rw [← Matrix.finrank_span_range_row, ← ht]
    have e : Set.range (Subtype.val : s → G → ℂ) = s := by ext; simp
    have d := (linearIndependent_iff_card_eq_finrank_span.mp hi).symm
    rw [e] at d
    exact d
  have rows (r : s) : (supp r.val).card = (supp f).card := by
    obtain ⟨x,hx⟩ := hs r.property
    rw [← hx]
    change (supp (fun y => f (x-y))).card = _
    apply card_bij' (fun y _ => x-y) (fun y _ => x-y) <;>
      simp [supp]
  have cover : univ ⊆ univ.biUnion (fun r : s => supp r.val) := by
    intro y _
    by_contra h
    have zero : Submodule.span ℂ s ≤ LinearMap.ker (LinearMap.proj y) := by
      apply Submodule.span_le.mpr
      intro r hr
      change r y = 0
      by_contra hn
      exact h (mem_biUnion.mpr ⟨⟨r,hr⟩,mem_univ _, by simp [supp,hn]⟩)
    rw [ht] at zero
    obtain ⟨z,hz⟩ := Function.ne_iff.mp hf
    have he := zero (Submodule.subset_span (Set.mem_range_self (f := (C f).row) (z+y)))
    change f (z+y-y) = 0 at he
    exact hz (by simpa using he)
  have h := (card_le_card cover).trans card_biUnion_le
  simpa [rows, size, mul_comm] using h

def evenFour (j : Fin 4) : ℂ := if j.val % 2 = 0 then 1 else 0
def fourHat (k : Fin 4) := ∑ j : Fin 4, evenFour j * (-Complex.I) ^ (k.val*j.val)

/-- ana.finfourier.false-points.witness -/
theorem four :
    (∀ k, fourHat k = 1 + (-1 : ℂ)^k.val) ∧
    (supp evenFour).card = 2 ∧ (supp fourHat).card = 2 ∧
    (supp evenFour).card * (supp fourHat).card = Fintype.card (Fin 4) := by
  have h (k : Fin 4) : fourHat k = 1 + (-1 : ℂ)^k.val := by
    change (∑ j : Fin 4, evenFour j * (-Complex.I) ^ (k.val*j.val)) = _
    rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
    norm_num [evenFour]
    rw [mul_comm k.val 2, pow_mul, Complex.I_sq]
  have a : (supp evenFour).card = 2 := by
    rw [supp, card_filter, show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
    norm_num [evenFour]
    decide
  have b : (supp fourHat).card = 2 := by
    rw [supp, card_filter, show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
    norm_num [h]
  exact ⟨h,a,b,by simp [a,b]⟩


end Arche.Lessons.FiniteFourier.Uncertainty
