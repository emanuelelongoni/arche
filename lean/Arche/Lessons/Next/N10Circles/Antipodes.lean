import Arche.Lessons.Next.N10Circles.SharedD

/-! x.geo.circles.antipodes.solution: the map `z ↦ -1 / conj z` is a product of three inversions and
not of fewer. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.Antipodes

open Complex OnePoint SharedD
open Arche.Lessons.CircleInversion.Shared Arche.Lessons.CircleInversion.Circles
open scoped ComplexConjugate MatrixGroups

/-- The map `z ↦ -1 / conj z` with `0 ↦ ∞` and `∞ ↦ 0`. -/
def anti (z : Plane) : Plane :=
  OnePoint.elim z ((0 : ℂ) : Plane) fun x => if x = 0 then ∞ else ((-1 / conj x : ℂ) : Plane)

lemma anti_infty : anti ∞ = ((0 : ℂ) : Plane) := rfl
lemma anti_zero : anti ((0 : ℂ) : Plane) = ∞ := by simp [anti]
lemma anti_coe {x : ℂ} (h : x ≠ 0) : anti x = ((-1 / conj x : ℂ) : Plane) := by simp [anti, h]

/-! ### Steps 1 and 2: three inversions -/

/-- The half turn `w ↦ -w` is the product of the reflections in the real and in the imaginary
line. -/
lemma half_turn (x : ℂ) : refl 1 0 (refl I 0 x) = ((-x : ℂ) : Plane) := by
  rw [refl_I, bar_coe, refl_zero one_ne_zero]; simp

/-- The inversion in the unit circle followed by the half turn. -/
lemma three : anti = refl 1 0 ∘ refl I 0 ∘ inv 0 1 := by
  funext z
  simp only [Function.comp]
  induction z using OnePoint.rec with
  | infty => rw [anti_infty, inv_infty, half_turn, neg_zero]
  | coe x =>
    by_cases h : x = 0
    · subst h; rw [anti_zero, inv_centre, refl_infty, refl_infty]
    · rw [anti_coe h, inv_coe 1 h, half_turn, OnePoint.coe_eq_coe, sub_zero]
      push_cast; ring

lemma keeps : Keeps anti := by
  rw [three]
  have r {w : ℂ} (hw : w ≠ 0) : Keeps (refl w 0) := inversion_keeps (.inr ⟨w, 0, hw, rfl, rfl⟩)
  exact (r one_ne_zero).comp ((r I_ne_zero).comp fun _ => inv_gen 0 one_pos)

/-- There is no fixed point: `z * conj z = -1` is impossible. -/
lemma no_fixed (z : Plane) : anti z ≠ z := by
  induction z using OnePoint.rec with
  | infty => rw [anti_infty]; exact coe_ne_infty _
  | coe x =>
    by_cases h : x = 0
    · subst h; rw [anti_zero]; exact infty_ne_coe _
    · rw [anti_coe h, Ne, OnePoint.coe_eq_coe, div_eq_iff ((map_ne_zero _).mpr h), mul_conj]
      intro e
      have : normSq x = -1 := by exact_mod_cast e.symm
      linarith [normSq_nonneg x]

lemma not_inversion {C : Set Plane} (hC : GenCircle C) : ¬InversionIn C anti := by
  intro h
  obtain ⟨z, hz⟩ : C.Nonempty := by
    rcases hC with ⟨a, s, hs, rfl⟩ | ⟨w, t, -, rfl⟩
    · exact ⟨((a + s : ℂ) : Plane), by simp [abs_of_pos hs]⟩
    · exact ⟨∞, infty_mem_line _ _⟩
  exact no_fixed z (inversion_fixes h hz)

/-! ### Step 3: one or two are not enough -/

/-- The map is not fractional linear. -/
lemma not_frac (M : GL (Fin 2) ℂ) : ¬∀ z, anti z = M • z := by
  intro h
  -- on the unit circle `M` agrees with `z ↦ -z`
  have unit {z : ℂ} (hz : ‖z‖ = 1) : M • (z : Plane) = ((-z : ℂ) : Plane) := by
    have z0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [← h, anti_coe z0, OnePoint.coe_eq_coe, div_eq_iff ((map_ne_zero _).mpr z0), neg_mul,
      mul_conj, normSq_eq_norm_sq, hz]
    norm_num
  -- so they are equal, because they agree at the three points `1`, `-1`, `I`
  let H : GL (Fin 2) ℂ := gl (-1) 0 0 1 (by norm_num)
  have hH (z : ℂ) : H • (z : Plane) = ((-z : ℂ) : Plane) := by rw [gl_coe]; simp
  have fx {z : ℂ} (hz : ‖z‖ = 1) : (H⁻¹ * M) • (z : Plane) = z := by
    rw [mul_smul, unit hz, inv_smul_eq_iff, hH]
  have ne {x y : ℂ} (n : x ≠ y) : (x : Plane) ≠ y := fun e => n (OnePoint.coe_injective e)
  have n1 : (1 : ℂ) ≠ -1 := by norm_num
  have n2 : (1 : ℂ) ≠ I := fun e => by simpa using congrArg re e
  have n3 : (-1 : ℂ) ≠ I := fun e => by simpa using congrArg re e
  have two := three_fixed _ (ne n1) (ne n2) (ne n3) (fx (by simp)) (fx (by simp)) (fx (by simp))
    ((2 : ℂ) : Plane)
  -- but `- z * conj z = -1` is false for `z = 2`
  rw [mul_smul, inv_smul_eq_iff, hH, ← h, anti_coe two_ne_zero, OnePoint.coe_eq_coe, map_ofNat] at two
  norm_num at two

/-- The product of two inversions is a fractional linear map. -/
lemma two_frac {s t : Plane → Plane} (hs : IsInversion s) (ht : IsInversion t) :
    IsFrac (s ∘ t) := by
  obtain ⟨_, -, hs⟩ := hs
  obtain ⟨_, -, ht⟩ := ht
  obtain ⟨M, hM⟩ := inversion_form hs
  obtain ⟨N, hN⟩ := inversion_form ht
  exact ⟨M * cj N, fun z => by rw [Function.comp, hM, hN, bar_smul, bar_bar, mul_smul]⟩

/-- x.geo.circles.antipodes.solution, both parts. -/
theorem antipodes :
    -- (a)
    ((∀ C, GenCircle C → GenCircle (anti '' C)) ∧ ∀ C, GenCircle C → ¬InversionIn C anti) ∧
    -- (b)
    IsLeast {n | ∃ L : List (Plane → Plane), L.length = n ∧ (∀ s ∈ L, IsInversion s) ∧
      anti = L.foldr (· ∘ ·) id} 3 := by
  refine ⟨⟨keeps, fun C => not_inversion⟩, ⟨[refl 1 0, refl I 0, inv 0 1], rfl, ?_, three⟩, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact isInversion_refl one_ne_zero 0
    · exact isInversion_refl I_ne_zero 0
    · exact isInversion_inv 0 one_pos
  · rintro n ⟨L, rfl, hL, e⟩
    match L with
    | [] => exact (no_fixed ∞ (congrFun e ∞)).elim
    | [s] =>
      obtain ⟨C, hC, h⟩ := hL s (by simp)
      obtain rfl : anti = s := e
      exact (not_inversion hC h).elim
    | [s, t] =>
      obtain ⟨M, hM⟩ := two_frac (hL s (by simp)) (hL t (by simp))
      exact (not_frac M fun z => (congrFun e z).trans (hM z)).elim
    | _ :: _ :: _ :: _ => simp

end Arche.Lessons.Next.N10Circles.Antipodes
end
