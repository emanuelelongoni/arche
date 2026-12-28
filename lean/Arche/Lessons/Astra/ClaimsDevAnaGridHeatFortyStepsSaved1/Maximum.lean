import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Maximum
noncomputable section

open Finset

section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- At the fixed ends of the rod we take both neighbours equal to the end itself.
For a ring we use the cyclic neighbours. -/
def system (r l : ι → ι) (s : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun w j := w j - s * (w (r j) - 2 * w j + w (l j))
  map_add' u v := by ext j; simp only [Pi.add_apply]; ring
  map_smul' a u := by ext j; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

lemma bounds (r l : ι → ι) {s : ℝ} (hs : 0 < s) (w : ι → ℝ) {a b : ℝ}
    (h : ∀ j, a ≤ system r l s w j ∧ system r l s w j ≤ b) :
    ∀ j, a ≤ w j ∧ w j ≤ b := by
  obtain ⟨i, _, low⟩ := exists_min_image univ w univ_nonempty
  obtain ⟨k, _, high⟩ := exists_max_image univ w univ_nonempty
  have cold : 0 ≤ w (r i) - 2 * w i + w (l i) := by
    linarith [low (r i) (mem_univ _), low (l i) (mem_univ _)]
  have hot : w (r k) - 2 * w k + w (l k) ≤ 0 := by
    linarith [high (r k) (mem_univ _), high (l k) (mem_univ _)]
  intro j
  have hw : w k ≤ system r l s w k := by
    change w k ≤ w k - s * (w (r k) - 2 * w k + w (l k))
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hot]
  exact ⟨((h i).1.trans (sub_le_self _ (mul_nonneg hs.le cold))).trans (low j (mem_univ _)),
    (high j (mem_univ _)).trans (hw.trans (h k).2)⟩

lemma bijective (r l : ι → ι) {s : ℝ} (hs : 0 < s) :
    Function.Bijective (system r l s) := by
  have hi : Function.Injective (system r l s) := by
    intro w u he
    have hz : system r l s (w - u) = 0 := by rw [map_sub, he, sub_self]
    have h := bounds r l hs (w - u) (a := 0) (b := 0) (by simp [hz])
    exact sub_eq_zero.mp (funext fun j => le_antisymm (h j).2 (h j).1)
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

end

variable {M : ℕ}

def Rod (s : ℝ) (v w : Fin (M + 1) → ℝ) : Prop :=
  w 0 = 0 ∧ w (Fin.last M) = 0 ∧ ∀ j : Fin (M + 1), 0 < j.val → ∀ h : j.val < M,
    w j - s * (w ⟨j.val + 1, by omega⟩ - 2 * w j + w ⟨j.val - 1, by omega⟩) = v j

def data (v : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :=
  if 0 < j.val ∧ j.val < M then v j else 0

def right (j : Fin (M + 1)) :=
  if h : 0 < j.val ∧ j.val < M then (⟨j.val + 1, by omega⟩ : Fin (M + 1)) else j

def left (j : Fin (M + 1)) :=
  if 0 < j.val ∧ j.val < M then (⟨j.val - 1, by omega⟩ : Fin (M + 1)) else j

lemma rod_iff (s : ℝ) (v w : Fin (M + 1) → ℝ) :
    Rod s v w ↔ system right left s w = data v := by
  have endpt (x : ℝ) : x - s * (x - 2 * x + x) = x := by ring
  constructor
  · rintro ⟨h0,hM,h⟩
    funext j
    by_cases hj : 0 < j.val ∧ j.val < M
    · simpa only [system, LinearMap.coe_mk, AddHom.coe_mk, data, right, left,
        dite_eq_left hj, ite_eq_left hj] using h j hj.1 hj.2
    have hw : w j = 0 := by
      rcases (show j = 0 ∨ j = Fin.last M by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega) with rfl|rfl
      · exact h0
      · exact hM
    simp only [system, LinearMap.coe_mk, AddHom.coe_mk, data, right, left,
      dite_eq_right hj, ite_eq_right hj, endpt, hw]
  · intro h
    refine ⟨?_, ?_, fun j h1 h2 => ?_⟩
    · simpa [system, data, right, left, endpt] using congrFun h 0
    · simpa [system, data, right, left, endpt] using congrFun h (Fin.last M)
    · simpa only [system, LinearMap.coe_mk, AddHom.coe_mk, data, right, left,
        dite_eq_left (And.intro h1 h2), ite_eq_left (And.intro h1 h2)] using congrFun h j

/-- The extrema of the data include the two fixed zeros and exactly the
interior values of v, even when the interior is empty. -/
theorem rod (s : ℝ) (hs : 0 < s) (v : Fin (M + 1) → ℝ) :
    (∃! w, Rod s v w) ∧ ∀ w, Rod s v w → ∀ j,
      univ.inf' univ_nonempty (data v) ≤ w j ∧ w j ≤ univ.sup' univ_nonempty (data v) := by
  obtain ⟨inj, onto⟩ := bijective (@right M) left hs
  obtain ⟨w, hw⟩ := onto (data v)
  constructor
  · exact ⟨w, (rod_iff _ _ _).mpr hw, fun u hu => inj (((rod_iff _ _ _).mp hu).trans hw.symm)⟩
  · intro u hu
    apply bounds right left hs
    intro j
    rw [(rod_iff _ _ _).mp hu]
    exact ⟨inf'_le _ (mem_univ j), le_sup' _ (mem_univ j)⟩


/-- One step on a ring cannot enlarge the maximum absolute error. -/
theorem ring_error {N : ℕ} [NeZero N] (s ε : ℝ) (hs : 0 < s) (v w δ η : ZMod N → ℝ)
    (step : ∀ j, w j - s * (w (j+1) - 2 * w j + w (j-1)) = v j)
    (perturbed : ∀ j, (w+η) j - s * ((w+η) (j+1) - 2 * (w+η) j + (w+η) (j-1)) = (v+δ) j)
    (err : ∀ j, |δ j| ≤ ε) : ∀ j, |η j| ≤ ε := by
  let r (j : ZMod N) := j + 1
  let l (j : ZMod N) := j - 1
  have hw : system r l s w = v := funext step
  have hp : system r l s (w + η) = v + δ := funext perturbed
  rw [map_add, hw] at hp
  have he : system r l s η = δ := add_left_cancel hp
  have h := bounds r l hs η (a := -ε) (b := ε)
    (fun j => by rw [he]; exact abs_le.mp (err j))
  exact fun j => abs_le.mpr (h j)

end
end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Maximum
