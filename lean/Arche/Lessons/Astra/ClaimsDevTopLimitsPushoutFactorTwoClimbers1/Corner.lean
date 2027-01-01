import Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Shared
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Corner
open Shared Set
open scoped Classical
variable {f g : ℝ → ℝ}

lemma bounds (hf : Hill f) (i : I) {x : ℝ} (hx : x ∈ seg i) :
    lo f i ≤ f x ∧ f x ≤ hi f i ∧
    ((lo f i = f x ∨ f x = hi f i) ↔ knot x) := by
  let t : ℝ := i.val
  have a : t ≤ x := hx.1
  have b : x ≤ t+1 := hx.2
  have mark : knot x ↔ x = t ∨ x = t + 1 := by
    unfold t at a b ⊢
    fin_cases i <;> norm_num [knot] at * <;> grind
  rw [mark]
  obtain ⟨m,c,ne,h⟩ := hf.affine i
  have h₀ := h t ⟨le_rfl,by change t ≤ t+1; linarith⟩
  have h₁ := h (t+1) ⟨by change t ≤ t+1; linarith,le_rfl⟩
  change min (f t) (f (t+1)) ≤ f x ∧ f x ≤ max (f t) (f (t+1)) ∧
    ((min (f t) (f (t+1)) = f x ∨ f x = max (f t) (f (t+1))) ↔ _)
  rw [h₀,h₁,h x hx]
  have inj (u v : ℝ) : m*u+c = m*v+c ↔ u = v := by
    rw [add_left_inj,mul_right_inj' ne]
  rcases lt_or_gt_of_ne ne with hm|hm
  · have hL := mul_le_mul_of_nonpos_left a hm.le
    have hR := mul_le_mul_of_nonpos_left b hm.le
    rw [min_eq_right (by linarith),max_eq_left (by linarith),inj,inj]
    exact ⟨by linarith,by linarith,by grind⟩
  · have hL := mul_le_mul_of_nonneg_left a hm.le
    have hR := mul_le_mul_of_nonneg_left b hm.le
    rw [min_eq_left (by linarith),max_eq_right (by linarith),inj,inj]
    exact ⟨by linarith,by linarith,by grind⟩

lemma end_iff (hf : Hill f) (hg : Hill g) (p : Pt) (e : Cell) (h : onCell f g p e) :
    (f p.1 = bot f g e ∨ f p.1 = top f g e) ↔ knot p.1 ∨ knot p.2 := by
  obtain ⟨a,b,c⟩ := bounds hf _ h.1
  obtain ⟨d,k,l⟩ := bounds hg _ h.2.1
  rw [← c,← l,← h.2.2]
  rw [← h.2.2] at d k
  unfold bot top
  simp only [min_def,max_def]
  split_ifs <;> grind

end Arche.Lessons.Astra.ClaimsDevTopLimitsPushoutFactorTwoClimbers1.Corner
