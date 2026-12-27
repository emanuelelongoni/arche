import Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Fill
import Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Core
import Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Pieces

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Dust
open Set Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Shared Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Core Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Fill Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Pieces

private lemma small (k : ℕ) (t : ℝ) (lo : (1/3:ℝ)^(k+1) ≤ t) (hi : t < (1/3:ℝ)^k) :
    Pieces (shadow cantorSet cantorSet t) (2^k) := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) lo
  induction k generalizing t with
  | zero =>
    norm_num at lo hi
    rw [fill t lo (by linarith), pow_zero]
    exact one ht
  | succ k ih =>
    obtain ⟨hl,hu,hs⟩ := shrink lo hi
    have e : shadow cantorSet cantorSet t = splitSet (shadow cantorSet cantorSet (3*t)) :=
      (congrArg (fun A => shadow A cantorSet t) cantorSet_eq_union_halves).trans
        (split_shadow cantorSet cantorSet t)
    rw [e, pow_succ']
    apply double (ih _ hl hu (by positivity))
    intro z hz
    obtain ⟨a,b⟩ := bounds cantorSet_subset_unitInterval cantorSet_subset_unitInterval
      (by positivity : 0 ≤ 3*t) hz
    exact ⟨a,by linarith⟩

/-- Coordinates (u, t*u) of the perpendicular feet: residual dot (1,t) vanishes. -/
def feet (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = t*p.1 ∧ ∃ x ∈ cantorSet, ∃ y ∈ cantorSet, (x-p.1) + t*(y-p.2) = 0}

theorem certificate (t : ℝ) (ht : 0 < t) :
    (1/3 ≤ t → t ≤ 3 → shadow cantorSet cantorSet t = Icc 0 (1+t)) ∧
    (∀ k : ℕ, (1/3:ℝ)^(k+1) ≤ t → t < (1/3:ℝ)^k →
      Pieces (shadow cantorSet cantorSet t) (2^k)) ∧
    (∀ k : ℕ, 3^k < t → t ≤ 3^(k+1) → Pieces (shadow cantorSet cantorSet t) (2^k)) ∧
    feet t = (fun z => (z/(1+t^2),t*(z/(1+t^2)))) '' shadow cantorSet cantorSet t := by
  refine ⟨fill t, fun k => small k t, ?_, ?_⟩
  · intro k lo hi
    rw [swap _ ht]
    apply scale _ ht
    apply small
    · simpa only [one_div, inv_pow] using one_div_le_one_div_of_le ht hi
    · simpa only [one_div, inv_pow] using one_div_lt_one_div_of_lt (by positivity) lo
  · have hn : 0 < 1+t^2 := by positivity
    ext ⟨u,v⟩
    constructor
    · rintro ⟨hv,x,hx,y,hy,he⟩
      change v = t*u at hv
      change x-u+t*(y-v) = 0 at he
      subst v
      have e : (x+t*y)/(1+t^2) = u := (div_eq_iff hn.ne').mpr (by linarith)
      exact ⟨_,⟨x,hx,y,hy,rfl⟩,by simp [e]⟩
    · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,he⟩
      rw [← he]
      refine ⟨rfl,x,hx,y,hy,?_⟩
      dsimp
      field_simp
      ring

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight3.Dust
