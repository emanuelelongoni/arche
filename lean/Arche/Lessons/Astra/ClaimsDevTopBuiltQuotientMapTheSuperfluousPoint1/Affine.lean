import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopBuiltQuotientMapTheSuperfluousPoint1.Affine

open Set

def Segment (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ m c : ℝ, ∀ t ∈ Icc a b, f t = m * t + c

def Pieces (f : ℝ → ℝ) : Prop :=
  Segment f 0 (1/4) ∧ Segment f (1/4) (1/2) ∧
  Segment f (1/2) (3/4) ∧ Segment f (3/4) 1

private lemma agree {f g : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (hf : Segment f a b) (hg : Segment g a b) (ha : f a = g a) (hb : f b = g b) :
    EqOn f g (Icc a b) := by
  obtain ⟨m,c,h⟩ := hf
  obtain ⟨n,d,k⟩ := hg
  rw [h a (left_mem_Icc.mpr ab.le), k a (left_mem_Icc.mpr ab.le)] at ha
  rw [h b (right_mem_Icc.mpr ab.le), k b (right_mem_Icc.mpr ab.le)] at hb
  have e : (m-n)*(b-a) = 0 := by linarith
  obtain rfl := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_pos.mpr ab).ne')
  obtain rfl := add_left_cancel ha
  intro t ht
  exact (h t ht).trans (k t ht).symm

private lemma reflect {f : ℝ → ℝ} {a b c d : ℝ} (h : Segment f c d)
    (ha : 1-a = d) (hb : 1-b = c) : Segment (fun t => f (1-t)) a b := by
  obtain ⟨m,n,k⟩ := h
  refine ⟨-m,m+n,?_⟩
  rintro t ⟨ht,hu⟩
  dsimp
  rw [k (1-t) (by constructor <;> linarith)]
  ring

private lemma fixed {f : ℝ → ℝ} {a b c : ℝ} (ab : a < b)
    (hf : Segment f a b) (ha : f a = c) (hb : f b = c) :
    EqOn f (fun _ => c) (Icc a b) :=
  agree ab hf ⟨0,c,by simp⟩ ha hb

theorem certificate (f : ℝ → ℝ) (h : Pieces f) :
    ((∀ t ∈ Icc (0:ℝ) 1, f t = f (1-t)) ↔ f 0 = f 1 ∧ f (1/4) = f (3/4)) ∧
    ((∀ t ∈ Icc (1/4:ℝ) (3/4), f t = f (1/2)) ↔
      f (1/4) = f (1/2) ∧ f (1/2) = f (3/4)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro e
    exact ⟨by simpa using e 0 (by constructor <;> norm_num),
      by simpa only [show (1:ℝ)-1/4 = 3/4 by norm_num] using e (1/4) (by constructor <;> norm_num)⟩
  · rintro ⟨e,k⟩
    have l : ∀ t ∈ Icc (0:ℝ) (1/2), f t = f (1-t) := by
      rintro t ⟨ht,hu⟩
      rcases le_total t (1/4) with hl|hl
      · exact agree (by norm_num) h₁ (reflect h₄ (by norm_num) (by norm_num))
          (by norm_num; exact e) (by norm_num; exact k) ⟨ht,hl⟩
      · exact agree (by norm_num) h₂ (reflect h₃ (by norm_num) (by norm_num))
          (by norm_num; exact k) (by norm_num) ⟨hl,hu⟩
    rintro t ⟨ht,hu⟩
    rcases le_total t (1/2) with hl|hl
    · exact l t ⟨ht,hl⟩
    · simpa using (l (1-t) (by constructor <;> linarith)).symm
  · intro e
    exact ⟨e _ (by constructor <;> norm_num), (e _ (by constructor <;> norm_num)).symm⟩
  · rintro ⟨e,k⟩ t ⟨ht,hu⟩
    rcases le_total t (1/2) with hl|hl
    · exact fixed (by norm_num) h₂ e rfl ⟨ht,hl⟩
    · exact fixed (by norm_num) h₃ rfl k.symm ⟨hl,hu⟩

end Arche.Lessons.Astra.ClaimsDevTopBuiltQuotientMapTheSuperfluousPoint1.Affine
