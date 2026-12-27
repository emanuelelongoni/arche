import Arche.Developments.DeckOfCards.Claim1
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevLinInvariantBlocksDeckOfCards1.Partner
open Arche.Developments.DeckOfCards.Claim1 (line mem_line finrank_line)
open Module Submodule
abbrev E := ℚ × ℚ

variable (a c d : ℚ)

def T (x : E) : E := (a*x.1+c*x.2,d*x.2)

def OtherLine (W : Submodule ℚ E) : Prop :=
  finrank ℚ W = 1 ∧ W ≠ line ℚ ∧ ∀ x ∈ W, T a c d x ∈ W

lemma forced {W : Submodule ℚ E} (h : OtherLine a c d W) : (c,d-a) ∈ W := by
  obtain ⟨w,hw,hy⟩ : ∃ w ∈ W, w.2 ≠ 0 := by
    by_contra! h0
    exact h.2.1 (Submodule.eq_of_le_of_finrank_eq (fun w hw => (mem_line w).mpr (h0 w hw))
      (h.1.trans (finrank_line ℚ).symm))
  have he : T a c d w - a • w = w.2 • (c,d-a) := by
    ext <;> simp [T] <;> ring
  have hm := W.sub_mem (h.2.2 w hw) (W.smul_mem a hw)
  rw [he] at hm
  simpa [smul_smul,hy] using W.smul_mem (w.2)⁻¹ hm

lemma only {W : Submodule ℚ E} (h : OtherLine a c d W) (ne : (c,d-a) ≠ (0:E)) :
    W = span ℚ {(c,d-a)} :=
  (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr (forced a c d h))
    ((finrank_span_singleton ne).trans h.1.symm)).symm

theorem certificate :
    (a ≠ d → (∃! W, OtherLine a c d W) ∧ OtherLine a c d (span ℚ {(c,d-a)})) ∧
    (a = d → c ≠ 0 → ¬ ∃ W, OtherLine a c d W) ∧
    (a = d → c = 0 → ∀ W : Submodule ℚ E, finrank ℚ W = 1 → ∀ x ∈ W, T a c d x ∈ W) := by
  refine ⟨fun h => ?_,?_,?_⟩
  · have hy := sub_ne_zero.mpr (Ne.symm h)
    have ne : (c,d-a) ≠ (0:E) := fun e => hy (congrArg Prod.snd e)
    have ok : OtherLine a c d (span ℚ {(c,d-a)}) := by
      refine ⟨finrank_span_singleton ne,?_,?_⟩
      · intro e
        have hm : (c,d-a) ∈ span ℚ {(c,d-a)} := mem_span_singleton_self _
        rw [e,mem_line] at hm
        exact hy hm
      · intro x hx
        obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
        exact mem_span_singleton.mpr ⟨r*d,by ext <;> simp [T] <;> ring⟩
    exact ⟨⟨_,ok,fun W hW => only a c d hW ne⟩,ok⟩
  · rintro rfl hc ⟨W,h⟩
    have ne : (c,a-a) ≠ (0:E) := fun e => hc (congrArg Prod.fst e)
    apply h.2.1
    apply Submodule.eq_of_le_of_finrank_eq _ (h.1.trans (finrank_line ℚ).symm)
    rw [only a c a h ne,span_singleton_le_iff_mem,mem_line]
    exact sub_self _
  · rintro rfl rfl W _ x hx
    rw [show T a 0 a x = a • x by ext <;> simp [T]]
    exact W.smul_mem a hx

end Arche.Lessons.Astra.ClaimsDevLinInvariantBlocksDeckOfCards1.Partner
