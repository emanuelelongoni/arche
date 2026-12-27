import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Balance

def Rests (a b x : ℝ) : Prop := 0 < x ∧ x < 1 ∧ a / x = b / (1-x)

theorem balance {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Rests a b x ↔ x = a / (a+b) := by
  have hp := add_pos ha hb
  constructor
  · rintro ⟨hx,hy,h⟩
    rw [div_eq_div_iff hx.ne' (sub_pos.mpr hy).ne'] at h
    rw [eq_div_iff hp.ne']
    nlinarith
  · rintro rfl
    have ht : a / (a+b) < 1 := (div_lt_one hp).mpr (by linarith)
    refine ⟨by positivity, ht, ?_⟩
    rw [div_eq_div_iff (by positivity) (sub_pos.mpr ht).ne']
    field_simp
    ring

theorem between_two :
    (∀ a b : ℝ, 0 < a → 0 < b → ∀ x, Rests a b x ↔ x = a / (a+b)) ∧
    (∀ x, Rests 1 1 x ↔ x = 1/2) ∧ (∀ x, Rests 1 3 x ↔ x = 1/4) ∧
    (∀ x, Rests 2 1 x ↔ x = 2/3) := by
  refine ⟨fun _ _ ha hb _ => balance ha hb, ?_, ?_, ?_⟩
  all_goals intro x; rw [balance (by norm_num) (by norm_num)]; norm_num
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle2.Balance
