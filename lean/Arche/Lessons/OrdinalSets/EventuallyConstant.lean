import Mathlib
import Arche.Lessons.OrdinalSets.Fodor
namespace Arche.Lessons.OrdinalSets.EventuallyConstant
open Set OmegaOne

theorem stationaryLimits : Stationary {l | Limit l} := by
  have limits : Club {l | Limit l} := by
    refine ⟨fun _ hl _ => hl, fun a => ?_⟩
    obtain ⟨_,l,ha,hl,_⟩ := climb a (fun _ _ _ => True) (fun _ x => by
      obtain ⟨y,hy⟩ := higher x
      exact ⟨y,hy,trivial⟩)
    exact ⟨l,hl,ha⟩
  intro C hc
  let D (i : ℕ) := if i = 0 then C else {l | Limit l}
  have clubs (i) : Club (D i) := by unfold D; split <;> assumption
  obtain ⟨a,_⟩ := higher ⟨0,lt_trans Ordinal.omega0_pos Ordinal.omega0_lt_omega_one⟩
  obtain ⟨x,hx,_⟩ := (meet D clubs).2 a
  exact ⟨x,by simpa [D] using mem_iInter.mp hx 1, by simpa [D] using mem_iInter.mp hx 0⟩

theorem unbounded {S : Set W} (h : Stationary S) : UB S := by
  intro a
  have tail : Club (Ioi a) := by
    constructor
    · intro l hl co
      obtain ⟨x,hx⟩ := hl.1
      obtain ⟨y,hy,yl,_⟩ := co x hx
      exact lt_trans hy yl
    · intro x
      obtain ⟨y,hy⟩ := higher (max a x)
      exact ⟨y,(le_max_left _ _).trans_lt hy,(le_max_right _ _).trans_lt hy⟩
  exact h _ tail

/-- x.logic.sets.eventually-constant.solution. Press down once per reciprocal. -/
theorem constantTail (f : W → ℝ)
    (h : ∀ l, Limit l → ∀ ε : ℝ, 0 < ε → ∃ b < l, ∀ x, b < x → x < l → |f x - f l| < ε) :
    ∃ a : W, ∀ x ≥ a, ∀ y ≥ a, f x = f y := by
  have step (n : ℕ) : ∃ b : W, ∀ x > b, ∀ y > b, |f x - f y| < 2 / (n + 1 : ℝ) := by
    let L := {l | Limit l}
    choose B reg close using fun l : L => h l l.property (1 / (n + 1 : ℝ)) (by positivity)
    obtain ⟨b,hb⟩ := Fodor.pressing stationaryLimits B reg
    refine ⟨b, fun x hx y hy => ?_⟩
    obtain ⟨l,⟨hl,eq⟩,gt⟩ := unbounded hb (max x y)
    subst b
    have p := close ⟨l,hl⟩ x hx ((le_max_left _ _).trans_lt gt)
    have q := close ⟨l,hl⟩ y hy ((le_max_right _ _).trans_lt gt)
    rw [abs_lt] at p q ⊢
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
    constructor <;> linarith
  choose B close using step
  obtain ⟨s,hs⟩ := bound _ (countable_range B)
  obtain ⟨a,ha⟩ := higher s
  refine ⟨a, fun x hx y hy => ?_⟩
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos (abs_pos.mpr (sub_ne_zero.mpr ne)))
  have p := (hs.1 (mem_range_self n)).trans_lt ha
  have q := close n x (p.trans_le hx) y (p.trans_le hy)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div] at q
  linarith
end Arche.Lessons.OrdinalSets.EventuallyConstant
