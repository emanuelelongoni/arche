import Arche.Lessons.Descriptions


namespace Arche.Lessons.Astra.ClaimsDevPhilAbsentStandInRootOfOne2.Choices

open Arche.Lessons.Descriptions

private lemma two_roots {a b k : ℤ} (ha : a*a = k) (hb : b*b = k) (hne : a ≠ b) :
    ¬ ExactlyOne (fun x : ℤ => x*x = k) := by
  rintro ⟨z, _, h⟩
  exact hne ((h a ha).trans (h b hb).symm)

theorem look_up :
    (agree (10:ℤ)).pick (fun x => x+7 = 4) = -3 ∧
    (agree (10:ℤ)).pick (fun x => x*x = 9) = 10 ∧
    (10:ℤ)*10 ≠ 9 ∧
    (agree (10:ℤ)).pick (fun x => x*x = 0) = 0 ∧
    (agree (10:ℤ)).pick (fun x => x+x = 5) = 10 ∧
    (∀ x : ℤ, x+x ≠ 5) := by
  have none : ∀ x : ℤ, x+x ≠ 5 := by omega
  refine ⟨StandIn.pick_eq _ _ _ (by norm_num) (by intro y hy; omega),
    agree_pick _ (two_roots (a := 3) (b := -3) (by norm_num) (by norm_num) (by decide)),
    by norm_num, StandIn.pick_eq _ _ _ (by norm_num) ?_, agree_pick _ ?_, none⟩
  · intro y hy
    exact (mul_eq_zero.mp hy).elim id id
  · rintro ⟨x, hx, _⟩
    exact none x hx

theorem what_is_certain {M : Type*} (F G : M → Prop) (h : ¬∃ x, F x)
    (yes : ∃ x, G x) (no : ∃ x, ¬ G x) :
    (∀ e : StandIn M, G (e.pick F) ∨ ¬ G (e.pick F)) ∧
    (∃ e : StandIn M, ¬ G (e.pick F)) ∧
    (∀ e : StandIn M, ¬ F (e.pick F)) ∧
    (∃ e : StandIn M, G (e.pick F)) := by
  have hF : ¬ ExactlyOne F := fun ⟨x,hx,_⟩ => h ⟨x,hx⟩
  obtain ⟨a, ha⟩ := yes
  obtain ⟨b, hb⟩ := no
  exact ⟨fun _ => Classical.em _, ⟨agree b, by rwa [agree_pick b hF]⟩,
    fun e he => h ⟨e.pick F, he⟩, ⟨agree a, by rwa [agree_pick a hF]⟩⟩

theorem surely_itself :
    (∀ e : StandIn ℤ, let z := e.pick (fun x => x+x = 6); z = 3 ∧ z+z = 6) ∧
    (∃ e : StandIn ℤ, let z := e.pick (fun x => x*x = 4); z = 7 ∧ z*z ≠ 4) ∧
    (∀ e : StandIn ℤ, e.pick (fun x => x*0 = 0) * 0 = 0) ∧
    (∀ e : StandIn ℤ, let z := e.pick (fun x => x+1 = x); z+1 ≠ z) := by
  refine ⟨fun e => ?_, ⟨agree 7, ?_⟩, fun _ => mul_zero _, fun _ => by dsimp; omega⟩
  · have h := e.pick_eq (fun x => x+x = 6) 3 (by decide) (by intro x hx; omega)
    simp [h]
  · have h := two_roots (a := 2) (b := -2) (k := 4) (by decide) (by decide) (by decide)
    norm_num [agree_pick 7 h]

end Arche.Lessons.Astra.ClaimsDevPhilAbsentStandInRootOfOne2.Choices
