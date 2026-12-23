import Arche.Lessons.Forcing.OrderTools

namespace Arche.Lessons.Forcing.Linked

open Set Cardinal

universe u
variable {P : Type u} [PartialOrder P]

/-- The conditions below some `p β` with `β ≥ α`. -/
def tail (p : Omega1 → P) (α : Omega1) : Set P := {q | ∃ β, α ≤ β ∧ q ≤ p β}

theorem tail_anti (p : Omega1 → P) {α β : Omega1} (h : α ≤ β) : tail p β ⊆ tail p α :=
  fun _ ⟨γ, l, hq⟩ => ⟨γ, h.trans l, hq⟩

theorem tail_down (p : Omega1 → P) {α : Omega1} {q r : P} (hq : q ∈ tail p α) (h : r ≤ q) :
    r ∈ tail p α := by
  obtain ⟨β, l, k⟩ := hq
  exact ⟨β, l, h.trans k⟩

/-- Step 1. From some level on, every condition of the level is compatible with every tail. -/
theorem good_level (ccc : CCC P) (p : Omega1 → P) :
    ∃ α₀, ∀ β, α₀ < β → ∀ q ∈ tail p α₀, ∃ r ∈ tail p β, Compatible q r := by
  by_contra! bad
  choose next _ q hq apart using bad
  -- the recursion: each new index lies beyond the `next` of all earlier ones
  obtain ⟨x, hx⟩ := choose_along (fun S a => ∀ y ∈ S, next y ≤ a) (by
    intro S hS
    obtain ⟨b, hb⟩ := exists_above (hS.image next)
    exact ⟨b, fun y hy => hb _ (mem_image_of_mem _ hy)⟩)
  have anti : ∀ a b, a < b → ¬ Compatible (q (x a)) (q (x b)) := by
    intro a b l
    exact apart (x a) _ (tail_anti p (hx b _ (mem_image_of_mem x l)) (hq (x b)))
  obtain ⟨a, b, ne, c⟩ := ccc.exists_pair fun a => q (x a)
  rcases lt_or_gt_of_ne ne with l | l
  · exact anti a b l c
  · exact anti b a l c.symm

/-- Step 2: part (a). -/
theorem linked (ma : MartinAt.{u} ℵ₁) (ccc : CCC P) (p : Omega1 → P) :
    ∃ A : Set Omega1, ¬ A.Countable ∧ ∀ a ∈ A, ∀ b ∈ A, Compatible (p a) (p b) := by
  obtain ⟨α₀, good⟩ := good_level ccc p
  let W := {q // q ∈ tail p α₀}
  have inW {q r : W} (h : Compatible q.1 r.1) : Compatible q r := by
    obtain ⟨s, a, b⟩ := h
    exact ⟨⟨s, tail_down p q.2 a⟩, a, b⟩
  have cccW : CCC W := by
    intro A hA
    have : (Subtype.val '' A).Countable := ccc _ (by
      rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ ne c
      exact hA q hq r hr (fun e => ne (congrArg _ e)) (inW c))
    exact countable_of_injective_of_countable_image Subtype.val_injective.injOn this
  have : Nonempty W := ⟨⟨p α₀, α₀, le_rfl, le_rfl⟩⟩
  have dense (β : {β // α₀ < β}) : IsDense {q : W | q.1 ∈ tail p β.1} := by
    intro q
    obtain ⟨r, hr, s, sq, sr⟩ := good β.1 β.2 q.1 q.2
    exact ⟨⟨s, tail_down p q.2 sq⟩, tail_down p hr sr, sq⟩
  obtain ⟨G, hG, meets⟩ := ma W cccW {β // α₀ < β} (fun β => {q | q.1 ∈ tail p β.1})
    ((mk_subtype_le _).trans mk_omega1.le) dense
  refine ⟨{γ | ∃ q ∈ G, q.1 ≤ p γ}, uncountable_of_unbounded fun a => ?_, ?_⟩
  · obtain ⟨β, hβ⟩ := exists_after (max a α₀)
    obtain ⟨q, hq, γ, l, h⟩ := meets ⟨β, (le_max_right _ _).trans_lt hβ⟩
    exact ⟨γ, ⟨q, hq, h⟩, ((le_max_left _ _).trans_lt hβ).trans_le l⟩
  · rintro a ⟨q, hq, qa⟩ b ⟨r, hr, rb⟩
    obtain ⟨s, _, sq, sr⟩ := hG.down hq hr
    exact ⟨s.1, le_trans sq qa, le_trans sr rb⟩

/-- `logic.forcing.linked.proof`. Under `MA` for `ℵ₁`: (a) among `ω₁` conditions of a ccc order
uncountably many are pairwise compatible; (b) the product of two ccc orders is ccc. -/
theorem many_compatible (ma : MartinAt.{u} ℵ₁) (ccc : CCC P) :
    (∀ p : Omega1 → P, ∃ A : Set Omega1, ¬ A.Countable ∧
      ∀ a ∈ A, ∀ b ∈ A, Compatible (p a) (p b)) ∧
    ∀ (Q : Type u) [PartialOrder Q], CCC Q → CCC (P × Q) := by
  refine ⟨linked ma ccc, fun Q _ cccQ => ccc_of_pairs fun f => ?_⟩
  -- Step 3
  obtain ⟨A, unc, hA⟩ := linked ma ccc fun a => (f a).1
  obtain ⟨e, inj, he⟩ := exists_family unc
  obtain ⟨B, uncB, hB⟩ := linked ma cccQ fun a => (f (e a)).2
  have two : ∃ a ∈ B, ∃ b ∈ B, a ≠ b := by
    by_contra! k
    exact uncB (Set.Subsingleton.countable fun a ha b hb => k a ha b hb)
  obtain ⟨a, ha, b, hb, ne⟩ := two
  obtain ⟨r, r1, r2⟩ := hA _ (he a) _ (he b)
  obtain ⟨s, s1, s2⟩ := hB a ha b hb
  exact ⟨e a, e b, inj.ne ne, (r, s), ⟨r1, s1⟩, ⟨r2, s2⟩⟩

end Arche.Lessons.Forcing.Linked
