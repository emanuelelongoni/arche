import Mathlib
import Arche.Lessons.GroupProofs.Order.ChainsAndFixedPoints
import Arche.Lessons.GroupProofs.Order.ZornsLemma

/-!
# Worked solutions on the equivalents of Zorn's lemma, exercises 8 to 15
-/

namespace Arche.Lessons.Sol.L2.B36

open Arche.Lessons.GroupProofs.Order.ChainsAndFixedPoints
open Arche.Lessons.GroupProofs.Order.ChoiceEquivalents

universe u v

/-- `x.grp.order.zorn-equivalents.08.solution`. The missing step, in the least tower `M` above `a`:
with the known dichotomy for extreme elements, `x < s` gives that `x` is not an upper bound of `C`,
and an element `c` of `C` with `x < c`; so `f x ≤ c ≤ s`, and `s` is extreme. -/
theorem sol08 {P : Type u} [PartialOrder P] (f : P → P) (hf : ∀ x, x ≤ f x) (a : P)
    (known : ∀ c ∈ leastTower f a, Extreme f a c → ∀ x ∈ leastTower f a, x ≤ c ∨ f c ≤ x)
    (C : Set P) (hC : ∀ c ∈ C, c ∈ leastTower f a ∧ Extreme f a c) (hne : C.Nonempty)
    (hch : IsChain (· ≤ ·) C) (s : P) (hs : IsLUB C s) :
    (∀ x ∈ leastTower f a, x < s →
      x ∉ upperBounds C ∧ (∃ c ∈ C, ¬ c ≤ x ∧ c ≤ f c ∧ ¬ f c ≤ x ∧ x ≤ c ∧ x ≠ c) ∧
      ∃ c ∈ C, x < c ∧ f x ≤ c ∧ c ≤ s) ∧
    s ∈ leastTower f a ∧ Extreme f a s := by
  have main : ∀ x ∈ leastTower f a, x < s →
      x ∉ upperBounds C ∧ (∃ c ∈ C, ¬ c ≤ x ∧ c ≤ f c ∧ ¬ f c ≤ x ∧ x ≤ c ∧ x ≠ c) ∧
      ∃ c ∈ C, x < c ∧ f x ≤ c ∧ c ≤ s := by
    intro x hx hxs
    have hub : x ∉ upperBounds C := fun h => hxs.not_ge (hs.2 h)
    have : ∃ c ∈ C, ¬ c ≤ x := by
      by_contra h
      push Not at h
      exact hub h
    obtain ⟨c, hc, hcx⟩ := this
    have hfc : ¬ f c ≤ x := fun h => hcx ((hf c).trans h)
    have hxc : x ≤ c := (known c (hC c hc).1 (hC c hc).2 x hx).resolve_right hfc
    have hne' : x ≠ c := fun h => hcx h.ge
    have hlt : x < c := lt_of_le_of_ne hxc hne'
    exact ⟨hub, ⟨c, hc, hcx, hf c, hfc, hxc, hne'⟩,
      c, hc, hlt, (hC c hc).2 x hx hlt, hs.1 hc⟩
  refine ⟨main, leastTower_isTower.sup C (fun c hc => (hC c hc).1) hne hch s hs,
    fun x hx hxs => ?_⟩
  obtain ⟨c, -, -, h1, h2⟩ := (main x hx hxs).2.2
  exact h1.trans h2

/-- `x.grp.order.zorn-equivalents.09.solution`. Steps (1) to (4) hold in every poset with the
hypothesis; in `[0, 1]` with `x n = 1/2 - 1/(n+3)` the upper bound `1/2` of the chain is not
maximal. -/
theorem sol09 :
    (∀ (P : Type u) [PartialOrder P], Nonempty P →
      (∀ C : Set P, C.Nonempty → IsChain (· ≤ ·) C → ∃ b, ∀ x ∈ C, x ≤ b) →
      ∃ x : ℕ → P, (∀ n, ¬ IsMax (x n) → x n < x (n + 1)) ∧
        ((∃ n, IsMax (x n)) ∨
          ((∀ n, x n < x (n + 1)) ∧ IsChain (· ≤ ·) (Set.range x) ∧
            ∃ b, ∀ y ∈ Set.range x, y ≤ b))) ∧
    (∃ x : ℕ → Set.Icc (0 : ℝ) 1, (∀ n, (x n : ℝ) = 1 / 2 - 1 / ((n : ℝ) + 3)) ∧
      StrictMono x ∧ (∀ n, ¬ IsMax (x n)) ∧ IsChain (· ≤ ·) (Set.range x) ∧
      (∀ C : Set (Set.Icc (0 : ℝ) 1), ∃ b, (b : ℝ) = 1 ∧ ∀ y ∈ C, y ≤ b) ∧
      ∃ u : Set.Icc (0 : ℝ) 1, (u : ℝ) = 1 / 2 ∧ (∀ n, x n ≤ u) ∧ ¬ IsMax u ∧
        ∃ y, u < y ∧ ∀ n, x n < y) := by
  constructor
  · intro P _ hP hb
    classical
    have step : ∀ p : P, ∃ q : P, ¬ IsMax p → p < q := by
      intro p
      by_cases h : IsMax p
      · exact ⟨p, fun h' => absurd h h'⟩
      · obtain ⟨q, hq⟩ := not_isMax_iff.1 h
        exact ⟨q, fun _ => hq⟩
    choose g hg using step
    obtain ⟨p⟩ := hP
    let x : ℕ → P := fun n => Nat.rec p (fun _ y => g y) n
    have hx : ∀ n, ¬ IsMax (x n) → x n < x (n + 1) := fun n h => hg (x n) h
    refine ⟨x, hx, ?_⟩
    by_cases h : ∃ n, IsMax (x n)
    · exact Or.inl h
    · have hlt : ∀ n, x n < x (n + 1) := fun n => hx n fun hm => h ⟨n, hm⟩
      have hm : Monotone x := monotone_nat_of_le_succ fun n => (hlt n).le
      have hch : IsChain (· ≤ ·) (Set.range x) := hm.isChain_range
      exact Or.inr ⟨hlt, hch, hb _ ⟨x 0, 0, rfl⟩ hch⟩
  · have key : ∀ n : ℕ, (1 : ℝ) / 2 - 1 / ((n : ℝ) + 3) ∈ Set.Icc (0 : ℝ) 1 := by
      intro n
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      constructor <;> linarith
    let x : ℕ → Set.Icc (0 : ℝ) 1 := fun n => ⟨_, key n⟩
    have hmono : StrictMono x := by
      intro m n h
      have h' : (m : ℝ) < n := by exact_mod_cast h
      have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have h1 : (1 : ℝ) / ((n : ℝ) + 3) < 1 / ((m : ℝ) + 3) :=
        one_div_lt_one_div_of_lt (by linarith) (by linarith)
      change (1 : ℝ) / 2 - 1 / ((m : ℝ) + 3) < 1 / 2 - 1 / ((n : ℝ) + 3)
      linarith
    let u : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let one : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
    have hu1 : u < one := by
      change (1 : ℝ) / 2 < 1
      norm_num
    have hxu : ∀ n, x n ≤ u := by
      intro n
      change (1 : ℝ) / 2 - 1 / ((n : ℝ) + 3) ≤ 1 / 2
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      linarith
    refine ⟨x, fun n => rfl, hmono,
      fun n => not_isMax_iff.2 ⟨x (n + 1), hmono (Nat.lt_succ_self n)⟩,
      hmono.monotone.isChain_range, fun C => ⟨one, rfl, fun y _ => y.2.2⟩,
      u, rfl, hxu, not_isMax_iff.2 ⟨one, hu1⟩, one, hu1, fun n => (hxu n).trans_lt hu1⟩

/-- The three-point poset of exercise 10. -/
inductive Pt | b | p | q
  deriving DecidableEq

instance : PartialOrder Pt where
  le x y := x = y ∨ x = Pt.b
  le_refl _ := Or.inl rfl
  le_trans x y z h k := by
    rcases h with h | h
    · subst h; exact k
    · exact Or.inr h
  le_antisymm x y h k := by
    rcases h with h | h
    · exact h
    · rcases k with k | k
      · exact k.symm
      · rw [h, k]

/-- `x.grp.order.zorn-equivalents.10.solution`. In the poset `b < p`, `b < q` the union of the
chains containing `{b}` is not a chain; steps (1) to (3) and the implication of (5) hold in every
poset, and step (4) holds for a chain of chains. Chains are non-empty. -/
theorem sol10 :
    (Pt.b < Pt.p ∧ Pt.b < Pt.q ∧ ¬ Pt.p ≤ Pt.q ∧ ¬ Pt.q ≤ Pt.p ∧ Chain ({Pt.b} : Set Pt) ∧
      (∀ C : Set Pt, Chain C ∧ {Pt.b} ⊆ C ↔
        C = {Pt.b} ∨ C = {Pt.b, Pt.p} ∨ C = {Pt.b, Pt.q}) ∧
      ⋃₀ {C : Set Pt | Chain C ∧ {Pt.b} ⊆ C} = Set.univ ∧ ¬ Chain (Set.univ : Set Pt) ∧
      MaximalChain ({Pt.b, Pt.p} : Set Pt) ∧ MaximalChain ({Pt.b, Pt.q} : Set Pt) ∧
      ({Pt.b, Pt.p} : Set Pt) ≠ {Pt.b, Pt.q}) ∧
    (∀ (P : Type u) [PartialOrder P] (C₀ : Set P), Chain C₀ →
      let 𝒞 := {C : Set P | Chain C ∧ C₀ ⊆ C}
      C₀ ∈ 𝒞 ∧ C₀ ⊆ ⋃₀ 𝒞 ∧ (∀ x ∈ ⋃₀ 𝒞, ∃ C ∈ 𝒞, x ∈ C) ∧
      (Chain (⋃₀ 𝒞) → ¬ ∃ D : Set P, Chain D ∧ ⋃₀ 𝒞 ⊂ D) ∧
      ∀ 𝒦 ⊆ 𝒞, 𝒦.Nonempty → IsChain (· ⊆ ·) 𝒦 → Chain (⋃₀ 𝒦)) := by
  constructor
  · have hbp : Pt.b < Pt.p := lt_of_le_of_ne (Or.inr rfl) (by decide)
    have hbq : Pt.b < Pt.q := lt_of_le_of_ne (Or.inr rfl) (by decide)
    have hpq : ¬ Pt.p ≤ Pt.q := by rintro (h | h) <;> exact Pt.noConfusion h
    have hqp : ¬ Pt.q ≤ Pt.p := by rintro (h | h) <;> exact Pt.noConfusion h
    have h1 : Chain ({Pt.b} : Set Pt) := by
      refine ⟨⟨_, rfl⟩, ?_⟩
      rintro x rfl y rfl
      exact Or.inl le_rfl
    have h2 : ∀ z : Pt, Chain ({Pt.b, z} : Set Pt) := by
      intro z
      refine ⟨⟨Pt.b, Or.inl rfl⟩, ?_⟩
      rintro x (rfl | rfl) y (rfl | rfl)
      · exact Or.inl le_rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl le_rfl
    have npq : ∀ C : Set Pt, Chain C → Pt.p ∈ C → Pt.q ∈ C → False := fun C hC hp hq =>
      (hC.2 _ hp _ hq).elim hpq hqp
    have hlist : ∀ C : Set Pt, Chain C ∧ {Pt.b} ⊆ C ↔
        C = {Pt.b} ∨ C = {Pt.b, Pt.p} ∨ C = {Pt.b, Pt.q} := by
      intro C
      constructor
      · rintro ⟨hC, hb⟩
        have hb' : Pt.b ∈ C := hb rfl
        by_cases hp : Pt.p ∈ C
        · have hq : Pt.q ∉ C := fun hq => npq C hC hp hq
          refine Or.inr (Or.inl (Set.ext fun x => ?_))
          cases x <;> simp [hb', hp, hq]
        · by_cases hq : Pt.q ∈ C
          · refine Or.inr (Or.inr (Set.ext fun x => ?_))
            cases x <;> simp [hb', hp, hq]
          · refine Or.inl (Set.ext fun x => ?_)
            cases x <;> simp [hb', hp, hq]
      · rintro (rfl | rfl | rfl)
        · exact ⟨h1, subset_rfl⟩
        · exact ⟨h2 _, by simp⟩
        · exact ⟨h2 _, by simp⟩
    have hU : ⋃₀ {C : Set Pt | Chain C ∧ {Pt.b} ⊆ C} = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ⟨{Pt.b, x}, ⟨h2 x, by simp⟩, Or.inr rfl⟩
    have hmax : ∀ z w : Pt, z ≠ Pt.b → w ≠ Pt.b → z ≠ w → (∀ t : Pt, t = Pt.b ∨ t = z ∨ t = w) →
        (¬ z ≤ w ∧ ¬ w ≤ z) → MaximalChain ({Pt.b, z} : Set Pt) := by
      intro z w _ _ _ hall hinc
      refine ⟨h2 z, fun D hD hsub => Set.Subset.antisymm (fun t ht => ?_) hsub⟩
      rcases hall t with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hz : z ∈ D := hsub (Or.inr rfl)
        exact ((hD.2 _ hz _ ht).elim hinc.1 hinc.2).elim
    refine ⟨hbp, hbq, hpq, hqp, h1, hlist, hU,
      fun h => npq _ h trivial trivial,
      hmax Pt.p Pt.q (by decide) (by decide) (by decide) (fun t => by cases t <;> simp) ⟨hpq, hqp⟩,
      hmax Pt.q Pt.p (by decide) (by decide) (by decide) (fun t => by cases t <;> simp) ⟨hqp, hpq⟩,
      fun h => ?_⟩
    have : Pt.p ∈ ({Pt.b, Pt.q} : Set Pt) := h ▸ Or.inr rfl
    rcases this with h | h <;> exact Pt.noConfusion h
  · intro P _ C₀ hC₀ 𝒞
    have h0 : C₀ ∈ 𝒞 := ⟨hC₀, subset_rfl⟩
    have hsub : C₀ ⊆ ⋃₀ 𝒞 := Set.subset_sUnion_of_mem h0
    refine ⟨h0, hsub, fun x hx => hx, fun _ ⟨D, hD, h⟩ => ?_, fun 𝒦 h𝒦 hne hch => ?_⟩
    · exact h.2 (Set.subset_sUnion_of_mem ⟨hD, hsub.trans h.1⟩)
    · obtain ⟨K, hK⟩ := hne
      obtain ⟨z, hz⟩ := (h𝒦 hK).1.1
      refine ⟨⟨z, K, hK, hz⟩, ?_⟩
      rintro x ⟨K₁, h₁, hx⟩ y ⟨K₂, h₂, hy⟩
      rcases hch.total h₁ h₂ with h | h
      · exact (h𝒦 h₂).1.2 x (h hx) y hy
      · exact (h𝒦 h₁).1.2 x hx y (h hy)

/-- The partial choice functions of exercise 11. -/
structure PartialChoice {I X : Type u} (S : I → Set X) where
  rel : I → X → Prop
  single : ∀ i x y, rel i x → rel i y → x = y
  mem : ∀ i x, rel i x → x ∈ S i

/-- Partial choice functions ordered by inclusion of their graphs. -/
instance {I X : Type u} (S : I → Set X) : PartialOrder (PartialChoice S) where
  le g h := ∀ i x, g.rel i x → h.rel i x
  le_refl _ _ _ h := h
  le_trans _ _ _ h k i x hx := k i x (h i x hx)
  le_antisymm g h k l := by
    have e : g.rel = h.rel := funext fun i => funext fun x => propext ⟨k i x, l i x⟩
    cases g
    cases h
    cases e
    rfl

/-- `x.grp.order.zorn-equivalents.11.solution`. Zorn's lemma gives the axiom of choice directly, by
a maximal partial choice function. Lean's axiom of choice is not used; the excluded middle, part of
the logic of ZF, is the premise `em`. -/
theorem sol11 (em : ∀ p : Prop, p ∨ ¬p) (zorn : Z.{u}) : AC.{u} := by
  intro I X S hS
  have hempty : PartialChoice S :=
    ⟨fun _ _ => False, fun _ _ _ h => h.elim, fun _ _ h => h.elim⟩
  have hz := zorn (PartialChoice S) ⟨hempty, True.intro⟩ (by
    intro K hK
    refine ⟨⟨fun i x => ∃ g, g ∈ K ∧ g.rel i x, ?_, ?_⟩, fun g hg i x h => ⟨g, hg, h⟩⟩
    · intro i x y hx hy
      cases hx with
      | intro g hx =>
        cases hy with
        | intro g' hy =>
          cases hK.2 g hx.1 g' hy.1 with
          | inl h => exact g'.single i x y (h i x hx.2) hy.2
          | inr h => exact g.single i x y hx.2 (h i y hy.2)
    · intro i x hx
      cases hx with
      | intro g hx => exact g.mem i x hx.2)
  cases hz with
  | intro m hm =>
    refine ⟨{a | m.rel a.1 a.2}, fun i => ?_⟩
    cases em (∃ x, m.rel i x) with
    | inl h =>
      cases h with
      | intro x hx => exact ⟨x, hx, m.mem i x hx, fun y hy => m.single i y x hy hx⟩
    | inr h =>
      cases hS i with
      | intro x hx =>
        let g : PartialChoice S :=
          { rel := fun j y => m.rel j y ∨ (j = i ∧ y = x)
            single := by
              intro j y z hy hz
              cases hy with
              | inl hy =>
                cases hz with
                | inl hz => exact m.single j y z hy hz
                | inr hz => exact (h ⟨y, hz.1 ▸ hy⟩).elim
              | inr hy =>
                cases hz with
                | inl hz => exact (h ⟨z, hy.1 ▸ hz⟩).elim
                | inr hz => exact hy.2.trans hz.2.symm
            mem := by
              intro j y hy
              cases hy with
              | inl hy => exact m.mem j y hy
              | inr hy =>
                rw [hy.1, hy.2]
                exact hx }
        have e : g = m := hm g (fun _ _ ha => Or.inl ha)
        have hmem : g.rel i x := Or.inr ⟨rfl, rfl⟩
        rw [e] at hmem
        exact (h ⟨x, hmem⟩).elim

/-- `x.grp.order.zorn-equivalents.12.solution`. Tukey's lemma gives Hausdorff's principle through the
sets `S` with `S ∪ C₀` pairwise comparable, a family of finite character, while the chains containing
`C₀` are not one. Lean's axiom of choice and the excluded middle are not used. -/
theorem sol12 :
    (T.{u} → H.{u}) ∧
    (∀ (P : Type u) [PartialOrder P] (C₀ : Set P), Chain C₀ →
      FiniteCharacter FiniteSet
        {S : Set P | ∀ x y, (x ∈ S ∨ x ∈ C₀) → (y ∈ S ∨ y ∈ C₀) → x ≤ y ∨ y ≤ x} ∧
      ¬ FiniteCharacter FiniteSet {C : Set P | Chain C ∧ C₀ ⊆ C}) := by
  have part : ∀ (P : Type u) [PartialOrder P] (C₀ : Set P), Chain C₀ →
      FiniteCharacter FiniteSet
        {S : Set P | ∀ x y, (x ∈ S ∨ x ∈ C₀) → (y ∈ S ∨ y ∈ C₀) → x ≤ y ∨ y ≤ x} ∧
      ¬ FiniteCharacter FiniteSet {C : Set P | Chain C ∧ C₀ ⊆ C} := by
    intro P _ C₀ hC₀
    constructor
    · intro S
      constructor
      · intro hS F _ hFS x y hx hy
        exact hS x y (Or.imp_left (fun h => hFS h) hx) (Or.imp_left (fun h => hFS h) hy)
      · intro h x y hx hy
        have pick : ∀ z, (z ∈ S ∨ z ∈ C₀) →
            ∃ l : List P, (∀ w, w ∈ l → w ∈ S) ∧ (z ∈ l ∨ z ∈ C₀) := by
          intro z hz
          cases hz with
          | inl hz =>
            refine ⟨[z], fun w hw => ?_, Or.inl (List.Mem.head _)⟩
            cases hw with
            | head => exact hz
            | tail _ hw => cases hw
          | inr hz => exact ⟨[], fun w hw => (nomatch hw), Or.inr hz⟩
        cases pick x hx with
        | intro l hl =>
          cases pick y hy with
          | intro l' hl' =>
            refine h {w | w ∈ l ++ l'} ⟨l ++ l', fun _ => Iff.rfl⟩ (fun w hw => ?_) x y
              (Or.imp_left (fun h => List.mem_append_left _ h) hl.2)
              (Or.imp_left (fun h => List.mem_append_right _ h) hl'.2)
            cases List.mem_append.1 hw with
            | inl hw => exact hl.1 w hw
            | inr hw => exact hl'.1 w hw
    · intro h
      have h0 : C₀ ∈ {C : Set P | Chain C ∧ C₀ ⊆ C} := ⟨hC₀, fun _ hx => hx⟩
      have he := (h C₀).1 h0 {_w | False}
        ⟨[], fun _ => ⟨fun h => h.elim, fun h => (nomatch h)⟩⟩ (fun _ h => h.elim)
      cases he.1.1 with
      | intro x hx => exact hx.elim
  refine ⟨fun tukey P _ C₀ hC₀ => ?_, part⟩
  let F : Set (Set P) :=
    {S : Set P | ∀ x y, (x ∈ S ∨ x ∈ C₀) → (y ∈ S ∨ y ∈ C₀) → x ≤ y ∨ y ≤ x}
  have hC : C₀ ∈ F := fun x y hx hy =>
    hC₀.2 x (hx.elim id id) y (hy.elim id id)
  have ht := (tukey P F ⟨C₀, hC⟩ (part P C₀ hC₀).1).2 C₀ hC
  cases ht with
  | intro K hK =>
    have hKK : ∀ x, x ∈ K → ∀ y, y ∈ K → x ≤ y ∨ y ≤ x := fun x hx y hy =>
      hK.1.1 x y (Or.inl hx) (Or.inl hy)
    have hne : ∃ x, x ∈ K := by
      cases hC₀.1 with
      | intro x hx => exact ⟨x, hK.2 hx⟩
    refine ⟨K, ⟨⟨hne, hKK⟩, fun L hL hKL => ?_⟩, hK.2⟩
    refine hK.1.2 L (fun x y hx hy => ?_) hKL
    have sub : ∀ z, (z ∈ L ∨ z ∈ C₀) → z ∈ L := fun z hz =>
      hz.elim id (fun h => hKL (hK.2 h))
    exact hL.2 x (sub x hx) y (sub y hy)

/-- `x.grp.order.zorn-equivalents.13.solution`. (a) finite character; (b) a maximal subgroup above
`H`; (c) without finite generation, for `ℚ` and `0`, the family is not of finite character and there
is no maximal subgroup. -/
theorem sol13 :
    (∀ (G : Type u) [Group G] (n : ℕ) (g : Fin n → G), Subgroup.closure (Set.range g) = ⊤ →
      ∀ H : Subgroup G, H ≠ ⊤ →
        (∀ S : Set G, S ∈ {S : Set G | Subgroup.closure (↑H ∪ S) ≠ ⊤} ↔
          ∀ F : Set G, F.Finite → F ⊆ S → F ∈ {S : Set G | Subgroup.closure (↑H ∪ S) ≠ ⊤}) ∧
        ∃ M : Subgroup G, H ≤ M ∧ IsCoatom M) ∧
    ((∀ F : Set ℚ, F.Finite → ∃ d : ℕ, 0 < d ∧
        AddSubgroup.closure F ≤ AddSubgroup.zmultiples (1 / (d : ℚ)) ∧
        1 / (2 * (d : ℚ)) ∉ AddSubgroup.closure F ∧ AddSubgroup.closure F ≠ ⊤) ∧
      AddSubgroup.closure (Set.univ : Set ℚ) = ⊤ ∧
      (¬ ∀ S : Set ℚ, S ∈ {S : Set ℚ | AddSubgroup.closure S ≠ ⊤} ↔
          ∀ F : Set ℚ, F.Finite → F ⊆ S → F ∈ {S : Set ℚ | AddSubgroup.closure S ≠ ⊤}) ∧
      ¬ ∃ M : AddSubgroup ℚ, IsCoatom M) := by
  constructor
  · intro G _ n g hg H hH
    let 𝓕 : Set (Set G) := {S : Set G | Subgroup.closure (↑H ∪ S) ≠ ⊤}
    have fc : ∀ S : Set G, S ∈ 𝓕 ↔ ∀ F : Set G, F.Finite → F ⊆ S → F ∈ 𝓕 := by
      intro S
      constructor
      · intro hS F _ hFS htop
        exact hS (top_le_iff.1 (htop ▸ Subgroup.closure_mono (Set.union_subset_union_right _ hFS)))
      · intro h hS
        have key : ∀ x ∈ Subgroup.closure (↑H ∪ S),
            ∃ F : Set G, F.Finite ∧ F ⊆ S ∧ x ∈ Subgroup.closure (↑H ∪ F) := by
          intro x hx
          induction hx using Subgroup.closure_induction with
          | mem x hx =>
            rcases hx with hx | hx
            · exact ⟨∅, Set.finite_empty, Set.empty_subset _, Subgroup.subset_closure (Or.inl hx)⟩
            · exact ⟨{x}, Set.finite_singleton _, Set.singleton_subset_iff.2 hx,
                Subgroup.subset_closure (Or.inr rfl)⟩
          | one => exact ⟨∅, Set.finite_empty, Set.empty_subset _, one_mem _⟩
          | mul x y _ _ hx hy =>
            obtain ⟨F, hF, hFS, hxF⟩ := hx
            obtain ⟨F', hF', hFS', hyF⟩ := hy
            refine ⟨F ∪ F', hF.union hF', Set.union_subset hFS hFS', mul_mem ?_ ?_⟩
            · exact Subgroup.closure_mono
                (Set.union_subset_union_right _ Set.subset_union_left) hxF
            · exact Subgroup.closure_mono
                (Set.union_subset_union_right _ Set.subset_union_right) hyF
          | inv x _ hx =>
            obtain ⟨F, hF, hFS, hxF⟩ := hx
            exact ⟨F, hF, hFS, inv_mem hxF⟩
        have hgen : ∀ j, ∃ F : Set G, F.Finite ∧ F ⊆ S ∧ g j ∈ Subgroup.closure (↑H ∪ F) :=
          fun j => key _ (hS ▸ Subgroup.mem_top _)
        choose F hF hFS hgF using hgen
        refine h (⋃ j, F j) (Set.finite_iUnion hF) (Set.iUnion_subset hFS) ?_
        rw [eq_top_iff, ← hg, Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        exact Subgroup.closure_mono
          (Set.union_subset_union_right _ (Set.subset_iUnion F j)) (hgF j)
    refine ⟨fc, ?_⟩
    have hempty : (∅ : Set G) ∈ 𝓕 := by
      intro h
      rw [Set.union_empty, Subgroup.closure_eq] at h
      exact hH h
    obtain ⟨S, hS, -, hmax⟩ :=
      (Arche.Lessons.GroupProofs.Order.ZornsLemma.tukey 𝓕 ⟨∅, hempty⟩ fc).1 ∅ hempty
    refine ⟨Subgroup.closure (↑H ∪ S), fun x hx => Subgroup.subset_closure (Or.inl hx), hS,
      fun K hK => ?_⟩
    by_contra hKtop
    have hKF : (K : Set G) ∈ 𝓕 := by
      intro h
      have : (↑H : Set G) ∪ ↑K = ↑K := Set.union_eq_self_of_subset_left
        fun x hx => hK.le (Subgroup.subset_closure (Or.inl hx))
      rw [this, Subgroup.closure_eq] at h
      exact hKtop h
    have hSK : S ⊆ (K : Set G) := fun x hx => hK.le (Subgroup.subset_closure (Or.inr hx))
    have e : S = (K : Set G) := by
      by_contra hne
      exact hmax ⟨_, hKF, hSK.ssubset_of_ne hne⟩
    have : Subgroup.closure (↑H ∪ S) = K := by
      have h' : (↑H : Set G) ∪ ↑K = ↑K := Set.union_eq_self_of_subset_left
        fun x hx => hK.le (Subgroup.subset_closure (Or.inl hx))
      rw [e, h', Subgroup.closure_eq]
    exact hK.ne this
  · have fin : ∀ F : Set ℚ, F.Finite → ∃ d : ℕ, 0 < d ∧
        AddSubgroup.closure F ≤ AddSubgroup.zmultiples (1 / (d : ℚ)) ∧
        1 / (2 * (d : ℚ)) ∉ AddSubgroup.closure F ∧ AddSubgroup.closure F ≠ ⊤ := by
      intro F hF
      let d : ℕ := ∏ q ∈ hF.toFinset, q.den
      have hd : 0 < d := Finset.prod_pos fun q _ => q.den_pos
      have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
      have hle : AddSubgroup.closure F ≤ AddSubgroup.zmultiples (1 / (d : ℚ)) := by
        rw [AddSubgroup.closure_le]
        intro q hq
        obtain ⟨k, hk⟩ : q.den ∣ d := Finset.dvd_prod_of_mem _ (hF.mem_toFinset.2 hq)
        refine AddSubgroup.mem_zmultiples_iff.2 ⟨q.num * k, ?_⟩
        have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
        have hk0 : (k : ℚ) ≠ 0 := by
          intro h
          apply hd'
          rw [hk, Nat.cast_mul, h, mul_zero]
        rw [zsmul_eq_mul, hk]
        conv_rhs => rw [← Rat.num_div_den q]
        push_cast
        field_simp
      have hnot : 1 / (2 * (d : ℚ)) ∉ AddSubgroup.closure F := by
        intro h
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hle h)
        rw [zsmul_eq_mul] at hk
        field_simp at hk
        have : k * 2 = 1 := by exact_mod_cast hk
        omega
      exact ⟨d, hd, hle, hnot, fun h => hnot (h ▸ AddSubgroup.mem_top _)⟩
    have huniv : AddSubgroup.closure (Set.univ : Set ℚ) = ⊤ :=
      top_le_iff.1 fun x _ => AddSubgroup.subset_closure trivial
    refine ⟨fin, huniv, fun h => ?_, fun ⟨M, hM⟩ => ?_⟩
    · have : (Set.univ : Set ℚ) ∈ {S : Set ℚ | AddSubgroup.closure S ≠ ⊤} :=
        (h Set.univ).2 fun F hF _ => by
          obtain ⟨_, _, _, _, hne⟩ := fin F hF
          exact hne
      exact this huniv
    · have : ∃ x, x ∉ M := by
        by_contra h
        push Not at h
        exact hM.1 (top_le_iff.1 fun x _ => h x)
      obtain ⟨x, hx⟩ := this
      have htop : M ⊔ AddSubgroup.zmultiples x = ⊤ :=
        hM.2 _ (lt_of_le_of_ne le_sup_left fun h =>
          hx (h ▸ AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples x)))
      have dec : ∀ y : ℚ, ∃ m ∈ M, ∃ k : ℤ, m + k • x = y := by
        intro y
        obtain ⟨m, hm, z, hz, e⟩ := AddSubgroup.mem_sup.1 (htop ▸ AddSubgroup.mem_top y)
        obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
        exact ⟨m, hm, k, e⟩
      obtain ⟨m, hm, k, e⟩ := dec (x / 2)
      have hn0 : (1 - 2 * k : ℤ) ≠ 0 := by omega
      have hnx : (1 - 2 * k : ℤ) • x ∈ M := by
        have : (1 - 2 * k : ℤ) • x = m + m := by
          rw [zsmul_eq_mul] at e ⊢
          push_cast
          linear_combination (-2 : ℚ) * e
        rw [this]
        exact add_mem hm hm
      obtain ⟨m', hm', j, e'⟩ := dec (x / ((1 - 2 * k : ℤ) : ℚ))
      apply hx
      have : x = (1 - 2 * k : ℤ) • m' + j • ((1 - 2 * k : ℤ) • x) := by
        have hq : (((1 - 2 * k : ℤ)) : ℚ) ≠ 0 := by exact_mod_cast hn0
        rw [eq_div_iff hq] at e'
        simp only [zsmul_eq_mul] at e' ⊢
        linear_combination -e'
      rw [this]
      exact add_mem (zsmul_mem hm' _) (zsmul_mem hnx _)

/-- `x.grp.order.zorn-equivalents.14.solution`. Every partial order is contained in a total order;
and, the step of the proof, two incomparable elements `a`, `b` give a strictly larger partial order
in which `a` is below `b`. -/
theorem sol14 (X : Type u) (r : X → X → Prop) [IsPartialOrder X r] :
    (∃ s : X → X → Prop, IsLinearOrder X s ∧ ∀ x y, r x y → s x y) ∧
    (∀ a b : X, ¬ r a b → ¬ r b a →
      let r' := fun x y => r x y ∨ (r x a ∧ r b y)
      IsPartialOrder X r' ∧ (∀ x y, r x y → r' x y) ∧ r' a b) := by
  constructor
  · obtain ⟨s, hs, h⟩ := extend_partialOrder r
    exact ⟨s, hs, fun x y hxy => h x y hxy⟩
  · intro a b _ hba r'
    have rf : ∀ x, r x x := fun x => refl_of r x
    have tr : ∀ {x y z}, r x y → r y z → r x z := fun h k => trans_of r h k
    have anti : ∀ {x y}, r x y → r y x → x = y := fun h k => antisymm_of r h k
    refine ⟨?_, fun x y h => Or.inl h, Or.inr ⟨rf a, rf b⟩⟩
    exact
      { refl := fun x => Or.inl (rf x)
        trans := by
          rintro x y z (h | ⟨h1, h2⟩) (k | ⟨k1, k2⟩)
          · exact Or.inl (tr h k)
          · exact Or.inr ⟨tr h k1, k2⟩
          · exact Or.inr ⟨h1, tr h2 k⟩
          · exact (hba (tr h2 k1)).elim
        antisymm := by
          rintro x y (h | ⟨h1, h2⟩) (k | ⟨k1, k2⟩)
          · exact anti h k
          · exact (hba (tr k2 (tr h k1))).elim
          · exact (hba (tr h2 (tr k h1))).elim
          · exact (hba (tr h2 k1)).elim }

/-- Lists that start the sequence "take the least element not yet taken". -/
inductive Initial {X : Type u} (r : X → X → Prop) : List X → Prop
  | nil : Initial r []
  | snoc (l : List X) (x : X) : Initial r l → x ∉ l → (∀ y, y ∉ l → r x y) → Initial r (l ++ [x])

/-- Part (b) of exercise 15 without Lean's axiom of choice: the graph of an injective map `ℕ → X`,
for a set that no list exhausts. The excluded middle is the premise `em`. -/
theorem sol15_graph (em : ∀ p : Prop, p ∨ ¬p) {X : Type u} (r : X → X → Prop)
    (wo : WellOrdering r) (inf : ∀ l : List X, ¬ ∀ x, x ∈ l) :
    ∃ R : ℕ → X → Prop, (∀ n, ∃ x, R n x ∧ ∀ y, R n y → y = x) ∧
      ∀ m n x, R m x → R n x → m = n := by
  have next : ∀ l : List X, ∃ x, x ∉ l ∧ ∀ y, y ∉ l → r x y := by
    intro l
    refine wo.2.2.2.2 {x | x ∉ l} ?_
    cases em (∃ x, x ∉ l) with
    | inl h => exact h
    | inr h =>
      exact (inf l fun x => (em (x ∈ l)).elim id fun hx => (h ⟨x, hx⟩).elim).elim
  have len : ∀ n, ∃ l, Initial r l ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], Initial.nil, rfl⟩
    | succ n ih =>
      cases ih with
      | intro l hl =>
        cases next l with
        | intro x hx =>
          refine ⟨l ++ [x], Initial.snoc l x hl.1 hx.1 hx.2, ?_⟩
          rw [List.length_append, hl.2]
          rfl
  have least : ∀ (l : List X) x y, (x ∉ l ∧ ∀ z, z ∉ l → r x z) →
      (y ∉ l ∧ ∀ z, z ∉ l → r y z) → x = y := fun l x y hx hy =>
    wo.2.1 x y (hx.2 y hy.1) (hy.2 x hx.1)
  have prefix_ : ∀ l, Initial r l → ∀ l', Initial r l' → l.length ≤ l'.length →
      ∀ x, x ∈ l → x ∈ l' := by
    intro l hl
    have main : ∀ l', Initial r l' → l.length ≤ l'.length → ∃ t, l' = l ++ t := by
      induction hl with
      | nil => exact fun l' _ _ => ⟨l', rfl⟩
      | snoc l x hl hx hmin ih =>
        intro l' hl' hle
        rw [List.length_append] at hle
        cases ih l' hl' (Nat.le_trans (Nat.le_add_right _ _) hle) with
        | intro t ht =>
          have split : ∀ k, Initial r k → ∀ t, k = l ++ t → t = [] ∨ ∃ t', t = x :: t' := by
            intro k hk
            induction hk with
            | nil =>
              intro t h
              exact Or.inl (List.append_eq_nil_iff.1 h.symm).2
            | snoc k z hk hz hzmin ih2 =>
              intro t h
              cases List.eq_nil_or_concat t with
              | inl ht => exact Or.inl ht
              | inr ht =>
                cases ht with
                | intro t0 ht =>
                  cases ht with
                  | intro w ht =>
                    rw [List.concat_eq_append] at ht
                    subst ht
                    rw [← List.append_assoc] at h
                    have h' := List.append_inj' h rfl
                    have ek : k = l ++ t0 := h'.1
                    have ez : z = w := List.head_eq_of_cons_eq h'.2
                    subst ez
                    cases ih2 t0 ek with
                    | inl e0 =>
                      subst e0
                      rw [List.append_nil] at ek
                      subst ek
                      have : z = x := least _ z x ⟨hz, hzmin⟩ ⟨hx, hmin⟩
                      exact Or.inr ⟨[], by rw [this]; rfl⟩
                    | inr e0 =>
                      cases e0 with
                      | intro t' e0 => exact Or.inr ⟨t' ++ [z], by rw [e0]; rfl⟩
          cases split l' hl' t ht with
          | inl e =>
            subst e
            rw [List.append_nil] at ht
            subst ht
            exact absurd hle (Nat.not_succ_le_self _)
          | inr e =>
            cases e with
            | intro t' e =>
              refine ⟨t', ?_⟩
              rw [ht, e, List.append_assoc]
              rfl
    intro l' hl' hle x hx
    cases main l' hl' hle with
    | intro t ht =>
      rw [ht]
      exact List.mem_append_left _ hx
  refine ⟨fun n x => ∃ l, Initial r l ∧ l.length = n ∧ x ∉ l ∧ ∀ y, y ∉ l → r x y,
    fun n => ?_, ?_⟩
  · cases len n with
    | intro l hl =>
      cases next l with
      | intro x hx =>
        refine ⟨x, ⟨l, hl.1, hl.2, hx⟩, fun y hy => ?_⟩
        cases hy with
        | intro l' h' =>
          have e : l'.length = l.length := h'.2.1.trans hl.2.symm
          have s1 := prefix_ l' h'.1 l hl.1 (Nat.le_of_eq e)
          have s2 := prefix_ l hl.1 l' h'.1 (Nat.le_of_eq e.symm)
          exact wo.2.1 y x (h'.2.2.2 x fun h => hx.1 (s1 x h)) (hx.2 y fun h => h'.2.2.1 (s2 y h))
  · have strict : ∀ m n x, m < n → (∃ l, Initial r l ∧ l.length = m ∧ x ∉ l ∧ ∀ y, y ∉ l → r x y) →
        (∃ l, Initial r l ∧ l.length = n ∧ x ∉ l ∧ ∀ y, y ∉ l → r x y) → False := by
      intro m n x hmn hm hn
      cases hm with
      | intro l hl =>
        cases hn with
        | intro l' hl' =>
          have h1 : Initial r (l ++ [x]) := Initial.snoc l x hl.1 hl.2.2.1 hl.2.2.2
          have hle : (l ++ [x]).length ≤ l'.length := by
            rw [List.length_append, hl.2.1, hl'.2.1]
            exact hmn
          exact hl'.2.2.1
            (prefix_ _ h1 l' hl'.1 hle x (List.mem_append_right _ (List.Mem.head _)))
    intro m n x hm hn
    cases Nat.lt_trichotomy m n with
    | inl h => exact (strict m n x h hm hn).elim
    | inr h =>
      cases h with
      | inl h => exact h
      | inr h => exact (strict n m x h hn hm).elim

/-- `x.grp.order.zorn-equivalents.15.solution`. (a) one of two sets injects into the other; (b) in an
infinite well-ordered set, "the least element not yet taken" is an injective sequence. -/
theorem sol15 :
    (∀ (A : Type u) (B : Type v), (∃ f : A → B, Function.Injective f) ∨
      ∃ g : B → A, Function.Injective g) ∧
    (∀ (X : Type u) [LinearOrder X] [WellFoundedLT X] [Infinite X],
      ∃ x : ℕ → X, (∀ n, IsLeast {y | ∀ m < n, y ≠ x m} (x n)) ∧ Function.Injective x) := by
  constructor
  · intro A B
    rcases Function.Embedding.total A B with ⟨⟨f⟩⟩ | ⟨⟨g⟩⟩
    · exact Or.inl ⟨f, f.injective⟩
    · exact Or.inr ⟨g, g.injective⟩
  · intro X _ _ _
    have key : ∀ (n : ℕ) (x : ∀ m < n, X), ∃ y, IsLeast {y | ∀ m (h : m < n), y ≠ x m h} y := by
      intro n x
      have hfin : (Set.range fun m : Fin n => x m.1 m.2).Finite := Set.finite_range _
      obtain ⟨z, hz⟩ := hfin.exists_notMem
      have hne : {y | ∀ m (h : m < n), y ≠ x m h}.Nonempty :=
        ⟨z, fun m h e => hz ⟨⟨m, h⟩, e.symm⟩⟩
      obtain ⟨y, hy, hmin⟩ := wellFounded_lt.has_min _ hne
      exact ⟨y, hy, fun w hw => not_lt.1 (hmin w hw)⟩
    choose next hnext using key
    let x : ℕ → X := fun n => Nat.strongRecOn n fun n ih => next n ih
    have hx : ∀ n, x n = next n (fun m _ => x m) := by
      intro n
      simp only [x]
      rw [Nat.strongRecOn_eq]
    have hl : ∀ n, IsLeast {y | ∀ m < n, y ≠ x m} (x n) := by
      intro n
      rw [hx n]
      exact hnext n _
    refine ⟨x, hl, fun m n e => ?_⟩
    rcases lt_trichotomy m n with h | h | h
    · exact absurd e.symm ((hl n).1 m h)
    · exact h
    · exact absurd e ((hl m).1 n h)

end Arche.Lessons.Sol.L2.B36
