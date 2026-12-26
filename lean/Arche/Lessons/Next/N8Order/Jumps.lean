import Arche.Lessons.GroupProofs.Order.FixedPointsOfMonotoneMaps
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! `set.order.eg-jumps`: an increasing function from `[0,1]` to itself has a fixed point, whatever
its jumps are, and a decreasing one need not have any. -/

namespace Arche.Lessons.Next.N8Order.Jumps

open Set Filter Topology
open GroupProofs.Order.FixedPointsOfMonotoneMaps (join_of_postfixed)

/-- The interval `[0,1]`. -/
abbrev I : Type := Icc (0 : ℝ) 1

/-! ### Increasing functions -/

/-- Every subset of `[0,1]` has a least upper bound in `[0,1]`. -/
lemma exists_lub (S : Set I) : ∃ z, IsLUB S z := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨⟨0, by simp⟩, by simp, fun z _ => z.2.1⟩
  · have hb : BddAbove (Subtype.val '' S) := ⟨1, by rintro _ ⟨x, _, rfl⟩; exact x.2.2⟩
    have h := isLUB_csSup ⟨_, mem_image_of_mem Subtype.val ha⟩ hb
    refine ⟨⟨_, a.2.1.trans (h.1 (mem_image_of_mem _ ha)),
      h.2 (by rintro _ ⟨x, _, rfl⟩; exact x.2.2)⟩, fun x hx => h.1 (mem_image_of_mem _ hx),
      fun z hz => h.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hz hx

/-- Every subset of `[0,1]` has a greatest lower bound in `[0,1]`: the least upper bound of its
lower bounds. -/
lemma exists_glb (S : Set I) : ∃ z, IsGLB S z := by
  obtain ⟨z, hz⟩ := exists_lub (lowerBounds S)
  exact ⟨z, isLUB_lowerBounds.1 hz⟩

/-- By the theorem of Knaster and Tarski there is a fixed point, and the largest one is the least
upper bound of all `x` with `x ≤ f x`. -/
lemma largest_fixed {f : I → I} (hf : Monotone f) :
    ∃ x, IsLUB {x | x ≤ f x} x ∧ IsGreatest {x | f x = x} x := by
  obtain ⟨x, hx⟩ := exists_lub {x | x ≤ f x}
  exact ⟨x, hx, join_of_postfixed hf hx⟩

/-! ### What jumps can do -/

/-- A jump goes upwards: at each point `c` inside the interval `f` has a limit from the left and one
from the right, and the value `f c` lies between them. -/
lemma jump_up {f : I → I} (hf : Monotone f) {c : I} (h0 : (0 : ℝ) < c) (h1 : (c : ℝ) < 1) :
    ∃ l r : ℝ, Tendsto (fun x => (f x : ℝ)) (𝓝[<] c) (𝓝 l) ∧
      Tendsto (fun x => (f x : ℝ)) (𝓝[>] c) (𝓝 r) ∧ l ≤ f c ∧ (f c : ℝ) ≤ r := by
  have hg : Monotone fun x => (f x : ℝ) := fun _ _ h => hf h
  refine ⟨_, _, hg.tendsto_nhdsLT c, hg.tendsto_nhdsGT c, csSup_le ?_ ?_, le_csInf ?_ ?_⟩
  · exact ⟨_, mem_image_of_mem _ (show (⟨0, by simp⟩ : I) ∈ Iio c from h0)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hg (le_of_lt hx)
  · exact ⟨_, mem_image_of_mem _ (show (⟨1, by simp⟩ : I) ∈ Ioi c from h1)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hg (le_of_lt hx)

/-- No jump carries the graph from above the diagonal to below it. If there are points on or above
the diagonal as near to `c` from the left as one likes, and points on or below it as near to `c`
from the right, then the graph passes through `(c, c)`, and both limits at `c` are `c`. -/
lemma no_jump_down {f : I → I} (hf : Monotone f) {c : I} {l r : ℝ}
    (hl : Tendsto (fun x => (f x : ℝ)) (𝓝[<] c) (𝓝 l))
    (hr : Tendsto (fun x => (f x : ℝ)) (𝓝[>] c) (𝓝 r))
    (left : ∃ᶠ x in 𝓝[<] c, x ≤ f x) (right : ∃ᶠ x in 𝓝[>] c, f x ≤ x) :
    f c = c ∧ l = c ∧ r = c := by
  have tl : Tendsto (fun x : I => (x : ℝ)) (𝓝[<] c) (𝓝 c) :=
    continuous_subtypeVal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have tr : Tendsto (fun x : I => (x : ℝ)) (𝓝[>] c) (𝓝 c) :=
    continuous_subtypeVal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have cl : (c : ℝ) ≤ l := sub_nonneg.1 (ge_of_tendsto_of_frequently (hl.sub tl)
    (left.mono fun x hx => sub_nonneg.2 hx))
  have rc : r ≤ c := sub_nonneg.1 (ge_of_tendsto_of_frequently (tr.sub hr)
    (right.mono fun x hx => sub_nonneg.2 hx))
  have : (𝓝[<] c).NeBot := ⟨fun h => by rw [h] at left; simp at left⟩
  have : (𝓝[>] c).NeBot := ⟨fun h => by rw [h] at right; simp at right⟩
  have lf : l ≤ f c := le_of_tendsto hl
    (eventually_nhdsWithin_of_forall fun x hx => hf (le_of_lt hx))
  have fr : (f c : ℝ) ≤ r := ge_of_tendsto hr
    (eventually_nhdsWithin_of_forall fun x hx => hf (le_of_lt hx))
  exact ⟨Subtype.ext (le_antisymm (fr.trans rc) (cl.trans lf)),
    le_antisymm (lf.trans (fr.trans rc)) cl, le_antisymm rc (cl.trans (lf.trans fr))⟩

open Classical in
/-- An increasing function with a jump from below the diagonal to above it. -/
noncomputable def up (x : I) : I := if (x : ℝ) < 1 / 2 then ⟨0, by simp⟩ else ⟨1, by simp⟩

lemma up_monotone : Monotone up := by
  intro x y h
  have h' : (x : ℝ) ≤ y := h
  unfold up
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Subtype.mk_le_mk.2 zero_le_one
  · linarith
  · exact le_rfl

/-- A jump can carry the graph from below the diagonal to above it. -/
lemma up_crosses (x : I) : ((0 : ℝ) < x → (x : ℝ) < 1 / 2 → up x < x) ∧
    ((1 / 2 : ℝ) ≤ x → (x : ℝ) < 1 → x < up x) := by
  constructor
  · intro h0 h
    rw [up, ite_eq_left h]
    exact h0
  · intro h h1
    rw [up, ite_eq_right (not_lt.2 h)]
    exact h1

/-! ### Decreasing functions -/

open Classical in
/-- `f x = 1` for `x ≤ 1/2` and `f x = 0` for `x > 1/2`. -/
noncomputable def down (x : I) : I := if (x : ℝ) ≤ 1 / 2 then ⟨1, by simp⟩ else ⟨0, by simp⟩

lemma down_antitone : Antitone down := by
  intro x y h
  have h' : (x : ℝ) ≤ y := h
  unfold down
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith
  · exact Subtype.mk_le_mk.2 zero_le_one
  · exact le_rfl

lemma down_zero : down ⟨0, by simp⟩ = ⟨1, by simp⟩ := ite_eq_left (by norm_num)

lemma down_one : down ⟨1, by simp⟩ = ⟨0, by simp⟩ := ite_eq_right (by norm_num)

/-- `down` has only the values `0` and `1`, and these two are not fixed. -/
lemma down_no_fixed (x : I) : down x ≠ x := by
  intro h
  have values : down x = ⟨1, by simp⟩ ∨ down x = ⟨0, by simp⟩ := by
    unfold down
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases values with h' | h' <;> rw [h] at h' <;> subst h'
  · rw [down_one] at h
    exact zero_ne_one (congrArg Subtype.val h)
  · rw [down_zero] at h
    exact one_ne_zero (congrArg Subtype.val h)

/-- `set.order.eg-jumps`. Every subset of `[0,1]` has a least upper and a greatest lower bound; an
increasing `f : [0,1] → [0,1]` has a fixed point, and the largest one is the least upper bound of all
`x` with `x ≤ f x`. The graph begins on or above the diagonal and ends on or below it; its jumps go
upwards, and where it passes from above the diagonal to below it there is no jump; the function `up`
has a jump from below to above. The decreasing function `down` has no fixed point. -/
theorem jumps :
    (∀ S : Set I, (∃ z, IsLUB S z) ∧ ∃ z, IsGLB S z) ∧
    (∀ f : I → I, Monotone f →
      (∃ x, IsLUB {x | x ≤ f x} x ∧ IsGreatest {x | f x = x} x) ∧
      ((⟨0, by simp⟩ : I) ≤ f ⟨0, by simp⟩ ∧ f ⟨1, by simp⟩ ≤ (⟨1, by simp⟩ : I)) ∧
      ∀ c : I, (0 : ℝ) < c → (c : ℝ) < 1 →
        ∃ l r : ℝ, Tendsto (fun x => (f x : ℝ)) (𝓝[<] c) (𝓝 l) ∧
          Tendsto (fun x => (f x : ℝ)) (𝓝[>] c) (𝓝 r) ∧ l ≤ f c ∧ (f c : ℝ) ≤ r ∧
          ((∃ᶠ x in 𝓝[<] c, x ≤ f x) → (∃ᶠ x in 𝓝[>] c, f x ≤ x) → f c = c ∧ l = c ∧ r = c)) ∧
    (Monotone up ∧ ∀ x : I, ((0 : ℝ) < x → (x : ℝ) < 1 / 2 → up x < x) ∧
      ((1 / 2 : ℝ) ≤ x → (x : ℝ) < 1 → x < up x)) ∧
    (Antitone down ∧ down ⟨0, by simp⟩ = ⟨1, by simp⟩ ∧ down ⟨1, by simp⟩ = ⟨0, by simp⟩ ∧
      ∀ x, down x ≠ x) := by
  refine ⟨fun S => ⟨exists_lub S, exists_glb S⟩, fun f hf => ⟨largest_fixed hf,
    ⟨(f _).2.1, (f _).2.2⟩, fun c h0 h1 => ?_⟩, ⟨up_monotone, up_crosses⟩,
    down_antitone, down_zero, down_one, down_no_fixed⟩
  obtain ⟨l, r, hl, hr, h, h'⟩ := jump_up hf h0 h1
  exact ⟨l, r, hl, hr, h, h', no_jump_down hf hl hr⟩

end Arche.Lessons.Next.N8Order.Jumps
