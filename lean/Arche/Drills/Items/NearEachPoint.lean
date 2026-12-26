import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic
import Arche.Lessons.Sheaves.Stalks

set_option autoImplicit false

/-!
Certificates for the drills of `library/drills/dev.top.sheaves.sheaf.near-each-point.yaml`.

The last drills use the elementary presheaves and sheaves of `Arche.Lessons.Sheaves.Basic`.
-/

namespace Arche.Drills.Items.NearEachPoint

open TopologicalSpace Set
open Arche.Lessons.Sheaves

/-! ### Which properties are local on the line? -/

/-- A property `P f S` of a function `f` on a set `S` *passes from near to everywhere* if every
function on the line that has it on some open interval around each point has it on the line. -/
def Passes (P : (ℝ → ℝ) → Set ℝ → Prop) : Prop :=
  ∀ f : ℝ → ℝ, (∀ x, ∃ a b, x ∈ Ioo a b ∧ P f (Ioo a b)) → P f univ

/-- `f` is bounded on `S`. -/
def BoundedOn (f : ℝ → ℝ) (S : Set ℝ) : Prop := ∃ C, ∀ x ∈ S, |f x| ≤ C

/-- `f` is `0` at no point of `S`. -/
def NowhereZeroOn (f : ℝ → ℝ) (S : Set ℝ) : Prop := ∀ x ∈ S, f x ≠ 0

/-- `f` never decreases on `S`. -/
def NeverDecreasesOn (f : ℝ → ℝ) (S : Set ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x < y → f x ≤ f y

/-- A function that never decreases near each point never decreases. The interval from `x` to `y` is
cut into finitely many pieces, each inside an interval on which `f` never decreases. -/
theorem neverDecreases_passes : Passes NeverDecreasesOn := by
  intro f h x _ y _ hxy
  choose a b hx hf using h
  obtain ⟨t, t0, tm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hxy.le
    (c := fun z : ℝ => (Subtype.val ⁻¹' Ioo (a z) (b z) : Set (Icc x y)))
    (fun z => isOpen_Ioo.preimage continuous_subtypeVal)
    (fun z _ => mem_iUnion.2 ⟨z.1, hx z.1⟩)
  have mono : Monotone fun n => f (t n) := by
    refine monotone_nat_of_le_succ fun n => ?_
    obtain ⟨i, hi⟩ := ht n
    have hle := tm n.le_succ
    rcases hle.eq_or_lt with e | l
    · exact (congrArg (fun z : Icc x y => f z) e).le
    · exact hf i _ (hi (left_mem_Icc.2 hle)) _ (hi (right_mem_Icc.2 hle)) l
  have := mono (Nat.zero_le m)
  simpa only [t0, hm m le_rfl] using this

/-- `x ^ 2` is uniformly continuous on each bounded interval. -/
theorem sq_uniform_bounded (a b : ℝ) : UniformContinuousOn (fun x : ℝ => x ^ 2) (Ioo a b) :=
  (isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)).mono Ioo_subset_Icc_self

/-- `x ^ 2` is not uniformly continuous on the line. -/
theorem sq_not_uniform : ¬ UniformContinuousOn (fun x : ℝ => x ^ 2) univ := by
  intro h
  obtain ⟨d, hd, H⟩ := Metric.uniformContinuousOn_iff.1 h 1 one_pos
  have := H (1 / d + d / 2) trivial (1 / d) trivial (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  rw [Real.dist_eq] at this
  have e : (1 / d + d / 2) ^ 2 - (1 / d) ^ 2 = 1 + d ^ 2 / 4 := by field_simp; ring
  simp only [e] at this
  rw [abs_of_pos (by positivity)] at this
  nlinarith [sq_nonneg d]

/-- `dev.top.sheaves.sheaf.near-each-point/which-are-local`: if each point of the line has an open
interval on which `f` is differentiable, or nowhere `0`, or never decreasing, then `f` is so on the
line. For *bounded* and *uniformly continuous* this fails: `x` is bounded on an interval around each
point and not on the line, and `x ^ 2` is uniformly continuous on each bounded interval and not on
the line. The step with the halves: if `f b < f a`, then `f` is smaller at the right end than at the
left end on one of the halves too. -/
theorem which_are_local :
    Passes (fun f S => DifferentiableOn ℝ f S) ∧ ¬ Passes BoundedOn ∧ Passes NowhereZeroOn ∧
    Passes NeverDecreasesOn ∧ ¬ Passes (fun f S => UniformContinuousOn f S) ∧
    ((∀ x : ℝ, ∃ a b, x ∈ Ioo a b ∧ BoundedOn (fun x => x) (Ioo a b)) ∧
      ¬ BoundedOn (fun x => x) univ) ∧
    ((∀ a b : ℝ, UniformContinuousOn (fun x : ℝ => x ^ 2) (Ioo a b)) ∧
      ¬ UniformContinuousOn (fun x : ℝ => x ^ 2) univ) ∧
    (∀ (f : ℝ → ℝ) (a b : ℝ), f b < f a →
      f ((a + b) / 2) < f a ∨ f b < f ((a + b) / 2)) := by
  have near (x : ℝ) : ∃ a b, x ∈ Ioo a b ∧ BoundedOn (fun x => x) (Ioo a b) :=
    ⟨x - 1, x + 1, ⟨by linarith, by linarith⟩, |x| + 1, fun y hy => abs_le.2
      ⟨by linarith [neg_abs_le x, hy.1], by linarith [le_abs_self x, hy.2]⟩⟩
  have far : ¬ BoundedOn (fun x => x) univ := fun ⟨C, hC⟩ => by
    have := hC (|C| + 1) trivial
    rw [abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self C]
  refine ⟨fun f h x _ => ?_, fun h => far (h _ near), fun f h x _ => ?_, neverDecreases_passes,
    fun h => sq_not_uniform (h _ fun x => ⟨x - 1, x + 1, ⟨by linarith, by linarith⟩,
      sq_uniform_bounded _ _⟩), ⟨near, far⟩, ⟨sq_uniform_bounded, sq_not_uniform⟩, ?_⟩
  · obtain ⟨a, b, hx, hf⟩ := h x
    exact ((hf x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).differentiableWithinAt
  · obtain ⟨a, b, hx, hf⟩ := h x
    exact hf x hx
  · intro f a b h
    by_contra! H
    linarith [H.1, H.2]

/-! ### Rules with one element too many -/

/-- The restriction of a function on `U` to a smaller open set `V`. -/
def cut {U V : Opens ℝ} (h : V ≤ U) (f : U → ℝ) : V → ℝ := fun x => f ⟨x.1, h x.2⟩

/-- A rule: which functions on an open set of the line belong to it, and which two of them count as
the same. -/
structure Rule where
  /-- The functions that belong to `U`. -/
  mem : ∀ U : Opens ℝ, (U → ℝ) → Prop
  /-- Two functions on `U` count as the same. -/
  same : ∀ U : Opens ℝ, (U → ℝ) → (U → ℝ) → Prop

/-- `f` and `g` are different elements over `U`, but become the same near each point of `U`. -/
def Rule.Lost (R : Rule) (U : Opens ℝ) (f g : U → ℝ) : Prop :=
  R.mem U f ∧ R.mem U g ∧ ¬ R.same U f g ∧
    ∀ x ∈ U, ∃ (V : Opens ℝ) (_ : x ∈ V) (h : V ≤ U), R.same V (cut h f) (cut h g)

/-- The rule makes sense: *the same* is an equivalence, and both parts respect restriction. -/
def Rule.Sound (R : Rule) : Prop :=
  (∀ U, Equivalence (R.same U)) ∧
  (∀ {U V : Opens ℝ} (h : V ≤ U) (f : U → ℝ), R.mem U f → R.mem V (cut h f)) ∧
  ∀ {U V : Opens ℝ} (h : V ≤ U) (f g : U → ℝ), R.same U f g → R.same V (cut h f) (cut h g)

/-- `d` is constant on some open interval inside `U` around each point of `U`. -/
def ConstantNear {A : Type*} (U : Opens ℝ) (d : U → A) : Prop :=
  ∀ x ∈ U, ∃ a b, x ∈ Ioo a b ∧ ∃ (h : Ioo a b ⊆ U) (c : A), ∀ y (hy : y ∈ Ioo a b), d ⟨y, h hy⟩ = c

/-- Bounded functions, without counting any two as the same. -/
def boundedRule : Rule := ⟨fun _ f => ∃ C, ∀ x, |f x| ≤ C, fun _ f g => f = g⟩

/-- Continuous functions; the same if the difference is bounded on `U`. -/
def moduloBounded : Rule := ⟨fun _ f => Continuous f, fun _ f g => ∃ C, ∀ x, |f x - g x| ≤ C⟩

/-- Continuous functions; the same if the difference is constant on `U`. -/
def moduloConstant : Rule := ⟨fun _ f => Continuous f, fun _ f g => ∃ c, ∀ x, f x - g x = c⟩

/-- Continuous functions; the same if each point of `U` has an open interval on which the difference
is constant. -/
def moduloNearConstant : Rule :=
  ⟨fun _ f => Continuous f, fun U f g => ConstantNear U fun x => f x - g x⟩

/-- All functions; the same if they differ at finitely many points only. -/
def moduloFinite : Rule := ⟨fun _ _ => True, fun _ f g => {x | f x ≠ g x}.Finite⟩

/-- An open interval inside `U` around a point of `U`. -/
theorem exists_interval (U : Opens ℝ) {x : ℝ} (hx : x ∈ U) :
    ∃ a b, x ∈ Ioo a b ∧ Ioo a b ⊆ (U : Set ℝ) :=
  mem_nhds_iff_exists_Ioo_subset.1 (U.2.mem_nhds hx)

/-- A function that is constant near each point of `U` is so on every smaller open set. -/
theorem ConstantNear.cut {A : Type*} {U V : Opens ℝ} (h : V ≤ U) {d : U → A}
    (hd : ConstantNear U d) : ConstantNear V fun x => d ⟨x.1, h x.2⟩ := by
  intro x hx
  obtain ⟨a, b, hab, k, c, hc⟩ := hd x (h hx)
  obtain ⟨a', b', hab', k'⟩ := exists_interval V hx
  refine ⟨max a a', min b b', ⟨max_lt hab.1 hab'.1, lt_min hab.2 hab'.2⟩,
    fun y hy => k' ⟨(max_lt_iff.1 hy.1).2, (lt_min_iff.1 hy.2).2⟩, c,
    fun y hy => hc y ⟨(max_lt_iff.1 hy.1).1, (lt_min_iff.1 hy.2).1⟩⟩

/-- All five rules make sense. -/
theorem rules_sound : boundedRule.Sound ∧ moduloBounded.Sound ∧ moduloConstant.Sound ∧
    moduloNearConstant.Sound ∧ moduloFinite.Sound := by
  have cts {U V : Opens ℝ} (h : V ≤ U) (f : U → ℝ) (hf : Continuous f) : Continuous (cut h f) :=
    hf.comp (continuous_subtypeVal.subtype_mk _)
  refine ⟨⟨fun U => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun h f ⟨C, hC⟩ => ⟨C, fun x => hC _⟩,
      fun h f g e => congrArg (cut h) e⟩,
    ⟨fun U => ⟨fun f => ⟨0, fun x => by simp⟩,
      fun ⟨C, hC⟩ => ⟨C, fun x => (abs_sub_comm _ _).trans_le (hC x)⟩,
      fun ⟨C, hC⟩ ⟨D, hD⟩ => ⟨C + D, fun x => (abs_sub_le _ _ _).trans (add_le_add (hC x) (hD x))⟩⟩,
      cts, fun h f g ⟨C, hC⟩ => ⟨C, fun x => hC _⟩⟩,
    ⟨fun U => ⟨fun f => ⟨0, fun x => sub_self _⟩,
      fun ⟨c, hc⟩ => ⟨-c, fun x => by rw [← hc x]; ring⟩,
      fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, fun x => by rw [← hc x, ← hd x]; ring⟩⟩,
      cts, fun h f g ⟨C, hC⟩ => ⟨C, fun x => hC _⟩⟩,
    ⟨fun U => ⟨fun f x hx => ?_, fun H x hx => ?_, fun H K x hx => ?_⟩,
      cts, fun h f g H => ConstantNear.cut (d := fun x => f x - g x) h H⟩,
    ⟨fun U => ⟨fun f => finite_empty.subset fun x hx => hx rfl, fun H => ?_, fun H K => ?_⟩,
      fun _ _ _ => trivial,
      fun h f g H => ?_⟩⟩
  · obtain ⟨a, b, hab, k⟩ := exists_interval U hx
    exact ⟨a, b, hab, k, 0, fun y hy => sub_self _⟩
  · obtain ⟨a, b, hab, k, c, hc⟩ := H x hx
    exact ⟨a, b, hab, k, -c, fun y hy => by rw [← hc y hy]; ring⟩
  · obtain ⟨a, b, hab, k, c, hc⟩ := H x hx
    obtain ⟨a', b', hab', k', c', hc'⟩ := K x hx
    refine ⟨max a a', min b b', ⟨max_lt hab.1 hab'.1, lt_min hab.2 hab'.2⟩,
      fun y hy => k ⟨(max_lt_iff.1 hy.1).1, (lt_min_iff.1 hy.2).1⟩, c + c', fun y hy => ?_⟩
    rw [← hc y ⟨(max_lt_iff.1 hy.1).1, (lt_min_iff.1 hy.2).1⟩,
      ← hc' y ⟨(max_lt_iff.1 hy.1).2, (lt_min_iff.1 hy.2).2⟩]
    ring
  · exact H.subset fun x hx => Ne.symm hx
  · refine (H.union K).subset fun x hx => ?_
    by_contra hn
    rw [mem_union, not_or] at hn
    exact hx ((not_not.1 hn.1).trans (not_not.1 hn.2))
  · exact Finite.preimage (f := fun x => (⟨x.1, h x.2⟩ : _))
      (fun x _ y _ e => Subtype.ext (Subtype.mk.inj e)) H

/-- The open intervals from `0` to `1` and from `2` to `3`, together. -/
def twoIntervals : Opens ℝ := ⟨Ioo 0 1 ∪ Ioo 2 3, isOpen_Ioo.union isOpen_Ioo⟩

/-- The function on the two intervals that is `0` on the first and `1` on the second. -/
noncomputable def step : twoIntervals → ℝ := fun x => if x.1 < 3 / 2 then 0 else 1

/-- The function on the line that is `1` at the integers and `0` elsewhere. -/
noncomputable def comb : (⊤ : Opens ℝ) → ℝ := fun x => (range ((↑) : ℤ → ℝ)).indicator 1 x.1

/-- The step is constant near each point. -/
theorem step_near : ConstantNear twoIntervals step := by
  rintro x (hx | hx)
  · refine ⟨0, 1, hx, fun y hy => Or.inl hy, 0, fun y hy => ite_eq_left ?_⟩
    change y < 3 / 2
    linarith [hy.2]
  · refine ⟨2, 3, hx, fun y hy => Or.inr hy, 1, fun y hy => ite_eq_right ?_⟩
    change ¬ y < 3 / 2
    linarith [hy.1]

/-- A function on an open set that is constant near each point is continuous. -/
theorem ConstantNear.locallyConstant {A : Type*} {U : Opens ℝ} {d : U → A}
    (h : ConstantNear U d) : IsLocallyConstant d := by
  refine (IsLocallyConstant.iff_exists_open d).2 fun x => ?_
  obtain ⟨a, b, hab, k, c, hc⟩ := h x.1 x.2
  exact ⟨Subtype.val ⁻¹' Ioo a b, isOpen_Ioo.preimage continuous_subtypeVal, hab,
    fun y hy => (hc y.1 hy).trans (hc x.1 hab).symm⟩

/-- `dev.top.sheaves.sheaf.near-each-point/one-too-many`: all five rules make sense. For the bounded
functions and for the continuous functions up to a difference that is constant near each point, two
different elements over an open set never become the same near each point. For the other three they
can: `x` and `0` on the line; the function with the values `0` and `1` on two separate intervals, and
`0`; the function that is `1` at the integers and `0` elsewhere, and `0`. -/
theorem one_too_many :
    (boundedRule.Sound ∧ moduloBounded.Sound ∧ moduloConstant.Sound ∧
      moduloNearConstant.Sound ∧ moduloFinite.Sound) ∧
    (¬ ∃ U f g, boundedRule.Lost U f g) ∧
    moduloBounded.Lost ⊤ (fun x => x.1) (fun _ => 0) ∧
    moduloConstant.Lost twoIntervals step (fun _ => 0) ∧
    (¬ ∃ U f g, moduloNearConstant.Lost U f g) ∧
    moduloFinite.Lost ⊤ comb (fun _ => 0) := by
  refine ⟨rules_sound, ?_, ⟨continuous_subtypeVal, continuous_const, ?_, ?_⟩,
    ⟨step_near.locallyConstant.continuous, continuous_const, ?_, ?_⟩, ?_,
    ⟨trivial, trivial, ?_, ?_⟩⟩
  · rintro ⟨U, f, g, -, -, hne, h⟩
    refine hne (funext fun x => ?_)
    obtain ⟨V, hV, k, e⟩ := h x.1 x.2
    exact congrFun e ⟨x.1, hV⟩
  · rintro ⟨C, hC⟩
    have := hC ⟨|C| + 1, trivial⟩
    simp only [sub_zero] at this
    rw [abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self C]
  · intro x _
    refine ⟨⟨Ioo (x - 1) (x + 1), isOpen_Ioo⟩, ⟨by linarith, by linarith⟩, le_top, |x| + 1, ?_⟩
    rintro ⟨y, hy⟩
    change |y - 0| ≤ _
    rw [sub_zero]
    exact abs_le.2 ⟨by linarith [neg_abs_le x, hy.1], by linarith [le_abs_self x, hy.2]⟩
  · rintro ⟨c, hc⟩
    have h1 := hc ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩
    have h2 := hc ⟨5 / 2, Or.inr ⟨by norm_num, by norm_num⟩⟩
    norm_num [step] at h1 h2
    linarith
  · intro x hx
    obtain ⟨a, b, hab, k, c, hc⟩ := step_near x hx
    exact ⟨⟨Ioo a b, isOpen_Ioo⟩, hab, k, c, fun y => (sub_zero _).trans (hc y.1 y.2)⟩
  · rintro ⟨U, f, g, -, -, hne, h⟩
    refine hne fun x hx => ?_
    obtain ⟨V, hV, k, e⟩ := h x hx
    obtain ⟨a, b, hab, k', c, hc⟩ := e x hV
    exact ⟨a, b, hab, k'.trans k, c, hc⟩
  · intro H
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℤ => (⟨(n : ℝ), trivial⟩ : (⊤ : Opens ℝ)))
      (fun m n e => Int.cast_injective (Subtype.mk.inj e)) (fun n => ?_) H
    change comb _ ≠ 0
    simp [comb]
  · intro x _
    refine ⟨⟨Ioo (x - 1 / 2) (x + 1 / 2), isOpen_Ioo⟩, ⟨by linarith, by linarith⟩, le_top,
      Set.Subsingleton.finite ?_⟩
    have key (y : ℝ) (h : comb ⟨y, trivial⟩ ≠ 0) : ∃ n : ℤ, (n : ℝ) = y := by
      by_contra hn
      exact h (indicator_of_notMem hn _)
    rintro ⟨y, hy⟩ h ⟨z, hz⟩ h'
    obtain ⟨m, rfl⟩ := key y h
    obtain ⟨n, rfl⟩ := key z h'
    have h1 : (m : ℝ) < n + 1 := by linarith [hy.2, hz.1]
    have h2 : (n : ℝ) < m + 1 := by linarith [hy.1, hz.2]
    have : m = n := by
      have h1 : m < n + 1 := by exact_mod_cast h1
      have h2 : n < m + 1 := by exact_mod_cast h2
      omega
    subst this
    rfl

/-! ### Germs at zero -/

/-- Two functions on the line have the same germ at `0` if they are equal on some open interval that
contains `0`. -/
def SameGerm (f g : ℝ → ℝ) : Prop := ∃ a b, (0 : ℝ) ∈ Ioo a b ∧ ∀ x ∈ Ioo a b, f x = g x

/-- `dev.top.sheaves.sheaf.near-each-point/same-germ`: `0` and `max (x - 1) 0` have the same germ at
`0`, and so have `x` and `max x (-1/1000)`; the other three pairs have not. Then the reasons: where
the two functions of each pair are equal, and that `cos x` and `1` have the same value and slope at
`0`. -/
theorem same_germ :
    (¬ SameGerm (fun x => x) (fun x => |x|) ∧
      SameGerm (fun _ => 0) (fun x => max (x - 1) 0) ∧
      SameGerm (fun x => x) (fun x => max x (-(1 / 1000))) ∧
      ¬ SameGerm (fun _ => 1) (fun x => Real.cos x) ∧
      ¬ SameGerm (fun x => x ^ 2) (fun x => x ^ 3)) ∧
    (∀ x : ℝ, x ≤ 1 → max (x - 1) 0 = 0) ∧
    (∀ x : ℝ, -(1 / 1000) ≤ x → max x (-(1 / 1000)) = x) ∧
    (∀ x : ℝ, 0 < x → x = |x|) ∧ (∀ x : ℝ, x < 0 → x ≠ |x|) ∧
    (Real.cos 0 = 1 ∧ deriv Real.cos 0 = 0 ∧ deriv (fun _ : ℝ => (1 : ℝ)) 0 = 0 ∧
      ∀ x : ℝ, x ≠ 0 → |x| < 1 → Real.cos x < 1) ∧
    (∀ x : ℝ, x ^ 2 = x ^ 3 ↔ x = 0 ∨ x = 1) := by
  have h1 (x : ℝ) (h : x ≤ 1) : max (x - 1) 0 = 0 := max_eq_right (by linarith)
  have h2 (x : ℝ) (h : -(1 / 1000) ≤ x) : max x (-(1 / 1000)) = x := max_eq_left h
  have h3 (x : ℝ) (h : x < 0) : x ≠ |x| := (h.trans_le (abs_nonneg x)).ne
  have h4 (x : ℝ) (h : x ≠ 0) (h' : |x| < 1) : Real.cos x < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one x) fun e => h ?_
    have := abs_lt.1 h'
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi])).1 e
  have h5 (x : ℝ) : x ^ 2 = x ^ 3 ↔ x = 0 ∨ x = 1 := by
    constructor
    · intro h
      have : x ^ 2 * (x - 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  refine ⟨⟨?_, ⟨-1, 1, by norm_num, fun x hx => (h1 x hx.2.le).symm⟩,
    ⟨-(1 / 1000), 1, by norm_num, fun x hx => (h2 x hx.1.le).symm⟩, ?_, ?_⟩, h1, h2,
    fun x h => (abs_of_pos h).symm, h3, ⟨Real.cos_zero, by simp, by simp, h4⟩, h5⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
    exact h3 (a / 2) (by linarith) (h _ ⟨by linarith, by linarith⟩)
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
    have p : 0 < min b 1 := lt_min hb one_pos
    have q1 := min_le_left b 1
    have q2 := min_le_right b 1
    exact (h4 (min b 1 / 2) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)).ne
      (h _ ⟨by linarith, by linarith⟩).symm
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩
    rcases (h5 _).1 (h (a / 2) ⟨by linarith, by linarith⟩) with e | e <;> linarith

/-! ### Multiplication by `x` -/

/-- The sheaf of continuous real functions on open sets of the line. -/
abbrev C : Presheaf ℝ := continuousSheaf ℝ ℝ

/-- The map `m` that multiplies each function `f(x)` by `x`. -/
def timesX : Hom C C where
  app _ := AddMonoidHom.mk' (fun f => ⟨fun x => x.1 * f.1 x, continuous_subtypeVal.mul f.2⟩)
    fun f g => Subtype.ext (funext fun x => mul_add x.1 (f.1 x) (g.1 x))
  naturality _ _ := rfl

/-- The constant function `1` on the line. -/
def one : C.sec ⊤ := ⟨fun _ => 1, continuous_const⟩

/-- If `x f(x) = x g(x)` on `U`, then `f = g` on `U`: this is clear outside `0`, and at `0` it follows
because `f` and `g` are continuous. -/
theorem timesX_injective (U : Opens ℝ) : Function.Injective (timesX.app U) := by
  intro f g h
  have d : Dense ((↑) ⁻¹' {(0 : ℝ)}ᶜ : Set U) :=
    (dense_compl_singleton (0 : ℝ)).preimage U.2.isOpenMap_subtypeVal
  refine Subtype.ext (Continuous.ext_on d f.2 g.2 fun x hx => ?_)
  exact mul_left_cancel₀ hx (congrFun (congrArg Subtype.val h) x)

/-- `dev.top.sheaves.sheaf.near-each-point/times-x`: on the sheaf of continuous functions on open
sets of the line, multiplication by `x` is one-to-one on the germs at each point and on the functions
on each open set. It is onto on the germs at each point `a ≠ 0`, but not at `0`, where the germ of the
function `1` is not reached. The function `x f(x)` is `0` at `0`. -/
theorem times_x :
    (∀ a, Function.Injective (timesX.stalk a)) ∧
    (¬ ∀ a, Function.Surjective (timesX.stalk a)) ∧
    (∀ a, a ≠ 0 → Function.Surjective (timesX.stalk a)) ∧
    (∀ U, Function.Injective (timesX.app U)) ∧
    (¬ ∃ g, timesX.stalk 0 g = C.germ (Opens.mem_top 0) one) ∧
    (∀ (U : Opens ℝ) (h : (0 : ℝ) ∈ U) (f : C.sec U), (timesX.app U f).1 ⟨0, h⟩ = 0) := by
  have zero (U : Opens ℝ) (h : (0 : ℝ) ∈ U) (f : C.sec U) : (timesX.app U f).1 ⟨0, h⟩ = 0 :=
    zero_mul (f.1 ⟨0, h⟩)
  have no : ¬ ∃ g, timesX.stalk 0 g = C.germ (Opens.mem_top 0) one := by
    rw [Stalks.mem_range_stalk]
    rintro ⟨W, hW, h, s, e⟩
    have := (zero W hW s).symm.trans (congrFun (congrArg Subtype.val e) ⟨0, hW⟩)
    exact zero_ne_one this
  refine ⟨Stalks.stalk_injective _ timesX_injective, fun h => no (h 0 _), fun a ha g => ?_,
    timesX_injective, no, zero⟩
  obtain ⟨U, hU, t, rfl⟩ := C.exists_germ g
  refine (Stalks.mem_range_stalk timesX hU t).2
    ⟨U ⊓ ⟨{0}ᶜ, isOpen_compl_singleton⟩, ⟨hU, ha⟩, inf_le_left,
      ⟨fun x => x.1⁻¹ * t.1 ⟨x.1, x.2.1⟩, ?_⟩, ?_⟩
  · exact (continuous_subtypeVal.inv₀ fun x => x.2.2).mul
      (t.2.comp (continuous_subtypeVal.subtype_mk _))
  · exact Subtype.ext (funext fun x => mul_inv_cancel_left₀ x.2.2 _)

/-! ### Lifting a section -/

section Lift

variable {X : Type} [TopologicalSpace X] {F G : Presheaf X}

/-- Each section of `G` is, near each point, the image of a section of `F`. -/
def OntoNear (φ : Hom F G) : Prop :=
  ∀ (U : Opens X) (t : G.sec U), ∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (h : V ≤ U) (s : F.sec V),
    φ.app V s = G.res h t

/-- The first line: the open sets `W i` have the union `X`, and `φ` takes the section `s i` over
`W i` to the restriction of `t`. -/
def Lifts (φ : Hom F G) (t : G.sec ⊤) {ι : Type} (W : ι → Opens X) (s : ∀ i, F.sec (W i)) : Prop :=
  ⨆ i, W i = ⊤ ∧ ∀ i, φ.app (W i) (s i) = G.res le_top t

/-- The third line: any two of the sections have the same restriction to the intersection. -/
def Agree {ι : Type} (W : ι → Opens X) (s : ∀ i, F.sec (W i)) : Prop :=
  ∀ i j, F.res (inf_le_left : W i ⊓ W j ≤ W i) (s i) = F.res inf_le_right (s j)

end Lift

/-- Integer functions on open sets of the line that are `0` outside the points `0` and `1`. -/
def twoPoints : LocalCondition ℝ ℤ where
  good U :=
    { carrier := {f | ∀ x : U, x.1 ≠ 0 → x.1 ≠ 1 → f x = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun hf hg x h k => by simp [hf x h k, hg x h k]
      neg_mem' := fun hf x h k => by simp [hf x h k] }
  res h _ hf x := hf ⟨x.1, h x.2⟩
  loc H x h k := by
    obtain ⟨V, hV, l, hf⟩ := H x.1 x.2
    exact hf ⟨x.1, hV⟩ h k

open Classical in
/-- The map from the locally constant integer functions to the functions on the points `0` and `1`:
the values at the two points are kept, all others are replaced by `0`. -/
noncomputable def values : Hom (constantSheaf ℝ ℤ) (functions twoPoints) where
  app U := AddMonoidHom.mk'
    (fun f => ⟨fun x => if x.1 = 0 ∨ x.1 = 1 then f.1 x else 0, fun x h k => by simp [h, k]⟩)
    fun f g => Subtype.ext (funext fun x => by
      change (if _ then f.1 x + g.1 x else 0) = (if _ then f.1 x else 0) + (if _ then g.1 x else 0)
      split_ifs <;> simp)
  naturality _ _ := rfl

theorem values_apply {U : Opens ℝ} (f : (constantSheaf ℝ ℤ).sec U) (x : U)
    (h : x.1 = 0 ∨ x.1 = 1) : ((values.app U f).1 x) = f.1 x := ite_eq_left h

/-- The locally constant function with the one value `n`. -/
def constSec (U : Opens ℝ) (n : ℤ) : (constantSheaf ℝ ℤ).sec U :=
  ⟨fun _ => n, IsLocallyConstant.const n⟩

/-- If at most one of the points `0` and `1` lies in `V`, every section over `V` is the image of a
constant. -/
theorem values_const {V : Opens ℝ} (t : (functions twoPoints).sec V) (n : ℤ)
    (h : ∀ x : V, x.1 = 0 ∨ x.1 = 1 → t.1 x = n) : values.app V (constSec V n) = t := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x.1 = 0 ∨ x.1 = 1
  · rw [values_apply _ _ hx, h x hx]; rfl
  · rw [not_or] at hx
    rw [t.2 x hx.1 hx.2]
    exact (values.app V (constSec V n)).2 x hx.1 hx.2

/-- Near each point the map is onto. -/
theorem values_ontoNear : OntoNear values := by
  intro U t x hx
  have main (p q : ℝ) (hpq : ∀ y, y = 0 ∨ y = 1 → y ≠ q → y = p) (hxq : x ≠ q) :
      ∃ (V : Opens ℝ) (_ : x ∈ V) (h : V ≤ U) (s : (constantSheaf ℝ ℤ).sec V),
        values.app V s = (functions twoPoints).res h t := by
    classical
    refine ⟨U ⊓ ⟨{q}ᶜ, isOpen_compl_singleton⟩, ⟨hx, hxq⟩, inf_le_left,
      constSec _ (if hp : p ∈ U then t.1 ⟨p, hp⟩ else 0), values_const _ _ ?_⟩
    rintro ⟨y, hy, hyq⟩ h
    obtain rfl := hpq y h hyq
    have e : (if hp : y ∈ U then t.1 ⟨y, hp⟩ else 0) = t.1 ⟨y, hy⟩ := dite_eq_left hy
    exact e.symm
  by_cases h : x = 1
  · exact main 1 0 (fun y hy hn => hy.resolve_left hn) (by rw [h]; norm_num)
  · exact main 0 1 (fun y hy hn => hy.resolve_right hn) h

/-- The section over the line that is `0` at `0` and `1` at `1`. -/
noncomputable def target : (functions twoPoints).sec ⊤ := by
  classical
  exact ⟨fun x => if x.1 = 1 then 1 else 0, fun x _ k => ite_eq_right k⟩

/-- The line without `1`, and the line without `0`. -/
def pieces : Bool → Opens ℝ := fun b => ⟨{if b then 0 else 1}ᶜ, isOpen_compl_singleton⟩

/-- The constant `0` on the line without `1`, and the constant `1` on the line without `0`. -/
def lifts (b : Bool) : (constantSheaf ℝ ℤ).sec (pieces b) := constSec _ (if b then 1 else 0)

/-- The counterexample to the third line. The map takes the two sections to the
restrictions of `target`, but on the intersection one is `0` and the other is `1`; and `target` is not the image of any section over
the line, because a locally constant function on the line is constant. -/
theorem counterexample : Lifts values target pieces lifts ∧ ¬ Agree pieces lifts ∧
    ¬ ∃ s, values.app ⊤ s = target := by
  refine ⟨⟨top_le_iff.1 fun x _ => Opens.mem_iSup.2 ?_, ?_⟩, fun h => ?_, ?_⟩
  · by_cases h : x = 1
    · exact ⟨true, by change x ≠ 0; rw [h]; norm_num⟩
    · exact ⟨false, h⟩
  · rintro (_ | _)
    · refine values_const _ _ fun x _ => ite_eq_right ?_
      exact x.2
    · refine values_const _ _ fun x hx => ite_eq_left ?_
      exact hx.resolve_left x.2
  · have := congrFun (congrArg Subtype.val (h false true))
      ⟨2, by change (2 : ℝ) ≠ 1; norm_num, by change (2 : ℝ) ≠ 0; norm_num⟩
    exact zero_ne_one (α := ℤ) this
  · rintro ⟨s, hs⟩
    have v (x : ℝ) (h : x = 0 ∨ x = 1) : s.1 ⟨x, trivial⟩ = target.1 ⟨x, trivial⟩ :=
      (values_apply s ⟨x, trivial⟩ h).symm.trans (congrFun (congrArg Subtype.val hs) _)
    have : PreconnectedSpace (⊤ : Opens ℝ) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_univ (α := ℝ))
    have c : s.1 ⟨0, trivial⟩ = s.1 ⟨1, trivial⟩ :=
      IsLocallyConstant.apply_eq_of_isPreconnected s.2 isPreconnected_univ trivial trivial
    rw [v 0 (Or.inl rfl), v 1 (Or.inr rfl)] at c
    simp [target] at c

/-- `dev.top.sheaves.sheaf.near-each-point/false-lift`: for a map `φ : F → G` between sheaves of
abelian groups such that each section of `G` is, near each point, the image of a section of `F`, and a
section `t` of `G` over `X`:

* the first line follows, and the second follows from the first;
* the third does not follow from the first two: there is a counterexample, on the real line, in which
  `t` is not even the image of a section over the whole space;
* the fourth line follows from the third, and the fifth from the ones before it.

Two sections with the same image differ by a section that `φ` takes to `0`. If `φ` is one-to-one on the
sections over each open set, the third line is right as well, and `t` is an image. -/
theorem false_lift :
    (∀ (X : Type) [TopologicalSpace X] (F G : Presheaf X) (φ : Hom F G),
      F.IsSheaf → G.IsSheaf → OntoNear φ → ∀ t : G.sec ⊤,
      (∃ (ι : Type) (W : ι → Opens X) (s : ∀ i, F.sec (W i)), Lifts φ t W s) ∧
      ∀ (ι : Type) (W : ι → Opens X) (s : ∀ i, F.sec (W i)), Lifts φ t W s →
        (∀ i j, φ.app (W i ⊓ W j) (F.res inf_le_left (s i)) =
          φ.app (W i ⊓ W j) (F.res inf_le_right (s j))) ∧
        (Agree W s → ∃ r : F.sec ⊤, ∀ i, F.res le_top r = s i) ∧
        (∀ r : F.sec ⊤, (∀ i, F.res le_top r = s i) →
          (∀ i, G.res (le_top : W i ≤ ⊤) (φ.app ⊤ r) = G.res le_top t) ∧ φ.app ⊤ r = t) ∧
        ((∀ U, Function.Injective (φ.app U)) → Agree W s ∧ ∃ r, φ.app ⊤ r = t)) ∧
    (∃ (X : Type) (_ : TopologicalSpace X) (F G : Presheaf X) (φ : Hom F G),
      F.IsSheaf ∧ G.IsSheaf ∧ OntoNear φ ∧ ∃ (t : G.sec ⊤) (ι : Type) (W : ι → Opens X)
        (s : ∀ i, F.sec (W i)), Lifts φ t W s ∧ ¬ Agree W s ∧ ¬ ∃ r, φ.app ⊤ r = t) ∧
    (∀ (X : Type) [TopologicalSpace X] (F G : Presheaf X) (φ : Hom F G) (U : Opens X)
      (s s' : F.sec U), φ.app U s = φ.app U s' → φ.app U (s - s') = 0) := by
  refine ⟨fun X _ F G φ hF hG hφ t => ⟨?_, fun ι W s ⟨hW, hs⟩ => ?_⟩,
    ⟨ℝ, inferInstance, _, _, values, functions_isSheaf _, functions_isSheaf _, values_ontoNear,
      target, Bool, pieces, lifts, counterexample⟩,
    fun X _ F G φ U s s' h => by rw [map_sub, h, sub_self]⟩
  · choose V hV h s hs using fun x : X => hφ ⊤ t x trivial
    exact ⟨X, V, s, top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hV x⟩, hs⟩
  · have two (i j) : φ.app (W i ⊓ W j) (F.res inf_le_left (s i)) =
        φ.app (W i ⊓ W j) (F.res inf_le_right (s j)) := by
      rw [φ.naturality, φ.naturality, hs, hs, G.res_res, G.res_res]
    have four (a : Agree W s) : ∃ r : F.sec ⊤, ∀ i, F.res le_top r = s i :=
      hF.glue (fun _ => le_top) hW.ge s a
    have five (r : F.sec ⊤) (hr : ∀ i, F.res le_top r = s i) :
        (∀ i, G.res (le_top : W i ≤ ⊤) (φ.app ⊤ r) = G.res le_top t) ∧ φ.app ⊤ r = t := by
      have e (i) : G.res (le_top : W i ≤ ⊤) (φ.app ⊤ r) = G.res le_top t := by
        rw [← φ.naturality, hr, hs]
      exact ⟨e, hG.ext (fun _ => le_top) hW.ge e⟩
    refine ⟨two, four, five, fun inj => ?_⟩
    have a : Agree W s := fun i j => inj _ (two i j)
    obtain ⟨r, hr⟩ := four a
    exact ⟨a, r, (five r hr).2⟩

/-! ### Counting -/

/-- The union of the open intervals from `0` to `1`, from `2` to `3` and from `4` to `5`. -/
def threeIntervals : Opens ℝ :=
  ⟨⋃ i : Fin 3, Ioo (2 * (i : ℝ)) (2 * i + 1), isOpen_iUnion fun _ => isOpen_Ioo⟩

theorem mem_threeIntervals (x : ℝ) :
    x ∈ threeIntervals ↔ x ∈ Ioo (0 : ℝ) 1 ∪ Ioo 2 3 ∪ Ioo 4 5 := by
  change x ∈ (⋃ i : Fin 3, Ioo (2 * (i : ℝ)) (2 * i + 1)) ↔ _
  simp only [mem_iUnion, Fin.exists_fin_succ, mem_union]
  norm_num [or_assoc]

/-- A function on an open set that is constant near each point is constant on every interval inside
the set. -/
theorem ConstantNear.eq_on {A : Type*} {U : Opens ℝ} {f : U → A} (h : ConstantNear U f) {a b : ℝ}
    (k : Ioo a b ⊆ U) {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    f ⟨x, k hx⟩ = f ⟨y, k hy⟩ := by
  have : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  exact IsLocallyConstant.apply_eq_of_isPreconnected
    (h.locallyConstant.comp_continuous (continuous_inclusion k)) isPreconnected_univ
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) trivial trivial

/-- The `i`-th interval lies in the union. -/
theorem interval_subset (i : Fin 3) :
    Ioo (2 * (i : ℝ)) (2 * i + 1) ⊆ (threeIntervals : Set ℝ) :=
  subset_iUnion (fun i : Fin 3 => Ioo (2 * (i : ℝ)) (2 * i + 1)) i

/-- The middle of the `i`-th interval. -/
theorem middle_mem (i : Fin 3) : 2 * (i : ℝ) + 1 / 2 ∈ Ioo (2 * (i : ℝ)) (2 * i + 1) :=
  ⟨by linarith, by linarith⟩

/-- A function that is constant near each point is given by its values in the middles of the three
intervals, and these can be chosen freely. -/
theorem middles_bijective : Function.Bijective
    (fun (f : {f : threeIntervals → Fin 3 // ConstantNear threeIntervals f}) (i : Fin 3) =>
      f.1 ⟨_, interval_subset i (middle_mem i)⟩) := by
  constructor
  · rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    refine Subtype.ext (funext fun ⟨x, hx⟩ => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hf.eq_on (interval_subset i) hi (middle_mem i)).trans
      ((congrFun h i).trans (hg.eq_on (interval_subset i) (middle_mem i) hi))
  · intro v
    choose c hc using fun x : threeIntervals => mem_iUnion.1 x.2
    have uniq (x : threeIntervals) (i : Fin 3)
        (hi : x.1 ∈ Ioo (2 * (i : ℝ)) (2 * i + 1)) : c x = i := by
      have h1 : ((c x : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith [(hc x).1, hi.2]
      have h2 : ((i : ℕ) : ℝ) < (c x : ℕ) + 1 := by linarith [(hc x).2, hi.1]
      have h1 : (c x : ℕ) < i + 1 := by exact_mod_cast h1
      have h2 : (i : ℕ) < c x + 1 := by exact_mod_cast h2
      exact Fin.ext (by omega)
    refine ⟨⟨fun x => v (c x), fun x hx => ?_⟩,
      funext fun i => congrArg v (uniq _ i (middle_mem i))⟩
    exact ⟨_, _, hc ⟨x, hx⟩, interval_subset _, v (c ⟨x, hx⟩),
      fun y hy => congrArg v (uniq _ _ hy)⟩

/-- `dev.top.sheaves.sheaf.near-each-point/count-locally-constant`: on the union of the three
intervals there are `3` constant functions with values in `{0, 1, 2}`, and `27` that are constant on
some open interval inside the union around each point. These are continuous, are constant on each of
the three intervals, and are given by any choice of three values. -/
theorem count_locally_constant :
    ((threeIntervals : Set ℝ) = Ioo 0 1 ∪ Ioo 2 3 ∪ Ioo 4 5) ∧
    Nat.card {f : threeIntervals → Fin 3 // ∃ c, ∀ x, f x = c} = 3 ∧
    Nat.card {f : threeIntervals → Fin 3 // ConstantNear threeIntervals f} = 27 ∧
    (∀ f : threeIntervals → Fin 3, ConstantNear threeIntervals f → Continuous f ∧
      ∀ (a b : ℝ) (k : Ioo a b ⊆ (threeIntervals : Set ℝ)) (x y : ℝ) (hx : x ∈ Ioo a b)
        (hy : y ∈ Ioo a b), f ⟨x, k hx⟩ = f ⟨y, k hy⟩) ∧
    (∀ v : Fin 3 → Fin 3, ∃! f : threeIntervals → Fin 3, ConstantNear threeIntervals f ∧
      ∀ i, f ⟨_, interval_subset i (middle_mem i)⟩ = v i) := by
  refine ⟨Set.ext mem_threeIntervals, ?_, ?_, fun f h => ⟨h.locallyConstant.continuous,
    fun a b k x y hx hy => h.eq_on k hx hy⟩, fun v => ?_⟩
  · let e : Fin 3 → {f : threeIntervals → Fin 3 // ∃ c, ∀ x, f x = c} :=
      fun c => ⟨fun _ => c, c, fun _ => rfl⟩
    have he : Function.Bijective e := by
      refine ⟨fun a b h => congrFun (congrArg Subtype.val h)
        ⟨_, interval_subset 0 (middle_mem 0)⟩, ?_⟩
      rintro ⟨f, c, hc⟩
      exact ⟨c, Subtype.ext (funext fun x => (hc x).symm)⟩
    rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_fin]
  · rw [Nat.card_congr (Equiv.ofBijective _ middles_bijective), Nat.card_eq_fintype_card]
    simp
  · obtain ⟨f, hf⟩ := middles_bijective.2 v
    refine ⟨f.1, ⟨f.2, congrFun hf⟩, fun g hg => ?_⟩
    obtain ⟨g1, g2⟩ := hg
    have : (⟨g, g1⟩ : {f // ConstantNear threeIntervals f}) = f :=
      middles_bijective.1 ((funext g2).trans hf.symm)
    exact congrArg Subtype.val this

end Arche.Drills.Items.NearEachPoint
