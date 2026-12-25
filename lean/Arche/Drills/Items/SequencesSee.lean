import Arche.Developments.SequencesSee.Claim3
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Bases

set_option autoImplicit false

open Set Topology TopologicalSpace

namespace Arche.Drills.Items.SequencesSee

/-!
Certificates for the drills of
`library/drills/dev.top.filters.first-countable.a-lamp-for-every-number.yaml`.

A picture is a function to `Bool`, with `true` for a lamp that is on, and `picture P` is the picture
in which exactly the lamps with the property `P` are on. Convergence (`ConvergesTo`: each open set
around the limit contains all terms from some number on), countable local bases
(`HasCountableLocalBase`, `IsFirstCountable`) and the space of the real numbers in which a set is
open if it is empty or misses only countably many numbers (`cocountable`) are defined in the
lessons. The certificates of the claims of the same reading supply most of the proofs.
-/

open Arche.Developments.SequencesSee
open Arche.Developments.SequencesSee.Claim1 (picture picture_true picture_false isOpen_iff
  converges_iff)
open Arche.Lessons.First.W4Topology.Products (ConvergesTo)
open Arche.Lessons.First.W4Topology.SequencesSuffice
open Arche.Lessons.First.W4Topology.CountableComplements

universe u v

/-! ### What the inspector sees -/

/-- Every open set around the picture "all lamps on" contains a picture from `B`. -/
def TouchesAllOn (B : Set (ℝ → Bool)) : Prop :=
  ∀ U : Set (ℝ → Bool), IsOpen U → (fun _ => true) ∈ U → ∃ y ∈ U, y ∈ B

/-- It says that for any finitely many lamps there is a picture in `B` in which they are on. -/
theorem touches_iff (B : Set (ℝ → Bool)) :
    TouchesAllOn B ↔ ∀ s : Finset ℝ, ∃ y ∈ B, ∀ t ∈ s, y t = true := by
  constructor
  · intro h s
    obtain ⟨y, hy, hB⟩ := h _ (Claim1.isOpen_agree (fun _ => true) s) fun _ _ => rfl
    exact ⟨y, hB, hy⟩
  · intro h U hU h1
    obtain ⟨s, hs⟩ := (isOpen_iff U).1 hU _ h1
    obtain ⟨y, hB, hy⟩ := h s
    exact ⟨y, hs y hy, hB⟩

/-- The drill `touch-all-on`. The open sets are those of the question. Every open set around "all
lamps on" contains a picture with only finitely many lamps on, a picture in which exactly the lamps
`t < r` are on for some `r`, and a picture with uncountably many lamps off. It need not contain a
picture with at most ten lamps on, or one in which the lamp 0 is off. -/
theorem touch_all_on :
    (∀ U : Set (ℝ → Bool), IsOpen U ↔
      ∀ x ∈ U, ∃ s : Finset ℝ, ∀ y : ℝ → Bool, (∀ t ∈ s, y t = x t) → y ∈ U) ∧
    TouchesAllOn {x | {t | x t = true}.Finite} ∧
    ¬ TouchesAllOn {x | {t | x t = true}.Finite ∧ {t | x t = true}.ncard ≤ 10} ∧
    TouchesAllOn {x | ∃ r : ℝ, ∀ t, x t = true ↔ t < r} ∧
    ¬ TouchesAllOn {x | x 0 = false} ∧
    TouchesAllOn {x | ¬ {t | x t = false}.Countable} := by
  have on (s : Finset ℝ) : {t | picture (fun t => t ∈ s) t = true} = s := by
    ext t
    exact picture_true
  refine ⟨isOpen_iff, (touches_iff _).2 fun s => ?_, fun h => ?_, (touches_iff _).2 fun s => ?_,
    fun h => ?_, (touches_iff _).2 fun s => ?_⟩
  · refine ⟨picture fun t => t ∈ s, ?_, fun t ht => picture_true.2 ht⟩
    rw [mem_ofPred_eq, on]
    exact s.finite_toSet
  · -- look at eleven lamps
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ℝ 11
    obtain ⟨y, ⟨hf, hy⟩, hon⟩ := (touches_iff _).1 h s
    have := ncard_le_ncard (s := (s : Set ℝ)) (fun t ht => hon t ht) hf
    rw [ncard_coe_finset, hs] at this
    omega
  · obtain ⟨M, hM⟩ := s.finite_toSet.bddAbove
    exact ⟨picture fun t => t < M + 1, ⟨M + 1, fun t => picture_true⟩,
      fun t ht => picture_true.2 ((hM ht).trans_lt (lt_add_one M))⟩
  · obtain ⟨y, hy, hon⟩ := (touches_iff _).1 h {0}
    have h0 : y 0 = false := hy
    rw [hon 0 (Finset.mem_singleton_self 0)] at h0
    exact Bool.false_ne_true h0.symm
  · refine ⟨picture fun t => t ∈ s, fun hc => ?_, fun t ht => picture_true.2 ht⟩
    refine real_uncountable ((hc.union s.countable_toSet).mono fun t _ => ?_)
    by_cases ht : t ∈ s
    · exact .inr ht
    · exact .inl (picture_false.2 ht)

/-- A sequence of pictures in which one lamp is on in every picture with an even number and off in
every picture with an odd number does not converge. The number of the term `a n` is `n + 1`. -/
theorem no_limit {a : ℕ → ℝ → Bool} {t : ℝ} (h1 : ∀ n, Even (n + 1) → a n t = true)
    (h0 : ∀ n, ¬ Even (n + 1) → a n t = false) : ¬ ∃ x, ConvergesTo a x := by
  rintro ⟨x, hx⟩
  obtain ⟨N, hN⟩ := (converges_iff a x).1 hx t
  have e1 := hN (2 * N + 1) (by omega)
  have e0 := hN (2 * N) (by omega)
  rw [h1 _ ⟨N + 1, by omega⟩] at e1
  rw [h0 _ (by rw [Nat.not_even_iff_odd]; exact ⟨N, rfl⟩), ← e1] at e0
  exact Bool.false_ne_true e0

/-- The drill `which-sequences-converge`. The term with the index `n` is the picture with the number
`n + 1`, so that the numbers are 1, 2, 3, .... The first sequence converges to "all on", the second
to the picture in which the lamps `t ≤ 0` are on, the third to "all off". The last two do not
converge. The words "between 0 and 1" and "between 1 and 2" may include or exclude the ends. -/
theorem which_sequences_converge :
    -- the criterion of the question
    (∀ (a : ℕ → ℝ → Bool) (x : ℝ → Bool),
      ConvergesTo a x ↔ ∀ t, ∃ N, ∀ n ≥ N, a n t = x t) ∧
    ConvergesTo (fun n : ℕ => picture fun t : ℝ => |t| ≤ ((n + 1 : ℕ) : ℝ)) (fun _ => true) ∧
    ConvergesTo (fun n : ℕ => picture fun t : ℝ => t < 1 / ((n + 1 : ℕ) : ℝ))
      (picture fun t => t ≤ 0) ∧
    ConvergesTo (fun n : ℕ => picture fun t : ℝ => t = ((n + 1 : ℕ) : ℝ)) (fun _ => false) ∧
    (¬ ∃ x, ConvergesTo (fun n : ℕ => picture fun _ : ℝ => Even (n + 1)) x) ∧
    ∀ I J : Set ℝ, Ioo 0 1 ⊆ I → I ⊆ Icc 0 1 → Ioo 1 2 ⊆ J → J ⊆ Icc 1 2 →
      ¬ ∃ x, ConvergesTo (fun n : ℕ => picture fun t : ℝ =>
        (Even (n + 1) ∧ t ∈ I) ∨ (¬ Even (n + 1) ∧ t ∈ J)) x := by
  refine ⟨converges_iff, (converges_iff _ _).2 fun t => ?_, (converges_iff _ _).2 fun t => ?_,
    (converges_iff _ _).2 fun t => ?_, ?_, fun I J hI _ _ hJ => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge |t|
    refine ⟨N, fun n hn => picture_true.2 (hN.trans ?_)⟩
    exact_mod_cast hn.le.trans (Nat.le_succ n)
  · by_cases ht : t ≤ 0
    · refine ⟨0, fun n _ => (picture_true.2 ?_).trans (picture_true.2 ht).symm⟩
      exact ht.trans_lt (one_div_pos.2 (Nat.cast_pos.2 n.succ_pos))
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (not_le.1 ht)
      refine ⟨N, fun n hn => (picture_false.2 ?_).trans (picture_false.2 ht).symm⟩
      refine not_lt.2 (le_trans ?_ hN.le)
      rw [Nat.cast_add_one]
      exact Nat.one_div_le_one_div hn
  · obtain ⟨N, hN⟩ := exists_nat_ge t
    refine ⟨N, fun n hn => picture_false.2 fun h => ?_⟩
    have : (n + 1 : ℕ) ≤ N := by exact_mod_cast h ▸ hN
    omega
  · exact no_limit (t := 0) (fun n h => picture_true.2 h) fun n h => picture_false.2 h
  · refine no_limit (t := 1 / 2) (fun n h => picture_true.2 (.inl ⟨h, hI ⟨?_, ?_⟩⟩))
      fun n h => picture_false.2 ?_
    · norm_num
    · norm_num
    · rintro (h' | h')
      · exact h h'.1
      · have := (hJ h'.2).1
        norm_num at this

/-! ### Is there a list? -/

/-- In a space with a distance the balls with the radii 1, 1/2, 1/3, ... form a local base. -/
theorem balls {X : Type u} [PseudoMetricSpace X] (x : X) :
    IsLocalBase inferInstance x (range fun n : ℕ => Metric.ball x (1 / ((n : ℝ) + 1))) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact ⟨Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
  · intro U hU hx
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    exact ⟨_, ⟨n, rfl⟩, (Metric.ball_subset_ball hn.le).trans hs⟩

theorem metric_first {X : Type u} [PseudoMetricSpace X] :
    IsFirstCountable (inferInstance : TopologicalSpace X) :=
  fun x => ⟨_, countable_range _, balls x⟩

/-- If every set is open, the one set `{x}` is a local base at `x`. -/
theorem single {X : Type u} [t : TopologicalSpace X] (h : ∀ U : Set X, IsOpen U) (x : X) :
    IsLocalBase t x {{x}} := by
  constructor
  · rintro _ rfl
    exact ⟨h _, rfl⟩
  · exact fun U _ hx => ⟨_, rfl, singleton_subset_iff.2 hx⟩

/-- Countably many open sets around `x` in the space of countable complements: their common part
misses only countably many numbers, and without one point `y ≠ x` of it the line is an open set
around `x` that contains none of the given sets. -/
theorem cocountable_leaves_out {x : ℝ} {𝓑 : Set (Set ℝ)} (hc : 𝓑.Countable)
    (h : ∀ B ∈ 𝓑, IsOpen[cocountable] B ∧ x ∈ B) :
    (⋂₀ 𝓑)ᶜ.Countable ∧ ∃ y ∈ ⋂₀ 𝓑, y ≠ x ∧
      ∀ y ∈ ⋂₀ 𝓑, y ≠ x → IsOpen[cocountable] {y}ᶜ ∧ x ∈ ({y}ᶜ : Set ℝ) ∧ ∀ B ∈ 𝓑, ¬ B ⊆ {y}ᶜ := by
  have hx : x ∈ ⋂₀ 𝓑 := fun B hB => (h B hB).2
  have hcount := countable_compl (countable_family hc h).1 hx
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ ⋂₀ 𝓑, y ≠ x := by
    by_contra! hno
    exact not_countable_compl_singleton x (hcount.mono (compl_subset_compl.2 fun y hy => hno y hy))
  refine ⟨hcount, y, hy, hyx, fun y hy hyx => ⟨.inr ?_, hyx.symm, fun B hB hsub => ?_⟩⟩
  · rw [compl_compl]
    exact countable_singleton y
  · exact hsub (hy B hB) rfl

/-- The drill `which-have-lists`. In the plane, in the pictures of lamps for 1, 2, 3, ... and in the
real numbers with every set open each point has a countable local base, the one that the explanation
names. In the pictures with a lamp for every real number and in the real numbers with the sets that
are empty or have a countable complement no point has one. -/
theorem which_have_lists :
    -- the plane, with the discs of the radii 1, 1/2, 1/3, ...
    (IsFirstCountable (inferInstance : TopologicalSpace (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), IsLocalBase inferInstance x
        (range fun n : ℕ => Metric.ball x (1 / ((n : ℝ) + 1)))) ∧
    -- lamps for 1, 2, 3, ..., with the pictures that agree with `x` at the first lamps
    ((∀ U : Set (ℕ+ → Bool), IsOpen U ↔
        ∀ x ∈ U, ∃ s : Finset ℕ+, ∀ y : ℕ+ → Bool, (∀ t ∈ s, y t = x t) → y ∈ U) ∧
      IsFirstCountable (inferInstance : TopologicalSpace (ℕ+ → Bool)) ∧
      ∀ x : ℕ+ → Bool, IsLocalBase inferInstance x
        (range fun n : ℕ => {y | ∀ k : ℕ+, (k : ℕ) ≤ n + 1 → y k = x k})) ∧
    -- a lamp for every real number
    ((∀ U : Set (ℝ → Bool), IsOpen U ↔
        ∀ x ∈ U, ∃ s : Finset ℝ, ∀ y : ℝ → Bool, (∀ t ∈ s, y t = x t) → y ∈ U) ∧
      (∀ x : ℝ → Bool, ¬ HasCountableLocalBase inferInstance x) ∧
      ∀ (x : ℝ → Bool) (𝓑 : Set (Set (ℝ → Bool))), 𝓑.Countable → (∀ B ∈ 𝓑, IsOpen B ∧ x ∈ B) →
        ∃ t, IsOpen {y : ℝ → Bool | y t = x t} ∧ ∀ B ∈ 𝓑, ¬ B ⊆ {y | y t = x t}) ∧
    -- the real numbers, where every set is open
    (∀ t : TopologicalSpace ℝ, (∀ U : Set ℝ, IsOpen[t] U) →
      IsFirstCountable t ∧ ∀ x : ℝ, IsLocalBase t x {{x}}) ∧
    -- the real numbers, where a set is open if it is empty or misses only countably many numbers
    ((∀ U : Set ℝ, IsOpen[cocountable] U ↔ U = ∅ ∨ Uᶜ.Countable) ∧
      (∀ x : ℝ, ¬ HasCountableLocalBase cocountable x) ∧
      ∀ (x : ℝ) (𝓑 : Set (Set ℝ)), 𝓑.Countable → (∀ B ∈ 𝓑, IsOpen[cocountable] B ∧ x ∈ B) →
        (⋂₀ 𝓑)ᶜ.Countable ∧ ∃ y ∈ ⋂₀ 𝓑, y ≠ x ∧ ∀ y ∈ ⋂₀ 𝓑, y ≠ x →
          IsOpen[cocountable] {y}ᶜ ∧ x ∈ ({y}ᶜ : Set ℝ) ∧ ∀ B ∈ 𝓑, ¬ B ⊆ {y}ᶜ) :=
  ⟨⟨metric_first, balls⟩,
    ⟨isOpen_iff, fun x => ⟨_, countable_range _, Claim2.agree_localBase x⟩, Claim2.agree_localBase⟩,
    ⟨isOpen_iff, Claim3.no_local_base, fun x _ hc h => Claim3.free_lamp x hc h⟩,
    fun t h => ⟨fun x => ⟨_, countable_singleton _, @single ℝ t h x⟩, @single ℝ t h⟩,
    ⟨Arche.Lessons.First.W4Topology.CountableComplements.isOpen_iff, no_countable_local_base,
      fun _ _ hc h => cocountable_leaves_out hc h⟩⟩

/-! ### Can one trust the sequences? -/

/-- `f` passes the test: `f (x_n) → f x` whenever `x_n → x`. -/
def PassesTest {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    Prop :=
  ∀ (a : ℕ → X) (x : X), ConvergesTo a x → ConvergesTo (fun n => f (a n)) (f x)

/-- Each sequence has at most one limit. -/
def UniqueLimits (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (a : ℕ → X) (x y : X), ConvergesTo a x → ConvergesTo a y → x = y

theorem of_first {X : Type u} {Y : Type v} [t : TopologicalSpace X] [TopologicalSpace Y]
    (h : IsFirstCountable t) (f : X → Y) (hf : PassesTest f) : Continuous f :=
  ((false_sequences_suffice.{u, v}.2.2.2.2.2.2 X Y f).1 h) hf

/-- A countable base contains a countable local base at each point. -/
theorem base_first {X : Type u} [t : TopologicalSpace X] {𝓑 : Set (Set X)} (hc : 𝓑.Countable)
    (hB : IsTopologicalBasis 𝓑) (x : X) :
    {B ∈ 𝓑 | x ∈ B}.Countable ∧ IsLocalBase t x {B ∈ 𝓑 | x ∈ B} := by
  refine ⟨hc.mono fun B h => h.1, fun B h => ⟨hB.isOpen h.1, h.2⟩, fun U hU hx => ?_⟩
  obtain ⟨B, h, hxB, hs⟩ := hB.exists_subset_of_mem_open hx hU
  exact ⟨B, ⟨h, hxB⟩, hs⟩

/-- Every function from the space of countable complements passes the test. -/
theorem cocountable_passes {Y : Type v} [TopologicalSpace Y] (f : ℝ → Y) :
    @PassesTest ℝ Y cocountable _ f := by
  intro a x h
  obtain ⟨N, hN⟩ := (converges_cocountable a x).1 h
  exact converges_of_eq _ ⟨N, fun n hn => congrArg f (hN n hn)⟩

/-- In the space of countable complements each sequence has at most one limit. -/
theorem cocountable_unique : @UniqueLimits ℝ cocountable := by
  intro a x y hx hy
  obtain ⟨N, hN⟩ := (converges_cocountable a x).1 hx
  obtain ⟨M, hM⟩ := (converges_cocountable a y).1 hy
  exact (hN (max N M) (le_max_left _ _)).symm.trans (hM (max N M) (le_max_right _ _))

/-- Only constant functions from the space of countable complements to the line are continuous. -/
theorem cocountable_constant (f : ℝ → ℝ) :
    Continuous[cocountable, inferInstance] f ↔ ∃ c, ∀ x, f x = c := by
  constructor
  · intro hf
    refine ⟨f 0, fun x => by_contra fun hne => ?_⟩
    obtain ⟨U, V, hU, hV, hxU, hV0, hd⟩ := t2_separation hne
    have h1 := countable_compl (@Continuous.isOpen_preimage _ _ cocountable _ _ hf U hU) hxU
    have h2 := countable_compl (@Continuous.isOpen_preimage _ _ cocountable _ _ hf V hV) hV0
    refine real_uncountable ((h1.union h2).mono fun t _ => ?_)
    by_cases ht : f t ∈ U
    · exact .inr fun h => disjoint_left.1 hd ht h
    · exact .inl ht
  · rintro ⟨c, hc⟩
    obtain rfl : f = fun _ => c := funext hc
    exact @continuous_const _ _ cocountable _ c

/-- The drill `when-sequences-decide`. A function that passes the test is continuous if the source
has a distance, if it has a countable base, and if all its sets are open, for every target. It need
not be continuous if only the target has a distance, or if the target is the line and each sequence
of the source has at most one limit. The example for both is the space of the real numbers in which
a set is open if it is empty or misses only countably many numbers. -/
theorem when_sequences_decide :
    -- the source has a distance
    (∀ (X : Type u) (Y : Type v) [MetricSpace X] [TopologicalSpace Y] (f : X → Y),
      PassesTest f → Continuous f) ∧
    -- the target has a distance
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [MetricSpace Y] (f : X → Y),
      PassesTest f → Continuous f) ∧
    -- the source has a countable base
    (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      (∃ 𝓑 : Set (Set X), 𝓑.Countable ∧ IsTopologicalBasis 𝓑) → PassesTest f → Continuous f) ∧
    -- every set of the source is open: then every function is continuous
    (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      (∀ U : Set X, IsOpen U) → Continuous f) ∧
    -- limits in the source are unique, and the target is the line
    (¬ ∀ (X : Type) [TopologicalSpace X] (f : X → ℝ),
      UniqueLimits X → PassesTest f → Continuous f) ∧
    -- the reasons: countable local bases
    (∀ (X : Type u) [MetricSpace X] (x : X), IsLocalBase inferInstance x
      (range fun n : ℕ => Metric.ball x (1 / ((n : ℝ) + 1)))) ∧
    (∀ (X : Type u) [t : TopologicalSpace X] (𝓑 : Set (Set X)), 𝓑.Countable →
      IsTopologicalBasis 𝓑 → ∀ x, {B ∈ 𝓑 | x ∈ B}.Countable ∧ IsLocalBase t x {B ∈ 𝓑 | x ∈ B}) ∧
    -- the example
    (∀ U : Set ℝ, IsOpen[cocountable] U ↔ U = ∅ ∨ Uᶜ.Countable) ∧
    (∀ (a : ℕ → ℝ) (x : ℝ), @ConvergesTo ℝ cocountable a x ↔ ∃ N, ∀ n ≥ N, a n = x) ∧
    @UniqueLimits ℝ cocountable ∧
    (∀ f : ℝ → ℝ, @PassesTest ℝ ℝ cocountable inferInstance f) ∧
    ∀ f : ℝ → ℝ, Continuous[cocountable, inferInstance] f ↔ ∃ c, ∀ x, f x = c := by
  have hid : ¬ Continuous[cocountable, inferInstance] (id : ℝ → ℝ) := fun h => by
    obtain ⟨c, hc⟩ := (cocountable_constant id).1 h
    exact zero_ne_one ((hc 0).trans (hc 1).symm)
  refine ⟨fun X Y _ _ f => of_first metric_first f, fun h => ?_, fun X Y _ _ f ⟨𝓑, hc, hB⟩ =>
    of_first (fun x => ⟨_, base_first hc hB x⟩) f, fun X Y _ _ f h => ⟨fun U _ => h _⟩,
    fun h => ?_, fun X _ => balls, fun X _ 𝓑 hc hB => base_first hc hB,
    Arche.Lessons.First.W4Topology.CountableComplements.isOpen_iff, converges_cocountable,
    cocountable_unique, cocountable_passes, cocountable_constant⟩
  · exact hid (@h ℝ ℝ cocountable _ id (cocountable_passes id))
  · exact hid (@h ℝ cocountable id cocountable_unique (cocountable_passes id))

end Arche.Drills.Items.SequencesSee
