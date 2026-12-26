import Arche.Lessons.Next.N4Functions.CountableDistance
import Mathlib.Topology.Metrizable.Urysohn

/-! A countable product of compact metric spaces and a Hausdorff image of a compact metric space
have a distance. An uncountable set with one point at infinity has none. -/

open Set Topology TopologicalSpace

namespace Arche.Lessons.Next.N4Functions.DistanceOrNot

open CountableDistance

universe u v

/-- Countably many functions, with any countable set of names, may be written as a list. -/
theorem from_family {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type v}
    [Countable ι] (f : ι → C(X, unitInterval)) (sep : TellsApart f) : FromDistance X := by
  refine (countable_distance X).1.mpr ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => ContinuousMap.const X 0, fun x y ne => (hι.elim (sep x y ne).choose)⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat ι
  refine ⟨fun n => f (s n), fun x y ne => ?_⟩
  obtain ⟨i, hi⟩ := sep x y ne
  obtain ⟨n, rfl⟩ := hs i
  exact ⟨n, hi⟩

/-- Step 1. Part (a): apply to each coordinate the functions of the factor. -/
theorem product {ι : Type v} [Countable ι] (X : ι → Type u) [∀ k, MetricSpace (X k)]
    [∀ k, CompactSpace (X k)] : FromDistance (∀ k, X k) := by
  have list (k : ι) : ∃ f : ℕ → C(X k, unitInterval), ∀ x y, x ≠ y → ∃ n, f n x ≠ f n y :=
    (countable_distance (X k)).1.mp ⟨inferInstance, rfl⟩
  choose f sep using list
  refine from_family (fun p : ι × ℕ => (f p.1 p.2).comp ⟨fun x => x p.1, continuous_apply p.1⟩)
    fun x y ne => ?_
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
  obtain ⟨n, hn⟩ := sep k _ _ hk
  exact ⟨(k, n), hn⟩

/-- The set `D ∪ {∞}`; the point `∞` is `none`. -/
def Far (D : Type u) : Type u := Option D

/-- The point `∞`. -/
def far {D : Type u} : Far D := (none : Option D)

/-- A set is open if it does not contain `∞` or if its complement is finite. -/
instance (D : Type u) : TopologicalSpace (Far D) where
  IsOpen U := far ∉ U ∨ Uᶜ.Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter U V hU hV := by
    rcases hU with hU | hU
    · exact Or.inl fun h => hU h.1
    rcases hV with hV | hV
    · exact Or.inl fun h => hV h.2
    · exact Or.inr (by rw [compl_inter]; exact hU.union hV)
  isOpen_sUnion S hS := by
    by_cases h : far ∈ ⋃₀ S
    · obtain ⟨U, hU, hf⟩ := h
      exact Or.inr (((hS U hU).resolve_left (not_not.mpr hf)).subset
        (compl_subset_compl.mpr (subset_sUnion_of_mem hU)))
    · exact Or.inl h

theorem far_isOpen {D : Type u} {U : Set (Far D)} : IsOpen U ↔ far ∉ U ∨ Uᶜ.Finite := Iff.rfl

/-- Step 2. The space is compact: an open set that contains `∞` leaves only finitely many points. -/
theorem far_compact (D : Type u) : CompactSpace (Far D) := by
  classical
  refine ⟨isCompact_of_finite_subcover fun {ι} U hU cover => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cover (mem_univ far))
  have fin : (U i)ᶜ.Finite := (far_isOpen.mp (hU i)).resolve_left (not_not.mpr hi)
  choose c hc using fun x : Far D => mem_iUnion.mp (cover (mem_univ x))
  refine ⟨insert i (fin.toFinset.image c), fun x _ => ?_⟩
  by_cases hx : x ∈ U i
  · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hx⟩
  · exact mem_iUnion₂.mpr ⟨c x, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem c (fin.mem_toFinset.mpr hx)), hc x⟩

/-- Step 2. The space is a Hausdorff space: for `x ∈ D` the sets `{x}` and `X \ {x}` are open. -/
theorem far_hausdorff (D : Type u) : T2Space (Far D) := by
  have one {x : Far D} (hx : x ≠ far) : IsOpen {x} ∧ IsOpen ({x}ᶜ : Set (Far D)) :=
    ⟨far_isOpen.mpr (Or.inl fun h => hx (mem_singleton_iff.mp h).symm),
      far_isOpen.mpr (Or.inr (by rw [compl_compl]; exact finite_singleton x))⟩
  refine ⟨fun x y ne => ?_⟩
  by_cases hx : x = far
  · have hy : y ≠ far := fun h => ne (hx.trans h.symm)
    exact ⟨{y}ᶜ, {y}, (one hy).2, (one hy).1, ne, rfl, disjoint_compl_left⟩
  · exact ⟨{x}, {x}ᶜ, (one hx).1, (one hx).2, rfl, ne.symm, disjoint_compl_right⟩

/-- Step 2. A continuous function has the value `f(∞)` at all but countably many points. -/
theorem far_values {D : Type u} (f : C(Far D, unitInterval)) :
    {x | f x ≠ f far}.Countable := by
  have fin (n : ℕ) : {x | |(f x : ℝ) - f far| < 1 / ((n : ℝ) + 1)}ᶜ.Finite := by
    have op : IsOpen {x | |(f x : ℝ) - f far| < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt ((continuous_subtypeVal.comp f.continuous).sub continuous_const).abs
        continuous_const
    refine (far_isOpen.mp op).resolve_left (not_not.mpr ?_)
    change |(f far : ℝ) - f far| < 1 / ((n : ℝ) + 1)
    rw [sub_self, abs_zero]
    exact Nat.one_div_pos_of_nat
  refine (countable_iUnion fun n => (fin n).countable).mono fun x hx => ?_
  have pos : 0 < |(f x : ℝ) - f far| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h => hx (Subtype.ext h))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt pos
  exact mem_iUnion.mpr ⟨n, fun h => lt_asymm hn h⟩

/-- Step 2. Part (b): countably many functions leave some `x ∈ D` that is not told apart from `∞`. -/
theorem far_no_distance (D : Type u) [Uncountable D] : ¬FromDistance (Far D) := by
  have := far_compact D
  have := far_hausdorff D
  intro h
  obtain ⟨f, sep⟩ := (countable_distance (Far D)).1.mp h
  have small : (⋃ n, {x | f n x ≠ f n far}).Countable := countable_iUnion fun n => far_values (f n)
  have back : {a : D | (some a : Option D) ∈ ⋃ n, {x : Far D | f n x ≠ f n far}}.Countable :=
    small.preimage (Option.some_injective D)
  obtain ⟨a, ha⟩ : ∃ a : D, (some a : Option D) ∉ ⋃ n, {x : Far D | f n x ≠ f n far} := by
    by_contra! all
    exact not_countable_univ (back.mono fun a _ => all a)
  obtain ⟨n, hn⟩ := sep (some a : Option D) far (Option.some_ne_none a)
  exact ha (mem_iUnion.mpr ⟨n, hn⟩)

section image

variable {X : Type u} [MetricSpace X] [CompactSpace X]

/-- Step 3. For each `n` finitely many balls of radius `1/n` cover `X`. All of them together are a
countable base. -/
theorem countable_base (X : Type u) [MetricSpace X] [CompactSpace X] :
    ∃ b : Set (Set X), b.Countable ∧ (∀ B ∈ b, IsOpen B) ∧
      ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ B ∈ b, x ∈ B ∧ B ⊆ U := by
  have net (n : ℕ) : ∃ T : Finset X, ∀ x, ∃ c ∈ T, x ∈ Metric.ball c (1 / ((n : ℝ) + 1)) := by
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
      (fun c : X => Metric.ball c (1 / ((n : ℝ) + 1))) (fun _ => Metric.isOpen_ball)
      fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self Nat.one_div_pos_of_nat⟩
    exact ⟨T, fun x => by simpa using hT (mem_univ x)⟩
  choose T hT using net
  refine ⟨⋃ n : ℕ, (fun c => Metric.ball c (1 / ((n : ℝ) + 1))) '' (T n : Set X),
    countable_iUnion fun n => (T n).countable_toSet.image _, fun B hB => ?_, fun U hU x hx => ?_⟩
  · obtain ⟨n, c, _, rfl⟩ := mem_iUnion.mp hB
    exact Metric.isOpen_ball
  · obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
    obtain ⟨c, hc, hxc⟩ := hT n x
    refine ⟨_, mem_iUnion.mpr ⟨n, c, hc, rfl⟩, hxc, fun y hy => sub ?_⟩
    rw [Metric.mem_ball] at hxc hy ⊢
    have := dist_triangle_right y x c
    linarith

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

/-- Step 3. The set `W_B = Y \ p(X \ B)`. -/
def W (p : X → Y) (B : Set X) : Set Y := (p '' Bᶜ)ᶜ

omit [T2Space Y] [MetricSpace X] [CompactSpace X] [TopologicalSpace Y] in
/-- Step 3. If `p` is onto, `W_B ⊆ p(B)`. -/
theorem W_subset {p : X → Y} (onto : Function.Surjective p) (B : Set X) : W p B ⊆ p '' B := by
  intro y hy
  obtain ⟨x, rfl⟩ := onto y
  by_contra h
  exact hy ⟨x, fun hx => h ⟨x, hx, rfl⟩, rfl⟩

/-- Step 3. The set `X \ B` is compact, so its image is closed, and `W_B` is open. -/
theorem W_open {p : X → Y} (hp : Continuous p) {B : Set X} (hB : IsOpen B) : IsOpen (W p B) :=
  (hB.isClosed_compl.isCompact.image hp).isClosed.isOpen_compl

/-- Step 3. The sets `W_B`, for all unions `B` of finitely many sets of a countable base of `X`,
are a countable base of `Y`. -/
theorem image_base {p : X → Y} (hp : Continuous p) (onto : Function.Surjective p) :
    SecondCountableTopology Y := by
  obtain ⟨b, hb, bo, base⟩ := countable_base X
  let F : Set (Set (Set X)) := {S | S.Finite ∧ S ⊆ b}
  have hF : F.Countable := countable_ofPred_finite_subset hb
  refine TopologicalSpace.IsTopologicalBasis.secondCountableTopology
    (b := (fun S => W p (⋃₀ S)) '' F) ?_ (hF.image _)
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun y V hy hV => ?_
  · rintro _ ⟨S, hS, rfl⟩
    exact W_open hp (isOpen_sUnion fun B hB => bo B (hS.2 hB))
  have fibre : IsCompact (p ⁻¹' {y}) := (isClosed_singleton.preimage hp).isCompact
  have inside : p ⁻¹' {y} ⊆ p ⁻¹' V := preimage_mono (singleton_subset_iff.mpr hy)
  obtain ⟨S, hS, fin, cover⟩ := fibre.elim_finite_subcover_image
    (b := {B | B ∈ b ∧ B ⊆ p ⁻¹' V}) (c := id) (fun B hB => bo B hB.1) fun x hx => by
      obtain ⟨B, hB, xB, sub⟩ := base _ (hV.preimage hp) x (inside hx)
      exact mem_iUnion₂.mpr ⟨B, ⟨hB, sub⟩, xB⟩
  refine ⟨_, ⟨S, ⟨fin, fun B hB => (hS hB).1⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨B, hB, xB⟩ := mem_iUnion₂.mp (cover (rfl : x ∈ p ⁻¹' {p x}))
    exact hx ⟨B, hB, xB⟩
  · refine (W_subset onto _).trans ?_
    rintro _ ⟨x, ⟨B, hB, xB⟩, rfl⟩
    exact (hS hB).2 xB

/-- Step 3. Part (c): `Y` is compact, hence regular, and Urysohn's metrisation theorem applies. -/
theorem image {p : X → Y} (hp : Continuous p) (onto : Function.Surjective p) :
    FromDistance Y := by
  have : CompactSpace Y := ⟨by rw [← onto.range_eq]; exact isCompact_range hp⟩
  have : SecondCountableTopology Y := image_base hp onto
  have : MetrizableSpace Y := metrizableSpace_of_t3_secondCountable Y
  exact ⟨metrizableSpaceMetric Y, rfl⟩

end image

/-- Certifies `x.top.functions.distance-or-not.solution`. (a) The product of countably many compact
metric spaces has a distance that gives its topology. (b) The space `D ∪ {∞}` with `D` uncountable
has none. (c) A Hausdorff space that is the image of a compact metric space under a continuous map
has one. -/
theorem distance_or_not :
    (∀ (ι : Type v) [Countable ι] (X : ι → Type u) [∀ k, MetricSpace (X k)]
      [∀ k, CompactSpace (X k)], FromDistance (∀ k, X k)) ∧
    (∀ (D : Type u) [Uncountable D],
      (∀ U : Set (Far D), IsOpen U ↔ far ∉ U ∨ Uᶜ.Finite) ∧ ¬FromDistance (Far D)) ∧
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (Y : Type v) [TopologicalSpace Y] [T2Space Y]
      (p : X → Y), Continuous p → Function.Surjective p → FromDistance Y :=
  ⟨fun _ _ X _ _ => product X, fun D _ => ⟨fun _ => far_isOpen, far_no_distance D⟩,
    fun _ _ _ _ _ _ _ hp onto => image hp onto⟩

end Arche.Lessons.Next.N4Functions.DistanceOrNot
