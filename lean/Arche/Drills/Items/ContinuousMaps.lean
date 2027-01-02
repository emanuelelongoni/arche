import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Metrizable.Basic

set_option autoImplicit false

open Topology Filter

namespace Arche.Drills.Items.ContinuousMaps

/-!
Certificates for the drills of `library/drills/top.limits.continuity.yaml`.

"Open" and "continuous" for spaces in general are Mathlib's `IsOpen` and `Continuous`. Where a drill
says itself which sets are open (`HasRoom` on the real line, `OpenStrings`, `OpenCofinite`), the
definition is written out as in the drill.
-/

/-! ### Does it leave room? -/

/-- With each number, `U` contains all numbers near it. -/
def HasRoom (U : Set ℝ) : Prop := ∀ x ∈ U, ∃ r > 0, ∀ y, |y - x| < r → y ∈ U

/-- This is the usual sense of "open" on the real line. -/
theorem hasRoom_iff (U : Set ℝ) : HasRoom U ↔ IsOpen U := by
  simp only [HasRoom, Metric.isOpen_iff, Set.subset_def, Metric.mem_ball, Real.dist_eq]

/-- As near to each fraction as one likes there is a number `q + √2 / n`, and it is not a
fraction. -/
theorem near_fraction (q : ℚ) (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ |(q + √2 / n : ℝ) - q| < r ∧ (q + √2 / n : ℝ) ∉ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (√2 / r)
  have h0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast h0
  refine ⟨n, hn0, ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_of_nonneg (by positivity), div_lt_iff₀ h0]
    rw [div_lt_iff₀ hr] at hn
    linarith
  · exact (irrational_sqrt_two.div_natCast hn0.ne').ratCast_add q

/-- The `x` with `x² < 2`, the `x` that are not whole numbers, and the empty set are open. The
fractions and the `x` with `0 ≤ x < 1` are not. The first set is the interval from `-√2` to `√2`.
Near every fraction there are numbers `q + √2 / n`, which are not fractions, and the point `0` has no
room on its left. -/
theorem open_on_the_line :
    (HasRoom {x | x ^ 2 < 2} ∧ ¬ HasRoom (Set.range ((↑) : ℚ → ℝ)) ∧
      HasRoom {x | ∀ n : ℤ, x ≠ n} ∧ HasRoom ∅ ∧ ¬ HasRoom {x | 0 ≤ x ∧ x < 1}) ∧
    ({x : ℝ | x ^ 2 < 2} = Set.Ioo (-√2) √2) ∧
    (∀ (q : ℚ) (r : ℝ), 0 < r → ∃ n : ℕ, 0 < n ∧ |(q + √2 / n : ℝ) - q| < r ∧
      (q + √2 / n : ℝ) ∉ Set.range ((↑) : ℚ → ℝ)) ∧
    (∀ r : ℝ, 0 < r → ∃ y, -r < y ∧ y < 0 ∧ y ∉ {x : ℝ | 0 ≤ x ∧ x < 1}) := by
  have left : ∀ r : ℝ, 0 < r → ∃ y, -r < y ∧ y < 0 ∧ y ∉ {x : ℝ | 0 ≤ x ∧ x < 1} :=
    fun r hr => ⟨-r / 2, by linarith, by linarith, fun h => by linarith [h.1]⟩
  refine ⟨⟨?_, ?_, ?_, fun x hx => hx.elim, ?_⟩, ?_, near_fraction, left⟩
  · exact (hasRoom_iff _).2 (isOpen_lt (by fun_prop) continuous_const)
  · intro h
    obtain ⟨r, hr, hs⟩ := h _ ⟨0, rfl⟩
    obtain ⟨n, -, h1, h2⟩ := near_fraction 0 r hr
    exact h2 (hs _ h1)
  · have e : {x : ℝ | ∀ n : ℤ, x ≠ n} = (Set.range ((↑) : ℤ → ℝ))ᶜ := by
      ext x
      simp [eq_comm]
    rw [e]
    exact (hasRoom_iff _).2 Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl
  · intro h
    obtain ⟨r, hr, hs⟩ := h 0 ⟨le_rfl, one_pos⟩
    obtain ⟨y, h1, h2, h3⟩ := left r hr
    exact h3 (hs y (by rw [sub_zero, abs_of_neg h2]; linarith))
  · ext x
    exact Real.sq_lt

/-- A set of endless strings of `0` (`false`) and `1` (`true`) is open if for each string in it some
finite beginning already guarantees that one is in the set. -/
def OpenStrings (S : Set (ℕ → Bool)) : Prop :=
  ∀ s ∈ S, ∃ n, ∀ t : ℕ → Bool, (∀ i < n, t i = s i) → t ∈ S

/-- "Somewhere there is a `1`" and "the third sign is `1`" are open. "Nowhere is there a `1`" and
"there are infinitely many `1`" are not. No beginning of the string of zeros excludes a later `1`,
and no beginning of any string guarantees infinitely many `1`: the rest may be all `0`. -/
theorem strings :
    (OpenStrings {s | ∃ i, s i = true} ∧ ¬ OpenStrings {s | ¬ ∃ i, s i = true} ∧
      OpenStrings {s | s 2 = true} ∧ ¬ OpenStrings {s | {i | s i = true}.Infinite}) ∧
    (∀ n, ∃ t : ℕ → Bool, (∀ i < n, t i = false) ∧ ∃ i, t i = true) ∧
    (∀ (s : ℕ → Bool) (n : ℕ), ∃ t : ℕ → Bool, (∀ i < n, t i = s i) ∧ (∀ i ≥ n, t i = false) ∧
      ¬ {i | t i = true}.Infinite) := by
  have a : ∀ n, ∃ t : ℕ → Bool, (∀ i < n, t i = false) ∧ ∃ i, t i = true :=
    fun n => ⟨fun i => decide (i = n), fun i hi => by simp [hi.ne], n, by simp⟩
  have b : ∀ (s : ℕ → Bool) (n : ℕ), ∃ t : ℕ → Bool, (∀ i < n, t i = s i) ∧
      (∀ i ≥ n, t i = false) ∧ ¬ {i | t i = true}.Infinite := by
    intro s n
    refine ⟨fun i => if i < n then s i else false, fun i hi => by simp [hi],
      fun i hi => by simp [Nat.not_lt.2 hi], ?_⟩
    rw [Set.not_infinite]
    refine (Set.finite_lt_nat n).subset fun i hi => ?_
    by_contra h
    have h' : ¬ i < n := h
    simp [h'] at hi
  refine ⟨⟨?_, ?_, ?_, ?_⟩, a, b⟩
  · rintro s ⟨i, hi⟩
    exact ⟨i + 1, fun t ht => ⟨i, (ht i (Nat.lt_succ_self i)).trans hi⟩⟩
  · intro h
    obtain ⟨n, hn⟩ := h (fun _ => false) (by simp)
    obtain ⟨t, h1, h2⟩ := a n
    exact hn t h1 h2
  · intro s hs
    exact ⟨3, fun t ht => (ht 2 (by norm_num)).trans hs⟩
  · intro h
    obtain ⟨n, hn⟩ := h (fun _ => true) (by simpa using Set.infinite_univ)
    obtain ⟨t, h1, -, h3⟩ := b (fun _ => true) n
    exact h3 (hn t h1)

/-- The family of open sets of a topology on three points. -/
noncomputable def opens (T : TopologicalSpace (Fin 3)) : Finset (Finset (Fin 3)) :=
  open Classical in Finset.univ.filter fun s => IsOpen[T] (s : Set (Fin 3))

/-- The three rules for a family of subsets of three points, and `{1}` and `{2}` are in it. The points
`1, 2, 3` are written `0, 1, 2`. -/
def Allowed (F : Finset (Finset (Fin 3))) : Prop :=
  (∅ ∈ F ∧ Finset.univ ∈ F ∧ (∀ s ∈ F, ∀ t ∈ F, s ∪ t ∈ F) ∧ ∀ s ∈ F, ∀ t ∈ F, s ∩ t ∈ F) ∧
    {0} ∈ F ∧ {1} ∈ F

instance : DecidablePred Allowed := fun F => by unfold Allowed; infer_instance

/-- The five sets that are open in any case. -/
def five : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {0, 1}, Finset.univ}

theorem mem_opens (T : TopologicalSpace (Fin 3)) (s : Finset (Fin 3)) :
    s ∈ opens T ↔ IsOpen[T] (s : Set (Fin 3)) := by
  simp [opens]

theorem opens_injective : Function.Injective opens := by
  intro T T' h
  refine TopologicalSpace.ext_iff.2 fun s => ?_
  classical
  have := mem_opens T s.toFinset
  rw [h, mem_opens] at this
  simpa using this.symm

/-- The families that are allowed are exactly the families of open sets of the topologies in which
`{1}` and `{2}` are open. -/
theorem image_opens :
    opens '' {T | IsOpen[T] ({0} : Set (Fin 3)) ∧ IsOpen[T] ({1} : Set (Fin 3))} =
      {F | Allowed F} := by
  classical
  ext F
  constructor
  · rintro ⟨T, ⟨h0, h1⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [mem_opens]
    · simp [mem_opens]
    · intro s hs t ht
      rw [mem_opens] at *
      rw [Finset.coe_union]
      exact hs.union ht
    · intro s hs t ht
      rw [mem_opens] at *
      rw [Finset.coe_inter]
      exact hs.inter ht
    · simpa [mem_opens] using h0
    · simpa [mem_opens] using h1
  · rintro ⟨⟨he, hu, hU, hI⟩, h0, h1⟩
    let T : TopologicalSpace (Fin 3) :=
      { IsOpen := fun s => s.toFinset ∈ F
        isOpen_univ := by simpa using hu
        isOpen_inter := fun s t hs ht => by
          rw [Set.toFinset_inter]
          exact hI _ hs _ ht
        isOpen_sUnion := fun S hS => by
          induction S, S.toFinite using Set.Finite.induction_on with
          | empty => simpa using he
          | @insert a S _ _ ih =>
            have := hU _ (hS a (Set.mem_insert _ _)) _
              (ih fun t ht => hS t (Set.mem_insert_of_mem _ ht))
            rw [← Set.toFinset_union] at this
            simpa only [Set.sUnion_insert] using this }
    have key : ∀ s : Set (Fin 3), IsOpen[T] s ↔ s.toFinset ∈ F := fun s => Iff.rfl
    refine ⟨T, ⟨(key _).2 (by simpa using h0), (key _).2 (by simpa using h1)⟩, ?_⟩
    ext s
    rw [mem_opens, key]
    simp

set_option maxRecDepth 100000 in
theorem allowed_eq : Finset.univ.filter Allowed =
    {five, insert {0, 2} five, insert {1, 2} five, Finset.univ} := by
  decide +kernel

/-- There are exactly four topologies on `{1, 2, 3}` (here `0, 1, 2`) in which `{1}` and `{2}` are
open. Their families of open sets are: the five sets `∅, {1}, {2}, {1, 2}, {1, 2, 3}`; these and
`{1, 3}`; these and `{2, 3}`; all subsets. If `{1, 3}` and `{2, 3}` are both open, all subsets are. -/
theorem three_points :
    {T : TopologicalSpace (Fin 3) |
      IsOpen[T] ({0} : Set (Fin 3)) ∧ IsOpen[T] ({1} : Set (Fin 3))}.ncard = 4 ∧
    opens '' {T | IsOpen[T] ({0} : Set (Fin 3)) ∧ IsOpen[T] ({1} : Set (Fin 3))} =
      {five, insert {0, 2} five, insert {1, 2} five, Finset.univ} ∧
    (∀ T : TopologicalSpace (Fin 3), IsOpen[T] ({0} : Set (Fin 3)) → IsOpen[T] ({1} : Set (Fin 3)) →
      IsOpen[T] ({0, 2} : Set (Fin 3)) → IsOpen[T] ({1, 2} : Set (Fin 3)) →
      IsOpen[T] ({2} : Set (Fin 3)) ∧ ∀ s, IsOpen[T] s) := by
  have e : {F | Allowed F} = (({five, insert {0, 2} five, insert {1, 2} five, Finset.univ} :
      Finset (Finset (Finset (Fin 3)))) : Set (Finset (Finset (Fin 3)))) := by
    rw [← allowed_eq]
    ext F
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← Set.ncard_image_of_injective _ opens_injective, image_opens, e, Set.ncard_coe_finset]
    decide +kernel
  · rw [image_opens, e]
    simp
  · intro T h0 h1 h02 h12
    have h2 : IsOpen[T] ({2} : Set (Fin 3)) := by
      have := h02.inter h12
      have e2 : ({0, 2} ∩ {1, 2} : Set (Fin 3)) = {2} := by
        ext x
        fin_cases x <;> simp
      rwa [e2] at this
    refine ⟨h2, fun s => ?_⟩
    rw [← Set.biUnion_of_singleton s]
    refine isOpen_biUnion fun x _ => ?_
    fin_cases x
    exacts [h0, h1, h2]

/-! ### Pull it back -/

/-- A map that sends all points to one and the same point is continuous, for any topologies. The
inverse image of a set is everything if the set contains the one value, and empty if not. -/
theorem one_value {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (y : Y)
    (h : ∀ x, f x = y) :
    Continuous f ∧ ∀ V : Set Y, (y ∈ V → f ⁻¹' V = Set.univ) ∧ (y ∉ V → f ⁻¹' V = ∅) := by
  obtain rfl : f = fun _ => y := funext h
  refine ⟨continuous_const, fun V => ⟨fun hV => ?_, fun hV => ?_⟩⟩
  · ext; simp [hV]
  · ext; simp [hV]

/-- The condition of the drill: every map from `X` to every space is continuous. The spaces `Y` range
over the universe of `X`; `all_maps` says that they may also lie in any other. -/
def EveryMapContinuous.{u} (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] (f : X → Y), Continuous f

theorem isOpen_top_iff' {X : Type*} (s : Set X) : IsOpen[⊤] s ↔ s = ∅ ∨ s = Set.univ :=
  TopologicalSpace.isOpen_top_iff s

/-- The map from two points with only two open sets to the same points with all sets open, which sends
each point to itself, is not continuous. -/
theorem bool_id_not_continuous : ¬ Continuous[(⊤ : TopologicalSpace Bool), ⊥] (id : Bool → Bool) := by
  intro h
  have h1 : IsOpen[(⊤ : TopologicalSpace Bool)] ({true} : Set Bool) :=
    (@continuous_def _ _ ⊤ ⊥ _).1 h {true} trivial
  rcases (isOpen_top_iff' _).1 h1 with h2 | h2
  · exact (Set.singleton_nonempty _).ne_empty h2
  · have : false ∈ ({true} : Set Bool) := h2 ▸ Set.mem_univ _
    simp at this

/-- A map from the real line with a jump: `0` for negative numbers, `1` for the others. -/
noncomputable def jump (x : ℝ) : ℝ := if x < 0 then 0 else 1

theorem jump_not_continuous : ¬ Continuous jump := by
  intro h
  have h1 : IsOpen (jump ⁻¹' Set.Ioi (1 / 2)) := isOpen_Ioi.preimage h
  have e : jump ⁻¹' Set.Ioi (1 / 2) = Set.Ici 0 := by
    ext x
    by_cases hx : x < 0
    · have : ¬ (1 / 2 : ℝ) < 0 := by norm_num
      simp only [Set.mem_preimage, jump, hx, ite_true, Set.mem_Ioi, Set.mem_Ici, this, false_iff]
      exact not_le.2 hx
    · simp only [Set.mem_preimage, jump, hx, ite_false, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · intro _; exact not_lt.1 hx
      · intro _; norm_num
  rw [e] at h1
  obtain ⟨r, hr, hs⟩ := (hasRoom_iff _).2 h1 0 (Set.mem_Ici.2 le_rfl)
  have := Set.mem_Ici.1 (hs (-r / 2) (by rw [abs_lt]; constructor <;> linarith))
  linarith

/-- If every map from `X` is continuous, then so is the one to `X` with every subset open that sends each
point to itself. So every subset of `X` is open. -/
theorem disc (X : Type*) [tX : TopologicalSpace X] (h : EveryMapContinuous X) (s : Set X) :
    IsOpen s :=
  (@continuous_def _ _ tX ⊥ _).1 (@h X ⊥ id) s trivial

/-- Every map from `X` to every space is continuous exactly when every subset of `X` is open. The
other conditions do not do. "Only `∅` and `X` are open" is not sufficient and not necessary, but it
makes every map *into* `X` continuous. "`X` is finite" is not sufficient and not necessary. "The open
sets come from a distance" is necessary and not sufficient. The counterexamples are those of the
notes: two points with only two open sets, and the real line with a jump. -/
theorem all_maps :
    (∀ (X : Type*) [TopologicalSpace X], EveryMapContinuous X ↔ ∀ s : Set X, IsOpen s) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y], (∀ s : Set X, IsOpen s) →
      ∀ f : X → Y, Continuous f) ∧
    -- only `∅` and `X`, on a finite set: not sufficient
    ((∀ s : Set Bool, IsOpen[⊤] s ↔ s = ∅ ∨ s = Set.univ) ∧ Finite Bool ∧
      ¬ Continuous[(⊤ : TopologicalSpace Bool), ⊥] (id : Bool → Bool) ∧
      ¬ @EveryMapContinuous Bool ⊤) ∧
    -- neither of the two conditions is necessary
    (EveryMapContinuous ℕ ∧ ¬ Finite ℕ ∧ ¬ ∀ s : Set ℕ, IsOpen s → s = ∅ ∨ s = Set.univ) ∧
    -- but the first makes every map into `X` continuous
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y],
      (∀ s : Set X, IsOpen s → s = ∅ ∨ s = Set.univ) → ∀ f : Y → X, Continuous f) ∧
    -- a distance: necessary, not sufficient
    (∀ (X : Type*) [TopologicalSpace X], EveryMapContinuous X →
      TopologicalSpace.MetrizableSpace X) ∧
    (¬ Continuous jump ∧ ¬ EveryMapContinuous ℝ) := by
  refine ⟨fun X _ => ⟨disc X, fun h Y _ f => ⟨fun V _ => h _⟩⟩, fun X Y _ _ h f => ⟨fun V _ => h _⟩,
    ⟨isOpen_top_iff', inferInstance, bool_id_not_continuous,
      fun h => bool_id_not_continuous (@h Bool ⊥ id)⟩,
    ⟨fun Y _ f => continuous_of_discreteTopology, not_finite_iff_infinite.2 inferInstance, ?_⟩,
    ?_, ?_, jump_not_continuous, fun h => jump_not_continuous (h ℝ jump)⟩
  · intro h
    rcases h {0} (isOpen_discrete _) with h | h
    · exact (Set.singleton_nonempty _).ne_empty h
    · have : 1 ∈ ({0} : Set ℕ) := h ▸ Set.mem_univ _
      simp at this
  · intro X Y _ _ h f
    refine ⟨fun V hV => ?_⟩
    rcases h V hV with rfl | rfl <;> simp
  · intro X _ h
    have : DiscreteTopology X := discreteTopology_iff_forall_isOpen.2 (disc X h)
    infer_instance

/-- If for every real `c` the points with `f x < c` form an open set, and those with `f x > c` too,
then `f` is continuous. The points with `a < f x < b` are the intersection of two of these sets, and
every open set of real numbers is a union of open intervals. -/
theorem half_lines :
    (∀ (X : Type*) [TopologicalSpace X] (f : X → ℝ),
      (∀ c, IsOpen {x | f x < c}) → (∀ c, IsOpen {x | f x > c}) → Continuous f) ∧
    (∀ (X : Type*) (f : X → ℝ) (a b : ℝ),
      {x | a < f x ∧ f x < b} = {x | f x > a} ∩ {x | f x < b}) ∧
    (∀ V : Set ℝ, IsOpen V →
      ∃ I : Set (ℝ × ℝ), V = ⋃ p ∈ I, Set.Ioo p.1 p.2) := by
  have un : ∀ V : Set ℝ, IsOpen V → ∃ I : Set (ℝ × ℝ), V = ⋃ p ∈ I, Set.Ioo p.1 p.2 := by
    intro V hV
    refine ⟨{p | Set.Ioo p.1 p.2 ⊆ V}, Set.Subset.antisymm (fun x hx => ?_)
      (Set.iUnion₂_subset fun p hp => hp)⟩
    obtain ⟨r, hr, hs⟩ := (hasRoom_iff V).2 hV x hx
    refine Set.mem_iUnion₂.2 ⟨(x - r, x + r), fun y hy => hs y ?_, ?_⟩
    · rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    · constructor <;> simp [hr]
  refine ⟨fun X _ f h1 h2 => ⟨fun V hV => ?_⟩, fun X f a b => rfl, un⟩
  obtain ⟨I, rfl⟩ := un V hV
  simp only [Set.preimage_iUnion]
  exact isOpen_biUnion fun p _ => (h2 p.1).inter (h1 p.2)

/-- A set that contains an open set around each of its points is open. -/
theorem open_of_around (X : Type*) [TopologicalSpace X] (U : Set X)
    (h : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ U) : IsOpen U := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨O, h1, h2, h3⟩ := h x hx
  exact ⟨O, h3, h1, h2⟩

/-- The second line of the proof is the one that does not follow. It fails for two different points
whenever only `∅` and `Y` are open, and then the statement itself can fail: there are continuous `f`
and `g` for which the `x` with `f x ≠ g x` form no open set. The later lines follow from it, in every
space. So the statement holds if any two different points of `Y` lie in disjoint open sets. -/
theorem two_maps :
    -- the second line fails, for instance if only `∅` and `Y` are open
    (∀ (Y : Type*) [TopologicalSpace Y], (∀ s : Set Y, IsOpen s → s = ∅ ∨ s = Set.univ) →
      ∀ y y' : Y, ¬ ∃ V W : Set Y, IsOpen V ∧ IsOpen W ∧ y ∈ V ∧ y' ∈ W ∧ Disjoint V W) ∧
    -- and so can the statement
    (∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f g : X → Y),
      Continuous f ∧ Continuous g ∧ ¬ IsOpen {x | f x ≠ g x}) ∧
    -- the third line, the fourth, and the first half of the fifth
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f g : X → Y), Continuous f →
      Continuous g → ∀ (x : X) (V W : Set Y), IsOpen V → IsOpen W → f x ∈ V → g x ∈ W →
      Disjoint V W →
      (IsOpen (f ⁻¹' V) ∧ IsOpen (g ⁻¹' W) ∧ x ∈ f ⁻¹' V ∧ x ∈ g ⁻¹' W) ∧
      (∀ z, z ∈ f ⁻¹' V → z ∈ g ⁻¹' W → f z ≠ g z) ∧
      IsOpen (f ⁻¹' V ∩ g ⁻¹' W) ∧ x ∈ f ⁻¹' V ∩ g ⁻¹' W ∧
      f ⁻¹' V ∩ g ⁻¹' W ⊆ {x | f x ≠ g x}) ∧
    -- the second half of the fifth line
    (∀ (X : Type*) [TopologicalSpace X] (U : Set X),
      (∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ U) → IsOpen U) ∧
    -- the statement with the missing hypothesis
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y],
      (∀ y y' : Y, y ≠ y' → ∃ V W : Set Y, IsOpen V ∧ IsOpen W ∧ y ∈ V ∧ y' ∈ W ∧ Disjoint V W) →
      ∀ f g : X → Y, Continuous f → Continuous g → IsOpen {x | f x ≠ g x}) := by
  refine ⟨?_, ?_, ?_, open_of_around, ?_⟩
  · rintro Y _ h y y' ⟨V, W, hV, hW, hy, hy', hd⟩
    rcases h V hV with rfl | rfl
    · exact hy
    · exact Set.disjoint_left.1 hd (Set.mem_univ y') hy'
  · refine ⟨Bool, Bool, ⊤, ⊤, id, fun _ => true, continuous_top, continuous_top, fun h => ?_⟩
    rcases (isOpen_top_iff' _).1 h with h | h
    · have : false ∈ (∅ : Set Bool) := h ▸ (by simp : false ∈ {x : Bool | id x ≠ true})
      exact this
    · have : true ∈ {x : Bool | id x ≠ true} := h ▸ Set.mem_univ _
      simp at this
  · intro X Y _ _ f g hf hg x V W hV hW hx hx' hd
    have sep : ∀ z, z ∈ f ⁻¹' V → z ∈ g ⁻¹' W → f z ≠ g z :=
      fun z h1 h2 e => Set.disjoint_left.1 hd h1 (by rw [e]; exact h2)
    exact ⟨⟨hV.preimage hf, hW.preimage hg, hx, hx'⟩, sep,
      (hV.preimage hf).inter (hW.preimage hg), ⟨hx, hx'⟩, fun z hz => sep z hz.1 hz.2⟩
  · intro X Y _ _ h f g hf hg
    refine open_of_around X _ fun x hx => ?_
    obtain ⟨V, W, hV, hW, h1, h2, hd⟩ := h _ _ hx
    exact ⟨f ⁻¹' V ∩ g ⁻¹' W, (hV.preimage hf).inter (hW.preimage hg), ⟨h1, h2⟩,
      fun z hz e => Set.disjoint_left.1 hd hz.1 (by rw [e]; exact hz.2)⟩

/-! ### Which way round? -/

/-- The inverse image of `V` is `V` itself, so continuity says that what is open in `B` is open in
`A`. -/
theorem id_iff (X : Type*) (A B : TopologicalSpace X) :
    Continuous[A, B] (id : X → X) ↔ ∀ s, IsOpen[B] s → IsOpen[A] s :=
  @continuous_def _ _ A B _

/-- The map from `X` with `A` to `X` with `B` that sends each point to itself is continuous exactly when
every set that is open in `B` is open in `A`. The opposite condition belongs to the way back; it is
neither sufficient nor necessary here. The map is not always continuous. If the topologies are
equal it is continuous, but it can be continuous when they are not. -/
theorem finer :
    (∀ (X : Type*) (A B : TopologicalSpace X),
      (Continuous[A, B] (id : X → X) ↔ ∀ s, IsOpen[B] s → IsOpen[A] s) ∧
      (Continuous[B, A] (id : X → X) ↔ ∀ s, IsOpen[A] s → IsOpen[B] s) ∧
      (A = B → Continuous[A, B] (id : X → X)) ∧
      ∀ V : Set X, id ⁻¹' V = V) ∧
    (∃ A B : TopologicalSpace Bool, (∀ s, IsOpen[A] s → IsOpen[B] s) ∧
      ¬ Continuous[A, B] (id : Bool → Bool)) ∧
    (∃ A B : TopologicalSpace Bool, Continuous[A, B] (id : Bool → Bool) ∧
      (¬ ∀ s, IsOpen[A] s → IsOpen[B] s) ∧ A ≠ B) := by
  have no : ¬ ∀ s, IsOpen[(⊥ : TopologicalSpace Bool)] s → IsOpen[⊤] s :=
    fun h => bool_id_not_continuous ((id_iff Bool ⊤ ⊥).2 h)
  refine ⟨fun X A B => ⟨id_iff X A B, id_iff X B A, ?_, fun V => rfl⟩,
    ⟨⊤, ⊥, fun s _ => trivial, bool_id_not_continuous⟩,
    ⟨⊥, ⊤, (id_iff Bool ⊥ ⊤).2 fun s _ => trivial, no, fun e => no fun s hs => e ▸ hs⟩⟩
  rintro rfl
  exact (id_iff X A A).2 fun s hs => hs

/-- The point of the circle that one reaches from `p` after the part `t` of a full turn; `σ` is `1` or
`-1` and says in which of the two directions one goes. Here `t` may be any real number. -/
noncomputable def turn (p : Circle) (σ t : ℝ) : Circle := p * Circle.exp (σ * (2 * Real.pi * t))

theorem continuous_turn (p : Circle) (σ : ℝ) : Continuous (turn p σ) := by
  unfold turn
  fun_prop

theorem turn_eq_iff (p : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (s t : ℝ) :
    turn p σ s = turn p σ t ↔ ∃ m : ℤ, s = t + m := by
  have hpi := Real.pi_pos
  rw [turn, turn, mul_right_inj, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    rcases hσ with rfl | rfl
    · refine ⟨m, mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_⟩
      linarith
    · refine ⟨-m, mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ?_⟩
      push_cast
      linarith
  · rintro ⟨m, rfl⟩
    rcases hσ with rfl | rfl
    · exact ⟨m, by ring⟩
    · exact ⟨-m, by push_cast; ring⟩

/-- Let `f` send each `t` with `0 ≤ t < 1` to the point of the circle that one reaches from `p` after
the part `t` of a full turn, in either direction. Then `f` is continuous, one to one and onto, and its
inverse map is not continuous. The `t < 1/2` are open among the `t` with `0 ≤ t < 1`, but the
points that they reach form no open set of the circle: just behind `p` one meets none of them. And as
`t` goes to `1`, the point reached goes to the starting point. -/
theorem around_the_circle (p : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (f : Set.Ico (0 : ℝ) 1 → Circle) (hf : ∀ t, f t = turn p σ t) :
    Continuous f ∧ Function.Bijective f ∧
    (∀ g : Circle → Set.Ico (0 : ℝ) 1, Function.LeftInverse g f → Function.RightInverse g f →
      ¬ Continuous g) ∧
    IsOpen {t : Set.Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2} ∧
    ¬ IsOpen (f '' {t | (t : ℝ) < 1 / 2}) ∧
    (∀ s : ℝ, -(1 / 2) < s → s < 0 → turn p σ s ∉ f '' {t | (t : ℝ) < 1 / 2}) ∧
    f ⟨0, by simp⟩ = p ∧ Tendsto (turn p σ) (𝓝[<] 1) (𝓝 p) := by
  have hinj : Function.Injective f := by
    intro s t h
    rw [hf, hf, turn_eq_iff p hσ] at h
    obtain ⟨m, hm⟩ := h
    have h1 := s.2.1; have h2 := s.2.2; have h3 := t.2.1; have h4 := t.2.2
    have m1 : (m : ℝ) < 1 := by linarith
    have m2 : (-1 : ℝ) < m := by linarith
    have m1' : m < 1 := by exact_mod_cast m1
    have m2' : -1 < m := by exact_mod_cast m2
    obtain rfl : m = 0 := by omega
    exact Subtype.ext (by simpa using hm)
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨u, hu⟩ : ∃ u : ℝ, turn p σ u = z := by
      refine ⟨σ * (Complex.arg (p⁻¹ * z : Circle) / (2 * Real.pi)), ?_⟩
      have hpi := Real.pi_ne_zero
      have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have e : σ * (2 * Real.pi * (σ * (Complex.arg (p⁻¹ * z : Circle) / (2 * Real.pi)))) =
          Complex.arg (p⁻¹ * z : Circle) := by
        calc _ = (σ * σ) * Complex.arg (p⁻¹ * z : Circle) := by field_simp
          _ = _ := by rw [hs, one_mul]
      rw [turn, e, Circle.exp_arg, mul_inv_cancel_left]
    refine ⟨⟨Int.fract u, Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩
    rw [hf, ← hu, turn_eq_iff p hσ]
    exact ⟨-⌊u⌋, by push_cast; rw [← sub_eq_add_neg]; rfl⟩
  have hzero : turn p σ 0 = p := by simp [turn]
  have hone : turn p σ 1 = p := by
    refine Eq.trans ?_ hzero
    rw [turn_eq_iff p hσ]
    exact ⟨1, by simp⟩
  have hopen : IsOpen {t : Set.Ico (0 : ℝ) 1 | (t : ℝ) < 1 / 2} :=
    isOpen_lt continuous_subtypeVal continuous_const
  have hbehind : ∀ s : ℝ, -(1 / 2) < s → s < 0 → turn p σ s ∉ f '' {t | (t : ℝ) < 1 / 2} := by
    rintro s h1 h2 ⟨t, ht, e⟩
    have ht' : (t : ℝ) < 1 / 2 := ht
    have e' : f t = f ⟨s + 1, by linarith, by linarith⟩ := by
      rw [e, hf, turn_eq_iff p hσ]
      exact ⟨-1, by push_cast; ring⟩
    have := congrArg Subtype.val (hinj e')
    simp only at this
    linarith
  have himg : ¬ IsOpen (f '' {t | (t : ℝ) < 1 / 2}) := by
    intro h
    obtain ⟨r, hr, hs⟩ := (hasRoom_iff _).2 (h.preimage (continuous_turn p σ)) 0
      ⟨⟨0, by simp⟩, by simp, hf _⟩
    have h1 := min_le_left r (1 / 2)
    have h2 := min_le_right r (1 / 2)
    have h3 : 0 < min r (1 / 2) := lt_min hr (by norm_num)
    exact hbehind (-(min r (1 / 2)) / 2) (by linarith) (by linarith)
      (hs _ (by rw [sub_zero, abs_lt]; constructor <;> linarith))
  refine ⟨?_, ⟨hinj, hsurj⟩, fun g h1 h2 hg => himg ?_, hopen, himg, hbehind, ?_, ?_⟩
  · rw [funext hf]
    exact (continuous_turn p σ).comp continuous_subtypeVal
  · rw [Set.image_eq_preimage_of_inverse h1 h2]
    exact hopen.preimage hg
  · rw [hf]
    exact hzero
  · have := (continuous_turn p σ).tendsto 1
    rw [hone] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- A set of real numbers is open here if it is empty or leaves out only finitely many numbers. -/
def OpenCofinite (U : Set ℝ) : Prop := U = ∅ ∨ Uᶜ.Finite

/-- Continuous for this topology on both sides. -/
def ContinuousCofinite (f : ℝ → ℝ) : Prop := ∀ V, OpenCofinite V → OpenCofinite (f ⁻¹' V)

/-- These sets do form a topology, and `ContinuousCofinite` is continuity for it. -/
theorem continuousCofinite_iff : ∃ T : TopologicalSpace ℝ, (∀ U, IsOpen[T] U ↔ OpenCofinite U) ∧
    ∀ f : ℝ → ℝ, Continuous[T, T] f ↔ ContinuousCofinite f := by
  let T : TopologicalSpace ℝ :=
    { IsOpen := OpenCofinite
      isOpen_univ := Or.inr (by simp)
      isOpen_inter := by
        rintro U V (rfl | hU) (rfl | hV)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (by rw [Set.compl_inter]; exact hU.union hV)
      isOpen_sUnion := by
        intro S hS
        by_cases h : ∃ U ∈ S, Uᶜ.Finite
        · obtain ⟨U, hU, hf⟩ := h
          exact Or.inr (hf.subset (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hU)))
        · refine Or.inl (Set.sUnion_eq_empty.2 fun U hU => (hS U hU).resolve_right fun hf => ?_)
          exact h ⟨U, hU, hf⟩ }
  exact ⟨T, fun U => Iff.rfl, fun f => @continuous_def _ _ T T f⟩

/-- A map that takes each value only finitely often is continuous for this topology. -/
theorem continuousCofinite_of_finite (f : ℝ → ℝ) (h : ∀ y, {x | f x = y}.Finite) :
    ContinuousCofinite f := by
  rintro V (rfl | hV)
  · exact Or.inl rfl
  · refine Or.inr ((hV.biUnion fun y _ => h y).subset fun x hx => ?_)
    exact Set.mem_iUnion₂.2 ⟨f x, hx, rfl⟩

/-- Of the four maps the square, the exchange of `0` and `1`, and the constant map `5` are continuous,
and the sine is not. The sets named do form a topology. In general a map is continuous if it takes
each value only finitely often, or if it has a single value. All numbers except `0` form an open set,
but the `x` with `sin x ≠ 0` leave out infinitely many numbers, and there are such `x`. -/
theorem leave_out_finitely_many :
    (ContinuousCofinite (fun x => x ^ 2) ∧
      (∀ e : ℝ → ℝ, e 0 = 1 → e 1 = 0 → (∀ x, x ≠ 0 → x ≠ 1 → e x = x) → ContinuousCofinite e) ∧
      ¬ ContinuousCofinite Real.sin ∧ ContinuousCofinite (fun _ => 5)) ∧
    (∃ T : TopologicalSpace ℝ, (∀ U, IsOpen[T] U ↔ OpenCofinite U) ∧
      ∀ f : ℝ → ℝ, Continuous[T, T] f ↔ ContinuousCofinite f) ∧
    (∀ f : ℝ → ℝ, (∀ y, {x | f x = y}.Finite) → ContinuousCofinite f) ∧
    (∀ c : ℝ, ContinuousCofinite fun _ => c) ∧
    OpenCofinite {y | y ≠ 0} ∧ {x | Real.sin x ≠ 0}ᶜ.Infinite ∧ ∃ x, Real.sin x ≠ 0 := by
  have hc : ∀ c : ℝ, ContinuousCofinite fun _ => c := by
    intro c V _
    by_cases h : c ∈ V
    · exact Or.inr (by simp [h])
    · exact Or.inl (by simp [h])
  have h0 : OpenCofinite {y : ℝ | y ≠ 0} := Or.inr (by
    have e : {y : ℝ | y ≠ 0}ᶜ = {0} := by ext; simp
    rw [e]
    exact Set.finite_singleton 0)
  have hinf : {x | Real.sin x ≠ 0}ᶜ.Infinite := by
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => (n : ℝ) * Real.pi) ?_).mono ?_
    · intro m n h
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h
    · rintro _ ⟨n, rfl⟩
      simp [Real.sin_nat_mul_pi]
  have hne : Real.sin (Real.pi / 2) ≠ 0 := by simp
  refine ⟨⟨?_, ?_, ?_, hc 5⟩, continuousCofinite_iff, continuousCofinite_of_finite, hc, h0, hinf,
    _, hne⟩
  · refine continuousCofinite_of_finite _ fun y => ?_
    refine (Set.toFinite {√y, -√y}).subset fun x hx => ?_
    have hx' : x ^ 2 = y := hx
    rw [← hx', Real.sqrt_sq_eq_abs]
    rcases abs_choice x with h | h <;> simp [h]
  · intro e e0 e1 h
    refine continuousCofinite_of_finite _ fun y => ?_
    refine (Set.toFinite {0, 1, y}).subset fun x hx => ?_
    have hx' : e x = y := hx
    by_cases h0 : x = 0
    · simp [h0]
    by_cases h1 : x = 1
    · simp [h1]
    rw [h x h0 h1] at hx'
    simp [hx']
  · intro h
    rcases h _ h0 with h | h
    · have : Real.pi / 2 ∈ (∅ : Set ℝ) := h ▸ (show Real.pi / 2 ∈ Real.sin ⁻¹' {y | y ≠ 0} from hne)
      exact this
    · exact hinf h

end Arche.Drills.Items.ContinuousMaps
