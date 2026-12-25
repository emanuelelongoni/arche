import Arche.Developments.EnoughOpens.Claim2
import Arche.Developments.EnoughOpens.Claim3
import Arche.Developments.EnoughOpens.Claim4
import Arche.Lessons.Topology.MissingDistance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Set Topology

namespace Arche.Drills.Items.EnoughOpens

/-!
Certificates for the drills of `library/drills/dev.top.separation.compact.enough-opens.yaml`.

The real numbers with two points `A` and `B` in the place of 0 are `Rails`, and convergence, compact
sets and the conditions on pairs of points are defined there too, in the certificate of the claim
`m1` of the same reading.
-/

open Arche.Developments.EnoughOpens Arche.Developments.EnoughOpens.Rails
open Arche.Developments.CountableLists.Claim1 (Two two_ne two_iff)
open Arche.Lessons.Topology.MissingDistance (cofiniteOpen cofiniteMeet)

/-! ### Where does it stop? -/

/-- The sequence `1, A, 1/2, A, 1/3, A, ...`, counted from 0. -/
noncomputable def wait (n : ℕ) : Rails :=
  if n % 2 = 0 then num (1 / (((n / 2 : ℕ) : ℝ) + 1)) (by positivity) else A

theorem wait_odd (n : ℕ) : wait (2 * n + 1) = A := ite_eq_right (by omega)

theorem wait_even (n : ℕ) : wait (2 * n) = train n := by
  have h : 2 * n / 2 = n := by omega
  simp [wait, train, h]

theorem wait_to_A : ConvergesTo wait A := by
  intro U hU h
  obtain ⟨N, hN⟩ := train_arrives (.inl rfl) U hU h
  refine ⟨2 * N, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [wait_even]
    exact hN k (by omega)
  · rwa [wait_odd]

/-- Everything except `A` is open, and every second term is missing from it. -/
theorem wait_not {p : Rails} (hp : p ≠ A) : ¬ ConvergesTo wait p := fun h => by
  obtain ⟨N, hN⟩ := h {A}ᶜ (open_compl A) hp
  exact hN (2 * N + 1) (by omega) (wait_odd N)

/-- The drill `waiting-at-a`. The sequence converges to `A` and to no other point, so not to `B`. -/
theorem waiting_at_a :
    -- the open sets in the words of the drill
    (∀ U : Set Rails, IsOpen U ↔
      (∀ x h, num x h ∈ U → ∃ a b : ℝ, a < x ∧ x < b ∧ 0 ∉ Ioo a b ∧
        ∀ y hy, y ∈ Ioo a b → num y hy ∈ U) ∧
      (A ∈ U → ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ U) ∧
      (B ∈ U → ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ U)) ∧
    -- the terms
    ((∀ n : ℕ, wait (2 * n) = num (1 / ((n : ℝ) + 1)) (by positivity)) ∧
      ∀ n : ℕ, wait (2 * n + 1) = A) ∧
    -- the limits
    (∀ p : Rails, ConvergesTo wait p ↔ p = A) ∧ ¬ ConvergesTo wait B ∧
    -- the reason
    (IsOpen ({A}ᶜ : Set Rails) ∧ B ∈ ({A}ᶜ : Set Rails) ∧
      ∀ n : ℕ, wait (2 * n + 1) ∉ ({A}ᶜ : Set Rails)) ∧
    -- without the terms `A`
    (ConvergesTo (fun n => wait (2 * n)) A ∧ ConvergesTo (fun n => wait (2 * n)) B) := by
  have he : (fun n => wait (2 * n)) = train := funext wait_even
  refine ⟨fun U => and_congr_left fun _ => forall₂_congr fun x h => imp_congr_right fun _ => ?_,
    ⟨wait_even, wait_odd⟩,
    fun p => ⟨fun h => by_contra fun k => wait_not k h, fun h => h ▸ wait_to_A⟩, wait_not nofun,
    ⟨open_compl A, nofun, fun n k => k (wait_odd n)⟩,
    he ▸ ⟨train_arrives (.inl rfl), train_arrives (.inr rfl)⟩⟩
  constructor
  · rintro ⟨r, hr, k⟩
    have hx := abs_pos.2 h
    have hm : 0 < min r |x| := lt_min hr hx
    refine ⟨x - min r |x|, x + min r |x|, by linarith, by linarith, fun h0 => ?_, fun y hy l =>
      k y hy ((abs_lt.2 ⟨by linarith [l.1], by linarith [l.2]⟩).trans_le (min_le_left r |x|))⟩
    have h1 := min_le_right r |x|
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith [h0.1, h0.2]
  · rintro ⟨a, b, ha, hb, -, k⟩
    refine ⟨min (x - a) (b - x), lt_min (by linarith) (by linarith), fun y hy l => k y hy ?_⟩
    have h1 := abs_lt.1 (l.trans_le (min_le_left _ _))
    have h2 := abs_lt.1 (l.trans_le (min_le_right _ _))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩

/-! ### How far up? -/

/-- For any two different points `x` and `y` there is an open set that contains `x` and not `y`. -/
def TellsEach (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U, IsOpen U ∧ x ∈ U ∧ y ∉ U

/-- The real numbers with the open sets `∅`, the whole, and the sets of all `x > a`. -/
@[instance_reducible]
def rays : TopologicalSpace ℝ where
  IsOpen U := U = ∅ ∨ U = univ ∨ ∃ a, U = Ioi a
  isOpen_univ := .inr (.inl rfl)
  isOpen_inter U V := by
    rintro (rfl | rfl | ⟨a, rfl⟩) (rfl | rfl | ⟨b, rfl⟩)
    all_goals first
      | exact .inl (empty_inter _)
      | exact .inl (inter_empty _)
      | exact .inr (.inl (univ_inter _))
      | exact .inr (.inr ⟨_, Ioi_inter_Ioi⟩)
      | exact .inr (.inr ⟨_, univ_inter _⟩)
      | exact .inr (.inr ⟨_, inter_univ _⟩)
  isOpen_sUnion F hF := by
    by_cases hu : univ ∈ F
    · exact .inr (.inl (eq_univ_of_univ_subset (subset_sUnion_of_mem hu)))
    let S : Set ℝ := {a | Ioi a ∈ F}
    have key (x : ℝ) : x ∈ ⋃₀ F ↔ ∃ a ∈ S, a < x := by
      constructor
      · rintro ⟨U, hU, hx⟩
        rcases hF U hU with rfl | rfl | ⟨a, rfl⟩
        · exact hx.elim
        · exact (hu hU).elim
        · exact ⟨a, hU, hx⟩
      · rintro ⟨a, ha, hx⟩
        exact ⟨Ioi a, ha, hx⟩
    by_cases hS : S.Nonempty
    · by_cases hb : BddBelow S
      · refine .inr (.inr ⟨sInf S, ext fun x => ?_⟩)
        rw [key, mem_Ioi, csInf_lt_iff hb hS]
      · refine .inr (.inl (eq_univ_of_forall fun x => (key x).2 ?_))
        exact not_bddBelow_iff.1 hb x
    · refine .inl (eq_empty_of_forall_notMem fun x hx => hS ?_)
      obtain ⟨a, ha, -⟩ := (key x).1 hx
      exact ⟨a, ha⟩

theorem rays_two {U : Set ℝ} (hU : IsOpen[rays] U) (h : 2 ∈ U) {x : ℝ} (hx : 2 ≤ x) : x ∈ U := by
  rcases hU with rfl | rfl | ⟨a, rfl⟩
  · exact h.elim
  · trivial
  · exact (mem_Ioi.1 h).trans_le hx

theorem cofinite_miss (y : ℕ) : IsOpen[TopologicalSpace.cofinite] ({y}ᶜ : Set ℕ) :=
  (cofiniteOpen _).2 (.inr (by simp))

/-- The drill `one-set-for-each`. Such open sets exist in the second, the fourth and the fifth space,
and not in the first and the third. -/
theorem one_set_for_each :
    -- the points 0 and 1
    ((∀ U : Set Two, IsOpen U ↔ U = ∅ ∨ U = {1} ∨ U = univ) ∧ ¬ TellsEach Two ∧
      ∀ U : Set Two, IsOpen U → 0 ∈ U → U = univ) ∧
    -- the natural numbers
    ((∀ U : Set ℕ, IsOpen[TopologicalSpace.cofinite] U ↔ U = ∅ ∨ Uᶜ.Finite) ∧
      @TellsEach ℕ TopologicalSpace.cofinite ∧
      ∀ y : ℕ, IsOpen[TopologicalSpace.cofinite] ({y}ᶜ : Set ℕ)) ∧
    -- the sets of all `x > a`
    ((∀ U : Set ℝ, IsOpen[rays] U ↔ U = ∅ ∨ U = univ ∨ ∃ a, U = {x | a < x}) ∧
      ¬ @TellsEach ℝ rays ∧ ∀ U : Set ℝ, IsOpen[rays] U → 2 ∈ U → ∀ x, 2 ≤ x → x ∈ U) ∧
    -- the usual open sets
    (TellsEach ℝ ∧ ∀ x y : ℝ, x ≠ y → x ∈ Ioo (x - |x - y|) (x + |x - y|) ∧
      y ∉ Ioo (x - |x - y|) (x + |x - y|)) ∧
    -- two points in the place of 0
    (TellsEach Rails ∧ ¬ IsHausdorff Rails ∧ IsOpen ({A}ᶜ : Set Rails) ∧
      IsOpen ({B}ᶜ : Set Rails)) := by
  have hr (x y : ℝ) (h : x ≠ y) : x ∈ Ioo (x - |x - y|) (x + |x - y|) ∧
      y ∉ Ioo (x - |x - y|) (x + |x - y|) := by
    have hp := abs_pos.2 (sub_ne_zero.2 h)
    refine ⟨⟨by linarith, by linarith⟩, fun k => ?_⟩
    rcases abs_cases (x - y) with ⟨e, _⟩ | ⟨e, _⟩ <;> linarith [k.1, k.2]
  refine ⟨⟨fun U => Iff.rfl, fun h => ?_, fun U hU h0 => ?_⟩,
    ⟨cofiniteOpen, fun x y h => ⟨{y}ᶜ, cofinite_miss y, h, fun k => k rfl⟩, cofinite_miss⟩,
    ⟨fun U => Iff.rfl, fun h => ?_, fun U hU h2 x => rays_two hU h2⟩,
    ⟨fun x y h => ⟨_, isOpen_Ioo, hr x y h⟩, hr⟩,
    ⟨fun x y h => (isT1 x y h).1, not_isHausdorff, open_compl A, open_compl B⟩⟩
  · obtain ⟨U, hU, h0, h1⟩ := h 0 1 two_ne
    exact h1 ((two_iff U).1 hU h0)
  · rcases hU with rfl | rfl | rfl
    · exact h0.elim
    · exact (two_ne h0).elim
    · rfl
  · obtain ⟨U, hU, h2, h3⟩ := h 2 3 (by norm_num)
    exact h3 (rays_two hU h2 (by norm_num))

/-- The drill `cut-away`. The first two lines and the last follow in every space; the third does not,
by the example of the explanation, in which what is to be proved is false too. -/
theorem cut_away :
    (∀ (X : Type*) [TopologicalSpace X],
      -- line 1
      (TellsEach X → ∀ x y : X, x ≠ y →
        ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∉ U ∧ y ∈ V ∧ x ∉ V) ∧
      -- line 2
      (∀ (x y : X) (U V : Set X), x ∈ U → y ∉ U → y ∈ V → x ∉ V → x ∈ U \ V ∧ y ∈ V \ U) ∧
      -- line 4
      (∀ U V : Set X, (U \ V) ∩ (V \ U) = ∅) ∧
      -- the points of `U` that are not in `V`, and the complement of an open set
      (∀ U V : Set X, U \ V = U ∩ Vᶜ ∧ (IsOpen V → IsClosed Vᶜ))) ∧
    -- line 3 fails on the natural numbers
    (@TellsEach ℕ TopologicalSpace.cofinite ∧
      (∀ x y : ℕ, x ≠ y → IsOpen[TopologicalSpace.cofinite] ({y}ᶜ : Set ℕ) ∧
        IsOpen[TopologicalSpace.cofinite] ({x}ᶜ : Set ℕ) ∧
        x ∈ ({y}ᶜ : Set ℕ) ∧ y ∉ ({y}ᶜ : Set ℕ) ∧ y ∈ ({x}ᶜ : Set ℕ) ∧ x ∉ ({x}ᶜ : Set ℕ) ∧
        ({y}ᶜ : Set ℕ) \ {x}ᶜ = {x} ∧ ¬ IsOpen[TopologicalSpace.cofinite] ({x} : Set ℕ)) ∧
      ∀ x y : ℕ, ¬ @Apart ℕ TopologicalSpace.cofinite x y) := by
  refine ⟨fun X _ => ⟨fun h x y ne => ?_, fun x y U V h1 h2 h3 h4 => ⟨⟨h1, h4⟩, ⟨h3, h2⟩⟩,
      fun U V => eq_empty_of_forall_notMem fun z hz => hz.1.2 hz.2.1,
      fun U V => ⟨rfl, fun h => h.isClosed_compl⟩⟩,
    fun x y h => ⟨{y}ᶜ, cofinite_miss y, h, fun k => k rfl⟩,
    fun x y h => ⟨cofinite_miss y, cofinite_miss x, h, fun k => k rfl, h.symm, fun k => k rfl,
      ?_, fun k => ?_⟩, fun x y => ?_⟩
  · obtain ⟨U, hU, hx, hy⟩ := h x y ne
    obtain ⟨V, hV, hy', hx'⟩ := h y x ne.symm
    exact ⟨U, V, hU, hV, hx, hy, hy', hx'⟩
  · ext z
    simp only [mem_sdiff, mem_compl_iff, mem_singleton_iff, not_not]
    exact ⟨fun k => k.2, fun k => ⟨k ▸ h, k⟩⟩
  · rcases (cofiniteOpen _).1 k with k | k
    · exact (singleton_nonempty x).ne_empty k
    · exact infinite_univ (by simpa using k.union (finite_singleton x))
  · rintro ⟨U, V, hU, hV, hx, hy, hd⟩
    obtain ⟨n, hn⟩ := cofiniteMeet hU hV ⟨x, hx⟩ ⟨y, hy⟩
    exact (hd ▸ hn : n ∈ (∅ : Set ℕ))

/-! ### Which space counts? -/

/-- The drill `hausdorff-on-the-wrong-side`. The answer is no, by two maps of the line; if the space
of values is Hausdorff, the maps are equal. -/
theorem hausdorff_on_the_wrong_side :
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f g : X → Y), Continuous f →
      Continuous g → IsHausdorff X → ∀ D : Set X, Dense D → (∀ d ∈ D, f d = g d) → f = g) ∧
    -- the example
    (IsHausdorff ℝ ∧ ∃ f g : ℝ → Rails, Continuous f ∧ Continuous g ∧ Dense {x : ℝ | x ≠ 0} ∧
      (∀ x h, f x = num x h) ∧ (∀ x h, g x = num x h) ∧ f 0 = A ∧ g 0 = B) ∧
    -- what is true
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f g : X → Y), Continuous f →
      Continuous g → IsHausdorff Y → ∀ D : Set X, Dense D → (∀ d ∈ D, f d = g d) → f = g) := by
  refine ⟨fun h => ?_, ⟨Claim2.metric_isHausdorff ℝ, run A, run B, continuous_runA,
    continuous_runB, dense_ne_zero, fun x h => run_ne A h, fun x h => run_ne B h, run_zero A,
    run_zero B⟩, fun X Y _ _ f g hf hg hY D => Claim3.agree hY hf hg⟩
  have := congrFun (h ℝ Rails (run A) (run B) continuous_runA continuous_runB
    (Claim2.metric_isHausdorff ℝ) _ dense_ne_zero fun x hx => by
      rw [run_ne A hx, run_ne B hx]) 0
  rw [run_zero, run_zero] at this
  cases this

/-! ### Is there room? -/

/-- There are disjoint open sets of real numbers around 0 and around `K`. -/
def Room (K : Set ℝ) : Prop :=
  ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ 0 ∈ U ∧ K ⊆ V ∧ U ∩ V = ∅

/-- If `K` has points in every interval around 0, there is no separation. -/
theorem no_room {K : Set ℝ} (h : ∀ r > 0, ∃ x ∈ K, |x| < r) : ¬ Room K := by
  rintro ⟨U, V, hU, -, h0, hK, hd⟩
  obtain ⟨r, hr, k⟩ := near_zero hU h0
  obtain ⟨x, hx, l⟩ := h r hr
  exact (hd ▸ ⟨k x l, hK hx⟩ : x ∈ (∅ : Set ℝ))

/-- The two sets of the explanation. -/
theorem half : IsOpen {x : ℝ | |x| < 1 / 2} ∧ IsOpen {x : ℝ | 1 / 2 < |x|} ∧
    0 ∈ {x : ℝ | |x| < 1 / 2} ∧ {x : ℝ | |x| < 1 / 2} ∩ {x : ℝ | 1 / 2 < |x|} = ∅ :=
  ⟨isOpen_lt continuous_abs continuous_const, isOpen_lt continuous_const continuous_abs,
    by change |(0 : ℝ)| < 1 / 2; norm_num, eq_empty_of_forall_notMem fun x h =>
      lt_asymm (show |x| < 1 / 2 from h.1) (show 1 / 2 < |x| from h.2)⟩

theorem far {K : Set ℝ} (h : ∀ x ∈ K, 1 ≤ |x|) : K ⊆ {x : ℝ | 1 / 2 < |x|} := fun x hx =>
  lt_of_lt_of_le (show (1 / 2 : ℝ) < 1 by norm_num) (h x hx)

theorem room_of_far {K : Set ℝ} (h : ∀ x ∈ K, 1 ≤ |x|) : Room K :=
  ⟨_, _, half.1, half.2.1, half.2.2.1, far h, half.2.2.2⟩

/-- A set that comes near 0 and does not contain it is not compact. -/
theorem not_compact_of_near {K : Set ℝ} (h0 : 0 ∉ K) (h : ∀ r > 0, ∃ x ∈ K, |x| < r) :
    ¬ IsCompactSet K := fun hK =>
  no_room h (Claim4.point_compact (Claim2.metric_isHausdorff ℝ) hK h0)

/-- The drill `room-around-zero`. The first, the third and the fifth set can be separated from 0,
the second and the fourth cannot. Of all five only the first and the fifth are compact. -/
theorem room_around_zero :
    (Room {x | 1 ≤ x ∧ x ≤ 2} ∧ ¬ Room {x | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)} ∧
      Room {x | 1 ≤ x} ∧ ¬ Room {x | 0 < x} ∧ Room ∅) ∧
    -- the reasons
    ((∀ U : Set ℝ, IsOpen U → 0 ∈ U → ∃ r > 0, ∀ x, |x| < r → x ∈ U) ∧
      (∀ K : Set ℝ, (∀ r > 0, ∃ x ∈ K, |x| < r) → ¬ Room K) ∧
      (∀ r > 0, ∃ x ∈ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)}, |x| < r) ∧
      (∀ r > 0, ∃ x ∈ {x : ℝ | 0 < x}, |x| < r)) ∧
    (IsOpen {x : ℝ | |x| < 1 / 2} ∧ IsOpen {x : ℝ | 1 / 2 < |x|} ∧ 0 ∈ {x : ℝ | |x| < 1 / 2} ∧
      {x : ℝ | |x| < 1 / 2} ∩ {x : ℝ | 1 / 2 < |x|} = ∅ ∧
      {x : ℝ | 1 ≤ x ∧ x ≤ 2} ⊆ {x : ℝ | 1 / 2 < |x|} ∧
      {x : ℝ | 1 ≤ x} ⊆ {x : ℝ | 1 / 2 < |x|}) ∧
    -- which are compact
    (IsCompactSet {x : ℝ | 1 ≤ x ∧ x ≤ 2} ∧
      ¬ IsCompactSet {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)} ∧
      ¬ IsCompactSet {x : ℝ | 1 ≤ x} ∧ ¬ IsCompactSet {x : ℝ | 0 < x} ∧
      IsCompactSet (∅ : Set ℝ)) := by
  have n1 : ∀ r > 0, ∃ x ∈ {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)}, |x| < r := fun r hr => by
    obtain ⟨N, hN⟩ := train_eventually hr
    exact ⟨_, ⟨N + 1, by omega, by push_cast; rfl⟩, hN N le_rfl⟩
  have n2 : ∀ r > 0, ∃ x ∈ {x : ℝ | 0 < x}, |x| < r := fun r hr =>
    ⟨r / 2, half_pos hr, by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr⟩
  have f1 : ∀ x ∈ {x : ℝ | 1 ≤ x ∧ x ≤ 2}, 1 ≤ |x| := fun x hx => hx.1.trans (le_abs_self x)
  have f2 : ∀ x ∈ {x : ℝ | 1 ≤ x}, 1 ≤ |x| := fun x hx => le_trans hx (le_abs_self x)
  refine ⟨⟨room_of_far f1, no_room n1, room_of_far f2, no_room n2, room_of_far fun _ h => h.elim⟩,
    ⟨fun U => near_zero, fun K => no_room, n1, n2⟩,
    ⟨half.1, half.2.1, half.2.2.1, half.2.2.2, far f1, far f2⟩,
    ⟨isCompactSet_iff.2 isCompact_Icc, not_compact_of_near ?_ n1, fun h => ?_,
      not_compact_of_near (lt_irrefl (0 : ℝ)) n2, isCompactSet_iff.2 isCompact_empty⟩⟩
  · rintro ⟨n, hn, h⟩
    have : (0 : ℝ) < 1 / n := by positivity
    linarith
  · exact not_bddAbove_Ici (1 : ℝ) (isCompactSet_iff.1 h).bddAbove

/-- The numbers between `y/2` and `3y/2`. -/
def V (y : ℝ) : Set ℝ := {x | y / 2 < x ∧ x < 3 * y / 2}

/-- The numbers between `-y/2` and `y/2`. -/
def U (y : ℝ) : Set ℝ := {x | -(y / 2) < x ∧ x < y / 2}

/-- The numbers 1, 2, ..., `n`. -/
def upTo (n : ℕ) : Set ℕ := {k | 1 ≤ k ∧ k ≤ n}

/-- The drill `intersection-that-survives`. The numbers are 5 and 1. -/
theorem intersection_that_survives :
    -- the smallest `n` that is enough
    IsLeast {n : ℕ | {x : ℝ | 1 ≤ x ∧ x ≤ 6} ⊆ ⋃ k ∈ upTo n, V k} 5 ∧
    -- the interval in which `U 1, ..., U 5` meet, and its length
    (⋂ k ∈ upTo 5, U k = Ioo (-(1 / 2)) (1 / 2) ∧
      MeasureTheory.volume (⋂ k ∈ upTo 5, U k) = 1) ∧
    -- the intervals of the explanation; with four of them only 6 is missing
    (V 1 = Ioo (1 / 2) (3 / 2) ∧ V 2 = Ioo 1 3 ∧ V 3 = Ioo (3 / 2) (9 / 2) ∧ V 4 = Ioo 2 6 ∧
      V 5 = Ioo (5 / 2) (15 / 2) ∧
      {x : ℝ | 1 ≤ x ∧ x ≤ 6} \ ⋃ k ∈ upTo 4, V k = {6}) ∧
    -- finitely many of the intervals around 0 leave one of positive length
    (∀ s : Finset ℝ, s.Nonempty → (∀ y ∈ s, 0 < y) →
      ∃ r > 0, ⋂ y ∈ s, U y = Ioo (-r) r) := by
  have four {x : ℝ} (h1 : 1 ≤ x) (h6 : x < 6) : x ∈ ⋃ k ∈ upTo 4, V k := by
    have mem (k : ℕ) (hk : k ∈ upTo 4) (h : x ∈ V k) : x ∈ ⋃ k ∈ upTo 4, V k :=
      mem_iUnion₂.2 ⟨k, hk, h⟩
    rcases lt_or_ge x (3 / 2) with h | h
    · exact mem 1 ⟨by omega, by omega⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    rcases lt_or_ge x 3 with h' | h'
    · exact mem 2 ⟨by omega, by omega⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    · exact mem 4 ⟨by omega, by omega⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
  have six {n : ℕ} (hn : n ≤ 4) : (6 : ℝ) ∉ ⋃ k ∈ upTo n, V k := fun h => by
    obtain ⟨k, hk, -, h⟩ := mem_iUnion₂.1 h
    have : (k : ℝ) ≤ 4 := by exact_mod_cast hk.2.trans hn
    linarith
  have meet : ⋂ k ∈ upTo 5, U k = Ioo (-(1 / 2)) (1 / 2) := by
    ext x
    constructor
    · intro h
      have := mem_iInter₂.1 h 1 ⟨le_rfl, by omega⟩
      simpa [U] using this
    · intro h
      refine mem_iInter₂.2 fun k hk => ?_
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨⟨fun x hx => ?_, fun n hn => ?_⟩, ⟨meet, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun s hs hp => ?_⟩
  · rcases hx.2.lt_or_eq with h | rfl
    · obtain ⟨k, hk, hv⟩ := mem_iUnion₂.1 (four hx.1 h)
      exact mem_iUnion₂.2 ⟨k, ⟨hk.1, hk.2.trans (by omega)⟩, hv⟩
    · exact mem_iUnion₂.2 ⟨5, ⟨by omega, le_rfl⟩, by push_cast; norm_num, by push_cast; norm_num⟩
  · by_contra k
    exact six (by omega) (hn (a := 6) ⟨by norm_num, le_rfl⟩)
  · rw [meet, Real.volume_Ioo]
    norm_num
  · unfold V; norm_num; rfl
  · unfold V; norm_num; rfl
  · unfold V; norm_num; rfl
  · unfold V; norm_num; rfl
  · unfold V; norm_num; rfl
  · ext x
    constructor
    · rintro ⟨⟨h1, h6⟩, h⟩
      exact h6.lt_or_eq.resolve_left fun k => h (four h1 k)
    · rintro rfl
      exact ⟨⟨by norm_num, le_rfl⟩, six le_rfl⟩
  · refine ⟨s.min' hs / 2, half_pos (hp _ (s.min'_mem hs)), ext fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact mem_iInter₂.1 h _ (s.min'_mem hs)
    · refine mem_iInter₂.2 fun y hy => ?_
      have := s.min'_le y hy
      exact ⟨by linarith [h.1], by linarith [h.2]⟩

end Arche.Drills.Items.EnoughOpens
