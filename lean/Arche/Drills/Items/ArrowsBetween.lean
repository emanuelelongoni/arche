import Arche.Developments.ArrowsBetween.Claim2
import Arche.Developments.ArrowsBetween.Claim3
import Mathlib.Order.Interval.Set.Infinite

/-! Certificates for the fixed drills of `dev.top.nearness.preorders.arrows-between-points`. On a
finite set the points `1, 2, 3, …` of a drill are `0, 1, 2, …` here. `Spec t x y` says that every open
set that contains `x` contains `y`; the drills write `x ≤ y`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.ArrowsBetween

open Set Topology Arche.Lessons.First.W4Topology Preorders ThreePoints
open Arche.Developments.ArrowsBetween Claim1 Claim2 Claim3

/-- The relation on three points with `x ≤ x` for all `x`, the further pairs in `L`, and no others. -/
def rel (L : List (Fin 3 × Fin 3)) (x y : Fin 3) : Prop := x = y ∨ (x, y) ∈ L

instance (L : List (Fin 3 × Fin 3)) (x y : Fin 3) : Decidable (rel L x y) :=
  inferInstanceAs (Decidable (x = y ∨ (x, y) ∈ L))

/-- The sets that go up, listed. -/
theorem ups {n : ℕ} (r : Fin n → Fin n → Prop) [∀ x y, Decidable (r x y)]
    (A : Finset (Finset (Fin n)))
    (h : (Finset.univ.filter fun F : Finset (Fin n) => ∀ x y, x ∈ F → r x y → y ∈ F) = A) :
    {U : Set (Fin n) | IsUp r U} = (fun F : Finset (Fin n) => (F : Set (Fin n))) '' ↑A := by
  classical
  subst h
  ext U
  constructor
  · intro hU
    exact ⟨U.toFinset, by simpa [IsUp] using hU, by simp⟩
  · rintro ⟨F, hF, rfl⟩
    simpa [IsUp] using hF

theorem ncard_ups {n : ℕ} (A : Finset (Finset (Fin n))) :
    ((fun F : Finset (Fin n) => (F : Set (Fin n))) '' (↑A : Set (Finset (Fin n)))).ncard = A.card := by
  rw [ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset]

/-- `count-open-sets`: the open sets of the three relations are the listed ones, and there are 5, 4
and 6 of them. In each case they form a topology. -/
theorem count_open_sets :
    ({U | IsUp (rel [(0, 1), (0, 2)]) U} = {∅, {1}, {2}, {1, 2}, univ} ∧
      {U | IsUp (rel [(0, 1), (0, 2)]) U}.ncard = 5) ∧
    ({U | IsUp (rel [(0, 1), (1, 2), (0, 2)]) U} = {∅, {2}, {1, 2}, univ} ∧
      {U | IsUp (rel [(0, 1), (1, 2), (0, 2)]) U}.ncard = 4) ∧
    ({U | IsUp (rel [(0, 1)]) U} = {∅, {1}, {0, 1}, {2}, {1, 2}, univ} ∧
      {U | IsUp (rel [(0, 1)]) U}.ncard = 6) ∧
    (∀ L, ∃ t : TopologicalSpace (Fin 3), ∀ U, IsOpen[t] U ↔ IsUp (rel L) U) := by
  have h1 := ups (rel [(0, 1), (0, 2)]) {∅, {1}, {2}, {1, 2}, Finset.univ} (by decide)
  have h2 := ups (rel [(0, 1), (1, 2), (0, 2)]) {∅, {2}, {1, 2}, Finset.univ} (by decide)
  have h3 := ups (rel [(0, 1)]) {∅, {1}, {0, 1}, {2}, {1, 2}, Finset.univ} (by decide)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun L => ⟨upTop (rel L), fun _ => Iff.rfl⟩⟩
  · rw [h1]; simp [image_insert_eq]
  · rw [h1, ncard_ups]; decide
  · rw [h2]; simp [image_insert_eq]
  · rw [h2, ncard_ups]; decide
  · rw [h3]; simp [image_insert_eq]
  · rw [h3, ncard_ups]; decide

/-- The space `P`: two points, and the open sets `∅`, `{2}`, `{1, 2}`. -/
def IsP (t : TopologicalSpace (Fin 2)) : Prop := {U | IsOpen[t] U} = {∅, {1}, {0, 1}}

/-- The space `Q`: three points, and the open sets `∅`, `{3}`, `{2, 3}`, `{1, 2, 3}`. -/
def IsQ (t : TopologicalSpace (Fin 3)) : Prop := {U | IsOpen[t] U} = {∅, {2}, {1, 2}, {0, 1, 2}}

theorem upsP : {U : Set (Fin 2) | IsUp (· ≤ ·) U} = {∅, {1}, {0, 1}} := by
  rw [ups (· ≤ ·) {∅, {1}, {0, 1}} (by decide)]; simp [image_insert_eq]

theorem upsQ : {U : Set (Fin 3) | IsUp (· ≤ ·) U} = {∅, {2}, {1, 2}, {0, 1, 2}} := by
  rw [ups (· ≤ ·) {∅, {2}, {1, 2}, {0, 1, 2}} (by decide)]; simp [image_insert_eq]

theorem spec_le {n : ℕ} (x y : Fin n) : Spec (upTop (X := Fin n) (· ≤ ·)) x y ↔ x ≤ y :=
  iff_of_eq (congrFun (congrFun
    (spec_upTop (r := fun x y : Fin n => x ≤ y) ⟨le_refl, fun _ _ _ => le_trans⟩) x) y)

theorem eq_upTop {n : ℕ} {t : TopologicalSpace (Fin n)}
    (h : {U | IsOpen[t] U} = {U : Set (Fin n) | IsUp (· ≤ ·) U}) : t = upTop (· ≤ ·) :=
  TopologicalSpace.ext (funext fun U => propext (Set.ext_iff.1 h U))

/-- Between such spaces the continuous maps are those that keep the order of the numbers. -/
theorem continuous_le_iff {n k : ℕ} (f : Fin n → Fin k) :
    Continuous[upTop (· ≤ ·), upTop (· ≤ ·)] f ↔ ∀ x y, x ≤ y → f x ≤ f y := by
  constructor
  · intro h x y hxy
    exact (spec_le _ _).1 (monotone_of_continuous _ _ h x y ((spec_le x y).2 hxy))
  · intro h
    exact continuous_of_monotone (upTop_interClosed _) fun x y hxy =>
      (spec_le _ _).2 (h x y ((spec_le x y).1 hxy))

/-- `count-continuous-maps`: 3 continuous maps from `P` to `P`, 6 from `P` to `Q`, 4 from `Q` to `P`.
They are the maps that keep the order of the numbers; from `P` to `P` only the exchange is not
continuous. -/
theorem count_continuous_maps :
    (∃ p, IsP p) ∧ (∃ q, IsQ q) ∧
    ∀ p q, IsP p → IsQ q →
      (∀ x y, Spec p x y ↔ x ≤ y) ∧ (∀ x y, Spec q x y ↔ x ≤ y) ∧
      Nat.card {f : Fin 2 → Fin 2 // Continuous[p, p] f} = 3 ∧
      Nat.card {f : Fin 2 → Fin 3 // Continuous[p, q] f} = 6 ∧
      Nat.card {f : Fin 3 → Fin 2 // Continuous[q, p] f} = 4 ∧
      (∀ f : Fin 2 → Fin 2, ¬ Continuous[p, p] f ↔ f 0 = 1 ∧ f 1 = 0) ∧
      (∀ f : Fin 2 → Fin 3, Continuous[p, q] f ↔ f 0 ≤ f 1) ∧
      (∀ f : Fin 3 → Fin 2, Continuous[q, p] f ↔ ∀ x y, x ≤ y → f x ≤ f y) := by
  refine ⟨⟨upTop (· ≤ ·), upsP⟩, ⟨upTop (· ≤ ·), upsQ⟩, fun p q hp hq => ?_⟩
  obtain rfl := eq_upTop (hp.trans upsP.symm)
  obtain rfl := eq_upTop (hq.trans upsQ.symm)
  simp only [continuous_le_iff, Nat.card_eq_fintype_card]
  refine ⟨spec_le, spec_le, ?_, ?_, ?_, ?_, ?_, fun _ => trivial⟩ <;> decide +kernel

/-- The sequence `2, 4, 2, 4, …` in `{1, 2, 3, 4}`. -/
def jump (n : ℕ) : Fin 4 := if Even n then 1 else 3

/-- `many-limits`: the sequence `2, 4, 2, 4, …` converges to `1` and to `2`, and not to `3` or `4`.
The smallest open sets are as the explanation says. -/
theorem many_limits (t : TopologicalSpace (Fin 4))
    (ht : ∀ U, IsOpen[t] U ↔ ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U) :
    ConvergesTo t jump 0 ∧ ConvergesTo t jump 1 ∧ ¬ ConvergesTo t jump 2 ∧
    ¬ ConvergesTo t jump 3 ∧
    IsSmallestOpen t 0 univ ∧ IsSmallestOpen t 1 {1, 2, 3} ∧ IsSmallestOpen t 2 {2, 3} ∧
    IsSmallestOpen t 3 {3} := by
  have sm : ∀ x, IsSmallestOpen t x {y | x ≤ y} := fun x =>
    ⟨⟨(ht _).2 fun _ ha _ hb => le_trans ha hb, le_refl x⟩, fun V hV y hy => (ht V).1 hV.1 x hV.2 y hy⟩
  have yes : ∀ x : Fin 4, x ≤ 1 → ConvergesTo t jump x := by
    intro x hx U hU hxU
    refine ⟨0, fun n _ => (ht U).1 hU x hxU _ (hx.trans ?_)⟩
    unfold jump
    split_ifs <;> decide
  have no : ∀ x : Fin 4, 1 < x → ¬ ConvergesTo t jump x := by
    intro x hx h
    obtain ⟨N, hN⟩ := h _ (sm x).1.1 (sm x).1.2
    have h1 : x ≤ jump (2 * N) := hN (2 * N) (by omega)
    simp only [jump, even_two_mul, ite_true] at h1
    exact absurd hx (not_lt.2 h1)
  refine ⟨yes 0 (by decide), yes 1 (by decide), no 2 (by decide), no 3 (by decide), ?_, ?_, ?_, ?_⟩
  · convert sm 0 using 1
    ext y; simp
  · convert sm 1 using 1
    ext y; revert y; simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]; decide
  · convert sm 2 using 1
    ext y; revert y; simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]; decide
  · convert sm 3 using 1
    ext y; revert y; simp only [mem_singleton_iff, mem_ofPred_eq]; decide

/-- The space of `many-limits` exists. -/
theorem many_limits_space : ∃ t : TopologicalSpace (Fin 4),
    ∀ U, IsOpen[t] U ↔ ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U :=
  ⟨upTop (· ≤ ·), fun _ => ⟨fun h x hx y hy => h x y hx hy, fun h x y hx hy => h x hx y hy⟩⟩

/-- Exactly one pair of points is not told apart. A pair is written with the smaller number first. -/
def OnePair (t : TopologicalSpace (Fin 3)) : Prop :=
  ∃! p : Fin 3 × Fin 3, p.1 < p.2 ∧ ¬ ToldApart t p.1 p.2

/-- `smaller-counts`: 4 topologies on two points (1 with no arrow, 2 with one, 1 with both), of which
3 tell the points apart; and 9 topologies on three points with exactly one pair of points that are not
told apart: 3 choices of the pair, and for each one the remaining point below, above or not
comparable. -/
theorem smaller_counts :
    Nat.card (TopologicalSpace (Fin 2)) = 4 ∧
    Nat.card {t : TopologicalSpace (Fin 2) // ToldApart t 0 1} = 3 ∧
    Nat.card {t : TopologicalSpace (Fin 3) // OnePair t} = 9 ∧
    Nat.card {t : TopologicalSpace (Fin 2) // ¬ Spec t 0 1 ∧ ¬ Spec t 1 0} = 1 ∧
    Nat.card {t : TopologicalSpace (Fin 2) // Spec t 0 1 ∧ ¬ Spec t 1 0} = 1 ∧
    Nat.card {t : TopologicalSpace (Fin 2) // ¬ Spec t 0 1 ∧ Spec t 1 0} = 1 ∧
    Nat.card {t : TopologicalSpace (Fin 2) // Spec t 0 1 ∧ Spec t 1 0} = 1 ∧
    (∀ x y z : Fin 3, x < y → z ≠ x → z ≠ y →
      Nat.card {t // OnePair t ∧ ¬ ToldApart t x y} = 3 ∧
      Nat.card {t // (OnePair t ∧ ¬ ToldApart t x y) ∧ Spec t z x ∧ Spec t z y} = 1 ∧
      Nat.card {t // (OnePair t ∧ ¬ ToldApart t x y) ∧ Spec t x z ∧ Spec t y z} = 1 ∧
      Nat.card {t // (OnePair t ∧ ¬ ToldApart t x y) ∧ ¬ Spec t z x ∧ ¬ Spec t z y ∧
        ¬ Spec t x z ∧ ¬ Spec t y z} = 1) := by
  let One (r : Tab) : Prop :=
    ∃ p : Fin 3 × Fin 3, (p.1 < p.2 ∧ r p.1 p.2 = true ∧ r p.2 p.1 = true) ∧
      ∀ q : Fin 3 × Fin 3, q.1 < q.2 ∧ r q.1 q.2 = true ∧ r q.2 q.1 = true → q = p
  have hOne : ∀ r, OnePair (tab 3 r) ↔ One r.1 := fun r => by
    simp only [OnePair, ExistsUnique, toldApart_iff, not_not, spec_tab, One]
  refine ⟨?_, count (fun r => ¬ (r 0 1 = true ∧ r 1 0 = true))
      (fun r => by simp only [toldApart_iff, spec_tab]) (by decide +kernel),
    count One hOne (by decide +kernel),
    count (fun r => ¬ r 0 1 = true ∧ ¬ r 1 0 = true) (fun r => by simp only [spec_tab])
      (by decide +kernel),
    count (fun r => r 0 1 = true ∧ ¬ r 1 0 = true) (fun r => by simp only [spec_tab])
      (by decide +kernel),
    count (fun r => ¬ r 0 1 = true ∧ r 1 0 = true) (fun r => by simp only [spec_tab])
      (by decide +kernel),
    count (fun r => r 0 1 = true ∧ r 1 0 = true) (fun r => by simp only [spec_tab])
      (by decide +kernel), fun x y z hxy hx hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← Nat.card_congr (tab 2), Nat.card_eq_fintype_card]
    decide +kernel
  · refine count (fun r => One r ∧ r x y = true ∧ r y x = true)
      (fun r => by simp only [hOne, toldApart_iff, not_not, spec_tab]) ?_
    revert x y z; decide +kernel
  · refine count (fun r => (One r ∧ r x y = true ∧ r y x = true) ∧ r z x = true ∧ r z y = true)
      (fun r => by simp only [hOne, toldApart_iff, not_not, spec_tab]) ?_
    revert x y z; decide +kernel
  · refine count (fun r => (One r ∧ r x y = true ∧ r y x = true) ∧ r x z = true ∧ r y z = true)
      (fun r => by simp only [hOne, toldApart_iff, not_not, spec_tab]) ?_
    revert x y z; decide +kernel
  · refine count (fun r => (One r ∧ r x y = true ∧ r y x = true) ∧ ¬ r z x = true ∧
        ¬ r z y = true ∧ ¬ r x z = true ∧ ¬ r y z = true)
      (fun r => by simp only [hOne, toldApart_iff, not_not, spec_tab]) ?_
    revert x y z; decide +kernel

/-- The open sets are exactly the sets that contain with each `x` all `y` with `x ≤ y`. -/
def Determined {X : Type*} (t : TopologicalSpace X) : Prop :=
  ∀ U, IsOpen[t] U ↔ IsUp (Spec t) U

/-- This holds exactly if every intersection of open sets is open. -/
theorem determined_iff {X : Type*} (t : TopologicalSpace X) : Determined t ↔ InterClosed t :=
  ⟨fun h S hS => (h _).2 (isUp_sInter _ S fun U hU => (h U).1 (hS U hU)), isOpen_iff_isUp⟩

/-- The open sets are `∅`, the whole, and for each integer `n` the set of all integers `≥ n`. -/
def IsRays (t : TopologicalSpace ℤ) : Prop :=
  ∀ U, IsOpen[t] U ↔ U = ∅ ∨ U = univ ∨ ∃ n, U = {m | n ≤ m}

/-- The open sets are `∅` and the sets with finite complement. -/
def IsCofinite (t : TopologicalSpace ℤ) : Prop := ∀ U, IsOpen[t] U ↔ U = ∅ ∨ Uᶜ.Finite

/-- The up-sets of the integers. -/
theorem up_int (U : Set ℤ) : IsUp (· ≤ ·) U ↔ U = ∅ ∨ U = univ ∨ ∃ n, U = {m | n ≤ m} := by
  constructor
  · intro h
    rcases U.eq_empty_or_nonempty with h0 | ⟨u, hu⟩
    · exact Or.inl h0
    by_cases hb : ∃ b, ∀ m ∈ U, b ≤ m
    · obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd hb ⟨u, hu⟩
      exact Or.inr (Or.inr ⟨n, Subset.antisymm hmin fun m hm => h n m hn hm⟩)
    · push Not at hb
      refine Or.inr (Or.inl (eq_univ_of_forall fun m => ?_))
      obtain ⟨k, hk, hkm⟩ := hb m
      exact h k m hk hkm.le
  · rintro (rfl | rfl | ⟨n, rfl⟩) x y hx hxy
    · exact hx
    · trivial
    · exact le_trans hx hxy

/-- `intersections-open`: the open sets are the sets that go up exactly if every intersection of open
sets is open. This is so for every topology on five points, for the integers with every set open and
for the integers with the sets `≥ n`. It is not so for the real line and for the finite complements:
there the relation is equality, the intersection of all open sets around `0` is `{0}`, and `{0}` is not
open. -/
theorem intersections_open :
    (∀ (X : Type*) (t : TopologicalSpace X), Determined t ↔ InterClosed t) ∧
    (∀ (X : Type*) (t : TopologicalSpace X), Nat.card X = 5 → Determined t) ∧
    (¬ Determined usual ∧ (∀ x y, Spec usual x y ↔ x = y) ∧ smallest usual 0 = {0} ∧
      ¬ IsOpen[usual] {(0 : ℝ)}) ∧
    (∀ t : TopologicalSpace ℤ, (∀ U, IsOpen[t] U) → Determined t) ∧
    ((∃ t, IsRays t) ∧ ∀ t, IsRays t → Determined t) ∧
    ((∃ t, IsCofinite t) ∧ ∀ t, IsCofinite t → ¬ Determined t ∧ (∀ x y, Spec t x y ↔ x = y) ∧
      smallest t 0 = {0} ∧ ¬ IsOpen[t] {0}) := by
  have key : ∀ {X : Type _} (t : TopologicalSpace X) (o : X), (∀ x y, Spec t x y ↔ x = y) →
      ¬ IsOpen[t] {o} → ¬ Determined t ∧ smallest t o = {o} := by
    intro X t o h ho
    refine ⟨fun hd => ho ((hd _).2 ?_), ?_⟩
    · intro x y hx hxy
      exact (h x y).1 hxy ▸ hx
    · ext y
      exact (mem_smallest t o y).trans ((h o y).trans eq_comm)
  refine ⟨fun _ t => determined_iff t, fun X t hX => ?_, ?_,
    fun t h => (determined_iff t).2 fun S _ => h _, ⟨⟨upTop (· ≤ ·), up_int⟩, fun t ht => ?_⟩,
    ⟨⟨.cofinite, fun U => ?_⟩, fun t ht => ?_⟩⟩
  · have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    exact (determined_iff t).2 (interClosed_of_finite t)
  · have h := key usual 0 usual_spec not_isOpen_zero
    exact ⟨h.1, usual_spec, h.2, not_isOpen_zero⟩
  · have h : t = upTop (· ≤ ·) :=
      TopologicalSpace.ext (funext fun U => propext ((ht U).trans (up_int U).symm))
    rw [h]
    exact (determined_iff _).2 (upTop_interClosed _)
  · change (U.Nonempty → Uᶜ.Finite) ↔ _
    rcases U.eq_empty_or_nonempty with rfl | h
    · simp
    · simp [h, h.ne_empty]
  · have hs : ∀ x y, Spec t x y ↔ x = y := spec_iff_eq_of_separated t fun x y hne =>
      ⟨{y}ᶜ, (ht _).2 (Or.inr (by simp)), hne, fun h => h rfl⟩
    have h0 : ¬ IsOpen[t] {(0 : ℤ)} := by
      rw [ht]
      rintro (h | h)
      · exact (singleton_nonempty (0 : ℤ)).ne_empty h
      · exact (finite_singleton (0 : ℤ)).infinite_compl h
    have h := key t 0 hs h0
    exact ⟨h.1, hs, h.2, h0⟩

/-- `closed-points`: in a finite space in which every set with one point is closed, every set is open.
In any space, if `{y}` is closed, there is no `x ≠ y` with `x ≤ y`. On the real line every set with one
point is closed, but not every set is open. -/
theorem closed_points :
    (∀ (X : Type*) [Finite X] (t : TopologicalSpace X), (∀ x, IsClosed[t] {x}) →
      ∀ U, IsClosed[t] U ∧ IsOpen[t] U) ∧
    (∀ (X : Type*) (t : TopologicalSpace X) (y : X), IsClosed[t] {y} →
      ¬ ∃ x, x ≠ y ∧ Spec t x y) ∧
    (∀ x : ℝ, IsClosed[usual] {x}) ∧ ¬ ∀ U : Set ℝ, IsOpen[usual] U := by
  refine ⟨fun X _ t h => ?_, ?_, fun _ => isClosed_singleton, fun h => not_isOpen_zero (h _)⟩
  · have hc : ∀ U, IsClosed[t] U := fun U => by
      rw [← biUnion_of_singleton U]
      exact @Finite.isClosed_biUnion X _ t U _ (toFinite U) fun x _ => h x
    exact fun U => ⟨hc U, (@isClosed_compl_iff X t U).1 (hc _)⟩
  · rintro X t y h ⟨x, hne, hxy⟩
    exact hxy _ ((@isOpen_compl_iff X _ t).2 h) hne rfl

end Arche.Drills.Items.ArrowsBetween
