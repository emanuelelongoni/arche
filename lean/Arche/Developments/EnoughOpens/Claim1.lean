import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real

set_option autoImplicit false

open Set

namespace Arche.Developments.EnoughOpens

/-!
Certificate for the claim `m1` of `dev.top.separation.compact.enough-opens`: the railway with two
platforms. The first part of the file states the definitions of the reading, which the other claims
and the drills also use.
-/

section Definitions

/-- `T₀`: for any two different points some open set contains exactly one of them. -/
def IsT0 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U, IsOpen U ∧ (x ∈ U ∧ y ∉ U ∨ y ∈ U ∧ x ∉ U)

/-- `T₁`: for any two different points some open set contains `x` and not `y`, and some open set
contains `y` and not `x`. -/
def IsT1 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → (∃ U, IsOpen U ∧ x ∈ U ∧ y ∉ U) ∧ ∃ U, IsOpen U ∧ y ∈ U ∧ x ∉ U

/-- The points `x` and `y` lie in open sets without a common point. -/
def Apart {X : Type*} [TopologicalSpace X] (x y : X) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅

/-- Hausdorff, or `T₂`: any two different points lie in open sets without a common point. -/
def IsHausdorff (X : Type*) [TopologicalSpace X] : Prop := ∀ x y : X, x ≠ y → Apart x y

variable {X : Type*} [TopologicalSpace X]

/-- A sequence converges to `p` if every open set around `p` contains all its terms from some place
on. -/
def ConvergesTo (a : ℕ → X) (p : X) : Prop := ∀ U, IsOpen U → p ∈ U → ∃ N, ∀ n ≥ N, a n ∈ U

/-- A set is compact if from every family of open sets whose union contains it one can take finitely
many whose union contains it. -/
def IsCompactSet (K : Set X) : Prop :=
  ∀ F : Set (Set X), (∀ U ∈ F, IsOpen U) → K ⊆ ⋃₀ F → ∃ G ⊆ F, G.Finite ∧ K ⊆ ⋃₀ G

/-- The definition of the text and the one of Mathlib agree. -/
theorem isHausdorff_iff : IsHausdorff X ↔ T2Space X := by
  simp only [t2Space_iff, IsHausdorff, Apart, disjoint_iff_inter_eq_empty, Pairwise]

theorem isCompactSet_iff {K : Set X} : IsCompactSet K ↔ IsCompact K := by
  constructor
  · intro h
    refine isCompact_of_finite_subcover fun {ι} U hU hK => ?_
    obtain ⟨G, hG, hf, hc⟩ := h (range U) (by rintro _ ⟨i, rfl⟩; exact hU i) hK
    choose j hj using fun V : G => hG V.2
    have := hf.to_subtype
    have hfin : (range j).Finite := finite_range j
    refine ⟨hfin.toFinset, hc.trans ?_⟩
    rintro x ⟨V, hV, hx⟩
    exact mem_iUnion₂.2 ⟨j ⟨V, hV⟩, hfin.mem_toFinset.2 ⟨_, rfl⟩, (hj ⟨V, hV⟩).symm ▸ hx⟩
  · intro h F hF hK
    obtain ⟨t, ht⟩ := h.elim_finite_subcover (fun U : F => (U : Set X)) (fun U => hF U U.2)
      (by rwa [← sUnion_eq_iUnion])
    refine ⟨(↑) '' (t : Set F), ?_, t.finite_toSet.image _, fun x hx => ?_⟩
    · rintro _ ⟨U, -, rfl⟩
      exact U.2
    · obtain ⟨U, hU, k⟩ := mem_iUnion₂.1 (ht hx)
      exact ⟨U, ⟨U, hU, rfl⟩, k⟩

theorem convergesTo_iff {a : ℕ → X} {p : X} :
    ConvergesTo a p ↔ Filter.Tendsto a Filter.atTop (nhds p) := by
  simp only [ConvergesTo, tendsto_atTop_nhds]
  exact ⟨fun h U hp hU => h U hU hp, fun h U hU hp => h U hp hU⟩

end Definitions

/-! ### The railway -/

/-- The points of the railway `P`: the real numbers different from 0, and two platforms. -/
inductive Rails : Type
  | num (x : ℝ) (h : x ≠ 0) : Rails
  | A : Rails
  | B : Rails

namespace Rails

/-- The rule for the open sets of `P`. -/
def Open (U : Set Rails) : Prop :=
  (∀ x h, num x h ∈ U → ∃ r > 0, ∀ y hy, |y - x| < r → num y hy ∈ U) ∧
  (A ∈ U → ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ U) ∧
  (B ∈ U → ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ U)

/-- The sets that obey the rule are the open sets of a topology. -/
instance : TopologicalSpace Rails where
  IsOpen := Open
  isOpen_univ := ⟨fun _ _ _ => ⟨1, one_pos, fun _ _ _ => trivial⟩,
    fun _ => ⟨1, one_pos, fun _ _ _ => trivial⟩, fun _ => ⟨1, one_pos, fun _ _ _ => trivial⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun x h m => ?_, fun m => ?_, fun m => ?_⟩
    · obtain ⟨r, hr, h1⟩ := hU.1 x h m.1
      obtain ⟨s, hs, h2⟩ := hV.1 x h m.2
      exact ⟨min r s, lt_min hr hs, fun y hy k =>
        ⟨h1 y hy (k.trans_le (min_le_left _ _)), h2 y hy (k.trans_le (min_le_right _ _))⟩⟩
    · obtain ⟨r, hr, h1⟩ := hU.2.1 m.1
      obtain ⟨s, hs, h2⟩ := hV.2.1 m.2
      exact ⟨min r s, lt_min hr hs, fun y hy k =>
        ⟨h1 y hy (k.trans_le (min_le_left _ _)), h2 y hy (k.trans_le (min_le_right _ _))⟩⟩
    · obtain ⟨r, hr, h1⟩ := hU.2.2 m.1
      obtain ⟨s, hs, h2⟩ := hV.2.2 m.2
      exact ⟨min r s, lt_min hr hs, fun y hy k =>
        ⟨h1 y hy (k.trans_le (min_le_left _ _)), h2 y hy (k.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion F hF := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x h ⟨U, hU, m⟩
      obtain ⟨r, hr, k⟩ := (hF U hU).1 x h m
      exact ⟨r, hr, fun y hy l => ⟨U, hU, k y hy l⟩⟩
    · rintro ⟨U, hU, m⟩
      obtain ⟨r, hr, k⟩ := (hF U hU).2.1 m
      exact ⟨r, hr, fun y hy l => ⟨U, hU, k y hy l⟩⟩
    · rintro ⟨U, hU, m⟩
      obtain ⟨r, hr, k⟩ := (hF U hU).2.2 m
      exact ⟨r, hr, fun y hy l => ⟨U, hU, k y hy l⟩⟩

theorem isOpen_def (U : Set Rails) : IsOpen U ↔ Open U := Iff.rfl

open scoped Classical in
/-- The line runs into `P`: each `x ≠ 0` goes to itself, and 0 goes to the platform `p`. -/
noncomputable def run (p : Rails) (x : ℝ) : Rails := if h : x = 0 then p else num x h

theorem run_zero (p : Rails) : run p 0 = p := by simp [run]

theorem run_ne (p : Rails) {x : ℝ} (h : x ≠ 0) : run p x = num x h := by simp [run, h]

/-- What a set needs around a platform `p`, so that the points sent into it form an open set. -/
theorem preimage_run {p : Rails} {U : Set Rails} (hU : Open U)
    (hp : p ∈ U → ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ U) : IsOpen (run p ⁻¹' U) := by
  refine Metric.isOpen_iff.2 fun x hx => ?_
  change run p x ∈ U at hx
  by_cases h : x = 0
  · subst h
    rw [run_zero] at hx
    obtain ⟨r, hr, k⟩ := hp hx
    refine ⟨r, hr, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    change run p y ∈ U
    by_cases h0 : y = 0
    · rwa [h0, run_zero]
    · rw [run_ne p h0]
      exact k y h0 hy
  · rw [run_ne p h] at hx
    obtain ⟨r, hr, k⟩ := hU.1 x h hx
    refine ⟨min r |x|, lt_min hr (abs_pos.2 h), fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have h0 : y ≠ 0 := by
      rintro rfl
      have := hy.trans_le (min_le_right _ _)
      rw [zero_sub, abs_neg] at this
      exact lt_irrefl _ this
    change run p y ∈ U
    rw [run_ne p h0]
    exact k y h0 (hy.trans_le (min_le_left _ _))

theorem continuous_runA : Continuous (run A) :=
  continuous_def.2 fun _ hU => preimage_run hU hU.2.1

theorem continuous_runB : Continuous (run B) :=
  continuous_def.2 fun _ hU => preimage_run hU hU.2.2

theorem run_injective {p : Rails} (hp : ∀ x h, p ≠ num x h) : Function.Injective (run p) := by
  intro x y h
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [hx, hy]
  · rw [hx, run_zero, run_ne p hy] at h
    exact (hp _ _ h).elim
  · rw [hy, run_zero, run_ne p hx] at h
    exact (hp _ _ h.symm).elim
  · rw [run_ne p hx, run_ne p hy] at h
    exact (num.injEq _ _ _ _ ▸ h)

theorem mem_image_run {p : Rails} (hp : ∀ x h, p ≠ num x h) {V : Set ℝ} {x : ℝ} (h : x ≠ 0) :
    num x h ∈ run p '' V ↔ x ∈ V := by
  rw [← run_ne p h]
  exact (run_injective hp).mem_set_image

theorem near_zero {V : Set ℝ} (hV : IsOpen V) (h : 0 ∈ V) : ∃ r > 0, ∀ x, |x| < r → x ∈ V := by
  obtain ⟨r, hr, k⟩ := Metric.isOpen_iff.1 hV 0 h
  exact ⟨r, hr, fun x hx => k (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])⟩

theorem open_run {p : Rails} (hp : p = A ∨ p = B) : IsOpenMap (run p) := by
  have hn : ∀ x h, p ≠ num x h := by rcases hp with rfl | rfl <;> exact fun _ _ => nofun
  have hz {V : Set ℝ} {q : Rails} (hq : q = A ∨ q = B) (h : q ∈ run p '' V) : 0 ∈ V := by
    obtain ⟨x, hx, h⟩ := h
    by_cases h0 : x = 0
    · exact h0 ▸ hx
    · rw [run_ne p h0] at h
      rcases hq with rfl | rfl <;> cases h
  intro V hV
  have hs {q : Rails} (hq : q = A ∨ q = B) (h : q ∈ run p '' V) :
      ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ run p '' V := by
    obtain ⟨r, hr, k⟩ := near_zero hV (hz hq h)
    exact ⟨r, hr, fun x hx l => (mem_image_run hn hx).2 (k x l)⟩
  refine ⟨fun x h m => ?_, hs (.inl rfl), hs (.inr rfl)⟩
  obtain ⟨r, hr, k⟩ := Metric.isOpen_iff.1 hV x ((mem_image_run hn h).1 m)
  exact ⟨r, hr, fun y hy l => (mem_image_run hn hy).2 (k l)⟩

theorem embedding_run {p : Rails} (hp : p = A ∨ p = B) : Topology.IsOpenEmbedding (run p) :=
  .of_continuous_injective_isOpenMap
    (by rcases hp with rfl | rfl; exacts [continuous_runA, continuous_runB])
    (run_injective (by rcases hp with rfl | rfl <;> exact fun _ _ => nofun)) (open_run hp)

/-- For each point `p` everything except `p` is open. -/
theorem open_compl (p : Rails) : IsOpen ({p}ᶜ : Set Rails) := by
  have near (q : Rails) : ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ ({q}ᶜ : Set Rails) := by
    cases q with
    | num z hz =>
      refine ⟨|z|, abs_pos.2 hz, fun x hx l => ?_⟩
      rintro ⟨⟩
      exact lt_irrefl _ l
    | A => exact ⟨1, one_pos, fun x hx _ => nofun⟩
    | B => exact ⟨1, one_pos, fun x hx _ => nofun⟩
  refine ⟨fun x h m => ?_, fun _ => near p, fun _ => near p⟩
  cases p with
  | num z hz =>
    have hne : z - x ≠ 0 := fun e => m (by
      obtain rfl : z = x := sub_eq_zero.1 e
      rfl)
    refine ⟨|z - x|, abs_pos.2 hne, fun y hy l => ?_⟩
    rintro ⟨⟩
    exact lt_irrefl _ l
  | A => exact ⟨1, one_pos, fun x hx _ => nofun⟩
  | B => exact ⟨1, one_pos, fun x hx _ => nofun⟩

theorem isT1 : IsT1 Rails := fun x y h =>
  ⟨⟨{y}ᶜ, open_compl y, h, fun k => k rfl⟩, ⟨{x}ᶜ, open_compl x, h.symm, fun k => k rfl⟩⟩

/-- Every open set around `A` meets every open set around `B`, in a number. -/
theorem overlap {U V : Set Rails} (hU : IsOpen U) (hV : IsOpen V) (hA : A ∈ U) (hB : B ∈ V) :
    ∃ x h, num x h ∈ U ∩ V := by
  obtain ⟨r, hr, k⟩ := hU.2.1 hA
  obtain ⟨s, hs, l⟩ := hV.2.2 hB
  have hm : 0 < min r s / 2 := half_pos (lt_min hr hs)
  have hlt : |min r s / 2| < min r s := by rw [abs_of_pos hm]; linarith
  exact ⟨min r s / 2, hm.ne', k _ _ (hlt.trans_le (min_le_left _ _)),
    l _ _ (hlt.trans_le (min_le_right _ _))⟩

theorem not_isHausdorff : ¬ IsHausdorff Rails := fun h => by
  obtain ⟨U, V, hU, hV, hA, hB, hd⟩ := h A B nofun
  obtain ⟨x, hx, m⟩ := overlap hU hV hA hB
  exact (hd ▸ m : _ ∈ (∅ : Set Rails))

/-- The train: `1, 1/2, 1/3, ...`. Lean counts from 0, so the term with the index `n` is
`1/(n+1)`. -/
noncomputable def train (n : ℕ) : Rails := num (1 / ((n : ℝ) + 1)) (by positivity)

theorem train_eventually {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ n ≥ N, |1 / ((n : ℝ) + 1)| < r := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  refine ⟨N, fun n hn => ?_⟩
  rw [abs_of_pos (by positivity)]
  exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt
    hN

theorem train_arrives {p : Rails} (hp : p = A ∨ p = B) : ConvergesTo train p := by
  intro U hU h
  obtain ⟨r, hr, k⟩ : ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ U := by
    rcases hp with rfl | rfl
    exacts [hU.2.1 h, hU.2.2 h]
  obtain ⟨N, hN⟩ := train_eventually hr
  exact ⟨N, fun n hn => k _ _ (hN n hn)⟩

/-- `A` and all numbers `x ≠ 0` with `-1 ≤ x ≤ 1`. -/
def K : Set Rails := {p | p = A ∨ ∃ x h, p = num x h ∧ -1 ≤ x ∧ x ≤ 1}

theorem K_eq : K = run A '' Icc (-1) 1 := by
  ext p
  constructor
  · rintro (rfl | ⟨x, h, rfl, h1⟩)
    · exact ⟨0, by norm_num, run_zero A⟩
    · exact ⟨x, h1, run_ne A h⟩
  · rintro ⟨x, h1, rfl⟩
    by_cases h : x = 0
    · subst h
      exact .inl (run_zero A)
    · exact .inr ⟨x, h, run_ne A h, h1⟩

theorem K_compact : IsCompactSet K :=
  isCompactSet_iff.2 (K_eq ▸ isCompact_Icc.image continuous_runA)

/-- Every open set around `B` contains points of `K`. -/
theorem K_meets {U : Set Rails} (hU : IsOpen U) (hB : B ∈ U) : (U ∩ K).Nonempty := by
  obtain ⟨r, hr, k⟩ := hU.2.2 hB
  have hm : 0 < min r 1 / 2 := half_pos (lt_min hr one_pos)
  have h1 := min_le_left r 1
  have h2 := min_le_right r 1
  refine ⟨num _ hm.ne', k _ _ ?_, .inr ⟨_, _, rfl, ?_, ?_⟩⟩
  · rw [abs_of_pos hm]; linarith
  · linarith
  · linarith

theorem B_notMem_K : B ∉ K := by
  rintro (h | ⟨_, _, h, _⟩) <;> cases h

theorem K_not_closed : ¬ IsClosed K := fun h => by
  obtain ⟨x, h1, h2⟩ := K_meets h.isOpen_compl B_notMem_K
  exact h1 h2

theorem dense_ne_zero : Dense {x : ℝ | x ≠ 0} := dense_compl_singleton 0

end Rails

open Rails

/-- The claim `m1`. That the open sets form a topology is proved where the topology of `Rails` is
defined. -/
theorem Claim1.certificate :
    -- the open sets of `P`
    (∀ U : Set Rails, IsOpen U ↔
      (∀ x h, num x h ∈ U → ∃ r > 0, ∀ y hy, |y - x| < r → num y hy ∈ U) ∧
      (A ∈ U → ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ U) ∧
      (B ∈ U → ∃ r > 0, ∀ x hx, |x| < r → num x hx ∈ U)) ∧
    -- the train arrives at `A` and at `B`
    (ConvergesTo (fun n : ℕ => num (1 / ((n : ℝ) + 1)) (by positivity)) A ∧
      ConvergesTo (fun n : ℕ => num (1 / ((n : ℝ) + 1)) (by positivity)) B) ∧
    -- the conditions on pairs of points
    (IsT1 Rails ∧ ¬ IsHausdorff Rails ∧ IsOpen ({A}ᶜ : Set Rails) ∧ IsOpen ({B}ᶜ : Set Rails) ∧
      ∀ U V : Set Rails, IsOpen U → IsOpen V → A ∈ U → B ∈ V → (U ∩ V).Nonempty) ∧
    -- near each of its points `P` looks like a piece of the line
    (∀ p : Rails, ∃ U : Set Rails, IsOpen U ∧ p ∈ U ∧
      ∃ a b : ℝ, a < b ∧ Nonempty (U ≃ₜ Ioo a b)) ∧
    -- two maps of the line into `P`
    (∃ f g : ℝ → Rails, (∀ x h, f x = num x h) ∧ (∀ x h, g x = num x h) ∧ f 0 = A ∧ g 0 = B ∧
      Continuous f ∧ Continuous g ∧ Dense {x : ℝ | x ≠ 0} ∧ (∀ x ∈ {x : ℝ | x ≠ 0}, f x = g x) ∧
      f ≠ g) ∧
    -- a compact set that is not closed; it is a copy of an interval with both its ends
    (IsCompactSet {p | p = A ∨ ∃ x h, p = num x h ∧ -1 ≤ x ∧ x ≤ 1} ∧
      ¬ IsClosed {p | p = A ∨ ∃ x h, p = num x h ∧ -1 ≤ x ∧ x ≤ 1} ∧
      Nonempty ({p | p = A ∨ ∃ x h, p = num x h ∧ -1 ≤ x ∧ x ≤ 1} ≃ₜ Icc (-1 : ℝ) 1)) := by
  refine ⟨fun U => Iff.rfl, ⟨train_arrives (.inl rfl), train_arrives (.inr rfl)⟩,
    ⟨isT1, not_isHausdorff, open_compl A, open_compl B, fun U V hU hV hA hB => ?_⟩, fun p => ?_,
    ⟨run A, run B, fun x h => run_ne A h, fun x h => run_ne B h, run_zero A, run_zero B,
      continuous_runA, continuous_runB, dense_ne_zero, fun x h => ?_, fun h => ?_⟩,
    K_compact, K_not_closed, ⟨(Homeomorph.setCongr K_eq).trans
      ((embedding_run (.inl rfl)).isEmbedding.homeomorphImage _).symm⟩⟩
  · obtain ⟨x, h, m⟩ := overlap hU hV hA hB
    exact ⟨_, m⟩
  · have key {q : Rails} (hq : q = A ∨ q = B) (x : ℝ) : ∃ U : Set Rails, IsOpen U ∧ run q x ∈ U ∧
        ∃ a b : ℝ, a < b ∧ Nonempty (U ≃ₜ Ioo a b) :=
      ⟨run q '' Ioo (x - 1) (x + 1), open_run hq _ isOpen_Ioo,
        mem_image_of_mem _ ⟨by linarith, by linarith⟩, x - 1, x + 1, by linarith,
        ⟨((embedding_run hq).isEmbedding.homeomorphImage _).symm⟩⟩
    cases p with
    | num x h => exact run_ne A h ▸ key (.inl rfl) x
    | A => simpa only [run_zero] using key (.inl rfl) 0
    | B => simpa only [run_zero] using key (.inr rfl) 0
  · rw [run_ne A h, run_ne B h]
  · have := congrFun h 0
    rw [run_zero, run_zero] at this
    cases this

end Arche.Developments.EnoughOpens
