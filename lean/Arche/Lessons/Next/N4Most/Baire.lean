import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Baire's theorem by balls inside balls (`top.most.baire.proof`), and the words of `top.most.meagre`:
nowhere dense, meagre, most points. The words are defined as in the prose and compared with
Mathlib's. Mathlib's theorem on Baire spaces is not used.

The sets `G₁, G₂, …` of the prose are `G 0, G 1, …` here.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N4Most.Baire

open Set Metric Filter Topology

section Words

variable {X : Type*} [TopologicalSpace X]

/-- A set is *nowhere dense* if its closure contains no nonempty open set. -/
def NowhereDense (A : Set X) : Prop :=
  ¬ ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ closure A

/-- A set is *meagre* if it is the union of countably many nowhere dense sets. -/
def Meagre (S : Set X) : Prop :=
  ∃ A : ℕ → Set X, (∀ n, NowhereDense (A n)) ∧ S = ⋃ n, A n

/-- *Most points* have a property if the points without it form a meagre set. -/
def MostPoints (P : X → Prop) : Prop := Meagre {x | ¬ P x}

/-- The word agrees with Mathlib's. -/
theorem nowhereDense_iff (A : Set X) : NowhereDense A ↔ IsNowhereDense A := by
  rw [IsNowhereDense, ← not_nonempty_iff_eq_empty, NowhereDense, not_iff_not]
  constructor
  · rintro ⟨V, hV, ⟨x, hx⟩, hVA⟩
    exact ⟨x, interior_maximal hVA hV hx⟩
  · intro h
    exact ⟨interior (closure A), isOpen_interior, h, interior_subset⟩

/-- Subsets of nowhere dense sets are nowhere dense. -/
theorem NowhereDense.mono {A B : Set X} (h : NowhereDense B) (hAB : A ⊆ B) : NowhereDense A :=
  fun ⟨V, hV, hne, hVA⟩ => h ⟨V, hV, hne, hVA.trans (closure_mono hAB)⟩

/-- The word agrees with Mathlib's, which asks only for a cover by nowhere dense sets. -/
theorem meagre_iff (S : Set X) : Meagre S ↔ IsMeagre S := by
  rw [isMeagre_iff_countable_union_isNowhereDense]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨range A, ?_, countable_range A, by rw [sUnion_range]⟩
    rintro _ ⟨n, rfl⟩
    exact (nowhereDense_iff _).1 (hA n)
  · rintro ⟨C, hC, hc, hS⟩
    obtain ⟨A, hA⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty _ _)
    refine ⟨fun n => S ∩ A n, fun n => ?_, ?_⟩
    · refine NowhereDense.mono ?_ inter_subset_right
      have : A n ∈ insert ∅ C := hA ▸ mem_range_self n
      rcases this with h | h
      · rw [h]
        rintro ⟨V, -, hne, hV⟩
        rw [closure_empty] at hV
        exact hne.ne_empty (subset_empty_iff.1 hV)
      · exact (nowhereDense_iff _).2 (hC _ h)
    · rw [← inter_iUnion]
      refine (inter_eq_left.2 fun x hx => ?_).symm
      obtain ⟨T, hT, hxT⟩ := hS hx
      obtain ⟨n, hn⟩ : T ∈ range A := hA ▸ mem_insert_of_mem _ hT
      exact mem_iUnion.2 ⟨n, hn ▸ hxT⟩

/-- Most points have a property if and only if the property is residual in Mathlib's sense. -/
theorem mostPoints_iff (P : X → Prop) : MostPoints P ↔ ∀ᶠ x in residual X, P x := by
  rw [MostPoints, meagre_iff, IsMeagre]
  have : {x | ¬ P x}ᶜ = {x | P x} := by ext x; simp
  rw [this]; rfl

/-- A closed set is nowhere dense if and only if its complement is dense. -/
theorem nowhereDense_closed_iff {A : Set X} (hA : IsClosed A) : NowhereDense A ↔ Dense Aᶜ := by
  rw [nowhereDense_iff, IsNowhereDense, hA.closure_eq, interior_eq_empty_iff_dense_compl]

/-- Subsets of meagre sets are meagre. -/
theorem Meagre.mono {A B : Set X} (h : Meagre B) (hAB : A ⊆ B) : Meagre A :=
  (meagre_iff A).2 (((meagre_iff B).1 h).mono hAB)

/-- The union of countably many meagre sets is meagre. -/
theorem meagre_iUnion {S : ℕ → Set X} (h : ∀ n, Meagre (S n)) : Meagre (⋃ n, S n) :=
  (meagre_iff _).2 (isMeagre_iUnion fun n => (meagre_iff _).1 (h n))

end Words

section Theorem

variable {X : Type*} [MetricSpace X]

/-- A nonempty open set contains a closed ball of positive radius at most `ε`. -/
lemma small_ball {W : Set X} (hW : IsOpen W) (hne : W.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : X × ℝ, 0 < p.2 ∧ p.2 ≤ ε ∧ closedBall p.1 p.2 ⊆ W := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hW x hx
  refine ⟨(x, min ε (δ / 2)), lt_min hε (half_pos hδ), min_le_left _ _, ?_⟩
  exact (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ))).trans h

/-- The choice of the balls in Step 1: each closed ball lies in the open ball before it and in the
next dense open set. -/
lemma exists_balls {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) {G : ℕ → Set X}
    (hG : ∀ n, IsOpen (G n)) (hd : ∀ n, Dense (G n)) :
    ∃ (x : ℕ → X) (r : ℕ → ℝ), (∀ n, 0 < r n) ∧ (∀ n, r n ≤ (1 / 2) ^ (n + 1)) ∧
      closedBall (x 0) (r 0) ⊆ U ∩ G 0 ∧
      ∀ n, closedBall (x (n + 1)) (r (n + 1)) ⊆ ball (x n) (r n) ∩ G (n + 1) := by
  obtain ⟨p, hp0, hp, hpU⟩ := small_ball (hU.inter (hG 0)) ((hd 0).inter_open_nonempty U hU hne)
    (ε := (1 / 2) ^ (0 + 1)) (by positivity)
  have step : ∀ (n : ℕ) (q : {q : X × ℝ // 0 < q.2}), ∃ q' : {q : X × ℝ // 0 < q.2},
      q'.1.2 ≤ (1 / 2) ^ (n + 1 + 1) ∧
        closedBall q'.1.1 q'.1.2 ⊆ ball q.1.1 q.1.2 ∩ G (n + 1) := by
    intro n q
    obtain ⟨q', h0, h1, h2⟩ := small_ball (isOpen_ball.inter (hG (n + 1)))
      ((hd (n + 1)).inter_open_nonempty _ isOpen_ball ⟨q.1.1, mem_ball_self q.2⟩)
      (ε := (1 / 2) ^ (n + 1 + 1)) (by positivity)
    exact ⟨⟨q', h0⟩, h1, h2⟩
  choose next hr hsub using step
  let s : ℕ → {q : X × ℝ // 0 < q.2} := fun n => Nat.rec ⟨p, hp0⟩ next n
  refine ⟨fun n => (s n).1.1, fun n => (s n).1.2, fun n => (s n).2, ?_, hpU, fun n => hsub n (s n)⟩
  rintro (_ | n)
  · exact hp
  · exact hr n (s n)

/-- Step 1, part (a): some point of `U` lies in all `G n`. -/
theorem part_a [CompleteSpace X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) {G : ℕ → Set X}
    (hG : ∀ n, IsOpen (G n)) (hd : ∀ n, Dense (G n)) : ∃ x ∈ U, ∀ n, x ∈ G n := by
  obtain ⟨x, r, hr0, hr, h0, hs⟩ := exists_balls hU hne hG hd
  -- the open balls decrease, so the later centres lie in them
  have anti : Antitone fun n => ball (x n) (r n) := antitone_nat_of_succ_le fun n =>
    ball_subset_closedBall.trans ((hs n).trans inter_subset_left)
  have mem : ∀ n m, n ≤ m → x m ∈ ball (x n) (r n) := fun n m h =>
    anti h (mem_ball_self (hr0 m))
  -- the centres form a Cauchy sequence
  have cau : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0 (fun N => (1 / 2 : ℝ) ^ N) (fun n m N hn hm => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have h1 := mem_ball.1 (mem N n hn)
    have h2 := mem_ball'.1 (mem N m hm)
    have h3 := hr N
    rw [pow_succ] at h3
    linarith [dist_triangle (x n) (x N) (x m)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cau
  -- the limit stays in each closed ball
  have lim : ∀ n, y ∈ closedBall (x n) (r n) := fun n =>
    isClosed_closedBall.mem_of_tendsto hy
      (eventually_atTop.2 ⟨n, fun m hm => ball_subset_closedBall (mem n m hm)⟩)
  refine ⟨y, (h0 (lim 0)).1, ?_⟩
  rintro (_ | n)
  · exact (h0 (lim 0)).2
  · exact (hs n (lim (n + 1))).2

/-- Step 2, part (b): if closed sets cover `U`, one of them contains a nonempty open subset
of `U`. -/
theorem part_b [CompleteSpace X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) {F : ℕ → Set X}
    (hF : ∀ n, IsClosed (F n)) (hc : U ⊆ ⋃ n, F n) :
    ∃ n, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ F n := by
  by_contra hno
  have dense : ∀ n, Dense ((F n)ᶜ ∪ (closure U)ᶜ) := by
    intro n
    rw [dense_iff_inter_open]
    intro V hV hVne
    by_cases h : V ⊆ closure U
    · obtain ⟨v, hv⟩ := hVne
      have hVU : (V ∩ U).Nonempty := mem_closure_iff.1 (h hv) V hV hv
      have : ¬ V ∩ U ⊆ F n := fun hs =>
        hno ⟨n, V ∩ U, hV.inter hU, hVU, inter_subset_right, hs⟩
      obtain ⟨w, hw, hwF⟩ := not_subset.1 this
      exact ⟨w, hw.1, Or.inl hwF⟩
    · obtain ⟨w, hw, hwU⟩ := not_subset.1 h
      exact ⟨w, hw, Or.inr hwU⟩
  obtain ⟨x, hxU, hx⟩ := part_a hU hne
    (fun n => (hF n).isOpen_compl.union isClosed_closure.isOpen_compl) dense
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hc hxU)
  exact (hx n).elim (fun h => h hn) fun h => h (subset_closure hxU)

/-- Step 3, part (c): without isolated points the common points in `U` are not countable. -/
theorem part_c [CompleteSpace X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) {G : ℕ → Set X}
    (hG : ∀ n, IsOpen (G n)) (hd : ∀ n, Dense (G n)) (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    ¬ {x | x ∈ U ∧ ∀ n, x ∈ G n}.Countable := by
  intro hcount
  have hsome : {x | x ∈ U ∧ ∀ n, x ∈ G n}.Nonempty := part_a hU hne hG hd
  obtain ⟨l, hl⟩ := hcount.exists_eq_range hsome
  have dense : ∀ n, Dense (G n \ {l n}) := by
    intro n
    rw [dense_iff_inter_open]
    intro V hV hVne
    have hVG : (V ∩ G n).Nonempty := (hd n).inter_open_nonempty V hV hVne
    have hnot : ¬ V ∩ G n ⊆ {l n} := fun h =>
      hiso (l n) ((hVG.subset_singleton_iff.1 h) ▸ hV.inter (hG n))
    obtain ⟨w, hw, hwl⟩ := not_subset.1 hnot
    exact ⟨w, hw.1, hw.2, hwl⟩
  obtain ⟨y, hyU, hy⟩ := part_a hU hne (fun n => (hG n).sdiff isClosed_singleton) dense
  have : y ∈ range l := hl ▸ (⟨hyU, fun n => (hy n).1⟩ : y ∈ {x | x ∈ U ∧ ∀ n, x ∈ G n})
  obtain ⟨n, hn⟩ := this
  exact (hy n).2 hn.symm

/-- The last sentence: a nonempty open set is not meagre. -/
theorem not_meagre [CompleteSpace X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ Meagre U := by
  rintro ⟨A, hA, hUA⟩
  obtain ⟨n, V, hV, hVne, -, hVA⟩ := part_b hU hne (F := fun n => closure (A n))
    (fun n => isClosed_closure) (hUA.subset.trans (iUnion_mono fun n => subset_closure))
  exact hA n ⟨V, hV, hVne, hVA⟩

/-- `top.most.baire.proof`. Let `X` be a complete metric space and `U` a nonempty open subset.
(a) Some point of `U` lies in all of countably many given dense open sets. (b) If countably many
closed sets cover `U`, one of them contains a nonempty open subset of `U`. (c) If `X` has no
isolated point, the points of `U` in all sets of (a) are not countable. Moreover `U` is not
meagre. -/
theorem baire [CompleteSpace X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    (∀ G : ℕ → Set X, (∀ n, IsOpen (G n)) → (∀ n, Dense (G n)) → ∃ x ∈ U, ∀ n, x ∈ G n) ∧
    (∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → U ⊆ ⋃ n, F n →
      ∃ n, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ F n) ∧
    ((∀ x : X, ¬ IsOpen ({x} : Set X)) →
      ∀ G : ℕ → Set X, (∀ n, IsOpen (G n)) → (∀ n, Dense (G n)) →
        ¬ {x | x ∈ U ∧ ∀ n, x ∈ G n}.Countable) ∧
    ¬ Meagre U :=
  ⟨fun _ hG hd => part_a hU hne hG hd, fun _ hF hc => part_b hU hne hF hc,
    fun hiso _ hG hd => part_c hU hne hG hd hiso, not_meagre hU hne⟩

end Theorem

end Arche.Lessons.Next.N4Most.Baire
