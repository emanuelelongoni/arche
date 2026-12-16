import Arche.Lessons.CountableBase
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy

/-! B 3.10. Construct the balls before assuming completeness. -/
namespace Arche.Baire

open Set Metric Filter
open scoped Topology

universe u v
variable {X : Type u} [MetricSpace X]

/-- One step, including the first when the available open is W itself. -/
theorem fit {U G : Set X} (hu : IsOpen U) (hne : U.Nonempty) (hg : IsOpen G)
    (hd : Dense G) (n : ℕ) :
    ∃ x ∈ U ∩ G, ∃ δ : ℝ, 0 < δ ∧ ball x δ ⊆ U ∩ G ∧
      let r := min (δ/2) (1/(n + 1 : ℝ))
      0 < r ∧ r ≤ 1/(n + 1 : ℝ) ∧ closure (ball x r) ⊆ closedBall x r ∧
      closedBall x r ⊆ U ∩ G := by
  obtain ⟨x, hx⟩ := dense_iff_inter_open.mp hd U hu hne
  obtain ⟨δ, hδ, hfit⟩ := Metric.isOpen_iff.mp (hu.inter hg) x hx
  refine ⟨x, hx, δ, hδ, hfit, lt_min (half_pos hδ) (CountableBase.positive n),
    min_le_right _ _, closure_minimal ball_subset_closedBall isClosed_closedBall, ?_⟩
  intro y hy
  exact hfit (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hδ))))

/-- Keep the open ball available for the next choice. -/
structure Move (X : Type u) where
  centre : X
  radius : ℝ
  positive : 0 < radius

variable {W : Set X} {G : ℕ → Set X} {s : ℕ → Move X}

def Move.region (m : Move X) := ball m.centre m.radius

structure Plan (W : Set X) (G : ℕ → Set X) (s : ℕ → Move X) : Prop where
  small : ∀ n, (s n).radius ≤ 1/(n + 1 : ℝ)
  first : closure (s 0).region ⊆ W ∩ G 0
  next : ∀ n, closure (s (n+1)).region ⊆ (s n).region ∩ G (n+1)

theorem build (hw : IsOpen W) (hne : W.Nonempty) (ho : ∀ n, IsOpen (G n))
    (hd : ∀ n, Dense (G n)) : ∃ s, Plan W G s := by
  have move (n : ℕ) (U : Set X) (hu : IsOpen U) (he : U.Nonempty) :
      ∃ m : Move X, m.radius ≤ 1/(n + 1 : ℝ) ∧ closure m.region ⊆ U ∩ G n := by
    obtain ⟨x, _, δ, _, _, hp, hsmall, hc, hfit⟩ := fit hu he (ho n) (hd n) n
    exact ⟨⟨x, _, hp⟩, hsmall, hc.trans hfit⟩
  let act (n : ℕ) (U : Set X) (hu : IsOpen U) (he : U.Nonempty) :=
    Classical.choose (move n U hu he)
  let step (n : ℕ) (m : Move X) :=
    act (n+1) m.region isOpen_ball ⟨m.centre, mem_ball_self m.positive⟩
  let s (n : ℕ) : Move X := Nat.rec (act 0 W hw hne) step n
  have start := Classical.choose_spec (move 0 W hw hne)
  have later (n : ℕ) := Classical.choose_spec (move (n+1) (s n).region isOpen_ball
    ⟨(s n).centre, mem_ball_self (s n).positive⟩)
  refine ⟨s, ?_, start.2, fun n => (later n).2⟩
  rintro (_|n)
  · exact start.1
  · exact (later n).1

/-- All future centres remain in a single earlier ball. -/
theorem tail (h : Plan W G s) (n i : ℕ) (hi : n ≤ i) :
    (s i).centre ∈ (s n).region := by
  have down : (s i).region ⊆ (s n).region := by
    induction hi with
    | refl => exact Subset.rfl
    | step _ ih =>
      intro y hy
      exact ih ((h.next _ (subset_closure hy)).1)
  exact down (mem_ball_self (s i).positive)

theorem cauchy (h : Plan W G s) : CauchySeq (fun n => (s n).centre) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨n, ?_⟩
  intro i hi j hj
  have left := (mem_ball.mp (tail h n i hi)).trans_le (h.small n)
  have right := (mem_ball.mp (tail h n j hj)).trans_le (h.small n)
  rw [dist_comm] at right
  exact (dist_triangle _ (s n).centre _).trans_lt (by linarith)

/-- A limit, if available, is in every closure. -/
theorem keep (h : Plan W G s) {p : X}
    (hp : Tendsto (fun n => (s n).centre) atTop (𝓝 p)) :
    (∀ n, p ∈ closure (s n).region) ∧ p ∈ W ∩ ⋂ n, G n := by
  have holds (n : ℕ) : p ∈ closure (s n).region :=
    isClosed_closure.mem_of_tendsto hp ((eventually_ge_atTop n).mono fun i hi =>
      subset_closure (tail h n i hi))
  refine ⟨holds, (h.first (holds 0)).1, mem_iInter.mpr ?_⟩
  rintro (_|n)
  · exact (h.first (holds 0)).2
  · exact (h.next n (holds (n+1))).2

theorem sequence [CompleteSpace X] (ho : ∀ n, IsOpen (G n)) (hd : ∀ n, Dense (G n)) :
    Dense (⋂ n, G n) := by
  apply dense_iff_inter_open.mpr
  intro U hu he
  obtain ⟨s, hs⟩ := build hu he ho hd
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchy hs)
  exact ⟨p, (keep hs hp).2⟩

theorem nested [CompleteSpace X] {I : Type v} [Countable I]
    (F : I → Set X) (ho : ∀ i, IsOpen (F i)) (hd : ∀ i, Dense (F i)) :
    Dense (⋂ i, F i) := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    rw [iInter_of_empty]
    exact dense_univ
  | inr h =>
    obtain ⟨e, he⟩ := exists_surjective_nat I
    rw [← he.iInter_comp F]
    exact sequence (G := fun n => F (e n)) (fun n => ho _) (fun n => hd _)

theorem book [CompleteSpace X] {I : Type v} [Countable I]
    (F : I → Set X) (ho : ∀ i, IsOpen (F i)) (hd : ∀ i, Dense (F i)) :
    closure (⋂ i, F i) = univ := dense_iff_closure_eq.mp (nested F ho hd)

/-- Shared local argument on the rational and real lines. -/
theorem puncture {L : Type*} [LinearOrder L] [TopologicalSpace L] [OrderTopology L]
    [DenselyOrdered L] [NoMaxOrder L] [NoMinOrder L] (q : L) :
    IsOpen ({q}ᶜ : Set L) ∧ Dense ({q}ᶜ : Set L) := by
  refine ⟨isOpen_compl_singleton, dense_iff_inter_open.mpr ?_⟩
  rintro U hu ⟨x, hx⟩
  by_cases h : x = q
  · subst x
    obtain ⟨a, b, hab, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    obtain ⟨y, hy, hyb⟩ := exists_between hab.2
    exact ⟨y, sub ⟨hab.1.trans hy, hyb⟩, hy.ne'⟩
  · exact ⟨x, hx, h⟩

theorem avoid {q : ℕ → ℚ} {U : Set ℚ} {t : ℕ → Move ℚ}
    (ht : Plan U (fun n => {q n}ᶜ) t) (n i : ℕ) (hi : n ≤ i) :
    (t i).centre ≠ q n := by
  have hc := subset_closure (tail ht n i hi)
  cases n with
  | zero => exact (ht.first hc).2
  | succ k => exact (ht.next k hc).2

theorem erased (q : ℕ → ℚ) (hq : Function.Surjective q) :
    (⋂ n, ({q n}ᶜ : Set ℚ)) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨n, hn⟩ := hq p
  exact mem_iInter.mp hp n (mem_singleton_iff.mpr hn.symm)

theorem noLimit (q : ℕ → ℚ) (hq : Function.Surjective q) {U : Set ℚ} {t : ℕ → Move ℚ}
    (ht : Plan U (fun n => {q n}ᶜ) t) :
    ¬ ∃ p : ℚ, Tendsto (fun n => (t n).centre) atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  have inside := (keep ht hp).2.2
  rw [erased q hq] at inside
  exact inside

theorem anyList (q : ℕ → ℚ) (hq : Function.Surjective q) :
      (∀ n, IsOpen ({q n}ᶜ : Set ℚ) ∧ Dense ({q n}ᶜ : Set ℚ)) ∧
      (⋂ n, ({q n}ᶜ : Set ℚ)) = ∅ ∧ ¬ Dense (⋂ n, ({q n}ᶜ : Set ℚ)) ∧
      (∃ s : ℕ → Move ℚ, Plan univ (fun n => {q n}ᶜ) s ∧
        CauchySeq (fun n => (s n).centre) ∧
        (∀ n i, n ≤ i → (s i).centre ≠ q n) ∧
        ¬ ∃ p : ℚ, Tendsto (fun n => (s n).centre) atTop (𝓝 p)) ∧
      ¬ CompleteSpace ℚ := by
  have localTest (n : ℕ) := puncture (q n)
  have he := erased q hq
  have hn : ¬ Dense (⋂ n, ({q n}ᶜ : Set ℚ)) := by
    intro hd
    obtain ⟨_, _, hp⟩ := dense_iff_inter_open.mp hd univ isOpen_univ ⟨0, trivial⟩
    rw [he] at hp
    exact hp
  obtain ⟨s, hs⟩ := build (G := fun n => ({q n}ᶜ : Set ℚ)) isOpen_univ ⟨0, trivial⟩
    (fun n => (localTest n).1) (fun n => (localTest n).2)
  have hc := cauchy hs
  have ha := avoid hs
  have hl := noLimit q hq hs
  refine ⟨localTest, he, hn, ⟨s, hs, hc, ha, hl⟩, ?_⟩
  intro complete
  exact hl (cauchySeq_tendsto_of_complete hc)

theorem lost :
    ∃ q : ℕ → ℚ, Function.Surjective q ∧
      (∀ n, IsOpen ({q n}ᶜ : Set ℚ) ∧ Dense ({q n}ᶜ : Set ℚ)) ∧
      (⋂ n, ({q n}ᶜ : Set ℚ)) = ∅ ∧ ¬ Dense (⋂ n, ({q n}ᶜ : Set ℚ)) ∧
      (∃ s : ℕ → Move ℚ, Plan univ (fun n => {q n}ᶜ) s ∧
        CauchySeq (fun n => (s n).centre) ∧
        (∀ n i, n ≤ i → (s i).centre ≠ q n) ∧
        ¬ ∃ p : ℚ, Tendsto (fun n => (s n).centre) atTop (𝓝 p)) ∧
      ¬ CompleteSpace ℚ := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  exact ⟨q, hq, anyList q hq⟩

theorem strip (f : ℕ → ℝ) (a b : ℝ) (h : a < b) :
    ∃ p ∈ Ioo a b, ∀ n, p ≠ f n := by
  have hd := nested (fun n => ({f n}ᶜ : Set ℝ))
    (fun n => (puncture (f n)).1) (fun n => (puncture (f n)).2)
  obtain ⟨p, hp, hall⟩ :=
    dense_iff_inter_open.mp hd (Ioo a b) isOpen_Ioo (exists_between h)
  exact ⟨p, hp, fun n => mem_iInter.mp hall n⟩

end Arche.Baire
