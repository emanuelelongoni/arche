import Mathlib

namespace Arche.Lessons.Games.UniversalSpace
open TopologicalSpace Set Filter Metric Function CantorScheme PiNat
open scoped Topology ENNReal

noncomputable def scale (n : ℕ) : ℝ := (1/2 : ℝ)^n

lemma shrinking : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {X : Type*} [MetricSpace X]

lemma treeLimit {I : Type} [TopologicalSpace I] [DiscreteTopology I] [CompleteSpace X]
    (D : List I → Set X) (cl : ∀ l, IsClosed (D l)) (ne : ∀ l, (D l).Nonempty)
    (sub : ∀ l i, D (i::l) ⊆ D l)
    (small : ∀ l i, ∀ x ∈ D (i::l), ∀ y ∈ D (i::l), dist x y ≤ scale (l.length+1)) :
    ∃ f : (ℕ → I) → X, Continuous f ∧ ∀ x n, f x ∈ D (res x n) := by
  have anti : ClosureAntitone D := CantorScheme.Antitone.closureAntitone sub cl
  have van : VanishingDiam D := by
    intro x
    have lim := (ENNReal.tendsto_ofReal shrinking)
    rw [ENNReal.ofReal_zero] at lim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    · exact Eventually.of_forall fun _ => bot_le
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ n =>
      apply ediam_le_of_forall_dist_le
      simpa only [res_length,res_succ] using small (res x n) (x n)
  have dom (x : ℕ → I) : x ∈ (inducedMap D).1 := by
    rw [anti.map_of_vanishingDiam van ne]
    trivial
  exact ⟨fun x => (inducedMap D).2 ⟨x,dom x⟩,
    van.map_continuous.comp (continuous_id.subtype_mk dom), fun x n => map_mem ⟨x,dom x⟩ n⟩

abbrev Piece (X : Type*) [MetricSpace X] := {s : Set X // IsClosed s ∧ s.Nonempty}

lemma children [SecondCountableTopology X] [Nonempty X] (s : Piece X) (n : ℕ) :
    ∃ c : ℕ → Piece X, (∀ k, (c k).val ⊆ s.val) ∧
      (∀ k, ∀ x ∈ (c k).val, ∀ y ∈ (c k).val, dist x y ≤ scale (n+1)) ∧
      ∀ x ∈ s.val, ∃ k, x ∈ (c k).val := by
  obtain ⟨u,hu⟩ := exists_dense_seq X
  let r := scale (n+1) / 2
  have pos : 0 < r := by unfold r scale; positivity
  let T := fun i => s.val ∩ closedBall (u i) r
  have cover (x) (hx : x ∈ s.val) : ∃ i, x ∈ T i := by
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hu x r pos
    exact ⟨i,hx,hi.le⟩
  let J := {i // (T i).Nonempty}
  obtain ⟨a,ha⟩ := s.property.2
  obtain ⟨i,hi⟩ := cover a ha
  have : Nonempty J := ⟨⟨i,a,hi⟩⟩
  obtain ⟨v,hv⟩ := exists_surjective_nat J
  refine ⟨fun k => ⟨T (v k), s.property.1.inter isClosed_closedBall, (v k).property⟩,
    fun _ => inter_subset_left, ?_, ?_⟩
  · intro k x hx y hy
    exact (dist_triangle_right x y (u (v k))).trans
      ((add_le_add (mem_closedBall.mp hx.2) (mem_closedBall.mp hy.2)).trans (le_of_eq (add_halves _)))
  intro x hx
  obtain ⟨j,hj⟩ := cover x hx
  obtain ⟨k,hk⟩ := hv ⟨j,x,hj⟩
  exact ⟨k,by change x ∈ T (v k); rw [hk]; exact hj⟩

/-- logic.games.universal-space.proof -/
theorem cert (Y : Type*) [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y] :
    ∃ f : (ℕ → ℕ) → Y, Continuous f ∧ Surjective f := by
  let := upgradeIsCompletelyMetrizable Y
  choose c sub small cover using (children (X := Y))
  let d : List ℕ → Piece Y := List.rec ⟨univ,isClosed_univ,univ_nonempty⟩
    (fun i l p => c p l.length i)
  let D := fun l => (d l).val
  obtain ⟨f,hf,mem⟩ := treeLimit D (fun l => (d l).property.1)
    (fun l => (d l).property.2) (fun l => sub (d l) l.length)
    (fun l => small (d l) l.length)
  refine ⟨f,hf,?_⟩
  intro x
  let S := {l : List ℕ // x ∈ D l}
  choose k hk using fun l : S => cover (d l.val) l.val.length x l.property
  let p : ℕ → S := Nat.rec ⟨[],mem_univ x⟩ (fun _ l => ⟨k l :: l.val,hk l⟩)
  let y := fun n => k (p n)
  have eq (n) : res y n = (p n).val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [res_succ,ih]
  refine ⟨y,dist_le_zero.mp ?_⟩
  apply ge_of_tendsto shrinking
  filter_upwards [eventually_ge_atTop 1] with n hn
  cases n with
  | zero => omega
  | succ n =>
    have h : x ∈ D (res y (n+1)) := by rw [eq]; exact (p (n+1)).property
    simpa! only [res_length] using
      small (d (res y n)) (res y n).length (y n) _ (mem y (n+1)) x h

end Arche.Lessons.Games.UniversalSpace
