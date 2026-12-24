import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic
/-! # Continuation of solutions of an autonomous differential equation

What step 3 of `ana.control.regulator.proof` takes from the theorem of Picard and Lindelöf: the
length of the time interval depends only on a bound for the starting value, so a solution that stays
bounded on bounded intervals can be continued to `[0,∞)`. -/
open Set Metric
noncomputable section
namespace Arche.Lessons.Control.Continuation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {F : E → E}
  {p : E} {T : ℝ}

/-- `S` solves `S' = F(S)`, `S(0) = p` on `[0,T]`. -/
def Sol (F : E → E) (p : E) (T : ℝ) (S : ℝ → E) : Prop :=
  S 0 = p ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt S (F (S t)) (Icc 0 T) t

omit [ProperSpace E] in
lemma Sol.mono {S : ℝ → E} (h : Sol F p T S) {t : ℝ} (ht : t ≤ T) : Sol F p t S :=
  ⟨h.1, fun s hs => (h.2 s ⟨hs.1, hs.2.trans ht⟩).mono (Icc_subset_Icc le_rfl ht)⟩

omit [ProperSpace E] in
lemma Sol.cont {S : ℝ → E} (h : Sol F p T S) : ContinuousOn S (Icc 0 T) :=
  fun t ht => (h.2 t ht).continuousWithinAt

lemma lip (hF : ContDiff ℝ 1 F) (r : ℝ) : ∃ k, LipschitzOnWith k F (closedBall 0 r) :=
  hF.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 r) (isCompact_closedBall 0 r)

/-- Two solutions agree as long as both exist. -/
lemma unique (hF : ContDiff ℝ 1 F) {S S' : ℝ → E} (h : Sol F p T S) (h' : Sol F p T S') :
    EqOn S S' (Icc 0 T) := by
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn h'.cont
  obtain ⟨k, hk⟩ := lip hF (max a b)
  have right : ∀ {X : ℝ → E}, Sol F p T X → ∀ t ∈ Ico 0 T,
      HasDerivWithinAt X (F (X t)) (Ici t) t := fun hX t ht =>
    ((hX.2 t (Ico_subset_Icc_self ht)).mono (Icc_subset_Icc ht.1 le_rfl)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE ht.2)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => closedBall 0 (max a b))
    (fun _ _ => hk) h.cont (right h)
    (fun t ht => mem_closedBall_zero_iff.mpr ((ha t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)))
    h'.cont (right h')
    (fun t ht => mem_closedBall_zero_iff.mpr ((hb t (Ico_subset_Icc_self ht)).trans (le_max_right _ _)))
    (h.1.trans h'.1.symm)

/-- The length of the interval depends only on a bound for the starting value. -/
lemma extend (hF : ContDiff ℝ 1 F) (r : ℝ) : ∃ d > 0, ∀ (t : ℝ) (S : ℝ → E), 0 ≤ t → Sol F p t S →
    ‖S t‖ ≤ r → ∃ S', Sol F p (t + d) S' := by
  obtain ⟨k, hk⟩ := lip hF (r + 1)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) (r + 1)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  let l : NNReal := ⟨|L| + 1, by positivity⟩
  have hd : 0 < (|L| + 1)⁻¹ := by positivity
  refine ⟨(|L| + 1)⁻¹, hd, fun t S ht hS hr => ?_⟩
  set d := (|L| + 1)⁻¹
  have sub : closedBall (S t) ((1 : NNReal) : ℝ) ⊆ closedBall 0 (r + 1) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; push_cast; linarith)
  have pl : IsPicardLindelof (fun _ => F) (⟨t, le_rfl, by linarith⟩ : Icc t (t + d)) (S t) 1 0 l k :=
    .of_time_independent (fun x hx => (hL x (sub hx)).trans
      ((le_abs_self L).trans (by change |L| ≤ |L| + 1; linarith))) (hk.mono sub) (by
        change (|L| + 1) * max (t + d - t) (t - t) ≤ ((1 : NNReal) : ℝ) - ((0 : NNReal) : ℝ)
        rw [add_sub_cancel_left, sub_self, max_eq_left hd.le]
        simp only [d, NNReal.coe_one, NNReal.coe_zero, sub_zero]
        rw [mul_inv_cancel₀ (by positivity)])
  obtain ⟨a, a0, ha⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change a t = S t at a0
  let S' := fun s => if s ≤ t then S s else a s
  have eL : EqOn S' S (Icc 0 t) := fun s hs => by simp [S', hs.2]
  have eR : EqOn S' a (Icc t (t + d)) := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | lt
    · simp [S', a0]
    · simp [S', not_le.mpr lt]
  have dL : ∀ s ∈ Icc 0 t, HasDerivWithinAt S' (F (S' s)) (Icc 0 t) s := fun s hs => by
    rw [eL hs]; exact (hS.2 s hs).congr eL (eL hs)
  have dR : ∀ s ∈ Icc t (t + d), HasDerivWithinAt S' (F (S' s)) (Icc t (t + d)) s := fun s hs => by
    rw [eR hs]; exact (ha s hs).congr eR (eR hs)
  refine ⟨S', (eL (left_mem_Icc.mpr ht)).trans hS.1, fun s hs => ?_⟩
  rw [← Icc_union_Icc_eq_Icc ht (by linarith : t ≤ t + d)]
  rcases lt_trichotomy s t with lt | rfl | gt
  · refine (dL s ⟨hs.1, lt.le⟩).union ?_
    exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr <| .of_notMem_closure (by
      rw [closure_Icc]; exact fun h => absurd h.1 (not_le.mpr lt))
  · exact (dL s ⟨hs.1, le_rfl⟩).union (dR s ⟨le_rfl, hs.2⟩)
  · refine HasDerivWithinAt.union ?_ (dR s ⟨gt.le, hs.2⟩)
    exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr <| .of_notMem_closure (by
      rw [closure_Icc]; exact fun h => absurd h.2 (not_le.mpr gt))

/-- With a bound for all solutions on parts of `[0,T]` there is a solution on `[0,T]`. -/
lemma upTo (hF : ContDiff ℝ 1 F) (hT : 0 ≤ T)
    (bd : ∃ r, ∀ t ∈ Icc 0 T, ∀ S, Sol F p t S → ‖S t‖ ≤ r) : ∃ S, Sol F p T S := by
  obtain ⟨r, hr⟩ := bd
  obtain ⟨d, hd, ext⟩ := extend (p := p) hF r
  have steps : ∀ k : ℕ, ∃ S, Sol F p (min (k * d) T) S := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => p, rfl, fun t ht => ?_⟩
      have e : t = 0 := le_antisymm (ht.2.trans (by simp [hT])) ht.1
      have : Icc 0 (min (((0:ℕ):ℝ) * d) T) = {t} := by simp [hT, e]
      rw [this]
      exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (.of_subsingleton subsingleton_singleton)
    | succ k ih =>
      obtain ⟨S, hS⟩ := ih
      have m : min (k * d) T ∈ Icc 0 T := ⟨le_min (by positivity) hT, min_le_right _ _⟩
      obtain ⟨S', hS'⟩ := ext _ S m.1 hS (hr _ m S hS)
      refine ⟨S', hS'.mono ?_⟩
      push_cast
      rcases le_total (k * d) T with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge (T / d)
  obtain ⟨S, hS⟩ := steps k
  rw [min_eq_right ((div_le_iff₀ hd).mp hk)] at hS
  exact ⟨S, hS⟩

/-- Solutions that stay bounded on bounded intervals exist on `[0,∞)`. -/
theorem global (hF : ContDiff ℝ 1 F)
    (bd : ∀ T, 0 ≤ T → ∃ r, ∀ t ∈ Icc 0 T, ∀ S, Sol F p t S → ‖S t‖ ≤ r) :
    ∃ S : ℝ → E, S 0 = p ∧ ∀ t, 0 ≤ t → HasDerivWithinAt S (F (S t)) (Ici 0) t := by
  choose X hX using fun N : ℕ => upTo hF (Nat.cast_nonneg N) (bd N (Nat.cast_nonneg N))
  let S := fun t : ℝ => X (⌈t⌉₊) t
  have eq : ∀ N : ℕ, EqOn S (X N) (Icc 0 N) := fun N t ht =>
    unique hF (hX _) ((hX N).mono (Nat.cast_le.mpr (Nat.ceil_le.mpr ht.2))) ⟨ht.1, Nat.le_ceil t⟩
  refine ⟨S, by simp [S, (hX _).1], fun t ht => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have h := ((hX N).2 t ⟨ht, hN.le⟩).congr (eq N) (eq N ⟨ht, hN.le⟩)
  rw [← eq N ⟨ht, hN.le⟩] at h
  refine h.mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hN)] with s h1 h2
  exact ⟨h1, le_of_lt h2⟩

omit [ProperSpace E] in
/-- A solution on `[0,∞)` is one on each `[0,T]`. -/
lemma restrict {S : ℝ → E} (S0 : S 0 = p) (h : ∀ t, 0 ≤ t → HasDerivWithinAt S (F (S t)) (Ici 0) t)
    (T : ℝ) : Sol F p T S := ⟨S0, fun t ht => (h t ht.1).mono Icc_subset_Ici_self⟩

end Arche.Lessons.Control.Continuation
