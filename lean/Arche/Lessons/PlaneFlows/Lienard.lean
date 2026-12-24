import Arche.Lessons.PlaneFlows.LienardReturn
import Arche.Lessons.PlaneFlows.LimitSets

/-! Liénard's equation: Steps 5 and 6, and the theorem of `ana.plane-flows.lienard.proof`. -/

namespace Arche.Lessons.PlaneFlows.Lienard
open Set Filter Topology Metric
noncomputable section

variable {F : ℝ → ℝ} {a : ℝ} {φ : ℝ → ℝ × ℝ → ℝ × ℝ} {t₁ T : ℝ → ℝ}

lemma ret_pos (A : Arcs F φ t₁ T) {η : ℝ} (e0 : 0 < η) : 0 < ret φ T η := neg_pos.2 (A η e0).yT

lemma ret_lt (H : Flow F φ) (A : Arcs F φ t₁ T) {η η' : ℝ} (e0 : 0 < η) (lt : η < η') :
    ret φ T η < ret φ T η' := neg_lt_neg (pi_lt H (A η e0) (A η' (e0.trans lt)) e0 lt)

/-- Step 5. The map `π` has exactly one fixed point. -/
theorem step5 (h : Friction F a) (H : Flow F φ) (A : Arcs F φ t₁ T) :
    ∃ e > 0, ret φ T e = e ∧ (∀ η, 0 < η → η < e → η < ret φ T η) ∧
      ∀ η, e < η → ret φ T η < η := by
  have low (η) (e0 : 0 < η) (c : (φ (t₁ η) (0, η)).1 ≤ a) : 0 < gn φ T η := by
    have := gain_pos h (A η e0) c
    rw [← gn_eq A e0]; linarith
  obtain ⟨η₀, e0, sm⟩ := small h A
  have p0 : 0 < gn φ T (η₀ / 2) := low _ (half_pos e0) (sm _ (half_pos e0) (half_lt_self e0)).le
  obtain ⟨η₁, h1, n1⟩ := ((eventually_gt_atTop η₀).and
    ((gn_tendsto h H A).eventually_lt_atBot 0)).exists
  obtain ⟨e, he, z⟩ := intermediate_value_Icc' (show η₀ / 2 ≤ η₁ by linarith)
    ((gn_cont h H A).mono fun x hx => (half_pos e0).trans_le hx.1) ⟨n1.le, p0.le⟩
  have ep : 0 < e := (half_pos e0).trans_le he.1
  have ce : a < (φ (t₁ e) (0, e)).1 := by
    by_contra! c
    exact (low e ep c).ne' z
  refine ⟨e, ep, ?_, fun η n0 lt => ?_, fun η lt => ?_⟩
  · have := ret_pos A ep
    simp only [gn] at z
    nlinarith
  · have : 0 < gn φ T η := by
      rcases le_or_gt (φ (t₁ η) (0, η)).1 a with c | c
      · exact low η n0 c
      · exact z ▸ gn_lt h H A n0 lt c
    have p := ret_pos A n0
    simp only [gn] at this
    nlinarith
  · have : gn φ T η < 0 := z ▸ gn_lt h H A ep lt ce
    have p := ret_pos A (ep.trans lt)
    simp only [gn] at this
    nlinarith [ep.trans lt]

/-! Step 6. -/

lemma sgn (H : Flow F φ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (w : ℝ × ℝ) :
    φ t ((-1 : ℝ) ^ n • w) = (-1 : ℝ) ^ n • φ t w := by
  rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e]
  · simp
  · simpa using H.neg ht w

lemma dist_sgn (n : ℕ) (p q : ℝ × ℝ) :
    dist ((-1 : ℝ) ^ n • p) ((-1 : ℝ) ^ n • q) = dist p q := by
  rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e]
  · simp
  · simp only [neg_smul, one_smul, dist_neg_neg]

/-- Half a turn. -/
lemma half (A : Arcs F φ t₁ T) {η : ℝ} (e0 : 0 < η) : φ (T η) (0, η) = -(0, ret φ T η) :=
  Prod.ext (by simpa using (A η e0).xT) (by simp [ret])

/-- The time of the crossing number `n`. -/
def tm (φ : ℝ → ℝ × ℝ → ℝ × ℝ) (T : ℝ → ℝ) (η : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, T ((ret φ T)^[k] η)

section Sequence
variable (A : Arcs F φ t₁ T) {η : ℝ} (e0 : 0 < η)
include A e0

lemma it_pos (n : ℕ) : 0 < (ret φ T)^[n] η := by
  induction n with
  | zero => exact e0
  | succ n ih => rw [Function.iterate_succ_apply']; exact ret_pos A ih

lemma tm_mono : Monotone (tm φ T η) := monotone_nat_of_le_succ fun n => by
  simp only [tm, Finset.sum_range_succ]
  linarith [(A _ (it_pos A e0 n)).T0]

lemma tm_nonneg (n : ℕ) : 0 ≤ tm φ T η n := by
  simpa [tm] using tm_mono A e0 n.zero_le

/-- The crossings of the axis `x = 0`. -/
lemma crossings (H : Flow F φ) (n : ℕ) :
    φ (tm φ T η n) (0, η) = (-1 : ℝ) ^ n • (0, (ret φ T)^[n] η) := by
  induction n with
  | zero => simp [tm, H.zero]
  | succ n ih =>
    have p := it_pos A e0 n
    have : tm φ T η (n + 1) = tm φ T η n + T ((ret φ T)^[n] η) := Finset.sum_range_succ _ _
    rw [this, H.add (tm_nonneg A e0 n) (A _ p).T0.le, ih, sgn H n (A _ p).T0.le, half A p,
      Function.iterate_succ_apply', pow_succ]
    simp
end Sequence

section Limit
variable (h : Friction F a) (H : Flow F φ) (A : Arcs F φ t₁ T) {e : ℝ} (ep : 0 < e)
  (fix : ret φ T e = e) (lo : ∀ η, 0 < η → η < e → η < ret φ T η) (hi : ∀ η, e < η → ret φ T η < η)
include h H A ep fix lo hi

/-- The heights of the crossings converge to the fixed point. -/
lemma heights {η : ℝ} (e0 : 0 < η) : Tendsto (fun n => (ret φ T)^[n] η) atTop (𝓝 e) := by
  have lim {l : ℝ} (l0 : 0 < l) (hl : Tendsto (fun n => (ret φ T)^[n] η) atTop (𝓝 l)) : l = e := by
    have c := ((ret_cont h H A).continuousAt (Ioi_mem_nhds l0)).tendsto.comp hl
    have s := hl.comp (tendsto_add_atTop_nat 1)
    have : ret φ T l = l := tendsto_nhds_unique (c.congr fun n => by
      simp only [Function.comp, Function.iterate_succ_apply']) s
    rcases lt_trichotomy l e with k | k | k
    · exact absurd this (lo l l0 k).ne'
    · exact k
    · exact absurd this (hi l k).ne
  rcases lt_trichotomy η e with k | k | k
  · have b (n) : (ret φ T)^[n] η < e := by
      induction n with
      | zero => exact k
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← fix]
        exact ret_lt H A (it_pos A e0 n) ih
    have m : Monotone fun n => (ret φ T)^[n] η := monotone_nat_of_le_succ fun n => by
      rw [Function.iterate_succ_apply']; exact (lo _ (it_pos A e0 n) (b n)).le
    have bd : BddAbove (range fun n => (ret φ T)^[n] η) := ⟨e, by rintro _ ⟨n, rfl⟩; exact (b n).le⟩
    have t := tendsto_atTop_ciSup m bd
    rwa [lim (e0.trans_le (le_ciSup bd 0)) t] at t
  · subst k
    exact tendsto_const_nhds.congr fun n => (Function.iterate_fixed fix n).symm
  · have b (n) : e < (ret φ T)^[n] η := by
      induction n with
      | zero => exact k
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact fix.symm.trans_lt (ret_lt H A ep ih)
    have m : Antitone fun n => (ret φ T)^[n] η := antitone_nat_of_succ_le fun n => by
      rw [Function.iterate_succ_apply']; exact (hi _ (b n)).le
    have bd : BddBelow (range fun n => (ret φ T)^[n] η) := ⟨e, by rintro _ ⟨n, rfl⟩; exact (b n).le⟩
    have t := tendsto_atTop_ciInf m bd
    rwa [lim (ep.trans_le (le_ciInf fun n => (b n).le)) t] at t

/-- The times of the crossings tend to `∞`. -/
lemma times {η : ℝ} (e0 : 0 < η) : Tendsto (tm φ T η) atTop atTop := by
  have Tp := (A e ep).T0
  have c := ((time_cont h H A).continuousAt (Ioi_mem_nhds ep)).tendsto.comp
    (heights h H A ep fix lo hi e0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (c.eventually_const_lt (half_lt_self Tp))
  have low (n : ℕ) : n * (T e / 2) ≤ tm φ T η (N + n) := by
    induction n with
    | zero => simpa using tm_nonneg A e0 N
    | succ n ih =>
      have : tm φ T η (N + (n + 1)) = tm φ T η (N + n) + T ((ret φ T)^[N + n] η) :=
        Finset.sum_range_succ _ _
      have k := hN (N + n) (by omega)
      simp only [Function.comp] at k
      rw [this]; push_cast; linarith
  have : Tendsto (fun n => tm φ T η (n + N)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos Tp))
    rw [add_comm]; exact low n
  exact (tendsto_add_atTop_iff_nat N).1 this

omit lo hi in
/-- The orbit through `(0, e)` is closed, compact and symmetric. -/
lemma orbit : ClosedOrbit (field F) univ ((fun t => φ t (0, e)) '' Ici 0) ∧
    IsCompact ((fun t => φ t (0, e)) '' Ici 0) ∧
    ∀ (n : ℕ) (t : ℝ), 0 ≤ t → (-1 : ℝ) ^ n • φ t (0, e) ∈ (fun t => φ t (0, e)) '' Ici 0 := by
  have Tp := (A e ep).T0
  have hf := half A ep
  rw [fix] at hf
  have back : φ (T e + T e) (0, e) = (0, e) := by
    rw [H.add Tp.le Tp.le, hf, H.neg Tp.le, hf, neg_neg]
  have ne : field F (φ 0 (0, e)) ≠ 0 := fun k => by
    have := congrArg Prod.fst k
    simp [field, H.zero, h.zero] at this
    exact ep.ne' this
  have co := (H.sol (0, e)).closedOrbit isOpen_univ H.smooth ordConnected_Ici (s := 0)
    (t := T e + T e) self_mem_Ici (add_pos Tp Tp).le (add_pos Tp Tp)
    (by simp only [H.zero, back]) ne
  refine ⟨co, ?_, fun n t ht => ?_⟩
  · obtain ⟨x, sx, ⟨P, P0, per⟩, -, eq⟩ := co
    rw [eq]
    have cx : Continuous x := continuousOn_univ.1 sx.continuousOn
    exact Function.Periodic.compact_of_continuous per P0.ne' cx
  · rcases neg_one_pow_eq_or ℝ n with k | k <;> rw [k]
    · exact ⟨t, ht, by simp⟩
    · refine ⟨T e + t, add_nonneg Tp.le ht, ?_⟩
      simp only
      rw [H.add Tp.le ht, hf, H.neg ht]; simp

/-- Step 6 for a start on the positive half of the axis `x = 0`. -/
lemma limit {η : ℝ} (e0 : 0 < η) :
    omega (fun t => φ t (0, η)) = (fun t => φ t (0, e)) '' Ici 0 := by
  obtain ⟨-, cpt, sym⟩ := orbit h H A ep fix
  have hh := heights h H A ep fix lo hi e0
  have ht := times h H A ep fix lo hi e0
  apply Subset.antisymm
  · intro y hy
    rw [LimitSets.mem_omega] at hy
    rw [← cpt.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε ε0
    have T1 : 0 ≤ T e + 1 := by linarith [(A e ep).T0]
    obtain ⟨δ, d0, near⟩ := H.near (0, e) T1 (half_pos ε0)
    have c := ((time_cont h H A).continuousAt (Ioi_mem_nhds ep)).tendsto.comp hh
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hh δ d0).and
      (c.eventually_lt_const (lt_add_one (T e))))
    obtain ⟨t, Nt, hyt⟩ := hy (ε / 2) (half_pos ε0) (tm φ T η N)
    have ex : ∃ n, t < tm φ T η n := (ht.eventually_gt_atTop t).exists
    classical
    obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun k => by
      have := Nat.find_spec ex
      rw [k] at this
      exact absurd (this.trans_le (tm_mono A e0 N.zero_le)) Nt.not_gt
    have n1 := Nat.find_spec ex
    have n2 : tm φ T η n ≤ t := not_lt.1 (Nat.find_min ex (by omega))
    rw [hn] at n1
    have Nn : N ≤ n := by
      by_contra! k
      exact absurd (n1.trans_le (tm_mono A e0 k)) Nt.not_gt
    have e1 : tm φ T η (n + 1) = tm φ T η n + T ((ret φ T)^[n] η) := Finset.sum_range_succ _ _
    obtain ⟨k1, k2⟩ := hN n Nn
    simp only [Function.comp] at k2
    have r0 : 0 ≤ t - tm φ T η n := by linarith
    have hφ : φ t (0, η) = (-1 : ℝ) ^ n • φ (t - tm φ T η n) (0, (ret φ T)^[n] η) := by
      rw [← sgn H n r0, ← crossings A e0 H, ← H.add (tm_nonneg A e0 n) r0, add_sub_cancel]
    refine ⟨_, sym n (t - tm φ T η n) r0, ?_⟩
    have := near (0, (ret φ T)^[n] η) (by rw [dist_axis]; exact k1) _ ⟨r0, by linarith⟩
    rw [← dist_sgn n, ← hφ] at this
    calc dist y _ ≤ dist y (φ t (0, η)) + dist (φ t (0, η)) _ := dist_triangle _ _ _
      _ < ε := by rw [dist_comm y]; linarith
  · rintro _ ⟨s, hs, rfl⟩
    have hs : 0 ≤ s := hs
    rw [LimitSets.mem_omega]
    intro ε ε0 S
    obtain ⟨δ, d0, near⟩ := H.near (0, e) hs ε0
    have two : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_id.const_mul_atTop' two_pos
    obtain ⟨m, m1, m2⟩ := ((two.eventually (Metric.tendsto_nhds.1 hh δ d0)).and
      (two.eventually (ht.eventually_ge_atTop S))).exists
    refine ⟨tm φ T η (2 * m) + s, by linarith, ?_⟩
    simp only
    rw [H.add (tm_nonneg A e0 _) hs, crossings A e0 H, pow_mul]
    simp only [even_two, Even.neg_pow, one_pow, one_smul]
    exact near _ (by rw [dist_axis]; exact m1) s ⟨hs, le_rfl⟩
end Limit

/-- Steps 1 and 2. Each solution except `0` meets the positive half of the axis `x = 0`. -/
lemma reach (h : Friction F a) (H : Flow F φ) (A : Arcs F φ t₁ T) {w : ℝ × ℝ} (hw : w ≠ 0) :
    ∃ s, 0 ≤ s ∧ ∃ η, 0 < η ∧ φ s w = (0, η) := by
  -- from the negative half
  have neg {s : ℝ} (hs : 0 ≤ s) {v : ℝ × ℝ} (v1 : (φ s v).1 = 0) (v2 : (φ s v).2 < 0) :
      ∃ s, 0 ≤ s ∧ ∃ η, 0 < η ∧ φ s v = (0, η) := by
    have p : 0 < -(φ s v).2 := neg_pos.2 v2
    have e : φ s v = -(0, -(φ s v).2) := Prod.ext (by simpa using v1) (by simp)
    refine ⟨s + T (-(φ s v).2), add_nonneg hs (A _ p).T0.le, _, ret_pos A p, ?_⟩
    rw [H.add hs (A _ p).T0.le]
    nth_rw 2 [e]
    rw [H.neg (A _ p).T0.le, half A p, neg_neg]
  rcases lt_trichotomy w.1 0 with k | k | k
  · obtain ⟨S, S0, x, y⟩ := step1' h (H.sol (-w)) (by rw [H.zero]; simpa using k)
    simp only [H.neg S0.le, Prod.fst_neg, Prod.snd_neg, neg_eq_zero] at x y
    exact ⟨S, S0.le, (φ S w).2, by linarith, Prod.ext x rfl⟩
  · rcases lt_trichotomy w.2 0 with l | l | l
    · exact neg le_rfl (by rw [H.zero]; exact k) (by rw [H.zero]; exact l)
    · exact absurd (Prod.ext k l) hw
    · exact ⟨0, le_rfl, w.2, l, by rw [H.zero]; exact Prod.ext k rfl⟩
  · obtain ⟨S, S0, x, y⟩ := step1' h (H.sol w) (by rw [H.zero]; exact k)
    exact neg S0.le x y

lemma omega_shift (H : Flow F φ) {s : ℝ} (hs : 0 ≤ s) (w : ℝ × ℝ) :
    omega (fun t => φ t w) = omega (fun t => φ t (φ s w)) := by
  ext y
  simp only [LimitSets.mem_omega]
  constructor <;> intro h ε ε0 S
  · obtain ⟨t, t1, t2⟩ := h ε ε0 (max S 0 + s)
    have : 0 ≤ t - s := by linarith [le_max_right S 0]
    exact ⟨t - s, by linarith [le_max_left S 0], by rwa [← H.add hs this, add_sub_cancel]⟩
  · obtain ⟨t, t1, t2⟩ := h ε ε0 (max S 0)
    exact ⟨s + t, by linarith [le_max_left S 0],
      by rwa [H.add hs ((le_max_right S 0).trans t1)]⟩

/-- A closed orbit is the limit set of each of its solutions. -/
lemma omega_periodic {x : ℝ → ℝ × ℝ} (cx : Continuous x) {P : ℝ} (P0 : 0 < P)
    (per : ∀ t, x (t + P) = x t) : omega x = range x := by
  have per' : Function.Periodic x P := per
  apply Subset.antisymm
  · exact LimitSets.subset (per'.compact_of_continuous P0.ne' cx).isClosed fun t _ => ⟨t, rfl⟩
  · rintro _ ⟨t, rfl⟩
    rw [LimitSets.mem_omega]
    intro ε ε0 S
    obtain ⟨n, hn⟩ := exists_nat_gt ((S - t) / P)
    rw [div_lt_iff₀ P0] at hn
    refine ⟨t + n * P, by linarith, ?_⟩
    rw [per'.nat_mul n t, dist_self]; exact ε0

/-- The equation `x'' + F'(x) x' + x = 0` and the system, with `v = x'` and `y = v + F(x)`. -/
lemma equation (cF : ContDiff ℝ 1 F) {x v : ℝ → ℝ} {J : Set ℝ}
    (hx : ∀ t ∈ J, HasDerivWithinAt x (v t) J t) :
    IsSol (field F) univ (fun t => (x t, v t + F (x t))) J ↔
      ∀ t ∈ J, HasDerivWithinAt v (-(deriv F (x t) * v t) - x t) J t := by
  have dF (t) (ht : t ∈ J) : HasDerivWithinAt (fun t => F (x t)) (deriv F (x t) * v t) J t :=
    ((cF.differentiable (by simp)) (x t)).hasDerivAt.comp_hasDerivWithinAt t (hx t ht)
  constructor
  · intro h t ht
    have := (hasDerivWithinAt_snd (h t ht).2).sub (dF t ht)
    refine (this.congr_deriv (by simp only [field]; ring)).congr_of_eventuallyEq_of_mem
      (Eventually.of_forall fun s => by simp) ht
  · intro h t ht
    refine ⟨trivial, ((hx t ht).prodMk ((h t ht).add (dF t ht))).congr_deriv ?_⟩
    simp only [field]; congr 1 <;> ring

/-- `ana.plane-flows.lienard`, with the proof `ana.plane-flows.lienard.proof`. The third condition
is not used. The last part is the remark on the equation `x'' + F'(x) x' + x = 0`. -/
theorem lienard {F : ℝ → ℝ} (cF : ContDiff ℝ 1 F) (odd : ∀ x, F (-x) = -F x) {a : ℝ} (a0 : 0 < a)
    (neg : ∀ x, 0 < x → x < a → F x < 0) (pos : ∀ x, a < x → 0 < F x)
    (mono : MonotoneOn F (Ici a)) (_lim : Tendsto F atTop atTop) :
    (∃ γ, ClosedOrbit (field F) univ γ ∧ (∀ γ', ClosedOrbit (field F) univ γ' → γ' = γ) ∧
      ∀ w : ℝ × ℝ, w ≠ (0, 0) → (∃ z, IsSol (field F) univ z (Ici 0) ∧ z 0 = w) ∧
        ∀ z, IsSol (field F) univ z (Ici 0) → z 0 = w → omega z = γ) ∧
    ∀ (x v : ℝ → ℝ) (J : Set ℝ), (∀ t ∈ J, HasDerivWithinAt x (v t) J t) →
      (IsSol (field F) univ (fun t => (x t, v t + F (x t))) J ↔
        ∀ t ∈ J, HasDerivWithinAt v (-(deriv F (x t) * v t) - x t) J t) := by
  refine ⟨?_, fun x v J hx => equation cF hx⟩
  have h : Friction F a := ⟨cF, odd, a0, neg, pos, mono⟩
  obtain ⟨φ, H⟩ := h.flow
  have ex : ∀ η, ∃ t₁ T, 0 < η → Arc F (fun t => φ t (0, η)) η t₁ T := fun η => by
    by_cases e0 : 0 < η
    · obtain ⟨t₁, T, B⟩ := step1 h (H.sol (0, η)) e0 (H.zero _)
      exact ⟨t₁, T, fun _ => B⟩
    · exact ⟨0, 0, fun k => absurd k e0⟩
  choose t₁ T A using ex
  have A : Arcs F φ t₁ T := A
  obtain ⟨e, ep, fix, lo, hi⟩ := step5 h H A
  have main (z : ℝ → ℝ × ℝ) (hz : IsSol (field F) univ z (Ici 0)) (h0 : z 0 ≠ 0) :
      omega z = (fun t => φ t (0, e)) '' Ici 0 := by
    have : omega z = omega fun t => φ t (z 0) := by
      ext y
      simp only [LimitSets.mem_omega]
      constructor <;> intro h ε ε0 S <;> obtain ⟨t, t1, t2⟩ := h ε ε0 (max S 0) <;>
        have t0 := (le_max_right S 0).trans t1 <;> refine ⟨t, (le_max_left S 0).trans t1, ?_⟩
      · rwa [← H.unique hz t0]
      · rwa [H.unique hz t0]
    obtain ⟨s, s0, η, e0, hs⟩ := reach h H A h0
    rw [this, omega_shift H s0, hs]
    exact limit h H A ep fix lo hi e0
  refine ⟨_, (orbit h H A ep fix).1, ?_, fun w hw => ⟨h.exists w, fun z hz z0 =>
    main z hz (by rw [z0]; exact hw)⟩⟩
  rintro γ' ⟨x, sx, ⟨P, P0, per⟩, ⟨s, t, st⟩, rfl⟩
  have cx : Continuous x := continuousOn_univ.1 sx.continuousOn
  rw [← omega_periodic cx P0 per]
  refine main x (sx.mono (subset_univ _)) fun k => ?_
  have := sx.ne_zero isOpen_univ H.smooth ordConnected_univ (mem_univ s) (mem_univ t) st (mem_univ 0)
  rw [k] at this
  exact this (by simp [field, h.zero])
end
end Arche.Lessons.PlaneFlows.Lienard
