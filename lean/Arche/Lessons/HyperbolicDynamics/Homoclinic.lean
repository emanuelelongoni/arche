import Arche.Lessons.HyperbolicDynamics.Hartman
import Arche.Lessons.HyperbolicDynamics.HomoclinicOperators

/-! # Transverse homoclinic points -/

namespace Arche.Lessons.HyperbolicDynamics.Homoclinic

open Filter Topology BoundedContinuousFunction Metric HomoclinicOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The homoclinic orbit -/

/-- The point `q k = Fᵏ(q)` for an integer `k`. -/
def orb {E : Type*} (F : Equiv.Perm E) (q : E) (k : ℤ) : E := (F ^ k) q

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem orb_succ (F : Equiv.Perm E) (q : E) (k : ℤ) : orb F q (k + 1) = F (orb F q k) := by
  rw [orb, add_comm, zpow_one_add]; rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem orb_nat (F : Equiv.Perm E) (q : E) (n : ℕ) : orb F q n = F^[n] q := by
  rw [orb, zpow_natCast, Equiv.Perm.iterate_eq_pow]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem orb_neg (F : Equiv.Perm E) (q : E) (n : ℕ) : orb F q (-n) = F.symm^[n] q := by
  rw [orb, zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.iterate_eq_pow]; rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem eq_orb (F : Equiv.Perm E) (y : ℤ → E) (hy : ∀ k, y (k + 1) = F (y k)) (k : ℤ) :
    y k = orb F (y 0) k := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [hy, ih, orb_succ]
  | pred k ih =>
    apply F.injective
    rw [← hy, ← orb_succ, sub_add_cancel, ih]

omit [NormedSpace ℝ E] in
theorem orb_continuous (F : Equiv.Perm E) (h : Continuous F) (h' : Continuous F.symm) (k : ℤ) :
    Continuous fun z => orb F z k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp only [orb_nat]; exact h.iterate n
  · simp only [orb_neg]; exact h'.iterate n

omit [NormedSpace ℝ E] in
/-- The points `q k` are near `0` for large `|k|`. -/
theorem orb_far (F : Equiv.Perm E) (q : E) (h1 : Tendsto (fun k : ℕ => F^[k] q) atTop (𝓝 0))
    (h2 : Tendsto (fun k : ℕ => F.symm^[k] q) atTop (𝓝 0)) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| → orb F q k ∈ U := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1.eventually_mem hU).and (h2.eventually_mem hU))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [orb_nat]; exact (hN n (by simpa using hk)).1
  · rw [orb_neg]; exact (hN n (by simpa using hk)).2

omit [NormedSpace ℝ E] in
theorem orb_cofinite (F : Equiv.Perm E) (q : E) (h1 : Tendsto (fun k : ℕ => F^[k] q) atTop (𝓝 0))
    (h2 : Tendsto (fun k : ℕ => F.symm^[k] q) atTop (𝓝 0)) :
    Tendsto (orb F q) cofinite (𝓝 0) := by
  intro U hU
  obtain ⟨N, hN⟩ := orb_far F q h1 h2 hU
  refine (Set.finite_Ioo (-(N : ℤ)) N).subset fun k hk => ?_
  by_contra hcon
  refine hk (hN k ?_)
  rw [Set.mem_Ioo, ← abs_lt] at hcon
  exact not_lt.1 hcon

/-! ## Step 1 for the homoclinic orbit -/

/-- Step 1: a bounded solution of `v (k + 1) = DF (q k) (v k)` is zero, by the transversality. -/
theorem injective_orb [FiniteDimensional ℝ E] (F : Equiv.Perm E) (hF : ContDiff ℝ 1 F)
    (hF' : ContDiff ℝ 1 F.symm) (A : E ≃L[ℝ] E) (hA : Hyperbolic A) (q : E)
    (trans : ∀ v, Tendsto (fun k : ℕ => fderiv ℝ F^[k] q v) atTop (𝓝 0) →
      Tendsto (fun k : ℕ => fderiv ℝ F.symm^[k] q v) atTop (𝓝 0) → v = 0)
    (a : X (E →L[ℝ] E)) (ha : ∀ k, a k = fderiv ℝ F (orb F q k))
    (hat : Tendsto a cofinite (𝓝 (A : E →L[ℝ] E))) : Function.Injective (L a) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hrec (k : ℤ) : v (k + 1) = a k (v k) := by
    have : v (k + 1) - a k (v k) = 0 := DFunLike.congr_fun hv k
    exact sub_eq_zero.1 this
  have hd (y : E) : HasFDerivAt F (fderiv ℝ F y) y := (hF.differentiable one_ne_zero y).hasFDerivAt
  have hd' (y : E) : HasFDerivAt F.symm (fderiv ℝ F.symm y) y :=
    (hF'.differentiable one_ne_zero y).hasFDerivAt
  -- `v k = DFᵏ(q) v 0`
  have hpos (n : ℕ) : HasFDerivAt F^[n] (fderiv ℝ F^[n] q) q ∧ v n = fderiv ℝ F^[n] q (v 0) := by
    induction n with
    | zero => exact ⟨by simpa using (hasFDerivAt_id q), by simp⟩
    | succ n ih =>
      have h1 : HasFDerivAt F^[n + 1] ((fderiv ℝ F (F^[n] q)).comp (fderiv ℝ F^[n] q)) q := by
        rw [Function.iterate_succ']; exact (hd _).comp q ih.1
      refine ⟨h1.differentiableAt.hasFDerivAt, ?_⟩
      rw [h1.fderiv, Nat.cast_succ, hrec, ha, orb_nat, ih.2]; rfl
  have hneg (n : ℕ) : HasFDerivAt F.symm^[n] (fderiv ℝ F.symm^[n] q) q ∧
      v (-n) = fderiv ℝ F.symm^[n] q (v 0) := by
    induction n with
    | zero => exact ⟨by simpa using (hasFDerivAt_id q), by simp⟩
    | succ n ih =>
      have h1 : HasFDerivAt F.symm^[n + 1]
          ((fderiv ℝ F.symm (F.symm^[n] q)).comp (fderiv ℝ F.symm^[n] q)) q := by
        rw [Function.iterate_succ']; exact (hd' _).comp q ih.1
      refine ⟨h1.differentiableAt.hasFDerivAt, ?_⟩
      rw [h1.fderiv]
      change _ = fderiv ℝ F.symm (F.symm^[n] q) (fderiv ℝ F.symm^[n] q (v 0))
      rw [← ih.2, show (-(n : ℤ)) = -((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring, hrec, ha]
      set p := orb F q (-((n + 1 : ℕ) : ℤ))
      have h2 : F.symm^[n] q = F p := by
        rw [← orb_neg, ← orb_succ]; congr 1; push_cast; ring
      rw [h2]
      have h3 := (hd' (F p)).comp p (hd p)
      have h4 : F.symm ∘ F = id := funext F.symm_apply_apply
      rw [h4] at h3
      exact (DFunLike.congr_fun (h3.unique (hasFDerivAt_id p)) _).symm
  -- the coefficients tend to `A`
  have hb : ∃ C, ∀ k : ℕ, ‖v k‖ ≤ C := ⟨‖v‖, fun k => v.norm_coe_le_norm _⟩
  have hsmall (f : ℕ → ℤ) (hf : Function.Injective f) (g : ℕ → ℤ) :
      Tendsto (fun n => (a (f n) - (A : E →L[ℝ] E)) (v (g n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖a (f n) - (A : E →L[ℝ] E)‖ * ‖v‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1
        (hat.comp (Nat.cofinite_eq_atTop ▸ hf.tendsto_cofinite))).mul_const ‖v‖
      simpa using this
    exact squeeze_zero_norm (fun n => ContinuousLinearMap.le_of_opNorm_le_of_le _ le_rfl
      (v.norm_coe_le_norm _)) h1
  have t1 : Tendsto (fun n : ℕ => v n) atTop (𝓝 0) := by
    refine tendsto_zero A hA _ hb ((hsmall (fun n => n) Nat.cast_injective (fun n => n)).congr
      fun n => ?_)
    change a n (v n) - A (v n) = _
    rw [Nat.cast_succ, hrec]
  have t2 : Tendsto (fun n : ℕ => v (-n)) atTop (𝓝 0) := by
    refine tendsto_zero_symm A hA _ ⟨‖v‖, fun k => v.norm_coe_le_norm _⟩ ?_
    have h1 := ((A.symm.continuous.tendsto 0).comp (hsmall (fun n => -((n + 1 : ℕ) : ℤ))
      (fun m n h => by simpa using h) (fun n => -((n + 1 : ℕ) : ℤ)))).neg
    rw [map_zero, neg_zero] at h1
    refine h1.congr fun n => ?_
    have h2 : v (-(n : ℤ)) = a (-((n + 1 : ℕ) : ℤ)) (v (-((n + 1 : ℕ) : ℤ))) := by
      rw [← hrec]; congr 1; push_cast; ring
    rw [h2]
    change -(A.symm (a _ _ - A _)) = _
    rw [map_sub, A.symm_apply_apply, neg_sub]
  have h0 : v 0 = 0 := trans (v 0) (t1.congr fun n => (hpos n).2) (t2.congr fun n => (hneg n).2)
  ext k
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [(hpos n).2, h0, map_zero]; rfl
  · rw [(hneg n).2, h0, map_zero]; rfl

/-! ## Step 2: orbits that are put together -/

/-- The number of the block of length `2 N + 1` that contains `k`. -/
def blk (N : ℕ) (k : ℤ) : ℤ := (k + N) / (2 * N + 1)

theorem blk_iff (N : ℕ) (k j : ℤ) : blk N k = j ↔ |k - (2 * N + 1) * j| ≤ N := by
  have h0 : (0 : ℤ) < 2 * N + 1 := by positivity
  rw [blk, Int.ediv_eq_iff_of_pos h0, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem blk_spec (N : ℕ) (k : ℤ) : |k - (2 * N + 1) * blk N k| ≤ N := (blk_iff N k _).1 rfl

/-- The approximate orbit that belongs to the sequence `s` of symbols. -/
def approx (Q : ℤ → E) (N : ℕ) (s : ℤ → Bool) (k : ℤ) : E :=
  if s (blk N k) then Q (k - (2 * N + 1) * blk N k) else 0

omit [NormedSpace ℝ E] in
theorem approx_shift (Q : ℤ → E) (N : ℕ) (s : ℤ → Bool) (k : ℤ) :
    approx Q N (fun j => s (j + 1)) k = approx Q N s (k + (2 * N + 1)) := by
  have h : blk N (k + (2 * N + 1)) = blk N k + 1 := by
    rw [blk_iff]; convert blk_spec N k using 2; ring
  rw [approx, approx, h]
  congr 2; ring

omit [NormedSpace ℝ E] in
theorem approx_centre (Q : ℤ → E) (N : ℕ) (s : ℤ → Bool) (j : ℤ) :
    approx Q N s ((2 * N + 1) * j) = if s j then Q 0 else 0 := by
  have h : blk N ((2 * N + 1) * j) = j := by rw [blk_iff]; simp
  rw [approx, h, sub_self]

omit [NormedSpace ℝ E] in
/-- Step 2: the error is zero inside a block and small at its end. -/
theorem approx_error (F : Equiv.Perm E) (hF0 : F 0 = 0) (q : E) (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (h1 : ‖orb F q (N + 1)‖ ≤ τ / 2) (h2 : ‖orb F q (-N)‖ ≤ τ / 2) (s : ℤ → Bool) (k : ℤ) :
    ‖F (approx (orb F q) N s k) - approx (orb F q) N s (k + 1)‖ ≤ τ := by
  have h := abs_le.1 (blk_spec N k)
  rcases h.2.lt_or_eq with h3 | h3
  · have h4 : blk N (k + 1) = blk N k := by rw [blk_iff, abs_le]; constructor <;> linarith
    have h5 : F (approx (orb F q) N s k) = approx (orb F q) N s (k + 1) := by
      rw [approx, approx, h4]
      split_ifs
      · rw [← orb_succ]; congr 1; ring
      · exact hF0
    rw [h5, sub_self, norm_zero]; exact hτ
  · have h4 : blk N (k + 1) = blk N k + 1 := by rw [blk_iff, abs_le]; constructor <;> linarith
    have h5 : ‖F (approx (orb F q) N s k)‖ ≤ τ / 2 := by
      rw [approx]
      split_ifs
      · rw [← orb_succ, h3]; exact h1
      · rw [hF0, norm_zero]; linarith
    have h6 : ‖approx (orb F q) N s (k + 1)‖ ≤ τ / 2 := by
      rw [approx, h4]
      split_ifs
      · rw [show k + 1 - (2 * N + 1) * (blk N k + 1) = -N by linarith]; exact h2
      · rw [norm_zero]; linarith
    exact (norm_sub_le _ _).trans (by linarith)

/-! ## Steps 3 to 5 -/

/-- Step 5: the coding. The assumption `hy` is the result of Step 4. The set `O` contains all points
at a distance of at most `ρ` from an approximate orbit, so it contains the orbits of all points of
`Λ`. -/
theorem coding [FiniteDimensional ℝ E] (F : Equiv.Perm E) (hFc : Continuous F)
    (hFc' : Continuous F.symm) (hF0 : F 0 = 0) (q : E) (N : ℕ) {ρ B : ℝ} (hρ : 0 < ρ)
    (hρq : 2 * ρ < ‖q‖) (hB : ∀ k, ‖orb F q k‖ ≤ B) (O : Set E)
    (hO : ∀ s k z, ‖z - approx (orb F q) N s k‖ ≤ ρ → z ∈ O)
    (hy : ∀ s, ∃ y : ℤ → E, ((∀ k, y (k + 1) = F (y k)) ∧
      ∀ k, ‖y k - approx (orb F q) N s k‖ ≤ ρ) ∧ ∀ y' : ℤ → E, (∀ k, y' (k + 1) = F (y' k)) →
      (∀ k, ‖y' k - approx (orb F q) N s k‖ ≤ ρ) → y' = y) :
    ∃ Λ : Set E, IsCompact Λ ∧ 0 ∈ Λ ∧ F^[2 * N + 1] '' Λ = Λ ∧
      (∀ p ∈ Λ, ∀ k : ℕ, F^[k] p ∈ O ∧ F.symm^[k] p ∈ O) ∧ ∃ π : (ℤ → Bool) ≃ₜ Λ,
      (∀ s, (π (fun k => s (k + 1)) : E) = F^[2 * N + 1] (π s)) ∧
      ∀ k : ℕ, 1 ≤ k → 2 ^ k ≤ {p : E | F^[(2 * N + 1) * k] p = p}.encard := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hxB (s : ℤ → Bool) (k : ℤ) : ‖approx (orb F q) N s k‖ ≤ B := by
    rw [approx]; split_ifs
    · exact hB _
    · simpa using hB0
  choose Y hY hYu using hy
  let p (s : ℤ → Bool) : E := Y s 0
  have hYo (s k) : Y s k = orb F (p s) k := eq_orb F (Y s) (hY s).1 k
  -- the shift
  have hsh (s : ℤ → Bool) : p (fun k => s (k + 1)) = F^[2 * N + 1] (p s) := by
    have h1 := hYu (fun k => s (k + 1)) (fun k => Y s (k + (2 * N + 1)))
      (fun k => by rw [← (hY s).1]; congr 1; ring)
      (fun k => by rw [approx_shift]; exact (hY s).2 _)
    have h2 : p (fun k => s (k + 1)) = Y s (0 + (2 * N + 1)) := (congrFun h1 0).symm
    rw [h2, hYo, ← orb_nat]; congr 1; push_cast; ring
  -- injectivity
  have hinj : Function.Injective p := by
    intro s s' h
    funext j
    have h1 := (hY s).2 ((2 * N + 1) * j)
    have h2 := (hY s').2 ((2 * N + 1) * j)
    rw [hYo, approx_centre] at h1 h2
    rw [← h] at h2
    have h0 : orb F q 0 = q := rfl
    rw [h0] at h1 h2
    set z := orb F (p s) ((2 * N + 1) * j)
    by_contra hne
    have h3 : ‖q‖ ≤ 2 * ρ := by
      cases hs : s j <;> cases hs' : s' j
      · exact absurd (hs.trans hs'.symm) hne
      · simp only [hs, hs', Bool.false_eq_true, ite_false, ite_true, sub_zero] at h1 h2
        have := norm_sub_le z (z - q)
        rw [sub_sub_cancel] at this; linarith
      · simp only [hs, hs', Bool.false_eq_true, ite_false, ite_true, sub_zero] at h1 h2
        have := norm_sub_le z (z - q)
        rw [sub_sub_cancel] at this; linarith
      · exact absurd (hs.trans hs'.symm) hne
    linarith
  -- continuity: the graph is closed and the values lie in a compact set
  have hpr := FiniteDimensional.proper_real E
  have hpb (s) : p s ∈ closedBall (0 : E) (B + ρ) := by
    rw [mem_closedBall_zero_iff]
    have := norm_add_le (approx (orb F q) N s 0) (Y s 0 - approx (orb F q) N s 0)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add (hxB s 0) ((hY s).2 0))
  have hcont : Continuous p := by
    have : CompactSpace (closedBall (0 : E) (B + ρ)) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    let p' (s : ℤ → Bool) : closedBall (0 : E) (B + ρ) := ⟨p s, hpb s⟩
    have hgr : p'.graph = ⋂ k : ℤ, {z : (ℤ → Bool) × closedBall (0 : E) (B + ρ) |
        ‖orb F (z.2 : E) k - approx (orb F q) N z.1 k‖ ≤ ρ} := by
      ext ⟨s, z⟩
      simp only [Function.mem_graph, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro rfl k
        change ‖orb F (p s) k - _‖ ≤ ρ
        rw [← hYo]; exact (hY s).2 k
      · intro h
        have := hYu s (fun k => orb F z k) (fun k => orb_succ F z k) h
        exact Subtype.ext (congrFun this 0).symm
    have hcl : IsClosed p'.graph := by
      rw [hgr]
      refine isClosed_iInter fun k => isClosed_le ?_ continuous_const
      refine (((orb_continuous F hFc hFc' k).comp
        (continuous_subtypeVal.comp continuous_snd)).sub ?_).norm
      exact (continuous_of_discreteTopology (f := fun b : Bool =>
        if b then orb F q (k - (2 * N + 1) * blk N k) else 0)).comp
        ((continuous_apply (blk N k)).comp continuous_fst)
    exact continuous_subtypeVal.comp (continuous_of_isClosed_graph hcl)
  have hemb : IsClosedEmbedding p := hcont.isClosedEmbedding hinj
  refine ⟨Set.range p, isCompact_range hcont, ⟨fun _ => false, ?_⟩, ?_, ?_,
    hemb.isEmbedding.toHomeomorph, hsh, fun k hk => ?_⟩
  · -- the sequence of zeros belongs to the fixed point
    have := hYu (fun _ => false) (fun _ => 0) (fun _ => hF0.symm)
      (fun k => by simpa [approx] using hρ.le)
    exact (congrFun this 0).symm
  · ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨_, hsh s⟩
    · rintro ⟨s, rfl⟩
      refine ⟨_, ⟨fun k => s (k - 1), rfl⟩, ?_⟩
      rw [← hsh]; simp
  · -- the orbit of `p s` is `Y s`, which stays near the approximate orbit
    rintro _ ⟨s, rfl⟩ k
    have h (j : ℤ) : orb F (p s) j ∈ O := hO s j _ (by rw [← hYo]; exact (hY s).2 j)
    exact ⟨orb_nat F (p s) k ▸ h k, orb_neg F (p s) k ▸ h (-k)⟩
  · -- periodic sequences
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
    let w (c : Fin k → Bool) (j : ℤ) : Bool :=
      c ⟨(j % k).toNat, by have := Int.emod_lt_of_pos j hk0; have := Int.emod_nonneg j hk0.ne'; omega⟩
    have hw : Function.Injective w := by
      intro c c' h
      funext i
      have h1 := congrFun h (i : ℤ)
      have h2 : ((i : ℤ) % k).toNat = i := by
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)]; simp
      simpa only [w, h2] using h1
    have hit (n : ℕ) (s : ℤ → Bool) : F^[(2 * N + 1) * n] (p s) = p (fun j => s (j + n)) := by
      induction n generalizing s with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, ← hsh, ih]
        congr 1; funext j; push_cast; congr 1; ring
    have hsub : Set.range (fun c => p (w c)) ⊆ {z : E | F^[(2 * N + 1) * k] z = z} := by
      rintro _ ⟨c, rfl⟩
      change F^[(2 * N + 1) * k] (p (w c)) = p (w c)
      rw [hit]
      congr 1; funext j
      simp only [w, Int.add_emod_right]
    refine le_trans ?_ (Set.encard_le_encard hsub)
    have hpw : Function.Injective fun c => p (w c) := hinj.comp hw
    rw [← Set.image_univ, hpw.encard_image, Set.encard_univ]
    simp

/-- `top.hyperbolic-dynamics.homoclinic.proof`. `F` is a bijection of `E = ℝⁿ` that is continuously
differentiable together with its inverse, `A` is its derivative at the fixed point `0`, and `q` is
a transverse homoclinic point. The space of sequences carries the product topology. `O` is an open
set that contains `0` and the whole orbit of `q`; then `M` and `Λ` can be chosen such that the whole
orbit of every point of `Λ` lies in `O`. For `O = univ` this is no restriction. -/
theorem homoclinic [FiniteDimensional ℝ E] (F : E ≃ E) (hF : ContDiff ℝ 1 F)
    (hF' : ContDiff ℝ 1 F.symm) (hF0 : F 0 = 0) (A : E ≃L[ℝ] E)
    (hA : HasFDerivAt F (A : E →L[ℝ] E) 0) (hyp : Hyperbolic A) (q : E) (hq : q ≠ 0)
    (hq1 : Tendsto (fun k : ℕ => F^[k] q) atTop (𝓝 0))
    (hq2 : Tendsto (fun k : ℕ => F.symm^[k] q) atTop (𝓝 0))
    (trans : ∀ v, Tendsto (fun k : ℕ => fderiv ℝ F^[k] q v) atTop (𝓝 0) →
      Tendsto (fun k : ℕ => fderiv ℝ F.symm^[k] q v) atTop (𝓝 0) → v = 0)
    (O : Set E) (hO : IsOpen O) (hO0 : (0 : E) ∈ O)
    (hOq : ∀ k : ℕ, F^[k] q ∈ O ∧ F.symm^[k] q ∈ O) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ Λ : Set E, IsCompact Λ ∧ 0 ∈ Λ ∧ F^[M] '' Λ = Λ ∧
      (∀ p ∈ Λ, ∀ k : ℕ, F^[k] p ∈ O ∧ F.symm^[k] p ∈ O) ∧
      ∃ π : (ℤ → Bool) ≃ₜ Λ, (∀ s, (π (fun k => s (k + 1)) : E) = F^[M] (π s)) ∧
        ∀ k : ℕ, 1 ≤ k → 2 ^ k ≤ {p : E | F^[M * k] p = p}.encard := by
  have := FiniteDimensional.completeSpace ℝ E
  have hpr := FiniteDimensional.proper_real E
  let Q := orb F q
  have hQt : Tendsto Q cofinite (𝓝 0) := orb_cofinite F q hq1 hq2
  obtain ⟨B, hB⟩ : ∃ B, ∀ k, ‖Q k‖ ≤ B := by
    obtain ⟨B, hB⟩ := hQt.norm.bddAbove_range_of_cofinite
    exact ⟨B, fun k => hB ⟨k, rfl⟩⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hdc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn hdc.continuousOn
  -- the derivatives of `F` along a bounded sequence
  let der (x : ℤ → E) (hx : ∀ k, ‖x k‖ ≤ B) : X (E →L[ℝ] E) :=
    .ofNormedAddCommGroup (fun k => fderiv ℝ F (x k)) continuous_of_discreteTopology D
      fun k => hD _ (mem_closedBall_zero_iff.2 (hx k))
  have hD0 : fderiv ℝ F 0 = A := hA.fderiv
  -- Step 1
  let a₀ := der Q hB
  have ha₀ : Tendsto a₀ cofinite (𝓝 (A : E →L[ℝ] E)) := by
    rw [← hD0]; exact (hdc.tendsto 0).comp hQt
  obtain ⟨C₁, hC₁, hg₁⟩ := exists_good (bijective_of_injective A hyp a₀ ha₀
    (injective_orb F hF hF' A hyp q trans a₀ (fun _ => rfl) ha₀))
  obtain ⟨C₂, hC₂, hg₂⟩ := exists_good (const_bijective A hyp)
  let C₀ := max C₁ C₂
  have hC₀ : 1 ≤ C₀ := hC₁.trans (le_max_left _ _)
  have hC₀' : 0 < C₀ := by linarith
  -- the points at a distance of at most `ρ'` from the closed orbit of `q` lie in `O`
  have hKO : insert 0 (Set.range Q) ⊆ O := by
    refine Set.insert_subset hO0 (Set.range_subset_iff.2 fun k => ?_)
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact (congrArg (· ∈ O) (orb_nat F q n)).mpr (hOq n).1
    · exact (congrArg (· ∈ O) (orb_neg F q n)).mpr (hOq n).2
  obtain ⟨ρ', hρ', hρO⟩ :=
    hQt.isCompact_insert_range_of_cofinite.exists_cthickening_subset_open hO hKO
  -- the radius `ρ`
  obtain ⟨δ, hδ, hδF⟩ := Hartman.uniform_approx (f := F) (f' := fderiv ℝ F) (R' := B) (R := B + 1)
    (by linarith) hdc.continuousOn (fun y _ => (hF.differentiable one_ne_zero y).hasFDerivAt)
    (η := 1 / (2 * (8 * C₀))) (by positivity)
  have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hq
  let ρ := min δ (min (‖q‖ / 4) ρ')
  have hρ : 0 < ρ := lt_min hδ (lt_min (by positivity) hρ')
  have hρδ : ρ ≤ δ := min_le_left _ _
  have hρ4 : ρ ≤ ‖q‖ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρρ' : ρ ≤ ρ' := (min_le_right _ _).trans (min_le_right _ _)
  have hρq : 2 * ρ < ‖q‖ := by linarith
  -- the length of the blocks
  let η := 1 / (16 * C₀)
  have hη : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := orb_far F q hq1 hq2 (U := {y | ‖fderiv ℝ F y - A‖ ≤ η / 2}) (by
    have h1 : Tendsto (fun y => ‖fderiv ℝ F y - A‖) (𝓝 0) (𝓝 0) := by
      have := (hdc.tendsto 0).sub_const (A : E →L[ℝ] E) |>.norm
      simpa [hD0] using this
    exact h1.eventually_le_const (half_pos hη))
  let τ := ρ / (2 * (8 * C₀))
  have hτ : 0 < τ := by positivity
  obtain ⟨N₂, hN₂⟩ := orb_far F q hq1 hq2 (closedBall_mem_nhds 0 (half_pos hτ))
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (2 / η)
  let N := max (2 * N₁) (max N₂ N₃)
  have hNN₁ : 2 * N₁ ≤ N := le_max_left _ _
  have hNN₂ : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNN₃ : N₃ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hxB (s : ℤ → Bool) (k : ℤ) : ‖approx Q N s k‖ ≤ B := by
    rw [approx]; split_ifs
    · exact hB _
    · simpa using hB0
  -- Step 3
  have hgood (s : ℤ → Bool) : Good (der (approx Q N s) (hxB s)) (8 * C₀) := by
    let b (j : ℤ) : X (E →L[ℝ] E) :=
      if s j then der (fun k => Q (k - (2 * N + 1) * j)) (fun k => hB _)
      else .const ℤ (A : E →L[ℝ] E)
    have hbk (j k : ℤ) : b j k = fderiv ℝ F (if s j then Q (k - (2 * N + 1) * j) else 0) := by
      simp only [b]; split_ifs
      · rfl
      · exact hD0.symm
    have hclose (c : Bool) (i : ℤ) (hi : (N₁ : ℤ) ≤ |i|) :
        ‖fderiv ℝ F (if c then Q i else 0) - A‖ ≤ η / 2 := by
      split_ifs
      · exact hN₁ i hi
      · rw [hD0, sub_self, norm_zero]; positivity
    refine patch (M := 2 * N + 1) (by omega) hC₀ hη.le _ b (fun j => ?_) (fun j k h => ?_) ?_
    · simp only [b]; split_ifs
      · exact (hg₁.mono (le_max_left _ _)).translate ((2 * N + 1) * j) fun k => rfl
      · exact hg₂.mono (le_max_right _ _)
    · change ‖fderiv ℝ F (approx Q N s k) - b j k‖ ≤ η
      rw [hbk, approx]
      by_cases hj : blk N k = j
      · rw [hj, sub_self, norm_zero]; exact hη.le
      -- otherwise both indices are far from the centres of their blocks
      have hM0 : (0 : ℝ) < (2 * N + 1 : ℕ) := by positivity
      have h1 : 4 * |k - (2 * N + 1) * j| < 3 * (2 * N + 1) := by
        have h2 := abs_lt_of_χ_ne h
        have h3 : (k : ℝ) / (2 * N + 1 : ℕ) - j = (k - (2 * N + 1 : ℕ) * j) / (2 * N + 1 : ℕ) := by
          field_simp
        rw [h3, abs_div, abs_of_pos hM0, div_lt_iff₀ hM0] at h2
        have h4 : (4 : ℝ) * |(k : ℝ) - (2 * N + 1 : ℕ) * j| < 3 * (2 * N + 1 : ℕ) := by linarith
        push_cast at h4
        exact_mod_cast h4
      have h2 := blk_spec N k
      have h5 : (N : ℤ) < |k - (2 * N + 1) * j| := not_le.1 fun h6 => hj ((blk_iff N k j).2 h6)
      have h6 : (2 * N + 1 : ℤ) ≤ |k - (2 * N + 1) * j| + |k - (2 * N + 1) * blk N k| := by
        have h7 : (1 : ℤ) ≤ |blk N k - j| := Int.one_le_abs (sub_ne_zero.2 hj)
        have h8 : |(2 * N + 1 : ℤ) * (blk N k - j)| = (2 * N + 1) * |blk N k - j| := by
          rw [abs_mul, abs_of_pos (by positivity)]
        have h9 := abs_sub (k - (2 * N + 1) * j) (k - (2 * N + 1) * blk N k)
        rw [show k - (2 * N + 1) * j - (k - (2 * N + 1) * blk N k) =
          (2 * N + 1 : ℤ) * (blk N k - j) by ring, h8] at h9
        nlinarith
      have h7 := hclose (s (blk N k)) (k - (2 * N + 1) * blk N k) (by omega)
      have h8 := hclose (s j) (k - (2 * N + 1) * j) (by omega)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (A : E →L[ℝ] E) _).trans ?_
      rw [norm_sub_rev (A : E →L[ℝ] E)]
      linarith
    · have h1 : (2 : ℝ) / (2 * N + 1 : ℕ) ≤ η := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hη] at hN₃
        have h2 : (N₃ : ℝ) ≤ (2 * N + 1 : ℕ) := by exact_mod_cast (by omega : N₃ ≤ 2 * N + 1)
        nlinarith
      have h2 : C₀ * (η + η) = 1 / 8 := by simp only [η]; field_simp; norm_num
      rw [← h2]
      gcongr
  -- Step 4
  have hy (s : ℤ → Bool) := exists_orbit F (approx Q N s) (der (approx Q N s) (hxB s))
    (C := 8 * C₀) (by positivity) hρ (hgood s)
    (fun k v v' hv hv' => (hδF _ (mem_closedBall_zero_iff.2 (hxB s k))).2 v v'
      (hv.trans hρδ) (hv'.trans hρδ))
    (approx_error F hF0 q N hτ.le
      (mem_closedBall_zero_iff.1 (hN₂ _ (by rw [abs_of_nonneg (by positivity)]; omega)))
      (mem_closedBall_zero_iff.1 (hN₂ _ (by rw [abs_neg, Nat.abs_cast]; omega))) s)
  -- Step 5
  have hnear (s : ℤ → Bool) (k : ℤ) (z : E) (hz : ‖z - approx Q N s k‖ ≤ ρ) : z ∈ O := by
    have hK : approx Q N s k ∈ insert 0 (Set.range Q) := by
      rw [approx]; split_ifs
      · exact .inr ⟨_, rfl⟩
      · exact .inl rfl
    exact hρO (mem_cthickening_of_dist_le _ _ _ _ hK (by rw [dist_eq_norm]; exact hz.trans hρρ'))
  exact ⟨2 * N + 1, by omega,
    coding F hF.continuous hF'.continuous hF0 q N hρ hρq hB O hnear hy⟩

end Arche.Lessons.HyperbolicDynamics.Homoclinic
