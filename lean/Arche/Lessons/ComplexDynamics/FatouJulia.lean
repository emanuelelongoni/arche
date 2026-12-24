import Mathlib
import Arche.Lessons.Conformal.Montel

/-! Shared definitions on the iteration of complex polynomials (normal at a point, iterates,
the filled Julia set, the Julia set) and the theorem of Fatou and Julia on them. -/

open Set Metric Filter Topology Polynomial
namespace Arche.Lessons.ComplexDynamics.FatouJulia

/-- The functions `F 0, F 1, …` converge to `∞` uniformly on `V`: for every bound `M`, all but
finitely many of them satisfy `M ≤ |F k|` on the whole of `V`. For a closed disc this says that
the minimum of `|F k|` on `V` tends to `∞`. -/
def ToInfinity (F : ℕ → ℂ → ℂ) (V : Set ℂ) : Prop :=
  ∀ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ V, M ≤ ‖F k z‖

/-- The sequence `F` of functions on `U` is normal at `a`: there is a closed disc in `U` with the
centre `a` and a positive radius such that every subsequence has a further subsequence that
converges uniformly on the disc to a function with values in `ℂ`, or uniformly to `∞`. -/
def NormalAt (F : ℕ → ℂ → ℂ) (U : Set ℂ) (a : ℂ) : Prop :=
  ∃ r > 0, closedBall a r ⊆ U ∧ ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ((∃ g : ℂ → ℂ, TendstoUniformlyOn (fun k => F (φ (ψ k))) g atTop (closedBall a r)) ∨
      ToInfinity (fun k => F (φ (ψ k))) (closedBall a r))

/-- The `n`-th iterate of the polynomial `P`, as a function; `iter P 0` is the identity. -/
noncomputable def iter (P : ℂ[X]) (n : ℕ) : ℂ → ℂ := (fun w => P.eval w)^[n]

/-- The filled Julia set `K(P)`: the points with a bounded orbit. -/
def filled (P : ℂ[X]) : Set ℂ := {z | ∃ M : ℝ, ∀ n, ‖iter P n z‖ ≤ M}

/-- The Julia set `J(P)`: the boundary of the filled Julia set. -/
noncomputable def julia (P : ℂ[X]) : Set ℂ := frontier (filled P)

/-- The `k`-th iterate of `P` as a polynomial. -/
noncomputable def power (P : ℂ[X]) (k : ℕ) : ℂ[X] := P.comp^[k] X

variable {P : ℂ[X]} {F : ℕ → ℂ → ℂ} {U : Set ℂ} {a : ℂ} {R : ℝ}

@[simp] lemma iter_zero (z : ℂ) : iter P 0 z = z := rfl

lemma iter_succ (n : ℕ) (z : ℂ) : iter P (n+1) z = P.eval (iter P n z) :=
  Function.iterate_succ_apply' _ _ _

lemma iter_succ' (n : ℕ) (z : ℂ) : iter P (n+1) z = iter P n (P.eval z) := rfl

lemma iter_add (m n : ℕ) (z : ℂ) : iter P (m+n) z = iter P m (iter P n z) :=
  Function.iterate_add_apply _ _ _ _

lemma iter_diff (n : ℕ) : Differentiable ℂ (iter P n) := by
  induction n with
  | zero => exact differentiable_id
  | succ n h => exact h.comp P.differentiable

lemma power_eval (k : ℕ) (z : ℂ) : (power P k).eval z = iter P k z := by
  simp [power, iter, iterate_comp_eval]

lemma iter_power (k n : ℕ) (z : ℂ) : iter (power P k) n z = iter P (k*n) z := by
  have e : (fun w => (power P k).eval w) = iter P k := funext (power_eval k)
  unfold iter at e ⊢
  rw [e, Function.iterate_mul]

lemma NormalAt.mono {V : Set ℂ} (h : NormalAt F U a) (s : U ⊆ V) : NormalAt F V a := by
  obtain ⟨r, hr, hs, h⟩ := h
  exact ⟨r, hr, hs.trans s, h⟩

/-- A sequence of holomorphic functions with one bound on an open set is normal there. -/
lemma normal_of_bounded (o : IsOpen U) (d : ∀ n, DifferentiableOn ℂ (F n) U) {M : ℝ}
    (b : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ M) (ha : a ∈ U) : NormalAt F U a := by
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds ha)
  refine ⟨r, hr, hs, fun φ _ => ?_⟩
  obtain ⟨ψ, g, hψ, -, h⟩ := Conformal.Montel.montel (f := fun n => F (φ n)) o (fun n => d _)
    (fun c s _ hc => ⟨M, fun n z hz => b _ z (hc hz)⟩)
  exact ⟨ψ, hψ, .inl ⟨g, h a r hs⟩⟩

/-! ### Step 1 -/

lemma radius (hd : 2 ≤ P.natDegree) : ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → 2*‖z‖ ≤ ‖P.eval z‖ := by
  have hq : 0 < P.divX.degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_divX_eq_natDegree_tsub_one]; omega
  have t := P.divX.tendsto_norm_atTop hq (tendsto_norm_cobounded_atTop (E := ℂ))
  obtain ⟨r, hr⟩ := hasBasis_cobounded_norm.eventually_iff.mp (t.eventually_ge_atTop 3)
  refine ⟨max (r+1) (‖P.coeff 0‖+1), lt_max_of_lt_right (by positivity), fun z hz => ?_⟩
  have h3 : 3 ≤ ‖P.divX.eval z‖ := hr.2 (by
    rw [mem_ofPred_eq]
    linarith [le_max_left (r+1) (‖P.coeff 0‖+1)])
  have hc : ‖P.coeff 0‖ ≤ ‖z‖ := by linarith [le_max_right (r+1) (‖P.coeff 0‖+1)]
  have e : P.eval z = z * P.divX.eval z - (-P.coeff 0) := by
    have := congrArg (eval z) (X_mul_divX_add P)
    rw [eval_add, eval_mul, eval_X, eval_C] at this
    rw [← this]
    ring
  rw [e]
  have := norm_sub_norm_le (z * P.divX.eval z) (-P.coeff 0)
  rw [norm_mul, norm_neg] at this
  nlinarith [norm_nonneg z]

lemma grows (h0 : 0 < R) (hR : ∀ z : ℂ, R ≤ ‖z‖ → 2*‖z‖ ≤ ‖P.eval z‖) {w : ℂ} (hw : R ≤ ‖w‖)
    (n : ℕ) : 2^n*R ≤ ‖iter P n w‖ := by
  induction n with
  | zero => simpa
  | succ n h =>
    have one : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have := hR _ (le_trans (by nlinarith) h)
    rw [iter_succ, pow_succ]
    linarith

lemma escape {V : Set ℂ} {m : ℕ} (h0 : 0 < R)
    (hR : ∀ z : ℂ, R ≤ ‖z‖ → 2*‖z‖ ≤ ‖P.eval z‖) (h : ∀ z ∈ V, R ≤ ‖iter P m z‖) :
    ToInfinity (iter P) V := by
  intro M
  have t : Tendsto (fun n : ℕ => (2:ℝ)^n*R) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const h0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (t.eventually_ge_atTop M)
  filter_upwards [eventually_ge_atTop (N+m)] with n hn z hz
  rw [show n = (n-m)+m by omega, iter_add]
  exact (hN _ (by omega)).trans (grows h0 hR (h z hz) _)

lemma ToInfinity.unbounded {z : ℂ} {V : Set ℂ} (h : ToInfinity (iter P) V) (hz : z ∈ V) :
    z ∉ filled P := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := (h (M+1)).exists
  linarith [hn z hz, hM n]

lemma filled_eq (h0 : 0 < R) (hR : ∀ z : ℂ, R ≤ ‖z‖ → 2*‖z‖ ≤ ‖P.eval z‖) :
    filled P = {z | ∀ n, ‖iter P n z‖ ≤ R} := by
  ext z
  refine ⟨fun hz n => ?_, fun h => ⟨R, h⟩⟩
  by_contra! hn
  exact (escape (V := {z}) (m := n) h0 hR (by simpa using hn.le)).unbounded rfl hz

lemma compact_filled (hd : 2 ≤ P.natDegree) : IsCompact (filled P) := by
  obtain ⟨R, h0, hR⟩ := radius hd
  rw [filled_eq h0 hR]
  refine (isCompact_closedBall (0:ℂ) R).of_isClosed_subset ?_ fun z hz => by simpa using hz 0
  rw [ofPred_forall]
  exact isClosed_iInter fun n => isClosed_le (iter_diff n).continuous.norm continuous_const

lemma uniform_escape (hd : 2 ≤ P.natDegree) {z : ℂ} (hz : z ∉ filled P) :
    ∃ r > 0, ToInfinity (iter P) (closedBall z r) := by
  obtain ⟨R, h0, hR⟩ := radius hd
  rw [filled_eq h0 hR, mem_ofPred_eq] at hz
  push Not at hz
  obtain ⟨m, hm⟩ := hz
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_lt continuous_const (iter_diff (P := P) m).continuous.norm).mem_nhds hm)
  exact ⟨r, hr, escape (m := m) h0 hR fun w hw => (hs hw).le⟩

lemma solve (hd : 2 ≤ P.natDegree) (c : ℂ) : ∃ z, P.eval z = c := by
  have : 0 < (P - C c).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_sub_C]; omega
  obtain ⟨z, hz⟩ := Complex.exists_root this
  exact ⟨z, by simpa [sub_eq_zero] using hz⟩

lemma filled_nonempty (hd : 2 ≤ P.natDegree) : (filled P).Nonempty := by
  have : 0 < (P - X).degree := by
    rw [← natDegree_pos_iff_degree_pos, natDegree_sub_eq_left_of_natDegree_lt]
    · omega
    · rw [natDegree_X]; omega
  obtain ⟨z, hz⟩ := Complex.exists_root this
  have fix : P.eval z = z := by simpa [sub_eq_zero] using hz
  refine ⟨z, ‖z‖, fun n => ?_⟩
  exact (congrArg norm (Function.iterate_fixed fix n)).le

lemma preimage_filled : (fun z => P.eval z) ⁻¹' filled P = filled P := by
  ext z
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max M ‖z‖, fun n => ?_⟩
    cases n with
    | zero => exact le_max_right _ _
    | succ n => exact (hM n).trans (le_max_left _ _)
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => hM (n+1)⟩

/-! ### Step 2 -/

lemma julia_sub (hd : 2 ≤ P.natDegree) : julia P ⊆ filled P :=
  (compact_filled hd).isClosed.frontier_subset

lemma normal_off (hd : 2 ≤ P.natDegree) (h : a ∉ julia P) :
    NormalAt (fun n => iter P (n+1)) univ a := by
  by_cases ha : a ∈ filled P
  · have hi : a ∈ interior (filled P) := by
      by_contra hi
      exact h ⟨subset_closure ha, hi⟩
    obtain ⟨R, h0, hR⟩ := radius hd
    refine (normal_of_bounded (M := R) isOpen_interior
      (fun n => (iter_diff (n+1)).differentiableOn) (fun n z hz => ?_) hi).mono (subset_univ _)
    have := interior_subset hz
    rw [filled_eq h0 hR] at this
    exact this _
  · obtain ⟨r, hr, hi⟩ := uniform_escape hd ha
    refine ⟨r, hr, subset_univ _, fun φ hφ => ⟨id, strictMono_id, .inr fun M => ?_⟩⟩
    exact ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop).eventually (hi M)

lemma not_normal (hd : 2 ≤ P.natDegree) (h : a ∈ julia P) :
    ¬ NormalAt (fun n => iter P (n+1)) univ a := by
  rintro ⟨r, hr, -, H⟩
  obtain ⟨ψ, hψ, ⟨g, hg⟩ | hi⟩ := H id strictMono_id
  · have hc : a ∈ closure (filled P)ᶜ := by rw [closure_compl]; exact h.2
    obtain ⟨w, hw, hwr⟩ := Metric.mem_closure_iff.mp hc r hr
    have wb : w ∈ closedBall a r := by rw [mem_closedBall, dist_comm]; exact hwr.le
    obtain ⟨s, hs, esc⟩ := uniform_escape hd hw
    have t := (hg.tendsto_at wb).norm
    have t' : ∀ᶠ k in atTop, ‖g w‖+1 ≤ ‖iter P (id (ψ k)+1) w‖ :=
      ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop).eventually
        ((esc (‖g w‖+1)).mono fun _ h => h w (mem_closedBall_self hs.le))
    obtain ⟨k, h1, h2⟩ := (t'.and (t.eventually_lt_const (lt_add_one _))).exists
    linarith
  · obtain ⟨M, hM⟩ := julia_sub hd h
    obtain ⟨k, hk⟩ := (hi (M+1)).exists
    linarith [hk a (mem_closedBall_self hr.le), hM (id (ψ k)+1)]

/-! ### Step 3 -/

lemma open_map (hd : 2 ≤ P.natDegree) : IsOpenMap (fun z => P.eval z) := by
  have an : AnalyticOnNhd ℂ (fun z => P.eval z) univ :=
    P.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  rcases an.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
  · obtain ⟨x, hx⟩ := solve hd (w+1)
    exact absurd ((hw x trivial).symm.trans hx) (by simp)
  · exact fun s hs => h s (subset_univ _) hs

-- A disc around `z` goes to a neighbourhood of `P z`, so points outside are near both or neither.
lemma preimage_julia (hd : 2 ≤ P.natDegree) :
    (fun z => P.eval z) ⁻¹' julia P = julia P := by
  have near (z : ℂ) : P.eval z ∈ closure (filled P)ᶜ ↔ z ∈ closure (filled P)ᶜ := by
    simp only [mem_closure_iff_nhds]
    constructor
    · intro h t ht
      obtain ⟨_, ⟨x, hx, rfl⟩, hn⟩ := h _ ((open_map hd).image_mem_nhds ht)
      exact ⟨x, hx, fun hk => hn (by rwa [← preimage_filled] at hk)⟩
    · intro h t ht
      obtain ⟨x, hx, hn⟩ := h _ (P.continuous.continuousAt.preimage_mem_nhds ht)
      exact ⟨P.eval x, hx, fun hk => hn (by rwa [← preimage_filled])⟩
  have mem (z : ℂ) : z ∈ julia P ↔ z ∈ filled P ∧ z ∈ closure (filled P)ᶜ := by
    rw [julia, frontier_eq_closure_inter_closure, (compact_filled hd).isClosed.closure_eq]; rfl
  ext z
  rw [mem_preimage, mem, mem, near]
  exact and_congr_left' (Set.ext_iff.mp preimage_filled z)

lemma julia_nonempty (hd : 2 ≤ P.natDegree) : (julia P).Nonempty := by
  by_contra! h
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr h) with e | e
  · exact (filled_nonempty hd).ne_empty e
  · have := (compact_filled hd).isBounded
    rw [e] at this
    exact NoncompactSpace.noncompact_univ (isCompact_of_isClosed_isBounded isClosed_univ this)

lemma filled_power {k : ℕ} (hk : 1 ≤ k) : filled (power P k) = filled P := by
  ext z
  constructor
  · rintro ⟨M, hM⟩
    have b (j : ℕ) : ∃ B, ∀ w ∈ closedBall (0:ℂ) M, ‖iter P j w‖ ≤ B :=
      (isCompact_closedBall _ _).exists_bound_of_continuousOn (iter_diff j).continuous.continuousOn
    choose B hB using b
    refine ⟨∑ j ∈ Finset.range k, |B j|, fun n => ?_⟩
    rw [← Nat.mod_add_div n k, iter_add, ← iter_power]
    calc _ ≤ B (n % k) := hB _ _ (by simpa using hM _)
      _ ≤ |B (n % k)| := le_abs_self _
      _ ≤ _ := Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.mod_lt _ hk))
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => by rw [iter_power]; exact hM _⟩

/-- ana.complex-dynamics.fatou-julia.proof. Parts (a), (b) and (c): outside a large disc the orbits
escape, the Julia set is the set of the points where the iterates `P, P², …` are not normal, and
it is compact, not empty, completely invariant and the same for `P` and its iterates. -/
theorem fatou_julia (P : ℂ[X]) (hd : 2 ≤ P.natDegree) :
    ((∃ R > 0, (∀ z : ℂ, R ≤ ‖z‖ → 2*‖z‖ ≤ ‖P.eval z‖) ∧
        filled P = {z | ∀ n, ‖iter P n z‖ ≤ R}) ∧
      IsCompact (filled P) ∧ (filled P).Nonempty ∧
      (fun z => P.eval z) ⁻¹' filled P = filled P ∧
      ∀ z ∉ filled P, ∃ r > 0, ToInfinity (iter P) (closedBall z r)) ∧
    julia P = {a | ¬ NormalAt (fun n => iter P (n+1)) univ a} ∧
    (IsCompact (julia P) ∧ (julia P).Nonempty ∧ (fun z => P.eval z) '' julia P = julia P ∧
      (fun z => P.eval z) ⁻¹' julia P = julia P ∧ ∀ k ≥ 1, julia (power P k) = julia P) := by
  refine ⟨⟨?_, compact_filled hd, filled_nonempty hd, preimage_filled,
    fun z hz => uniform_escape hd hz⟩, ?_, ?_, julia_nonempty hd, ?_, preimage_julia hd, ?_⟩
  · obtain ⟨R, h0, hR⟩ := radius hd
    exact ⟨R, h0, hR, filled_eq h0 hR⟩
  · ext a
    exact ⟨not_normal hd, fun h => by_contra fun n => h (normal_off hd n)⟩
  · exact (compact_filled hd).of_isClosed_subset isClosed_frontier (julia_sub hd)
  · conv_lhs => rw [← preimage_julia hd]
    exact image_preimage_eq _ (solve hd)
  · intro k hk
    rw [julia, filled_power hk, julia]

end Arche.Lessons.ComplexDynamics.FatouJulia
