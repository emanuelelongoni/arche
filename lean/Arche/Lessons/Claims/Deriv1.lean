import Mathlib

/-!
Certificates for claims of the inquiry "Two tracks in the snow"
(library/inquiries/derivative-first), batch Deriv1.
-/

namespace Arche.Lessons.Claims.Deriv1

open Set Filter MeasureTheory
open scoped Topology Real RealInnerProductSpace

/-- `wheel-ahead`. -/
theorem wheel_ahead (r f : ℝ → EuclideanSpace ℝ (Fin 2)) (_hr : Differentiable ℝ r)
    (l : ℝ) (hl : 0 < l) (c : ℝ → ℝ) (_hne : ∀ t, f t ≠ r t)
    (hlen : ∀ t, ‖f t - r t‖ = l)
    (hder : ∀ t, deriv r t = c t • (f t - r t)) (hc : ∀ t, 0 < c t) (t : ℝ) :
    f t = r t + l • (‖deriv r t‖⁻¹ • deriv r t) := by
  have hn : ‖deriv r t‖ = c t * l := by
    rw [hder, norm_smul, hlen, Real.norm_of_nonneg (hc t).le]
  have : l * (c t * l)⁻¹ * c t = 1 := by
    have := (hc t).ne'
    have := hl.ne'
    field_simp
  rw [hn, hder, smul_smul, smul_smul, this, one_smul]
  abel

/-- `ring`. -/
theorem ring_claim (r l : ℝ) (hr : 0 < r) (hl : 0 < l) :
    {z : ℂ | ∃ x u : ℂ, ‖x‖ = r ∧ ‖u‖ = 1 ∧ ⟪x, u⟫ = 0 ∧ z = x + (l : ℂ) * u}
      = Metric.sphere (0 : ℂ) (Real.sqrt (r ^ 2 + l ^ 2)) ∧
    volume (Metric.closedBall (0 : ℂ) (Real.sqrt (r ^ 2 + l ^ 2)) \ Metric.closedBall (0 : ℂ) r)
      = ENNReal.ofReal (π * l ^ 2) := by
  have hs : 0 ≤ r ^ 2 + l ^ 2 := by positivity
  constructor
  · ext z
    simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨x, u, hx, hu, hxu, rfl⟩
      have h : ‖x + (l : ℂ) * u‖ ^ 2 = r ^ 2 + l ^ 2 := by
        have e : (l : ℂ) * u = l • u := by rw [Complex.real_smul]
        rw [e, norm_add_sq_real, real_inner_smul_right, hxu, norm_smul,
          Real.norm_of_nonneg hl.le, hx, hu]
        ring
      rw [← h, Real.sqrt_sq (norm_nonneg _)]
    · intro hz
      set w : ℂ := 1 + Complex.I * ((l / r : ℝ) : ℂ) with hw
      have hwn : ‖w‖ ^ 2 = 1 + (l / r) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [hw, -Complex.ofReal_div]
        ring
      have hw0 : w ≠ 0 := by
        intro h
        rw [h] at hwn
        simp at hwn
        nlinarith [sq_nonneg (l / r)]
      set x := z / w with hx
      have hxn : ‖x‖ = r := by
        have h2 : ‖x‖ ^ 2 = r ^ 2 := by
          rw [hx, norm_div, div_pow, hz, Real.sq_sqrt hs, hwn]
          have := hr.ne'
          field_simp
        exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 h2
      refine ⟨x, Complex.I * x / r, hxn, ?_, ?_, ?_⟩
      · rw [norm_div, norm_mul, Complex.norm_I, one_mul, hxn, Complex.norm_real,
          Real.norm_of_nonneg hr.le, div_self hr.ne']
      · rw [Complex.inner, div_mul_eq_mul_div, Complex.div_ofReal_re]
        have : (Complex.I * x * (starRingEnd ℂ) x).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im]
          ring
        rw [this, zero_div]
      · have : z = x * w := by rw [hx, div_mul_cancel₀ _ hw0]
        rw [this, hw]
        push_cast
        ring
  · have hle : r ≤ Real.sqrt (r ^ 2 + l ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    rw [measure_sdiff (Metric.closedBall_subset_closedBall hle)
      measurableSet_closedBall.nullMeasurableSet (measure_closedBall_lt_top.ne),
      Complex.volume_closedBall, Complex.volume_closedBall]
    have hp : (NNReal.pi : ENNReal) = ENNReal.ofReal π := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hp, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_sub _ (by positivity), Real.sq_sqrt hs]
    congr 1
    ring

/-- `four-powers`. -/
theorem four_powers (x : ℝ) :
    (2 : ℝ) ^ x + 5 ^ x = 3 ^ x + 4 ^ x ↔ x ∈ ({0, 1} : Set ℝ) := by
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    have key : ∀ a : ℝ, 0 < a → ∃ u ∈ Ioo a (a + 1), (a + 1) ^ x - a ^ x = x * u ^ (x - 1) := by
      intro a ha
      have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ => s ^ x) (x * t ^ (x - 1)) t :=
        fun t ht => Real.hasDerivAt_rpow_const (Or.inl ht.ne')
      obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ x)
        (fun t => x * t ^ (x - 1)) (lt_add_one a)
        (fun t ht => (hd t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hd t (ha.trans ht.1))
      refine ⟨u, hu, ?_⟩
      rw [e]
      simp
    obtain ⟨u, hu, eu⟩ := key 4 (by norm_num)
    obtain ⟨v, hv, ev⟩ := key 2 (by norm_num)
    norm_num at eu ev hu hv
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have e : x * u ^ (x - 1) = x * v ^ (x - 1) := by rw [← eu, ← ev]; linarith
    have e' := mul_left_cancel₀ hx e
    by_contra h1
    have huv : v < u := by linarith [hu.1, hv.2]
    have := (Real.rpow_left_inj (by linarith [hu.1]) (by linarith [hv.1]) (sub_ne_zero.2 h1)).1 e'
    linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Rolle, counted: between `k` zeros of a function lie at least `k - 1` zeros of its slope. -/
lemma rolle_count (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (s : Finset ℝ)
    (hs : ∀ x ∈ s, g x = 0) :
    ∃ t : Finset ℝ, (∀ x ∈ t, g' x = 0) ∧ s.card ≤ t.card + 1 := by
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · exact ⟨∅, by simp, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
  let e := s.orderEmbOfFin hn
  have hc : ∀ i : Fin n, ∃ c ∈ Ioo (e i.castSucc) (e i.succ), g' c = 0 := by
    intro i
    refine exists_hasDerivAt_eq_zero (e.strictMono i.castSucc_lt_succ)
      (fun x _ => (hg x).continuousAt.continuousWithinAt) ?_ (fun x _ => hg x)
    rw [hs _ (s.orderEmbOfFin_mem hn _), hs _ (s.orderEmbOfFin_mem hn _)]
  choose c hc hc0 using hc
  have hmono : StrictMono c := by
    intro i j hij
    have : e i.succ ≤ e j.castSucc := e.monotone (Fin.succ_le_castSucc_iff.2 hij)
    exact (hc i).2.trans (this.trans_lt (hc j).1)
  refine ⟨Finset.univ.image c, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hc0 i
  · rw [Finset.card_image_of_injective _ hmono.injective]
    simp [hn]

/-- A sum of exponentials with non-zero coefficients has fewer zeros than terms. -/
lemma expSum_zeros {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (s : Finset ι) (hne : s.Nonempty)
    (c : ι → ℝ) (hc : ∀ i ∈ s, c i ≠ 0) (ha : ∀ i ∈ s, 0 < a i) (hinj : Set.InjOn a s)
    (t : Finset ℝ) (ht : ∀ x ∈ t, ∑ i ∈ s, c i * a i ^ x = 0) : t.card < s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s c a t with
  | _ n ih =>
    subst hn
    obtain ⟨i0, hi0⟩ := hne
    set s' := s.erase i0 with hs'
    have hcard : s'.card + 1 = s.card := Finset.card_erase_add_one hi0
    have h0 := ha i0 hi0
    let b : ι → ℝ := fun i => a i / a i0
    have hb : ∀ i ∈ s, 0 < b i := fun i hi => div_pos (ha i hi) h0
    have hb0 : b i0 = 1 := div_self h0.ne'
    have hsum : ∀ x : ℝ, ∑ i ∈ s, c i * b i ^ x = (∑ i ∈ s, c i * a i ^ x) / a i0 ^ x := by
      intro x
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [b]
      rw [Real.div_rpow (ha i hi).le h0.le, mul_div_assoc]
    have hsplit : ∀ x : ℝ, ∑ i ∈ s, c i * b i ^ x = c i0 + ∑ i ∈ s', c i * b i ^ x := by
      intro x
      rw [← Finset.add_sum_erase s _ hi0, hb0, Real.one_rpow, mul_one]
    have hz : ∀ x ∈ t, c i0 + ∑ i ∈ s', c i * b i ^ x = 0 := by
      intro x hx
      rw [← hsplit, hsum, ht x hx, zero_div]
    rcases s'.eq_empty_or_nonempty with he | hne'
    · have : t = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => hc i0 hi0 ?_
        simpa [he] using hz x hx
      rw [this, Finset.card_empty]
      omega
    have hd : ∀ x : ℝ, HasDerivAt (fun x => c i0 + ∑ i ∈ s', c i * b i ^ x)
        (∑ i ∈ s', (c i * Real.log (b i)) * b i ^ x) x := by
      intro x
      have hs1 : HasDerivAt (fun x => ∑ i ∈ s', c i * b i ^ x)
          (∑ i ∈ s', (c i * Real.log (b i)) * b i ^ x) x := by
        refine HasDerivAt.fun_sum fun i hi => ?_
        have hbi := hb i (Finset.mem_of_mem_erase hi)
        have := ((hasDerivAt_id x).const_rpow hbi).const_mul (c i)
        simp only [id_eq, mul_one] at this
        rwa [mul_assoc]
      exact hs1.const_add (c i0)
    obtain ⟨t', ht', hle⟩ := rolle_count _ _ hd t hz
    have hlt : t'.card < s'.card := by
      refine ih s'.card (by omega) b s' hne' (fun i => c i * Real.log (b i)) ?_
        (fun i hi => hb i (Finset.mem_of_mem_erase hi)) ?_ t' ht' rfl
      · intro i hi
        have hi' := Finset.mem_of_mem_erase hi
        refine mul_ne_zero (hc i hi') (Real.log_ne_zero_of_pos_of_ne_one (hb i hi') ?_)
        intro h1
        have : a i = a i0 := by
          simp only [b] at h1
          rwa [div_eq_one_iff_eq h0.ne'] at h1
        exact Finset.ne_of_mem_erase hi (hinj hi' hi0 this)
      · intro i hi j hj h
        have hi' := Finset.mem_of_mem_erase (Finset.mem_coe.1 hi)
        have hj' := Finset.mem_of_mem_erase (Finset.mem_coe.1 hj)
        exact hinj hi' hj' ((div_left_inj₀ h0.ne').1 h)
    omega

lemma finite_ncard_le {α : Type*} (S : Set α) (n : ℕ)
    (h : ∀ t : Finset α, ↑t ⊆ S → t.card ≤ n) : S.Finite ∧ S.ncard ≤ n := by
  have hf : S.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have := h t ht
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hf]
  exact h _ (by simp)

/-- `exponential-sums`. -/
theorem exponential_sums (n : ℕ) (hn : 1 ≤ n) (c a : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (ha : ∀ i, 0 < a i) (hmono : StrictMono a) :
    {x : ℝ | ∑ i, c i * a i ^ x = 0}.Finite ∧
      {x : ℝ | ∑ i, c i * a i ^ x = 0}.ncard ≤ n - 1 := by
  refine finite_ncard_le _ _ fun t ht => ?_
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := expSum_zeros a Finset.univ Finset.univ_nonempty c (fun i _ => hc i)
    (fun i _ => ha i) hmono.injective.injOn t (fun x hx => ht hx)
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- `exact-zeros`. -/
theorem exact_zeros (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hmono : StrictMono a) (x : Fin (n - 1) → ℝ) (hx : Function.Injective x) :
    ∃ c : Fin n → ℝ, c ≠ 0 ∧ {y : ℝ | ∑ i, c i * a i ^ y = 0} = Set.range x := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ) :=
    Matrix.mulVecLin (Matrix.of fun j i => a i ^ x j)
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
    omega
  obtain ⟨c, hcL, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hz : ∀ j, ∑ i, c i * a i ^ x j = 0 := by
    intro j
    have := congrFun (LinearMap.mem_ker.1 hcL) j
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨c, hc0, ?_⟩
  set s := Finset.univ.filter (fun i => c i ≠ 0) with hs
  have hsne : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc0
    exact ⟨i, by simpa [s] using hi⟩
  have hsum : ∀ y : ℝ, ∑ i ∈ s, c i * a i ^ y = ∑ i, c i * a i ^ y := by
    intro y
    refine Finset.sum_filter_of_ne fun i _ h hci => h ?_
    rw [hci, zero_mul]
  have hsn : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hyx
    let t : Finset ℝ := insert y (Finset.univ.image x)
    have htc : t.card = n := by
      have : y ∉ Finset.univ.image x := by simpa using hyx
      rw [Finset.card_insert_of_notMem this, Finset.card_image_of_injective _ hx,
        Finset.card_univ, Fintype.card_fin]
      omega
    have := expSum_zeros a s hsne c (fun i hi => (Finset.mem_filter.1 hi).2) (fun i _ => ha i)
      hmono.injective.injOn t (by
        intro z hz'
        rw [hsum]
        rcases Finset.mem_insert.1 hz' with rfl | h
        · exact hy
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h
          exact hz j)
    omega
  · rintro _ ⟨j, rfl⟩
    exact hz j

/-- The mean value theorem for repeated forward differences. -/
lemma fwdDiff_mvt (k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ)
    (hf : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) (Ioi 0)) (x : ℝ) (hx : 0 < x) :
    ∃ u ∈ Ioo x (x + k), (fwdDiff (1 : ℝ))^[k] f x = iteratedDeriv k f u := by
  have mvt : ∀ j : ℕ, DifferentiableOn ℝ (iteratedDeriv j f) (Ioi 0) → ∀ w : ℝ, 0 < w →
      ∃ u ∈ Ioo w (w + 1),
        iteratedDeriv j f (w + 1) - iteratedDeriv j f w = iteratedDeriv (j + 1) f u := by
    intro j hj w hw
    have hat : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ (iteratedDeriv j f) y :=
      fun y hy => hj.differentiableAt (Ioi_mem_nhds hy)
    obtain ⟨u, hu, e⟩ := exists_deriv_eq_slope (iteratedDeriv j f) (lt_add_one w)
      (fun y hy => (hat y (hw.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (hat y (hw.trans hy.1)).differentiableWithinAt)
    refine ⟨u, hu, ?_⟩
    rw [iteratedDeriv_succ, e]
    simp
  induction k, hk using Nat.le_induction generalizing f x with
  | base =>
    obtain ⟨u, hu, e⟩ := mvt 0 (hf 0 (by omega)) x hx
    refine ⟨u, by simpa using hu, ?_⟩
    simpa [fwdDiff] using e
  | succ k hk ih =>
    set g := fwdDiff (1 : ℝ) f with hg
    have hshift : ∀ j ≤ k, ∀ y : ℝ, 0 < y →
        iteratedDeriv j g y = iteratedDeriv j f (y + 1) - iteratedDeriv j f y := by
      intro j
      induction j with
      | zero => intro _ y _; simp [hg, fwdDiff]
      | succ j ihj =>
        intro hj y hy
        have hev : iteratedDeriv j g =ᶠ[𝓝 y]
            fun z => iteratedDeriv j f (z + 1) - iteratedDeriv j f z := by
          filter_upwards [Ioi_mem_nhds hy] with z hz
          exact ihj (by omega) z hz
        have h1 : DifferentiableAt ℝ (iteratedDeriv j f) (y + 1) :=
          (hf j (by omega)).differentiableAt (Ioi_mem_nhds (by linarith))
        have h2 : DifferentiableAt ℝ (iteratedDeriv j f) y :=
          (hf j (by omega)).differentiableAt (Ioi_mem_nhds hy)
        rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
        rw [deriv_fun_sub (differentiableAt_comp_add_const.2 h1) h2, deriv_comp_add_const]
    have hgd : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j g) (Ioi 0) := by
      intro j hj
      have : DifferentiableOn ℝ
          (fun z => iteratedDeriv j f (z + 1) - iteratedDeriv j f z) (Ioi 0) := by
        intro y (hy : 0 < y)
        have h1 : DifferentiableAt ℝ (iteratedDeriv j f) (y + 1) :=
          (hf j (by omega)).differentiableAt (Ioi_mem_nhds (by linarith))
        have h2 : DifferentiableAt ℝ (iteratedDeriv j f) y :=
          (hf j (by omega)).differentiableAt (Ioi_mem_nhds hy)
        exact ((differentiableAt_comp_add_const.2 h1).sub h2).differentiableWithinAt
      exact this.congr fun y hy => hshift j (by omega) y hy
    obtain ⟨w, hw, e⟩ := ih g hgd x hx
      (fun j hj w hw => by
        have hat : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ (iteratedDeriv j g) y :=
          fun y hy => hj.differentiableAt (Ioi_mem_nhds hy)
        obtain ⟨u, hu, e⟩ := exists_deriv_eq_slope (iteratedDeriv j g) (lt_add_one w)
          (fun y hy => (hat y (hw.trans_le hy.1)).continuousAt.continuousWithinAt)
          (fun y hy => (hat y (hw.trans hy.1)).differentiableWithinAt)
        refine ⟨u, hu, ?_⟩
        rw [iteratedDeriv_succ, e]
        simp)
    have hw0 : 0 < w := hx.trans hw.1
    obtain ⟨u, hu, e'⟩ := mvt k (hf k (by omega)) w hw0
    refine ⟨u, ⟨hw.1.trans hu.1, ?_⟩, ?_⟩
    · have := hu.2
      have := hw.2
      push_cast
      linarith
    · rw [Function.iterate_succ_apply, ← hg, e, hshift k le_rfl w hw0, e']

/-- `differences`. -/
theorem differences (k : ℕ) (hk : 1 ≤ k) (f : ℝ → ℝ)
    (hf : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) (Ioi 0)) (x : ℝ) (hx : 0 < x) :
    ∃ u ∈ Ioo x (x + k),
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j) * f (x + j)
        = iteratedDeriv k f u := by
  obtain ⟨u, hu, e⟩ := fwdDiff_mvt k hk f hf x hx
  refine ⟨u, hu, ?_⟩
  rw [← e, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- `whole-powers`. -/
theorem whole_powers (a : ℝ) (h : ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, (n : ℝ) ^ a = z) :
    ∃ m : ℕ, a = m := by
  have ha : 0 ≤ a := by
    by_contra ha
    push Not at ha
    obtain ⟨z, hz⟩ := h 2 (by norm_num)
    push_cast at hz
    have h1 : (0 : ℝ) < 2 ^ a := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (2 : ℝ) ^ a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
    rw [hz] at h1 h2
    have h1' : (0 : ℤ) < z := by exact_mod_cast h1
    have h2' : z < 1 := by exact_mod_cast h2
    omega
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := lt_of_le_of_lt ha hk
    exact_mod_cast this
  set f : ℝ → ℝ := fun x => x ^ a with hf
  set P : ℝ := (descPochhammer ℝ k).eval a with hP
  have hder : ∀ j : ℕ, ∀ y : ℝ, 0 < y →
      iteratedDeriv j f y = (descPochhammer ℝ j).eval a * y ^ (a - j) := by
    intro j y hy
    rw [iteratedDeriv_eq_iterate]
    exact Real.iter_deriv_rpow_const a y j
  have hdiff : ∀ j < k, DifferentiableOn ℝ (iteratedDeriv j f) (Ioi 0) := by
    intro j _
    have : DifferentiableOn ℝ (fun y => (descPochhammer ℝ j).eval a * y ^ (a - j)) (Ioi 0) := by
      intro y (hy : 0 < y)
      exact ((Real.hasDerivAt_rpow_const (p := a - j) (Or.inl hy.ne')).differentiableAt.const_mul
        _).differentiableWithinAt
    exact this.congr fun y hy => hder j y hy
  have hint : ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, (fwdDiff (1 : ℝ))^[k] f n = z := by
    intro n hn
    have hv : ∀ j : ℕ, ∃ z : ℤ, f (n + j) = z := by
      intro j
      obtain ⟨z, hz⟩ := h (n + j) (by omega)
      exact ⟨z, by simpa [hf] using hz⟩
    choose v hv using hv
    refine ⟨∑ j ∈ Finset.range (k + 1), ((-1) ^ (k - j) * (k.choose j : ℤ)) * v j, ?_⟩
    rw [fwdDiff_iter_eq_sum_shift]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nsmul_one, hv]
    simp
  have htend : Tendsto (fun n : ℕ => |P| * (n : ℝ) ^ (a - k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y ^ (-(k - a))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul |P|
    simp only [mul_zero, neg_sub, Function.comp_def] at h2
    exact h2
  obtain ⟨n, hsmall, hn⟩ :=
    ((htend.eventually_lt_const zero_lt_one).and (eventually_ge_atTop 1)).exists
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u, hu, e⟩ := fwdDiff_mvt k hk1 f hdiff n hn0
  have hu0 : 0 < u := hn0.trans hu.1
  rw [hder k u hu0, ← hP] at e
  obtain ⟨z, hz⟩ := hint n hn
  have habs : |(z : ℝ)| < 1 := by
    rw [← hz, e, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hsmall
    exact Real.rpow_le_rpow_of_nonpos hn0 hu.1.le (by linarith)
  have hz0 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.1 this
  have hP0 : P = 0 := by
    rw [hz, hz0, Int.cast_zero] at e
    rcases mul_eq_zero.1 e.symm with h' | h'
    · exact h'
    · exact absurd h' (Real.rpow_pos_of_pos hu0 _).ne'
  rw [hP, descPochhammer_eval_eq_prod_range, Finset.prod_eq_zero_iff] at hP0
  obtain ⟨j, _, hj⟩ := hP0
  exact ⟨j, sub_eq_zero.1 hj⟩

/-- `slow`. -/
theorem slow (f : ℝ → ℝ) (hf : DifferentiableOn ℝ f (Ioi 0))
    (hlim : Tendsto (deriv f) atTop (𝓝 0))
    (hint : ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, f n = z) :
    ∃ N : ℕ, ∀ n ≥ N, f n = f N := by
  have h1 : ∀ᶠ y in atTop, |deriv f y| < 1 := by
    have := hlim.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const zero_lt_one
  obtain ⟨M, hM⟩ := eventually_atTop.1 h1
  obtain ⟨N0, hN0⟩ := exists_nat_ge M
  set N := max N0 1 with hN
  have step : ∀ n ≥ N, f ((n + 1 : ℕ) : ℝ) = f n := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hat : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ f y :=
      fun y hy => hf.differentiableAt (Ioi_mem_nhds hy)
    obtain ⟨u, hu, e⟩ := exists_deriv_eq_slope f (lt_add_one (n : ℝ))
      (fun y hy => (hat y (hn0.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (hat y (hn0.trans hy.1)).differentiableWithinAt)
    have hMu : M ≤ u := by
      have h2 : (N0 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
      linarith [hu.1]
    have hlt := hM u hMu
    rw [e, add_sub_cancel_left, div_one] at hlt
    obtain ⟨z1, hz1⟩ := hint n hn1
    obtain ⟨z2, hz2⟩ := hint (n + 1) (by omega)
    push_cast at hz2 ⊢
    rw [hz1, hz2] at hlt ⊢
    have : |z2 - z1| < 1 := by exact_mod_cast hlt
    have := Int.abs_lt_one_iff.1 this
    rw [sub_eq_zero.1 this]
  refine ⟨N, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [step n hn, ih]

/-- `threads`. -/
theorem threads (x : ℝ) (hx : 0 < x) (hx10 : x < 10) :
    IsGreatest ((fun a => (10 - a) * (1 - x / a)) '' Ico x 10)
      ((Real.sqrt 10 - Real.sqrt x) ^ 2) := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hxx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have key : ∀ a : ℝ, 0 < a → (Real.sqrt 10 - Real.sqrt x) ^ 2 - (10 - a) * (1 - x / a)
      = (a - Real.sqrt 10 * Real.sqrt x) ^ 2 / a := by
    intro a ha
    have := ha.ne'
    field_simp
    linear_combination (a - Real.sqrt x ^ 2) * h10 + (a - 10) * hxx
  constructor
  · set m := Real.sqrt 10 * Real.sqrt x with hm
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have hlt : Real.sqrt x < Real.sqrt 10 := Real.sqrt_lt_sqrt hx.le hx10
    have h1 : x ≤ m := by nlinarith
    have h2 : m < 10 := by nlinarith
    refine ⟨m, ⟨h1, h2⟩, ?_⟩
    have := key m (hx.trans_le h1)
    rw [sub_self, zero_pow two_ne_zero, zero_div, sub_eq_zero] at this
    exact this.symm
  · rintro _ ⟨a, ha, rfl⟩
    have ha0 : 0 < a := hx.trans_le ha.1
    have := key a ha0
    have h : 0 ≤ (a - Real.sqrt 10 * Real.sqrt x) ^ 2 / a := by positivity
    dsimp only
    linarith

end Arche.Lessons.Claims.Deriv1
