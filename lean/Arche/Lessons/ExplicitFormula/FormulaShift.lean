import Mathlib
import Arche.Lessons.ExplicitFormula.Zeros
import Arche.Lessons.ExplicitFormula.FormulaSum
import Arche.Lessons.ExplicitFormula.Shared

/-! nt.explicit.formula.proof, Steps 2 to 4: a height without zeros nearby, the shift of the line
and the residues. -/

open Set Filter Complex MeasureTheory
open scoped Topology Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.ExplicitFormula.FormulaShift
open Symmetry Zeros FormulaSum
local notation "ζ" => riemannZeta

lemma ordPos {ρ : ℂ} (h : ρ ∈ strip) : 1 ≤ ord ρ := by
  have r1 : ρ ≠ 1 := by rintro rfl; simp [strip] at h
  have o := (zAnalytic r1).analyticOrderAt_ne_zero.mpr h.1
  have t := finOrd r1
  have : ord ρ ≠ 0 := fun k => o (by
    rw [← Nat.cast_analyticOrderNatAt t]; exact_mod_cast k)
  omega
where
  finOrd {ρ : ℂ} (h : ρ ≠ 1) : analyticOrderAt ζ ρ ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := {1}ᶜ)
      (fun _ hz => zAnalytic hz) Growth.conn (x := 2) (by simp) h (by
        rw [(zAnalytic (by norm_num)).analyticOrderAt_eq_zero.mpr (right (by simp) (by norm_num))]
        simp)

lemma finOrd {ρ : ℂ} (h : ρ ≠ 1) : analyticOrderAt ζ ρ ≠ ⊤ := ordPos.finOrd h

lemma conjDeriv {s : ℂ} (hs : s ≠ 1) :
    ‖deriv ζ (conj s) / ζ (conj s)‖ = ‖deriv ζ s / ζ s‖ := by
  have e : ζ =ᶠ[𝓝 s] conj ∘ ζ ∘ conj := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz using (conjugate hz).symm
  have d : deriv ζ s = conj (deriv ζ (conj s)) := by
    rw [e.deriv_eq, deriv_conj_conj]; rfl
  rw [d, ← conjugate hs, norm_div, norm_div, norm_conj, norm_conj]

/-- Among the middles of `n+1` equal parts of `[T,T+1]` one is far from `n` given points. -/
lemma freeMiddle (S : Finset ℝ) (T : ℝ) : ∃ t ∈ Icc T (T + 1), ∀ y ∈ S,
    1 / (2 * ((S.card : ℝ) + 1)) ≤ |t - y| := by
  classical
  by_contra h
  push Not at h
  let n := S.card
  let mid := fun j : Fin (n + 1) => T + (2 * (j : ℝ) + 1) / (2 * ((n : ℝ) + 1))
  have n0 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have inI (j : Fin (n + 1)) : mid j ∈ Icc T (T + 1) := by
    have : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    have a : (2 * (j : ℝ) + 1) / (2 * ((n : ℝ) + 1)) ≤ 1 := by rw [div_le_one n0]; linarith
    have b : 0 ≤ (2 * (j : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by positivity
    simp only [mid]
    constructor <;> linarith
  choose y hy hd using fun j => h (mid j) (inI j)
  have inj : Function.Injective y := by
    intro i j e
    have a := hd i
    have b := hd j
    rw [e] at a
    have c : |mid i - mid j| < 1 / ((n : ℝ) + 1) := by
      have := abs_sub_le (mid i) (y j) (mid j)
      rw [abs_sub_comm (y j)] at this
      have e2 : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
        field_simp; ring
      change _ < 1 / (2 * ((n : ℝ) + 1)) at a b
      linarith
    have d : mid i - mid j = ((i : ℝ) - j) / ((n : ℝ) + 1) := by simp only [mid]; field_simp; ring
    rw [d, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
      div_lt_div_iff_of_pos_right (by positivity)] at c
    have c' : |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| < 1 := by exact_mod_cast c
    have := abs_lt.mp c'
    exact Fin.ext (by omega)
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) y (fun j _ => hy j)
    inj.injOn
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- Step 2. -/
theorem heights : ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 10 ≤ T → ∃ T' ∈ Icc T (T + 1),
    ∀ s : ℂ, |s.im| = T' → -1 ≤ s.re → s.re ≤ 3 →
      ζ s ≠ 0 ∧ ‖deriv ζ s / ζ s‖ ≤ K * Real.log T ^ 2 := by
  classical
  obtain ⟨C, C0, hA, hB, -⟩ := zerosControl
  refine ⟨2 * C + 4 * C * (8 * C + 2), by positivity, fun T hT => ?_⟩
  have L1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have two {y : ℝ} (h0 : 0 < y) (h : y ≤ T + 4) : Real.log y ≤ 2 * Real.log T := by
    rw [two_mul, ← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log h0 (by nlinarith)
  have cnt (y : ℝ) (h0 : 0 ≤ y) (h : y ≤ T + 2) :
      (∑ ρ ∈ near y, (ord ρ : ℝ)) ≤ 2 * C * Real.log T := by
    refine (hA y).trans ?_
    rw [abs_of_nonneg h0]
    have := two (y := y + 2) (by linarith) (by linarith)
    nlinarith
  let S := (near T ∪ near (T + 1)).image Complex.im
  obtain ⟨t, ⟨t1, t2⟩, ht⟩ := freeMiddle S T
  have card : (S.card : ℝ) ≤ 4 * C * Real.log T := by
    have c (y : ℝ) : ((near y).card : ℝ) ≤ ∑ ρ ∈ near y, (ord ρ : ℝ) := by
      rw [Finset.card_eq_sum_ones]; push_cast
      exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast ordPos (memNear.mp hρ).1
    have a : (S.card : ℝ) ≤ (near T).card + (near (T + 1)).card := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_union_le _ _)
    linarith [c T, c (T + 1), cnt T (by linarith) (by linarith), cnt (T + 1) (by linarith)
      (by linarith)]
  have far : ∀ ρ ∈ strip, |ρ.im - t| ≤ 1 → 1 / (2 * ((S.card : ℝ) + 1)) ≤ |t - ρ.im| := by
    intro ρ h1 h2
    refine ht _ (Finset.mem_image_of_mem _ (Finset.mem_union.mpr ?_))
    obtain ⟨a, b⟩ := abs_le.mp h2
    rcases le_total ρ.im (T + 1) with k | k
    · exact .inl (memNear.mpr ⟨h1, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    · exact .inr (memNear.mpr ⟨h1, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
  have p0 : 0 < 1 / (2 * ((S.card : ℝ) + 1)) := by positivity
  have pos : ∀ s : ℂ, s.im = t → -1 ≤ s.re → s.re ≤ 3 →
      ζ s ≠ 0 ∧ ‖deriv ζ s / ζ s‖ ≤ (2 * C + 4 * C * (8 * C + 2)) * Real.log T ^ 2 := by
    intro s hs r1 r2
    have s1 : s ≠ 1 := by rintro rfl; simp at hs; linarith
    have nz : ζ s ≠ 0 := by
      intro h
      rcases zeros s1 h with ⟨n, hn⟩ | hn
      · rw [hn] at hs; simp at hs; linarith
      · have := far s ⟨h, hn⟩ (by rw [hs]; simp)
        rw [hs, sub_self, abs_zero] at this
        linarith
    refine ⟨nz, ?_⟩
    have B := hB s nz r1 r2 (by rw [hs, abs_of_pos (by linarith)]; linarith)
    rw [hs, abs_of_pos (by linarith : 0 < t)] at B
    have sum : ‖∑ ρ ∈ near t, (ord ρ : ℂ) / (s - ρ)‖ ≤
        2 * C * Real.log T * (2 * ((S.card : ℝ) + 1)) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ ρ ∈ near t, (ord ρ : ℝ) * (2 * ((S.card : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            obtain ⟨h1, h2⟩ := memNear.mp hρ
            have f := far ρ h1 h2
            have g : |t - ρ.im| ≤ ‖s - ρ‖ := by
              have := abs_im_le_norm (s - ρ); rwa [sub_im, hs] at this
            have g' := f.trans g
            rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [one_div] at g' p0
            exact inv_le_of_inv_le₀ (by positivity) g'
        _ ≤ _ := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (cnt t (by linarith) (by linarith)) (by positivity)
    have l := two (y := t) (by linarith) (by linarith)
    have := norm_sub_norm_le (deriv ζ s / ζ s) (∑ ρ ∈ near t, (ord ρ : ℂ) / (s - ρ))
    have b1 : ‖deriv ζ s / ζ s‖ ≤ C * (2 * Real.log T) +
        2 * C * Real.log T * (2 * (4 * C * Real.log T + 1)) := by
      have : 2 * C * Real.log T * (2 * ((S.card : ℝ) + 1)) ≤
        2 * C * Real.log T * (2 * (4 * C * Real.log T + 1)) := by gcongr
      have : C * Real.log t ≤ C * (2 * Real.log T) := by gcongr
      linarith
    refine b1.trans ?_
    have sq : Real.log T ≤ Real.log T ^ 2 := by nlinarith
    have : (0 : ℝ) ≤ 6 * C := by positivity
    nlinarith [mul_le_mul_of_nonneg_left sq this]
  refine ⟨t, ⟨t1, t2⟩, fun s hs r1 r2 => ?_⟩
  rcases abs_eq (by linarith : 0 ≤ t) |>.mp hs with h | h
  · exact pos s h r1 r2
  · have s1 : s ≠ 1 := by rintro rfl; simp at h; linarith
    obtain ⟨a, b⟩ := pos (conj s) (by simp [h]) (by simpa using r1) (by simpa using r2)
    rw [conjDeriv s1] at b
    exact ⟨fun k => a (by rw [← conjugate s1] at k; simpa using k), b⟩

/-- The integrand of the formula. -/
def g (x : ℝ) (s : ℂ) : ℂ := -(deriv ζ s / ζ s) * Perron.f x s

variable {x : ℝ}

lemma gDiff (hx : 0 < x) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hz : ζ s ≠ 0) :
    DifferentiableAt ℂ (g x) s :=
  (((zAnalytic h1).deriv.differentiableAt.div (differentiableAt_riemannZeta h1) hz).neg).mul
    (Perron.fDiff hx h0)

/-- At a zero of the order `m` the logarithmic derivative has the residue `m`. -/
lemma residueZero {a : ℂ} (h1 : a ≠ 1) :
    Tendsto (fun s => (s - a) * (deriv ζ s / ζ s)) (𝓝[≠] a) (𝓝 (ord a)) := by
  obtain ⟨h, ha, h0, e⟩ := (zAnalytic h1).analyticOrderAt_eq_natCast.mp
    (Nat.cast_analyticOrderNatAt (finOrd h1)).symm
  have T : Tendsto (fun s => (ord a : ℂ) + (s - a) * (deriv h s / h s)) (𝓝 a)
      (𝓝 ((ord a : ℂ) + (a - a) * (deriv h a / h a))) :=
    (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (ha.deriv.continuousAt.div ha.continuousAt h0))).tendsto
  rw [sub_self, zero_mul, add_zero] at T
  refine (T.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e.eventually_nhds,
    nhdsWithin_le_nhds (ha.continuousAt.eventually_ne h0),
    nhdsWithin_le_nhds ha.eventually_analyticAt] with s hs es hh an
  have sa : s - a ≠ 0 := sub_ne_zero.mpr hs
  have e' : ζ =ᶠ[𝓝 s] fun z => (z - a) ^ ord a * h z := es.mono fun z hz => by
    rw [hz, smul_eq_mul]; rfl
  have d : HasDerivAt (fun z => (z - a) ^ ord a * h z) _ s :=
    (((hasDerivAt_id s).sub_const a).pow (ord a)).mul an.differentiableAt.hasDerivAt
  rw [e'.deriv_eq, e'.eq_of_nhds, d.deriv]
  rcases Nat.eq_zero_or_pos (ord a) with k | k
  · simp [k]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero k.ne'
    simp only [hn, id, Nat.succ_sub_one, pow_succ, Pi.pow_apply]
    field_simp

/-- The residues of the integrand. -/
def res (x : ℝ) (p : ℂ) : ℂ :=
  if p = 1 then x else if p = 0 then -Real.log (2 * π) else -((ord p : ℂ) * ((x : ℂ) ^ p / p))

lemma residues (hx : 0 < x) (p : ℂ) :
    Tendsto (fun s => (s - p) * g x s) (𝓝[≠] p) (𝓝 (res x p)) := by
  have f1 {p : ℂ} (h : p ≠ 0) : Tendsto (Perron.f x) (𝓝[≠] p) (𝓝 ((x : ℂ) ^ p / p)) :=
    (Perron.fDiff hx h).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  by_cases h1 : p = 1
  · subst h1
    have z : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] 1) (𝓝 0) := by
      have : Tendsto (fun w : ℂ => w - 1) (𝓝 1) (𝓝 (1 - 1)) := Continuous.tendsto (by fun_prop) 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have T := (((Continuation.nearOne.mul z).const_sub 1).mul (f1 one_ne_zero))
    simp only [mul_zero, sub_zero, one_mul, cpow_one, div_one] at T
    rw [res, ite_eq_left rfl]
    refine T.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := sub_ne_zero.mpr (show s ≠ 1 from hs)
    rw [g, add_mul, one_div_mul_cancel this]; ring
  by_cases h0 : p = 0
  · subst h0
    have a := zAnalytic zero_ne_one
    have L : Tendsto (fun s => deriv ζ s / ζ s) (𝓝[≠] 0) (𝓝 (deriv ζ 0 / ζ 0)) :=
      (a.deriv.continuousAt.div a.continuousAt (by rw [atZero]; norm_num)).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [Continuation.logValue] at L
    have T := L.neg.mul (Perron.fRes hx)
    rw [mul_one] at T
    rw [res, ite_eq_right h1, ite_eq_left rfl]
    exact T.congr fun s => by rw [g]; ring
  · rw [res, ite_eq_right h1, ite_eq_right h0, ← neg_mul]
    exact ((residueZero h1).neg.mul (f1 h0)).congr fun s => by rw [g]; ring

/-- The trivial zeros to the right of `-U = -(2m+3)`. -/
def triv (m : ℕ) : Finset ℂ := (Finset.range (m + 1)).image fun n : ℕ => -(2 * ((n : ℂ) + 1))

lemma memTriv {m : ℕ} {s : ℂ} : s ∈ triv m ↔ ∃ n ≤ m, s = -(2 * ((n : ℂ) + 1)) := by
  simp only [triv, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, eq_comm]

/-- Step 4: the sum of the residues in the rectangle with the left side at `-(2m+3)`. -/
lemma residueSum (hx : 0 < x) (H : ℝ) (m : ℕ) :
    ∑ p ∈ insert 1 (insert 0 (box H ∪ triv m)), res x p =
      x - ∑ ρ ∈ box H, (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) - Real.log (2 * π) +
        ((∑ n ∈ Finset.range (m + 1), (x⁻¹ ^ 2) ^ (n + 1) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) := by
  classical
  have b1 {p : ℂ} (h : p ∈ box H) : 0 < p.re ∧ p.re < 1 := (memBox.mp h).1.2
  have t1 {p : ℂ} (h : p ∈ triv m) : p.re < 0 := by
    obtain ⟨n, -, rfl⟩ := memTriv.mp h
    simp; positivity
  have n0 : (0 : ℂ) ∉ box H ∪ triv m := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · simpa using (b1 h).1
    · simpa using t1 h
  have n1 : (1 : ℂ) ∉ insert 0 (box H ∪ triv m) := fun h => by
    rcases Finset.mem_insert.mp h with h | h
    · exact one_ne_zero h
    rcases Finset.mem_union.mp h with h | h
    · simpa using (b1 h).2
    · have := t1 h; simp at this; linarith
  have dj : Disjoint (box H) (triv m) := Finset.disjoint_left.mpr fun p h k => by
    linarith [(b1 h).1, t1 k]
  have r1 : res x 1 = x := by simp [res]
  have r0 : res x 0 = -Real.log (2 * π) := by simp [res]
  rw [Finset.sum_insert n1, Finset.sum_insert n0, Finset.sum_union dj, r1, r0]
  have B : ∑ p ∈ box H, res x p = -∑ ρ ∈ box H, (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 : p ≠ 1 := by rintro rfl; simpa using (b1 hp).2
    have h0 : p ≠ 0 := by rintro rfl; simpa using (b1 hp).1
    rw [res, ite_eq_right h1, ite_eq_right h0]
  have E : ∑ p ∈ triv m, res x p =
      ((∑ n ∈ Finset.range (m + 1), (x⁻¹ ^ 2) ^ (n + 1) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [triv, Finset.sum_image (fun a _ b _ h => by
      have : (a : ℂ) = b := by linear_combination (-1/2) * h
      exact_mod_cast this)]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    have n2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have o : ord (-(2 * ((n : ℂ) + 1))) = 1 := by
      rw [ord, analyticOrderNatAt, trivialSimple]; rfl
    have h1 : -(2 * ((n : ℂ) + 1)) ≠ 1 := fun h => by
      have := congrArg re h; simp at this; linarith [n.cast_nonneg (α := ℝ)]
    have h0 : -(2 * ((n : ℂ) + 1)) ≠ 0 := by simpa using n2
    have p : (x : ℂ) ^ (-(2 * ((n : ℂ) + 1))) = ((x : ℂ)⁻¹ ^ 2) ^ (n + 1) := by
      rw [show (2 * ((n : ℂ) + 1)) = ((2 * (n + 1) : ℕ) : ℂ) by push_cast; ring, cpow_neg,
        cpow_natCast, ← pow_mul, inv_pow]
    rw [res, ite_eq_right h1, ite_eq_right h0, o, p]
    push_cast; field_simp
  rw [B, E]; ring

/-- A horizontal side `-U ≤ σ ≤ c` at the height `±T'`. -/
lemma horizontal {T' c U A B : ℝ} {t : ℝ} (hx : 2 ≤ x) (hT : 0 < T') (ht : |t| = T')
    (hU : 1 < U) (hc : -1 < c) (cont : ∀ σ ∈ Icc (-U) c, ContinuousAt (g x) (σ + t * I))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∀ σ : ℝ, -1 ≤ σ → σ ≤ c → ‖deriv ζ (σ + t * I) / ζ (σ + t * I)‖ ≤ A * T')
    (h2 : ∀ σ : ℝ, σ ≤ -1 → ‖deriv ζ (σ + t * I) / ζ (σ + t * I)‖ ≤ B * ‖(σ + t * I : ℂ)‖) :
    ‖∫ σ in (-U)..c, g x (σ + t * I)‖ ≤ (A * x ^ c + B) / Real.log x := by
  have x0 : 0 < x := by linarith
  have lx := logPos hx
  have ii : ∀ a b : ℝ, -U ≤ a → a ≤ b → b ≤ c →
      IntervalIntegrable (fun σ : ℝ => g x (σ + t * I)) volume a b := fun a b h1 h2 h3 =>
    ContinuousOn.intervalIntegrable fun σ hσ => by
      rw [uIcc_of_le h2] at hσ
      exact (ContinuousAt.comp (g := g x) (f := fun σ : ℝ => (σ : ℂ) + t * I)
        (cont σ ⟨h1.trans hσ.1, hσ.2.trans h3⟩) (by fun_prop)).continuousWithinAt
  have pi (a b : ℝ) : IntervalIntegrable (fun σ : ℝ => x ^ σ) volume a b :=
    Continuous.intervalIntegrable (by fun_prop (disch := positivity)) _ _
  have nT (σ : ℝ) : T' ≤ ‖(σ + t * I : ℂ)‖ := by
    simpa [ht] using abs_im_le_norm (σ + t * I : ℂ)
  have gn (σ : ℝ) : ‖g x (σ + t * I)‖ =
      ‖deriv ζ (σ + t * I) / ζ (σ + t * I)‖ * (x ^ σ / ‖(σ + t * I : ℂ)‖) := by
    rw [g, norm_mul, norm_neg, Perron.fNorm x0]; simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii (-U) (-1) le_rfl (by linarith) hc.le)
    (ii (-1) c (by linarith) hc.le le_rfl)]
  have a1 : ‖∫ σ in (-U)..(-1), g x (σ + t * I)‖ ≤ ∫ σ in (-U)..(-1), B * x ^ σ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (.of_forall fun σ hσ => ?_)
      ((pi _ _).const_mul _)
    have p := hT.trans_le (nT σ)
    rw [gn]
    calc _ ≤ B * ‖(σ + t * I : ℂ)‖ * (x ^ σ / ‖(σ + t * I : ℂ)‖) := by gcongr; exact h2 σ hσ.2
      _ = _ := by field_simp
  have a2 : ‖∫ σ in (-1)..c, g x (σ + t * I)‖ ≤ ∫ σ in (-1)..c, A * x ^ σ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hc.le (.of_forall fun σ hσ => ?_)
      ((pi _ _).const_mul _)
    rw [gn]
    calc _ ≤ A * T' * (x ^ σ / T') := by
          gcongr; exacts [h1 σ hσ.1.le hσ.2, nT σ]
      _ = _ := by field_simp
  rw [intervalIntegral.integral_const_mul, Perron.powInt x0 (by linarith)] at a1 a2
  have q1 : x ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have q2 : 0 ≤ x ^ (-U) := by positivity
  have q3 : 0 ≤ x ^ (-1 : ℝ) := by positivity
  refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  nlinarith

/-- Step 3 with Step 4: the shifted line, and `U → ∞`. -/
theorem shift : ∃ C : ℝ, 0 < C ∧ ∀ x T T' : ℝ, 2 ≤ x → 10 ≤ T → T ≤ T' → T' ≤ T + 1 →
    ∀ K : ℝ, 0 ≤ K → (∀ s : ℂ, |s.im| = T' → -1 ≤ s.re → s.re ≤ 3 →
      ζ s ≠ 0 ∧ ‖deriv ζ s / ζ s‖ ≤ K * Real.log T ^ 2) →
    ‖line x (ab x) T' - (x - ∑ ρ ∈ box T', (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) -
      Real.log (2 * π) - ((1/2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ))‖ ≤
      C * (K + 1) * (x * Real.log T ^ 2 / T) := by
  classical
  obtain ⟨C, C0, -, -, hC⟩ := zerosControl
  refine ⟨3 * Real.exp 1 + 6 * C, by positivity, fun x T T' hx hT t1 t2 K K0 hK => ?_⟩
  have x0 : 0 < x := by linarith
  have lx := logPos hx
  obtain ⟨c1, c2⟩ := abBounds hx
  have T0 : 0 < T' := by linarith
  have L1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  -- the zeros on the left and their distance
  have nzLeft {s : ℂ} (hs : s.re ≤ -1) (hd : ∀ n : ℕ, 1/4 ≤ ‖s - (-(2 * ((n : ℂ) + 1)))‖) :
      ζ s ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := (leftZeros (by linarith) (by rintro rfl; simp at hs; linarith)).mp h
    have := hd n
    rw [hn, sub_self, norm_zero] at this
    norm_num at this
  have dIm {s : ℂ} (hs : |s.im| = T') (n : ℕ) : 1/4 ≤ ‖s - (-(2 * ((n : ℂ) + 1)))‖ := by
    have := abs_im_le_norm (s - (-(2 * ((n : ℂ) + 1))))
    have e : (s - (-(2 * ((n : ℂ) + 1)))).im = s.im := by simp
    rw [e, hs] at this
    linarith
  have dRe (m : ℕ) {s : ℂ} (hs : s.re = -(2 * (m : ℝ) + 3)) (n : ℕ) :
      1/4 ≤ ‖s - (-(2 * ((n : ℂ) + 1)))‖ := by
    have := abs_re_le_norm (s - (-(2 * ((n : ℂ) + 1))))
    have e : (s - (-(2 * ((n : ℂ) + 1)))).re = ((2 * ((n : ℤ) - m) - 1 : ℤ) : ℝ) := by
      simp [hs]; ring
    rw [e, ← Int.cast_abs] at this
    have : (1 : ℤ) ≤ |2 * ((n : ℤ) - m) - 1| := Int.one_le_abs (by omega)
    have : (1 : ℝ) ≤ ((|2 * ((n : ℤ) - m) - 1| : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  -- the bound on the horizontal sides
  let B := 3 * C * Real.log T / T
  have B0 : 0 ≤ B := by positivity
  have low {s : ℂ} (hs : |s.im| = T') (hr : s.re ≤ -1) : ‖deriv ζ s / ζ s‖ ≤ B * ‖s‖ := by
    refine (hC s hr (dIm hs)).trans ?_
    have n1 : T ≤ ‖s‖ := by rw [← hs] at t1; exact t1.trans (abs_im_le_norm s)
    have an := Real.log_div_self_antitoneOn (show Real.exp 1 ≤ 2 * T by
      linarith [Real.exp_one_lt_d9]) (show Real.exp 1 ≤ 2 * ‖s‖ by
      linarith [Real.exp_one_lt_d9]) (by linarith : 2 * T ≤ 2 * ‖s‖)
    have s0 : 0 < ‖s‖ := by linarith
    have l2 : Real.log (2 * T) ≤ 3 * Real.log T := by
      rw [Real.log_mul two_ne_zero (by linarith)]
      have := Real.log_le_log two_pos (by linarith : 2 ≤ T)
      linarith
    simp only at an
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at an
    have : Real.log (2 * ‖s‖) * T ≤ 3 * Real.log T * ‖s‖ := by
      have : Real.log (2 * ‖s‖) * T ≤ Real.log (2 * T) * ‖s‖ := by linarith
      exact this.trans (by gcongr)
    simp only [B]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  let A := K * Real.log T ^ 2 / T'
  have A0 : 0 ≤ A := by positivity
  have contH {t : ℝ} (ht : |t| = T') (σ : ℝ) (hσ : σ ≤ ab x) : ContinuousAt (g x) (σ + t * I) := by
    have im : |(σ + t * I : ℂ).im| = T' := by simpa using ht
    have ne (y : ℝ) : (σ + t * I : ℂ) ≠ y := fun h => by
      rw [h] at im; simp at im; linarith
    refine (gDiff x0 (by simpa using ne 0) (by simpa using ne 1) ?_).continuousAt
    rcases le_total σ (-1) with k | k
    · exact nzLeft (by simpa using k) (dIm im)
    · exact (hK _ im (by simpa using k) (by simp; linarith)).1
  have hor (m : ℕ) {t : ℝ} (ht : |t| = T') :
      ‖∫ σ in (-(2 * (m : ℝ) + 3))..(ab x), g x (σ + t * I)‖ ≤
        (A * x ^ ab x + B) / Real.log x := by
    refine horizontal hx T0 ht (by linarith [m.cast_nonneg (α := ℝ)]) (by linarith)
      (fun σ hσ => contH ht σ hσ.2) A0 B0 (fun σ h1 h2 => ?_) (fun σ h => ?_)
    · refine ((hK (σ + t * I) (by simpa using ht) (by simpa using h1)
        (by simp; linarith)).2).trans (le_of_eq ?_)
      simp only [A]; field_simp
    · exact low (by simpa using ht) (by simpa using h)
  -- the left side
  let D := C * (4 * T' * (1 + T'))
  have left' (m : ℕ) : ‖∫ y in (-T')..T', g x ((-(2 * (m : ℝ) + 3) : ℝ) + y * I)‖ ≤
      D * (1/2) ^ m := by
    let U := 2 * (m : ℝ) + 3
    have m0 := m.cast_nonneg (α := ℝ)
    have U3 : 3 ≤ U := by simp only [U]; linarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T') (b := T')
      (f := fun y : ℝ => g x ((-U : ℝ) + y * I)) (C := C * (2 * (1 + T')) * (1/2) ^ m) (fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy
        let s : ℂ := (-U : ℝ) + y * I
        have sr : s.re = -U := by simp [s]
        have si : s.im = y := by simp [s]
        have b := hC s (by rw [sr]; linarith) (dRe m sr)
        have n1 : U ≤ ‖s‖ := by
          have := abs_re_le_norm s
          rwa [sr, abs_neg, abs_of_pos (by linarith)] at this
        have n2 : ‖s‖ ≤ U + T' := by
          have := norm_le_abs_re_add_abs_im s
          rw [sr, si, abs_neg, abs_of_pos (by linarith : 0 < U)] at this
          have : |y| ≤ T' := abs_le.mpr ⟨hy.1.le, hy.2⟩
          linarith
        have s0 : 0 < ‖s‖ := by linarith
        have l : Real.log (2 * ‖s‖) ≤ 2 * ‖s‖ := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * ‖s‖); linarith
        have p : x ^ (-U) ≤ (1/2) ^ m := by
          rw [Real.rpow_neg x0.le, one_div, inv_pow]
          refine inv_anti₀ (by positivity) ?_
          calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (2 : ℝ) ^ U := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by simp only [U]; linarith)
            _ ≤ x ^ U := Real.rpow_le_rpow (by norm_num) hx (by linarith)
        change ‖g x s‖ ≤ _
        rw [g, norm_mul, norm_neg, Perron.fNorm x0, sr]
        calc _ ≤ C * (2 * ‖s‖) * ((1/2) ^ m / ‖s‖) := by
              gcongr; exact b.trans (by gcongr)
          _ = C * 2 * (1/2) ^ m := by field_simp
          _ ≤ _ := by
              have : (0 : ℝ) < (1/2) ^ m := by positivity
              gcongr; linarith)
    refine this.trans (le_of_eq ?_)
    rw [abs_of_pos (by linarith)]; simp only [D]; ring
  -- the rectangle
  have bound (m : ℕ) : ‖line x (ab x) T' - ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p‖ ≤
      (A * x ^ ab x + B) / Real.log x + D * (1/2) ^ m := by
    have m0 := m.cast_nonneg (α := ℝ)
    have R := Shared.residue (f := g x) (a := -(2 * (m : ℝ) + 3)) (b := ab x) (c := -T') (d := T')
      (by linarith) (by linarith) (insert 1 (insert 0 (box T' ∪ triv m))) (res x) (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_union] at hp
        rcases hp with rfl | rfl | h | h
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
        · obtain ⟨h1, h2⟩ := memBox.mp h
          have ne : |p.im| ≠ T' := fun k => (hK p k (by linarith [h1.2.1]) (by linarith [h1.2.2])).1 h1.1
          obtain ⟨a, b⟩ := abs_lt.mp (lt_of_le_of_ne h2 ne)
          exact ⟨⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩, a, b⟩
        · obtain ⟨n, hn, rfl⟩ := memTriv.mp h
          have : (n : ℝ) ≤ m := by exact_mod_cast hn
          have := n.cast_nonneg (α := ℝ)
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith)
      (by
        rintro z ⟨⟨z1, z2⟩, z3, z4⟩ hz
        simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
        obtain ⟨h1, h0, hb, ht⟩ := hz
        refine gDiff x0 h0 h1 fun h => ?_
        rcases zeros h1 h with ⟨n, hn⟩ | hn
        · refine ht (memTriv.mpr ⟨n, ?_, hn⟩)
          rw [hn] at z1; simp at z1
          have : (n : ℝ) < m + 1 := by linarith
          have : n < m + 1 := by exact_mod_cast this
          omega
        · exact hb (memBox.mpr ⟨⟨h, hn⟩, abs_le.mpr ⟨z3, z4⟩⟩))
      (fun p _ => residues x0 p)
    rw [Shared.rect] at R
    have piC' := piC
    have e : line x (ab x) T' - ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p =
        1 / (2 * π * I) * ((∫ σ in (-(2 * (m : ℝ) + 3))..(ab x), g x (σ + T' * I)) -
          (∫ σ in (-(2 * (m : ℝ) + 3))..(ab x), g x (σ + (-T' : ℝ) * I)) +
          I * ∫ y in (-T')..T', g x ((-(2 * (m : ℝ) + 3) : ℝ) + y * I)) := by
      have l : line x (ab x) T' = 1 / (2 * π * I) * (I * ∫ y in (-T')..T', g x (ab x + y * I)) := rfl
      have := I_ne_zero
      have t : ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p = 1 / (2 * π * I) *
          (2 * π * I * ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p) := by field_simp
      rw [l, t, ← R]; ring
    rw [e, norm_mul]
    have n : ‖(1 / (2 * π * I) : ℂ)‖ ≤ 1/2 := by
      have : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by simp [abs_of_pos Real.pi_pos]
      rw [this]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.pi_gt_three])
    have h1 := hor m (t := T') (abs_of_pos T0)
    have h2 := hor m (t := -T') (by rw [abs_neg, abs_of_pos T0])
    have h3 := left' m
    have h4 := Perron.three (∫ σ in (-(2 * (m : ℝ) + 3))..(ab x), g x (σ + T' * I))
      (∫ σ in (-(2 * (m : ℝ) + 3))..(ab x), g x (σ + (-T' : ℝ) * I))
      (∫ y in (-T')..T', g x ((-(2 * (m : ℝ) + 3) : ℝ) + y * I))
    calc _ ≤ 1/2 * ((A * x ^ ab x + B) / Real.log x + (A * x ^ ab x + B) / Real.log x +
          D * (1/2) ^ m) := mul_le_mul n (h4.trans (by linarith)) (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
          have : 0 ≤ D * (1/2) ^ m := by positivity
          linarith
  -- the limit
  have xi : |x⁻¹ ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) two_ne_zero
  have ser : Tendsto (fun m : ℕ => ∑ n ∈ Finset.range (m + 1),
      (x⁻¹ ^ 2) ^ (n + 1) / (2 * ((n : ℝ) + 1))) atTop (𝓝 (-(1/2 * Real.log (1 - 1 / x ^ 2)))) := by
    have := (((Real.hasSum_pow_div_log_of_abs_lt_one xi).mul_left (1/2)).tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
    rw [show 1 - x⁻¹ ^ 2 = 1 - 1 / x ^ 2 by rw [inv_pow, one_div], mul_neg] at this
    refine this.congr fun m => Finset.sum_congr rfl fun n _ => ?_
    field_simp
  have lim : Tendsto (fun m : ℕ => ‖line x (ab x) T' -
      ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p‖) atTop
      (𝓝 ‖line x (ab x) T' - (x - ∑ ρ ∈ box T', (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) -
      Real.log (2 * π) + ((-(1/2 * Real.log (1 - 1 / x ^ 2)) : ℝ) : ℂ))‖) := by
    refine (tendsto_const_nhds.sub ?_).norm
    simp_rw [residueSum x0]
    exact tendsto_const_nhds.add ((continuous_ofReal.tendsto _).comp ser)
  have up : Tendsto (fun m : ℕ => (A * x ^ ab x + B) / Real.log x + D * (1/2) ^ m) atTop
      (𝓝 ((A * x ^ ab x + B) / Real.log x + D * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)).const_mul _)
  have fin := le_of_tendsto_of_tendsto' lim up bound
  rw [mul_zero, add_zero, ofReal_neg, ← sub_eq_add_neg] at fin
  refine fin.trans ?_
  rw [abPow hx, div_le_iff₀ (by linarith)]
  let Y := x * Real.log T ^ 2 / T
  have Y0 : 0 ≤ Y := by positivity
  have a1 : A * (Real.exp 1 * x) ≤ Real.exp 1 * K * Y := by
    simp only [A, Y]
    calc K * Real.log T ^ 2 / T' * (Real.exp 1 * x) ≤
          K * Real.log T ^ 2 / T * (Real.exp 1 * x) := by gcongr
      _ = _ := by ring
  have a2 : B ≤ 3 * C * Y := by
    simp only [B, Y]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have : Real.log T ≤ x * Real.log T ^ 2 := by nlinarith
    calc _ ≤ 3 * C * (x * Real.log T ^ 2) := by gcongr
      _ = _ := rfl
  change _ ≤ (3 * Real.exp 1 + 6 * C) * (K + 1) * Y * Real.log x
  have e0 := Real.exp_pos 1
  have z1 : 0 ≤ Real.exp 1 * K * Y := by positivity
  have z2 : 0 ≤ C * Y := by positivity
  have z3 : 0 ≤ (3 * Real.exp 1 * Y + 6 * C * K * Y) * Real.log x := by positivity
  have z4 := mul_le_mul_of_nonneg_left lx.le z1
  have z5 := mul_le_mul_of_nonneg_left lx.le z2
  nlinarith

end Arche.Lessons.ExplicitFormula.FormulaShift
