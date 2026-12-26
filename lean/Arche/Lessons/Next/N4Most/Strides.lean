import Arche.Lessons.Next.N4Most.Baire
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
Some stride hits infinitely many targets, and Croft's theorem (`top.most.strides.proof`).
The sets `G₁, G₂, …` of the prose are `G U 0, G U 1, …` here, and `F₁, F₂, …` are `F f ε 0, F f ε 1, …`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N4Most.Strides

open Set Filter Topology

/-- The strides `x > 0` with `nx ∈ U` for some `n ≥ N + 1`. -/
def G (U : Set ℝ) (N : ℕ) : Set ℝ := {x | 0 < x ∧ ∃ n : ℕ, N < n ∧ n * x ∈ U}

/-- Step 1: `G U N` is a union of open sets. -/
lemma isOpen_G {U : Set ℝ} (hU : IsOpen U) (N : ℕ) : IsOpen (G U N) := by
  have : G U N = Ioi 0 ∩ ⋃ n : ℕ, ⋃ _ : N < n, (fun x : ℝ => n * x) ⁻¹' U := by
    ext x; simp [G]
  rw [this]
  exact isOpen_Ioi.inter (isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    hU.preimage (continuous_const.mul continuous_id))

/-- Step 1: if `M > a / (b - a)`, the intervals `(na, nb)` with `n ≥ M` overlap, and so they cover
everything beyond `Ma`. -/
lemma cover {a b : ℝ} (ha : 0 < a) (hab : a < b) {M : ℕ} (hM : a / (b - a) < M) {t : ℝ}
    (ht : M * a < t) : ∃ n : ℕ, M ≤ n ∧ n * a < t ∧ t < n * b := by
  have overlap : ∀ n : ℕ, M ≤ n → ((n : ℝ) + 1) * a < n * b := by
    intro n hn
    have h1 : a / (b - a) < n := hM.trans_le (by exact_mod_cast hn)
    rw [div_lt_iff₀ (sub_pos.2 hab)] at h1
    linarith
  -- the intervals with `M ≤ n ≤ k` cover everything from `Ma` to `kb`
  have reach : ∀ k : ℕ, M ≤ k → t < k * b → ∃ n : ℕ, M ≤ n ∧ n * a < t ∧ t < n * b := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun h => ⟨M, le_rfl, ht, h⟩
    | succ k hk ih =>
      intro h
      rcases lt_or_ge t (k * b) with h' | h'
      · exact ih h'
      · refine ⟨k + 1, hk.trans k.le_succ, ?_, h⟩
        push_cast
        exact (overlap k hk).trans_le h'
  obtain ⟨k, hk⟩ := exists_nat_gt (t / b)
  have hb : 0 < b := ha.trans hab
  refine reach (max M k) (le_max_left _ _) ?_
  rw [← div_lt_iff₀ hb]
  exact hk.trans_le (by exact_mod_cast le_max_right M k)

/-- Step 1: `G U N` meets each interval `(a, b)` with `0 < a < b`. -/
lemma meets {U : Set ℝ} (hub : ¬ BddAbove U) (N : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ x ∈ Ioo a b, x ∈ G U N := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max (a / (b - a)) N)
  have hNM : N < M := by exact_mod_cast (le_max_right _ _).trans_lt hM
  obtain ⟨t, htU, ht⟩ := not_bddAbove_iff.1 hub (M * a)
  obtain ⟨n, hn, h1, h2⟩ := cover ha hab ((le_max_left _ _).trans_lt hM) ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt (hNM.trans_le hn)
  have hx1 : a < t / n := by rwa [lt_div_iff₀ hn0, mul_comm]
  have hx2 : t / n < b := by rwa [div_lt_iff₀ hn0, mul_comm]
  refine ⟨t / n, ⟨hx1, hx2⟩, ha.trans hx1, n, hNM.trans_le hn, ?_⟩
  rwa [mul_div_cancel₀ _ hn0.ne']

/-- Step 2: the points in all `G U N` are those with infinitely many multiples in `U`. -/
lemma infinite_iff {U : Set ℝ} {x : ℝ} (hx : 0 < x) :
    {n : ℕ | 0 < n ∧ n * x ∈ U}.Infinite ↔ ∀ N, x ∈ G U N := by
  constructor
  · intro h N
    obtain ⟨n, hn, hNn⟩ := h.exists_gt N
    exact ⟨hx, n, hNn, hn.2⟩
  · intro h
    refine infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨-, n, hNn, hn⟩ := h N
    exact ⟨n, ⟨(Nat.zero_le N).trans_lt hNn, hn⟩, hNn⟩

/-- An open set of the line with a point `v ≥ 0` contains an interval `(a, b)` with `0 < a < b`. -/
lemma exists_interval {W : Set ℝ} (hW : IsOpen W) {v : ℝ} (hv : v ∈ W) (h0 : 0 ≤ v) :
    ∃ a b, 0 < a ∧ a < b ∧ Ioo a b ⊆ W := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hW v hv
  refine ⟨v + ε / 2, v + ε, by linarith, by linarith, fun x hx => h ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [hx.1], hx.2⟩

/-- Step 2: most `x > 0` have infinitely many multiples in `U`. -/
lemma most {U : Set ℝ} (hU : IsOpen U) (hub : ¬ BddAbove U) :
    Baire.MostPoints fun x : Ioi (0 : ℝ) => {n : ℕ | 0 < n ∧ n * (x : ℝ) ∈ U}.Infinite := by
  refine ⟨fun N => {x | (x : ℝ) ∉ G U N}, fun N => ?_, ?_⟩
  · rintro ⟨V, hV, ⟨x, hx⟩, hVA⟩
    have closed : IsClosed {x : Ioi (0 : ℝ) | (x : ℝ) ∉ G U N} :=
      ((isOpen_G hU N).preimage continuous_subtypeVal).isClosed_compl
    rw [closed.closure_eq] at hVA
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨a, b, ha, hab, hI⟩ := exists_interval hW hx (le_of_lt x.2)
    obtain ⟨y, hy, hyG⟩ := meets hub N ha hab
    exact hVA (show (⟨y, ha.trans hy.1⟩ : Ioi (0 : ℝ)) ∈ Subtype.val ⁻¹' W from hI hy) hyG
  · ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    rw [infinite_iff x.2, not_forall]

/-- Step 2: such `x` exist in each interval `(a, b)` with `0 ≤ a < b`. -/
lemma exists_stride {U : Set ℝ} (hU : IsOpen U) (hub : ¬ BddAbove U) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : ∃ x ∈ Ioo a b, {n : ℕ | 0 < n ∧ n * x ∈ U}.Infinite := by
  have dense : ∀ N, Dense (G U N ∪ Iio 0) := by
    intro N
    rw [dense_iff_inter_open]
    rintro V hV ⟨v, hv⟩
    rcases lt_or_ge v 0 with h | h
    · exact ⟨v, hv, Or.inr h⟩
    · obtain ⟨a', b', ha', hab', hI⟩ := exists_interval hV hv h
      obtain ⟨y, hy, hyG⟩ := meets hub N ha' hab'
      exact ⟨y, hI hy, Or.inl hyG⟩
  obtain ⟨x, hx, hxG⟩ := (Baire.baire isOpen_Ioo (nonempty_Ioo.2 hab)).1 _
    (fun N => (isOpen_G hU N).union isOpen_Iio) dense
  have hx0 : 0 < x := ha.trans_lt hx.1
  exact ⟨x, hx, (infinite_iff hx0).2 fun N => (hxG N).resolve_right (not_lt.2 hx0.le)⟩

/-- Step 3: the strides `x` in `[1, 2]` with `|f (nx)| ≤ ε` for all `n ≥ N + 1`. -/
def F (f : ℝ → ℝ) (ε : ℝ) (N : ℕ) : Set (Icc (1 : ℝ) 2) := {x | ∀ n : ℕ, N < n → |f (n * x)| ≤ ε}

/-- Step 3: `F f ε N` is closed, because `f` is continuous. -/
lemma isClosed_F {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (ε : ℝ) (N : ℕ) :
    IsClosed (F f ε N) := by
  simp only [F, ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun hn => ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
  have hc : Continuous fun x : Icc (1 : ℝ) 2 => f (n * x) :=
    hf.comp_continuous (continuous_const.mul continuous_subtypeVal) fun x =>
      mul_pos hn0 (one_pos.trans_le x.2.1)
  exact isClosed_le hc.abs continuous_const

/-- Step 3: a nonempty open subset of the space `[1, 2]` contains an interval `(c, d)` with
`1 ≤ c < d ≤ 2`. -/
lemma interval_of_open {V : Set (Icc (1 : ℝ) 2)} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ c d : ℝ, 1 ≤ c ∧ c < d ∧ d ≤ 2 ∧ ∀ x : Icc (1 : ℝ) 2, c < x → x < d → x ∈ V := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hV v hv
  refine ⟨max 1 (v - r), min 2 (v + r), le_max_left _ _, ?_, min_le_left _ _, fun x h1 h2 => h ?_⟩
  · have := v.2.1
    have := v.2.2
    refine max_lt (lt_min one_lt_two ?_) (lt_min ?_ ?_) <;> linarith
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [(max_lt_iff.1 h1).2, (lt_min_iff.1 h2).2]

/-- Step 3, Croft's theorem, by the closed sets `F f ε N` and part (b) of Baire's theorem in the
complete space `[1, 2]`. -/
lemma croft {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (h : ∀ x, 0 < x → Tendsto (fun n : ℕ => f (n * x)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  -- it is enough to have `|f t| ≤ ε` for all large `t`
  suffices H : ∀ ε > 0, ∃ B : ℝ, ∀ t, B < t → |f t| ≤ ε by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨B, hB⟩ := H (ε / 2) (half_pos hε)
    refine ⟨B + 1, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hB t (by linarith)).trans_lt (half_lt_self hε)
  intro ε hε
  -- the sets `F f ε N` cover `[1, 2]`
  have covered : (univ : Set (Icc (1 : ℝ) 2)) ⊆ ⋃ N, F f ε N := by
    intro x _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h x (one_pos.trans_le x.2.1)) ε hε
    refine mem_iUnion.2 ⟨N, fun n hn => ?_⟩
    have := hN n hn.le
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have : Nonempty (Icc (1 : ℝ) 2) := ⟨⟨1, le_rfl, one_le_two⟩⟩
  -- so one of them contains an interval `(c, d)`
  obtain ⟨N, V, hV, hne, -, hVF⟩ :=
    (Baire.baire (X := Icc (1 : ℝ) 2) isOpen_univ univ_nonempty).2.1 _ (isClosed_F hf ε) covered
  obtain ⟨c, d, hc, hcd, hd, hI⟩ := interval_of_open hV hne
  -- the multiples of `(c, d)` from `M` on cover everything beyond `Mc`
  obtain ⟨M, hM⟩ := exists_nat_gt (max (c / (d - c)) N)
  have hNM : N < M := by exact_mod_cast (le_max_right _ _).trans_lt hM
  refine ⟨M * c, fun t ht => ?_⟩
  obtain ⟨n, hn, h1, h2⟩ :=
    cover (one_pos.trans_le hc) hcd ((le_max_left _ _).trans_lt hM) ht
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt (hNM.trans_le hn)
  have hx1 : c < t / n := by rwa [lt_div_iff₀ hn0, mul_comm]
  have hx2 : t / n < d := by rwa [div_lt_iff₀ hn0, mul_comm]
  have hx := hVF (hI ⟨t / n, hc.trans hx1.le, hx2.le.trans hd⟩ hx1 hx2) n (hNM.trans_le hn)
  rwa [mul_div_cancel₀ _ hn0.ne'] at hx

/-- `top.most.strides.proof`. (a) Let `U ⊆ (0, ∞)` be open and not bounded. For most `x` in
`(0, ∞)` there are infinitely many positive integers `n` with `nx ∈ U`, and such `x` exist in each
interval `(a, b)` with `0 ≤ a < b`. (b) (Croft) If `f` is continuous on `(0, ∞)` and
`f (x), f (2x), f (3x), …` converges to `0` for each `x > 0`, then `f (t) → 0` for `t → ∞`. -/
theorem strides :
    (∀ U : Set ℝ, U ⊆ Ioi 0 → IsOpen U → ¬ BddAbove U →
      (Baire.MostPoints fun x : Ioi (0 : ℝ) => {n : ℕ | 0 < n ∧ n * (x : ℝ) ∈ U}.Infinite) ∧
      ∀ a b : ℝ, 0 ≤ a → a < b → ∃ x ∈ Ioo a b, {n : ℕ | 0 < n ∧ n * x ∈ U}.Infinite) ∧
    (∀ f : ℝ → ℝ, ContinuousOn f (Ioi 0) →
      (∀ x, 0 < x → Tendsto (fun n : ℕ => f (n * x)) atTop (𝓝 0)) → Tendsto f atTop (𝓝 0)) :=
  ⟨fun _ _ hU hub => ⟨most hU hub, fun _ _ ha hab => exists_stride hU hub ha hab⟩,
    fun _ hf h => croft hf h⟩

/-! ### The remarks: part (b) from part (a), and the roots of the primes -/

/-- The first remark of `top.most.strides.proof`: Croft's theorem also follows from part (a). -/
theorem croft_from_a {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (h : ∀ x, 0 < x → Tendsto (fun n : ℕ => f (n * x)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  by_contra hno
  -- some `ε` is exceeded on an unbounded open set
  obtain ⟨ε, hε, hU⟩ : ∃ ε > 0, ¬ BddAbove (Ioi 0 ∩ {t | ε < |f t|}) := by
    by_contra hall
    push Not at hall
    refine hno (Metric.tendsto_atTop.2 fun ε hε => ?_)
    obtain ⟨B, hB⟩ := hall (ε / 2) (half_pos hε)
    refine ⟨max B 0 + 1, fun t ht => ?_⟩
    have h1 : B < t := by linarith [le_max_left B 0]
    have h2 : 0 < t := by linarith [le_max_right B 0]
    rw [Real.dist_eq, sub_zero]
    by_contra hlt
    exact absurd (hB ⟨h2, show ε / 2 < |f t| by linarith⟩) (not_le.2 h1)
  have hopen : IsOpen (Ioi 0 ∩ {t | ε < |f t|}) :=
    hf.abs.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  obtain ⟨x, hx, hinf⟩ := exists_stride hopen hU zero_le_one one_lt_two
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h x (zero_lt_one.trans hx.1)) ε hε
  obtain ⟨n, hn, hNn⟩ := hinf.exists_gt N
  have := hN n hNn.le
  rw [Real.dist_eq, sub_zero] at this
  exact lt_asymm this hn.2.2

open Classical in
/-- The function that is `1` at the roots of the prime numbers and `0` elsewhere. -/
noncomputable def root (t : ℝ) : ℝ := if ∃ p : ℕ, p.Prime ∧ t = √p then 1 else 0

/-- If two multiples of `x` are roots of primes, the primes are equal. -/
lemma same_prime {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 0 < n) (hm : 0 < m) {x : ℝ}
    (h1 : n * x = √p) (h2 : m * x = √q) : p = q := by
  have e1 : (n : ℝ) ^ 2 * x ^ 2 = p := by rw [← mul_pow, h1, Real.sq_sqrt (Nat.cast_nonneg p)]
  have e2 : (m : ℝ) ^ 2 * x ^ 2 = q := by rw [← mul_pow, h2, Real.sq_sqrt (Nat.cast_nonneg q)]
  have e : n ^ 2 * q = m ^ 2 * p := by
    have : (n : ℝ) ^ 2 * q = m ^ 2 * p := by rw [← e1, ← e2]; ring
    exact_mod_cast this
  by_contra hne
  have := congrArg (fun k => k.factorization p) e
  simp only [Nat.factorization_mul (pow_ne_zero 2 hn.ne') hq.ne_zero,
    Nat.factorization_mul (pow_ne_zero 2 hm.ne') hp.ne_zero, Nat.factorization_pow,
    add_apply, smul_apply, smul_eq_mul, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 h) : ¬ p ∣ q)] at this
  omega

/-- The second remark of `top.most.strides.proof`: in (b) the function must be continuous. For the
function `root` at most one multiple of each `x > 0` has the value `1`, so the values at the
multiples converge to `0`, but `root t` does not tend to `0`. -/
theorem roots_of_primes :
    (∀ x : ℝ, 0 < x → {n : ℕ | 0 < n ∧ root (n * x) = 1}.Subsingleton) ∧
    (∀ x : ℝ, 0 < x → Tendsto (fun n : ℕ => root (n * x)) atTop (𝓝 0)) ∧
    ¬ Tendsto root atTop (𝓝 0) := by
  have value : ∀ t, root t ≠ 0 → ∃ p : ℕ, p.Prime ∧ t = √p := by
    intro t h
    by_contra hno
    exact h (ite_eq_right hno)
  have once : ∀ x : ℝ, 0 < x → ∀ n m : ℕ, 0 < n → 0 < m → root (n * x) ≠ 0 → root (m * x) ≠ 0 →
      n = m := by
    intro x hx n m hn hm h1 h2
    obtain ⟨p, hp, e1⟩ := value _ h1
    obtain ⟨q, hq, e2⟩ := value _ h2
    obtain rfl := same_prime hp hq hn hm e1 e2
    exact_mod_cast mul_right_cancel₀ hx.ne' (e1.trans e2.symm)
  refine ⟨fun x hx n hn m hm => once x hx n m hn.1 hm.1 (by rw [hn.2]; exact one_ne_zero)
    (by rw [hm.2]; exact one_ne_zero), fun x hx => ?_, fun h => ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    by_cases hex : ∃ k : ℕ, 0 < k ∧ root (k * x) ≠ 0
    · obtain ⟨k, hk, hkx⟩ := hex
      filter_upwards [eventually_gt_atTop k] with n hn
      by_contra h0
      exact hn.ne (once x hx k n hk (hk.trans hn) hkx (Ne.symm h0))
    · push Not at hex
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (hex n hn).symm
  · obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 h 1 one_pos
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (⌈(max B 0) ^ 2⌉₊)
    have h1 : B ≤ √p := (le_max_left B 0).trans
      (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hle)))
    have := hB _ h1
    rw [root, ite_eq_left ⟨p, hp, rfl⟩] at this
    norm_num at this

end Arche.Lessons.Next.N4Most.Strides
