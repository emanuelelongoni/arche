import Arche.Lessons.LatticePolytopes.SharedPlane
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Pi.Interval

/-! A compact convex set in the plane without lattice points is thin in some integer direction. -/

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Flatness
open Set MeasureTheory SharedPlane Pointwise

/-- The product `⟨c, x⟩`. -/
def dot (c : Z) (x : V) : ℝ := c 0 * x 0 + c 1 * x 1

lemma dot_add (c : Z) (x y : V) : dot c (x + y) = dot c x + dot c y := by simp [dot]; ring
lemma dot_sub (c : Z) (x y : V) : dot c (x - y) = dot c x - dot c y := by simp [dot]; ring
lemma dot_smul (c : Z) (s : ℝ) (x : V) : dot c (s • x) = s * dot c x := by simp [dot]; ring

lemma dot_continuous (c : Z) : Continuous (dot c) := by unfold dot; fun_prop

/-! ### Step 1 -/

/-- A compact set without lattice points can be enlarged. -/
lemma enlarge (K : Set V) (hK : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (free : ∀ z : Z, real z ∉ K) :
    ∃ K', K ⊆ K' ∧ IsCompact K' ∧ Convex ℝ K' ∧ (interior K').Nonempty ∧
      ∀ z : Z, real z ∉ K' := by
  have cl : IsClosed (range real) := by
    have : range real = ⋂ i, (fun x : V => x i) ⁻¹' range ((↑) : ℤ → ℝ) := by
      ext x
      rw [mem_iInter]
      constructor
      · rintro ⟨z, rfl⟩ i; exact ⟨z i, rfl⟩
      · intro h; choose z hz using h; exact ⟨z, funext hz⟩
    rw [this]
    exact isClosed_iInter fun i =>
      Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply i)
  have dis : Disjoint K (range real) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨z, rfl⟩
    exact free z hx
  obtain ⟨δ, δ0, hδ⟩ := dis.exists_cthickenings hK cl
  refine ⟨Metric.cthickening δ K, Metric.self_subset_cthickening _, hK.cthickening,
    cv.cthickening δ, ?_, fun z hz => ?_⟩
  · obtain ⟨x, hx⟩ := ne
    refine ⟨x, interior_mono (Metric.thickening_subset_cthickening δ K) ?_⟩
    rw [Metric.isOpen_thickening.interior_eq]
    exact Metric.self_subset_thickening δ0 K hx
  · exact Set.disjoint_left.mp hδ hz (Metric.self_subset_cthickening _ ⟨z, rfl⟩)

/-- The facts about `D = K - K` and its norm, the gauge of `D`. -/
structure Norm (D : Set V) : Prop where
  convex : Convex ℝ D
  compact : IsCompact D
  symm : ∀ x ∈ D, -x ∈ D
  zero : D ∈ nhds 0

lemma difference (K : Set V) (hK : IsCompact K) (cv : Convex ℝ K) (int : (interior K).Nonempty) :
    Norm (K - K) := by
  refine ⟨cv.sub cv, by rw [sub_eq_add_neg]; exact hK.add hK.neg, ?_, ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, by simp⟩
  · obtain ⟨x, hx⟩ := int
    have : interior K - {x} ∈ nhds (0 : V) :=
      (isOpen_interior.sub_right).mem_nhds ⟨x, hx, x, rfl, sub_self x⟩
    exact Filter.mem_of_superset this
      (sub_subset_sub interior_subset (singleton_subset_iff.mpr (interior_subset hx)))

namespace Norm
variable {D : Set V} (h : Norm D)
include h

lemma bounded : Bornology.IsVonNBounded ℝ D :=
  NormedSpace.isVonNBounded_iff ℝ |>.mpr h.compact.isBounded

lemma pos {x : V} (hx : x ≠ 0) : 0 < gauge D x :=
  (gauge_pos (absorbent_nhds_zero h.zero) h.bounded).mpr hx

/-- The least factor is attained. -/
lemma attained (x : V) (hx : x ≠ 0) : ∃ d ∈ D, x = gauge D x • d := by
  have p := h.pos hx
  refine ⟨(gauge D x)⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ p.ne', one_smul]⟩
  have : (gauge D x)⁻¹ • x ∈ closure D := by
    rw [← gauge_le_one_iff_mem_closure h.convex h.zero, gauge_smul_of_nonneg (by positivity),
      smul_eq_mul, inv_mul_cancel₀ p.ne']
  rwa [h.compact.isClosed.closure_eq] at this

lemma smul (s : ℝ) (x : V) : gauge D (s • x) = |s| * gauge D x := by
  rcases le_total 0 s with hs | hs
  · rw [gauge_smul_of_nonneg hs, abs_of_nonneg hs, smul_eq_mul]
  · rw [← gauge_neg h.symm, ← neg_smul, gauge_smul_of_nonneg (by linarith), abs_of_nonpos hs,
      smul_eq_mul]

lemma add (x y : V) : gauge D (x + y) ≤ gauge D x + gauge D y :=
  gauge_add_le h.convex (absorbent_nhds_zero h.zero) x y

/-- A nonempty set of lattice points has a shortest element: bounded sets contain only finitely
many lattice points. -/
lemma least (S : Set Z) (hS : S.Nonempty) :
    ∃ u ∈ S, ∀ z ∈ S, gauge D (real u) ≤ gauge D (real z) := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨r, r0, hr⟩ := h.compact.isBounded.subset_closedBall_lt 0 0
  let R := gauge D (real a) * r
  have fin : {z | z ∈ S ∧ gauge D (real z) ≤ gauge D (real a)}.Finite := by
    refine (finite_Icc (fun _ => ⌊-R⌋ : Z) (fun _ => ⌈R⌉)).subset ?_
    rintro z ⟨-, hz⟩
    have b := le_gauge_of_subset_closedBall (x := real z) (absorbent_nhds_zero h.zero) r0.le hr
    have : ‖real z‖ ≤ R := (div_le_iff₀ r0).mp (b.trans hz)
    have c (i) : |(z i : ℝ)| ≤ R := (norm_le_pi_norm (real z) i).trans this
    constructor <;> intro i
    · have := (abs_le.mp (c i)).1
      exact_mod_cast (Int.floor_le (-R)).trans this
    · have := (abs_le.mp (c i)).2
      exact_mod_cast this.trans (Int.le_ceil R)
  obtain ⟨u, hu, min⟩ := fin.exists_minimalFor (fun z => gauge D (real z)) _ ⟨a, ha, le_rfl⟩
  refine ⟨u, hu.1, fun z hz => ?_⟩
  rcases le_total (gauge D (real z)) (gauge D (real a)) with l | l
  · rcases le_total (gauge D (real u)) (gauge D (real z)) with m | m
    · exact m
    · exact min ⟨hz, l⟩ m
  · exact hu.2.trans l

/-! ### Step 2 -/

/-- Two short vectors `u`, `v` with determinant 1, and the direction `c`. -/
lemma short : ∃ u v c : Z, u ≠ 0 ∧ c = ![-u 1, u 0] ∧ dot c (real u) = 0 ∧ dot c (real v) = 1 ∧
    u 0 * v 1 - u 1 * v 0 = 1 ∧ gauge D (real u) ≤ gauge D (real v) ∧
    ∀ z : Z, dot c (real z) = 1 → gauge D (real v) ≤ gauge D (real z) := by
  obtain ⟨u, hu, umin⟩ := h.least {z | z ≠ 0} ⟨1, one_ne_zero⟩
  -- otherwise a proper part of `u` would be shorter
  have co : IsCoprime (u 0) (u 1) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set g := Int.gcd (u 0) (u 1) with hg
    have g0 : g ≠ 0 := by
      intro e
      obtain ⟨a, b⟩ := Int.gcd_eq_zero_iff.mp (hg ▸ e)
      exact hu (by funext i; fin_cases i <;> assumption)
    obtain ⟨a, ha⟩ : (g : ℤ) ∣ u 0 := Int.gcd_dvd_left _ _
    obtain ⟨b, hb⟩ : (g : ℤ) ∣ u 1 := Int.gcd_dvd_right _ _
    have e : real u = (g : ℝ) • real ![a, b] := by
      funext i
      fin_cases i
      · simp [real, ha]
      · simp [real, hb]
    have part : ![a, b] ≠ 0 := by
      intro z
      have a0 : a = 0 := congrFun z 0
      have b0 : b = 0 := congrFun z 1
      exact hu (by funext i; fin_cases i <;> simp [ha, hb, a0, b0])
    have p : 0 < gauge D (real ![a, b]) := h.pos fun z => part (real_inj (by rw [z]; funext i; simp [real]))
    have := umin _ part
    rw [e, h.smul, abs_of_nonneg (by positivity)] at this
    have : (g : ℝ) ≤ 1 := by
      by_contra! l
      nlinarith
    have : g ≤ 1 := by exact_mod_cast this
    omega
  let c : Z := ![-u 1, u 0]
  have dotc (z : Z) : dot c (real z) = (u 0 * z 1 - u 1 * z 0 : ℤ) := by
    simp [dot, c, real]; ring
  obtain ⟨a, b, ab⟩ := co
  obtain ⟨v, hv, vmin⟩ := h.least {z | dot c (real z) = 1} ⟨![-b, a], by
    rw [mem_ofPred_eq, dotc, ← Int.cast_one, Int.cast_inj]; simp; linarith⟩
  have det : u 0 * v 1 - u 1 * v 0 = 1 := by
    have : dot c (real v) = 1 := hv
    rw [dotc] at this; exact_mod_cast this
  refine ⟨u, v, c, hu, rfl, ?_, hv, det, umin v ?_, vmin⟩
  · rw [dotc, ← Int.cast_zero, Int.cast_inj]; ring
  · rintro rfl; simp at det

end Norm

/-- As the determinant is 1, `u` and `v` are a basis; the coefficients are given by formulas with
whole numbers. -/
lemma basis (u v : Z) (det : u 0 * v 1 - u 1 * v 0 = 1) (x : V) :
    x = (x 0 * v 1 - x 1 * v 0) • real u + (u 0 * x 1 - u 1 * x 0) • real v := by
  have d : (u 0 : ℝ) * v 1 - u 1 * v 0 = 1 := by exact_mod_cast det
  funext i
  fin_cases i
  · simp [real]; linear_combination -x 0 * d
  · simp [real]; linear_combination -x 1 * d

/-! ### Step 3 -/

/-- If both vectors are short, translates of a parallelogram in `K` cover the plane. -/
lemma covers (K : Set V) (cv : Convex ℝ K) (ne : K.Nonempty) (h : Norm (K - K)) (u v : Z)
    (hu : u ≠ 0) (hv : v ≠ 0) (det : u 0 * v 1 - u 1 * v 0 = 1)
    (small : gauge (K - K) (real u) + gauge (K - K) (real v) ≤ 1) : ∃ z : Z, real z ∈ K := by
  have nz (z : Z) (hz : z ≠ 0) : real z ≠ 0 := fun e => hz (real_inj (by rw [e]; funext i; simp [real]))
  obtain ⟨_, ⟨x, hx, x', hx', rfl⟩, eu⟩ := h.attained _ (nz u hu)
  obtain ⟨_, ⟨y, hy, y', hy', rfl⟩, ev⟩ := h.attained _ (nz v hv)
  have a0 : 0 ≤ gauge (K - K) (real u) := gauge_nonneg _
  have b0 : 0 ≤ gauge (K - K) (real v) := gauge_nonneg _
  set α := gauge (K - K) (real u)
  set β := gauge (K - K) (real v)
  obtain ⟨q, hq⟩ := ne
  let p := α • x' + β • y' + (1 - α - β) • q
  have box (s r : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
      p + s • real u + r • real v ∈ K := by
    have e : p + s • real u + r • real v = α • ((1 - s) • x' + s • x)
        + β • ((1 - r) • y' + r • y) + (1 - α - β) • q := by
      rw [eu, ev]; simp only [p]; module
    have m1 := cv hx' hx (by linarith [hs.2]) hs.1 (by ring : 1 - s + s = 1)
    have m2 := cv hy' hy (by linarith [hr.2]) hr.1 (by ring : 1 - r + r = 1)
    rw [e]
    have := cv.sum_mem (t := Finset.univ) (w := ![α, β, 1 - α - β])
      (z := ![(1 - s) • x' + s • x, (1 - r) • y' + r • y, q])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]) (by intro i _; fin_cases i <;> simpa)
    simpa [Fin.sum_univ_three] using this
  -- reduce the coefficients of `-p` modulo 1
  have co := basis u v det (-p)
  set a := (-p) 0 * v 1 - (-p) 1 * v 0
  set b := u 0 * (-p) 1 - u 1 * (-p) 0
  refine ⟨-⌊a⌋ • u + -⌊b⌋ • v, ?_⟩
  have : real (-⌊a⌋ • u + -⌊b⌋ • v)
      = p + Int.fract a • real u + Int.fract b • real v := by
    have hp : p = -(a • real u + b • real v) := by rw [← co, neg_neg]
    have l : real (-⌊a⌋ • u + -⌊b⌋ • v)
        = (-(⌊a⌋ : ℝ)) • real u + (-(⌊b⌋ : ℝ)) • real v := by funext i; simp [real]
    rw [l, hp, ← Int.self_sub_floor a, ← Int.self_sub_floor b]; module
  rw [this]
  exact box _ _ ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩
    ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩

/-! ### Step 4 -/

/-- The width of a set with interior points. -/
lemma width (K : Set V) (hK : IsCompact K) (cv : Convex ℝ K) (int : (interior K).Nonempty)
    (free : ∀ z : Z, real z ∉ K) : ∃ c : Z, c ≠ 0 ∧ ∀ x ∈ K - K, dot c x < 4 := by
  have h := difference K hK cv int
  obtain ⟨u, v, c, hu, rfl, cu, cv', det, uv, vmin⟩ := h.short
  have hv : v ≠ 0 := by rintro rfl; simp at det
  have big : 1 < gauge (K - K) (real u) + gauge (K - K) (real v) := by
    by_contra! s
    obtain ⟨z, hz⟩ := covers K cv (int.mono interior_subset) h u v hu hv det s
    exact free z hz
  refine ⟨![-u 1, u 0], ?_, fun x hx => ?_⟩
  · intro e
    have e0 : -u 1 = 0 := congrFun e 0
    have e1 : u 0 = 0 := congrFun e 1
    exact hu (by funext i; fin_cases i; exacts [e1, neg_eq_zero.mp e0])
  set c : Z := ![-u 1, u 0] with hc
  set w := dot c x with hw
  rcases le_or_gt w 0 with neg | w0
  · linarith
  -- `v - x/w` is a multiple of `u`
  have coef : dot c (real v - w⁻¹ • x) = 0 := by
    rw [dot_sub, cv', dot_smul, ← hw, inv_mul_cancel₀ w0.ne', sub_self]
  have b := basis u v det (real v - w⁻¹ • x)
  set y := real v - w⁻¹ • x with hy
  have : (u 0 : ℝ) * y 1 - u 1 * y 0 = 0 := by rw [← coef]; simp [dot, hc]; ring
  rw [this, zero_smul, add_zero] at b
  set s := y 0 * v 1 - y 1 * v 0
  let z : Z := v - round s • u
  have ez : real z = w⁻¹ • x + (s - round s) • real u := by
    have l : real z = real v - (round s : ℝ) • real u := by funext i; simp [z, real]
    have k : real v = w⁻¹ • x + s • real u := by rw [← b, hy]; abel
    rw [l, k]; module
  have cz : dot c (real z) = 1 := by
    rw [ez, dot_add, dot_smul, dot_smul, cu, ← hw, inv_mul_cancel₀ w0.ne', mul_zero, add_zero]
  have l1 : gauge (K - K) (real v) ≤ w⁻¹ + gauge (K - K) (real v) / 2 := calc
    _ ≤ gauge (K - K) (real z) := vmin z cz
    _ ≤ gauge (K - K) (w⁻¹ • x) + gauge (K - K) ((s - round s) • real u) := by
        rw [ez]; exact h.add _ _
    _ = w⁻¹ * gauge (K - K) x + |s - round s| * gauge (K - K) (real u) := by
        rw [h.smul, h.smul, abs_of_pos (inv_pos.mpr w0)]
    _ ≤ w⁻¹ * 1 + 1 / 2 * gauge (K - K) (real v) := by
        have g0 := gauge_nonneg (s := K - K) (real u)
        exact add_le_add (mul_le_mul_of_nonneg_left (gauge_le_one_of_mem hx) (inv_pos.mpr w0).le)
          (mul_le_mul (abs_sub_round s) uv g0 (by norm_num))
    _ = _ := by ring
  have : 4⁻¹ < w⁻¹ := by linarith
  exact (inv_lt_inv₀ (by norm_num) w0).mp this

/-- `geo.lattice-polytopes.flatness.proof`: the greatest and the least value of `⟨c, x⟩` on `K` are
attained, and their difference is less than 4. -/
theorem flatness (K : Set V) (hK : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (free : ∀ z : Z, real z ∉ K) :
    ∃ c : Z, c ≠ 0 ∧ ∃ x ∈ K, ∃ y ∈ K, IsMaxOn (dot c) K x ∧ IsMinOn (dot c) K y ∧
      dot c x - dot c y < 4 := by
  obtain ⟨K', sub, hK', cv', int, free'⟩ := enlarge K hK cv ne free
  obtain ⟨c, c0, h⟩ := width K' hK' cv' int free'
  obtain ⟨x, hx, max⟩ := hK.exists_isMaxOn ne (dot_continuous c).continuousOn
  obtain ⟨y, hy, min⟩ := hK.exists_isMinOn ne (dot_continuous c).continuousOn
  refine ⟨c, c0, x, hx, y, hy, max, min, ?_⟩
  rw [← dot_sub]
  exact h _ ⟨x, sub hx, y, sub hy, rfl⟩

/-- So `K` meets at most four of the lines `⟨c, x⟩ = m`. -/
theorem four_lines (K : Set V) (hK : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty)
    (free : ∀ z : Z, real z ∉ K) :
    ∃ c : Z, c ≠ 0 ∧ {m : ℤ | ∃ x ∈ K, dot c x = m}.encard ≤ 4 := by
  obtain ⟨c, c0, x, -, y, -, max, min, lt⟩ := flatness K hK cv ne free
  refine ⟨c, c0, (encard_le_encard (t := Icc ⌈dot c y⌉ ⌊dot c x⌋) ?_).trans ?_⟩
  · rintro m ⟨z, hz, e⟩
    exact ⟨Int.ceil_le.mpr (e ▸ min hz), Int.le_floor.mpr (e ▸ max hz)⟩
  · rw [← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Int.card_Icc]
    have : (⌊dot c x⌋ : ℝ) - ⌈dot c y⌉ < 4 := by
      linarith [Int.floor_le (dot c x), Int.le_ceil (dot c y)]
    have : ⌊dot c x⌋ - ⌈dot c y⌉ < 4 := by exact_mod_cast this
    have : (⌊dot c x⌋ + 1 - ⌈dot c y⌉).toNat ≤ 4 := by omega
    exact_mod_cast this

/-- The rectangle `[0,N] × [1/4,3/4]` has the area `N/2` and contains no lattice point. -/
theorem rectangle (N : ℕ) : let R : Set V := Icc ![0, 1 / 4] ![(N : ℝ), 3 / 4]
    IsCompact R ∧ Convex ℝ R ∧ (∀ z : Z, real z ∉ R) ∧ volume R = ENNReal.ofReal (N / 2) := by
  refine ⟨isCompact_Icc, convex_Icc _ _, fun z hz => ?_, ?_⟩
  · have h1 : (1 / 4 : ℝ) ≤ z 1 := hz.1 1
    have h2 : (z 1 : ℝ) ≤ 3 / 4 := hz.2 1
    have a : (0 : ℝ) < z 1 := by linarith
    have b : (z 1 : ℝ) < 1 := by linarith
    have a' : 0 < z 1 := by exact_mod_cast a
    have b' : z 1 < 1 := by exact_mod_cast b
    omega
  · rw [Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by simp)]
    congr 1; simp; ring

end Arche.Lessons.LatticePolytopes.Flatness
