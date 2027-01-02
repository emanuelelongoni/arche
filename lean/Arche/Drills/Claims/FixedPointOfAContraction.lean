import Arche.Developments.OneProof.Room
import Arche.Developments.RepeatingAStep.Claim5
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic

/-! Certificates for the claims on the page of `ana.contract.banach`. -/

set_option autoImplicit false

open Filter Topology
open Arche.Developments.OneProof (Room.banach')
open Arche.Developments.RepeatingAStep (Claim5.T Claim5.I)

namespace Arche.Drills.Claims.FixedPointOfAContraction

/-- The definition of the page: for some fixed number `q < 1` the map `T` brings any two points
closer at least by the factor `q`. -/
def Contraction {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  ∃ q < 1, ∀ x y, dist (T x) (T y) ≤ q * dist x y

/-- Banach's theorem on a complete part `s` of a space, which `T` does not leave. -/
theorem banach_on {X : Type*} [MetricSpace X] {s : Set X} (hs : IsComplete s) (hne : s.Nonempty)
    {T : X → X} (hm : ∀ x ∈ s, T x ∈ s) {q : ℝ} (q1 : q < 1)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ q * dist x y) : ∃! p, p ∈ s ∧ T p = p := by
  have := hs.completeSpace_coe
  have := hne.to_subtype
  obtain ⟨p, hp, hu, -⟩ := Room.banach' q1 (fun x : s => (⟨T x, hm x x.2⟩ : s))
    fun x y => h x x.2 y y.2
  exact ⟨p, ⟨p.2, congrArg Subtype.val hp⟩, fun y hy =>
    congrArg Subtype.val (hu ⟨y, hy.1⟩ (Subtype.ext hy.2))⟩

/-- A contraction has at most one fixed point. -/
theorem unique {X : Type*} [MetricSpace X] {T : X → X} (h : Contraction T) {x y : X}
    (hx : T x = x) (hy : T y = y) : x = y := by
  obtain ⟨q, q1, h⟩ := h
  have := h x y
  rw [hx, hy] at this
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])

/-- `T ^ n` brings any two points closer by the factor `q ^ n`. -/
theorem iterate_le {X : Type*} [MetricSpace X] {T : X → X} {q : ℝ} (q0 : 0 ≤ q)
    (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y) (n : ℕ) (x y : X) :
    dist (T^[n] x) (T^[n] y) ≤ q ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left ih q0)

/-- `ana.contract.banach#town`: there is a fixed point `p`, and for each such `p` the sets `T ^ n (X)`
are nested and have `p` as their only common point. `R` bounds the distances in `X`. -/
theorem town {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hb : ∃ R, ∀ x y : X, dist x y ≤ R) (T : X → X) (hT : Contraction T) :
    (∃ p, T p = p) ∧ ∀ p, T p = p →
      (∀ n : ℕ, T^[n + 1] '' Set.univ ⊆ T^[n] '' Set.univ) ∧
      ⋂ n : ℕ, T^[n] '' Set.univ = {p} := by
  obtain ⟨q, q1, h⟩ := hT
  refine ⟨(Room.banach' q1 T h).imp fun p hp => hp.1, fun p hp => ⟨?_, ?_⟩⟩
  · rintro n _ ⟨x, -, rfl⟩
    exact ⟨T x, trivial, rfl⟩
  · obtain ⟨R, hR⟩ := hb
    have h' : ∀ x y, dist (T x) (T y) ≤ max q 0 * dist x y := fun x y =>
      (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    have q0 : 0 ≤ max q 0 := le_max_right _ _
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_iInter.mpr fun n =>
      ⟨p, trivial, Function.iterate_fixed hp n⟩, fun y hy => dist_le_zero.mp ?_⟩
    have l := (tendsto_pow_atTop_nhds_zero_of_lt_one q0 (max_lt q1 one_pos)).mul_const R
    rw [zero_mul] at l
    refine ge_of_tendsto' l fun n => ?_
    obtain ⟨x, -, rfl⟩ := Set.mem_iInter.mp hy n
    calc dist (T^[n] x) p = dist (T^[n] x) (T^[n] p) := by rw [Function.iterate_fixed hp n]
      _ ≤ max q 0 ^ n * dist x p := iterate_le q0 h' n x p
      _ ≤ max q 0 ^ n * R := mul_le_mul_of_nonneg_left (hR x p) (pow_nonneg q0 n)

/-- `ana.contract.banach#table`, line 2: the step towards `√2`. -/
theorem table_root :
    (∀ x ∈ Set.Icc (1 : ℝ) 2, (x + 2 / x) / 2 ∈ Set.Icc (1 : ℝ) 2) ∧
    (∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ y ∈ Set.Icc (1 : ℝ) 2,
      |(x + 2 / x) / 2 - (y + 2 / y) / 2| ≤ 1 / 2 * |x - y|) ∧
    √2 ∈ Set.Icc (1 : ℝ) 2 ∧ ∀ x ∈ Set.Icc (1 : ℝ) 2, (x + 2 / x) / 2 = x ↔ x = √2 := by
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  refine ⟨fun x ⟨h1, h2⟩ => ?_, fun x ⟨h1, _⟩ y ⟨h3, _⟩ => ?_, ⟨by nlinarith, by nlinarith⟩,
    fun x ⟨h1, _⟩ => ?_⟩
  · have hx : 0 < x := by linarith
    have e : x * (2 / x) = 2 := by field_simp
    have h : 1 ≤ 2 / x := (one_le_div hx).mpr h2
    have h' : 2 / x ≤ 2 := (div_le_iff₀ hx).mpr (by linarith)
    constructor
    · linarith
    · linarith
  · have hx : 0 < x := by linarith
    have hy : 0 < y := by linarith
    have e : (x + 2 / x) / 2 - (y + 2 / y) / 2 = (1 / 2 - 1 / (x * y)) * (x - y) := by
      field_simp
      ring
    have h : 1 / (x * y) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    have h' : 0 < 1 / (x * y) := by positivity
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  · have hx : 0 < x := by linarith
    rw [eq_comm (b := √2), Real.sqrt_eq_iff_eq_sq (by norm_num) hx.le]
    field_simp
    constructor <;> intro h <;> linarith

/-- `ana.contract.banach#table`, line 3. The points are the continuous functions on `[0, 1/2]`. In the
integral `f` is continued by its end values, which play no role, as `t ≤ 1/2`. -/
theorem table_exp :
    ∃ T : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) → C(Set.Icc (0 : ℝ) (1 / 2), ℝ),
      (∀ f t, T f t = 1 + ∫ s in (0 : ℝ)..t, Set.IccExtend (by norm_num : (0 : ℝ) ≤ 1 / 2) f s) ∧
      (∀ f g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ),
        IsGreatest (Set.range fun t => |f t - g t|) (dist f g)) ∧
      (∀ f g, dist (T f) (T g) ≤ 1 / 2 * dist f g) ∧
      ∃ e : C(Set.Icc (0 : ℝ) (1 / 2), ℝ), (∀ t, e t = Real.exp t) ∧ ∀ f, T f = f ↔ f = e := by
  obtain ⟨h1, h2, h3, -, h4, -⟩ := Arche.Developments.RepeatingAStep.Claim5.certificate
  exact ⟨Claim5.T, h2, h1, h3, h4⟩

/-- `ana.contract.banach#table`, line 4, for every `n`, `0` included. -/
theorem table_rows (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (q : ℝ) (q1 : q < 1)
    (hB : ∀ i, ∑ j, |B i j| ≤ q) :
    (1 ≤ n → ∀ x y : Fin n → ℝ, IsGreatest (Set.range fun i => |x i - y i|) (dist x y)) ∧
    (∀ x y : Fin n → ℝ, dist (B.mulVec x + b) (B.mulVec y + b) ≤ q * dist x y) ∧
    ∃! x : Fin n → ℝ, x = B.mulVec x + b := by
  have h : ∀ x y : Fin n → ℝ, dist (B.mulVec x + b) (B.mulVec y + b) ≤ q * dist x y := by
    intro x y
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim x y]; simp
    have q0 : 0 ≤ q := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hB i₀)
    rw [dist_add_right, dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      ← Finset.sum_sub_distrib]
    calc |∑ j, (B i j * x j - B i j * y j)| ≤ ∑ j, |B i j * x j - B i j * y j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |B i j| * dist x y := Finset.sum_le_sum fun j _ => by
          rw [← mul_sub, abs_mul, ← Real.dist_eq]
          exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)
      _ ≤ q * dist x y := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hB i) dist_nonneg
  refine ⟨fun hn x y => ?_, h, ?_⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => |x i - y i|
    refine ⟨⟨i, le_antisymm (dist_le_pi_dist x y i) ?_⟩, ?_⟩
    · exact (dist_pi_le_iff (abs_nonneg _)).mpr hi
    · rintro _ ⟨j, rfl⟩
      exact dist_le_pi_dist x y j
  · obtain ⟨p, hp, hu, -⟩ := Room.banach' q1 (fun x => B.mulVec x + b) h
    exact ⟨p, hp.symm, fun y hy => hu y hy.symm⟩

/-- `ana.contract.banach#table`, line 5: a matrix `P` that shares out attention, with the chance `0.85`
to follow a link. -/
theorem table_pages (n : ℕ) (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ) (h0 : ∀ i j, 0 ≤ P i j)
    (h1 : ∀ j, ∑ i, P i j = 1) :
    let T : (Fin n → ℝ) → Fin n → ℝ := fun v i => 0.85 * P.mulVec v i + 0.15 * (1 / n)
    let S : Set (Fin n → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}
    (∀ v ∈ S, T v ∈ S) ∧
    (∀ v ∈ S, ∀ w ∈ S, ∑ i, |T v i - T w i| ≤ 0.85 * ∑ i, |v i - w i|) ∧
    ∃! v, v ∈ S ∧ T v = v := by
  intro T S
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have total (v : Fin n → ℝ) : ∑ i, P.mulVec v i = ∑ j, v j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h1, one_mul]
  have maps : ∀ v ∈ S, T v ∈ S := by
    rintro v ⟨v0, v1⟩
    refine ⟨fun i => ?_, ?_⟩
    · have : 0 ≤ ∑ j, P i j * v j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (h0 i j) (v0 j)
      simp only [T, Matrix.mulVec, dotProduct]
      positivity
    · simp only [T]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, total, v1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      norm_num
  have factor (v w : Fin n → ℝ) : ∑ i, |T v i - T w i| ≤ 0.85 * ∑ i, |v i - w i| := by
    rw [← total fun i => |v i - w i|, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : T v i - T w i = 0.85 * ∑ j, P i j * (v j - w j) := by
      simp only [T, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.85)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
    exact Finset.sum_le_sum fun j _ => by rw [abs_mul, abs_of_nonneg (h0 i j)]
  refine ⟨maps, fun v _ w _ => factor v w, ?_⟩
  let S' : Set (PiLp 1 fun _ : Fin n => ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}
  have closed : IsClosed S' := by
    have c (i : Fin n) : Continuous fun v : PiLp 1 fun _ : Fin n => ℝ => v i :=
      PiLp.continuous_apply 1 _ i
    have cs : Continuous fun v : PiLp 1 fun _ : Fin n => ℝ => ∑ i, v i := by fun_prop
    have e : S' = (⋂ i, {v | 0 ≤ v i}) ∩ {v | ∑ i, v i = 1} := by ext v; simp [S']
    rw [e]
    refine IsClosed.inter ?_ (isClosed_eq cs continuous_const)
    exact isClosed_iInter fun i => isClosed_le continuous_const (c i)
  obtain ⟨p, ⟨pS, hp⟩, hu⟩ := banach_on closed.isComplete
    ⟨WithLp.toLp 1 fun _ => 1 / n, fun i => by simp, by simp [n0]⟩
    (T := fun v => WithLp.toLp 1 (T v.ofLp)) (fun v hv => maps v.ofLp hv)
    (by norm_num : (0.85 : ℝ) < 1) fun v _ w _ => by
      simpa only [PiLp.dist_eq_of_L1, Real.dist_eq] using factor v.ofLp w.ofLp
  exact ⟨p.ofLp, ⟨pS, congrArg WithLp.ofLp hp⟩, fun y hy =>
    congrArg WithLp.ofLp (hu (WithLp.toLp 1 y) ⟨hy.1, congrArg (WithLp.toLp 1) hy.2⟩)⟩

/-- `ana.contract.banach#table`: the lines about numbers, functions, lists and web pages. -/
theorem table :
    ((∀ x ∈ Set.Icc (1 : ℝ) 2, (x + 2 / x) / 2 ∈ Set.Icc (1 : ℝ) 2) ∧
      (∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ y ∈ Set.Icc (1 : ℝ) 2,
        |(x + 2 / x) / 2 - (y + 2 / y) / 2| ≤ 1 / 2 * |x - y|) ∧
      √2 ∈ Set.Icc (1 : ℝ) 2 ∧ ∀ x ∈ Set.Icc (1 : ℝ) 2, (x + 2 / x) / 2 = x ↔ x = √2) ∧
    (∃ T : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) → C(Set.Icc (0 : ℝ) (1 / 2), ℝ),
      (∀ f t, T f t = 1 + ∫ s in (0 : ℝ)..t, Set.IccExtend (by norm_num : (0 : ℝ) ≤ 1 / 2) f s) ∧
      (∀ f g : C(Set.Icc (0 : ℝ) (1 / 2), ℝ),
        IsGreatest (Set.range fun t => |f t - g t|) (dist f g)) ∧
      (∀ f g, dist (T f) (T g) ≤ 1 / 2 * dist f g) ∧
      ∃ e : C(Set.Icc (0 : ℝ) (1 / 2), ℝ), (∀ t, e t = Real.exp t) ∧ ∀ f, T f = f ↔ f = e) ∧
    (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (q : ℝ), q < 1 →
      (∀ i, ∑ j, |B i j| ≤ q) →
      (1 ≤ n → ∀ x y : Fin n → ℝ, IsGreatest (Set.range fun i => |x i - y i|) (dist x y)) ∧
      (∀ x y : Fin n → ℝ, dist (B.mulVec x + b) (B.mulVec y + b) ≤ q * dist x y) ∧
      ∃! x : Fin n → ℝ, x = B.mulVec x + b) ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ P : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ P i j) →
      (∀ j, ∑ i, P i j = 1) →
      let T : (Fin n → ℝ) → Fin n → ℝ := fun v i => 0.85 * P.mulVec v i + 0.15 * (1 / n)
      let S : Set (Fin n → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}
      (∀ v ∈ S, T v ∈ S) ∧
      (∀ v ∈ S, ∀ w ∈ S, ∑ i, |T v i - T w i| ≤ 0.85 * ∑ i, |v i - w i|) ∧
      ∃! v, v ∈ S ∧ T v = v :=
  ⟨table_root, table_exp, table_rows, table_pages⟩

/-- `ana.contract.banach#cosine`: the equation `cos x = x`, and how good the number `0.7391` is. -/
theorem cosine :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, Real.cos x ∈ Set.Icc (0 : ℝ) 1) ∧
    Real.sin 1 < 0.85 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |Real.cos x - Real.cos y| ≤ 0.85 * |x - y|) ∧
    |Real.cos 0.7391 - 0.7391| < 0.00003 ∧
    ∃ p ∈ Set.Icc (0 : ℝ) 1, Real.cos p = p ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Real.cos x = x → x = p) ∧ |0.7391 - p| ≤ 0.0002 := by
  have maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.cos x ∈ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, hx.1])
      (by linarith [Real.pi_gt_three, hx.2]), Real.cos_le_one x⟩
  have s1 : Real.sin 1 < 0.85 := by
    have := Real.sin_lt_sub_cube_add_pow_five one_pos
    norm_num at this ⊢
    linarith
  have factor : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |Real.cos x - Real.cos y| ≤ 0.85 * |x - y| := by
    intro x hx y hy
    refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.cos) (f' := fun t => -Real.sin t)
      (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt) (fun t ht => ?_) hy hx
    have hp := Real.pi_gt_three
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))]
    exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.1]) (by linarith) ht.2).trans
      s1.le
  have num : |Real.cos 0.7391 - 0.7391| < 0.00003 := by
    have lo := Real.sum_lt_cos (x := 0.7391) (by norm_num) (n := 4) (by decide) (by decide)
    have hi := Real.cos_lt_sum (x := 0.7391) (by norm_num) (n := 5) (by decide) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
    rw [abs_lt]
    constructor <;> norm_num <;> linarith
  refine ⟨maps, s1, factor, num, ?_⟩
  obtain ⟨p, ⟨pm, hp⟩, hu⟩ := banach_on isClosed_Icc.isComplete
    (Set.nonempty_Icc.mpr zero_le_one) maps (by norm_num : (0.85 : ℝ) < 1) factor
  refine ⟨p, pm, hp, fun x hx h => hu x ⟨hx, h⟩, ?_⟩
  have h := factor 0.7391 (by constructor <;> norm_num) p pm
  rw [hp] at h
  have t := abs_sub_le 0.7391 (Real.cos 0.7391) p
  rw [abs_sub_comm 0.7391 (Real.cos 0.7391)] at t
  norm_num at h t num ⊢
  linarith

/-- `ana.contract.banach#hardly-move`: points that hardly move lie close together. -/
theorem hardly_move {X : Type*} [MetricSpace X] (T : X → X) (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1)
    (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y) :
    (∀ (ε : ℝ) (x y : X), dist x (T x) ≤ ε → dist y (T y) ≤ ε → dist x y ≤ 2 * ε / (1 - q)) ∧
    (∀ (x : X) (n : ℕ), dist (T^[n] x) (T (T^[n] x)) ≤ q ^ n * dist x (T x)) ∧
    ∀ p, T p = p → ∀ y, dist y p ≤ dist y (T y) / (1 - q) := by
  have pos : 0 < 1 - q := by linarith
  have detour (x y : X) : (1 - q) * dist x y ≤ dist x (T x) + dist y (T y) := by
    have := dist_triangle4 x (T x) (T y) y
    rw [dist_comm (T y) y] at this
    linarith [h x y]
  refine ⟨fun ε x y hx hy => ?_, fun x n => ?_, fun p hp y => ?_⟩
  · rw [le_div_iff₀ pos]
    linarith [detour x y]
  · rw [← Function.iterate_succ_apply' T, Function.iterate_succ_apply]
    exact iterate_le q0 h n x (T x)
  · rw [le_div_iff₀ pos]
    have := detour y p
    rw [hp, dist_self] at this
    linarith

/-- `ana.contract.banach#least`: on a compact space some point moves least, and it does not move. -/
theorem least {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X)
    (h : ∀ x y, x ≠ y → dist (T x) (T y) < dist x y) :
    (∃ p, ∀ x, dist p (T p) ≤ dist x (T x)) ∧
    (∀ p, (∀ x, dist p (T p) ≤ dist x (T x)) → T p = p) ∧
    ∃! p, T p = p := by
  have lip : LipschitzWith 1 T := LipschitzWith.of_dist_le_mul fun x y => by
    rcases eq_or_ne x y with rfl | hn
    · simp
    · simpa using (h x y hn).le
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_id.dist lip.continuous).continuousOn
  have fix : ∀ p, (∀ x, dist p (T p) ≤ dist x (T x)) → T p = p := fun p hp => by
    by_contra hn
    exact absurd (hp (T p)) (not_le.mpr (h p (T p) (Ne.symm hn)))
  have hp : ∀ x, dist p (T p) ≤ dist x (T x) := fun x => hp (Set.mem_univ x)
  refine ⟨⟨p, hp⟩, fix, p, fix p hp, fun y hy => ?_⟩
  by_contra hn
  have := h y p hn
  rw [hy, fix p hp] at this
  exact lt_irrefl _ this

/-- `x ↦ √(1 + x²)` brings any two numbers closer and moves every number to the right. -/
theorem root_step :
    (∀ x y : ℝ, x ≠ y → |√(1 + x ^ 2) - √(1 + y ^ 2)| < |x - y|) ∧
    ∀ x : ℝ, √(1 + x ^ 2) > x := by
  have big (x : ℝ) : |x| < √(1 + x ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  refine ⟨fun x y hn => ?_, fun x => (le_abs_self x).trans_lt (big x)⟩
  have sx := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)
  have sy := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + y ^ 2)
  have pos : 0 < √(1 + x ^ 2) + √(1 + y ^ 2) := by positivity
  have e : |√(1 + x ^ 2) - √(1 + y ^ 2)| * (√(1 + x ^ 2) + √(1 + y ^ 2)) = |x - y| * |x + y| := by
    nth_rewrite 1 [← abs_of_pos pos]
    rw [← abs_mul, ← abs_mul]
    congr 1
    linarith
  have s : |x + y| < √(1 + x ^ 2) + √(1 + y ^ 2) :=
    (abs_add_le x y).trans_lt (add_lt_add (big x) (big y))
  refine lt_of_mul_lt_mul_right ?_ pos.le
  rw [e]
  exact mul_lt_mul_of_pos_left s (abs_pos.mpr (sub_ne_zero.mpr hn))

/-- `ana.contract.banach#smallest`: some points move as little as one likes, and in a complete space
points that move less and less converge to the point that does not move. -/
theorem smallest {X : Type*} [MetricSpace X] [Nonempty X] (T : X → X) (q : ℝ) (q0 : 0 ≤ q)
    (q1 : q < 1) (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y) :
    (∀ x, dist (T x) (T (T x)) ≤ q * dist x (T x)) ∧
    IsGLB (Set.range fun x => dist x (T x)) 0 ∧
    (∀ x y, dist x y ≤ (dist x (T x) + dist y (T y)) / (1 - q)) ∧
    (∀ p x, dist p (T p) ≤ 2 * dist p x + dist x (T x)) ∧
    (CompleteSpace X → ∀ x : ℕ → X, (∀ k : ℕ, 1 ≤ k → dist (x k) (T (x k)) ≤ 1 / k) →
      ∃ p, Tendsto x atTop (𝓝 p) ∧ T p = p) := by
  obtain ⟨-, slow, near⟩ := hardly_move T q q0 q1 h
  have pos : 0 < 1 - q := by linarith
  refine ⟨fun x => h x (T x), ⟨?_, fun m hm => ?_⟩, fun x y => ?_, fun p x => ?_,
    fun _ x hx => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact dist_nonneg
  · obtain ⟨x⟩ := ‹Nonempty X›
    have l := (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const (dist x (T x))
    rw [zero_mul] at l
    exact ge_of_tendsto' l fun n => (hm ⟨T^[n] x, rfl⟩).trans (slow x n)
  · rw [le_div_iff₀ pos]
    have := dist_triangle4 x (T x) (T y) y
    rw [dist_comm (T y) y] at this
    linarith [h x y]
  · have := dist_triangle4 p x (T x) (T p)
    have k := h x p
    rw [dist_comm x p] at k
    nlinarith [dist_nonneg (x := p) (y := x)]
  · obtain ⟨p, hp, -⟩ := Room.banach' q1 T h
    refine ⟨p, tendsto_iff_dist_tendsto_zero.mpr ?_, hp⟩
    have l := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (1 - q)
    rw [zero_div] at l
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ l
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (near p hp (x k)).trans (div_le_div_of_nonneg_right (hx k hk) pos.le)

/-- `ana.contract.banach#compact-walk`: on a compact space the walk arrives without a common factor.
On the line it may run away, and no point moves least. -/
theorem compact_walk :
    (∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] (T : X → X),
      (∀ x y, x ≠ y → dist (T x) (T y) < dist x y) →
      ∃ p, T p = p ∧ ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 p)) ∧
    (∀ x y : ℝ, x ≠ y → |√(1 + x ^ 2) - √(1 + y ^ 2)| < |x - y|) ∧
    (∀ R : ℝ, ∃ n : ℕ, R < (fun x : ℝ => √(1 + x ^ 2))^[n] 0) ∧
    ¬ ∃ p : ℝ, ∀ x : ℝ, |p - √(1 + p ^ 2)| ≤ |x - √(1 + x ^ 2)| := by
  refine ⟨fun X _ _ _ T h => ?_, root_step.1, fun R => ?_, fun ⟨p, hp⟩ =>
    absurd (hp √(1 + p ^ 2)) (not_le.mpr (root_step.1 _ _ (root_step.2 p).ne))⟩
  · obtain ⟨-, -, p, hp, -⟩ := least T h
    have lip : LipschitzWith 1 T := LipschitzWith.of_dist_le_mul fun x y => by
      rcases eq_or_ne x y with rfl | hn
      · simp
      · simpa using (h x y hn).le
    refine ⟨p, hp, fun x => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have anti : Antitone fun n => dist (T^[n] x) p := antitone_nat_of_succ_le fun n => by
      have := lip.dist_le_mul (T^[n] x) p
      rwa [hp, NNReal.coe_one, one_mul, ← Function.iterate_succ_apply' T] at this
    obtain ⟨r, hr⟩ : ∃ r, Tendsto (fun n => dist (T^[n] x) p) atTop (𝓝 r) :=
      ⟨_, tendsto_atTop_ciInf anti ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩⟩
    obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq fun n => T^[n] x
    have e1 : dist y p = r :=
      tendsto_nhds_unique (hy.dist tendsto_const_nhds) (hr.comp hφ.tendsto_atTop)
    have e2 : dist (T y) p = r := by
      refine tendsto_nhds_unique (((lip.continuous.tendsto y).comp hy).dist tendsto_const_nhds)
        (((hr.comp (tendsto_add_atTop_nat 1)).comp hφ.tendsto_atTop).congr fun n => ?_)
      simp only [Function.comp_apply, Function.iterate_succ_apply']
    have e : y = p := by
      by_contra hn
      have := h y p hn
      rw [hp, e1, e2] at this
      exact lt_irrefl _ this
    rwa [← e1, e, dist_self] at hr
  · have e (n : ℕ) : (fun x : ℝ => √(1 + x ^ 2))^[n] 0 = √n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Real.sq_sqrt n.cast_nonneg, Nat.cast_succ, add_comm]
    obtain ⟨n, hn⟩ := exists_nat_gt (R ^ 2)
    exact ⟨n, by rw [e]; exact Real.lt_sqrt_of_sq_lt hn⟩

/-- `ana.contract.banach#seen`: if `z` is within `η` of `T y` and within `ε` of `y`, then `y` lies within
`(ε + η) / (1 - q)` of the fixed point. -/
theorem seen {X : Type*} [MetricSpace X] (T : X → X) (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1)
    (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y) (p : X) (hp : T p = p) (ε η : ℝ) (y z : X)
    (hz : dist z (T y) ≤ η) (hy : dist y z ≤ ε) : dist y p ≤ (ε + η) / (1 - q) :=
  ((hardly_move T q q0 q1 h).2.2 p hp y).trans (div_le_div_of_nonneg_right
    ((dist_triangle y z (T y)).trans (add_le_add hy hz)) (sub_pos.mpr q1).le)

/-- `ana.contract.banach#changes`: a walk with rounding errors need not converge, and the map that
brings any two numbers closer without a fixed point. -/
theorem changes :
    (∃ T : ℝ → ℝ, (∃ q < 1, ∀ x y, |T x - T y| ≤ q * |x - y|) ∧
      ∃ η > 0, ∃ y : ℕ → ℝ, (∀ n, |y (n + 1) - T (y n)| ≤ η) ∧ ¬ ∃ l, Tendsto y atTop (𝓝 l)) ∧
    (∀ x y : ℝ, x ≠ y → |√(1 + x ^ 2) - √(1 + y ^ 2)| < |x - y|) ∧
    (∀ x : ℝ, √(1 + x ^ 2) > x) ∧ ¬ ∃ x : ℝ, √(1 + x ^ 2) = x := by
  refine ⟨⟨fun x => x / 2, ⟨1 / 2, by norm_num, fun x y => ?_⟩, 3 / 2, by norm_num,
    fun n => (-1) ^ n, fun n => ?_, fun ⟨l, hl⟩ => ?_⟩, root_step.1, root_step.2,
    fun ⟨x, hx⟩ => (root_step.2 x).ne' hx⟩
  · rw [← sub_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  · have e : (-1 : ℝ) ^ (n + 1) - (-1) ^ n / 2 = (-1) ^ n * (-3 / 2) := by ring
    rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    norm_num [abs_of_neg]
  · have h1 := hl.comp (tendsto_id.const_mul_atTop' (two_pos : 0 < 2))
    have h2 := (hl.comp (tendsto_add_atTop_nat 1)).comp
      (tendsto_id.const_mul_atTop' (two_pos : 0 < 2))
    have e1 : l = 1 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => by simp)
    have e2 : l = -1 := tendsto_nhds_unique h2
      (tendsto_const_nhds.congr fun n => by simp [pow_succ])
    norm_num [e1] at e2

/-- `ana.contract.banach#words`: halving, on a space with a hole and on an interval that it leaves. -/
theorem words :
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, x / 2 ∈ Set.Ioc (0 : ℝ) 1) ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1, |x / 2 - y / 2| = |x - y| / 2) ∧
    (¬ ∃ x ∈ Set.Ioc (0 : ℝ) 1, x / 2 = x) ∧
    (¬ ∃ x ∈ Set.Icc (1 : ℝ) 2, x / 2 = x) ∧
    ∀ x ∈ Set.Icc (1 : ℝ) 2, x / 2 ∉ Set.Icc (1 : ℝ) 2 ∨ x / 4 ∉ Set.Icc (1 : ℝ) 2 := by
  refine ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩, fun x _ y _ => ?_,
    fun ⟨x, hx, h⟩ => by linarith [hx.1], fun ⟨x, hx, h⟩ => by linarith [hx.1],
    fun x hx => Or.inr fun h => by linarith [hx.2, h.1]⟩
  rw [← sub_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]

/-- `ana.contract.banach#neighbours`: a map with a jump whose second power is a contraction, and two
continuous maps of `[0, 1]` to itself. -/
theorem neighbours :
    (∃ (X : Type) (_ : MetricSpace X) (T : X → X), CompleteSpace X ∧ Nonempty X ∧
      ¬ Continuous T ∧ Contraction (T ∘ T)) ∧
    (∃ T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1, Continuous T ∧ ∃ p p', p ≠ p' ∧
      T p = p ∧ T p' = p') ∧
    ∃ T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1, Continuous T ∧ ∃ p, T p = p ∧
      (∀ x, T x = x → x = p) ∧ ∀ x ≠ p, ¬ ∃ l, Tendsto (fun n => T^[n] x) atTop (𝓝 l) := by
  refine ⟨⟨ℝ, inferInstance, fun x => if x = 1 then 2 else 0, inferInstance, inferInstance,
    fun h => ?_, 0, one_pos, fun x y => ?_⟩, ⟨id, continuous_id, 0, 1, zero_ne_one, rfl, rfl⟩, ?_⟩
  · have := (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.preimage h
    refine not_isOpen_singleton (1 : ℝ) ?_
    convert this using 1
    ext x
    by_cases hx : x = 1 <;> simp [hx]
  · have e (z : ℝ) : ((fun x : ℝ => if x = 1 then (2 : ℝ) else 0) ∘
        fun x => if x = 1 then 2 else 0) z = 0 := by
      by_cases hz : z = 1 <;> simp [hz]
    rw [e, e]; simp
  · let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨1 - x, by linarith [x.2.2], by linarith [x.2.1]⟩
    have half (x : Set.Icc (0 : ℝ) 1) (h : T x = x) : (x : ℝ) = 1 / 2 := by
      have : 1 - (x : ℝ) = x := congrArg Subtype.val h
      linarith
    have two (x : Set.Icc (0 : ℝ) 1) : T (T x) = x := Subtype.ext (sub_sub_cancel 1 (x : ℝ))
    refine ⟨T, by fun_prop, ⟨1 / 2, by norm_num, by norm_num⟩, Subtype.ext (by norm_num [T]),
      fun x h => Subtype.ext (half x h), fun x hx ⟨l, hl⟩ => hx (Subtype.ext (half x ?_))⟩
    have inv : T^[2] = id := funext two
    have h1 := hl.comp (tendsto_id.const_mul_atTop' (two_pos : 0 < 2))
    have h2 := (hl.comp (tendsto_add_atTop_nat 1)).comp
      (tendsto_id.const_mul_atTop' (two_pos : 0 < 2))
    have e1 : l = x := tendsto_nhds_unique h1
      (tendsto_const_nhds.congr fun n => by simp [Function.iterate_mul, inv])
    have e2 : l = T x := tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => by
      simp [Function.iterate_succ_apply', Function.iterate_mul, inv])
    exact e2.symm.trans e1

/-- `ana.contract.banach#problems`: a map that may be exchanged with the step keeps the fixed point,
and a walk with small mistakes. -/
theorem problems :
    (∀ (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X] (T S : X → X) (p : X),
      Contraction T → T p = p → S ∘ T = T ∘ S → S p = p) ∧
    ∀ (X : Type*) [MetricSpace X] (T : X → X) (q η : ℝ) (p : X) (y : ℕ → X), 0 ≤ q → q < 1 →
      (∀ x x', dist (T x) (T x') ≤ q * dist x x') → T p = p →
      (∀ n, dist (y (n + 1)) (T (y n)) ≤ η) →
      ∀ n, dist (y n) p ≤ q ^ n * dist (y 0) p + η / (1 - q) := by
  refine ⟨fun X _ _ _ T S p hT hp hc => unique hT ?_ hp, fun X _ T q η p y q0 q1 h hp hy n => ?_⟩
  · have := congrFun hc p
    simp only [Function.comp_apply, hp] at this
    exact this.symm
  · have pos : 0 < 1 - q := by linarith
    have η0 : 0 ≤ η := dist_nonneg.trans (hy 0)
    induction n with
    | zero => simpa using div_nonneg η0 pos.le
    | succ n ih =>
      have t := dist_triangle (y (n + 1)) (T (y n)) p
      have k := h (y n) p
      rw [hp] at k
      have m := mul_le_mul_of_nonneg_left ih q0
      have e : η / (1 - q) = η + q * (η / (1 - q)) := by field_simp; ring
      rw [pow_succ']
      linarith [hy n]

end Arche.Drills.Claims.FixedPointOfAContraction
