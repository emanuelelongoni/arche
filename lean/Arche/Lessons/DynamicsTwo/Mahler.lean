import Arche.Lessons.LatticePoints.Discrete
import Arche.Lessons.LatticePoints.MinkowskiCompact

/-!
# Mahler's compactness criterion

Lattices in `ℝⁿ` (here `E n`, Euclidean space) are given by bases `b : Fin n → E n`, linearly
independent over `ℝ`; the lattice is the `ℤ`-span. The covolume of a basis is the square root
of its Gram determinant `G b`; in coordinates this is `|det B|`.
-/

open Module Matrix Set Filter Submodule
open scoped Topology RealInnerProductSpace ENNReal

noncomputable section

namespace Arche.Lessons.DynamicsTwo.Mahler

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Gram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gram matrix of a family of vectors. -/
def gram {m : ℕ} (x : Fin m → V) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ⟪x i, x j⟫

/-- The Gram determinant. -/
def G {m : ℕ} (x : Fin m → V) : ℝ := (gram x).det

lemma gram_comb {m k : ℕ} (x : Fin m → V) (P : Matrix (Fin m) (Fin k) ℝ) :
    gram (fun j => ∑ i, P i j • x i) = Pᵀ * gram x * P := by
  ext a b
  simp only [gram, Matrix.mul_apply, transpose_apply, of_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma G_comb {m : ℕ} (x : Fin m → V) (P : Matrix (Fin m) (Fin m) ℝ) :
    G (fun j => ∑ i, P i j • x i) = P.det ^ 2 * G x := by
  simp only [G, gram_comb, det_mul, det_transpose]; ring

/-- Two linearly independent families with the same integer span have the same Gram
determinant: the matrices of the change of basis are integral and inverse to each other. -/
lemma G_eq_of_span {m : ℕ} {x y : Fin m → V} (hx : LinearIndependent ℝ x)
    (hxy : span ℤ (range x) = span ℤ (range y)) : G x = G y := by
  classical
  have hy : ∀ j, y j ∈ span ℤ (range x) := fun j => hxy ▸ subset_span ⟨j, rfl⟩
  have hx' : ∀ j, x j ∈ span ℤ (range y) := fun j => hxy ▸ subset_span ⟨j, rfl⟩
  choose P hP using fun j => (mem_span_range_iff_exists_fun ℤ).1 (hy j)
  choose Q hQ using fun j => (mem_span_range_iff_exists_fun ℤ).1 (hx' j)
  let Pz : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => P j i
  let Qz : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => Q j i
  let P' : Matrix (Fin m) (Fin m) ℝ := Pz.map (Int.cast)
  let Q' : Matrix (Fin m) (Fin m) ℝ := Qz.map (Int.cast)
  have ey : y = fun j => ∑ i, P' i j • x i := by
    funext j; rw [← hP j]; simp [P', Pz, Int.cast_smul_eq_zsmul]
  have ex : x = fun j => ∑ i, Q' i j • y i := by
    funext j; rw [← hQ j]; simp [Q', Qz, Int.cast_smul_eq_zsmul]
  -- `x = x (P' Q')`, so `P' Q' = 1` by independence.
  have hPQ : P' * Q' = 1 := by
    ext l j
    have hsum : ∑ i, ((P' * Q') i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) • x i = 0 := by
      have h1 : x j = ∑ i, (P' * Q') i j • x i := by
        conv_lhs => rw [ex]
        simp only [ey, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
      simp only [sub_smul, Finset.sum_sub_distrib, ← h1]
      simp [Matrix.one_apply]
    have := Fintype.linearIndependent_iff.1 hx _ hsum l
    linarith
  have hdet : (Pz.det : ℝ) * Qz.det = 1 := by
    have := congrArg det hPQ
    rw [det_mul, det_one] at this
    simpa [P', Q', ← Int.cast_det] using this
  have hz : Pz.det * Qz.det = 1 := by exact_mod_cast hdet
  have hsq : (P'.det) ^ 2 = 1 := by
    have : P'.det = (Pz.det : ℝ) := by simp [P', ← Int.cast_det]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hz with h | h <;> simp [this, h]
  rw [ey, G_comb, hsq, one_mul]

end Gram

/-- The matrix whose rows are the coordinates of the vectors `b i`. -/
def coordM {n : ℕ} (b : Fin n → E n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b i j

lemma G_E {n : ℕ} (b : Fin n → E n) : G b = (coordM b).det ^ 2 := by
  have : gram b = coordM b * (coordM b)ᵀ := by
    ext i j; simp [gram, coordM, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [G, this, det_mul, det_transpose]; ring

lemma li_iff {n : ℕ} (b : Fin n → E n) : LinearIndependent ℝ b ↔ (coordM b).det ≠ 0 := by
  classical
  constructor
  · intro h hdet
    obtain ⟨v, hv, hvM⟩ := exists_vecMul_eq_zero_iff.2 hdet
    have hs : ∑ i, v i • b i = 0 := by
      ext j
      have := congrFun hvM j
      simpa [vecMul, dotProduct, coordM] using this
    exact hv (funext (Fintype.linearIndependent_iff.1 h v hs))
  · intro h
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    apply h
    apply exists_vecMul_eq_zero_iff.1
    refine ⟨g, fun e => hne fun i => congrFun e i, ?_⟩
    ext j
    have := congrArg (fun z : E n => z j) hg
    simpa [vecMul, dotProduct, coordM] using this

/-- The covolume of a basis: the square root of its Gram determinant. -/
def cov {n : ℕ} (b : Fin n → E n) : ℝ := √(G b)

lemma cov_eq {n : ℕ} (b : Fin n → E n) : cov b = |(coordM b).det| := by
  rw [cov, G_E, Real.sqrt_sq_eq_abs]

lemma cov_pos {n : ℕ} {b : Fin n → E n} (hb : LinearIndependent ℝ b) : 0 < cov b := by
  rw [cov_eq]; exact abs_pos.2 ((li_iff b).1 hb)

/-- Step 1: every lattice satisfies `λ(L) ≤ √n Δ(L)^{1/n}`: there is a nonzero lattice vector of
length at most `√n Δ^{1/n}`, found by Minkowski's theorem in the cube `|xᵢ| ≤ Δ^{1/n}`. -/
theorem step1 {n : ℕ} (hn : 1 ≤ n) (b : Fin n → E n) (hb : LinearIndependent ℝ b) :
    ∃ x ∈ span ℤ (range b), x ≠ 0 ∧ ‖x‖ ≤ √n * cov b ^ (1 / (n : ℝ)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let b' : Fin n → Fin n → ℝ := fun i j => b i j
  have hli : LinearIndependent ℝ b' := by
    have := linearIndependent_rows_of_det_ne_zero ((li_iff b).1 hb)
    exact this
  let B : Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hB : ∀ i, B i = b' i := fun i => by simp [B]
  set r := cov b ^ (1 / (n : ℝ)) with hr
  have hc0 : 0 ≤ cov b := (cov_pos hb).le
  have hr0 : 0 ≤ r := Real.rpow_nonneg hc0 _
  have hrn : r ^ n = cov b := by
    rw [hr, one_div, Real.rpow_inv_natCast_pow hc0 (by omega)]
  let C : Set (Fin n → ℝ) := univ.pi fun _ => Icc (-r) r
  have hcomp : IsCompact C := isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ C := convex_pi fun _ _ => convex_Icc _ _
  have hsymm : ∀ x ∈ C, -x ∈ C := by
    intro x hx i _
    have := hx i (mem_univ _)
    exact ⟨by simp; linarith [this.2], by simp; linarith [this.1]⟩
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain B) * 2 ^ n ≤
      MeasureTheory.volume C := by
    rw [ZSpan.volume_fundamentalDomain]
    have hM : Matrix.of B = coordM b := by ext i j; simp [hB, b', coordM]
    rw [hM, ← cov_eq, MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hrn, show r - -r = 2 * r by ring, ENNReal.ofReal_mul (by norm_num), mul_pow,
      ← ENNReal.ofReal_pow hr0, ENNReal.ofReal_ofNat, mul_comm]
  obtain ⟨x', hx'L, hx'0, hx'C⟩ :=
    Arche.Lessons.LatticePoints.MinkowskiCompact.cert B hcomp hconv hsymm hvol
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx'L
  let x : E n := WithLp.toLp 2 x'
  refine ⟨x, ?_, ?_, ?_⟩
  · refine (mem_span_range_iff_exists_fun ℤ).2 ⟨c, ?_⟩
    ext j
    have := congrFun hc j
    simpa [x, hB, b'] using this
  · intro e; apply hx'0; ext j; have := congrArg (fun z : E n => z j) e; simpa [x] using this
  · rw [EuclideanSpace.norm_eq]
    have hle : ∑ j, ‖x j‖ ^ 2 ≤ ∑ _j : Fin n, r ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := hx'C j (mem_univ _)
      simp only [x, Real.norm_eq_abs, sq_abs]
      nlinarith [this.1, this.2]
    calc √(∑ j, ‖x j‖ ^ 2) ≤ √(∑ _j : Fin n, r ^ 2) := Real.sqrt_le_sqrt hle
      _ = √n * r := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hr0]

/-- A lattice has a shortest nonzero vector: the lattice meets every ball in a finite set
(by `geo.lattice.discrete`). -/
lemma exists_shortest {n : ℕ} (hn : 1 ≤ n) (b : Fin n → E n) (hb : LinearIndependent ℝ b) :
    ∃ v ∈ span ℤ (range b), v ≠ 0 ∧ ∀ x ∈ span ℤ (range b), x ≠ 0 → ‖v‖ ≤ ‖x‖ := by
  set L := span ℤ (range b)
  have hfin : Arche.Lessons.LatticePoints.Discrete.LocFin L :=
    (Arche.Lessons.LatticePoints.Discrete.cert L).2 ⟨n, b, hb, rfl⟩
  let b0 := b ⟨0, by omega⟩
  have hb0 : b0 ∈ L := subset_span ⟨_, rfl⟩
  have hb00 : b0 ≠ 0 := hb.ne_zero _
  let S := (Metric.closedBall (0 : E n) ‖b0‖ ∩ (L : Set (E n))) \ {0}
  have hS : S.Finite := (hfin _ Metric.isBounded_closedBall).subset diff_subset
  obtain ⟨v, hvS, hmin⟩ := Set.exists_min_image S (fun x => ‖x‖) hS
    ⟨b0, ⟨by simp, hb0⟩, hb00⟩
  refine ⟨v, hvS.1.2, hvS.2, fun x hx hx0 => ?_⟩
  by_cases hle : ‖x‖ ≤ ‖b0‖
  · exact hmin x ⟨⟨by simpa using hle, hx⟩, hx0⟩
  · have := hvS.1.1; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith

section Projection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The coefficient of `x` along `v`. -/
def coef (v x : V) : ℝ := ⟪v, x⟫ / ‖v‖ ^ 2

/-- The orthogonal projection to `v^⊥`. -/
def projL (v : V) : V →ₗ[ℝ] V where
  toFun x := x - coef v x • v
  map_add' x y := by simp only [coef, inner_add_right, add_div, add_smul]; abel
  map_smul' c x := by
    simp only [coef, real_inner_smul_right, smul_sub, smul_smul, RingHom.id_apply, mul_div_assoc]

lemma projL_apply (v x : V) : projL v x = x - coef v x • v := rfl

lemma inner_projL {v : V} (hv : v ≠ 0) (x : V) : ⟪v, projL v x⟫ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [projL_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, coef,
    div_mul_cancel₀ _ this, sub_self]

lemma projL_self (v : V) (hv : v ≠ 0) : projL v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [projL_apply, coef, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]

lemma decomp (v x : V) : x = projL v x + coef v x • v := by rw [projL_apply]; abel

lemma norm_sq_decomp {v : V} (hv : v ≠ 0) (x : V) :
    ‖x‖ ^ 2 = ‖projL v x‖ ^ 2 + coef v x ^ 2 * ‖v‖ ^ 2 := by
  have h0 : ⟪projL v x, v⟫ = 0 := by rw [real_inner_comm]; exact inner_projL hv x
  conv_lhs => rw [decomp v x]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h0,
    inner_projL hv, real_inner_self_eq_norm_sq]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Every vector can be moved by an integer multiple of `v` to within `|v|/2` of its
projection. -/
lemma adjust (v w : V) : ∃ t : ℤ, ‖w - (t : ℝ) • v - projL v w‖ ≤ ‖v‖ / 2 := by
  refine ⟨round (coef v w), ?_⟩
  have : w - (round (coef v w) : ℝ) • v - projL v w = (coef v w - round (coef v w)) • v := by
    rw [projL_apply, sub_smul]; abel
  rw [this, norm_smul, Real.norm_eq_abs]
  have := abs_sub_round (coef v w)
  nlinarith [norm_nonneg v]

end Projection

section Step

variable {n : ℕ} {L : Submodule ℤ (E (n + 1))} {v : E (n + 1)}

/-- The nonzero projections of lattice vectors have length at least `(√3/2)|v|`. -/
lemma proj_long (hvL : v ∈ L) (hv0 : v ≠ 0) (hmin : ∀ x ∈ L, x ≠ 0 → ‖v‖ ≤ ‖x‖)
    {w : E (n + 1)} (hw : w ∈ L) (hpw : projL v w ≠ 0) :
    3 / 4 * ‖v‖ ^ 2 ≤ ‖projL v w‖ ^ 2 := by
  obtain ⟨t, ht⟩ := adjust v w
  set w' := w - (t : ℝ) • v
  have hw' : w' ∈ L := L.sub_mem hw (by rw [Int.cast_smul_eq_zsmul]; exact L.smul_mem t hvL)
  have hp : projL v w' = projL v w := by
    simp [w', map_sub, map_smul, projL_self v hv0]
  have hw'0 : w' ≠ 0 := fun e => hpw (by rw [← hp, e, map_zero])
  have h1 := hmin w' hw' hw'0
  -- `w' = π(w) + (w' - π(w))` with orthogonal summands.
  have hsq : ‖w'‖ ^ 2 = ‖projL v w‖ ^ 2 + ‖w' - projL v w‖ ^ 2 := by
    rw [norm_sq_decomp hv0 w', hp]
    have : w' - projL v w = coef v w' • v := by
      conv_lhs => rw [decomp v w', hp]
      abel
    rw [this, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith [norm_nonneg w', norm_nonneg v, norm_nonneg (w' - projL v w)]

/-- `L ∩ ℝv = ℤv` for a shortest vector `v`. -/
lemma line_int (hvL : v ∈ L) (hv0 : v ≠ 0) (hmin : ∀ x ∈ L, x ≠ 0 → ‖v‖ ≤ ‖x‖)
    {c : ℝ} (hc : c • v ∈ L) : ∃ t : ℤ, c = t := by
  refine ⟨round c, ?_⟩
  by_contra hne
  have hmem : (c - round c) • v ∈ L := by
    rw [sub_smul]
    exact L.sub_mem hc (by rw [Int.cast_smul_eq_zsmul]; exact L.smul_mem _ hvL)
  have hne0 : (c - round c) • v ≠ 0 := smul_ne_zero (sub_ne_zero.2 hne) hv0
  have h1 := hmin _ hmem hne0
  rw [norm_smul, Real.norm_eq_abs] at h1
  have h2 := abs_sub_round c
  have hv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  nlinarith

variable (π : E (n + 1) →ₗ[ℝ] E n)

/-- The lift of a basis of the projected lattice: with `wᵢ ∈ L` above `uᵢ` and within `|v|/2`
of `π(wᵢ)`, the vectors `v, w₁, …` are a basis of `L`, and the Gram determinant splits. -/
lemma lift (hvL : v ∈ L) (hv0 : v ≠ 0) (hmin : ∀ x ∈ L, x ≠ 0 → ‖v‖ ≤ ‖x‖)
    (hπn : ∀ x, ‖π x‖ = ‖projL v x‖) (hπi : ∀ x y, ⟪π x, π y⟫ = ⟪projL v x, projL v y⟫)
    {u : Fin n → E n} (hu : LinearIndependent ℝ u)
    (huM : span ℤ (range u) = L.map (π.restrictScalars ℤ)) :
    ∃ w : Fin n → E (n + 1), (∀ i, w i ∈ L ∧ ‖w i‖ ≤ ‖u i‖ + ‖v‖ / 2) ∧
      LinearIndependent ℝ (Fin.cons v w : Fin (n + 1) → E (n + 1)) ∧
      span ℤ (range (Fin.cons v w : Fin (n + 1) → E (n + 1))) = L ∧
      G (Fin.cons v w : Fin (n + 1) → E (n + 1)) = ‖v‖ ^ 2 * G u := by
  classical
  have hπ0 : ∀ x, π x = 0 ↔ projL v x = 0 := fun x => by
    rw [← norm_eq_zero, hπn, norm_eq_zero]
  have hπv : π v = 0 := (hπ0 v).2 (projL_self v hv0)
  -- Lifts above the `uᵢ`, moved to within `|v|/2` of their projections.
  have hlift : ∀ i, ∃ w ∈ L, π w = u i ∧ ‖w - projL v w‖ ≤ ‖v‖ / 2 := by
    intro i
    have : u i ∈ L.map (π.restrictScalars ℤ) := huM ▸ subset_span ⟨i, rfl⟩
    obtain ⟨w0, hw0, he⟩ := this
    obtain ⟨t, ht⟩ := adjust v w0
    refine ⟨w0 - (t : ℝ) • v, L.sub_mem hw0 (by rw [Int.cast_smul_eq_zsmul]; exact L.smul_mem t hvL),
      by simpa [map_sub, map_smul, hπv] using he, ?_⟩
    have : projL v (w0 - (t : ℝ) • v) = projL v w0 := by
      simp [map_sub, map_smul, projL_self v hv0]
    rwa [this]
  choose w hwL hwu hwd using hlift
  have hpu : ∀ i, ‖projL v (w i)‖ = ‖u i‖ := fun i => by rw [← hπn, hwu]
  set B : Fin (n + 1) → E (n + 1) := Fin.cons v w with hB
  refine ⟨w, fun i => ⟨hwL i, ?_⟩, ?_, ?_, ?_⟩
  · -- `|wᵢ| ≤ |π(wᵢ)| + |wᵢ - π(wᵢ)|`.
    calc ‖w i‖ = ‖projL v (w i) + (w i - projL v (w i))‖ := by congr 1; abel
      _ ≤ ‖projL v (w i)‖ + ‖w i - projL v (w i)‖ := norm_add_le _ _
      _ ≤ ‖u i‖ + ‖v‖ / 2 := by rw [hpu]; linarith [hwd i]
  · -- Independence: apply `π`, then use `v ≠ 0`.
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [Fin.cons_zero, Fin.cons_succ] at hg
    have h1 : ∑ i, g i.succ • u i = 0 := by
      have := congrArg π hg
      simpa [map_add, map_sum, map_smul, hπv, hwu] using this
    have h2 := Fintype.linearIndependent_iff.1 hu _ h1
    have h3 : g 0 • v = 0 := by simpa [h2] using hg
    have h4 : g 0 = 0 := (smul_eq_zero.1 h3).resolve_right hv0
    intro j
    refine Fin.cases h4 (fun i => h2 i) j
  · -- The span: a lattice vector minus the combination of the `wᵢ` lies on `ℝv`, hence on `ℤv`.
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [hB] using hvL
      · simpa [hB] using hwL i
    · intro x hx
      have hπx : π x ∈ span ℤ (range u) := huM ▸ ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hπx
      set z := x - ∑ i, c i • w i
      have hzL : z ∈ L := L.sub_mem hx (L.sum_mem fun i _ => L.smul_mem _ (hwL i))
      have hπz : π z = 0 := by
        simp only [z, map_sub, map_sum, map_zsmul, hwu, hc, sub_self]
      have hz : z = coef v z • v := by
        have := decomp v z
        rwa [(hπ0 z).1 hπz, zero_add] at this
      obtain ⟨t, ht⟩ := line_int hvL hv0 hmin (hz ▸ hzL : coef v z • v ∈ L)
      refine (mem_span_range_iff_exists_fun ℤ).2 ⟨Fin.cons t c, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have : x = z + ∑ i, c i • w i := by simp [z]
      rw [this, hz, ht, Int.cast_smul_eq_zsmul]
  · -- The Gram determinant: subtract `coef(wᵢ) v` from `wᵢ` (determinant `1`), then the Gram
    -- matrix of `v, π(w₁), …` is block diagonal.
    let B' : Fin (n + 1) → E (n + 1) := Fin.cons v fun i => projL v (w i)
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
      if i = j then 1 else if i = 0 then Fin.cases 0 (fun k => coef v (w k)) j else 0
    have hBP : B = fun j => ∑ i, P i j • B' i := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · rw [Fin.sum_univ_succ]
        simp [hB, B', P, Fin.succ_ne_zero]
      · rw [Fin.sum_univ_succ]
        simp only [hB, B', P, Fin.cons_zero, Fin.cons_succ, of_apply]
        rw [Finset.sum_eq_single k]
        · simp [(Fin.succ_ne_zero k).symm, Fin.succ_ne_zero]
          conv_lhs => rw [decomp v (w k)]
          abel
        · intro i _ hik
          simp [Fin.succ_ne_zero, Fin.succ_inj, hik]
        · simp
    have hP : P.det = 1 := by
      rw [det_of_isUpperTriangular]
      · simp [P]
      · intro i j hij
        have hne : i ≠ j := (ne_of_lt hij).symm
        have hi0 : i ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero j)
        simp [P, hne, hi0]
    have hG' : G B' = ‖v‖ ^ 2 * G u := by
      rw [G, det_succ_row_zero, Fin.sum_univ_succ]
      have hrest : ∀ k : Fin n, gram B' 0 k.succ = 0 := fun k => by
        simp [gram, B', inner_projL hv0]
      simp only [hrest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hsub : (gram B').submatrix Fin.succ Fin.succ = gram u := by
        ext i j
        simp [gram, B', hπi, ← hwu]
      rw [Fin.succAbove_zero, hsub]
      simp [G, gram, B', real_inner_self_eq_norm_sq]
    show G B = _
    rw [hBP, G_comb, hP, one_pow, one_mul, hG']

end Step

/-- The statement of step 2 in dimension `n`: for `0 < δ` and `0 < α ≤ β` there is `C` such that
every lattice with `λ ≥ δ` and `α ≤ Δ ≤ β` has a basis of vectors of length at most `C`. -/
def ShortBases (n : ℕ) : Prop :=
  ∀ δ α β : ℝ, 0 < δ → 0 < α → α ≤ β → ∃ C : ℝ, ∀ b : Fin n → E n, LinearIndependent ℝ b →
    (∀ x ∈ span ℤ (range b), x ≠ 0 → δ ≤ ‖x‖) → α ≤ cov b → cov b ≤ β →
    ∃ b' : Fin n → E n, LinearIndependent ℝ b' ∧ span ℤ (range b') = span ℤ (range b) ∧
      ∀ i, ‖b' i‖ ≤ C

/-- Step 2, `n = 1`: the lattice is `ℤv` with `|v| = Δ ≤ β`. -/
lemma shortBases_one : ShortBases 1 := by
  intro δ α β _ _ _
  refine ⟨β, fun b hb _ _ hβ => ⟨b, hb, rfl, fun i => ?_⟩⟩
  have hc : cov b = ‖b 0‖ := by
    rw [cov, G, det_unique]
    simp [gram, real_inner_self_eq_norm_sq]
  rw [Subsingleton.elim i 0, ← hc]; exact hβ

/-- Step 2, from `n` to `n + 1`: project away a shortest vector `v`. -/
lemma shortBases_succ (n : ℕ) (hn : 1 ≤ n) (ih : ShortBases n) : ShortBases (n + 1) := by
  classical
  intro δ α β hδ hα hαβ
  have hβ : 0 < β := hα.trans_le hαβ
  set s := √((n + 1 : ℕ) : ℝ) * β ^ (1 / ((n + 1 : ℕ) : ℝ)) with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨C', hC'⟩ := ih (√3 / 2 * δ) (α / s) (max (β / δ) (α / s)) (by positivity)
    (by positivity) (le_max_right _ _)
  refine ⟨max s (C' + s / 2), fun b hb hδb hαb hβb => ?_⟩
  set L := span ℤ (range b) with hL
  obtain ⟨v, hvL, hv0, hmin⟩ := exists_shortest (by omega) b hb
  have hvδ : δ ≤ ‖v‖ := hδb v hvL hv0
  -- By step 1, `δ ≤ |v| ≤ √(n+1) β^{1/(n+1)}`.
  have hvs : ‖v‖ ≤ s := by
    obtain ⟨x, hxL, hx0, hx⟩ := step1 (by omega) b hb
    refine (hmin x hxL hx0).trans (hx.trans ?_)
    rw [hs]
    gcongr
    exact (cov_pos hb).le
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  -- The projection `π` to `v^⊥ ≅ ℝⁿ`.
  have : Fact (finrank ℝ (E (n + 1)) = n + 1) := ⟨by simp⟩
  have hK : finrank ℝ (ℝ ∙ v)ᗮ = n := Submodule.finrank_orthogonal_span_singleton hv0
  let ψ : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] E n := ((stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).reindex (finCongr hK)).repr
  let pK : E (n + 1) →ₗ[ℝ] (ℝ ∙ v)ᗮ := (projL v).codRestrict (ℝ ∙ v)ᗮ fun x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_projL hv0 x)
  let π : E (n + 1) →ₗ[ℝ] E n := ψ.toLinearEquiv.toLinearMap ∘ₗ pK
  have hπn : ∀ x, ‖π x‖ = ‖projL v x‖ := fun x => by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.norm_map, pK, Submodule.coe_norm, LinearMap.codRestrict_apply]
  have hπi : ∀ x y, ⟪π x, π y⟫ = ⟪projL v x, projL v y⟫ := fun x y => by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.inner_map_map, pK, Submodule.coe_inner, LinearMap.codRestrict_apply]
  have hπv : π v = 0 := by rw [← norm_eq_zero, hπn, projL_self v hv0, norm_zero]
  have hπs : Function.Surjective π := by
    intro y
    refine ⟨(ψ.symm y : E (n + 1)), ?_⟩
    have hk := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (ψ.symm y).2
    have : pK (ψ.symm y) = ψ.symm y := by
      ext1
      simp [pK, projL_apply, coef, hk]
    simp [π, this]
  set M := L.map (π.restrictScalars ℤ) with hM
  -- `M` meets bounded sets in finite sets: lift each point to a lattice vector near it.
  have hLfin : Arche.Lessons.LatticePoints.Discrete.LocFin L :=
    (Arche.Lessons.LatticePoints.Discrete.cert L).2 ⟨n + 1, b, hb, rfl⟩
  have hMfin : Arche.Lessons.LatticePoints.Discrete.LocFin M := by
    intro S hS
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hS
    have hT := hLfin (Metric.closedBall 0 (R + ‖v‖ / 2)) Metric.isBounded_closedBall
    refine (hT.image π).subset ?_
    rintro y ⟨hyS, x, hxL, rfl⟩
    obtain ⟨t, ht⟩ := adjust v x
    refine ⟨x - (t : ℝ) • v, ⟨?_, L.sub_mem hxL (by rw [Int.cast_smul_eq_zsmul]; exact L.smul_mem t hvL)⟩, ?_⟩
    · have hy := hR hyS
      simp only [Metric.mem_closedBall, dist_zero_right, LinearMap.coe_restrictScalars] at hy ⊢
      calc ‖x - (t : ℝ) • v‖ = ‖projL v x + (x - (t : ℝ) • v - projL v x)‖ := by congr 1; abel
        _ ≤ ‖projL v x‖ + ‖x - (t : ℝ) • v - projL v x‖ := norm_add_le _ _
        _ ≤ R + ‖v‖ / 2 := by rw [← hπn]; linarith
    · simp [map_sub, map_smul, hπv]
  -- By `geo.lattice.discrete`, `M` is a lattice; its rank is `n` since it spans `ℝⁿ`.
  obtain ⟨r, u, hu, huM⟩ := (Arche.Lessons.LatticePoints.Discrete.cert M).1 hMfin
  have hr : r = n := by
    have h1 := linearIndependent_iff_card_eq_finrank_span.1 hu
    have htop : span ℝ (range u) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := hπs y
      have hspan : span ℝ (range b) = ⊤ := hb.span_eq_top_of_card_eq_finrank' (by simp)
      have hx : x ∈ span ℝ (range b) := hspan ▸ Submodule.mem_top
      have hle : span ℝ (range b) ≤ (span ℝ (range u)).comap π := by
        rw [span_le]
        rintro _ ⟨i, rfl⟩
        have hm : π (b i) ∈ M := ⟨b i, subset_span ⟨i, rfl⟩, rfl⟩
        rw [← huM] at hm
        exact span_le_restrictScalars ℤ ℝ _ hm
      exact hle hx
    rw [Set.finrank, htop, finrank_top, finrank_euclideanSpace_fin] at h1
    simpa using h1
  subst hr
  -- Lifting the basis `u` gives `Δ(L) = |v| Δ(M)`.
  obtain ⟨w, -, hBli, hBspan, hBG⟩ := lift π hvL hv0 hmin hπn hπi hu huM
  have hGb : G b = ‖v‖ ^ 2 * G u := by
    rw [← hBG]; exact (G_eq_of_span hBli hBspan).symm
  have hcov : cov b = ‖v‖ * cov u := by
    rw [cov, cov, hGb, Real.sqrt_mul (by positivity), Real.sqrt_sq hvpos.le]
  have hcu1 : α / s ≤ cov u := by
    rw [div_le_iff₀ hs0]
    have : α ≤ ‖v‖ * cov u := hcov ▸ hαb
    nlinarith [(cov_pos hu).le]
  have hcu2 : cov u ≤ max (β / δ) (α / s) := by
    refine le_max_of_le_left ?_
    rw [le_div_iff₀ hδ]
    have : ‖v‖ * cov u ≤ β := hcov ▸ hβb
    nlinarith [(cov_pos hu).le]
  -- The nonzero vectors of `M` have length at least `(√3/2)|v| ≥ (√3/2)δ`.
  have hushort : ∀ y ∈ span ℤ (range u), y ≠ 0 → √3 / 2 * δ ≤ ‖y‖ := by
    intro y hy hy0
    rw [huM] at hy
    obtain ⟨x, hxL, rfl⟩ := hy
    simp only [LinearMap.coe_restrictScalars] at hy0 ⊢
    have hpx : projL v x ≠ 0 := fun e => hy0 (by rw [← norm_eq_zero, hπn, e, norm_zero])
    have h3 := proj_long hvL hv0 hmin hxL hpx
    rw [hπn]
    have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hge : √3 / 2 * ‖v‖ ≤ ‖projL v x‖ :=
      (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1
        (by rw [mul_pow, div_pow, h33]; linarith)
    calc √3 / 2 * δ ≤ √3 / 2 * ‖v‖ := by gcongr
      _ ≤ _ := hge
  -- The induction hypothesis gives a short basis `u'` of `M`; lift it.
  obtain ⟨u', hu', hu'span, hu'C⟩ := hC' u hu hushort hcu1 hcu2
  obtain ⟨w', hw', hB'li, hB'span, -⟩ := lift π hvL hv0 hmin hπn hπi hu' (hu'span.trans huM)
  refine ⟨Fin.cons v w', hB'li, hB'span, fun j => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]; exact hvs.trans (le_max_left _ _)
  · simp only [Fin.cons_succ]
    refine (hw' i).2.trans (le_max_of_le_right ?_)
    linarith [hu'C i]

/-- Step 2 in every dimension `n ≥ 1`, by induction on `n`. -/
theorem step2 (n : ℕ) (hn : 1 ≤ n) : ShortBases n :=
  Nat.le_induction shortBases_one (fun n hn ih => shortBases_succ n hn ih) n hn

/-- A lattice of `ℝⁿ`: the integer span of a basis. -/
def IsLattice {n : ℕ} (L : Submodule ℤ (E n)) : Prop :=
  ∃ b : Fin n → E n, LinearIndependent ℝ b ∧ span ℤ (range b) = L

open Classical in
/-- The covolume `Δ(L)`, computed from any basis. -/
def covol {n : ℕ} (L : Submodule ℤ (E n)) : ℝ :=
  if h : IsLattice L then cov h.choose else 0

/-- `λ(L)`: the infimum of the lengths of the nonzero vectors of `L`. -/
def shortest {n : ℕ} (L : Submodule ℤ (E n)) : ℝ :=
  ⨅ x : {x : E n // x ∈ L ∧ x ≠ 0}, ‖x.1‖

/-- Lattices `L k` converge to `L` if there are bases of `L k` converging to a basis of `L`. -/
def Converges {n : ℕ} (Lk : ℕ → Submodule ℤ (E n)) (L : Submodule ℤ (E n)) : Prop :=
  ∃ (bk : ℕ → Fin n → E n) (b : Fin n → E n),
    (∀ k, LinearIndependent ℝ (bk k) ∧ span ℤ (range (bk k)) = Lk k) ∧
    LinearIndependent ℝ b ∧ span ℤ (range b) = L ∧
    ∀ i, Tendsto (fun k => bk k i) atTop (𝓝 (b i))

lemma covol_eq {n : ℕ} {b : Fin n → E n} (hb : LinearIndependent ℝ b) :
    covol (span ℤ (range b)) = cov b := by
  have h : IsLattice (span ℤ (range b)) := ⟨b, hb, rfl⟩
  rw [covol, dif_pos h, cov, cov, G_eq_of_span h.choose_spec.1 (h.choose_spec.2)]

lemma le_shortest_iff {n : ℕ} (hn : 1 ≤ n) {L : Submodule ℤ (E n)} (hL : IsLattice L) (ε : ℝ) :
    ε ≤ shortest L ↔ ∀ x ∈ L, x ≠ 0 → ε ≤ ‖x‖ := by
  obtain ⟨b, hb, rfl⟩ := hL
  have ne : Nonempty {x : E n // x ∈ span ℤ (range b) ∧ x ≠ 0} :=
    ⟨⟨b ⟨0, by omega⟩, subset_span ⟨_, rfl⟩, hb.ne_zero _⟩⟩
  constructor
  · intro h x hx hx0
    have bdd : BddBelow (range fun x : {x : E n // x ∈ span ℤ (range b) ∧ x ≠ 0} => ‖x.1‖) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
    exact h.trans (ciInf_le bdd ⟨x, hx, hx0⟩)
  · intro h
    exact le_ciInf fun x => h x.1 x.2.1 x.2.2

lemma G_nonneg_sq {n : ℕ} (b : Fin n → E n) : G b = cov b ^ 2 := by
  rw [cov, Real.sq_sqrt]; rw [G_E]; positivity

lemma continuous_G {n : ℕ} : Continuous fun b : Fin n → E n => G b := by
  unfold G gram
  refine Continuous.matrix_det ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  show Continuous fun b : Fin n → E n => ⟪b i, b j⟫
  exact Continuous.inner (continuous_apply i) (continuous_apply j)

/-- Step 3: part (a). -/
theorem step3 {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (Lk : ℕ → Submodule ℤ (E n))
    (hL : ∀ k, IsLattice (Lk k)) (hcov : ∀ k, covol (Lk k) = 1)
    (hshort : ∀ k, ε ≤ shortest (Lk k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L, IsLattice L ∧ Converges (Lk ∘ φ) L ∧ covol L = 1 ∧
      ε ≤ shortest L := by
  classical
  -- By step 2 each `L k` has a basis with entries bounded by `C`.
  obtain ⟨C, hC⟩ := step2 n hn ε 1 1 hε one_pos le_rfl
  have hbk : ∀ k, ∃ b : Fin n → E n, LinearIndependent ℝ b ∧ span ℤ (range b) = Lk k ∧
      ∀ i, ‖b i‖ ≤ C := by
    intro k
    obtain ⟨b, hb, hbL⟩ := hL k
    have hc : cov b = 1 := by rw [← covol_eq hb, hbL, hcov]
    obtain ⟨b', hb', hspan, hbd⟩ := hC b hb
      (fun x hx hx0 => (le_shortest_iff hn (hL k) ε).1 (hshort k) x (hbL ▸ hx) hx0)
      hc.ge hc.le
    exact ⟨b', hb', hspan.trans hbL, hbd⟩
  choose bk hbkli hbkL hbkC using hbk
  -- A subsequence converges.
  have hcpt : IsCompact (univ.pi fun _ : Fin n => Metric.closedBall (0 : E n) C) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨B, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := bk) fun k i _ => by
    simpa using hbkC k i
  -- `|det B| = 1` by continuity, so `B` is a basis.
  have hGk : ∀ k, G (bk k) = 1 := fun k => by
    rw [G_nonneg_sq, ← covol_eq (hbkli k), hbkL, hcov, one_pow]
  have hGB : G B = 1 := by
    have h1 : Tendsto (fun k => G (bk (φ k))) atTop (𝓝 (G B)) :=
      (continuous_G.tendsto B).comp hlim
    simp only [hGk] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  have hBli : LinearIndependent ℝ B := by
    rw [li_iff]; intro h; rw [G_E, h] at hGB; norm_num at hGB
  have hcovB : cov B = 1 := by rw [cov, hGB, Real.sqrt_one]
  refine ⟨φ, hφ, span ℤ (range B), ⟨B, hBli, rfl⟩,
    ⟨fun k => bk (φ k), B, fun k => ⟨hbkli _, hbkL _⟩, hBli, rfl,
      fun i => (continuous_apply i).continuousAt.tendsto.comp hlim⟩,
    by rw [covol_eq hBli, hcovB], ?_⟩
  -- `|Bm| ≥ ε` for integral `m ≠ 0`, as a limit of `|B_k m| ≥ ε`.
  rw [le_shortest_iff hn ⟨B, hBli, rfl⟩]
  intro x hx hx0
  obtain ⟨m, hm⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
  have hm0 : m ≠ 0 := by rintro rfl; apply hx0; rw [← hm]; simp
  have hxk : ∀ k, ε ≤ ‖∑ i, m i • bk (φ k) i‖ := by
    intro k
    refine (le_shortest_iff hn (hL (φ k)) ε).1 (hshort (φ k)) _ ?_ ?_
    · rw [← hbkL]; exact sum_mem fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
    · intro e
      apply hm0
      have := Fintype.linearIndependent_iff.1 (hbkli (φ k)) (fun i => (m i : ℝ))
        (by simpa [Int.cast_smul_eq_zsmul] using e)
      funext i; exact_mod_cast this i
  have hconv : Tendsto (fun k => ∑ i, m i • bk (φ k) i) atTop (𝓝 x) := by
    rw [← hm]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).continuousAt.tendsto.comp hlim).const_smul (m i)
  exact ge_of_tendsto' hconv.norm hxk

lemma exists_pos_le (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (N : ℕ) :
    ∃ e > 0, ∀ k < N, e ≤ f k := by
  induction N with
  | zero => exact ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ N ih =>
    obtain ⟨e, he, hle⟩ := ih
    refine ⟨min e (f N), lt_min he (hf N), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · exact (min_le_left _ _).trans (hle k h)
    · exact min_le_right _ _

/-- Step 4: part (b). -/
theorem step4 {n : ℕ} (hn : 1 ≤ n) {Lk : ℕ → Submodule ℤ (E n)} {L : Submodule ℤ (E n)}
    (h : Converges Lk L) : ∃ ε > 0, ∀ k, ε ≤ shortest (Lk k) := by
  classical
  obtain ⟨bk, B, hbk, hBli, -, hlim⟩ := h
  let T : (EuclideanSpace ℝ (Fin n)) → E n := fun m => ∑ i, m i • B i
  have hTc : Continuous T := continuous_finsetSum _ fun i _ =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous).smul continuous_const
  -- `σ`, the least value of `|Bm|` on the unit sphere, is positive.
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  obtain ⟨m0, hm0, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hne
    (hTc.norm.continuousOn)
  set σ := ‖T m0‖
  have hσ : 0 < σ := by
    refine norm_pos_iff.2 fun e => ?_
    have := Fintype.linearIndependent_iff.1 hBli (fun i => m0 i) e
    have : m0 = 0 := by ext i; exact this i
    simp [this] at hm0
  have hT : ∀ m, σ * ‖m‖ ≤ ‖T m‖ := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hmn : 0 < ‖m‖ := norm_pos_iff.2 hm
    have hs : ‖m‖⁻¹ • m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [norm_smul, hmn.ne']
    have := hmin hs
    simp only [mem_setOf_eq, T] at this
    simp only [T, PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, norm_smul,
      norm_inv, norm_norm] at this
    rw [le_inv_mul_iff₀ hmn, mul_comm] at this
    exact this
  -- `|(B_k - B)m| ≤ D_k |m|` with `D_k → 0`.
  let D : ℕ → ℝ := fun k => ∑ i, ‖bk k i - B i‖
  have hD : Tendsto D atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (hlim i))
    simpa [D] using this
  have hdiff : ∀ k (m : EuclideanSpace ℝ (Fin n)), ‖∑ i, m i • bk k i - T m‖ ≤ D k * ‖m‖ := by
    intro k m
    have : ∑ i, m i • bk k i - T m = ∑ i, m i • (bk k i - B i) := by
      simp [T, smul_sub, Finset.sum_sub_distrib]
    rw [this]; simp only [D]; rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_comm]
    gcongr
    exact PiLp.norm_apply_le m i
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hD.eventually (ge_mem_nhds (half_pos hσ)))
  -- The finitely many `L k` with `k < k₀` have shortest vectors of positive length.
  have hℓ : ∀ k, ∃ ℓ > 0, ∀ x ∈ Lk k, x ≠ 0 → ℓ ≤ ‖x‖ := by
    intro k
    obtain ⟨v, hvL, hv0, hvmin⟩ := exists_shortest hn (bk k) (hbk k).1
    exact ⟨‖v‖, norm_pos_iff.2 hv0, fun x hx hx0 => hvmin x ((hbk k).2 ▸ hx) hx0⟩
  choose ℓ hℓpos hℓ using hℓ
  obtain ⟨e, he, hle⟩ := exists_pos_le ℓ hℓpos k0
  refine ⟨min (σ / 2) e, lt_min (half_pos hσ) he, fun k => ?_⟩
  rw [le_shortest_iff hn ⟨bk k, (hbk k).1, (hbk k).2⟩]
  intro x hx hx0
  by_cases hk : k < k0
  · exact (min_le_right _ _).trans ((hle k hk).trans (hℓ k x hx hx0))
  · push Not at hk
    refine (min_le_left _ _).trans ?_
    rw [← (hbk k).2] at hx
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
    let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (c i : ℝ)
    have hxm : x = ∑ i, m i • bk k i := by rw [← hc]; simp [m, Int.cast_smul_eq_zsmul]
    -- An integral `m ≠ 0` has `|m| ≥ 1`.
    have hm1 : 1 ≤ ‖m‖ := by
      have : c ≠ 0 := by rintro rfl; apply hx0; rw [← hc]; simp
      obtain ⟨i, hi⟩ := Function.ne_iff.1 this
      have h1 : (1 : ℝ) ≤ |(c i : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
      have h2 := PiLp.norm_apply_le m i
      simp only [m, Real.norm_eq_abs] at h2
      linarith
    have h1 := hT m
    have h2 := hdiff k m
    have h3 := hk0 k hk
    have : ‖T m‖ ≤ ‖x‖ + D k * ‖m‖ := by
      rw [hxm]
      have := norm_sub_le_norm_sub_add_norm_sub (T m) (∑ i, m i • bk k i) 0
      simp only [sub_zero] at this
      calc ‖T m‖ ≤ ‖∑ i, m i • bk k i‖ + ‖∑ i, m i • bk k i - T m‖ := by
            have := norm_sub_norm_le (T m) (∑ i, m i • bk k i)
            rw [← norm_neg (T m - _), neg_sub] at this; linarith
        _ ≤ _ := by linarith
    nlinarith [norm_nonneg m]

/-- geo.lattice.mahler.proof. Mahler's criterion in `ℝⁿ`, `n ≥ 1`, lattices given by bases:
(a) lattices of covolume `1` with `λ ≥ ε` have a subsequence converging to a lattice of
covolume `1` with `λ ≥ ε`; (b) convergent lattices have `λ` bounded away from `0`. -/
theorem certificate {n : ℕ} (hn : 1 ≤ n) :
    (∀ ε > 0, ∀ Lk : ℕ → Submodule ℤ (E n), (∀ k, IsLattice (Lk k)) →
      (∀ k, covol (Lk k) = 1) → (∀ k, ε ≤ shortest (Lk k)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L, IsLattice L ∧ Converges (Lk ∘ φ) L ∧ covol L = 1 ∧
        ε ≤ shortest L) ∧
    (∀ (Lk : ℕ → Submodule ℤ (E n)) (L : Submodule ℤ (E n)), Converges Lk L →
      ∃ ε > 0, ∀ k, ε ≤ shortest (Lk k)) :=
  ⟨fun _ hε Lk hL hcov hshort => step3 hn hε Lk hL hcov hshort, fun _ _ h => step4 hn h⟩

end Arche.Lessons.DynamicsTwo.Mahler

end
