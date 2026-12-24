import Arche.Lessons.Multipliers.Weak
import Mathlib.Algebra.Order.Chebyshev

/-!
# Bounds for smooth functions by the Laplacian

Steps 1 to 3 of `ana.sobolev.interior-regularity.proof`. Step 4 is in `Interior`.
-/

open MeasureTheory Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace Arche.Lessons.Multipliers.InteriorSmooth
noncomputable section
open Weak

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Integrals of smooth functions -/

omit [InnerProductSpace ℝ F] in
lemma sq_int {v : Sp n → F} (hv : Continuous v) {V : Set (Sp n)} (hV : IsCompact (closure V)) :
    Integrable (fun x => ‖v x‖ ^ 2) (volume.restrict V) :=
  ((hv.norm.pow 2).continuousOn.integrableOn_compact hV).mono_set subset_closure

omit [InnerProductSpace ℝ F] in
lemma l2 {v : Sp n → F} (hv : Continuous v) {V : Set (Sp n)} (hV : IsCompact (closure V)) :
    L2 V v := by
  refine (memLp_two_iff_integrable_sq_norm ?_).2 (sq_int hv hV)
  exact hv.aestronglyMeasurable

omit [InnerProductSpace ℝ F] in
lemma Q_mono {v : Sp n → F} (hv : Continuous v) {V W : Set (Sp n)} (s : V ⊆ W)
    (hW : IsCompact (closure W)) : Q V v ≤ Q W v :=
  setIntegral_mono_set (sq_int hv hW) (.of_forall fun _ => by positivity) (.of_forall fun _ h => s h)

omit [InnerProductSpace ℝ F] in
lemma Q_eqOn {V : Set (Sp n)} (hV : IsOpen V) {f g : Sp n → F} (h : EqOn f g V) :
    Q V f = Q V g := setIntegral_congr_fun hV.measurableSet fun x hx => by simp only [h hx]

lemma compact_left {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {a b : Sp n → G} (c : HasCompactSupport a ∨ HasCompactSupport b) :
    HasCompactSupport fun x => ⟪a x, b x⟫ := by
  rcases c with c | c
  · exact c.mono fun x hx h => hx (by simp [h])
  · exact c.mono fun x hx h => hx (by simp [h])

lemma ibp {a b : Sp n → F} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (c : HasCompactSupport a ∨ HasCompactSupport b) (i : Fin n) :
    ∫ x, ⟪a x, D i b x⟫ = - ∫ x, ⟪D i a x, b x⟫ := by
  have j {f g : Sp n → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
      (c : HasCompactSupport f ∨ HasCompactSupport g) : Integrable fun x => ⟪f x, g x⟫ :=
    (hf.continuous.inner hg.continuous).integrable_of_hasCompactSupport (compact_left c)
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := innerSL ℝ)
    (j (D_smooth ha i) hb (c.imp (fun c => c.fderiv_apply ℝ (e i)) id))
    (j ha (D_smooth hb i) (c.imp id (fun c => c.fderiv_apply ℝ (e i))))
    (j ha hb c) (fun x _ => diff ha x) (fun x _ => diff hb x)

lemma lap_smooth {f : Sp n → F} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  ContDiff.sum fun i _ => D_smooth (D_smooth h i) i

/-! ### Step 1: test functions -/

/-- Step 1: for a test function the second derivatives have together the size of the Laplacian. -/
lemma second {v : Sp n → F} (hv : ContDiff ℝ ∞ v) (c : HasCompactSupport v) :
    ∑ i, ∑ j, ∫ x, ‖D i (D j v) x‖ ^ 2 = ∫ x, ‖lap v x‖ ^ 2 := by
  have cD {f : Sp n → F} (c : HasCompactSupport f) (i : Fin n) : HasCompactSupport (D i f) :=
    c.fderiv_apply ℝ (e i)
  have k (i j : Fin n) : ∫ x, ‖D i (D j v) x‖ ^ 2 = ∫ x, ⟪D i (D i v) x, D j (D j v) x⟫ := by
    simp_rw [← real_inner_self_eq_norm_sq]
    rw [ibp (D_smooth (D_smooth hv j) i) (D_smooth hv j) (.inr (cD c j)) i,
      ibp (D_smooth (D_smooth hv i) i) (D_smooth hv j) (.inr (cD c j)) j]
    congr 2; ext x
    rw [D_comm hv i j, D_comm (D_smooth hv i) i j]
  simp_rw [k, ← real_inner_self_eq_norm_sq, lap, sum_inner, inner_sum]
  have int (i j : Fin n) : Integrable fun x => ⟪D i (D i v) x, D j (D j v) x⟫ :=
    ((D_smooth (D_smooth hv i) i).continuous.inner
      (D_smooth (D_smooth hv j) j).continuous).integrable_of_hasCompactSupport
      (compact_left (.inl (cD (cD c i) i)))
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => int i j).symm

/-! ### Step 2: first derivatives -/

lemma D_prod {χ : Sp n → ℝ} {v : Sp n → F} (hχ : ContDiff ℝ ∞ χ) (hv : ContDiff ℝ ∞ v)
    (i : Fin n) : D i (fun x => χ x • v x) = fun x => D i χ x • v x + χ x • D i v x := by
  ext x
  rw [D, fderiv_fun_smul (diff hχ x) (diff hv x)]
  simp [D, add_comm]

lemma bounded {χ : Sp n → ℝ} (h : Continuous χ) (c : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, χ x ^ 2 ≤ M := by
  obtain ⟨M, hM⟩ := h.bounded_above_of_compact_support c
  exact ⟨M ^ 2, by positivity, fun x => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩

lemma bounded' {χ : Fin n → Sp n → ℝ} (h : ∀ i, Continuous (χ i))
    (c : ∀ i, HasCompactSupport (χ i)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, χ i x ^ 2 ≤ M := by
  choose M h0 hM using fun i => bounded (h i) (c i)
  exact ⟨∑ i, M i, Finset.sum_nonneg fun i _ => h0 i, fun i x => (hM i x).trans
    (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ i))⟩

/-- Step 2: the first derivatives inside are bounded by the Laplacian and the function. -/
lemma first {V W : Set (Sp n)} (h : Inside V W) (hW : IsOpen W) (cW : IsCompact (closure W)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Sp n → F, ContDiff ℝ ∞ v →
      ∑ i, Q V (D i v) ≤ C * (Q W (lap v) + Q W v) := by
  obtain ⟨χ, t, r, one⟩ := cutoff h hW
  obtain ⟨M, M0, hM⟩ := bounded' (χ := fun i => D i χ) (fun i => (D_smooth t.smooth i).continuous)
    fun i => (t.D i).compact
  refine ⟨1 + 4 * (n * M), by positivity, fun v hv => ?_⟩
  have cχ := t.smooth.continuous
  have cv := hv.continuous
  have cD (i) := (D_smooth hv i).continuous
  have cDχ (i) := (D_smooth t.smooth i).continuous
  have cl := (lap_smooth hv).continuous
  have zero {x : Sp n} (hx : x ∉ W) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun a => hx (t.sub a)
  have zeroD {x : Sp n} (hx : x ∉ W) (i) : D i χ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun a => hx ((t.D i).sub a)
  have comp {f : Sp n → ℝ} (hf : ∀ x, x ∉ tsupport χ → f x = 0) : HasCompactSupport f :=
    HasCompactSupport.intro t.compact hf
  -- the integration by parts
  have s2 : ContDiff ℝ ∞ fun x => χ x ^ 2 := t.smooth.pow 2
  have d2 (i) : D i (fun x => χ x ^ 2) = fun x => 2 * χ x * D i χ x := by
    ext x; rw [D, fderiv_fun_pow _ (diff t.smooth x)]; simp [D]
  have parts (i : Fin n) : ∫ x, ⟪χ x ^ 2 • v x, D i (D i v) x⟫ =
      - ∫ x, (χ x ^ 2 * ‖D i v x‖ ^ 2 + 2 * (χ x * D i χ x) * ⟪v x, D i v x⟫) := by
    rw [ibp (a := fun x => χ x ^ 2 • v x) (s2.smul hv) (D_smooth hv i) (.inl ?_) i]
    · congr 2; ext x
      rw [D_prod s2 hv, d2]
      simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp; ring
    · exact t.compact.mono fun x hx h => hx (by simp [h])
  have i1 (i) : Integrable fun x => χ x ^ 2 * ‖D i v x‖ ^ 2 +
      2 * (χ x * D i χ x) * ⟪v x, D i v x⟫ := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (comp fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have i2 (i) : Integrable fun x => ⟪χ x ^ 2 • v x, D i (D i v) x⟫ := by
    have := (D_smooth (D_smooth hv i) i).continuous
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (comp fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have total : ∫ x, ∑ i, (χ x ^ 2 * ‖D i v x‖ ^ 2 + 2 * (χ x * D i χ x) * ⟪v x, D i v x⟫) =
      ∫ x, -(χ x ^ 2 * ⟪v x, lap v x⟫) := by
    rw [integral_finsetSum _ fun i _ => i1 i, integral_neg]
    have : ∀ x, χ x ^ 2 * ⟪v x, lap v x⟫ = ∑ i, ⟪χ x ^ 2 • v x, D i (D i v) x⟫ := fun x => by
      simp [lap, inner_sum, inner_smul_left, Finset.mul_sum]
    simp_rw [this]
    rw [integral_finsetSum _ fun i _ => i2 i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [parts, neg_neg]
  -- the estimate of the products
  have i3 : Integrable fun x => ∑ i, χ x ^ 2 * ‖D i v x‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (comp fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have i4 : Integrable fun x => ∑ i, 4 * (D i χ x ^ 2 * ‖v x‖ ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (comp fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport fun a => hx (D_support _ χ a)]
  have i5 : Integrable fun x => -(χ x ^ 2 * ⟪v x, lap v x⟫) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (comp fun x hx => ?_)
    simp [image_eq_zero_of_notMem_tsupport hx]
  have young (x) (i) : χ x ^ 2 * ‖D i v x‖ ^ 2 ≤
      2 * (χ x ^ 2 * ‖D i v x‖ ^ 2 + 2 * (χ x * D i χ x) * ⟪v x, D i v x⟫) +
        4 * (D i χ x ^ 2 * ‖v x‖ ^ 2) := by
    have := sq_nonneg ‖χ x • D i v x + (2 * D i χ x) • v x‖
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow, mul_pow,
      real_inner_comm] at this
    simp only [Real.norm_eq_abs, sq_abs, conj_trivial] at this
    nlinarith
  have main : ∫ x, ∑ i, χ x ^ 2 * ‖D i v x‖ ^ 2 ≤
      ∫ x, (2 * -(χ x ^ 2 * ⟪v x, lap v x⟫) + ∑ i, 4 * (D i χ x ^ 2 * ‖v x‖ ^ 2)) := by
    rw [integral_add (i5.const_mul 2) i4, integral_const_mul, ← total, ← integral_const_mul,
      ← integral_add ((integrable_finsetSum _ fun i _ => i1 i).const_mul 2) i4]
    refine integral_mono i3
      (((integrable_finsetSum _ fun i _ => i1 i).const_mul 2).add i4) fun x => ?_
    simp only
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => young x i
  calc ∑ i, Q V (D i v) = ∫ x in V, ∑ i, χ x ^ 2 * ‖D i v x‖ ^ 2 := by
        simp only [Q]
        rw [← integral_finsetSum _ fun i _ => sq_int (cD i) h.compact]
        exact setIntegral_congr_fun h.isOpen.measurableSet fun x hx => by
          simp [one x (subset_closure hx)]
    _ ≤ ∫ x, ∑ i, χ x ^ 2 * ‖D i v x‖ ^ 2 :=
        setIntegral_le_integral i3 (.of_forall fun x => by positivity)
    _ ≤ _ := main
    _ = ∫ x in W, (2 * -(χ x ^ 2 * ⟪v x, lap v x⟫) + ∑ i, 4 * (D i χ x ^ 2 * ‖v x‖ ^ 2)) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        simp [zero hx, zeroD hx]
    _ ≤ ∫ x in W, (‖lap v x‖ ^ 2 + (1 + 4 * (n * M)) * ‖v x‖ ^ 2) := by
        refine integral_mono (((i5.const_mul 2).add i4).integrableOn)
          ((sq_int cl cW).add ((sq_int cv cW).const_mul _)) fun x => ?_
        have a : ∑ i, 4 * (D i χ x ^ 2 * ‖v x‖ ^ 2) ≤ ∑ _i : Fin n, 4 * (M * ‖v x‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => by have := hM i x; gcongr
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
        have b := abs_real_inner_le_norm (v x) (lap v x)
        have c1 : χ x ^ 2 ≤ 1 := pow_le_one₀ (r x).1 (r x).2
        have c2 : -(χ x ^ 2 * ⟪v x, lap v x⟫) ≤ ‖v x‖ * ‖lap v x‖ := by
          have : -(χ x ^ 2 * ⟪v x, lap v x⟫) = χ x ^ 2 * -⟪v x, lap v x⟫ := by ring
          rw [this]
          calc _ ≤ χ x ^ 2 * (‖v x‖ * ‖lap v x‖) := by
                gcongr; exact (neg_le_abs _).trans b
            _ ≤ 1 * (‖v x‖ * ‖lap v x‖) := by gcongr
            _ = _ := one_mul _
        simp only
        nlinarith [sq_nonneg (‖v x‖ - ‖lap v x‖)]
    _ = Q W (lap v) + (1 + 4 * (n * M)) * Q W v := by
        rw [integral_add (sq_int cl cW) ((sq_int cv cW).const_mul _), integral_const_mul]; rfl
    _ ≤ _ := by
        have := Q_nonneg W (lap v)
        have : 0 ≤ 4 * (n * M) * Q W (lap v) := by positivity
        linarith

/-! ### Step 3: all orders -/

/-- The sum of the squares of the norms of all iterated derivatives of order at most `k`. -/
def S : ℕ → (Sp n → F) → Set (Sp n) → ℝ
  | 0, v, V => Q V v
  | k + 1, v, V => Q V v + ∑ i, S k (D i v) V

lemma S_nonneg (k : ℕ) (v : Sp n → F) (V : Set (Sp n)) : 0 ≤ S k v V := by
  induction k generalizing v with
  | zero => exact Q_nonneg _ _
  | succ k ih => exact add_nonneg (Q_nonneg _ _) (Finset.sum_nonneg fun i _ => ih _)

lemma S_ge {k : ℕ} (w : List (Fin n)) (hw : w.length ≤ k) (v : Sp n → F) (V : Set (Sp n)) :
    Q V (Dw w v) ≤ S k v V := by
  induction k generalizing v w with
  | zero => rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]; exact le_rfl
  | succ k ih =>
    cases w with
    | nil => exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => S_nonneg _ _ _)
    | cons i w =>
      refine (ih w (Nat.le_of_succ_le_succ hw) (D i v)).trans ?_
      exact (Finset.single_le_sum (f := fun i => S k (D i v) V) (fun i _ => S_nonneg _ _ _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (Q_nonneg _ _))

lemma S_le {k : ℕ} {v : Sp n → F} {V : Set (Sp n)} {M : ℝ}
    (h : ∀ w : List (Fin n), w.length ≤ k → Q V (Dw w v) ≤ M) : S k v V ≤ (1 + n) ^ k * M := by
  induction k generalizing v with
  | zero => rw [pow_zero, one_mul]; exact h [] le_rfl
  | succ k ih =>
    have M0 : 0 ≤ M := (Q_nonneg _ _).trans (h [] (Nat.zero_le _))
    have a : ∑ i, S k (D i v) V ≤ ∑ _i : Fin n, (1 + n : ℝ) ^ k * M :=
      Finset.sum_le_sum fun i _ => ih fun w hw => h (i :: w) (Nat.succ_le_succ hw)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
    have b : Q V v ≤ M := h [] (Nat.zero_le _)
    have c : M ≤ (1 + n : ℝ) ^ k * M :=
      le_mul_of_one_le_left M0 (one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    calc S (k + 1) v V ≤ (1 + n : ℝ) ^ k * M + n * ((1 + n) ^ k * M) := add_le_add (b.trans c) a
      _ = _ := by ring

lemma S_mono {k : ℕ} {v : Sp n → F} (hv : ContDiff ℝ ∞ v) {V W : Set (Sp n)} (s : V ⊆ W)
    (hW : IsCompact (closure W)) : S k v V ≤ S k v W := by
  induction k generalizing v with
  | zero => exact Q_mono hv.continuous s hW
  | succ k ih =>
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ih (D_smooth hv i)
    exact add_le_add (Q_mono hv.continuous s hW) this

lemma D_lap {v : Sp n → F} (hv : ContDiff ℝ ∞ v) (i : Fin n) : lap (D i v) = D i (lap v) := by
  have : lap v = ∑ j, D j (D j v) := by ext x; simp [lap]
  ext x
  rw [this, D, fderiv_sum fun j _ => diff (D_smooth (D_smooth hv j) j) x,
    _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = D i (D j (D j v)) x
  rw [D_comm hv j i, D_comm (D_smooth hv j) j i]

lemma sq_sum (a : Fin n → ℝ) : (∑ i, a i) ^ 2 ≤ n * ∑ i, a i ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)

/-- Step 3 for `k = 0`. -/
lemma zero_order {V W : Set (Sp n)} (h : Inside V W) (hW : IsOpen W) (cW : IsCompact (closure W)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Sp n → F, ContDiff ℝ ∞ v → S 2 v V ≤ C * (Q W (lap v) + Q W v) := by
  obtain ⟨V₁, h1, h2⟩ := between h hW
  obtain ⟨χ, t, r, one⟩ := cutoff h1 h2.isOpen
  obtain ⟨M, M0, hM⟩ := bounded' (χ := fun i => D i χ) (fun i => (D_smooth t.smooth i).continuous)
    fun i => (t.D i).compact
  obtain ⟨N, N0, hN⟩ := bounded (lap_smooth t.smooth).continuous
    (HasCompactSupport.intro t.compact fun x hx => Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport fun a => hx (D_support i χ (D_support i _ a)))
  obtain ⟨A, A0, hA⟩ := first (F := F) h2 hW cW
  refine ⟨1 + A + 3 * (1 + 4 * (n * M) * A + N), by positivity, fun v hv => ?_⟩
  have sm := t.smooth.smul hv
  have hl := lap_smooth hv
  have cc : HasCompactSupport (fun x => χ x • v x) := t.compact.mono fun x hx h => hx (by simp [h])
  have e1 (i j : Fin n) : Q V (D j (D i v)) = Q V (D j (D i fun x => χ x • v x)) :=
    Q_eqOn h.isOpen (D_congr h.isOpen (D_congr h.isOpen
      (fun x hx => by simp [one x (subset_closure hx)]) i) j)
  have e2 : lap (fun x => χ x • v x) = fun x => χ x • lap v x + (2 : ℝ) • ∑ i, D i χ x • D i v x +
      lap χ x • v x := by
    ext x
    have (i : Fin n) : D i (D i fun x => χ x • v x) x =
        D i (D i χ) x • v x + (2 : ℝ) • (D i χ x • D i v x) + χ x • D i (D i v) x := by
      rw [D_prod t.smooth hv]
      have := congrFun (D_add ((D_smooth t.smooth i).smul hv) (t.smooth.smul (D_smooth hv i)) i) x
      refine this.trans ?_
      have a := congrFun (D_prod (D_smooth t.smooth i) hv i) x
      have b := congrFun (D_prod t.smooth (D_smooth hv i) i) x
      refine (congrArg₂ (· + ·) a b).trans ?_
      simp only [two_smul]; abel
    simp only [lap, this, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
    abel
  have p (x) : ‖lap (fun x => χ x • v x) x‖ ^ 2 ≤
      3 * (‖lap v x‖ ^ 2 + 4 * (n * M) * ∑ i, ‖D i v x‖ ^ 2 + N * ‖v x‖ ^ 2) := by
    rw [e2]
    have a1 : ‖χ x • lap v x‖ ^ 2 ≤ ‖lap v x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (r x).1 (r x).2)
    have a2 : ‖(2 : ℝ) • ∑ i, D i χ x • D i v x‖ ^ 2 ≤ 4 * (n * M) * ∑ i, ‖D i v x‖ ^ 2 := by
      calc _ ≤ (2 * ∑ i, ‖D i χ x • D i v x‖) ^ 2 := by
            rw [norm_smul]; simp only [Real.norm_ofNat]
            gcongr; exact norm_sum_le _ _
        _ = 4 * (∑ i, ‖D i χ x • D i v x‖) ^ 2 := by ring
        _ ≤ 4 * (n * ∑ i, ‖D i χ x • D i v x‖ ^ 2) := by gcongr; exact sq_sum _
        _ ≤ 4 * (n * ∑ i, M * ‖D i v x‖ ^ 2) := by
            gcongr with i
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
            have := hM i x; gcongr
        _ = _ := by rw [← Finset.mul_sum]; ring
    have a3 : ‖lap χ x • v x‖ ^ 2 ≤ N * ‖v x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have := hN x; gcongr
    have a4 := norm_add₃_le (a := χ x • lap v x) (b := (2 : ℝ) • ∑ i, D i χ x • D i v x)
      (c := lap χ x • v x)
    have a5 := pow_le_pow_left₀ (norm_nonneg _) a4 2
    refine a5.trans ?_
    nlinarith [sq_nonneg (‖χ x • lap v x‖ - ‖(2 : ℝ) • ∑ i, D i χ x • D i v x‖),
      sq_nonneg (‖χ x • lap v x‖ - ‖lap χ x • v x‖),
      sq_nonneg (‖(2 : ℝ) • ∑ i, D i χ x • D i v x‖ - ‖lap χ x • v x‖)]
  have cD (i) := (D_smooth hv i).continuous
  have q : ∑ i, ∑ j, Q V (D j (D i v)) ≤
      3 * (Q V₁ (lap v) + 4 * (n * M) * ∑ i, Q V₁ (D i v) + N * Q V₁ v) := by
    have j1 := sq_int hl.continuous h2.compact
    have j2 : Integrable (fun x => ∑ i, ‖D i v x‖ ^ 2) (volume.restrict V₁) :=
      integrable_finsetSum _ fun i _ => sq_int (cD i) h2.compact
    have j3 := sq_int hv.continuous h2.compact
    calc _ = ∑ i, ∑ j, Q V (D j (D i fun x => χ x • v x)) := by simp_rw [e1]
      _ ≤ ∑ i, ∑ j, ∫ x, ‖D j (D i fun x => χ x • v x) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          refine setIntegral_le_integral ?_ (.of_forall fun x => by positivity)
          have := (D_smooth (D_smooth sm i) j).continuous
          refine (this.norm.pow 2).integrable_of_hasCompactSupport ?_
          exact ((cc.fderiv_apply ℝ (e i)).fderiv_apply ℝ (e j)).mono fun x hx h => hx (by
            change ‖D j (D i fun x => χ x • v x) x‖ ^ 2 = 0
            have : D j (D i fun x => χ x • v x) x = 0 := h
            simp [this])
      _ = ∫ x, ‖lap (fun x => χ x • v x) x‖ ^ 2 := by
          rw [Finset.sum_comm]; exact second sm cc
      _ = ∫ x in V₁, ‖lap (fun x => χ x • v x) x‖ ^ 2 := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
          have : lap (fun x => χ x • v x) x = 0 := Finset.sum_eq_zero fun i _ =>
            image_eq_zero_of_notMem_tsupport fun a => hx (t.sub
              (closure_mono (show Function.support (fun x => χ x • v x) ⊆ Function.support χ from
                fun y hy h => hy (by simp [show χ y = 0 from h]))
                (D_support i _ (D_support i _ a))))
          simp [this]
      _ ≤ ∫ x in V₁, 3 * (‖lap v x‖ ^ 2 + 4 * (n * M) * ∑ i, ‖D i v x‖ ^ 2 + N * ‖v x‖ ^ 2) :=
          integral_mono (sq_int (lap_smooth sm).continuous h2.compact)
            (((j1.add (j2.const_mul _)).add (j3.const_mul _)).const_mul _) p
      _ = _ := by
          have k1 := integral_add (j1.add (j2.const_mul (4 * (n * M)))) (j3.const_mul N)
          have k2 := integral_add j1 (j2.const_mul (4 * (n * M)))
          simp only [Pi.add_apply] at k1
          rw [integral_const_mul, k1, k2, integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun i _ => sq_int (cD i) h2.compact]
          rfl
  have f1 := hA v hv
  have f2 : ∑ i, Q V (D i v) ≤ ∑ i, Q V₁ (D i v) := Finset.sum_le_sum fun i _ =>
    Q_mono (cD i) (subset_closure.trans h1.sub) h2.compact
  have f3 : Q V v ≤ Q V₁ v := Q_mono hv.continuous (subset_closure.trans h1.sub) h2.compact
  have f4 : Q V₁ v ≤ Q W v := Q_mono hv.continuous (subset_closure.trans h2.sub) cW
  have f5 : Q V₁ (lap v) ≤ Q W (lap v) := Q_mono hl.continuous (subset_closure.trans h2.sub) cW
  have f6 : S 2 v V = Q V v + (∑ i, Q V (D i v) + ∑ i, ∑ j, Q V (D j (D i v))) := by
    simp only [S, Finset.sum_add_distrib]
  have f7 : 4 * (n * M) * ∑ i, Q V₁ (D i v) ≤ 4 * (n * M) * (A * (Q W (lap v) + Q W v)) := by gcongr
  have f8 : N * Q V₁ v ≤ N * (Q W (lap v) + Q W v) := by
    gcongr; exact f4.trans (le_add_of_nonneg_left (Q_nonneg _ _))
  have := Q_nonneg W (lap v)
  have := Q_nonneg W v
  rw [f6]
  nlinarith

/-- Step 3: for smooth functions the Laplacian and the function bound all derivatives. -/
lemma smooth_bound (k : ℕ) {V W : Set (Sp n)} (h : Inside V W) (hW : IsOpen W)
    (cW : IsCompact (closure W)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Sp n → F, ContDiff ℝ ∞ v →
      S (k + 2) v V ≤ C * (S k (lap v) W + Q W v) := by
  induction k generalizing V W with
  | zero => exact zero_order h hW cW
  | succ k ih =>
    obtain ⟨V₁, h1, h2⟩ := between h hW
    obtain ⟨A, A0, hA⟩ := ih h1 h2.isOpen h2.compact
    obtain ⟨B, B0, hB⟩ := first (F := F) h2 hW cW
    refine ⟨1 + A * (1 + B), by positivity, fun v hv => ?_⟩
    have hl := lap_smooth hv
    have a (i) : S (k + 2) (D i v) V ≤ A * (S k (D i (lap v)) W + Q V₁ (D i v)) := by
      refine (hA _ (D_smooth hv i)).trans ?_
      rw [D_lap hv]
      have := S_mono (k := k) (D_smooth hl i) (subset_closure.trans h2.sub) cW
      gcongr
    have b : ∑ i, S (k + 2) (D i v) V ≤
        A * (∑ i, S k (D i (lap v)) W + ∑ i, Q V₁ (D i v)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => a i
    have c := hB v hv
    have d : Q V v ≤ Q W v :=
      Q_mono hv.continuous (subset_closure.trans (h1.sub.trans (subset_closure.trans h2.sub))) cW
    have e : S (k + 1) (lap v) W = Q W (lap v) + ∑ i, S k (D i (lap v)) W := rfl
    have f : S (k + 1 + 2) v V = Q V v + ∑ i, S (k + 2) (D i v) V := rfl
    have g0 : 0 ≤ ∑ i, S k (D i (lap v)) W := Finset.sum_nonneg fun i _ => S_nonneg _ _ _
    have := Q_nonneg W (lap v)
    have := Q_nonneg W v
    have g : A * (∑ i, S k (D i (lap v)) W + ∑ i, Q V₁ (D i v)) ≤
        A * (∑ i, S k (D i (lap v)) W + B * (Q W (lap v) + Q W v)) := by gcongr
    have : 0 ≤ A * Q W (lap v) := by positivity
    have : 0 ≤ A * Q W v := by positivity
    have : 0 ≤ A * B * ∑ i, S k (D i (lap v)) W := by positivity
    rw [e, f]
    nlinarith

end
end Arche.Lessons.Multipliers.InteriorSmooth
