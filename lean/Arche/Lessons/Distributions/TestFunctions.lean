import Arche.Lessons.Distributions.Partial
import Mathlib.Data.Pi.Interval
open Set Filter TopologicalSpace
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial
namespace Arche.Lessons.Distributions.TestFunctions

/-!
# Test functions

The space `𝒟(U)` of `ana.distributions.distribution` with the norms `‖φ‖_N`, the derivatives of test
functions and their products with functions that are smooth on `U`.
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E]

/-! ### The norms -/

/-- `‖f‖_N = max_{|α| ≤ N} sup_x |∂^α f(x)|`. -/
noncomputable def cnorm (N : ℕ) (f : E → ℂ) : ℝ :=
  ⨆ α : {α : Fin n → ℕ // order α ≤ N}, ⨆ x, ‖D α.1 f x‖

instance (N : ℕ) : Finite {α : Fin n → ℕ // order α ≤ N} :=
  Set.Finite.to_subtype (s := {α | order α ≤ N}) <|
    (Set.finite_Iic (fun _ : Fin n => N)).subset fun α hα => mem_Iic.2 fun i =>
      (Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hα

instance (N : ℕ) : Nonempty {α : Fin n → ℕ // order α ≤ N} := ⟨⟨0, by simp⟩⟩

lemma cnorm_le {N : ℕ} {f : E → ℂ} {C : ℝ}
    (h : ∀ α : Fin n → ℕ, order α ≤ N → ∀ x, ‖D α f x‖ ≤ C) : cnorm N f ≤ C :=
  ciSup_le fun α => ciSup_le fun x => h α.1 α.2 x

lemma cnorm_nonneg (N : ℕ) (f : E → ℂ) : 0 ≤ cnorm N f :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

lemma bounded {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : List (Fin n)) :
    BddAbove (range fun x => ‖W w f x‖) := by
  obtain ⟨C, hC⟩ := (hc.of_isClosed_subset (isClosed_tsupport _)
    (W_support f w)).exists_bound_of_continuousOn (W_smooth hf w).continuous.continuousOn
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ tsupport (W w f)
  · exact (hC x hx).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-! ### Test functions -/

/-- The space `𝒟(U)` of the smooth functions with compact support in `U`. A function on `U` that is
`0` outside of a compact subset of `U` is extended by `0`; see `mem_test`. -/
def testSpace (U : Opens E) : Submodule ℂ (E → ℂ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
  zero_mem' := ⟨contDiff_const, .zero, by simp [tsupport]⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.1.add hb.2.1,
    (tsupport_add _ _).trans (union_subset ha.2.2 hb.2.2)⟩
  smul_mem' := fun c _ ha => ⟨contDiff_const.smul ha.1, ha.2.1.mono' fun x hx =>
      subset_tsupport _ fun h => hx (by simp [h]),
    (closure_mono (Function.support_const_smul_subset c _)).trans ha.2.2⟩

/-- The type of the test functions on `U`. -/
abbrev Test (U : Opens E) : Type _ := testSpace U

variable {U : Opens E}

instance : CoeFun (Test U) (fun _ => E → ℂ) := ⟨Subtype.val⟩

lemma Test.smooth (φ : Test U) : ContDiff ℝ ∞ φ := φ.2.1
lemma Test.compact (φ : Test U) : HasCompactSupport φ := φ.2.2.1
lemma Test.support (φ : Test U) : tsupport φ ⊆ U := φ.2.2.2
@[ext] lemma Test.ext {φ ψ : Test U} (h : ∀ x, φ x = ψ x) : φ = ψ := Subtype.ext (funext h)
@[simp] lemma Test.add_apply (φ ψ : Test U) (x) : (φ + ψ) x = φ x + ψ x := rfl
@[simp] lemma Test.sub_apply (φ ψ : Test U) (x) : (φ - ψ) x = φ x - ψ x := rfl
@[simp] lemma Test.smul_apply (c : ℂ) (φ : Test U) (x) : (c • φ) x = c * φ x := rfl
@[simp] lemma Test.zero_apply (x) : (0 : Test U) x = 0 := rfl
lemma Test.sum_apply {ι : Type*} (s : Finset ι) (φ : ι → Test U) (x) :
    (∑ i ∈ s, φ i) x = ∑ i ∈ s, φ i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp only [Finset.sum_cons, Test.add_apply, ih]

omit [NormedSpace ℝ E] [Coord n E] in
lemma tsupport_sub {K : Set E} (hK : IsCompact K) {f : E → ℂ} (h : ∀ x ∉ K, f x = 0) :
    tsupport f ⊆ K :=
  closure_minimal (fun x hx => by by_contra H; exact hx (h x H)) hK.isClosed

/-- Test functions in the words of the atom: smooth on `U` and `0` outside of a compact subset of
`U`. -/
lemma mem_test {f : E → ℂ} : f ∈ testSpace U ↔
    ContDiffOn ℝ ∞ f U ∧ ∃ K, IsCompact K ∧ K ⊆ (U : Set E) ∧ ∀ x ∉ K, f x = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.contDiffOn, _, h2, h3, fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  · rintro ⟨h1, K, hK, hU, h⟩
    have hs := tsupport_sub hK h
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans hU⟩
    by_cases hx : x ∈ K
    · exact h1.contDiffAt (U.isOpen.mem_nhds (hU hx))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((hK.isClosed.isOpen_compl.mem_nhds hx) |> eventually_of_mem <| fun y hy => h y hy)

/-- A smooth function on `U` that is `0` outside of the compact set `K ⊆ U`, as a test function. -/
def mkTest (f : E → ℂ) (hf : ContDiffOn ℝ ∞ f U) (K : Set E) (hK : IsCompact K)
    (hU : K ⊆ (U : Set E)) (h : ∀ x ∉ K, f x = 0) : Test U := ⟨f, mem_test.2 ⟨hf, K, hK, hU, h⟩⟩

@[simp] lemma mkTest_apply (f : E → ℂ) (hf : ContDiffOn ℝ ∞ f U) (K hK hU h) (x) :
    mkTest f hf K hK hU h x = f x := rfl

lemma Test.zero_off (φ : Test U) : ∀ x ∉ (U : Set E), φ x = 0 := fun _ hx =>
  image_eq_zero_of_notMem_tsupport fun h => hx (φ.support h)

lemma W_le (φ : Test U) {N : ℕ} {w : List (Fin n)} (hw : w.length ≤ N) (x : E) :
    ‖W w φ x‖ ≤ cnorm N φ := by
  have h1 : W w φ x = D (fun i => w.count i) φ x :=
    (D_eq_W isOpen_univ φ.smooth.contDiffOn (fun _ => rfl) (mem_univ x)).symm
  rw [h1]
  exact (le_ciSup (bounded φ.smooth φ.compact _) x).trans
    (le_ciSup (f := fun α : {α : Fin n → ℕ // order α ≤ N} => ⨆ x, ‖D α.1 φ x‖)
      (Set.finite_range _).bddAbove ⟨fun i => w.count i, by rwa [order, sum_count]⟩)

lemma D_le (φ : Test U) {N : ℕ} {α : Fin n → ℕ} (h : order α ≤ N) (x : E) :
    ‖D α φ x‖ ≤ cnorm N φ := W_le φ (by rwa [length_word]) x

lemma apply_le (φ : Test U) (N : ℕ) (x : E) : ‖φ x‖ ≤ cnorm N φ :=
  W_le φ (w := []) (Nat.zero_le _) x

lemma cnorm_mono (φ : Test U) {M N : ℕ} (h : M ≤ N) : cnorm M φ ≤ cnorm N φ :=
  cnorm_le fun _ hα x => D_le φ (hα.trans h) x

lemma cnorm_add (φ ψ : Test U) (N : ℕ) : cnorm N (φ + ψ : Test U) ≤ cnorm N φ + cnorm N ψ :=
  cnorm_le fun α hα x => by
    have : D α (φ + ψ : Test U) = D α φ + D α ψ := W_add' φ.smooth ψ.smooth _
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (D_le φ hα x) (D_le ψ hα x))

lemma cnorm_smul_le (c : ℂ) (φ : Test U) (N : ℕ) : cnorm N (c • φ : Test U) ≤ ‖c‖ * cnorm N φ :=
  cnorm_le fun α hα x => by
    have : D α (c • φ : Test U) = c • D α φ := W_const_smul c _ _
    rw [this, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (D_le φ hα x) (norm_nonneg _)

lemma cnorm_smul (c : ℂ) (φ : Test U) (N : ℕ) : cnorm N (c • φ : Test U) = ‖c‖ * cnorm N φ := by
  refine le_antisymm (cnorm_smul_le c φ N) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using cnorm_nonneg N _
  have := cnorm_smul_le c⁻¹ (c • φ) N
  rw [inv_smul_smul₀ hc, norm_inv] at this
  rwa [← div_eq_inv_mul, le_div_iff₀' (norm_pos_iff.2 hc)] at this

@[simp] lemma cnorm_zero (N : ℕ) : cnorm N (0 : Test U) = 0 := by
  simpa using cnorm_smul 0 (0 : Test U) N

lemma cnorm_neg (φ : Test U) (N : ℕ) : cnorm N (-φ : Test U) = cnorm N φ := by
  rw [← neg_one_smul ℂ φ, cnorm_smul]; simp

lemma W_sub (φ ψ : Test U) (w : List (Fin n)) (x : E) :
    W w (φ - ψ : Test U) x = W w φ x - W w ψ x := by
  have e : (φ - ψ : Test U) = φ + (-1 : ℂ) • ψ := by
    ext x; simp [sub_eq_add_neg]
  have : W w (φ - ψ : Test U) = W w φ + (-1 : ℂ) • W w ψ := by
    rw [e, ← W_const_smul]; exact W_add' φ.smooth ((-1 : ℂ) • ψ).smooth w
  rw [this]; simp [sub_eq_add_neg]

/-- The derivative `∂_i` of test functions. -/
noncomputable def dT (i : Fin n) : Test U →ₗ[ℂ] Test U where
  toFun φ := ⟨pd i φ, pd_smooth φ.smooth i,
    φ.compact.of_isClosed_subset (isClosed_tsupport _) (pd_support _ i),
    (pd_support _ i).trans φ.support⟩
  map_add' φ ψ := Subtype.ext (pd_add' φ.smooth ψ.smooth i)
  map_smul' c _ := Subtype.ext (pd_const_smul c _ i)

@[simp] lemma dT_coe (i : Fin n) (φ : Test U) : (dT i φ : E → ℂ) = pd i φ := rfl

lemma dT_zero {K : Set E} (hK : IsCompact K) {φ : Test U} (h : ∀ x ∉ K, φ x = 0) (i : Fin n) :
    ∀ x ∉ K, dT i φ x = 0 := fun _ hx =>
  image_eq_zero_of_notMem_tsupport fun H => hx (tsupport_sub hK h (pd_support _ i H))

/-- `‖∂_i φ‖_N ≤ ‖φ‖_{N+1}`. -/
lemma cnorm_dT (i : Fin n) (φ : Test U) (N : ℕ) : cnorm N (dT i φ) ≤ cnorm (N + 1) φ :=
  cnorm_le fun α hα x => by
    rw [dT_coe, ← D_succ' φ.smooth]
    exact D_le φ (by rw [order_add_single]; omega) x

/-- The product of a test function with a function that is smooth on `U`. -/
noncomputable def mT (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) : Test U →ₗ[ℂ] Test U where
  toFun φ := mkTest (a * φ) (mul_smoothOn ha φ.smooth.contDiffOn) (tsupport φ) φ.compact φ.support
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  map_add' φ ψ := Test.ext fun x => mul_add (a x) (φ x) (ψ x)
  map_smul' c φ := Test.ext fun x => mul_left_comm (a x) c (φ x)

@[simp] lemma mT_apply (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) (φ : Test U) (x) :
    mT a ha φ x = a x * φ x := rfl

lemma mT_zero {K : Set E} {φ : Test U} (h : ∀ x ∉ K, φ x = 0) (a ha) :
    ∀ x ∉ K, mT a ha φ x = 0 := fun x hx => by simp [h x hx]

/-- `‖aφ‖_N ≤ C ‖φ‖_N` on `𝒟_K`, where `C` depends on `a`, `K` and `N`. -/
lemma cnorm_mT (a : E → ℂ) (ha : ContDiffOn ℝ ∞ a U) {K : Set E} (hK : IsCompact K)
    (hU : K ⊆ (U : Set E)) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ φ : Test U, (∀ x ∉ K, φ x = 0) → cnorm N (mT a ha φ) ≤ C * cnorm N φ := by
  choose B hB using fun α : {α : Fin n → ℕ // order α ≤ N} =>
    hK.exists_bound_of_continuousOn ((W_smoothOn U.isOpen ha (word α.1)).continuousOn.mono hU)
  obtain ⟨B₀, hB₀⟩ := (Set.finite_range B).bddAbove
  refine ⟨2 ^ N * max B₀ 0, by positivity, fun φ hφ => cnorm_le fun α hα x => ?_⟩
  by_cases hx : x ∈ K
  · have := mul_bound U.isOpen (hU hx) one_pos N φ a φ.smooth.contDiffOn ha (cnorm N φ) (max B₀ 0) 0
      (fun β hβ => by simpa using D_le φ hβ x)
      (fun γ hγ => by simpa [D] using Or.inl ((hB ⟨γ, hγ⟩ x hx).trans (hB₀ ⟨⟨γ, hγ⟩, rfl⟩))) α hα
    have e : (mT a ha φ : E → ℂ) = φ * a := by ext y; simp [mul_comm]
    rw [e]
    refine this.trans ?_
    have h2 : (2 : ℝ) ^ order α ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hα
    rw [one_zpow, mul_one]
    calc _ = 2 ^ order α * (cnorm N φ * max B₀ 0) := by ring
      _ ≤ 2 ^ N * (cnorm N φ * max B₀ 0) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (cnorm_nonneg _ _) (le_max_right _ _))
      _ = _ := by ring
  · have : D α (mT a ha φ) x = 0 := image_eq_zero_of_notMem_tsupport fun H =>
      hx (tsupport_sub hK (mT_zero hφ a ha) (W_support _ _ H))
    rw [this, norm_zero]
    exact mul_nonneg (by positivity) (cnorm_nonneg _ _)

end Arche.Lessons.Distributions.TestFunctions
