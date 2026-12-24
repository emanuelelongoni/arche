import Arche.Lessons.Sparse.RandomLength
import Arche.Lessons.Sparse.RandomNet
import Arche.Lessons.Sparse.RestrictedIsometry
import Mathlib.Data.Nat.Choose.Bounds

/-! `ana.sparse.random.proof`, Steps 3 to 5: a Gaussian matrix almost keeps the length of all
sparse vectors, and so it recovers them. -/

namespace Arche.Lessons.Sparse.Random

open Matrix WithLp MeasureTheory ProbabilityTheory Module
open Shared (supp IsSparse l1 KeepsLength IsIsometryConstant mem_supp)
open RandomLength (law scaled one_vector sq_eq_norm)
open scoped ENNReal

noncomputable section

variable {m n s : ℕ}

/-! ### Step 3: one support -/

/-- The space `E` of the vectors that are zero outside `S`: the vector in `ℝⁿ` with the given
entries on `S`. -/
def ext (S : Finset (Fin n)) : EuclideanSpace ℝ S →ₗ[ℝ] (Fin n → ℝ) where
  toFun v i := if h : i ∈ S then v ⟨i, h⟩ else 0
  map_add' v w := by funext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' c v := by funext i; by_cases h : i ∈ S <;> simp [h]

/-- The inclusion of `E` keeps the length. -/
lemma sq_ext (S : Finset (Fin n)) (v : EuclideanSpace ℝ S) : Shared.sq (ext S v) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Shared.sq, ← Finset.sum_subset (Finset.subset_univ S)
    fun i _ hi => by simp [ext, hi], ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => by simp [ext]

/-- Every vector with support in `S` lies in `E`. -/
lemma ext_restrict {S : Finset (Fin n)} {u : Fin n → ℝ} (hu : supp u ⊆ S) :
    ext S (toLp 2 fun i => u i) = u := by
  funext i
  by_cases h : i ∈ S
  · simp [ext, h]
  · have : u i = 0 := by
      by_contra h0
      exact h (hu (mem_supp.mpr h0))
    simp [ext, h, this]

/-- The matrix as a map on `E`. -/
def onE (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) :
    EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ ext S

lemma norm_onE (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) (v : EuclideanSpace ℝ S) :
    ‖onE A S v‖ ^ 2 = Shared.sq (A *ᵥ ext S v) := (sq_eq_norm _).symm

/-- `A` distorts the length of some vector with support in `S` by more than the factor `1 ± δ`. -/
def Distorts (A : Matrix (Fin m) (Fin n) ℝ) (S : Finset (Fin n)) (δ : ℝ) : Prop :=
  ∃ u, supp u ⊆ S ∧ δ * Shared.sq u < |Shared.sq (A *ᵥ u) - Shared.sq u|

/-- If every vector of the net is distorted by less than `δ/2`, no vector in `E` is distorted by
more than `δ`. -/
lemma net_meets {A : Matrix (Fin m) (Fin n) ℝ} {S : Finset (Fin n)} {δ : ℝ}
    {N : Finset (EuclideanSpace ℝ S)} (hN : ∀ x ∈ N, ‖x‖ = 1)
    (near : ∀ u : EuclideanSpace ℝ S, ‖u‖ = 1 → ∃ x ∈ N, ‖u - x‖ ≤ 1 / 4)
    (h : Distorts A S δ) : ∃ x ∈ N, δ / 2 ≤ |Shared.sq (A *ᵥ ext S x) - 1| := by
  obtain ⟨u, hu, hd⟩ := h
  by_contra! hc
  let v : EuclideanSpace ℝ S := toLp 2 fun i => u i
  have ev : ext S v = u := ext_restrict hu
  have e1 : Shared.sq u = ‖v‖ ^ 2 := by rw [← sq_ext, ev]
  have e2 : Shared.sq (A *ᵥ u) = ‖onE A S v‖ ^ 2 := by rw [norm_onE, ev]
  rw [e1, e2] at hd
  have hv : ‖v‖ ≠ 0 := by
    intro h0
    rw [norm_eq_zero.mp h0] at hd
    simp at hd
  have pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) hv.symm
  have unit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]
  have key := RandomNet.net_decides (onE A S) hN near (c := δ / 2)
    (fun x hx => by rw [norm_onE]; exact (hc x hx).le) unit
  rw [map_smul, norm_smul, norm_inv, norm_norm, mul_pow, inv_pow] at key
  have e3 : ‖onE A S v‖ ^ 2 - ‖v‖ ^ 2 =
      ‖v‖ ^ 2 * ((‖v‖ ^ 2)⁻¹ * ‖onE A S v‖ ^ 2 - 1) := by field_simp
  rw [e3, abs_mul, abs_of_pos (by positivity : 0 < ‖v‖ ^ 2)] at hd
  have p2 : 0 < ‖v‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key p2.le]

/-- Step 3. -/
theorem one_support (hm : 0 < m) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (S : Finset (Fin n)) :
    law m n {G | Distorts (scaled G) S δ} ≤
      ENNReal.ofReal (2 * 9 ^ S.card * Real.exp (-(m * δ ^ 2 / 48))) := by
  obtain ⟨N, hN, card, near⟩ :=
    RandomNet.exists_net (EuclideanSpace ℝ S) (by norm_num : (0 : ℝ) < 1 / 4)
  have card' : (N.card : ℝ) ≤ 9 ^ S.card := by
    rw [finrank_euclideanSpace, Fintype.card_coe] at card
    norm_num at card
    exact card
  have sub : {G : Fin m → Fin n → ℝ | Distorts (scaled G) S δ} ⊆
      ⋃ x ∈ N, {G | δ / 2 ≤ |Shared.sq (scaled G *ᵥ ext S x) - 1|} := by
    intro G hG
    obtain ⟨x, hx, h⟩ := net_meets hN near hG
    exact Set.mem_iUnion₂.mpr ⟨x, hx, h⟩
  calc _ ≤ ∑ x ∈ N, law m n {G | δ / 2 ≤ |Shared.sq (scaled G *ᵥ ext S x) - 1|} :=
        (measure_mono sub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _x ∈ N, ENNReal.ofReal (2 * Real.exp (-(m * δ ^ 2 / 48))) :=
        Finset.sum_le_sum fun x hx =>
          one_vector hm h0 h1 (by rw [sq_ext, hN x hx, one_pow])
    _ = ENNReal.ofReal (N.card * (2 * Real.exp (-(m * δ ^ 2 / 48)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_right card'
          (by positivity : 0 ≤ 2 * Real.exp (-(m * δ ^ 2 / 48)))
        linarith

/-! ### Step 4: all supports -/

/-- The number of supports: `n.choose s ≤ n ^ s / s! ≤ (e n / s) ^ s`. -/
lemma choose_le (hs : 1 ≤ s) : (n.choose s : ℝ) ≤ (Real.exp 1 * n / s) ^ s := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : (s : ℝ) ^ s / s.factorial ≤ Real.exp 1 ^ s := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ s0.le s
  have f0 : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  calc (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
    _ = (n : ℝ) ^ s / s ^ s * ((s : ℝ) ^ s / s.factorial) := by field_simp
    _ ≤ (n : ℝ) ^ s / s ^ s * Real.exp 1 ^ s := by gcongr
    _ = _ := by rw [div_pow, mul_pow]; ring

/-- The assumption on `m` makes the small probability win. -/
lemma number_wins (hs : 1 ≤ s) (hn : s ≤ n) {δ η : ℝ} (h0 : 0 < δ) (hη : 0 < η)
    (hm : 48 / δ ^ 2 * (s * Real.log (9 * Real.exp 1 * n / s) + Real.log (2 / η)) ≤ m) :
    (n.choose s : ℝ) * (2 * 9 ^ s * Real.exp (-(m * δ ^ 2 / 48))) ≤ η := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have n0 : (0 : ℝ) < n := by exact_mod_cast hs.trans hn
  have q0 : 0 < 9 * Real.exp 1 * n / s := by positivity
  have h1 : s * Real.log (9 * Real.exp 1 * n / s) + Real.log (2 / η) ≤ m * δ ^ 2 / 48 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hm
    linarith
  have h2 : Real.exp (-(m * δ ^ 2 / 48)) ≤ ((9 * Real.exp 1 * n / s) ^ s * (2 / η))⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    refine le_trans (le_of_eq ?_) (Real.exp_le_exp.mpr h1)
    rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log q0, Real.exp_log (by positivity)]
  calc _ ≤ (Real.exp 1 * n / s) ^ s *
        (2 * 9 ^ s * ((9 * Real.exp 1 * n / s) ^ s * (2 / η))⁻¹) := by
        gcongr
        exact choose_le hs
    _ = η := by
        rw [show 9 * Real.exp 1 * n / s = 9 * (Real.exp 1 * n / s) by ring, mul_pow]
        have : (Real.exp 1 * n / s) ^ s ≠ 0 := by positivity
        field_simp

/-- If no set of `s` indices carries a vector that is distorted too much, then `δ_s(A) ≤ δ`. -/
lemma keeps_of_supports {A : Matrix (Fin m) (Fin n) ℝ} (hn : s ≤ n) {δ : ℝ} (h0 : 0 < δ)
    (h : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ¬ Distorts A S δ) :
    KeepsLength A s δ := by
  refine ⟨h0.le, fun x hx => ?_⟩
  obtain ⟨S, hS, -, card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (supp x))
    hx (by simpa using hn)
  have h1 : ¬ δ * Shared.sq x < |Shared.sq (A *ᵥ x) - Shared.sq x| := fun hd =>
    h S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card⟩) ⟨x, hS, hd⟩
  have h2 := abs_le.mp (not_lt.mp h1)
  constructor <;> linarith [h2.1, h2.2]

/-- Step 4, for the outer measure of the bad event. -/
theorem all_supports (hs : 1 ≤ s) (hn : s ≤ n) {δ η : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hη : 0 < η)
    (hη1 : η < 1)
    (hm : 48 / δ ^ 2 * (s * Real.log (9 * Real.exp 1 * n / s) + Real.log (2 / η)) ≤ m) :
    law m n {G | ¬ ∃ d, IsIsometryConstant (scaled G) s d ∧ d ≤ δ} ≤ ENNReal.ofReal η := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have m0 : 0 < m := by
    have a1 : 0 < Real.log (2 / η) := Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)
    have a2 : 0 ≤ Real.log (9 * Real.exp 1 * n / s) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ s0]
      have : (s : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
    exact_mod_cast this
  have sub : {G : Fin m → Fin n → ℝ | ¬ ∃ d, IsIsometryConstant (scaled G) s d ∧ d ≤ δ} ⊆
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, {G | Distorts (scaled G) S δ} := by
    intro G hG
    by_contra hc
    simp only [Set.mem_iUnion, not_exists] at hc
    obtain ⟨d, hd⟩ := RestrictedIsometry.constant_exists (scaled G) s
    exact hG ⟨d, hd, hd.2 (keeps_of_supports hn h0 fun S hS => hc S hS)⟩
  calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          law m n {G | Distorts (scaled G) S δ} :=
        (measure_mono sub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ENNReal.ofReal (2 * 9 ^ s * Real.exp (-(m * δ ^ 2 / 48))) :=
        Finset.sum_le_sum fun S hS => by
          have := one_support (m := m) m0 h0 h1 S
          rwa [(Finset.mem_powersetCard.mp hS).2] at this
    _ = ENNReal.ofReal (n.choose s * (2 * 9 ^ s * Real.exp (-(m * δ ^ 2 / 48)))) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (number_wins hs hn h0 hη hm)

/-- A bound for the outer measure of the complement gives a lower bound for the event. -/
lemma lower {P : (Fin m → Fin n → ℝ) → Prop} {η : ℝ}
    (h : law m n {G | ¬ P G} ≤ ENNReal.ofReal η) : 1 - ENNReal.ofReal η ≤ law m n {G | P G} := by
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = law m n Set.univ := measure_univ.symm
    _ ≤ law m n ({G | P G} ∪ {G | ¬ P G}) := measure_mono fun G _ => em (P G)
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl h)

/-- `A` recovers all `s`-sparse vectors at once. -/
def RecoversAll (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) : Prop :=
  ∀ x, IsSparse s x → ∀ z, z ≠ x → A *ᵥ z = A *ᵥ x → l1 x < l1 z

/-- `ana.sparse.random.proof`. The entries of `G` are independent standard Gaussian variables, and
`A = G / √m`. (a) If `m ≥ 48/δ² (s ln(9en/s) + ln(2/η))`, then `δ_s(A) ≤ δ` with a probability of at
least `1 - η`. (b) If `2s ≤ n` and `m ≥ 300 (2s ln(9en/(2s)) + ln(2/η))`, then with a probability of
at least `1 - η` the matrix `A` recovers all `s`-sparse vectors. In both parts the complement of the
event has an outer measure of at most `η`. -/
theorem random (hs : 1 ≤ s) (hn : s ≤ n) {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      48 / δ ^ 2 * (s * Real.log (9 * Real.exp 1 * n / s) + Real.log (2 / η)) ≤ m →
      law m n {G | ¬ ∃ d, IsIsometryConstant (scaled G) s d ∧ d ≤ δ} ≤ ENNReal.ofReal η ∧
      1 - ENNReal.ofReal η ≤ law m n {G | ∃ d, IsIsometryConstant (scaled G) s d ∧ d ≤ δ}) ∧
    (2 * s ≤ n →
      300 * (2 * s * Real.log (9 * Real.exp 1 * n / (2 * s)) + Real.log (2 / η)) ≤ m →
      law m n {G | ¬ RecoversAll (scaled G) s} ≤ ENNReal.ofReal η ∧
      1 - ENNReal.ofReal η ≤ law m n {G | RecoversAll (scaled G) s}) := by
  refine ⟨fun δ h0 h1 hm => ?_, fun h2 hm => ?_⟩
  · have h := all_supports hs hn h0 h1 hη hη1 hm
    exact ⟨h, lower h⟩
  · -- Step 5: use (a) with `2s` and `δ = 2/5`
    have h := all_supports (m := m) (s := 2 * s) (by omega) h2 (δ := 2 / 5) (by norm_num)
      (by norm_num) hη hη1 (by
        push_cast
        norm_num at hm ⊢
        exact hm)
    have small : (2 / 5 : ℝ) < √2 - 1 := by
      have : (7 / 5 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    have h' : law m n {G | ¬ RecoversAll (scaled G) s} ≤ ENNReal.ofReal η := by
      refine (measure_mono fun G hG => ?_).trans h
      rintro ⟨d, hd, hle⟩
      exact hG ((RestrictedIsometry.restrictedIsometry (scaled G)).2 s hs d hd
        (hle.trans_lt small))
    exact ⟨h', lower h'⟩

end

end Arche.Lessons.Sparse.Random
