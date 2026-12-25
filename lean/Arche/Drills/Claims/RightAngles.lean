import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Sym.Card
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/nearest.yaml` assert or presuppose. -/

namespace Arche.Drills.Claims.RightAngles

open Finset

/-! ### Which lengths come from a product? -/

section Lengths

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A length on a real vector space, with the four properties that the assignment lists. -/
structure IsLength (N : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ N v
  eq_zero : ∀ v, N v = 0 → v = 0
  smul : ∀ (c : ℝ) v, N (c • v) = |c| * N v
  add_le : ∀ v w, N (v + w) ≤ N v + N w

/-- An inner product on a real vector space: bilinear, symmetric, and positive on every vector that is not
zero. -/
structure IsProduct (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  symm : ∀ v w, B v w = B w v
  pos : ∀ v, v ≠ 0 → 0 < B v v

/-- The length `N` comes from an inner product: there is one with `N v ^ 2 = ⟨v, v⟩` for all `v`. -/
def ComesFromProduct (N : V → ℝ) : Prop :=
  ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, IsProduct B ∧ ∀ v, N v ^ 2 = B v v

/-- The equation of the parallelogram, for all pairs of vectors. -/
def Parallelogram (N : V → ℝ) : Prop :=
  ∀ v w, N (v + w) ^ 2 + N (v - w) ^ 2 = 2 * N v ^ 2 + 2 * N w ^ 2

theorem IsProduct.nonneg {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : IsProduct B) (v : V) : 0 ≤ B v v := by
  by_cases h : v = 0
  · simp [h]
  · exact (hB.pos v h).le

/-- The inequality of Cauchy and Schwarz. -/
theorem IsProduct.sq_le {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : IsProduct B) (v w : V) :
    B v w ^ 2 ≤ B v v * B w w := by
  by_cases h : w = 0
  · simp [h]
  have h1 := hB.pos w h
  have h2 := hB.nonneg (B w w • v - B v w • w)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hB.symm w v] at h2
  have h3 : 0 ≤ B w w * (B v v * B w w - B v w ^ 2) := by linarith
  linarith [nonneg_of_mul_nonneg_right h3 h1]

/-- Assignment `which-lengths-come-from-a-product`: each inner product gives a length, the root of `⟨v, v⟩`. -/
theorem IsProduct.isLength {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : IsProduct B) :
    IsLength fun v => √(B v v) where
  nonneg v := Real.sqrt_nonneg _
  eq_zero v h := by
    by_contra h0
    exact (Real.sqrt_pos.2 (hB.pos v h0)).ne' h
  smul c v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]
  add_le v w := by
    have h1 := Real.sq_sqrt (hB.nonneg v)
    have h2 := Real.sq_sqrt (hB.nonneg w)
    have h3 : B v w ≤ √(B v v) * √(B w w) := by
      rw [← Real.sqrt_mul (hB.nonneg v)]
      exact Real.le_sqrt_of_sq_le (hB.sq_le v w)
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [map_add, LinearMap.add_apply, hB.symm w v]
    nlinarith

/-- Assignment `which-lengths-come-from-a-product`, part 1. If there is a product behind a length, then it is
`(‖v + w‖² - ‖v - w‖²) / 4`. So there is at most one. -/
theorem polarisation {N : V → ℝ} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : IsProduct B) (h : ∀ v, N v ^ 2 = B v v)
    (v w : V) : B v w = (N (v + w) ^ 2 - N (v - w) ^ 2) / 4 := by
  simp only [h, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB.symm w v]
  ring

/-- Assignment `which-lengths-come-from-a-product`, part 2. A length that comes from a product satisfies the
equation of the parallelogram. -/
theorem ComesFromProduct.parallelogram {N : V → ℝ} (h : ComesFromProduct N) : Parallelogram N := by
  obtain ⟨B, -, h⟩ := h
  intro v w
  simp only [h, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

omit [Module ℝ V] in
/-- Assignment `which-lengths-come-from-a-product`, part 3. The equation of the parallelogram alone gives that the
formula of part 1 is additive in the first place. The inequality `‖v + w‖ ≤ ‖v‖ + ‖w‖` is not used, only the
equation and `‖-v‖ = ‖v‖`. -/
theorem additive_of_parallelogram {N : V → ℝ} (hn : ∀ v, N (-v) = N v) (h : Parallelogram N) (v v' w : V) :
    (N (v + v' + w) ^ 2 - N (v + v' - w) ^ 2) / 4 =
      (N (v + w) ^ 2 - N (v - w) ^ 2) / 4 + (N (v' + w) ^ 2 - N (v' - w) ^ 2) / 4 := by
  have h1 := h (v + w) v'
  have h2 := h (v - w) v'
  have h3 := h (v' + w) v
  have h4 := h (v' - w) v
  have e1 : v + w + v' = v + v' + w := by abel
  have e2 : v - w + v' = v + v' - w := by abel
  have e3 : v' + w + v = v + v' + w := by abel
  have e4 : v' - w + v = v + v' - w := by abel
  have e5 : N (v' + w - v) = N (v - w - v') := by rw [← hn]; congr 1; abel
  have e6 : N (v' - w - v) = N (v + w - v') := by rw [← hn]; congr 1; abel
  rw [e1] at h1
  rw [e2] at h2
  rw [e3, e5] at h3
  rw [e4, e6] at h4
  linarith

/-- Assignment `which-lengths-come-from-a-product`, parts 3 and 4, the theorem of Jordan and von Neumann for real
spaces of any dimension. A length comes from an inner product exactly if it satisfies the equation of the
parallelogram for all pairs of vectors. -/
theorem jordan_von_neumann {N : V → ℝ} (hN : IsLength N) : ComesFromProduct N ↔ Parallelogram N := by
  refine ⟨ComesFromProduct.parallelogram, fun h => ?_⟩
  let _ : Norm V := ⟨N⟩
  have core : NormedSpace.Core ℝ V :=
    { norm_nonneg := hN.nonneg
      norm_smul := fun c v => hN.smul c v
      norm_triangle := hN.add_le
      norm_eq_zero_iff := fun v => ⟨hN.eq_zero v, fun hv => by
        have := hN.smul 0 v
        rw [zero_smul, abs_zero, zero_mul] at this
        rw [hv]; exact this⟩ }
  let _ : NormedAddCommGroup V := NormedAddCommGroup.ofCore core
  let _ : NormedSpace ℝ V := NormedSpace.ofCore core
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofNorm ℝ fun x y => by
    have : N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * N x ^ 2 + 2 * N y ^ 2 := h x y
    change N (x + y) * N (x + y) + N (x - y) * N (x - y) = 2 * (N x * N x + N y * N y)
    linarith
  refine ⟨innerₗ V, ⟨fun v w => real_inner_comm w v, fun v hv => ?_⟩, fun v => ?_⟩
  · exact real_inner_self_pos.2 hv
  · exact (real_inner_self_eq_norm_sq v).symm

/-- Assignment `which-lengths-come-from-a-product`, parts 1, 3 and 4 together. If the equation of the parallelogram
holds, then the formula of part 1 is itself an inner product, and the length comes from it. -/
theorem product_of_parallelogram {N : V → ℝ} (hN : IsLength N) (h : Parallelogram N) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, IsProduct B ∧ (∀ v, N v ^ 2 = B v v) ∧
      ∀ v w, B v w = (N (v + w) ^ 2 - N (v - w) ^ 2) / 4 := by
  obtain ⟨B, hB, hv⟩ := (jordan_von_neumann hN).2 h
  exact ⟨B, hB, hv, polarisation hB hv⟩

/-- Assignment `which-lengths-come-from-a-product`, part 5. The answer is yes: if on each plane (each subspace of
dimension two) the length comes from a product, then it does so on the whole space. The space may have any
dimension; if it has no planes, then its length always comes from a product. -/
theorem planes_are_enough {N : V → ℝ} (hN : IsLength N) :
    ComesFromProduct N ↔
      ∀ P : Submodule ℝ V, Module.finrank ℝ P = 2 → ComesFromProduct fun v : P => N v := by
  constructor
  · rintro ⟨B, hB, h⟩ P -
    refine ⟨(B.domRestrict₁₂ P P), ⟨fun v w => hB.symm v w, fun v hv => hB.pos v ?_⟩, fun v => h v⟩
    simpa using hv
  · refine fun h => (jordan_von_neumann hN).2 fun v w => ?_
    by_cases hi : LinearIndependent ℝ ![v, w]
    · have hP : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v, w])) = 2 := by
        simpa using finrank_span_eq_card hi
      have := (h _ hP).parallelogram ⟨v, Submodule.subset_span ⟨0, rfl⟩⟩ ⟨w, Submodule.subset_span ⟨1, rfl⟩⟩
      simpa using this
    · rw [LinearIndependent.pair_iff] at hi
      push Not at hi
      obtain ⟨s, t, hst, h0⟩ := hi
      have key : ∀ (u : V) (a b : ℝ), N (a • u + b • u) ^ 2 + N (a • u - b • u) ^ 2 =
          2 * N (a • u) ^ 2 + 2 * N (b • u) ^ 2 := by
        intro u a b
        rw [← add_smul, ← sub_smul]
        simp only [hN.smul, mul_pow, sq_abs]
        ring
      by_cases hs : s = 0
      · have hw : w = 0 := by
          simpa [hs, h0 hs] using hst
        have := key v 1 0
        simpa [hw] using this
      · have hv : v = (-(t / s)) • w := by
          have : s • v = -(t • w) := eq_neg_of_add_eq_zero_left hst
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, inv_smul_smul₀ hs]
        have := key w (-(t / s)) 1
        rw [one_smul, ← hv] at this
        exact this

/-- Assignment `which-lengths-come-from-a-product`, part 2 and its note. `|x| + |y|` is a length on the plane. For
the vectors `(1, 0)` and `(0, 1)` the two numbers of part 2 are `8` and `4`, so no product is behind it. -/
theorem sum_length : IsLength (fun p : ℝ × ℝ => |p.1| + |p.2|) ∧
    (let N := fun p : ℝ × ℝ => |p.1| + |p.2|;
      N ((1, 0) + (0, 1)) ^ 2 + N ((1, 0) - (0, 1)) ^ 2 = 8 ∧ 2 * N (1, 0) ^ 2 + 2 * N (0, 1) ^ 2 = 4) ∧
    ¬ComesFromProduct (fun p : ℝ × ℝ => |p.1| + |p.2|) := by
  refine ⟨⟨fun v => by positivity, fun v h => ?_, fun c v => ?_, fun v w => ?_⟩, ?_, fun h => ?_⟩
  · have h1 := abs_nonneg v.1
    have h2 := abs_nonneg v.2
    exact Prod.ext (abs_eq_zero.1 (by linarith)) (abs_eq_zero.1 (by linarith))
  · simp [abs_mul, mul_add]
  · have h1 := abs_add_le v.1 w.1
    have h2 := abs_add_le v.2 w.2
    simp only [Prod.fst_add, Prod.snd_add]
    linarith
  · norm_num
  · have := h.parallelogram (1, 0) (0, 1)
    norm_num at this

/-- Assignment `which-lengths-come-from-a-product`, part 2. `max(|x|, |y|)` is a length on the plane. For the
vectors `(1, 0)` and `(0, 1)` the two numbers of part 2 are `2` and `4`, so no product is behind it. -/
theorem max_length : IsLength (fun p : ℝ × ℝ => max |p.1| |p.2|) ∧
    (let N := fun p : ℝ × ℝ => max |p.1| |p.2|;
      N ((1, 0) + (0, 1)) ^ 2 + N ((1, 0) - (0, 1)) ^ 2 = 2 ∧ 2 * N (1, 0) ^ 2 + 2 * N (0, 1) ^ 2 = 4) ∧
    ¬ComesFromProduct (fun p : ℝ × ℝ => max |p.1| |p.2|) := by
  refine ⟨⟨fun v => by positivity, fun v h => ?_, fun c v => ?_, fun v w => ?_⟩, ?_, fun h => ?_⟩
  · have h1 := le_max_left |v.1| |v.2|
    have h2 := le_max_right |v.1| |v.2|
    rw [h] at h1 h2
    exact Prod.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 h2)
  · simp [abs_mul, mul_max_of_nonneg]
  · exact max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  · norm_num
  · have := h.parallelogram (1, 0) (0, 1)
    norm_num at this

/-- Assignment `which-lengths-come-from-a-product`, part 2 and its note. `√(x² + x y + y²)` is a length on the
plane, and it comes from the inner product `x x' + (x y' + y x') / 2 + y y'`. So the two numbers of part 2 are
always equal for it. -/
theorem mixed_length : ∃ B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ, IsProduct B ∧
    (∀ p q, B p q = p.1 * q.1 + (p.1 * q.2 + p.2 * q.1) / 2 + p.2 * q.2) ∧
    (∀ p : ℝ × ℝ, √(p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) ^ 2 = B p p) ∧
    IsLength (fun p : ℝ × ℝ => √(p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2)) ∧
    Parallelogram (fun p : ℝ × ℝ => √(p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2)) := by
  let B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun p q => p.1 * q.1 + (p.1 * q.2 + p.2 * q.1) / 2 + p.2 * q.2)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
  have hf : ∀ p q, B p q = p.1 * q.1 + (p.1 * q.2 + p.2 * q.1) / 2 + p.2 * q.2 := fun _ _ => rfl
  have hB : IsProduct B := by
    refine ⟨fun p q => by simp only [hf]; ring, fun p hp => ?_⟩
    rw [hf]
    by_cases h2 : p.2 = 0
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
      have := pow_pos (abs_pos.2 h1) 2
      rw [sq_abs] at this
      rw [h2]
      nlinarith
    · have := pow_pos (abs_pos.2 h2) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (p.1 + p.2 / 2)]
  have he : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = B p p := fun p => by rw [hf]; ring
  have hs : ∀ p : ℝ × ℝ, √(p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) ^ 2 = B p p := fun p => by
    rw [he, Real.sq_sqrt (hB.nonneg p)]
  refine ⟨B, hB, hf, hs, ?_, ComesFromProduct.parallelogram ⟨B, hB, hs⟩⟩
  simp only [he]
  exact hB.isLength

end Lengths

/-! ### Lines with equal angles -/

section Lines

open scoped RealInnerProductSpace

variable {ι : Type*} {n : ℕ}

/-- The space `ℝⁿ` with its usual inner product. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The lines `L i` through `0` are different from each other, and any two of them form the same angle. The number
`c` is `|⟨u, v⟩|` for unit vectors on two of the lines, that is, the cosine of the angle (at most a right angle)
between them. -/
def EqualAngles (L : ι → Submodule ℝ (Space n)) (c : ℝ) : Prop :=
  Function.Injective L ∧ (∀ i, Module.finrank ℝ (L i) = 1) ∧
    ∀ i j, i ≠ j → ∀ u ∈ L i, ∀ v ∈ L j, ‖u‖ = 1 → ‖v‖ = 1 → |⟪u, v⟫| = c

/-- Two unit vectors with `|⟨u, v⟩| = 1` span the same line, and otherwise `|⟨u, v⟩| < 1` and the lines differ. So
"the angle is not `0`" says that the lines are different. -/
theorem abs_inner_lt_one_iff {u v : Space n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪u, v⟫| < 1 ↔ Submodule.span ℝ {u} ≠ Submodule.span ℝ {v} := by
  have hle : |⟪u, v⟫| ≤ 1 := by simpa [hu, hv] using abs_real_inner_le_norm u v
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  rw [lt_iff_le_and_ne, and_iff_right hle, not_iff_not]
  constructor
  · intro h
    have h' : |⟪u, v⟫ / (‖u‖ * ‖v‖)| = 1 := by simpa [hu, hv] using h
    obtain ⟨-, r, hr, e⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff u v).1 h'
    rw [e]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr) u).symm
  · intro h
    have : v ∈ Submodule.span ℝ {u} := h ▸ Submodule.mem_span_singleton_self v
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 this
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hv
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hu]
    simpa using hv

/-- Unit vectors `u i` with the same `|⟨u i, u j⟩| = c < 1` for all pairs span different lines that form equal
angles. -/
theorem equalAngles_span {u : ι → Space n} {c : ℝ} (hu : ∀ i, ‖u i‖ = 1) (hc : c < 1)
    (h : ∀ i j, i ≠ j → |⟪u i, u j⟫| = c) : EqualAngles (fun i => Submodule.span ℝ {u i}) c := by
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij x hx y hy h1 h2 => ?_⟩
  · by_contra hne
    exact (abs_inner_lt_one_iff (hu i) (hu j)).1 (by rwa [h i j hne]) hij
  · exact finrank_span_singleton (by intro h0; simpa [h0] using hu i)
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at h1 h2
    rw [inner_smul_right, real_inner_smul_left, abs_mul, abs_mul, h1, h2, h i j hij]
    ring

/-- Each line has a unit vector, and for lines with equal angles these have all the same `|⟨u i, u j⟩|`. -/
theorem EqualAngles.exists_unit {L : ι → Submodule ℝ (Space n)} {c : ℝ} (h : EqualAngles L c) :
    ∃ u : ι → Space n, (∀ i, L i = Submodule.span ℝ {u i}) ∧ (∀ i, ‖u i‖ = 1) ∧
      (∀ i j, i ≠ j → |⟪u i, u j⟫| = c) ∧ ∀ i j : ι, i ≠ j → c < 1 := by
  have key : ∀ i, ∃ u : Space n, L i = Submodule.span ℝ {u} ∧ ‖u‖ = 1 := by
    intro i
    obtain ⟨v, hv, e⟩ := finrank_eq_one_iff'.1 (h.2.1 i)
    have hv0 : (v : Space n) ≠ 0 := by simpa using hv
    have hs : L i = Submodule.span ℝ {(v : Space n)} := by
      refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 v.2)
      obtain ⟨r, hr⟩ := e ⟨x, hx⟩
      exact Submodule.mem_span_singleton.2 ⟨r, congrArg Subtype.val hr⟩
    refine ⟨‖(v : Space n)‖⁻¹ • (v : Space n), ?_, ?_⟩
    · refine hs.trans ?_
      exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 hv0))) _).symm
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  choose u hs hu using key
  have hi : ∀ i j, i ≠ j → |⟪u i, u j⟫| = c := fun i j hij =>
    h.2.2 i j hij _ (hs i ▸ Submodule.mem_span_singleton_self _) _ (hs j ▸ Submodule.mem_span_singleton_self _)
      (hu i) (hu j)
  refine ⟨u, hs, hu, hi, fun i j hij => ?_⟩
  rw [← hi i j hij, abs_inner_lt_one_iff (hu i) (hu j), ← hs, ← hs]
  exact fun e => hij (h.1 e)

/-- The matrix of the orthogonal projection onto the line of a unit vector `u`: its entries are `u a * u b`. -/
def proj (u : Space n) : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u

/-- Assignment `lines-with-equal-angles`, part 4. For a unit vector `u` the matrix `u uᵀ` is symmetric and equal to
its square, and it takes `x` to `⟨u, x⟩ u`. So it is the orthogonal projection onto the line of `u`. -/
theorem proj_spec {u : Space n} (hu : ‖u‖ = 1) : (proj u).IsSymm ∧ proj u * proj u = proj u ∧
    ∀ x : Space n, (proj u).mulVec x = ⟪u, x⟫ • (u : Fin n → ℝ) := by
  have h1 : ∑ a, u a * u a = 1 := by
    have := real_inner_self_eq_norm_sq u
    rw [hu, PiLp.inner_apply] at this
    simpa [sq] using this
  refine ⟨?_, ?_, fun x => ?_⟩
  · ext a b
    simp [proj, Matrix.vecMulVec_apply, mul_comm]
  · ext a b
    simp only [proj, Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ j, u a * u j * (u j * u b) = u a * u b * ∑ j, u j * u j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [h1, mul_one]
  · ext a
    simp only [proj, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply, Pi.smul_apply,
      smul_eq_mul, sum_mul]
    exact sum_congr rfl fun j _ => by simp; ring

/-- Assignment `lines-with-equal-angles`, part 4. The sum of all products of entries of two such projections is
`⟨u, v⟩²`. -/
theorem proj_product (u v : Space n) : ∑ a, ∑ b, proj u a b * proj v a b = ⟪u, v⟫ ^ 2 := by
  simp only [proj, Matrix.vecMulVec_apply, PiLp.inner_apply, sq, sum_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp; ring

/-- Unit vectors with the same `|⟨u i, u j⟩| = c < 1`: the numbers `g i` with `∑ g i ⟨u i, u j⟩² = 0` for every `j`
are all zero. -/
theorem coefficients_zero [Fintype ι] {u : ι → Space n} {c : ℝ} (hu : ∀ i, ‖u i‖ = 1) (hc : c < 1)
    (h : ∀ i j, i ≠ j → |⟪u i, u j⟫| = c) {g : ι → ℝ} (hg : ∀ j, ∑ i, g i * ⟪u i, u j⟫ ^ 2 = 0) (j : ι) :
    g j = 0 := by
  classical
  by_cases hs : ∀ i, i = j
  · have := hg j
    rw [sum_eq_single j (fun i _ hi => absurd (hs i) hi) (by simp), real_inner_self_eq_norm_sq, hu] at this
    simpa using this
  push Not at hs
  obtain ⟨k, hk⟩ := hs
  have hc0 : 0 ≤ c := h k j hk ▸ abs_nonneg _
  have h1 : ∀ j, g j * (1 - c ^ 2) + c ^ 2 * ∑ i, g i = 0 := by
    intro j
    rw [← hg j, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun i => g i * ⟪u i, u j⟫ ^ 2) (mem_univ j),
      real_inner_self_eq_norm_sq, hu, mul_add, mul_sum]
    rw [sum_congr rfl fun i hi => show g i * ⟪u i, u j⟫ ^ 2 = c ^ 2 * g i by
      rw [← sq_abs, h i j (ne_of_mem_erase hi), mul_comm]]
    ring
  have h2 : 0 < 1 - c ^ 2 := by nlinarith
  have h3 : (∑ i, g i) * ((1 - c ^ 2) + c ^ 2 * Fintype.card ι) = 0 := by
    have := sum_congr rfl fun j (_ : j ∈ univ) => h1 j
    rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, sum_const_zero, nsmul_eq_mul] at this
    linarith
  have h4 : 0 < (1 - c ^ 2) + c ^ 2 * Fintype.card ι := by positivity
  have h5 := (mul_eq_zero.1 h3).resolve_right h4.ne'
  have := h1 j
  rw [h5, mul_zero, add_zero] at this
  exact (mul_eq_zero.1 this).resolve_right h2.ne'

/-- Assignment `lines-with-equal-angles`, part 4. The projections onto different lines with equal angles are
independent. This holds for every `n`, and also if the angles are right. The angle must not be `0`: this is the
hypothesis `c < 1`. -/
theorem proj_independent [Fintype ι] {u : ι → Space n} {c : ℝ} (hu : ∀ i, ‖u i‖ = 1) (hc : c < 1)
    (h : ∀ i j, i ≠ j → |⟪u i, u j⟫| = c) : LinearIndependent ℝ fun i => proj (u i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine coefficients_zero hu hc h fun j => ?_
  have : ∑ a, ∑ b, (∑ i, g i • proj (u i)) a b * proj (u j) a b = 0 := by
    rw [hg]; simp
  rw [← this]
  simp only [← proj_product, mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring

/-- Assignment `lines-with-equal-angles`, part 4. The bound: if `m` different lines through `0` in `ℝⁿ` form equal
angles, then `m ≤ n (n + 1) / 2`. It holds for every `n`, also for `n = 0` and `n = 1`, and for right angles. The
only hypothesis beside the equal angles is that the lines are different. -/
theorem bound {m : ℕ} {L : Fin m → Submodule ℝ (Space n)} {c : ℝ} (h : EqualAngles L c) :
    m ≤ n * (n + 1) / 2 := by
  obtain ⟨u, -, hu, hi, hc⟩ := h.exists_unit
  let f : Fin m → Sym2 (Fin n) → ℝ := fun i =>
    Sym2.lift ⟨fun a b => u i a * u i b, fun a b => mul_comm _ _⟩
  have hf : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have e : ∀ a b, ∑ i, g i * (u i a * u i b) = 0 := by
      intro a b
      have := congrFun hg s(a, b)
      simpa [f] using this
    have e2 : ∀ j, ∑ i, g i * ⟪u i, u j⟫ ^ 2 = 0 := by
      intro j
      simp only [← proj_product, mul_sum, proj, Matrix.vecMulVec_apply]
      rw [sum_comm]
      refine sum_eq_zero fun a _ => ?_
      rw [sum_comm]
      refine sum_eq_zero fun b _ => ?_
      rw [← zero_mul (u j a * u j b), ← e a b, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    by_cases hs : ∃ k, k ≠ j
    · obtain ⟨k, hk⟩ := hs
      exact coefficients_zero hu (hc k j hk) hi e2 j
    · push Not at hs
      refine coefficients_zero (c := 0) hu one_pos (fun a b hab => ?_) e2 j
      exact absurd ((hs a).trans (hs b).symm) hab
  have := hf.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm] at this
  exact this

/-- The hypothesis that the lines are different is needed: without it any number `m` of equal lines in `ℝ¹` has
`|⟨u, v⟩| = 1` for all pairs. -/
theorem bound_needs_different (m : ℕ) : ∃ u : Fin m → Space 1, (∀ i, ‖u i‖ = 1) ∧
    ∀ i j, i ≠ j → |⟪u i, u j⟫| = 1 :=
  ⟨fun _ => EuclideanSpace.single 0 1, by simp, by simp⟩

/-- Vectors with the same `w ⬝ w = N > 0` and the same `(w ⬝ w')² = k N²`, `k < 1`, span different lines with equal
angles, and `|⟨u, v⟩|` is the root of `k`. -/
theorem equalAngles_of_coordinates {m : ℕ} (w : Fin m → Fin n → ℝ) {N k : ℝ} (hN : 0 < N) (hk : k < 1)
    (h1 : ∀ i, w i ⬝ᵥ w i = N) (h2 : ∀ i j, i ≠ j → (w i ⬝ᵥ w j) ^ 2 = k * N ^ 2) :
    EqualAngles (fun i => Submodule.span ℝ {(WithLp.toLp 2 (w i) : Space n)}) √k := by
  have hin : ∀ i j, ⟪(WithLp.toLp 2 (w i) : Space n), WithLp.toLp 2 (w j)⟫ = w i ⬝ᵥ w j := by
    intro i j
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    simp
  have hs : 0 < √N := Real.sqrt_pos.2 hN
  have hsq : √N * √N = N := Real.mul_self_sqrt hN.le
  have hn : ∀ i, ‖(WithLp.toLp 2 (w i) : Space n)‖ = √N := by
    intro i
    rw [norm_eq_sqrt_real_inner, hin, h1]
  have := equalAngles_span (u := fun i => (√N)⁻¹ • (WithLp.toLp 2 (w i) : Space n)) (c := √k)
    (fun i => by rw [norm_smul, hn, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_cancel₀ hs.ne'])
    (by rw [Real.sqrt_lt' one_pos]; simpa using hk) (fun i j hij => by
      rw [← Real.sqrt_sq_eq_abs, inner_smul_right, real_inner_smul_left, hin]
      congr 1
      rw [← mul_assoc, ← mul_inv, hsq, mul_pow, h2 i j hij]
      field_simp)
  convert this using 2 with i
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hs.ne')) _).symm

/-- Assignment `lines-with-equal-angles`, the opening sentence and part 1. In the plane there are three different
lines through `0` with equal angles (`|⟨u, v⟩| = 1/2`, so `60` degrees), and there are not four. -/
theorem plane : (∃ L : Fin 3 → Submodule ℝ (Space 2), EqualAngles L (1 / 2)) ∧
    ∀ (L : Fin 4 → Submodule ℝ (Space 2)) (c : ℝ), ¬EqualAngles L c := by
  refine ⟨⟨fun i => Submodule.span ℝ {(WithLp.toLp 2 (![![2, 0], ![-1, √3], ![-1, -√3]] i) : Space 2)}, ?_⟩,
    fun L c h => by have := bound h; omega⟩
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← e]
  refine equalAngles_of_coordinates ![![2, 0], ![-1, √3], ![-1, -√3]] (N := 4) (by norm_num) (by norm_num)
    ?_ ?_
  · intro i
    fin_cases i <;> simp <;> nlinarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; nlinarith)

/-- The four long diagonals of the cube with the corners `(±1, ±1, ±1)`. -/
def diagonal : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![-1, 1, 1]]

/-- Assignment `lines-with-equal-angles`, part 2 and its note. The vectors `diagonal i` and their negatives are all
the corners of the cube, so these are its four long diagonals. They are different lines, any two of them form the
same angle, and `|⟨u, v⟩| = 1/3` for unit vectors on two of them. -/
theorem cube : (∀ x : Fin 3 → ℝ, (∀ a, x a = 1 ∨ x a = -1) ↔ ∃ i, x = diagonal i ∨ x = -diagonal i) ∧
    EqualAngles (fun i => Submodule.span ℝ {(WithLp.toLp 2 (diagonal i) : Space 3)}) (1 / 3) := by
  constructor
  · intro x
    constructor
    · intro h
      have ex : x = ![x 0, x 1, x 2] := by ext a; fin_cases a <;> rfl
      rw [ex]
      rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2 <;> rw [h0, h1, h2]
      · exact ⟨0, .inl rfl⟩
      · exact ⟨1, .inl rfl⟩
      · exact ⟨2, .inl rfl⟩
      · exact ⟨3, .inr (by simp [diagonal])⟩
      · exact ⟨3, .inl rfl⟩
      · exact ⟨2, .inr (by simp [diagonal])⟩
      · exact ⟨1, .inr (by simp [diagonal])⟩
      · exact ⟨0, .inr (by simp [diagonal])⟩
    · rintro ⟨i, rfl | rfl⟩ a <;> fin_cases i <;> fin_cases a <;> simp [diagonal]
  · have e : √(1 / 9 : ℝ) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← e]
    refine equalAngles_of_coordinates diagonal (N := 3) (by norm_num) (by norm_num) ?_ ?_
    · intro i
      fin_cases i <;> (simp [diagonal, dotProduct, Fin.sum_univ_three]; norm_num)
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp [diagonal, dotProduct, Fin.sum_univ_three]; norm_num)

/-- Six of the twelve corners `(0, ±1, ±φ)`, `(±1, ±φ, 0)`, `(±φ, 0, ±1)` of an icosahedron, one from each pair of
opposite corners. Here `φ` is the golden ratio. -/
noncomputable def corner : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1, Real.goldenRatio], ![0, 1, -Real.goldenRatio], ![1, Real.goldenRatio, 0],
    ![1, -Real.goldenRatio, 0], ![Real.goldenRatio, 0, 1], ![-Real.goldenRatio, 0, 1]]

/-- Assignment `lines-with-equal-angles`, part 3 and its note. The six lines through `corner i` are different, any
two of them form the same angle, and `⟨u, v⟩² = 1/5` for unit vectors on two of them. By `bound` there are not
seven such lines in space. -/
theorem six_lines :
    EqualAngles (fun i => Submodule.span ℝ {(WithLp.toLp 2 (corner i) : Space 3)}) √(1 / 5) ∧
    √(1 / 5 : ℝ) ^ 2 = 1 / 5 ∧
    ∀ (L : Fin 7 → Submodule ℝ (Space 3)) (c : ℝ), ¬EqualAngles L c := by
  refine ⟨?_, Real.sq_sqrt (by norm_num), fun L c h => by have := bound h; omega⟩
  have h := Real.goldenRatio_sq
  have h0 := Real.goldenRatio_pos
  refine equalAngles_of_coordinates corner (N := Real.goldenRatio + 2) (by linarith) (by norm_num) ?_ ?_
  · intro i
    fin_cases i <;> simp [corner, dotProduct, Fin.sum_univ_three] <;> linarith
  · have key : Real.goldenRatio ^ 2 = 1 / 5 * (Real.goldenRatio + 2) ^ 2 := by linarith
    have k2 : 1 - Real.goldenRatio * Real.goldenRatio = -Real.goldenRatio := by linarith
    have k3 : -(Real.goldenRatio * Real.goldenRatio) + 1 = -Real.goldenRatio := by linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [corner, dotProduct, Fin.sum_univ_three]
         simp [← sub_eq_add_neg, k2, k3]
         linarith)

end Lines

/-! ### Which powers may be missing? -/

section Powers

open MeasureTheory

/-- Assignment `powers-that-may-be-missing`, part 1. `⟨x^a, x^b⟩ = 1 / (a + b + 1)`. -/
theorem inner_pow (a b : ℕ) : ∫ x in (0 : ℝ)..1, x ^ a * x ^ b = 1 / ((a : ℝ) + b + 1) := by
  simp only [← pow_add]
  rw [integral_pow]
  push_cast
  simp

/-- `⟨f, g⟩ = ∫₀¹ f g` is positive on every polynomial function that is not zero. So it is an inner product on the
combinations of the powers, and one may speak of distances. -/
theorem inner_pos {p : Polynomial ℝ} (hp : p ≠ 0) : 0 < ∫ x in (0 : ℝ)..1, p.eval x * p.eval x := by
  have hc : Continuous fun x : ℝ => p.eval x * p.eval x := p.continuous.mul p.continuous
  obtain ⟨x, hx, h0⟩ : ∃ x ∈ Set.Ioo (0 : ℝ) 1, p.eval x ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (p.eq_zero_of_infinite_isRoot ((Set.Ioo_infinite one_pos).mono h))
  exact intervalIntegral.integral_pos one_pos hc.continuousOn (fun x _ => mul_self_nonneg _)
    ⟨x, ⟨hx.1.le, hx.2.le⟩, mul_self_pos.2 h0⟩

/-- What is left of `x^m` after a combination of the powers `x^a`, `a ∈ A`, is taken away. -/
noncomputable def rest (A : Finset ℕ) (m : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ := x ^ m - ∑ a ∈ A, c a * x ^ a

theorem continuous_rest (A : Finset ℕ) (m : ℕ) (c : ℕ → ℝ) : Continuous (rest A m c) := by
  unfold rest; fun_prop

/-- The product of the rest with a power. -/
theorem rest_moment (A : Finset ℕ) (m : ℕ) (c : ℕ → ℝ) (s : ℕ) :
    ∫ x in (0 : ℝ)..1, rest A m c x * x ^ s = 1 / ((m : ℝ) + s + 1) - ∑ a ∈ A, c a * (1 / ((a : ℝ) + s + 1)) := by
  simp only [rest, sub_mul, sum_mul, mul_assoc]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), inner_pow, intervalIntegral.integral_finsetSum
    (fun a _ => by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul, inner_pow]

/-- Partial fractions: numbers `c a` for which the products of the rest with all powers have a known form. They come
from the interpolation of Lagrange at the places `-(q + 1)`. -/
theorem exists_coefficients {A : Finset ℕ} {m : ℕ} (hm : m ∉ A) : ∃ c : ℕ → ℝ, ∀ s : ℕ,
    1 / ((m : ℝ) + s + 1) - ∑ a ∈ A, c a * (1 / ((a : ℝ) + s + 1)) =
      (∏ a ∈ A, ((m : ℝ) - a) / (m + a + 1)) * (∏ a ∈ A, ((s : ℝ) - a) / (s + a + 1)) / (m + s + 1) := by
  let v : ℕ → ℝ := fun q => -((q : ℝ) + 1)
  let f : Polynomial ℝ := ∏ a ∈ A, (Polynomial.X - Polynomial.C (a : ℝ))
  let w : ℕ → ℝ := fun q => Lagrange.nodalWeight (insert m A) v q * f.eval (v q)
  have hv : Set.InjOn v (insert m A : Finset ℕ) := by
    intro a _ b _ h
    have : (a : ℝ) = b := by simp only [v] at h; linarith
    exact_mod_cast this
  have hf : ∀ x, f.eval x = ∏ a ∈ A, (x - a) := fun x => by simp [f, Polynomial.eval_prod]
  have hd : f.degree < #(insert m A) := by
    rw [card_insert_of_notMem hm, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_sub_C, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.lt_succ_self _
  have hpos : ∀ a b : ℕ, (0 : ℝ) < a + b + 1 := fun a b => by positivity
  have hne : ∀ a ∈ A, (m : ℝ) - a ≠ 0 := fun a ha h => hm (by
    have : (m : ℝ) = a := by linarith
    rwa [← (Nat.cast_injective this : m = a)] at ha)
  have hP : (∏ a ∈ A, ((m : ℝ) - a) / (m + a + 1)) ≠ 0 :=
    prod_ne_zero_iff.2 fun a ha => div_ne_zero (hne a ha) (hpos _ _).ne'
  have hw : w m * (∏ a ∈ A, ((m : ℝ) - a) / (m + a + 1)) = 1 := by
    simp only [w, Lagrange.nodalWeight, erase_insert hm, hf]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_eq_one fun a ha => ?_
    have h1 := hne a ha
    have h2 := (hpos m a).ne'
    have h3 : (v m - v a) = -((m : ℝ) - a) := by simp only [v]; ring
    have h4 : v m - a = -((m : ℝ) + a + 1) := by simp only [v]; ring
    rw [h3, h4]
    field_simp
  have key : ∀ s : ℕ, ∏ a ∈ A, ((s : ℝ) - a) =
      ((m : ℝ) + s + 1) * (∏ a ∈ A, ((s : ℝ) + a + 1)) * ∑ q ∈ insert m A, w q * (1 / ((q : ℝ) + s + 1)) := by
    intro s
    have e := Lagrange.eval_interpolate_not_at_node (s := insert m A) (v := v) (x := (s : ℝ))
      (fun q => f.eval (v q)) (fun q _ h => by simp only [v] at h; linarith [hpos s q])
    rw [← Lagrange.eq_interpolate_of_eval_eq _ hv hd fun _ _ => rfl, hf, Lagrange.eval_nodal,
      prod_insert hm] at e
    rw [e]
    congr 1
    · congr 1
      · simp only [v]; ring
      · exact prod_congr rfl fun a _ => by simp only [v]; ring
    · refine sum_congr rfl fun q _ => ?_
      rw [show (s : ℝ) - v q = q + s + 1 by simp only [v]; ring]
      simp only [w]
      ring
  refine ⟨fun a => -(w a * ∏ a ∈ A, ((m : ℝ) - a) / (m + a + 1)), fun s => ?_⟩
  have h1 := key s
  have h2 : (∏ a ∈ A, ((s : ℝ) + a + 1)) ≠ 0 := prod_ne_zero_iff.2 fun a _ => (hpos _ _).ne'
  have h3 := (hpos m s).ne'
  rw [prod_div_distrib (s := A) (f := fun a : ℕ => (s : ℝ) - a), h1, sum_insert hm]
  generalize (∏ a ∈ A, ((m : ℝ) - a) / (m + a + 1)) = P at *
  have e : ∑ a ∈ A, -(w a * P) * (1 / ((a : ℝ) + s + 1)) = -(P * ∑ a ∈ A, w a * (1 / ((a : ℝ) + s + 1))) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [e]
  generalize ∑ a ∈ A, w a * (1 / ((a : ℝ) + s + 1)) = S
  field_simp
  linear_combination -hw

/-- Assignment `powers-that-may-be-missing`, part 3. For different whole numbers `a ∈ A` and any `m`, the smallest
value of `∫₀¹ (x^m - ∑ c_a x^a)²` over all coefficients is `1/(2m+1) · ∏ ((m - a)/(m + a + 1))²`, and it is reached.
This is the square of the distance of `x^m` from the space spanned by the `x^a`. If `m` is in `A`, both are `0`. -/
theorem distance_sq (A : Finset ℕ) (m : ℕ) :
    IsLeast (Set.range fun c : ℕ → ℝ => ∫ x in (0 : ℝ)..1, (x ^ m - ∑ a ∈ A, c a * x ^ a) ^ 2)
      (1 / (2 * (m : ℝ) + 1) * ∏ a ∈ A, (((m : ℝ) - a) / (m + a + 1)) ^ 2) := by
  by_cases hm : m ∈ A
  · have h0 : ∏ a ∈ A, (((m : ℝ) - a) / (m + a + 1)) ^ 2 = 0 := prod_eq_zero hm (by simp)
    rw [h0, mul_zero]
    refine ⟨⟨fun a => if a = m then 1 else 0, by simp [hm]⟩, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  obtain ⟨c₀, h₀⟩ := exists_coefficients hm
  have horth : ∀ a ∈ A, ∫ x in (0 : ℝ)..1, rest A m c₀ x * x ^ a = 0 := by
    intro a ha
    have h0 : ∏ b ∈ A, ((a : ℝ) - b) / (a + b + 1) = 0 := prod_eq_zero ha (by simp)
    rw [rest_moment, h₀, h0, mul_zero, zero_div]
  have hcomb : ∀ d : ℕ → ℝ, ∫ x in (0 : ℝ)..1, rest A m c₀ x * ∑ a ∈ A, d a * x ^ a = 0 := by
    intro d
    simp only [mul_sum, mul_left_comm _ (d _)]
    rw [intervalIntegral.integral_finsetSum fun a _ => by
      apply Continuous.intervalIntegrable; have := continuous_rest A m c₀; fun_prop]
    simp only [intervalIntegral.integral_const_mul]
    exact sum_eq_zero fun a ha => by rw [horth a ha, mul_zero]
  have hmin : ∫ x in (0 : ℝ)..1, rest A m c₀ x ^ 2 =
      1 / (2 * (m : ℝ) + 1) * ∏ a ∈ A, (((m : ℝ) - a) / (m + a + 1)) ^ 2 := by
    have e : ∀ x, rest A m c₀ x ^ 2 = rest A m c₀ x * x ^ m - rest A m c₀ x * ∑ a ∈ A, c₀ a * x ^ a := by
      intro x; rw [← mul_sub, sq]; rfl
    have hr := continuous_rest A m c₀
    simp only [e]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), hcomb, rest_moment, h₀, sub_zero, prod_pow]
    ring
  refine ⟨⟨c₀, hmin⟩, ?_⟩
  rintro _ ⟨c, rfl⟩
  change _ ≤ ∫ x in (0 : ℝ)..1, rest A m c x ^ 2
  have e : ∀ x, rest A m c x ^ 2 = rest A m c₀ x ^ 2 + (2 * (rest A m c₀ x * ∑ a ∈ A, (c₀ a - c a) * x ^ a) +
      (∑ a ∈ A, (c₀ a - c a) * x ^ a) ^ 2) := by
    intro x
    simp only [rest, sub_mul, sum_sub_distrib]
    ring
  have hr := continuous_rest A m c₀
  simp only [e]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul, hcomb, hmin,
    mul_zero, zero_add]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _)

/-- Assignment `powers-that-may-be-missing`, part 3, for the distance itself:
`1/√(2m+1) · ∏ |m - a|/(m + a + 1)`. -/
theorem distance (A : Finset ℕ) (m : ℕ) :
    IsLeast (Set.range fun c : ℕ → ℝ => √(∫ x in (0 : ℝ)..1, (x ^ m - ∑ a ∈ A, c a * x ^ a) ^ 2))
      (1 / √(2 * (m : ℝ) + 1) * ∏ a ∈ A, |(m : ℝ) - a| / (m + a + 1)) := by
  have e : 1 / √(2 * (m : ℝ) + 1) * ∏ a ∈ A, |(m : ℝ) - a| / (m + a + 1) =
      √(1 / (2 * (m : ℝ) + 1) * ∏ a ∈ A, (((m : ℝ) - a) / (m + a + 1)) ^ 2) := by
    have h : ∏ a ∈ A, |(m : ℝ) - a| / (m + a + 1) = |∏ a ∈ A, ((m : ℝ) - a) / (m + a + 1)| := by
      rw [abs_prod]
      refine prod_congr rfl fun a _ => ?_
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + a + 1)]
    rw [h, prod_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
  rw [e]
  obtain ⟨⟨c, hc⟩, h⟩ := distance_sq A m
  refine ⟨⟨c, congrArg Real.sqrt hc⟩, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact Real.sqrt_le_sqrt (h ⟨d, rfl⟩)

/-- Assignment `powers-that-may-be-missing`, part 2. The square of the distance of `x^m` from the multiples of `x^a`
is `1/(2m+1) · ((m - a)/(m + a + 1))²`, for all whole numbers `m, a ≥ 0`, also for `m = a`. -/
theorem distance_sq_one (m a : ℕ) :
    IsLeast (Set.range fun c : ℝ => ∫ x in (0 : ℝ)..1, (x ^ m - c * x ^ a) ^ 2)
      (1 / (2 * (m : ℝ) + 1) * (((m : ℝ) - a) / (m + a + 1)) ^ 2) := by
  have h := distance_sq {a} m
  simp only [sum_singleton, prod_singleton] at h
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.1
    exact ⟨c a, hc⟩
  · rintro _ ⟨c, rfl⟩
    exact h.2 ⟨fun _ => c, rfl⟩

/-- Assignment `powers-that-may-be-missing`, part 1 and its note. The square of the distance of `x` from the
multiples of `x²` is `1/48`. -/
theorem one_forty_eighth :
    IsLeast (Set.range fun c : ℝ => ∫ x in (0 : ℝ)..1, (x - c * x ^ 2) ^ 2) (1 / 48) := by
  have h := distance_sq_one 1 2
  norm_num at h ⊢
  exact h

/-- Assignment `powers-that-may-be-missing`, part 1 and its note. The square of the distance of `x²` from the space
of all `a + b x` is `1/180`. -/
theorem one_hundred_eightieth :
    IsLeast (Set.range fun c : ℝ × ℝ => ∫ x in (0 : ℝ)..1, (x ^ 2 - (c.1 + c.2 * x)) ^ 2) (1 / 180) := by
  have h := distance_sq {0, 1} 2
  norm_num at h
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.1
    exact ⟨(c 0, c 1), by norm_num at hc ⊢; exact hc⟩
  · rintro _ ⟨c, rfl⟩
    have := h.2 ⟨fun i => if i = 0 then c.1 else c.2, rfl⟩
    norm_num at this ⊢
    exact this

/-- Assignment `powers-that-may-be-missing`, part 3, the hint in brackets. For `x` and the multiples of `x²` the
quotient of the two determinants of products is `1/48`. This is the SQUARE of the distance and not the distance. -/
theorem quotient_is_square :
    (!![1 / 3, 1 / 4; 1 / 4, 1 / 5] : Matrix (Fin 2) (Fin 2) ℝ).det /
      (!![1 / 5] : Matrix (Fin 1) (Fin 1) ℝ).det = 1 / 48 ∧ √(1 / 48 : ℝ) ≠ 1 / 48 := by
  constructor
  · rw [Matrix.det_fin_two, Matrix.det_fin_one]
    norm_num
  · intro h
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 48 by norm_num)
    rw [h] at this
    norm_num at this

/-- Assignment `powers-that-may-be-missing`, part 4, first question: yes. With the even powers
`1, x², …, x^(2k)` the distance of `x` is at most `1 / (k + 1)`, so it goes to `0`. -/
theorem even_powers (k : ℕ) : ∃ c : ℕ → ℝ,
    ∫ x in (0 : ℝ)..1, (x - ∑ j ∈ range (k + 1), c j * x ^ (2 * j)) ^ 2 ≤ (1 / ((k : ℝ) + 1)) ^ 2 := by
  have hi : Set.InjOn (fun j : ℕ => 2 * j) (range (k + 1)) := fun a _ b _ h => by
    simp only at h; omega
  obtain ⟨⟨c, hc⟩, -⟩ := distance_sq ((range (k + 1)).image fun j => 2 * j) 1
  refine ⟨fun j => c (2 * j), ?_⟩
  simp only [sum_image hi, prod_image hi, pow_one] at hc
  rw [hc]
  clear hc hi c
  have key : ∏ j ∈ range (k + 1), ((((1 : ℕ) : ℝ) - ((2 * j : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) + ((2 * j : ℕ) : ℝ) + 1)) ^ 2
      ≤ (1 / ((k : ℝ) + 1)) ^ 2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [prod_range_succ]
      have h : ((((1 : ℕ) : ℝ) - ((2 * (k + 1) : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) + ((2 * (k + 1) : ℕ) : ℝ) + 1)) ^ 2 ≤
          (((k : ℝ) + 1) / (k + 2)) ^ 2 := by
        rw [sq_le_sq, abs_div, abs_div]
        push_cast
        rw [abs_of_neg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)] : 1 - 2 * ((k : ℝ) + 1) < 0),
          abs_of_pos (by positivity : (0 : ℝ) < 1 + 2 * (k + 1) + 1),
          abs_of_pos (by positivity : (0 : ℝ) < k + 1), abs_of_pos (by positivity : (0 : ℝ) < k + 2),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      refine (mul_le_mul ih h (sq_nonneg _) (sq_nonneg _)).trans (le_of_eq ?_)
      push_cast
      field_simp
      ring
  refine (mul_le_of_le_one_left (prod_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans key

/-- Assignment `powers-that-may-be-missing`, part 4, second question: no. There is a `δ > 0` such that every
combination of finitely many of the powers `1, x², x⁴, x⁸, x¹⁶, …` has at least the squared distance `δ` from `x`. -/
theorem doubling_powers : ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (c₀ : ℝ) (c : ℕ → ℝ),
    δ ≤ ∫ x in (0 : ℝ)..1, (x - (c₀ + ∑ j ∈ range k, c j * x ^ 2 ^ (j + 1))) ^ 2 := by
  let q : ℕ → ℝ := fun j => ((1 - (2 : ℝ) ^ (j + 1)) / (1 + 2 ^ (j + 1) + 1)) ^ 2
  have hq1 : ∀ j, q j ≤ 1 := by
    intro j
    have : (1 : ℝ) < 2 ^ (j + 1) := one_lt_pow₀ (by norm_num) (by omega)
    simp only [q]
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_neg (by linarith), abs_of_pos (by positivity),
      div_le_one (by positivity)]
    linarith
  have h1 : ∀ k, (1 / 20 * (1 + 6 / (2 : ℝ) ^ (k + 2))) ^ 2 ≤ ∏ j ∈ range (k + 2), q j := by
    intro k
    induction k with
    | zero => simp only [q, prod_range_succ, prod_range_zero]; norm_num
    | succ k ih =>
      rw [prod_range_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sq_nonneg _))
      simp only [q]
      rw [← mul_pow, sq_le_sq, show k + 1 + 2 = k + 2 + 1 by ring, pow_succ (2 : ℝ) (k + 2)]
      have hp : (4 : ℝ) ≤ 2 ^ (k + 2) := by
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        rw [pow_add]; linarith
      generalize (2 : ℝ) ^ (k + 2) = p at hp ⊢
      have hp0 : 0 < p := by linarith
      rw [abs_mul (1 / 20 * (1 + 6 / p)), abs_div, abs_of_neg (by linarith : 1 - p * 2 < 0),
        abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← sub_nonneg, show (1 + 6 / p) * (-(1 - p * 2) / (1 + p * 2 + 1)) - (1 + 6 / (p * 2)) =
        3 * (p - 4) / (p * (1 + p * 2 + 1)) by field_simp; ring]
      exact div_nonneg (by linarith) (by positivity)
  have h2 : ∀ k, 1 / 400 ≤ ∏ j ∈ range k, q j := by
    intro k
    have h3 : (1 / 400 : ℝ) ≤ (1 / 20 * (1 + 6 / (2 : ℝ) ^ (k + 2))) ^ 2 := by
      have : (0 : ℝ) < 6 / 2 ^ (k + 2) := by positivity
      nlinarith
    refine (h3.trans (h1 k)).trans ?_
    rw [prod_range_succ, prod_range_succ, mul_assoc]
    exact mul_le_of_le_one_right (prod_nonneg fun _ _ => sq_nonneg _)
      ((mul_le_of_le_one_right (sq_nonneg _) (hq1 _)).trans (hq1 _))
  refine ⟨1 / 4800, by norm_num, fun k c₀ c => ?_⟩
  have hi : Set.InjOn (fun j : ℕ => 2 ^ (j + 1)) (range k) := fun a _ b _ h => by
    have := Nat.pow_right_injective le_rfl h
    omega
  have hne : ∀ j : ℕ, (2 ^ (j + 1) = 0) = False := fun j => by simp
  have h0 : 0 ∉ (range k).image fun j : ℕ => 2 ^ (j + 1) := by simp
  have h := (distance_sq (insert 0 ((range k).image fun j : ℕ => 2 ^ (j + 1))) 1).2
    ⟨fun a => if a = 0 then c₀ else c (Nat.log 2 a - 1), rfl⟩
  simp only [sum_insert h0, prod_insert h0, sum_image hi, prod_image hi, pow_one, ite_true, pow_zero, mul_one,
    Nat.log_pow Nat.one_lt_two, Nat.add_sub_cancel, hne, ite_false] at h
  refine le_trans ?_ h
  have h4 := h2 k
  simp only [q] at h4
  push_cast
  linarith

end Powers

end Arche.Drills.Claims.RightAngles
