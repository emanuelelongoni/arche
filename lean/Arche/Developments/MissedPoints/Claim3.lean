import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Developments.MissedPoints.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.nearest.best.three-points`, stated in the section
"When many are best".
-/

open Matrix

variable {K : Type*} [RCLike K]

/-- The length of a column. -/
noncomputable def len {n : ℕ} (v : Fin n → K) : ℝ := √(∑ i, ‖v i‖ ^ 2)

/-- `x` is a column for which the length of `A x - b` is least. -/
def Best {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (x : Fin n → K) : Prop :=
  ∀ y, len (A *ᵥ x - b) ≤ len (A *ᵥ y - b)

/-- `x` is perpendicular to the kernel of `A`: its product with each `h` with `A h = 0` is `0`. -/
def PerpKer {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) : Prop :=
  ∀ h, A *ᵥ h = 0 → ∑ i, x i * star (h i) = 0

theorem len_eq {n : ℕ} (v : Fin n → K) : len v = ‖WithLp.toLp 2 v‖ :=
  (EuclideanSpace.norm_eq _).symm

theorem len_nonneg {n : ℕ} (v : Fin n → K) : 0 ≤ len v := Real.sqrt_nonneg _

theorem len_eq_zero {n : ℕ} {v : Fin n → K} (h : len v = 0) : v = 0 := by
  rw [len_eq, norm_eq_zero] at h
  exact (WithLp.toLp_eq_zero 2).1 h

theorem inner_eq {n : ℕ} (v w : Fin n → K) :
    inner K (WithLp.toLp 2 w) (WithLp.toLp 2 v) = ∑ i, v i * star (w i) := by
  simp [PiLp.inner_apply]

/-- The theorem of Pythagoras for columns. -/
theorem pythagoras {n : ℕ} {v w : Fin n → K} (h : ∑ i, v i * star (w i) = 0) :
    len (v + w) ^ 2 = len v ^ 2 + len w ^ 2 := by
  rw [← inner_eq] at h
  have h2 := norm_add_sq (𝕜 := K) (WithLp.toLp 2 w) (WithLp.toLp 2 v)
  rw [h, map_zero, mul_zero, add_zero] at h2
  rw [len_eq, len_eq, len_eq, add_comm v w, WithLp.toLp_add, h2, add_comm]

/-- Each column is the sum of a column of a given subspace and one perpendicular to it. -/
theorem split {n : ℕ} (U : Submodule K (Fin n → K)) (b : Fin n → K) :
    ∃ p ∈ U, ∀ u ∈ U, ∑ i, (p - b) i * star (u i) = 0 := by
  let U' : Submodule K (EuclideanSpace K (Fin n)) :=
    U.comap (WithLp.linearEquiv 2 K (Fin n → K)).toLinearMap
  obtain ⟨c, hc, d, hd, hb⟩ := U'.exists_add_mem_mem_orthogonal (WithLp.toLp 2 b)
  refine ⟨c.ofLp, hc, fun u hu => ?_⟩
  have h := U'.orthogonal.neg_mem hd (WithLp.toLp 2 u) hu
  have h2 : -d = WithLp.toLp 2 (c.ofLp - b) := by
    rw [WithLp.toLp_sub, hb]
    simp
  rwa [h2, inner_eq] at h

/-- There is a nearest point `A z`, and the best columns are those with `A x = A z`. -/
theorem best_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    ∃ z, ∀ x, Best A b x ↔ A *ᵥ x = A *ᵥ z := by
  obtain ⟨p, ⟨z, rfl⟩, hp⟩ := split (LinearMap.range A.mulVecLin) b
  have key : ∀ y, len (A *ᵥ y - b) ^ 2 = len (A *ᵥ z - b) ^ 2 + len (A *ᵥ (y - z)) ^ 2 := by
    intro y
    have h := pythagoras (hp (A *ᵥ (y - z)) ⟨y - z, rfl⟩)
    rw [mulVecLin_apply] at h
    rw [← h]
    congr 2
    rw [mulVec_sub]
    abel
  refine ⟨z, fun x => ⟨fun h => ?_, fun h y => ?_⟩⟩
  · have h1 := pow_le_pow_left₀ (len_nonneg _) (h z) 2
    rw [key x] at h1
    have h2 : len (A *ᵥ (x - z)) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have h3 := len_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 h2)
    rwa [mulVec_sub, sub_eq_zero] at h3
  · rw [h]
    refine le_of_sq_le_sq ?_ (len_nonneg _)
    rw [key y]
    linarith [sq_nonneg (len (A *ᵥ (y - z)))]

/-- The claim `m3`. -/
theorem certificate {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    -- if `x` is best, the best columns are exactly the `x + h` with `A h = 0`
    (∀ x, Best A b x → ∀ y, Best A b y ↔ ∃ h, A *ᵥ h = 0 ∧ y = x + h) ∧
    -- there is exactly one best column if and only if the columns of `A` are independent
    ((∃! x, Best A b x) ↔ LinearIndependent K fun j i => A i j) ∧
    -- there is a best column that is shorter than all others, and it is the only best column
    -- that is perpendicular to the kernel of `A`
    ∃ x, Best A b x ∧ (∀ y, Best A b y → y ≠ x → len x < len y) ∧
      ∀ y, Best A b y → (PerpKer A y ↔ y = x) := by
  obtain ⟨z, hz⟩ := best_iff A b
  have hfirst : ∀ x, Best A b x → ∀ y, Best A b y ↔ ∃ h, A *ᵥ h = 0 ∧ y = x + h := by
    intro x hx y
    rw [hz] at hx ⊢
    constructor
    · intro hy
      exact ⟨y - x, by rw [mulVec_sub, hy, hx, sub_self], by abel⟩
    · rintro ⟨h, h0, rfl⟩
      rw [mulVec_add, h0, add_zero, hx]
  refine ⟨hfirst, ?_, ?_⟩
  · have hli : (LinearIndependent K fun j i => A i j) ↔ Function.Injective A.mulVec :=
      mulVec_injective_iff.symm
    rw [hli]
    constructor
    · rintro ⟨x, hx, hu⟩ v w hvw
      have h0 : A *ᵥ (v - w) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hvw
      have h1 := hu (x + (v - w)) ((hfirst x hx _).2 ⟨v - w, h0, rfl⟩)
      exact sub_eq_zero.1 (add_eq_left.1 h1)
    · intro hinj
      exact ⟨z, (hz z).2 rfl, fun y hy => hinj ((hz y).1 hy)⟩
  · obtain ⟨p, hp, hperp⟩ := split (LinearMap.ker A.mulVecLin) z
    have hp0 : A *ᵥ p = 0 := hp
    have hx : Best A b (z - p) := (hz _).2 (by rw [mulVec_sub, hp0, sub_zero])
    have hxp : PerpKer A (z - p) := by
      intro h h0
      have h1 := hperp h h0
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply]
      ring
    refine ⟨z - p, hx, fun y hy hne => ?_, fun y hy => ⟨fun hyp => ?_, fun h => h ▸ hxp⟩⟩
    · obtain ⟨h, h0, rfl⟩ := (hfirst _ hx y).1 hy
      have h1 := pythagoras (hxp h h0)
      have h2 : 0 < len h := (len_nonneg h).lt_of_ne' fun h3 =>
        hne (by rw [len_eq_zero h3, add_zero])
      exact lt_of_pow_lt_pow_left₀ 2 (len_nonneg _) (by nlinarith)
    · obtain ⟨h, h0, rfl⟩ := (hfirst _ hx y).1 hy
      have h1 : ∑ i, h i * star (h i) = 0 := by
        have h2 := hyp h h0
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] at h2
        have h3 := hxp h h0
        rw [h3, zero_add] at h2
        exact h2
      rw [← inner_eq, inner_self_eq_zero, WithLp.toLp_eq_zero] at h1
      rw [h1, add_zero]

end Arche.Developments.MissedPoints.Claim3
