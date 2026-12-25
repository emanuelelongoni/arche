import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Hermitian
import Arche.Lessons.First.L2Nearest.Projection

/-! The pseudo-inverse by two orthogonal projections: `P` onto the image `W` of `A`, and `Q` onto
the space perpendicular to the kernel `N` of `A`. Steps 1 to 4 are proved for a linear map between
inner product spaces of finite dimension; the last theorem is about matrices. -/

namespace Arche.Lessons.First.L2Nearest.PseudoInverse
open Arche.Lessons.First.L2Nearest.Projection
open LinearMap (ker range)
variable {K E F : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [NormedAddCommGroup F] [InnerProductSpace K F]

/-- `T* = T`, written with the bracket: `⟨Tv, w⟩ = ⟨v, Tw⟩`. -/
def SelfAdj (T : E →ₗ[K] E) : Prop := ∀ v w, br K (T v) w = br K v (T w)

/-- The four properties for linear maps. -/
structure Four (A : E →ₗ[K] F) (X : F →ₗ[K] E) : Prop where
  axa : ∀ x, A (X (A x)) = A x
  xax : ∀ b, X (A (X b)) = X b
  ax : SelfAdj (A ∘ₗ X)
  xa : SelfAdj (X ∘ₗ A)

section Steps
variable {A : E →ₗ[K] F} {k l : ℕ} {e : Fin k → F} {f : Fin l → E}

/-- Step 1: `x - Qx` lies in `(N^⊥)^⊥ = N`. -/
lemma sub_Q_mem [FiniteDimensional K E] (hf : IsOrthonormalBasis (perp (ker A)) f) (x : E) :
    x - P K f x ∈ ker A := by
  obtain ⟨g, hg⟩ := exists_basis (ker A)
  rw [← perp_perp hg]
  exact sub_P_mem hf x

/-- Step 1: `Ax = AQx`. -/
lemma A_Q [FiniteDimensional K E] (hf : IsOrthonormalBasis (perp (ker A)) f) (x : E) :
    A x = A (P K f x) := by
  have h := sub_Q_mem hf x
  rwa [LinearMap.mem_ker, map_sub, sub_eq_zero] at h

/-- Step 1: two vectors of `N^⊥` with the same value are equal, since `N ∩ N^⊥ = 0`. -/
lemma inj {z z' : E} (hz : z ∈ perp (ker A)) (hz' : z' ∈ perp (ker A)) (h : A z = A z') :
    z = z' := by
  have h1 : z - z' ∈ ker A := by rw [LinearMap.mem_ker, map_sub, h, sub_self]
  exact sub_eq_zero.mp
    (Submodule.disjoint_def.mp (disjoint_perp (ker A)) _ h1 (sub_mem hz hz'))

/-- The map `N^⊥ → W` given by `A`. -/
def restr (A : E →ₗ[K] F) : perp (ker A) →ₗ[K] range A :=
  A.rangeRestrict ∘ₗ (perp (ker A)).subtype

/-- Step 1: `A` maps `N^⊥` bijectively to `W`. -/
lemma bijective [FiniteDimensional K E] (A : E →ₗ[K] F) : Function.Bijective (restr A) := by
  obtain ⟨n, f, hf⟩ : ∃ n, ∃ f : Fin n → E, IsOrthonormalBasis (perp (ker A)) f :=
    ⟨_, exists_basis _⟩
  constructor
  · intro z z' h
    exact Subtype.ext (inj z.2 z'.2 (congrArg Subtype.val h))
  · rintro ⟨_, x, rfl⟩
    exact ⟨⟨P K f x, P_mem hf x⟩, Subtype.ext (A_Q hf x).symm⟩

/-- Step 2: `P` followed by the inverse of the bijection `N^⊥ → W`. -/
noncomputable def X [FiniteDimensional K E] (A : E →ₗ[K] F) (he : IsOrthonormalBasis (range A) e) :
    F →ₗ[K] E :=
  (perp (ker A)).subtype ∘ₗ (LinearEquiv.ofBijective (restr A) (bijective A)).symm.toLinearMap ∘ₗ
    (PLin K e).codRestrict (range A) (P_mem he)

lemma X_mem [FiniteDimensional K E] (he : IsOrthonormalBasis (range A) e) (b : F) :
    X A he b ∈ perp (ker A) := Subtype.property _

/-- Step 2: `AX = P`. -/
lemma A_X [FiniteDimensional K E] (he : IsOrthonormalBasis (range A) e) (b : F) :
    A (X A he b) = P K e b :=
  congrArg Subtype.val ((LinearEquiv.ofBijective (restr A) (bijective A)).apply_symm_apply
    ((PLin K e).codRestrict (range A) (P_mem he) b))

/-- Step 2: `XA = Q`, because both values lie in `N^⊥` and `A` sends both to `Ax = AQx`. -/
lemma X_A [FiniteDimensional K E] (he : IsOrthonormalBasis (range A) e)
    (hf : IsOrthonormalBasis (perp (ker A)) f) (x : E) : X A he (A x) = P K f x := by
  refine inj (X_mem he _) (P_mem hf x) ?_
  rw [A_X, P_of_mem he ⟨x, rfl⟩]
  exact A_Q hf x

/-- Step 2: `X` has the four properties. -/
lemma four [FiniteDimensional K E] (he : IsOrthonormalBasis (range A) e)
    (hf : IsOrthonormalBasis (perp (ker A)) f) : Four A (X A he) where
  axa x := by rw [A_X, P_of_mem he ⟨x, rfl⟩]
  xax b := by rw [X_A he hf, P_of_mem hf (X_mem he b)]
  ax v w := by
    simp only [LinearMap.comp_apply, A_X]
    exact P_symm he v w
  xa v w := by
    simp only [LinearMap.comp_apply, X_A he hf]
    exact P_symm hf v w

/-- Step 2: if `A` is invertible then `P` and `Q` are the identity, and `X` is the inverse. -/
lemma inverse [FiniteDimensional K E] (he : IsOrthonormalBasis (range A) e)
    (hf : IsOrthonormalBasis (perp (ker A)) f) {B : F →ₗ[K] E} (hAB : ∀ b, A (B b) = b)
    (hBA : ∀ x, B (A x) = x) :
    (∀ b, P K e b = b) ∧ (∀ x, P K f x = x) ∧ X A he = B := by
  have hQ (x) : P K f x = x := by
    have h : A (x - P K f x) = 0 := sub_Q_mem hf x
    have h' := hBA (x - P K f x)
    rw [h, map_zero] at h'
    exact (sub_eq_zero.mp h'.symm).symm
  refine ⟨fun b => P_of_mem he ⟨B b, hAB b⟩, hQ, LinearMap.ext fun b => ?_⟩
  calc X A he b = X A he (A (B b)) := by rw [hAB]
    _ = B b := by rw [X_A he hf, hQ]

/-- Step 3: `E = AY` is the orthogonal projection onto `W`. -/
lemma E_eq_P (he : IsOrthonormalBasis (range A) e) {Y : F →ₗ[K] E} (h : Four A Y) (v : F) :
    A (Y v) = P K e v := by
  have fix : ∀ w ∈ range A, A (Y w) = w := by
    rintro _ ⟨x, rfl⟩
    exact h.axa x
  have perpendicular : v - A (Y v) ∈ perp (range A) := fun w hw => by
    have h1 : br K (A (Y v)) w = br K v (A (Y w)) := h.ax v w
    rw [br_sub, h1, fix w hw, sub_self]
  exact (foot_nearest (P_mem he v) (sub_P_mem he v)).2 _ ⟨Y v, rfl⟩
    ((foot_nearest (LinearMap.mem_range_self A (Y v)) perpendicular).1 _ (P_mem he v))

/-- Step 3: the values of `F = YA` lie in `N^⊥`. -/
lemma F_mem {Y : F →ₗ[K] E} (h : Four A Y) (x : E) : Y (A x) ∈ perp (ker A) := fun n hn => by
  have h1 : br K (Y (A x)) n = br K x (Y (A n)) := h.xa x n
  rw [h1, LinearMap.mem_ker.mp hn, map_zero]
  exact inner_zero_left _

/-- Step 3: only one map has the four properties. -/
lemma unique [FiniteDimensional K E] (he : IsOrthonormalBasis (range A) e) {Y : F →ₗ[K] E}
    (h : Four A Y) : Y = X A he := by
  refine LinearMap.ext fun b => inj ?_ (X_mem he b) ?_
  · rw [← h.xax b]
    exact F_mem h _
  · rw [E_eq_P he h, A_X]

/-- Step 4: `Xb` has the least error, and every other vector with the least error is longer. -/
lemma shortest [FiniteDimensional K E] (he : IsOrthonormalBasis (range A) e) (b : F) :
    (∀ y, ‖A (X A he b) - b‖ ≤ ‖A y - b‖) ∧
    ∀ y, (∀ z, ‖A y - b‖ ≤ ‖A z - b‖) → y ≠ X A he b → ‖X A he b‖ < ‖y‖ := by
  have near := foot_nearest (P_mem he b) (sub_P_mem he b)
  refine ⟨fun y => ?_, fun y hy hne => ?_⟩
  · rw [A_X, norm_sub_rev, norm_sub_rev (A y)]
    exact near.1 _ ⟨y, rfl⟩
  · have hAy : A y = P K e b := near.2 _ ⟨y, rfl⟩ (by
      have h := hy (X A he b)
      rwa [A_X, norm_sub_rev, norm_sub_rev (P K e b)] at h)
    have hN : y - X A he b ∈ ker A := by
      rw [LinearMap.mem_ker, map_sub, hAy, A_X, sub_self]
    have pyth := pythagoras (X_mem he b _ hN)
    rw [add_sub_cancel] at pyth
    have pos : 0 < ‖y - X A he b‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

end Steps

section Matrices
open Matrix
variable {m n : ℕ}

/-- The length of a column. -/
noncomputable def len (v : Fin n → K) : ℝ := √(∑ i, ‖v i‖ ^ 2)

/-- `AXA = A`, `XAX = X`, `(AX)* = AX`, `(XA)* = XA`. -/
def FourProperties (A : Matrix (Fin m) (Fin n) K) (X : Matrix (Fin n) (Fin m) K) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧ (A * X)ᴴ = A * X ∧ (X * A)ᴴ = X * A

lemma len_eq (v : EuclideanSpace K (Fin n)) : len v.ofLp = ‖v‖ := (EuclideanSpace.norm_eq v).symm

lemma lin_mul {l : ℕ} (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin l) K) :
    toEuclideanLin (A * B) = toEuclideanLin A ∘ₗ toEuclideanLin B := toLpLin_mul ..

lemma selfAdj_iff (M : Matrix (Fin n) (Fin n) K) : SelfAdj (toEuclideanLin M) ↔ Mᴴ = M := by
  refine Iff.trans ?_ (isSymmetric_toEuclideanLin_iff (A := M))
  exact ⟨fun h v w => (h w v).symm, fun h v w => (h w v).symm⟩

/-- The four properties of matrices are those of the linear maps. -/
lemma four_iff (A : Matrix (Fin m) (Fin n) K) (X : Matrix (Fin n) (Fin m) K) :
    FourProperties A X ↔ Four (toEuclideanLin A) (toEuclideanLin X) := by
  have h1 : A * X * A = A ↔ ∀ x, toEuclideanLin A (toEuclideanLin X (toEuclideanLin A x)) =
      toEuclideanLin A x := by
    rw [← toEuclideanLin.injective.eq_iff, lin_mul, lin_mul, LinearMap.ext_iff]; rfl
  have h2 : X * A * X = X ↔ ∀ x, toEuclideanLin X (toEuclideanLin A (toEuclideanLin X x)) =
      toEuclideanLin X x := by
    rw [← toEuclideanLin.injective.eq_iff, lin_mul, lin_mul, LinearMap.ext_iff]; rfl
  rw [FourProperties, h1, h2, ← selfAdj_iff, ← selfAdj_iff, lin_mul, lin_mul]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun h => ⟨h.axa, h.xax, h.ax, h.xa⟩⟩

/-- lin.svd.pseudo-inverse.proof-by-two-projections: an `m` by `n` matrix `A` over `ℝ` or `ℂ` has
exactly one partner `X` with the four properties; it is the inverse if `A` is invertible; and `Xb`
is the shortest of all `x` for which `‖Ax - b‖` is least. -/
theorem pseudo_inverse (A : Matrix (Fin m) (Fin n) K) :
    ∃ X : Matrix (Fin n) (Fin m) K,
      (FourProperties A X ∧ ∀ Y, FourProperties A Y → Y = X) ∧
      (∀ B : Matrix (Fin n) (Fin m) K, A * B = 1 → B * A = 1 → X = B) ∧
      ∀ b : Fin m → K, (∀ y, len (A *ᵥ (X *ᵥ b) - b) ≤ len (A *ᵥ y - b)) ∧
        ∀ y, (∀ z, len (A *ᵥ y - b) ≤ len (A *ᵥ z - b)) → y ≠ X *ᵥ b →
          len (X *ᵥ b) < len y := by
  obtain ⟨e, he⟩ := exists_basis (range (toEuclideanLin A))
  obtain ⟨f, hf⟩ := exists_basis (perp (ker (toEuclideanLin A)))
  obtain ⟨M, hM⟩ := toEuclideanLin.surjective (X (toEuclideanLin A) he)
  refine ⟨M, ⟨?_, fun Y hY => ?_⟩, fun B hAB hBA => ?_, fun b => ?_⟩
  · rw [four_iff, hM]
    exact four he hf
  · apply toEuclideanLin.injective
    rw [hM]
    exact unique he ((four_iff A Y).mp hY)
  · apply toEuclideanLin.injective
    rw [hM]
    refine (inverse he hf (fun b => ?_) fun x => ?_).2.2
    · rw [← LinearMap.comp_apply, ← lin_mul, hAB]; simp
    · rw [← LinearMap.comp_apply, ← lin_mul, hBA]; simp
  · have err (y : Fin n → K) : len (A *ᵥ y - b) =
        ‖toEuclideanLin A (WithLp.toLp 2 y) - WithLp.toLp 2 b‖ := len_eq (WithLp.toLp 2 _)
    have val : WithLp.toLp 2 (M *ᵥ b) = X (toEuclideanLin A) he (WithLp.toLp 2 b) := by
      rw [← hM]; rfl
    have h := shortest he (WithLp.toLp 2 b)
    simp only [err, val]
    refine ⟨fun y => h.1 _, fun y hy hne => ?_⟩
    have h2 := h.2 (WithLp.toLp 2 y) (fun z => hy z.ofLp) fun h0 =>
      hne (WithLp.toLp_injective 2 (h0.trans val.symm))
    rw [← val, ← len_eq, ← len_eq] at h2
    exact h2

end Matrices
end Arche.Lessons.First.L2Nearest.PseudoInverse
