import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
import Arche.Lessons.First.G1Infinity.CrossRatio

set_option autoImplicit false

namespace Arche.Developments.TheCar.Claim3

/-!
Certificate for the claim `m3` of `dev.geo.infinity.cross-ratio.the-car`, stated in the section "The
maps behind it", with its margin note.

As in the certificate of `geo.infinity.cross-ratio-kept`, `hat 0 p` is the point `K (1, p)` of the
projective space of `K × V` that belongs to the point `p` of `V`, `pmap A` is the projective map of the
linear bijection `A`, and `IsPt P w` says that `P = K w` with `w ≠ 0`. The points `K (0, v)` are the
points at infinity.
-/

open scoped LinearAlgebra.Projectivization
open Arche.Lessons.First.G1Infinity.CrossRatio

section
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem isPt_hat_zero (p : V) : IsPt (hat (K := K) (0 : V) p) ((1 : K), p) := by
  simpa using isPt_hat (K := K) (0 : V) p

/-- If `A (1, p) = (h, q)`, the image of the point `p` is `h⁻¹ q`, or at infinity if `h = 0`. -/
theorem image (A : (K × V) ≃ₗ[K] (K × V')) {p : V} {h : K} {q : V'}
    (e : A ((1 : K), p) = (h, q)) :
    (h ≠ 0 → pmap A (hat 0 p) = hat 0 (h⁻¹ • q)) ∧
      (h = 0 → q ≠ 0 ∧ IsPt (pmap A (hat 0 p)) ((0 : K), q)) := by
  have h1 : IsPt (pmap A (hat 0 p)) (h, q) := e ▸ (isPt_hat_zero (K := K) p).pmap A
  constructor
  · intro h0
    refine (h1.smul (inv_ne_zero h0)).eq ?_
    simpa [inv_mul_cancel₀ h0] using isPt_hat_zero (K := K) (h⁻¹ • q)
  · rintro rfl
    exact ⟨fun hq => h1.ne_zero (by simp [hq]), h1⟩

/-- `A (1, p)` is a constant vector plus a linear function of `p`. -/
theorem split (A : (K × V) ≃ₗ[K] (K × V')) (p : V) :
    A ((1 : K), p) = ((A (1, 0)).1 + (A (0, p)).1, (A (1, 0)).2 + (A (0, p)).2) := by
  have : ((1 : K), p) = (1, 0) + (0, p) := by simp
  rw [this, map_add]
  rfl

end

/-- The linear bijection of the road, `(h, x) ↦ (3 h + x, 60 x)`. -/
noncomputable def road : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun u := (3 * u.1 + u.2, 60 * u.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c u := by ext <;> simp <;> ring
  invFun u := ((u.1 - u.2 / 60) / 3, u.2 / 60)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp <;> ring

/-- The claim `m3`. -/
theorem certificate :
    -- `V = K²`: a linear bijection has nine coefficients `m i j` such that
    (∀ (K : Type*) [Field K] (A : (K × (K × K)) ≃ₗ[K] (K × (K × K))),
      ∃ m : Fin 3 → Fin 3 → K, ∀ x y h' x' y' : K,
        h' = m 0 0 + m 0 1 * x + m 0 2 * y → x' = m 1 0 + m 1 1 * x + m 1 2 * y →
        y' = m 2 0 + m 2 1 * x + m 2 2 * y →
        -- `(1, x, y)` is sent to `(h', x', y')`,
        A (1, (x, y)) = (h', (x', y')) ∧
        -- the point `(x, y)` is sent to the point `(x' / h', y' / h')` if `h'` is not 0,
        (h' ≠ 0 → pmap A (hat 0 (x, y)) = hat 0 (x' / h', y' / h')) ∧
        -- and to a point at infinity if `h' = 0`
        (h' = 0 → (x', y') ≠ 0 ∧ IsPt (pmap A (hat 0 (x, y))) ((0 : K), (x', y')))) ∧
    -- `V = K`: the same with four coefficients
    (∀ (K : Type*) [Field K] (A : (K × K) ≃ₗ[K] (K × K)),
      ∃ m : Fin 2 → Fin 2 → K, ∀ x h' x' : K,
        h' = m 0 0 + m 0 1 * x → x' = m 1 0 + m 1 1 * x →
        A (1, x) = (h', x') ∧
        (h' ≠ 0 → pmap A (hat 0 x) = hat 0 (x' / h')) ∧
        (h' = 0 → x' ≠ 0 ∧ IsPt (pmap A (hat 0 x)) ((0 : K), x'))) ∧
    -- for all vector spaces: `h'` and the other part are a constant plus a linear function of `p`
    (∀ (K V V' : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
      (A : (K × V) ≃ₗ[K] (K × V')),
      ∃ (c : K) (f : V →ₗ[K] K) (d : V') (g : V →ₗ[K] V'), ∀ p : V,
        A (1, p) = (c + f p, d + g p) ∧
        (c + f p ≠ 0 → pmap A (hat 0 p) = hat 0 ((c + f p)⁻¹ • (d + g p))) ∧
        (c + f p = 0 → d + g p ≠ 0 ∧ IsPt (pmap A (hat 0 p)) ((0 : K), d + g p))) ∧
    -- the matrix of the road
    ((∀ s : ℝ, Matrix.mulVec !![3, 1; 0, 60] ![1, s] = ![3 + s, 60 * s]) ∧
      Matrix.mulVec !![3, 1; 0, 60] ![0, 1] = ![(1 : ℝ), 60] ∧
      (!![3, 1; 0, 60] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ∧
      -- it is the matrix of the linear bijection `road`,
      (∀ h x : ℝ, Matrix.mulVec !![3, 1; 0, 60] ![h, x] = ![(road (h, x)).1, (road (h, x)).2]) ∧
      -- which sends the post `s` to `60 s / (3 + s)` and the point at infinity to 60
      (∀ s : ℝ, s ≠ -3 → pmap road (hat 0 s) = hat 0 (60 * s / (3 + s))) ∧
      ∀ I : ℙ ℝ (ℝ × ℝ), IsPt I ((0 : ℝ), (1 : ℝ)) → pmap road I = hat 0 (60 : ℝ)) ∧
    -- a hyperplane `U' = ker h'` and a vector `e` that is not in `U'`
    (∀ (K W : Type*) [Field K] [AddCommGroup W] [Module K W] (h' : W →ₗ[K] K) (e : W),
      e ∉ LinearMap.ker h' →
      -- for exactly one `l` the vector `u + l e` is in `U'`, and `l` is a linear function of `u`
      (∀ u : W, ∃! l : K, u + l • e ∈ LinearMap.ker h') ∧
      ∃ f : W →ₗ[K] K, ∀ (u : W) (l : K), u + l • e ∈ LinearMap.ker h' ↔ l = f u) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro K _ A
    refine ⟨![![(A (1, 0)).1, (A (0, (1, 0))).1, (A (0, (0, 1))).1],
      ![(A (1, 0)).2.1, (A (0, (1, 0))).2.1, (A (0, (0, 1))).2.1],
      ![(A (1, 0)).2.2, (A (0, (1, 0))).2.2, (A (0, (0, 1))).2.2]], ?_⟩
    rintro x y h' x' y' e1 e2 e3
    have e : A (1, (x, y)) = (h', (x', y')) := by
      have : ((1 : K), (x, y)) = (1, 0) + x • ((0 : K), ((1 : K), (0 : K)))
          + y • ((0 : K), ((0 : K), (1 : K))) := by simp
      rw [this, map_add, map_add, map_smul, map_smul, e1, e2, e3]
      ext <;> simp [mul_comm]
    refine ⟨e, fun h0 => ?_, (image A e).2⟩
    rw [(image A e).1 h0]
    congr 1
    ext <;> simp [div_eq_inv_mul]
  · intro K _ A
    refine ⟨![![(A (1, 0)).1, (A (0, 1)).1], ![(A (1, 0)).2, (A (0, 1)).2]], ?_⟩
    rintro x h' x' e1 e2
    have e : A (1, x) = (h', x') := by
      have : ((1 : K), x) = (1, 0) + x • ((0 : K), (1 : K)) := by simp
      rw [this, map_add, map_smul, e1, e2]
      ext <;> simp [mul_comm]
    refine ⟨e, fun h0 => ?_, (image A e).2⟩
    rw [(image A e).1 h0, smul_eq_mul, div_eq_inv_mul]
  · intro K V V' _ _ _ _ _ A
    exact ⟨(A (1, 0)).1, LinearMap.fst K K V' ∘ₗ A.toLinearMap ∘ₗ LinearMap.inr K K V, (A (1, 0)).2,
      LinearMap.snd K K V' ∘ₗ A.toLinearMap ∘ₗ LinearMap.inr K K V,
      fun p => ⟨split A p, image A (split A p)⟩⟩
  · intro s
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rw [Matrix.det_fin_two_of]
    norm_num
  · intro h x
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, road]
  · intro s hs
    have h0 : 3 + s ≠ 0 := fun h => hs (by linarith)
    have e : road (1, s) = (3 + s, 60 * s) := by simp [road]
    rw [(image road e).1 h0, smul_eq_mul, div_eq_inv_mul]
  · intro I hI
    refine (hI.pmap road).eq ?_
    simpa [road] using isPt_hat_zero (K := ℝ) (60 : ℝ)
  · intro K W _ _ _ h' e he
    rw [LinearMap.mem_ker] at he
    have key : ∀ (u : W) (l : K), u + l • e ∈ LinearMap.ker h' ↔ l = (-(h' e)⁻¹ • h') u := by
      intro u l
      rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, LinearMap.smul_apply, smul_eq_mul]
      constructor
      · intro h
        field_simp
        linear_combination h
      · rintro rfl
        field_simp
        ring
    exact ⟨fun u => ⟨_, (key u _).2 rfl, fun l hl => (key u l).1 hl⟩, _, key⟩

end Arche.Developments.TheCar.Claim3
