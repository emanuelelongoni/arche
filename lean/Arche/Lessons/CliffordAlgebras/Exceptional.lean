import Arche.Lessons.CliffordAlgebras.Spin
import Arche.Lessons.CliffordAlgebras.Dirac
import Arche.Lessons.CliffordAlgebras.Graded
import Arche.Lessons.Quaternions.Four
import Arche.Lessons.Quaternions.RotationComputation

namespace Arche.Lessons.CliffordAlgebras.Exceptional

open Defs SharedB CliffordAlgebra Matrix Quaternion Spin
open Dirac (real pure_lift)

noncomputable section

/-- The group `S³` of the quaternions of length `1`. -/
abbrev S3 := Metric.sphere (0 : ℍ) 1

lemma S3_norm (q : S3) : ‖(q : ℍ)‖ = 1 := by simp

lemma inv_star {q : ℍ} (h : ‖q‖ = 1) : q⁻¹ = star q :=
  inv_eq_of_mul_eq_one_right (Quaternions.Four.sides h).2

section Even
variable {n : ℕ}

lemma word_even {l : List (E n)} (hl : Even l.length) : word l ∈ evenOdd (negForm n) 0 := by
  rw [Graded.evenOdd_eq_span]
  exact Submodule.subset_span ⟨l, (ZMod.natCast_eq_zero_iff_even).2 hl, rfl⟩

lemma spin_even {x : C n} (h : x ∈ SpinGroup n) : x ∈ evenOdd (negForm n) 0 := by
  obtain ⟨l, hl, -, rfl⟩ := h; exact word_even hl

lemma finrank_even (hn : 1 ≤ n) : Module.finrank ℝ (evenOdd (negForm n) 0) = 2 ^ (n - 1) := by
  have h := Graded.finrank_part (k := ℝ) two_ne_zero (negForm n) (by simpa using hn) 0
  simpa using h

/-- A linear map from the even part onto a space of the same dimension is injective. -/
lemma even_injective {F : Type*} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (hn : 1 ≤ n) (L : C n →ₗ[ℝ] F) (dim : Module.finrank ℝ F = 2 ^ (n - 1))
    (sur : ∀ y, ∃ x ∈ evenOdd (negForm n) 0, L x = y) :
    Set.InjOn L (evenOdd (negForm n) 0) ∧ Function.Bijective (L.domRestrict (evenOdd (negForm n) 0)) := by
  have s : Function.Surjective (L.domRestrict (evenOdd (negForm n) 0)) := fun y => by
    obtain ⟨x, hx, h⟩ := sur y; exact ⟨⟨x, hx⟩, h⟩
  have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_even hn).trans dim.symm)).2 s
  exact ⟨fun x hx y hy h => congrArg Subtype.val (@i ⟨x, hx⟩ ⟨y, hy⟩ h), i, s⟩

end Even

/-! ### Step 1: the map in dimension three -/

section Three
variable {Ψ : C 3 →ₐ[ℝ] ℍ} (hΨ : ∀ v, Ψ (ι (negForm 3) v) = Dirac.pure v)
include hΨ

lemma three_bijective : Set.InjOn Ψ (evenOdd (negForm 3) 0) ∧
    Function.Bijective (Ψ.toLinearMap.domRestrict (evenOdd (negForm 3) 0)) := by
  refine even_injective (by norm_num) Ψ.toLinearMap (by rw [Quaternion.finrank_eq_four]; norm_num)
    fun y => ?_
  have two (i j : Fin 3) : e i * e j ∈ evenOdd (negForm 3) 0 := by
    have := word_even (n := 3) (l := [EuclideanSpace.single i 1, EuclideanSpace.single j 1]) (by simp)
    simpa [e] using this
  have one : (1 : C 3) ∈ evenOdd (negForm 3) 0 := word_even (l := []) (by simp)
  have val (i : Fin 3) : Ψ (e i) = Dirac.pure (EuclideanSpace.single i (1 : ℝ)) := hΨ _
  -- the images `1`, `jk = i`, `ki = j`, `ij = k`
  refine ⟨y.re • 1 + y.imI • (e 1 * e 2) + y.imJ • (e 2 * e 0) + y.imK • (e 0 * e 1),
    add_mem (add_mem (add_mem (Submodule.smul_mem _ _ one) (Submodule.smul_mem _ _ (two _ _)))
      (Submodule.smul_mem _ _ (two _ _))) (Submodule.smul_mem _ _ (two _ _)), ?_⟩
  change Ψ _ = _
  simp only [map_add, map_smul, map_mul, map_one, val]
  ext <;> simp [Dirac.pure]

omit hΨ in
lemma norm_pure (v : E 3) : ‖Dirac.pure v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Dirac.pure]

omit hΨ in
lemma pure_injective : Function.Injective Dirac.pure := fun v w h => by
  ext i
  fin_cases i
  · exact congrArg (fun q : ℍ => q.imI) h
  · exact congrArg (fun q : ℍ => q.imJ) h
  · exact congrArg (fun q : ℍ => q.imK) h

lemma psi_word (l : List (E 3)) (ul : Spin.Unit l) : ‖Ψ (word l)‖ = 1 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨hv, ul⟩ := unit_cons.1 ul
    rw [word_cons, map_mul, hΨ, norm_mul, norm_pure, hv, ih ul, one_mul]

lemma psi_norm {x : C 3} (h : x ∈ SpinGroup 3) : ‖Ψ x‖ = 1 := by
  obtain ⟨l, -, ul, rfl⟩ := h; exact psi_word hΨ l ul

/-- `π(x) = ρ_{Ψ(x)}`: apply `Ψ` to `π(x) v = x v x⁻¹`. -/
lemma psi_pi (x : SpinGroup 3) (v : E 3) :
    Dirac.pure (toEuclideanLin (pi 3 x : Matrix (Fin 3) (Fin 3) ℝ) v) = Ψ x * Dirac.pure v * (Ψ x)⁻¹ := by
  have i : Ψ ((x⁻¹ : SpinGroup 3) : C 3) = (Ψ x)⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← map_mul, coe_inv, mul_star_self x.2, map_one]
  rw [← hΨ, pi_apply, map_mul, map_mul, hΨ, i]

end Three

/-- The imaginary part as a vector. -/
def imag : ℍ →ₗ[ℝ] E 3 where
  toFun q := !₂[q.imI, q.imJ, q.imK]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c q := by ext i; fin_cases i <;> simp

lemma pure_imag {q : ℍ} (h : q.re = 0) : Dirac.pure (imag q) = q := by ext <;> simp [Dirac.pure, imag, h]
lemma imag_pure (v : E 3) : imag (Dirac.pure v) = v := by ext i; fin_cases i <;> simp [Dirac.pure, imag]

/-- Real and pure part. -/
def split : (ℝ × E 3) ≃ₗ[ℝ] ℍ :=
  { (real.coprod Dirac.pure : (ℝ × E 3) →ₗ[ℝ] ℍ) with
    invFun := fun q => (q.re, imag q)
    left_inv := fun p => by
      refine Prod.ext (by simp [real, Dirac.pure]) ?_
      ext i; fin_cases i <;> simp [real, Dirac.pure, imag]
    right_inv := fun q => by ext <;> simp [real, Dirac.pure, imag] }

lemma split_apply (p : ℝ × E 3) : split p = real p.1 + Dirac.pure p.2 := rfl

/-- The map `ρ_q` on `ℝ³`. -/
def rho (q : ℍ) : E 3 →ₗ[ℝ] E 3 :=
  imag ∘ₗ LinearMap.mulRight ℝ (star q) ∘ₗ LinearMap.mulLeft ℝ q ∘ₗ Dirac.pure

lemma pure_rho (q : ℍ) (v : E 3) : Dirac.pure (rho q v) = Quaternions.RotationComputation.act q (Dirac.pure v) := by
  refine pure_imag ?_
  apply Quaternion.star_eq_neg.1
  have : star (Dirac.pure v) = -Dirac.pure v := Quaternion.star_eq_neg.2 rfl
  change star (q * Dirac.pure v * star q) = -(q * Dirac.pure v * star q)
  rw [star_mul, star_mul, star_star, this]; simp [mul_assoc]

/-- `ρ_q` is a rotation. On `ℍ = ℝ ⊕ ℝ³` the map `x ↦ q x q̄` has the determinant `1` and fixes the
real numbers. -/
lemma rho_rotation {q : ℍ} (hq : ‖q‖ = 1) :
    ∃ φ : E 3 ≃ₗᵢ[ℝ] E 3, φ.toLinearMap = rho q ∧ LinearMap.det φ.toLinearMap = 1 := by
  let A : E 3 →ₗᵢ[ℝ] E 3 := ⟨rho q, fun v => by
    rw [← norm_pure, pure_rho, Quaternions.RotationComputation.act, norm_mul, norm_mul,
      Quaternion.norm_star, hq, one_mul, mul_one, norm_pure]⟩
  refine ⟨LinearIsometryEquiv.ofSurjective A (LinearMap.surjective_of_injective A.injective), rfl, ?_⟩
  change LinearMap.det (rho q) = 1
  have d := Quaternions.Four.detS hq hq
  have e : (Quaternions.Four.S q q hq hq).toLinearMap =
      split.toLinearMap ∘ₗ (LinearMap.id.prodMap (rho q)) ∘ₗ split.symm.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨p, rfl⟩ := split.surjective x
    change q * split p * star q = split (LinearMap.id.prodMap (rho q) (split.symm (split p)))
    rw [LinearEquiv.symm_apply_apply, split_apply, split_apply]
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply, pure_rho]
    have r : q * real p.1 * star q = real p.1 := by
      change q * algebraMap ℝ ℍ p.1 * star q = algebraMap ℝ ℍ p.1
      rw [← Algebra.commutes, mul_assoc, (Quaternions.Four.sides hq).2, mul_one]
    rw [mul_add, add_mul, r]; rfl
  rw [Quaternions.Four.D, e, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id,
    one_mul] at d
  exact d

/-! ### Step 2: the group in dimension three -/

theorem part_a : ∃ Ψ : C 3 →ₐ[ℝ] ℍ, (∀ v, Ψ (ι (negForm 3) v) = Dirac.pure v) ∧
    ∃ φ : SpinGroup 3 ≃* S3, (∀ x, (φ x : ℍ) = Ψ x) ∧
      ∀ (x : SpinGroup 3) (v : E 3),
        Dirac.pure (toEuclideanLin (pi 3 x : Matrix (Fin 3) (Fin 3) ℝ) v) =
          (φ x : ℍ) * Dirac.pure v * (φ x : ℍ)⁻¹ := by
  obtain ⟨Ψ, hΨ⟩ := pure_lift
  let φ : SpinGroup 3 →* S3 :=
    { toFun := fun x => ⟨Ψ x, by simpa using psi_norm hΨ x.2⟩
      map_one' := Subtype.ext (map_one Ψ)
      map_mul' := fun x y => Subtype.ext (map_mul Ψ _ _) }
  have inj : Function.Injective φ := fun x y h => Subtype.ext
    ((three_bijective hΨ).1 (spin_even x.2) (spin_even y.2) (congrArg Subtype.val h))
  have sur : Function.Surjective φ := by
    intro q
    obtain ⟨g, hg, d⟩ := rho_rotation (S3_norm q)
    obtain ⟨x, hx⟩ := pi_surjective (n := 3) ⟨_, isometry_mem g d⟩
    -- `ρ_q = ρ_{Ψ(x)}`, so `q = ±Ψ(x)`
    have eq (v : ℍ) (hv : v.re = 0) : Quaternions.RotationComputation.act q v =
        Quaternions.RotationComputation.act (Ψ x) v := by
      have h1 := psi_pi hΨ x (imag v)
      rw [hx, inv_star (psi_norm hΨ x.2)] at h1
      have h2 : toEuclideanLin (toEuclideanLin.symm g.toLinearMap : Matrix (Fin 3) (Fin 3) ℝ) (imag v) =
          rho q (imag v) := by rw [LinearEquiv.apply_symm_apply, hg]
      have h3 := (congrArg Dirac.pure h2).symm.trans h1
      rw [pure_rho, pure_imag hv] at h3
      exact h3
    rcases (Quaternions.RotationComputation.rotation.2.2.2 q (Ψ x) (S3_norm q)
      (psi_norm hΨ x.2)).1 eq with h | h
    · exact ⟨x, Subtype.ext h.symm⟩
    · refine ⟨negOne (by norm_num) * x, Subtype.ext ?_⟩
      change Ψ (-1 * x) = q
      rw [h]; simp
  exact ⟨Ψ, hΨ, MulEquiv.ofBijective φ ⟨inj, sur⟩, fun _ => rfl, psi_pi hΨ⟩

/-! ### Step 3: the map in dimension four -/

/-- `ℝ⁴` as the space of the quaternions, with the basis `1, i, j, k`. -/
def quat : E 4 ≃ₗᵢ[ℝ] ℍ := Quaternion.linearIsometryEquivTuple.symm

/-- The matrix of a vector. -/
def anti : ℍ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℍ where
  toFun v := !![0, v; -star v, 0]
  map_add' v w := by ext i j : 1; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c v := by ext i j : 1; fin_cases i <;> fin_cases j <;> simp

/-- The diagonal matrix with the entries `p, q`. -/
def dia (p q : ℍ) : Matrix (Fin 2) (Fin 2) ℍ := !![p, 0; 0, q]

lemma dia_mul (p q p' q' : ℍ) : dia p q * dia p' q' = dia (p * p') (q * q') := by
  simp [dia]

lemma anti_mul (v w : ℍ) : anti v * anti w = dia (-(v * star w)) (-(star v * w)) := by
  simp [dia, anti]

lemma dia_anti (p q v p' q' : ℍ) :
    dia p q * anti v * dia p' q' = !![0, p * v * q'; -(q * star v * p'), 0] := by
  simp [dia, anti, mul_assoc]

theorem theta_lift : ∃ Θ : C 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ,
    ∀ v, Θ (ι (negForm 4) v) = anti (quat v) := by
  obtain ⟨Θ, h⟩ := Universal.exists_lift (negForm 4) (anti ∘ₗ quat.toLinearEquiv.toLinearMap)
    fun v => by
      change anti (quat v) * anti (quat v) = _
      have n : normSq (quat v) = ‖v‖ ^ 2 := by
        rw [normSq_eq_norm_mul_self, quat.norm_map, sq]
      rw [anti_mul, Quaternion.self_mul_star, Quaternion.star_mul_self, n, negForm_apply]
      ext i j : 1
      fin_cases i <;> fin_cases j <;> simp [dia, Matrix.algebraMap_matrix_apply]
  exact ⟨Θ, h⟩

section Four
variable {Θ : C 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ} (hΘ : ∀ v, Θ (ι (negForm 4) v) = anti (quat v))
include hΘ

/-- A product of an even number of vectors is mapped to a diagonal matrix. For unit vectors the
entries have the length `1`. -/
lemma theta_word : ∀ l : List (E 4), Even l.length →
    ∃ p q, Θ (word l) = dia p q ∧ (Spin.Unit l → ‖p‖ = 1 ∧ ‖q‖ = 1)
  | [], _ => ⟨1, 1, by rw [word_nil, map_one]; ext i j : 1; fin_cases i <;> fin_cases j <;> simp [dia], by simp⟩
  | [v], h => by simp at h
  | v :: w :: l, h => by
    obtain ⟨p, q, e, u⟩ := theta_word l (by
      simp only [List.length_cons] at h; exact (Nat.even_add.1 (show Even (l.length + 2) from h)).2 even_two)
    refine ⟨-(quat v * star (quat w)) * p, -(star (quat v) * quat w) * q, ?_, fun ul => ?_⟩
    · rw [word_cons, word_cons, ← mul_assoc, map_mul, map_mul, hΘ, hΘ, anti_mul, e, dia_mul]
    · obtain ⟨hv, ul⟩ := unit_cons.1 ul
      obtain ⟨hw, ul⟩ := unit_cons.1 ul
      obtain ⟨hp, hq⟩ := u ul
      simp [norm_mul, hv, hw, hp, hq]

lemma theta_even {x : C 4} (h : x ∈ evenOdd (negForm 4) 0) : Θ x = dia (Θ x 0 0) (Θ x 1 1) := by
  have key : Θ x 0 1 = 0 ∧ Θ x 1 0 = 0 := by
    rw [Graded.evenOdd_eq_span] at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      obtain ⟨p, q, e, -⟩ := theta_word hΘ l ((ZMod.natCast_eq_zero_iff_even).1 hl)
      have e' : Θ (Graded.vecProd (negForm 4) l) = dia p q := e
      rw [e']; simp [dia]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [dia, key]

/-- The two diagonal entries. -/
def entries (Θ : C 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ) : C 4 →ₗ[ℝ] ℍ × ℍ where
  toFun x := (Θ x 0 0, Θ x 1 1)
  map_add' x y := by simp
  map_smul' c x := by simp

lemma four_bijective : Set.InjOn (entries Θ) (evenOdd (negForm 4) 0) ∧
    Function.Bijective ((entries Θ).domRestrict (evenOdd (negForm 4) 0)) := by
  refine even_injective (by norm_num) _
    (by rw [Module.finrank_prod, Quaternion.finrank_eq_four]; norm_num) ?_
  -- the image `R` of the even part is closed under sums and products
  let R : Submodule ℝ (ℍ × ℍ) := (evenOdd (negForm 4) 0).map (entries Θ)
  have mul {a b : ℍ × ℍ} (ha : a ∈ R) (hb : b ∈ R) : a * b ∈ R := by
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    refine ⟨x * y, by simpa using Graded.parts_mul (negForm 4) hx hy, ?_⟩
    have h : Θ (x * y) = dia (Θ x 0 0 * Θ y 0 0) (Θ x 1 1 * Θ y 1 1) := by
      rw [map_mul, theta_even hΘ hx, theta_even hΘ hy, dia_mul]; simp [dia]
    change (Θ (x * y) 0 0, Θ (x * y) 1 1) = _
    rw [h]; rfl
  -- the products with the vector `-1`
  have base (w : ℍ) : (star w, w) ∈ R := by
    refine ⟨word [quat.symm (-1), quat.symm w], word_even (by simp), ?_⟩
    have h : Θ (word [quat.symm (-1), quat.symm w]) = dia (star w) w := by
      rw [word_cons, word_cons, word_nil, mul_one, map_mul, hΘ, hΘ, anti_mul]; simp
    change (Θ _ 0 0, Θ _ 1 1) = _
    rw [h]; rfl
  have com (w z : ℍ) : ((0 : ℍ), w * z - z * w) ∈ R := by
    have h := R.sub_mem (mul (base w) (base z)) (base (z * w))
    simpa [star_mul] using h
  have one : ((0 : ℍ), (1 : ℍ)) ∈ R := by
    -- `ij - ji = 2k`, and `(2k)(2k) = -4`
    have h := com ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
    have h2 := R.smul_mem (-1 / 4 : ℝ) (mul h h)
    convert h2 using 1
    refine Prod.ext (by simp) ?_
    ext <;> norm_num
  have right (q : ℍ) : ((0 : ℍ), q) ∈ R := by simpa using mul one (base q)
  have left (p : ℍ) : (p, (0 : ℍ)) ∈ R := by simpa using R.sub_mem (base (star p)) (right (star p))
  rintro ⟨p, q⟩
  have h := R.add_mem (left p) (right q)
  rwa [Prod.mk_add_mk, add_zero, zero_add] at h

/-! ### Step 4: the group in dimension four -/

lemma theta_spin {x : C 4} (h : x ∈ SpinGroup 4) :
    ‖Θ x 0 0‖ = 1 ∧ ‖Θ x 1 1‖ = 1 := by
  obtain ⟨l, hl, ul, rfl⟩ := h
  obtain ⟨p, q, e, u⟩ := theta_word hΘ l hl
  rw [e]; exact u ul

/-- `π(x) = σ_{p,q}`. -/
lemma theta_pi (x : SpinGroup 4) (v : E 4) :
    quat (toEuclideanLin (pi 4 x : Matrix (Fin 4) (Fin 4) ℝ) v) =
      Θ x 0 0 * quat v * star (Θ x 1 1) := by
  have hx := theta_even hΘ (spin_even x.2)
  obtain ⟨hp, hq⟩ := theta_spin hΘ x.2
  have hi := theta_even hΘ (spin_even (x⁻¹).2)
  -- the matrix of `x⁻¹` has the entries `p̄, q̄`
  have inv : Θ ((x⁻¹ : SpinGroup 4) : C 4) = dia (star (Θ x 0 0)) (star (Θ x 1 1)) := by
    have one : Θ ((x⁻¹ : SpinGroup 4) : C 4) * Θ x = 1 := by
      rw [← map_mul, coe_inv, star_mul_self x.2, map_one]
    have two : Θ x * dia (star (Θ x 0 0)) (star (Θ x 1 1)) = 1 := by
      refine (congrArg (· * _) hx).trans ?_
      rw [dia_mul, (Quaternions.Four.sides hp).2, (Quaternions.Four.sides hq).2]
      ext i j : 1; fin_cases i <;> fin_cases j <;> simp [dia]
    exact left_inv_eq_right_inv one two
  have h := congrArg Θ (pi_apply x v)
  rw [hΘ, map_mul, map_mul, hΘ, inv, hx, dia_anti] at h
  simpa [anti, dia] using congrFun (congrFun h 0) 1

end Four

/-- `σ_{p,q}` is a rotation of `ℝ⁴`. -/
lemma sigma_rotation {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ φ : E 4 ≃ₗᵢ[ℝ] E 4, (∀ v, quat (φ v) = p * quat v * star q) ∧
      LinearMap.det φ.toLinearMap = 1 := by
  let A := Quaternions.Four.S p q hp hq
  let A' : ℍ ≃ₗᵢ[ℝ] ℍ := LinearIsometryEquiv.ofSurjective A
    (LinearMap.surjective_of_injective A.injective)
  refine ⟨(quat.trans A').trans quat.symm, fun v => quat.apply_symm_apply _, ?_⟩
  have e : ((quat.trans A').trans quat.symm).toLinearMap = quat.symm.toLinearEquiv.toLinearMap ∘ₗ
      A.toLinearMap ∘ₗ quat.symm.toLinearEquiv.symm.toLinearMap := rfl
  rw [e, LinearMap.det_conj]
  exact Quaternions.Four.detS hp hq

theorem part_b : ∃ Θ : C 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ,
    (∀ v, Θ (ι (negForm 4) v) = !![0, quat v; -star (quat v), 0]) ∧
    ∃ φ : SpinGroup 4 ≃* S3 × S3, (∀ x : SpinGroup 4, Θ x = !![((φ x).1 : ℍ), 0; 0, ((φ x).2 : ℍ)]) ∧
      ∀ (x : SpinGroup 4) (v : E 4),
        quat (toEuclideanLin (pi 4 x : Matrix (Fin 4) (Fin 4) ℝ) v) =
          ((φ x).1 : ℍ) * quat v * star ((φ x).2 : ℍ) := by
  obtain ⟨Θ, hΘ⟩ := theta_lift
  have pr (x y : SpinGroup 4) : Θ ((x * y : SpinGroup 4) : C 4) =
      dia (Θ x 0 0 * Θ y 0 0) (Θ x 1 1 * Θ y 1 1) := by
    rw [Submonoid.coe_mul, map_mul, theta_even hΘ (spin_even x.2), theta_even hΘ (spin_even y.2),
      dia_mul]; simp [dia]
  let φ : SpinGroup 4 →* S3 × S3 :=
    { toFun := fun x => (⟨Θ x 0 0, by simpa using (theta_spin hΘ x.2).1⟩,
        ⟨Θ x 1 1, by simpa using (theta_spin hΘ x.2).2⟩)
      map_one' := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))
      map_mul' := fun x y => Prod.ext (Subtype.ext (by
        change Θ ((x * y : SpinGroup 4) : C 4) 0 0 = _; rw [pr]; rfl)) (Subtype.ext (by
        change Θ ((x * y : SpinGroup 4) : C 4) 1 1 = _; rw [pr]; rfl)) }
  have inj : Function.Injective φ := fun x y h => by
    refine Subtype.ext ((four_bijective hΘ).1 (spin_even x.2) (spin_even y.2) ?_)
    exact Prod.ext (congrArg (fun a : S3 × S3 => (a.1 : ℍ)) h) (congrArg (fun a : S3 × S3 => (a.2 : ℍ)) h)
  have sur : Function.Surjective φ := by
    rintro ⟨p, q⟩
    obtain ⟨g, hg, d⟩ := sigma_rotation (S3_norm p) (S3_norm q)
    obtain ⟨x, hx⟩ := pi_surjective (n := 4) ⟨_, isometry_mem g d⟩
    obtain ⟨hp', hq'⟩ := theta_spin hΘ x.2
    -- `σ_{p,q} = σ_{p',q'}`, so the pairs agree up to a common sign
    have eq (v : ℍ) : (p : ℍ) * v * star (q : ℍ) = Θ x 0 0 * v * star (Θ x 1 1) := by
      have h1 := theta_pi hΘ x (quat.symm v)
      have h2 : toEuclideanLin (pi 4 x : Matrix (Fin 4) (Fin 4) ℝ) (quat.symm v) =
          g (quat.symm v) := by
        rw [hx]; exact LinearMap.congr_fun (LinearEquiv.apply_symm_apply _ _) _
      rw [h2, hg, quat.apply_symm_apply] at h1
      exact h1
    rcases (Quaternions.Four.four.2.2 p q _ _ (S3_norm p) (S3_norm q) hp' hq').1 eq with
      ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨x, Prod.ext (Subtype.ext h.symm) (Subtype.ext h'.symm)⟩
    · refine ⟨negOne (by norm_num) * x, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change Θ (-1 * x) 0 0 = p; rw [h]; simp
      · change Θ (-1 * x) 1 1 = q; rw [h']; simp
  exact ⟨Θ, hΘ, MulEquiv.ofBijective φ ⟨inj, sur⟩, fun x : SpinGroup 4 => theta_even hΘ (spin_even x.2),
    theta_pi hΘ⟩

/-- ring.clifford.exceptional.proof. Here `pure (v_1, v_2, v_3) = v_1 i + v_2 j + v_3 k`, `quat`
identifies `ℝ⁴` with `ℍ`, and `S3` is the group of the quaternions of length `1`.
(a) There is a homomorphism `Ψ : C_3 → ℍ` with `Ψ(v) = v`. It restricts to an isomorphism
`Spin(3) → S³`, and `π(x) v = Ψ(x) v Ψ(x)⁻¹`.
(b) There is a homomorphism `Θ : C_4 → M_2(ℍ)` with the stated values on vectors. On `Spin(4)` it
is diagonal with entries `p, q` in `S³`, the map `x ↦ (p, q)` is an isomorphism, and
`π(x) v = p v q̄`. -/
theorem exceptional :
    (∃ Ψ : C 3 →ₐ[ℝ] ℍ, (∀ v, Ψ (ι (negForm 3) v) = Dirac.pure v) ∧
      ∃ φ : SpinGroup 3 ≃* S3, (∀ x, (φ x : ℍ) = Ψ x) ∧
        ∀ (x : SpinGroup 3) (v : E 3),
          Dirac.pure (toEuclideanLin (pi 3 x : Matrix (Fin 3) (Fin 3) ℝ) v) =
            (φ x : ℍ) * Dirac.pure v * (φ x : ℍ)⁻¹) ∧
    (∃ Θ : C 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ,
      (∀ v, Θ (ι (negForm 4) v) = !![0, quat v; -star (quat v), 0]) ∧
      ∃ φ : SpinGroup 4 ≃* S3 × S3, (∀ x : SpinGroup 4, Θ x = !![((φ x).1 : ℍ), 0; 0, ((φ x).2 : ℍ)]) ∧
        ∀ (x : SpinGroup 4) (v : E 4),
          quat (toEuclideanLin (pi 4 x : Matrix (Fin 4) (Fin 4) ℝ) v) =
            ((φ x).1 : ℍ) * quat v * star ((φ x).2 : ℍ)) := ⟨part_a, part_b⟩

end
end Arche.Lessons.CliffordAlgebras.Exceptional
