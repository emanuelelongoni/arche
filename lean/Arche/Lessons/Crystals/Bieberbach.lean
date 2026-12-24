import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic

/-!
Bieberbach's first theorem. A motion of a Euclidean space is an affine isometry `x ↦ A x + a`; its
linear part is `lin γ = A` and its translation part is `γ 0 = a`. The proof is the one of Buser:
a commutator with an element that hardly turns turns still less and is shorter.
-/

noncomputable section

namespace Arche.Lessons.Crystals.Bieberbach

open Module Submodule Filter
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma mul_app (A B : V ≃ₗᵢ[ℝ] V) (x : V) : (A * B) x = A (B x) := rfl

lemma inv_apply_self' (A : V ≃ₗᵢ[ℝ] V) (x : V) : A⁻¹ (A x) = x := A.symm_apply_apply x

lemma apply_inv_self' (A : V ≃ₗᵢ[ℝ] V) (x : V) : A (A⁻¹ x) = x := A.apply_symm_apply x

/-! ### Motions -/

/-- The linear part of a motion, as a homomorphism. -/
def lin : (V ≃ᵃⁱ[ℝ] V) →* (V ≃ₗᵢ[ℝ] V) where
  toFun γ := γ.linearIsometryEquiv
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- The translation by `v`. -/
def tr (v : V) : V ≃ᵃⁱ[ℝ] V := AffineIsometryEquiv.constVAdd ℝ V v

@[simp] lemma tr_apply (v x : V) : tr v x = v + x := rfl

lemma apply_eq (γ : V ≃ᵃⁱ[ℝ] V) (x : V) : γ x = lin γ x + γ 0 := by
  have h : γ x = γ.linearIsometryEquiv x + γ 0 := by simpa using γ.map_vadd 0 x
  exact h

lemma motion_ext {γ δ : V ≃ᵃⁱ[ℝ] V} (h : lin γ = lin δ) (h0 : γ 0 = δ 0) : γ = δ := by
  ext x; rw [apply_eq γ, apply_eq δ, h, h0]

@[simp] lemma lin_tr (v : V) : lin (tr v) = 1 := by
  ext x
  have := apply_eq (tr v) x
  simp only [tr_apply, add_zero] at this
  rw [add_comm] at this
  simpa using (add_right_cancel this).symm

lemma eq_tr {γ : V ≃ᵃⁱ[ℝ] V} (h : lin γ = 1) : γ = tr (γ 0) :=
  motion_ext (by simp [h]) (by simp)

lemma mul_zero' (γ δ : V ≃ᵃⁱ[ℝ] V) : (γ * δ) 0 = γ 0 + lin γ (δ 0) := by
  rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, apply_eq γ, add_comm]

lemma inv_zero' (γ : V ≃ᵃⁱ[ℝ] V) : γ⁻¹ 0 = -((lin γ)⁻¹ (γ 0)) := by
  have h := mul_zero' γ⁻¹ γ
  rw [inv_mul_cancel, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma conj_tr (γ : V ≃ᵃⁱ[ℝ] V) (v : V) : γ * tr v * γ⁻¹ = tr (lin γ v) := by
  apply motion_ext
  · simp
  · rw [mul_zero', mul_zero', inv_zero']; simp

/-- A crystallographic group: a discrete and cocompact group of motions. -/
structure IsCrystallographic (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : Prop where
  discrete : ∀ r : ℝ, {γ | γ ∈ Γ ∧ ‖γ 0‖ ≤ r}.Finite
  cocompact : ∃ R : ℝ, ∀ x : V, ∃ γ ∈ Γ, dist x (γ 0) ≤ R

/-- The group `L` of the translations in `Γ`, as a group of vectors. -/
def lattice (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : AddSubgroup V where
  carrier := {v | tr v ∈ Γ}
  zero_mem' := by
    have : tr (0 : V) = 1 := by ext; simp
    simp [this, Γ.one_mem]
  add_mem' {v w} hv hw := by
    have : tr (v + w) = tr v * tr w := by ext; simp [add_assoc]
    simpa [this] using Γ.mul_mem hv hw
  neg_mem' {v} hv := by
    have : tr (-v) = (tr v)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]; ext; simp
    simpa [this] using Γ.inv_mem hv

lemma mem_lattice {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} {v : V} : v ∈ lattice Γ ↔ tr v ∈ Γ := Iff.rfl

/-- The point group `P`, the group of the linear parts. -/
def pointGroup (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : Subgroup (V ≃ₗᵢ[ℝ] V) := Γ.map lin

/-- The subgroup of `Γ` that consists of its translations. -/
def translations (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : Subgroup Γ := (lin.comp Γ.subtype).ker

instance (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : (translations Γ).Normal := MonoidHom.normal_ker _

lemma mem_translations {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} {γ : Γ} :
    γ ∈ translations Γ ↔ lin (γ : V ≃ᵃⁱ[ℝ] V) = 1 := Iff.rfl

/-- `P` maps the lattice to itself. -/
lemma pointGroup_maps {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} {A : V ≃ₗᵢ[ℝ] V} (hA : A ∈ pointGroup Γ)
    {v : V} (hv : v ∈ lattice Γ) : A v ∈ lattice Γ := by
  obtain ⟨γ, hγ, rfl⟩ := hA
  rw [mem_lattice, ← conj_tr]
  exact Γ.mul_mem (Γ.mul_mem hγ hv) (Γ.inv_mem hγ)

/-! ### The number `m(A)` -/

/-- `m(A)`, the greatest value of `|Ax - x|` for unit vectors `x`, as an operator norm. -/
def m (A : V ≃ₗᵢ[ℝ] V) : ℝ :=
  ‖(A.toContinuousLinearEquiv : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V‖

lemma m_nonneg (A : V ≃ₗᵢ[ℝ] V) : 0 ≤ m A := norm_nonneg _

lemma le_m (A : V ≃ₗᵢ[ℝ] V) (x : V) : ‖A x - x‖ ≤ m A * ‖x‖ :=
  ((A.toContinuousLinearEquiv : V →L[ℝ] V) - ContinuousLinearMap.id ℝ V).le_opNorm x

lemma m_le {A : V ≃ₗᵢ[ℝ] V} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖A x - x‖ ≤ c * ‖x‖) : m A ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc h

lemma eq_one_of_m {A : V ≃ₗᵢ[ℝ] V} (h : m A = 0) : A = 1 := by
  ext x
  have := le_m A x
  rw [h, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma m_one : m (1 : V ≃ₗᵢ[ℝ] V) = 0 :=
  le_antisymm (m_le le_rfl (by simp)) (m_nonneg _)

lemma le_m_inv (A : V ≃ₗᵢ[ℝ] V) (x : V) : ‖A⁻¹ x - x‖ ≤ m A * ‖x‖ := by
  have h := le_m A (A⁻¹ x)
  rwa [apply_inv_self', norm_sub_rev, LinearIsometryEquiv.norm_map] at h

open scoped commutatorElement in
/-- `m([A,B]) ≤ 2 m(A) m(B)`. -/
lemma m_commutator (A B : V ≃ₗᵢ[ℝ] V) : m ⁅A, B⁆ ≤ 2 * m A * m B := by
  have hA := m_nonneg A
  have hB := m_nonneg B
  refine m_le (by positivity) fun x => ?_
  obtain ⟨y, rfl⟩ := (B * A).surjective x
  have e : ⁅A, B⁆ ((B * A) y) = A (B y) := by
    rw [← mul_app, commutatorElement_def]
    have : A * B * A⁻¹ * B⁻¹ * (B * A) = A * B := by group
    rw [this]; rfl
  have e2 : A (B y) - B (A y)
      = (A (B y - y) - (B y - y)) - (B (A y - y) - (A y - y)) := by
    simp only [map_sub]; abel
  rw [e, LinearIsometryEquiv.norm_map, mul_app, e2]
  have h1 := (le_m A (B y - y)).trans (mul_le_mul_of_nonneg_left (le_m B y) hA)
  have h2 := (le_m B (A y - y)).trans (mul_le_mul_of_nonneg_left (le_m A y) hB)
  have h3 := norm_sub_le (A (B y - y) - (B y - y)) (B (A y - y) - (A y - y))
  linarith

variable [FiniteDimensional ℝ V]

/-- The orthogonal maps form a bounded set, so finitely many classes suffice in which any two
members satisfy `m(A B⁻¹) ≤ ε`. -/
lemma classes {ε : ℝ} (hε : 0 < ε) : ∃ (F : Set (V →L[ℝ] V)) (c : (V ≃ₗᵢ[ℝ] V) → V →L[ℝ] V),
    F.Finite ∧ (∀ A, c A ∈ F) ∧ ∀ A B, c A = c B → m (A * B⁻¹) ≤ ε := by
  have tb := (isCompact_closedBall (0 : V →L[ℝ] V) 1).totallyBounded
  obtain ⟨F, hF, hc⟩ := Metric.totallyBounded_iff.1 tb (ε / 2) (by positivity)
  have key (A : V ≃ₗᵢ[ℝ] V) : ∃ y ∈ F,
      dist (A.toContinuousLinearEquiv : V →L[ℝ] V) y < ε / 2 := by
    have : (A.toContinuousLinearEquiv : V →L[ℝ] V) ∈ Metric.closedBall 0 1 := by
      rw [mem_closedBall_zero_iff]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    simpa using hc this
  choose c hc hd using key
  refine ⟨F, c, hF, hc, fun A B h => m_le hε.le fun x => ?_⟩
  have e : (A * B⁻¹) x - x = ((A.toContinuousLinearEquiv : V →L[ℝ] V)
      - (B.toContinuousLinearEquiv : V →L[ℝ] V)) (B⁻¹ x) := by
    have : B (B⁻¹ x) = x := by
      exact apply_inv_self' B x
    change A (B⁻¹ x) - x = A (B⁻¹ x) - B (B⁻¹ x)
    rw [this]
  rw [e]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  gcongr
  rw [← dist_eq_norm]
  have h1 := hd A
  have h2 := hd B
  rw [← h, dist_comm] at h2
  linarith [dist_triangle (A.toContinuousLinearEquiv : V →L[ℝ] V) (c A)
    (B.toContinuousLinearEquiv : V →L[ℝ] V)]

/-! ### Step 1 -/

/-- Step 1: long motions in every direction that hardly turn. The directions are compared by the
distance of the unit vectors, in the form `‖b - ‖b‖ u‖ ≤ ε ‖b‖`. -/
lemma step1 {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) {u : V} (hu : ‖u‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Γ, β 0 ≠ 0 ∧ m (lin β) ≤ ε ∧ ‖β 0 - ‖β 0‖ • u‖ ≤ ε * ‖β 0‖ := by
  obtain ⟨R, hR⟩ := hΓ.cocompact
  choose β hβ hd using fun k : ℕ => hR ((k : ℝ) • u)
  obtain ⟨F, c, hF, hc, hm⟩ := classes (V := V) hε
  -- infinitely many `β j` lie in one class
  have : Finite F := hF
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber fun k : ℕ => (⟨c (lin (β k)), hc _⟩ : F)
  have hinf : {k : ℕ | c (lin (β k)) = y}.Infinite := by
    rw [← Set.infinite_coe_iff]
    convert hy using 3
    ext k; simp [Subtype.ext_iff]
  obtain ⟨i, hi⟩ := hinf.nonempty
  set K := R + ‖β i 0‖ with hK
  have hR0 : 0 ≤ R := dist_nonneg.trans (hd 0)
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨j, hj, hjl⟩ := hinf.exists_gt ⌈K + 1 + 2 * K / ε⌉₊
  have hjl : K + 1 + 2 * K / ε < j := (Nat.le_ceil _).trans_lt (by exact_mod_cast hjl)
  have hq : 0 ≤ 2 * K / ε := by positivity
  refine ⟨β j * (β i)⁻¹, Γ.mul_mem (hβ j) (Γ.inv_mem (hβ i)), ?_⟩
  set b := (β j * (β i)⁻¹) 0 with hb
  have hbK : ‖b - (j : ℝ) • u‖ ≤ K := by
    have e : b - (j : ℝ) • u = -((j : ℝ) • u - β j 0) - lin (β j) ((lin (β i))⁻¹ (β i 0)) := by
      rw [hb, mul_zero', inv_zero', map_neg]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, ← dist_eq_norm, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    linarith [hd j]
  have hju : ‖(j : ℝ) • u‖ = j := by simp [norm_smul, hu]
  have hn : |‖b‖ - j| ≤ K := by
    rw [← hju]; exact (abs_norm_sub_norm_le _ _).trans hbK
  have hn' := abs_le.1 hn
  have hbpos : 2 * K / ε < ‖b‖ := by linarith [hn'.1]
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rw [h, norm_zero] at hbpos; linarith
  · rw [map_mul, map_inv]; exact hm _ _ (hj.trans hi.symm)
  · have e : b - ‖b‖ • u = (b - (j : ℝ) • u) - (‖b‖ - j) • u := by rw [sub_smul]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
    rw [div_lt_iff₀ hε] at hbpos
    linarith

/-! ### Step 2 -/

/-- On a subspace the greatest value of `|Ax - x|` for unit vectors is attained. -/
lemma attained (A : V ≃ₗᵢ[ℝ] V) (W : Submodule ℝ V) : ∃ c : ℝ, 0 ≤ c ∧
    (∀ x ∈ W, ‖A x - x‖ ≤ c * ‖x‖) ∧ (c = 0 ∨ ∃ x ∈ W, ‖x‖ = 1 ∧ ‖A x - x‖ = c) := by
  by_cases hW : ∃ x ∈ W, ‖x‖ = 1
  · have hc : IsCompact ((W : Set V) ∩ Metric.sphere 0 1) :=
      (isCompact_sphere 0 1).inter_left W.isClosed_of_finiteDimensional
    have hf : Continuous fun x => ‖A x - x‖ := (A.continuous.sub continuous_id).norm
    obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn
      (by obtain ⟨x, h, h1⟩ := hW; exact ⟨x, h, by simpa using h1⟩) hf.continuousOn
    refine ⟨_, norm_nonneg (A x - x), fun y hy => ?_, Or.inr ⟨x, hx.1, by simpa using hx.2, rfl⟩⟩
    rcases eq_or_ne y 0 with rfl | h0
    · simp
    have hn : 0 < ‖y‖ := norm_pos_iff.2 h0
    have := hmax (a := ‖y‖⁻¹ • y) ⟨W.smul_mem _ hy, by simp [norm_smul, hn.ne']⟩
    simp only [Set.mem_ofPred_eq, map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm] at this
    rwa [inv_mul_le_iff₀ hn, mul_comm] at this
  · refine ⟨0, le_rfl, fun y hy => ?_, Or.inl rfl⟩
    rcases eq_or_ne y 0 with rfl | h0
    · simp
    exact absurd ⟨‖y‖⁻¹ • y, W.smul_mem _ hy, by simp [norm_smul, norm_ne_zero_iff.2 h0]⟩ hW

/-- The eigenvectors of `2 - A - Aᵀ` for the eigenvalue `m²`. -/
def E (A : V ≃ₗᵢ[ℝ] V) (μ : ℝ) : Submodule ℝ V where
  carrier := {x | x + x - A x - A⁻¹ x = μ ^ 2 • x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add, smul_add] at *
    rw [← hx, ← hy]; abel
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, map_smul] at *
    rw [smul_comm, ← hx]; simp only [smul_sub, smul_add]

omit [FiniteDimensional ℝ V] in
lemma inner_quad (A : V ≃ₗᵢ[ℝ] V) (x : V) :
    ⟪x + x - A x - A⁻¹ x, x⟫_ℝ = ‖A x - x‖ ^ 2 := by
  have h : ⟪A⁻¹ x, x⟫_ℝ = ⟪A x, x⟫_ℝ := by
    rw [← A.inner_map_map, apply_inv_self', real_inner_comm]
  rw [norm_sub_sq_real, A.norm_map, inner_sub_left, inner_sub_left, inner_add_left, h,
    real_inner_self_eq_norm_sq]
  ring

omit [FiniteDimensional ℝ V] in
lemma norm_of_mem_E {A : V ≃ₗᵢ[ℝ] V} {μ : ℝ} (hμ : 0 ≤ μ) {x : V} (hx : x ∈ E A μ) :
    ‖A x - x‖ = μ * ‖x‖ := by
  have h := inner_quad A x
  rw [show x + x - A x - A⁻¹ x = μ ^ 2 • x from hx, inner_smul_left,
    real_inner_self_eq_norm_sq] at h
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← h]; simp [mul_pow]

omit [FiniteDimensional ℝ V] in
lemma mem_E_of_norm {A : V ≃ₗᵢ[ℝ] V} {x : V} (hx : ‖A x - x‖ = m A * ‖x‖) : x ∈ E A (m A) := by
  change x + x - A x - A⁻¹ x = m A ^ 2 • x
  set T := x + x - A x - A⁻¹ x with hT
  have h1 : ⟪T, x⟫_ℝ = m A ^ 2 * ‖x‖ ^ 2 := by rw [hT, inner_quad, hx, mul_pow]
  have h2 : ‖T‖ ≤ m A ^ 2 * ‖x‖ := by
    have e : T = A⁻¹ (A x - x) - (A x - x) := by rw [map_sub, inv_apply_self', hT]; abel
    rw [e]
    refine (le_m_inv A _).trans ?_
    rw [hx]; exact le_of_eq (by ring)
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  rw [norm_sub_sq_real, inner_smul_right, h1, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have := pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith

omit [FiniteDimensional ℝ V] in
lemma E_map {A : V ≃ₗᵢ[ℝ] V} {μ : ℝ} {x : V} (hx : x ∈ E A μ) : A x ∈ E A μ := by
  change A x + A x - A (A x) - A⁻¹ (A x) = μ ^ 2 • A x
  rw [← map_smul, ← show x + x - A x - A⁻¹ x = μ ^ 2 • x from hx, inv_apply_self']
  simp only [map_sub, map_add, apply_inv_self']

omit [FiniteDimensional ℝ V] in
lemma E_inv {A : V ≃ₗᵢ[ℝ] V} {μ : ℝ} {x : V} (hx : x ∈ E A μ) : A⁻¹ x ∈ E A μ := by
  change A⁻¹ x + A⁻¹ x - A (A⁻¹ x) - A⁻¹ (A⁻¹ x) = μ ^ 2 • A⁻¹ x
  rw [← map_smul, ← show x + x - A x - A⁻¹ x = μ ^ 2 • x from hx, apply_inv_self']
  simp only [map_sub, map_add, inv_apply_self']

omit [FiniteDimensional ℝ V] in
lemma E_orth {A : V ≃ₗᵢ[ℝ] V} {μ : ℝ} {x : V} (hx : x ∈ (E A μ)ᗮ) : A x ∈ (E A μ)ᗮ := by
  rw [mem_orthogonal] at *
  intro y hy
  rw [← apply_inv_self' A y, A.inner_map_map]
  exact hx _ (E_inv hy)

/-- The two parts of `(A - 1) b`. -/
lemma proj_map (A : V ≃ₗᵢ[ℝ] V) (μ : ℝ) (b : V) :
    (E A μ).starProjection (A b - b)
      = A ((E A μ).starProjection b) - (E A μ).starProjection b := by
  rw [map_sub]
  congr 1
  refine eq_starProjection_of_mem_of_inner_eq_zero (E_map (starProjection_apply_mem _ _)) ?_
  intro w hw
  rw [← map_sub, real_inner_comm]
  exact (mem_orthogonal _ _).1 (E_orth (sub_starProjection_mem_orthogonal b)) w hw


omit [FiniteDimensional ℝ V] in
/-- In a discrete group there is a shortest element with a given property. -/
lemma shortest {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ)
    (p : (V ≃ᵃⁱ[ℝ] V) → Prop) (h : ∃ γ ∈ Γ, p γ) :
    ∃ γ ∈ Γ, p γ ∧ ∀ δ ∈ Γ, p δ → ‖γ 0‖ ≤ ‖δ 0‖ := by
  obtain ⟨γ₀, h₀, hp₀⟩ := h
  have hf : {γ | (γ ∈ Γ ∧ ‖γ 0‖ ≤ ‖γ₀ 0‖) ∧ p γ}.Finite :=
    (hΓ.discrete ‖γ₀ 0‖).subset fun γ hγ => hγ.1
  obtain ⟨γ, hγ, hm⟩ := Set.exists_min_image _ (fun γ : V ≃ᵃⁱ[ℝ] V => ‖γ 0‖) hf
    ⟨γ₀, ⟨h₀, le_rfl⟩, hp₀⟩
  refine ⟨γ, hγ.1.1, hγ.2, fun δ hδ hp => ?_⟩
  by_cases hle : ‖δ 0‖ ≤ ‖γ₀ 0‖
  · exact hm δ ⟨⟨hδ, hle⟩, hp⟩
  · exact hγ.1.2.trans (not_le.1 hle).le

omit [FiniteDimensional ℝ V] in
open scoped commutatorElement in
/-- The translation part of `[α, β]` is `(A - 1) b + r`. -/
lemma commutator_zero (α β : V ≃ᵃⁱ[ℝ] V) :
    ⁅α, β⁆ 0 = (lin α (β 0) - β 0) + ((β 0 - ⁅lin α, lin β⁆ (β 0))
      + lin α ((lin α)⁻¹ (α 0) - lin β ((lin α)⁻¹ (α 0)))) := by
  rw [commutatorElement_def, commutatorElement_def]
  simp only [mul_zero', inv_zero', map_mul, map_inv, mul_app, map_neg, map_sub, apply_inv_self']
  abel

open scoped commutatorElement in
/-- Step 2: elements that turn little do not turn at all. -/
lemma step2 {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) {α₀ : V ≃ᵃⁱ[ℝ] V}
    (h₀ : α₀ ∈ Γ) (hm₀ : m (lin α₀) ≤ 1 / 2) : lin α₀ = 1 := by
  by_contra hne
  obtain ⟨α, hα, ⟨hpos, hhalf⟩, hmin⟩ := shortest hΓ (fun γ => 0 < m (lin γ) ∧ m (lin γ) ≤ 1 / 2)
    ⟨α₀, h₀, (m_nonneg _).lt_of_ne fun h => hne (eq_one_of_m h.symm), hm₀⟩
  set A := lin α with hA
  set μ := m A with hμ
  -- a unit vector in `E`
  obtain ⟨u, huE, hu⟩ : ∃ u ∈ E A μ, ‖u‖ = 1 := by
    obtain ⟨c, hc, hle, hatt⟩ := attained A ⊤
    have hμc : μ ≤ c := m_le hc fun x => hle x mem_top
    rcases hatt with h | ⟨u, -, hu, hc'⟩
    · linarith
    · refine ⟨u, mem_E_of_norm (le_antisymm (le_m A u) ?_), hu⟩
      rw [hc', hu, mul_one]; exact hμc
  -- the greatest value `μ'` on the orthogonal complement is smaller
  obtain ⟨μ', hμ'0, hle', hatt'⟩ := attained A (E A μ)ᗮ
  have hμ' : μ' < μ := by
    rcases hatt' with h | ⟨x, hx, hx1, hc⟩
    · rwa [h]
    · have h1 : μ' ≤ μ := by simpa [hx1, hc] using le_m A x
      refine h1.lt_of_ne fun h => ?_
      have hxE : x ∈ E A μ := mem_E_of_norm (by rw [hc, h, hx1, mul_one])
      have := (mem_orthogonal _ _).1 hx x hxE
      rw [real_inner_self_eq_norm_sq, hx1] at this
      norm_num at this
  set P := (E A μ).starProjection with hP
  have pyth (b : V) : ‖b‖ ^ 2 = ‖P b‖ ^ 2 + ‖b - P b‖ ^ 2 := by
    rw [norm_sq_eq_add_norm_sq_starProjection b (E A μ), starProjection_orthogonal_val]
  have hPle (b : V) : ‖P b‖ ≤ ‖b‖ := norm_starProjection_apply_le _ b
  have hQle (b : V) : ‖b - P b‖ ≤ ‖b‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [pyth b, sq_nonneg ‖P b‖])
  -- a shortest `β` with `(*)`
  obtain ⟨β, hβ, ⟨hb, hB⟩, hβmin⟩ := shortest hΓ
    (fun β => ‖β 0 - P (β 0)‖ < ‖P (β 0)‖ ∧ m (lin β) ≤ (μ - μ') / 8) (by
      obtain ⟨β, hβ, hβ0, hmβ, hd⟩ := step1 hΓ hu (ε := (μ - μ') / 8) (by linarith)
      refine ⟨β, hβ, ?_, hmβ⟩
      have hn : 0 < ‖β 0‖ := norm_pos_iff.2 hβ0
      have h1 : ‖β 0 - P (β 0)‖ ≤ 1 / 2 * ‖β 0‖ := by
        have hPu : P (‖β 0‖ • u) = ‖β 0‖ • u :=
          starProjection_eq_self_iff.2 (smul_mem _ _ huE)
        have := hQle (β 0 - ‖β 0‖ • u)
        rw [map_sub, hPu, sub_sub_sub_cancel_right] at this
        exact (this.trans hd).trans
          (mul_le_mul_of_nonneg_right (by linarith) hn.le)
      refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [pyth (β 0), pow_pos hn 2])
  set B := lin β with hBdef
  set b := β 0 with hbdef
  have hPb : 0 < ‖P b‖ := (norm_nonneg _).trans_lt hb
  have hb2 : ‖b‖ < 2 * ‖P b‖ := by
    refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have := pow_lt_pow_left₀ hb (norm_nonneg _) two_ne_zero
    nlinarith [pyth b]
  have hbpos : 0 < ‖b‖ := hPb.trans_le (hPle b)
  have hBn := m_nonneg B
  have hCB : m ⁅A, B⁆ ≤ m B := (m_commutator A B).trans (by nlinarith)
  -- the rest `r` is small
  set a := α 0 with hadef
  set r := (b - ⁅A, B⁆ b) + A (A⁻¹ a - B (A⁻¹ a)) with hr
  have hrle : ‖r‖ ≤ (μ - μ') / 4 * ‖b‖ := by
    have h1 : ‖b - ⁅A, B⁆ b‖ ≤ m B * ‖b‖ := by
      rw [norm_sub_rev]; exact (le_m _ b).trans (by gcongr)
    have h2 : ‖A (A⁻¹ a - B (A⁻¹ a))‖ ≤ m B * ‖b‖ := by
      rw [A.norm_map, norm_sub_rev]
      refine (le_m _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      rcases hBn.eq_or_lt with h | h
      · rw [← h]; simp
      · gcongr; exact hmin β hβ ⟨h, by change m B ≤ 1 / 2; linarith⟩
    refine (norm_add_le _ _).trans ?_
    nlinarith
  -- the commutator again satisfies `(*)`
  have e1 : ⁅α, β⁆ 0 = (A b - b) + r := commutator_zero α β
  have hin : ⁅α, β⁆ ∈ Γ := by
    rw [commutatorElement_def]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hα hβ) (Γ.inv_mem hα)) (Γ.inv_mem hβ)
  have hP1 : P (⁅α, β⁆ 0) = (A (P b) - P b) + P r := by rw [e1, map_add, hP, proj_map]
  have hQ1 : ⁅α, β⁆ 0 - P (⁅α, β⁆ 0) = (A (b - P b) - (b - P b)) + (r - P r) := by
    rw [hP1, e1, map_sub]; abel
  have hlow : μ * ‖P b‖ - ‖r‖ ≤ ‖P (⁅α, β⁆ 0)‖ := by
    rw [hP1, ← norm_of_mem_E hpos.le (starProjection_apply_mem (E A μ) b)]
    have := norm_sub_le ((A (P b) - P b) + P r) (P r)
    rw [add_sub_cancel_right] at this
    linarith [hPle r]
  have hup : ‖⁅α, β⁆ 0 - P (⁅α, β⁆ 0)‖ ≤ μ' * ‖b - P b‖ + ‖r‖ := by
    rw [hQ1]
    exact (norm_add_le _ _).trans
      (add_le_add (hle' _ (sub_starProjection_mem_orthogonal b)) (hQle r))
  have hstar : ‖b‖ ≤ ‖⁅α, β⁆ 0‖ := by
    refine hβmin _ hin ⟨?_, ?_⟩
    · have : μ' * ‖b - P b‖ ≤ μ' * ‖P b‖ := by gcongr
      nlinarith
    · rw [map_commutatorElement]; exact hCB.trans hB
  -- but it is shorter
  have : ‖⁅α, β⁆ 0‖ ≤ μ * ‖b‖ + ‖r‖ := by
    rw [e1]; exact (norm_add_le _ _).trans (by gcongr; exact le_m A b)
  nlinarith

/-! ### Step 3: the lattice -/

/-- The lattice as a `ℤ`-submodule. -/
def latticeZ (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : Submodule ℤ V := (lattice Γ).toIntSubmodule

omit [FiniteDimensional ℝ V] in
lemma lattice_finite {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) (r : ℝ) :
    {v | v ∈ lattice Γ ∧ ‖v‖ ≤ r}.Finite := by
  refine Set.Finite.of_finite_image ((hΓ.discrete r).subset (t := tr '' _) ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hv.1, by simpa using hv.2⟩
  · intro v _ w _ h
    simpa using congrArg (fun γ : V ≃ᵃⁱ[ℝ] V => γ 0) h

/-- `L` contains a basis of the space. -/
lemma lattice_span {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) :
    span ℝ (lattice Γ : Set V) = ⊤ := by
  classical
  let u := stdOrthonormalBasis ℝ V
  -- independent families form an open set
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := V) (ι := Fin (finrank ℝ V))) u
    u.toBasis.linearIndependent
  have hε : 0 < min (δ / 2) (1 / 2) := by positivity
  choose β hβ h0 hm hd using fun i => step1 hΓ (u.orthonormal.1 i) hε
  have hL (i) : β i 0 ∈ lattice Γ := by
    have := eq_tr (step2 hΓ (hβ i) ((hm i).trans (min_le_right _ _)))
    rw [mem_lattice, ← this]; exact hβ i
  have hli : LinearIndependent ℝ fun i => ‖β i 0‖⁻¹ • β i 0 := by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    have hn : 0 < ‖β i 0‖ := norm_pos_iff.2 (h0 i)
    have e : ‖β i 0‖⁻¹ • β i 0 - u i = ‖β i 0‖⁻¹ • (β i 0 - ‖β i 0‖ • u i) := by
      rw [smul_sub, inv_smul_smul₀ hn.ne']
    rw [dist_eq_norm, e, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ hn, mul_comm]
    refine (hd i).trans_lt (mul_lt_mul_of_pos_right ?_ hn)
    linarith [min_le_left (δ / 2) (1 / 2)]
  have hs := hli.span_eq_top_of_card_eq_finrank' (by simp)
  rw [eq_top_iff, ← hs, span_le]
  rintro _ ⟨i, rfl⟩
  exact smul_mem _ _ (subset_span (hL i))

omit [FiniteDimensional ℝ V] in
lemma discreteTopology {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) :
    DiscreteTopology (latticeZ Γ) := by
  by_cases h : ∃ v ∈ lattice Γ, v ≠ 0
  · obtain ⟨v, hv, h0⟩ := h
    obtain ⟨γ, hγ, ⟨hγ1, hγ0⟩, hmin⟩ := shortest hΓ (fun γ => lin γ = 1 ∧ γ 0 ≠ 0)
      ⟨tr v, hv, by simp, by simpa using h0⟩
    refine DiscreteTopology.of_forall_le_norm (norm_pos_iff.2 hγ0) fun x hx => ?_
    simpa using hmin (tr (x : V)) x.2 ⟨by simp, by simpa using hx⟩
  · push Not at h
    have : Subsingleton (latticeZ Γ) :=
      ⟨fun x y => Subtype.ext ((h _ x.2).trans (h _ y.2).symm)⟩
    infer_instance

/-- Step 3, part (a): the lattice has a basis over `ℤ` that is a basis of the space. -/
lemma step3 {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) {n : ℕ}
    (hn : finrank ℝ V = n) : ∃ (b : Basis (Fin n) ℝ V) (b' : Basis (Fin n) ℤ (latticeZ Γ)),
      ∀ i, (b' i : V) = b i := by
  have := discreteTopology hΓ
  have : IsZLattice ℝ (latticeZ Γ) := ⟨lattice_span hΓ⟩
  have := ZLattice.module_free ℝ (latticeZ Γ)
  have := ZLattice.module_finite ℝ (latticeZ Γ)
  let b' : Basis (Fin n) ℤ (latticeZ Γ) :=
    Module.finBasisOfFinrankEq ℤ _ ((ZLattice.rank ℝ (latticeZ Γ)).trans hn)
  exact ⟨b'.ofZLatticeBasis ℝ (latticeZ Γ), b', fun i => (b'.ofZLatticeBasis_apply ..).symm⟩

/-! ### Step 4: the point group -/

lemma pointGroup_finite {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) :
    Finite (pointGroup Γ) := by
  obtain ⟨F, c, hF, hc, hm⟩ := classes (V := V) (ε := 1 / 2) (by norm_num)
  have : Finite F := hF
  refine Finite.of_injective (fun A : pointGroup Γ => (⟨c A, hc _⟩ : F)) fun A B h => ?_
  have h1 := hm A B (congrArg Subtype.val h)
  obtain ⟨γ, hγ, e⟩ := (pointGroup Γ).mul_mem A.2 ((pointGroup Γ).inv_mem B.2)
  rw [← e] at h1
  have := step2 hΓ hγ h1
  rw [e] at this
  exact Subtype.ext (mul_inv_eq_one.1 this)

/-- An orthogonal map that is trivial on the lattice is trivial. -/
lemma faithful {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) {A : V ≃ₗᵢ[ℝ] V}
    (h : ∀ v ∈ lattice Γ, A v = v) : A = 1 := by
  ext x
  have hx : x ∈ span ℝ (lattice Γ : Set V) := by rw [lattice_span hΓ]; trivial
  exact LinearMap.eqOn_span (f := (A.toLinearEquiv : V →ₗ[ℝ] V)) (g := LinearMap.id) h hx

/-- The action of the point group on the lattice. -/
def act (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : pointGroup Γ →* Module.End ℤ (latticeZ Γ) where
  toFun A :=
    { toFun := fun v => ⟨(A : V ≃ₗᵢ[ℝ] V) v, pointGroup_maps A.2 v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun k v => Subtype.ext (map_zsmul (A : V ≃ₗᵢ[ℝ] V) k (v : V)) }
  map_one' := rfl
  map_mul' _ _ := rfl

/-! ### Step 5: the lattice is determined by the group -/

lemma translations_finiteIndex {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) :
    (translations Γ).FiniteIndex := by
  have : Finite (lin.comp Γ.subtype).range := by
    have e : (lin.comp Γ.subtype).range = pointGroup Γ := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]; rfl
    rw [e]; exact pointGroup_finite hΓ
  exact Subgroup.finiteIndex_ker _

omit [FiniteDimensional ℝ V] in
lemma translations_comm {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} :
    ∀ x ∈ translations Γ, ∀ y ∈ translations Γ, x * y = y * x := by
  intro x hx y hy
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, eq_tr (mem_translations.1 hx),
    eq_tr (mem_translations.1 hy)]
  ext z; simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, tr_apply]; abel

/-- Step 5, part (d). -/
lemma step5 {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) (M : Subgroup Γ)
    (hf : M.FiniteIndex) (hc : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x) : M ≤ translations Γ := by
  intro γ hγ
  refine faithful hΓ fun v hv => ?_
  -- a multiple of `v` lies in `M`
  obtain ⟨k, hk, -, hkM⟩ := M.exists_pow_mem_of_index_ne_zero hf.index_ne_zero ⟨tr v, hv⟩
  have hpow (j : ℕ) : (tr v) ^ j = tr (j • v) := by
    induction j with
    | zero => ext; simp
    | succ j ih => rw [pow_succ, ih, succ_nsmul]; ext; simp [add_assoc]
  have h := congrArg (fun δ : Γ => (δ : V ≃ᵃⁱ[ℝ] V) 0) (hc γ hγ _ hkM)
  simp only [Subgroup.coe_mul, Subgroup.coe_pow, hpow, mul_zero', tr_apply, add_zero, lin_tr,
    LinearIsometryEquiv.coe_one, id] at h
  have h2 : k • lin (γ : V ≃ᵃⁱ[ℝ] V) v = k • v := by
    rw [← map_nsmul]; rw [add_comm] at h; exact add_right_cancel h
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h2
  exact smul_right_injective V (Nat.cast_ne_zero (R := ℝ).2 hk.ne') h2

omit [FiniteDimensional ℝ V] in
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] in
lemma translations_map_le {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} [FiniteDimensional ℝ V]
    (hΓ : IsCrystallographic Γ)
    {Δ : Subgroup (W ≃ᵃⁱ[ℝ] W)} (hΔ : IsCrystallographic Δ) (φ : Γ ≃* Δ) :
    (translations Γ).map φ.toMonoidHom ≤ translations Δ := by
  have := translations_finiteIndex hΓ
  refine step5 hΔ _ ⟨?_⟩ ?_
  · rw [Subgroup.index_map_of_bijective φ.bijective]; exact this.index_ne_zero
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, translations_comm x hx y hy]

/-- grp.crystal.bieberbach.proof. Let `Γ` be a crystallographic group of a Euclidean space of
dimension `n`, with the lattice `L` and the point group `P`.
(a) `L` has a basis over `ℤ` that is a basis of the space, and `L ≅ ℤⁿ`.
(b) `P` is finite, and `Γ/L ≅ P`.
(c) `P` acts faithfully on `L`, and the matrices of this action embed `P` into `GL_n(ℤ)`.
(d) `L` is an abelian normal subgroup of finite index and contains every other one, and every
isomorphism of crystallographic groups carries the lattice to the lattice. -/
theorem bieberbach {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hn : finrank ℝ V = n)
    {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hΓ : IsCrystallographic Γ) :
    (∃ b : Basis (Fin n) ℝ V, (∀ v, v ∈ lattice Γ ↔ v ∈ span ℤ (Set.range b)) ∧
      Nonempty (lattice Γ ≃+ (Fin n → ℤ)) ∧
      ∃ f : pointGroup Γ →* GL (Fin n) ℤ, Function.Injective f ∧
        ∀ (A : pointGroup Γ) (j : Fin n),
          (A : V ≃ₗᵢ[ℝ] V) (b j) = ∑ i, (f A : Matrix (Fin n) (Fin n) ℤ) i j • b i) ∧
    (Finite (pointGroup Γ) ∧ Finite (Γ ⧸ translations Γ) ∧
      Nonempty (Γ ⧸ translations Γ ≃* pointGroup Γ)) ∧
    (∀ A ∈ pointGroup Γ, (∀ v ∈ lattice Γ, A v ∈ lattice Γ) ∧
      ((∀ v ∈ lattice Γ, A v = v) → A = 1)) ∧
    ((translations Γ).FiniteIndex ∧ (∀ x ∈ translations Γ, ∀ y ∈ translations Γ, x * y = y * x) ∧
      ∀ M : Subgroup Γ, M.Normal → M.FiniteIndex → (∀ x ∈ M, ∀ y ∈ M, x * y = y * x) →
        M ≤ translations Γ) ∧
    (∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      {Δ : Subgroup (W ≃ᵃⁱ[ℝ] W)}, IsCrystallographic Δ → ∀ φ : Γ ≃* Δ,
        (translations Γ).map φ.toMonoidHom = translations Δ) := by
  refine ⟨?_, ?_, fun A hA => ⟨fun v => pointGroup_maps hA, faithful hΓ⟩,
    ⟨translations_finiteIndex hΓ, translations_comm, fun M _ => step5 hΓ M⟩, ?_⟩
  · obtain ⟨b, b', hb⟩ := step3 hΓ hn
    refine ⟨b, fun v => ?_, ⟨b'.equivFun.toAddEquiv⟩, ?_⟩
    · have : span ℤ (Set.range b) = latticeZ Γ := by
        have h1 : Set.range b = (latticeZ Γ).subtype '' Set.range b' := by
          rw [← Set.range_comp]; exact congrArg _ (funext fun i => (hb i).symm)
        rw [h1, ← map_span, b'.span_eq, Submodule.map_top, range_subtype]
      rw [this]; rfl
    · let g : pointGroup Γ →* Matrix (Fin n) (Fin n) ℤ :=
        (LinearMap.toMatrixAlgEquiv b').toAlgHom.toMonoidHom.comp (act Γ)
      have hg (A : pointGroup Γ) (j : Fin n) :
          (A : V ≃ₗᵢ[ℝ] V) (b j) = ∑ i, g A i j • b i := by
        have h := b'.sum_repr (act Γ A (b' j))
        have h2 := congrArg (Subtype.val) h
        rw [Submodule.coe_sum] at h2
        simp only [← hb]
        refine h2.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
        simp [g, LinearMap.toMatrixAlgEquiv_apply]
      refine ⟨g.toHomUnits, fun A B h => ?_, hg⟩
      have h : g A = g B := congrArg Units.val h
      apply Subtype.ext
      have := b.ext (f₁ := ((A : V ≃ₗᵢ[ℝ] V).toLinearEquiv : V →ₗ[ℝ] V))
        (f₂ := ((B : V ≃ₗᵢ[ℝ] V).toLinearEquiv : V →ₗ[ℝ] V))
        (fun j => (hg A j).trans (by rw [h]; exact (hg B j).symm))
      ext x; exact LinearMap.congr_fun this x
  · have hfin := pointGroup_finite hΓ
    have e : (lin.comp Γ.subtype).range = pointGroup Γ := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]; rfl
    let q := (QuotientGroup.quotientKerEquivRange (lin.comp Γ.subtype)).trans
      (MulEquiv.subgroupCongr e)
    exact ⟨hfin, Finite.of_equiv _ q.symm.toEquiv, ⟨q⟩⟩
  · intro W _ _ _ Δ hΔ φ
    refine le_antisymm (translations_map_le hΓ hΔ φ) fun y hy => ?_
    refine ⟨φ.symm y, translations_map_le hΔ hΓ φ.symm ⟨y, hy, rfl⟩, by simp⟩

end Arche.Lessons.Crystals.Bieberbach
