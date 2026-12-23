import Mathlib
import Arche.Lessons.ModularForms.Poisson
import Arche.Lessons.ModularForms.HalfPlane

set_option linter.unusedSectionVars false

namespace Arche.Lessons.ModularForms.ThetaInversion
open Matrix Complex Filter Topology
open scoped Real
open Poisson (Q r)
open HalfPlane (HP)
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev castZ := Int.castRingHom ℝ

def lattice (A : Matrix (ι) (ι) ℝ) : Set (ι → ℝ) :=
  Set.range fun v : ι → ℤ => A *ᵥ (castZ ∘ v)

def dual (L : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y | ∀ x ∈ L, ∃ a : ℤ, castZ a = x ⬝ᵥ y}

variable (A : Matrix (ι) (ι) ℝ)

lemma col_mem (i : ι) : A.col i ∈ lattice A := by
  refine ⟨Pi.single i 1, ?_⟩
  have e : castZ ∘ (Pi.single i 1 : ι → ℤ) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  dsimp only
  rw [e, mulVec_single_one]

lemma dual_coords (y : ι → ℝ) :
    y ∈ dual (lattice A) ↔ ∃ k : ι → ℤ, castZ ∘ k = Aᵀ *ᵥ y := by
  constructor
  · intro hy
    choose k hk using fun i => hy _ (col_mem A i)
    exact ⟨k, funext hk⟩
  · rintro ⟨k,hk⟩ _ ⟨v,rfl⟩
    refine ⟨v ⬝ᵥ k, ?_⟩
    dsimp only
    rw [← vecMul_transpose, ← dotProduct_mulVec, ← hk]
    simp [dotProduct]

/-- nt.modforms.theta-lattices.proof, step 1. The integral Gram matrix
maps the integer grid onto itself by its integral adjugate. -/
theorem selfDual (hd : |A.det| = 1)
    (hi : ∀ x ∈ lattice A, ∀ y ∈ lattice A, ∃ a : ℤ, castZ a = x ⬝ᵥ y) :
    dual (lattice A) = lattice A := by
  have sub : lattice A ⊆ dual (lattice A) := fun _ hy x hx => hi x hx _ hy
  choose b hb using fun i j => hi _ (col_mem A i) _ (col_mem A j)
  let B : Matrix (ι) (ι) ℤ := Matrix.of b
  have gram : B.map castZ = Aᵀ * A := by
    ext i j
    exact hb i j
  have detB : B.det = 1 := by
    have e : castZ B.det = 1 := by
      rw [castZ.map_det, RingHom.mapMatrix_apply, gram, det_mul, det_transpose,
        ← sq, ← sq_abs, hd, one_pow]
    simpa [castZ] using e
  have onto (k : ι → ℤ) : B *ᵥ B.adjugate *ᵥ k = k := by
    rw [mulVec_mulVec, mul_adjugate, detB, one_smul, one_mulVec]
  refine Set.Subset.antisymm (fun y hy => ?_) sub
  obtain ⟨k,hk⟩ := (dual_coords A y).mp hy
  refine ⟨B.adjugate *ᵥ k, ?_⟩
  have hunit : IsUnit Aᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero]
    intro h
    simp [h] at hd
  apply mulVec_injective_of_isUnit hunit
  rw [mulVec_mulVec, ← gram, ← hk]
  ext i
  rw [← castZ.map_mulVec, onto]
  rfl

lemma pairing_bound (v x : ι → ℝ) :
    |v ⬝ᵥ x| ≤ v ⬝ᵥ v + x ⬝ᵥ x := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v i + x i),sq_nonneg (v i - x i)]

/-- nt.modforms.theta-lattices.proof, step 4. Every shell is finite:
its integral dual coordinates lie in a finite box. -/
theorem finite_shell (hd : |A.det| = 1)
    (hi : ∀ x ∈ lattice A, ∀ y ∈ lattice A, ∃ a : ℤ, castZ a = x ⬝ᵥ y)
    (m : ℕ) : {x ∈ lattice A | x ⬝ᵥ x = 2 * (m : ℝ)}.Finite := by
  have hunit : IsUnit Aᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero]
    intro h
    simp [h] at hd
  let bound := fun i => ⌈A.col i ⬝ᵥ A.col i + 2 * (m : ℝ)⌉
  let recover := fun k : ι → ℤ => (Aᵀ)⁻¹ *ᵥ (castZ ∘ k)
  apply ((Set.finite_Icc (-bound) bound).image recover).subset
  rintro x ⟨hx,hm⟩
  obtain ⟨k,hk⟩ := (dual_coords A x).mp (by rw [selfDual A hd hi]; exact hx)
  have box (i) : |k i| ≤ bound i := by
    have e : (k i : ℝ) = A.col i ⬝ᵥ x := congrFun hk i
    have le := pairing_bound (A.col i) x
    rw [hm,← e] at le
    have t : |(k i : ℝ)| ≤ (bound i : ℝ) := le.trans (Int.le_ceil _)
    exact_mod_cast t
  refine ⟨k,⟨fun i => (abs_le.mp (box i)).1,fun i => (abs_le.mp (box i)).2⟩,?_⟩
  unfold recover
  rw [hk,mulVec_mulVec,nonsing_inv_mul _ (by rwa [← isUnit_iff_isUnit_det]),one_mulVec]

/-- The hypotheses on the lattice: the determinant is `±1`, the products of its vectors are
integers and the squares of their lengths are even integers. -/
structure EvenUnimodular (A : Matrix ι ι ℝ) : Prop where
  det : |A.det| = 1
  int : ∀ x ∈ lattice A, ∀ y ∈ lattice A, ∃ a : ℤ, (a : ℝ) = x ⬝ᵥ y
  even : ∀ x ∈ lattice A, ∃ m : ℤ, x ⬝ᵥ x = 2 * (m : ℝ)

/-- The theta series of a set of vectors. -/
def Θ (L : Set (ι → ℝ)) (z : ℂ) : ℂ := ∑' x : L, cexp (π * I * z * (x.val ⬝ᵥ x.val : ℝ))

variable {A}

lemma ne (hd : |A.det| = 1) : A.det ≠ 0 := by intro e; simp [e] at hd

lemma inj (hd : |A.det| = 1) : Function.Injective fun m : ι → ℤ => A *ᵥ (castZ ∘ m) := by
  intro m k h
  have := mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne hd))) h
  funext i
  exact Int.cast_injective (α := ℝ) (congrFun this i)

/-- The vectors of the lattice are indexed by the integral vectors. -/
def index (hd : |A.det| = 1) : (ι → ℤ) ≃ lattice A := Equiv.ofInjective _ (inj hd)

lemma index_norm (hd : |A.det| = 1) (m : ι → ℤ) :
    (index hd m).val ⬝ᵥ (index hd m).val = Q A (r m) := rfl

lemma theta_index (hd : |A.det| = 1) (z : ℂ) :
    Θ (lattice A) z = ∑' m : ι → ℤ, cexp (π * I * z * (Q A (r m) : ℝ)) :=
  ((index hd).tsum_eq fun x : lattice A => cexp (π * I * z * (x.val ⬝ᵥ x.val : ℝ))).symm

/-- Number the coordinates by `0, …, n-1`. -/
def num (A : Matrix ι ι ℝ) : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ :=
  A.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm

lemma num_mulVec (v : ι → ℝ) :
    num A *ᵥ (v ∘ (Fintype.equivFin ι).symm) = (A *ᵥ v) ∘ (Fintype.equivFin ι).symm := by
  rw [num, submatrix_mulVec_equiv]
  congr 2
  ext i
  simp

lemma num_dot (v w : ι → ℝ) :
    (v ∘ (Fintype.equivFin ι).symm) ⬝ᵥ (w ∘ (Fintype.equivFin ι).symm) = v ⬝ᵥ w := by
  simpa [dotProduct] using
    (Fintype.equivFin ι).symm.sum_comp (fun i => v i * w i)

lemma num_det : (num A).det = A.det := det_submatrix_equiv_self _ _

lemma num_Q (m : ι → ℤ) : Q (num A) (r (m ∘ (Fintype.equivFin ι).symm)) = Q A (r m) := by
  have e : r (m ∘ (Fintype.equivFin ι).symm) = r m ∘ (Fintype.equivFin ι).symm := rfl
  rw [e, Q, num_mulVec, num_dot]
  rfl

def renum : (ι → ℤ) ≃ (Fin (Fintype.card ι) → ℤ) := (Fintype.equivFin ι).arrowCongr (Equiv.refl ℤ)

lemma summableQ (hd : |A.det| = 1) {a : ℝ} (ha : 0 < a) :
    Summable fun m : ι → ℤ => Real.exp (-a * Q A (r m)) := by
  have := (renum.summable_iff).mpr (Poisson.summable (num A) (by rw [num_det]; exact ne hd) ha)
  exact this.congr fun m => by
    change Real.exp (-a * Q (num A) (r (m ∘ (Fintype.equivFin ι).symm))) = _
    rw [num_Q]

lemma norm_term (z : ℂ) (q : ℝ) : ‖cexp (π * I * z * (q : ℝ))‖ = Real.exp (-(π * z.im) * q) := by
  rw [Complex.norm_exp]
  congr 1
  simp

lemma summable_theta (hd : |A.det| = 1) {z : ℂ} (hz : 0 < z.im) :
    Summable fun x : lattice A => cexp (π * I * z * (x.val ⬝ᵥ x.val : ℝ)) := by
  rw [← (index hd).summable_iff]
  apply Summable.of_norm
  refine (summableQ hd (by positivity : 0 < π * z.im)).congr fun m => ?_
  rw [Function.comp_apply, norm_term, index_norm]

/-- The theta series is holomorphic in the upper half-plane. -/
lemma holo (hd : |A.det| = 1) : DifferentiableOn ℂ (Θ (lattice A)) HP := by
  intro z hz
  have hz' : 0 < z.im := hz
  have o : IsOpen {w : ℂ | z.im/2 < w.im} := isOpen_lt continuous_const continuous_im
  have d : DifferentiableOn ℂ (fun w => ∑' m : ι → ℤ, cexp (π * I * w * (Q A (r m) : ℝ)))
      {w : ℂ | z.im/2 < w.im} := by
    refine differentiableOn_tsum_of_summable_norm
      (summableQ hd (by positivity : 0 < π * (z.im/2))) (fun m => by fun_prop) o fun m w hw => ?_
    rw [norm_term]
    apply Real.exp_le_exp.mpr
    have q := Poisson.Q_nonneg A (r m)
    have : z.im/2 ≤ w.im := le_of_lt hw
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this Real.pi_pos.le) q
    linarith
  rw [show Θ (lattice A) = _ from funext (theta_index hd)]
  exact (d.differentiableAt (o.mem_nhds (show z.im/2 < z.im by linarith))).differentiableWithinAt

/-- nt.modforms.theta-lattices.proof, step 2 for a lattice of coordinates `0, …, n-1`.
Poisson's formula with the dual lattice on the right. -/
theorem poissonDual {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hd : |A.det| = 1) {t : ℝ} (ht : 0 < t) :
    ∑' x : lattice A, (Real.exp (-(π*t) * (x.val ⬝ᵥ x.val)) : ℂ) =
      (1/t : ℂ)^(n/2 : ℂ) *
        ∑' y : dual (lattice A), (Real.exp (-(π/t) * (y.val ⬝ᵥ y.val)) : ℂ) := by
  have hu : IsUnit (Aᵀ) := by
    rw [isUnit_iff_isUnit_det, det_transpose, isUnit_iff_ne_zero]; exact ne hd
  have hu' : IsUnit (Aᵀ).det := (isUnit_iff_isUnit_det _).mp hu
  have rg : Set.range (Poisson.y A) = dual (lattice A) := by
    ext y
    rw [dual_coords]
    constructor
    · rintro ⟨k,rfl⟩
      refine ⟨k, ?_⟩
      rw [Poisson.y, mulVec_mulVec, mul_nonsing_inv _ hu', one_mulVec]
      rfl
    · rintro ⟨k,hk⟩
      refine ⟨k, ?_⟩
      change (Aᵀ)⁻¹ *ᵥ (castZ ∘ k) = y
      rw [hk, mulVec_mulVec, nonsing_inv_mul _ hu', one_mulVec]
  have injy : Function.Injective (Poisson.y A) := by
    intro a b h
    have e := congrArg (fun v => Aᵀ *ᵥ v) h
    simp only [Poisson.y, mulVec_mulVec, mul_nonsing_inv _ hu', one_mulVec] at e
    funext i
    have := congrFun e i
    exact_mod_cast this
  rw [← rg, ← (Equiv.ofInjective _ injy).tsum_eq, ← (index hd).tsum_eq]
  exact Poisson.poisson hd ht

lemma num_good (h : EvenUnimodular A) : EvenUnimodular (num A) := by
  have mem {x} (hx : x ∈ lattice (num A)) :
      ∃ x' ∈ lattice A, x = x' ∘ (Fintype.equivFin ι).symm := by
    obtain ⟨m,rfl⟩ := hx
    refine ⟨_, ⟨m ∘ Fintype.equivFin ι, rfl⟩, ?_⟩
    rw [← num_mulVec]
    congr 1
    ext i
    simp
  refine ⟨by rw [num_det, h.det], fun x hx y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨x',hx',rfl⟩ := mem hx
    obtain ⟨y',hy',rfl⟩ := mem hy
    rw [num_dot]
    exact h.int _ hx' _ hy'
  · obtain ⟨x',hx',rfl⟩ := mem hx
    rw [num_dot]
    exact h.even _ hx'

lemma num_theta (hd : |A.det| = 1) (z : ℂ) : Θ (lattice (num A)) z = Θ (lattice A) z := by
  rw [theta_index hd, theta_index (by rw [num_det, hd]), ← (renum (ι := ι)).tsum_eq]
  refine tsum_congr fun m => ?_
  change cexp (π * I * z * (Q (num A) (r (m ∘ (Fintype.equivFin ι).symm)) : ℝ)) = _
  rw [num_Q]

/-- nt.modforms.theta-lattices.proof, step 3 on the imaginary axis: Poisson's formula with `L* = L`. -/
lemma axis (h : EvenUnimodular A) {t : ℝ} (ht : 0 < t) :
    Θ (lattice A) (-1/(I*t)) = (I*t/I)^(Fintype.card ι/2 : ℂ) * Θ (lattice A) (I*t) := by
  have g := num_good h
  have p := poissonDual g.det (one_div_pos.mpr ht)
  rw [selfDual _ g.det g.int] at p
  have q : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have a (s : ℝ) (B : Set (Fin (Fintype.card ι) → ℝ)) :
      ∑' x : B, (Real.exp (-(π*s) * (x.val ⬝ᵥ x.val)) : ℂ) = Θ B (I*s) := by
    refine tsum_congr fun x => ?_
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination (-(π:ℂ) * s * (x.val ⬝ᵥ x.val : ℝ)) * I_sq
  have b : π / (1/t) = π * t := by field_simp
  rw [b, a, a, num_theta h.det, num_theta h.det] at p
  have e1 : -1/(I*t) = I * ((1/t : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [I_sq]
  have e2 : (I*t/I : ℂ) = 1/((1/t : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [e1, e2]
  exact p

/-- nt.modforms.theta-lattices.proof, step 3, inversion. -/
theorem inversion (h : EvenUnimodular A) {z : ℂ} (hz : 0 < z.im) :
    Θ (lattice A) (-1/z) = (z/I)^(Fintype.card ι/2 : ℂ) * Θ (lattice A) z := by
  have nz {w : ℂ} (hw : w ∈ HP) : w ≠ 0 := by rintro rfl; simp [HP] at hw
  have im {w : ℂ} (hw : w ∈ HP) : -1/w ∈ HP := by
    have := (UpperHalfPlane.mk w hw).im_inv_neg_coe_pos
    change 0 < (-1/w).im
    rwa [neg_div, one_div, ← inv_neg]
  refine HalfPlane.eq_of_axis (f := fun w => Θ (lattice A) (-1/w))
    (g := fun w => (w/I)^(Fintype.card ι/2 : ℂ) * Θ (lattice A) w) ?_ ?_ (fun t ht => axis h ht) hz
  · refine (holo h.det).comp (fun w hw => ?_) fun w hw => im hw
    exact ((differentiableAt_const _).div differentiableAt_id (nz hw)).differentiableWithinAt
  · refine DifferentiableOn.mul (fun w hw => ?_) (holo h.det)
    refine (DifferentiableAt.cpow_const (by fun_prop) (Or.inl ?_)).differentiableWithinAt
    have hw' : 0 < w.im := hw
    simpa [div_I] using hw'

/-- nt.modforms.theta-lattices.proof, step 3, translation. -/
theorem translation (h : EvenUnimodular A) (z : ℂ) :
    Θ (lattice A) (z+1) = Θ (lattice A) z := by
  refine tsum_congr fun x => ?_
  obtain ⟨m,hm⟩ := h.even x x.property
  rw [hm]
  push_cast
  convert exp_periodic.int_mul m (π * I * z * (2 * m)) using 2
  ring

end
end Arche.Lessons.ModularForms.ThetaInversion
