import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

/-!
The space of Stinespring's theorem, steps 2 to 4 of the proof. The inner product `⟨x, y⟩` of the atom, linear in the first place, is
`inner ℂ y x` here.
-/

namespace Arche.Lessons.CStarAlgebras.StinespringSpace

open ContinuousLinearMap
open scoped ComplexOrder

noncomputable section

set_option linter.unusedSectionVars false

universe u v

variable {A : Type u} [CStarAlgebra A] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- `∑ ⟨φ(aᵢ* aⱼ) xⱼ, xᵢ⟩ ≥ 0` for all finite families. -/
def CompletelyPositive (φ : A →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A) (x : Fin n → H),
    0 ≤ ∑ i, ∑ j, inner ℂ (x i) (φ (star (a i) * a j) (x j))

/-- `φ(a) = V* π(a) V` for all `a`. -/
def Dilates {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : A →ₗ[ℂ] (H →L[ℂ] H)) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : Prop :=
  ∀ a, φ a = adjoint V ∘L (π a) ∘L V

/-- The vectors `π(a) V x` span a dense subspace. -/
def Minimal {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : Prop :=
  Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K)

/-! ### The form on functions `A → H` with finite support -/

/-- `∑_{a,b} ⟨φ(b* d a) w(a), z(b)⟩`; the inner product of the proof is the case `d = 1`. -/
def form (φ : A →ₗ[ℂ] (H →L[ℂ] H)) (d : A) (z w : A →₀ H) : ℂ :=
  z.sum fun b y => w.sum fun a x => inner ℂ y (φ (star b * d * a) x)

variable (φ : A →ₗ[ℂ] (H →L[ℂ] H))

theorem form_single (d a b : A) (x y : H) :
    form φ d (Finsupp.single b y) (Finsupp.single a x) = inner ℂ y (φ (star b * d * a) x) := by
  rw [form, Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

theorem form_add_left (d : A) (z z' w : A →₀ H) :
    form φ d (z + z') w = form φ d z w + form φ d z' w := by
  rw [form, Finsupp.sum_add_index'] <;> simp [form, inner_add_left, Finsupp.sum_add]

theorem form_smul_left (d : A) (c : ℂ) (z w : A →₀ H) :
    form φ d (c • z) w = (starRingEnd ℂ) c * form φ d z w := by
  rw [form, Finsupp.sum_smul_index' (by simp)]
  simp [form, inner_smul_left, Finsupp.mul_sum]

theorem form_add_right (d : A) (z w w' : A →₀ H) :
    form φ d z (w + w') = form φ d z w + form φ d z w' := by
  have (b : A) (y : H) : ((w + w').sum fun a x => inner ℂ y (φ (star b * d * a) x)) =
      (w.sum fun a x => inner ℂ y (φ (star b * d * a) x)) +
        w'.sum fun a x => inner ℂ y (φ (star b * d * a) x) := by
    rw [Finsupp.sum_add_index'] <;> simp [inner_add_right]
  simp only [form, this, Finsupp.sum_add]

theorem form_smul_right (d : A) (c : ℂ) (z w : A →₀ H) :
    form φ d z (c • w) = c * form φ d z w := by
  have (b : A) (y : H) : ((c • w).sum fun a x => inner ℂ y (φ (star b * d * a) x)) =
      c * w.sum fun a x => inner ℂ y (φ (star b * d * a) x) := by
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]
    simp [inner_smul_right]
  simp only [form, this, Finsupp.mul_sum]

theorem form_sub_mid (d d' : A) (z w : A →₀ H) :
    form φ (d - d') z w = form φ d z w - form φ d' z w := by
  simp only [form, mul_sub, sub_mul, map_sub, sub_apply, inner_sub_right, Finsupp.sum_sub]

theorem form_smul_mid (c : ℂ) (d : A) (z w : A →₀ H) :
    form φ (c • d) z w = c * form φ d z w := by
  simp only [form, mul_smul_comm, smul_mul_assoc, map_smul, smul_apply, inner_smul_right,
    Finsupp.mul_sum]

/-- `[a, x] ↦ [c a, x]` before the completion. -/
def move (c : A) : (A →₀ H) →ₗ[ℂ] (A →₀ H) := Finsupp.lmapDomain H ℂ (c * ·)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
variable [InnerProductSpace ℂ H] in
theorem move_single (c a : A) (x : H) :
    move c (Finsupp.single a x) = Finsupp.single (c * a) x := Finsupp.mapDomain_single

theorem form_move (c d : A) (z w : A →₀ H) :
    form φ d (move c z) (move c w) = form φ (star c * d * c) z w := by
  have h (b : A) (y : H) : ((move c w).sum fun a x => inner ℂ y (φ (star b * d * a) x)) =
      w.sum fun a x => inner ℂ y (φ (star b * d * (c * a)) x) := by
    refine Finsupp.sum_mapDomain_index ?_ ?_ <;> simp [inner_add_right]
  simp only [form, h]
  refine (Finsupp.sum_mapDomain_index ?_ ?_).trans ?_
  · simp
  · simp [inner_add_left, Finsupp.sum_add]
  · simp only [star_mul, mul_assoc]

variable {φ}

/-- The hypothesis of complete positivity for the values of a function with finite support. -/
theorem form_nonneg (hφ : CompletelyPositive φ) (w : A →₀ H) : 0 ≤ form φ 1 w w := by
  let i := w.support.equivFin.symm
  have h := hφ _ (fun k => (i k : A)) (fun k => w (i k))
  have e : form φ 1 w w = ∑ k, ∑ l, inner ℂ (w (i k)) (φ (star (i k : A) * (i l : A)) (w (i l))) := by
    simp only [form, Finsupp.sum, mul_one]
    rw [← Finset.sum_coe_sort, ← i.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_coe_sort, ← i.sum_comp]
  rw [e]; exact h

/-- A form that is linear in one place and has real values at `(w, w)` is hermitian. -/
theorem form_conj (hφ : CompletelyPositive φ) (z w : A →₀ H) :
    (starRingEnd ℂ) (form φ 1 w z) = form φ 1 z w := by
  have real (u : A →₀ H) : (form φ 1 u u).im = 0 := (Complex.nonneg_iff.mp (form_nonneg hφ u)).2.symm
  have h1 := real (w + z)
  have h2 := real (w + Complex.I • z)
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, Complex.add_im, Complex.add_re,
    Complex.mul_im, Complex.mul_re, Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, real] at h1 h2
  apply Complex.ext
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

/-! ### Step 2: the Hilbert space -/

/-- The functions `A → H` with finite support, with the form that belongs to `φ`. -/
def Pre (_ : CompletelyPositive φ) := A →₀ H

variable (hφ : CompletelyPositive φ)

instance : AddCommGroup (Pre hφ) := inferInstanceAs (AddCommGroup (A →₀ H))
instance : Module ℂ (Pre hφ) := inferInstanceAs (Module ℂ (A →₀ H))

/-- The inner product `∑ ⟨φ(b* a) w(a), z(b)⟩`. -/
abbrev core : PreInnerProductSpace.Core ℂ (Pre hφ) where
  inner z w := form φ 1 z w
  conj_inner_symm z w := form_conj hφ z w
  re_inner_nonneg w := (Complex.nonneg_iff.mp (form_nonneg hφ w)).1
  add_left z z' w := form_add_left φ 1 z z' w
  smul_left z w c := form_smul_left φ 1 c z w

instance : SeminormedAddCommGroup (Pre hφ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core hφ)
instance : InnerProductSpace ℂ (Pre hφ) := InnerProductSpace.ofCore (core hφ)

theorem pre_inner (z w : Pre hφ) : inner ℂ z w = form φ 1 z w := rfl

/-- The completion of the functions modulo those of length zero. -/
abbrev Space := UniformSpace.Completion (Pre hφ)

/-- A finite sum of symbols as a vector. -/
def cls : (A →₀ H) →ₗ[ℂ] Space hφ :=
  (UniformSpace.Completion.toComplL : Pre hφ →L[ℂ] Space hφ).toLinearMap

theorem class_dense : DenseRange (cls hφ) :=
  UniformSpace.Completion.denseRange_coe (α := Pre hφ)

theorem class_inner (z w : A →₀ H) : inner ℂ (cls hφ z) (cls hφ w) = form φ 1 z w :=
  UniformSpace.Completion.inner_coe (E := Pre hφ) z w

theorem class_norm (w : A →₀ H) : ‖cls hφ w‖ ^ 2 = (form φ 1 w w).re := by
  have h : ((‖cls hφ w‖ ^ 2 : ℝ) : ℂ) = form φ 1 w w := by
    rw [← class_inner, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [← h, Complex.ofReal_re]

/-- `[a, x]`. -/
def vec (a : A) (x : H) : Space hφ := cls hφ (Finsupp.single a x)

/-- `⟨[a, x], [b, y]⟩ = ⟨φ(b* a) x, y⟩`. -/
theorem vec_inner (a b : A) (x y : H) :
    inner ℂ (vec hφ b y) (vec hφ a x) = inner ℂ y (φ (star b * a) x) := by
  rw [vec, vec, class_inner, form_single, mul_one]

/-- The vectors `[a, x]` span a dense subspace. -/
theorem vec_dense :
    Dense (Submodule.span ℂ (Set.range fun p : A × H => vec hφ p.1 p.2) : Set (Space hφ)) := by
  refine (class_dense hφ).mono ?_
  rintro _ ⟨w, rfl⟩
  have key : ∀ w : A →₀ H, cls hφ w ∈
      Submodule.span ℂ (Set.range fun p : A × H => vec hφ p.1 p.2) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add z w a b => rw [map_add]; exact add_mem a b
    | single a x => exact Submodule.subset_span ⟨(a, x), rfl⟩
  exact key w

/-- Two vectors with the same inner products with all `[b, y]` are equal. -/
theorem ext_vec {u w : Space hφ} (h : ∀ b y, inner ℂ (vec hφ b y) u = inner ℂ (vec hφ b y) w) :
    u = w := by
  refine (vec_dense hφ).eq_of_inner_right ℂ fun z hz => ?_
  induction hz using Submodule.span_induction with
  | mem _ h' => obtain ⟨p, rfl⟩ := h'; exact h _ _
  | zero => simp
  | add _ _ _ _ a b => rw [inner_add_left, inner_add_left, a, b]
  | smul c _ _ a => rw [inner_smul_left, inner_smul_left, a]

/-- Two operators that agree at all `[a, x]` are equal. -/
theorem ext_op {S T : Space hφ →L[ℂ] Space hφ} (h : ∀ a x, S (vec hφ a x) = T (vec hφ a x)) :
    S = T := by
  refine ContinuousLinearMap.ext_on (vec_dense hφ) ?_
  rintro _ ⟨p, rfl⟩; exact h _ _

/-! ### Step 3: the action -/

/-- `‖c‖² - c* c` is the square of a self-adjoint element (ana.cstar.positive). -/
theorem exists_root (c : A) : ∃ k : A, star k = k ∧
    ((‖c‖ ^ 2 : ℝ) : ℂ) • (1 : A) - star c * c = k * k := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have h : 0 ≤ ((‖c‖ ^ 2 : ℝ) : ℂ) • (1 : A) - star c * c := by
    rw [sub_nonneg, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    exact CStarAlgebra.star_mul_le_algebraMap_norm_sq c
  exact ⟨CFC.sqrt _, (CFC.sqrt_nonneg _).isSelfAdjoint, (CFC.sqrt_mul_sqrt_self _ h).symm⟩

/-- Step 3. `‖∑ [c aⱼ, xⱼ]‖ ≤ ‖c‖ ‖∑ [aⱼ, xⱼ]‖`. -/
theorem move_norm (c : A) (w : A →₀ H) :
    ‖cls hφ (move c w)‖ ≤ ‖c‖ * ‖cls hφ w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  obtain ⟨k, hk, e⟩ := exists_root c
  have h := form_nonneg hφ (move k w)
  rw [form_move, mul_one, hk, ← e, form_sub_mid, form_smul_mid] at h
  have h' := (Complex.nonneg_iff.mp h).1
  rw [Complex.sub_re, Complex.re_ofReal_mul] at h'
  have m := form_move φ c 1 w w
  rw [mul_one] at m
  rw [mul_pow, class_norm, class_norm, m]
  linarith

/-- `π(c)` on the completion. -/
def act (c : A) : Space hφ →L[ℂ] Space hφ :=
  LinearMap.extendOfNorm (cls hφ ∘ₗ (move c : (A →₀ H) →ₗ[ℂ] (A →₀ H)))
    (cls hφ)

/-- `π(c) [a, x] = [c a, x]`. -/
theorem act_vec (c a : A) (x : H) : act hφ c (vec hφ a x) = vec hφ (c * a) x := by
  refine (LinearMap.extendOfNorm_eq (class_dense hφ) ⟨‖c‖, move_norm hφ c⟩ _).trans ?_
  change cls hφ (move c (Finsupp.single a x)) = _
  rw [move_single]; rfl

/-- The representation `π`. -/
def rep : A →⋆ₐ[ℂ] (Space hφ →L[ℂ] Space hφ) where
  toFun := act hφ
  map_one' := ext_op hφ fun a x => by rw [act_vec, one_mul]; rfl
  map_mul' c d := ext_op hφ fun a x => by
    rw [act_vec, mul_assoc, ← act_vec, ← act_vec]; rfl
  map_zero' := ext_op hφ fun a x => ext_vec hφ fun b y => by
    rw [act_vec, vec_inner]; simp
  map_add' c d := ext_op hφ fun a x => ext_vec hφ fun b y => by
    rw [add_apply, act_vec, act_vec, act_vec, inner_add_right, vec_inner, vec_inner, vec_inner,
      add_mul, mul_add, map_add, add_apply, inner_add_right]
  commutes' c := ext_op hφ fun a x => ext_vec hφ fun b y => by
    rw [act_vec, vec_inner, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change _ = inner ℂ (vec hφ b y) (c • vec hφ a x)
    rw [inner_smul_right, vec_inner, smul_mul_assoc, one_mul, mul_smul_comm, map_smul, smul_apply,
      inner_smul_right]
  map_star' c := ext_op hφ fun a x => ext_vec hφ fun b y => by
    refine Eq.trans ?_ (adjoint_inner_right (act hφ c) (vec hφ b y) (vec hφ a x)).symm
    rw [act_vec, act_vec, vec_inner, vec_inner, star_mul, mul_assoc]

/-! ### Step 4: the operator `V` -/

/-- `V x = [1, x]`. -/
def base : H →L[ℂ] Space hφ :=
  LinearMap.mkContinuous
    (cls hφ ∘ₗ (Finsupp.lsingle (1 : A) : H →ₗ[ℂ] (A →₀ H)))
    (Real.sqrt ‖φ 1‖) fun x => by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      have h : ‖cls hφ (Finsupp.single (1 : A) x)‖ ^ 2 = (inner ℂ x (φ 1 x)).re := by
        rw [class_norm, form_single, star_one, one_mul, one_mul]
      refine h.trans_le ?_
      calc (inner ℂ x (φ 1 x)).re ≤ ‖inner ℂ x (φ 1 x)‖ := Complex.re_le_norm _
        _ ≤ ‖x‖ * (‖φ 1‖ * ‖x‖) :=
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _))
        _ = ‖φ 1‖ * ‖x‖ ^ 2 := by ring

theorem base_apply (x : H) : base hφ x = vec hφ 1 x := rfl

theorem rep_base (a : A) (x : H) : rep hφ a (base hφ x) = vec hφ a x := by
  rw [base_apply]; exact (act_vec hφ a 1 x).trans (by rw [mul_one])

theorem dilates : Dilates φ (rep hφ) (base hφ) := by
  intro a
  ext x
  refine ext_inner_left ℂ fun y => ?_
  refine Eq.trans ?_ (adjoint_inner_right (base hφ) y (rep hφ a (base hφ x))).symm
  rw [rep_base, base_apply, vec_inner, star_one, one_mul]

theorem minimal : Minimal (rep hφ) (base hφ) := by
  have := vec_dense hφ
  simp only [Minimal, rep_base]
  exact this

end

end Arche.Lessons.CStarAlgebras.StinespringSpace
