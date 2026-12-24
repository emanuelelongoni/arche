import Mathlib
import Arche.Lessons.Forms.Poincare
noncomputable section
open Matrix Set ContinuousAlternatingMap
open scoped ContDiff
namespace Arche.Lessons.Spacetime.Maxwell
open Arche.Lessons.Forms

/-- Events `(t, x, y, z)`. -/
abbrev W := Fin 4 → ℝ
/-- Alternating functions of `k` vectors with values in the reals. -/
abbrev A (k : ℕ) := W [⋀^Fin k]→L[ℝ] ℝ
variable {k : ℕ}

def e (i : Fin 4) : W := Pi.single i 1
/-- The partial derivative for the variable `i`. -/
def part (i : Fin 4) (f : W → ℝ) (x : W) : ℝ := fderiv ℝ f x (e i)

/-- The form `dx_{I 0} ∧ … ∧ dx_{I (k-1)}`: its value is the determinant of the coordinates. -/
def w (I : Fin k → Fin 4) : A k :=
  { (detRowAlternating (R := ℝ) (n := Fin k)).compLinearMap
      (LinearMap.pi fun i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (I i)) with
    cont := by
      change Continuous fun v : Fin k → W => det (fun a b => v a (I b))
      exact Continuous.matrix_det (by fun_prop) }

lemma w_apply (I : Fin k → Fin 4) (v : Fin k → W) :
    w I v = det (of fun a b => v b (I a)) := by
  rw [← det_transpose]; rfl

/-- The derivative of a term `f dx_I` is `df ∧ dx_I`. -/
lemma d_term (f : W → ℝ) (I : Fin k → Fin 4) (x : W) (hf : DifferentiableAt ℝ f x) :
    extDeriv (fun y => f y • w I) x = ∑ i, part i f x • w (Fin.cons i I : Fin (k + 1) → Fin 4) := by
  ext v
  rw [extDeriv_apply (hf.smul_const _)]
  simp only [_root_.sum_apply, _root_.smul_apply, w_apply,
    det_succ_row_zero, of_apply, Fin.cons_zero, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fderiv_mul_const hf]
  have h : fderiv ℝ f x (v a) = ∑ i, part i f x * v a i := by
    conv_lhs => rw [← (Pi.basisFun ℝ (Fin 4)).sum_repr (v a), _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, smul_eq_mul, mul_comm]; simp [part, e]
  simp only [_root_.smul_apply, smul_eq_mul, h, Finset.mul_sum, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  have : (det fun a_1 b => a.removeNth v b (I a_1)) =
      det (submatrix (of fun a_1 b => v b ((Fin.cons i I : Fin (k + 1) → Fin 4) a_1)) Fin.succ
        a.succAbove) := by
    congr 1
  change _ = part i f x * ((-1) ^ (a : ℕ) * v a i * _)
  rw [← this]
  change (-1 : ℝ) ^ (a : ℕ) * (det (fun a_1 b => a.removeNth v b (I a_1)) * _) = _
  ring

lemma d_sum {m : ℕ} (f : Fin m → W → ℝ) (I : Fin m → Fin k → Fin 4) (x : W)
    (hf : ∀ a, DifferentiableAt ℝ (f a) x) :
    extDeriv (fun y => ∑ a, f a y • w (I a)) x =
      ∑ a, ∑ i, part i (f a) x • w (Fin.cons i (I a) : Fin (k + 1) → Fin 4) := by
  induction m with
  | zero => ext v; simp [extDeriv, alternatizeUncurryFin_apply]
  | succ m ih =>
    simp only [Fin.sum_univ_succ (n := m)]
    rw [extDeriv_fun_add ((hf 0).smul_const _)
      (DifferentiableAt.fun_sum fun a _ => (hf a.succ).smul_const _), d_term _ _ _ (hf 0),
      ih _ _ fun a => hf a.succ]

/-- A field is a triple of functions on the space of events. -/
abbrev Field3 := Fin 3 → W → ℝ
def Smooth3 (E : Field3) : Prop := ∀ a, ContDiff ℝ ∞ (E a)

/-- The form `F` made from `E` and `B`. -/
def F (E B : Field3) (x : W) : A 2 :=
  E 0 x • w ![1, 0] + E 1 x • w ![2, 0] + E 2 x • w ![3, 0] +
    B 0 x • w ![2, 3] + B 1 x • w ![3, 1] + B 2 x • w ![1, 2]
/-- The form `J` of the charge and the current. -/
def J (ρ : W → ℝ) (j : Field3) (x : W) : A 3 :=
  ρ x • w ![1, 2, 3] - j 0 x • w ![0, 2, 3] - j 1 x • w ![0, 3, 1] - j 2 x • w ![0, 1, 2]
/-- The map `⋆`. -/
def star : A 2 →ₗ[ℝ] A 2 where
  toFun φ := φ ![e 1, e 0] • w ![2, 3] + φ ![e 2, e 0] • w ![3, 1] + φ ![e 3, e 0] • w ![1, 2] -
    φ ![e 2, e 3] • w ![1, 0] - φ ![e 3, e 1] • w ![2, 0] - φ ![e 1, e 2] • w ![3, 0]
  map_add' φ ψ := by simp only [_root_.add_apply]; module
  map_smul' c φ := by
    simp only [_root_.smul_apply, RingHom.id_apply, smul_eq_mul]; module

def div (B : Field3) (x : W) : ℝ := part 1 (B 0) x + part 2 (B 1) x + part 3 (B 2) x
def curl (E : Field3) : Field3 :=
  ![fun x => part 2 (E 2) x - part 3 (E 1) x, fun x => part 3 (E 0) x - part 1 (E 2) x,
    fun x => part 1 (E 1) x - part 2 (E 0) x]

/-- The values that define `⋆`. -/
lemma star_values : star (w ![1, 0]) = w ![2, 3] ∧ star (w ![2, 0]) = w ![3, 1] ∧
    star (w ![3, 0]) = w ![1, 2] ∧ star (w ![2, 3]) = -w ![1, 0] ∧
    star (w ![3, 1]) = -w ![2, 0] ∧ star (w ![1, 2]) = -w ![3, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [star, w_apply, det_fin_two, e, Pi.single_apply]

lemma coefficients (φ : A 2) : φ = φ ![e 1, e 0] • w ![1, 0] + φ ![e 2, e 0] • w ![2, 0] +
    φ ![e 3, e 0] • w ![3, 0] + φ ![e 2, e 3] • w ![2, 3] + φ ![e 3, e 1] • w ![3, 1] +
    φ ![e 1, e 2] • w ![1, 2] := by
  have sw (a b : W) : φ ![a, b] = -φ ![b, a] := by
    have := φ.toAlternatingMap.map_swap ![b, a] (i := 0) (j := 1) (by decide)
    rw [show ![b, a] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b] by
      ext i; fin_cases i <;> simp] at this
    exact this
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin 4)) fun v hv => ?_
  have hb : (fun i => (Pi.basisFun ℝ (Fin 4)) (v i)) = ![e (v 0), e (v 1)] := by
    ext i; fin_cases i <;> simp [e]
  rw [hb]
  have hn : v 0 ≠ v 1 := fun h => by simpa using hv h
  rw [coe_toAlternatingMap, coe_toAlternatingMap]
  generalize v 0 = a at *
  generalize v 1 = b at *
  simp only [_root_.add_apply, _root_.smul_apply, w_apply,
    det_fin_two, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [e, Pi.single_apply] at hn ⊢ <;> exact sw _ _

/-- `⋆` is the only linear map with these values. -/
lemma star_unique (T : A 2 →ₗ[ℝ] A 2) (h : T (w ![1, 0]) = w ![2, 3] ∧ T (w ![2, 0]) = w ![3, 1] ∧
    T (w ![3, 0]) = w ![1, 2] ∧ T (w ![2, 3]) = -w ![1, 0] ∧
    T (w ![3, 1]) = -w ![2, 0] ∧ T (w ![1, 2]) = -w ![3, 0]) : T = star := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := star_values
  ext1 φ
  rw [coefficients φ]
  simp only [map_add, map_smul, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6]

/-- `⋆ F` is made from `-B` and `E` as `F` is made from `E` and `B`. -/
lemma star_F (E B : Field3) (x : W) : star (F E B x) = F (fun a y => -B a y) E x := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := star_values
  simp only [F, map_add, map_smul, b1, b2, b3, b4, b5, b6]; module

/-- Step 1. One derivative. -/
lemma dF (E B : Field3) (hE : Smooth3 E) (hB : Smooth3 B) (x : W) :
    extDeriv (F E B) x = div B x • w ![1, 2, 3] +
      (curl E 0 x + part 0 (B 0) x) • w ![0, 2, 3] + (curl E 1 x + part 0 (B 1) x) • w ![0, 3, 1] +
      (curl E 2 x + part 0 (B 2) x) • w ![0, 1, 2] := by
  have h : F E B = fun y => ∑ a : Fin 6, (![E 0, E 1, E 2, B 0, B 1, B 2] : Fin 6 → W → ℝ) a y •
      w ((![![1, 0], ![2, 0], ![3, 0], ![2, 3], ![3, 1], ![1, 2]] : Fin 6 → Fin 2 → Fin 4) a) := by
    funext y
    simp [F, Fin.sum_univ_succ]; abel
  rw [h, d_sum _ _ _ (by
    intro a
    fin_cases a
    exacts [(hE 0).differentiable (by simp) x, (hE 1).differentiable (by simp) x,
      (hE 2).differentiable (by simp) x, (hB 0).differentiable (by simp) x,
      (hB 1).differentiable (by simp) x, (hB 2).differentiable (by simp) x])]
  ext v
  simp [Fin.sum_univ_succ, w_apply, det_fin_three, div, curl]
  ring

/-- The four forms are linearly independent at each point. -/
lemma independent {a b c d a' b' c' d' : ℝ}
    (h : a • w ![1, 2, 3] + b • w ![0, 2, 3] + c • w ![0, 3, 1] + d • w ![0, 1, 2] =
      a' • w ![1, 2, 3] + b' • w ![0, 2, 3] + c' • w ![0, 3, 1] + d' • w ![0, 1, 2]) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := congrArg (fun φ : A 3 => φ ![e 1, e 2, e 3]) h
  have h2 := congrArg (fun φ : A 3 => φ ![e 0, e 2, e 3]) h
  have h3 := congrArg (fun φ : A 3 => φ ![e 0, e 3, e 1]) h
  have h4 := congrArg (fun φ : A 3 => φ ![e 0, e 1, e 2]) h
  simp [w_apply, det_fin_three, e, Pi.single_apply] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

lemma smooth_neg {B : Field3} (hB : Smooth3 B) : Smooth3 (fun a y => -B a y) :=
  fun a => (hB a).neg

lemma part_neg (i : Fin 4) (f : W → ℝ) (x : W) : part i (fun y => -f y) x = -part i f x := by
  simp [part]

/-- Step 2, part (a). -/
theorem partA (E B : Field3) (hE : Smooth3 E) (hB : Smooth3 B) :
    (∀ x, extDeriv (F E B) x = 0) ↔
      (∀ x, div B x = 0) ∧ ∀ a x, curl E a x = -part 0 (B a) x := by
  have z (x : W) : extDeriv (F E B) x = 0 ↔ div B x = 0 ∧ curl E 0 x + part 0 (B 0) x = 0 ∧
      curl E 1 x + part 0 (B 1) x = 0 ∧ curl E 2 x + part 0 (B 2) x = 0 := by
    rw [dF E B hE hB x]
    constructor
    · intro h; exact independent (by simpa using h)
    · rintro ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]
  simp only [z, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, eq_neg_iff_add_eq_zero]
  exact ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2.1, fun x => (h x).2.2.1,
    fun x => (h x).2.2.2⟩, fun h x => ⟨h.1 x, h.2.1 x, h.2.2.1 x, h.2.2.2 x⟩⟩

lemma J_eq (ρ : W → ℝ) (j : Field3) (x : W) : J ρ j x = ρ x • w ![1, 2, 3] +
    (-j 0 x) • w ![0, 2, 3] + (-j 1 x) • w ![0, 3, 1] + (-j 2 x) • w ![0, 1, 2] := by
  ext v
  simp only [J, _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Step 2, part (b). -/
theorem partB (E B j : Field3) (ρ : W → ℝ) (hE : Smooth3 E) (hB : Smooth3 B) :
    (∀ x, extDeriv (fun y => star (F E B y)) x = J ρ j x) ↔
      (∀ x, div E x = ρ x) ∧ ∀ a x, curl B a x = j a x + part 0 (E a) x := by
  have z (x : W) : extDeriv (fun y => star (F E B y)) x = J ρ j x ↔ div E x = ρ x ∧
      curl B 0 x = j 0 x + part 0 (E 0) x ∧ curl B 1 x = j 1 x + part 0 (E 1) x ∧
      curl B 2 x = j 2 x + part 0 (E 2) x := by
    have c0 : curl (fun a y => -B a y) 0 x = -curl B 0 x := by simp [curl, part_neg]; ring
    have c1 : curl (fun a y => -B a y) 1 x = -curl B 1 x := by simp [curl, part_neg]; ring
    have c2 : curl (fun a y => -B a y) 2 x = -curl B 2 x := by simp [curl, part_neg]; ring
    simp only [star_F]
    rw [dF _ E (smooth_neg hB) hE x, J_eq, c0, c1, c2]
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4⟩ := independent h
      exact ⟨h1, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rw [h1, show -curl B 0 x + part 0 (E 0) x = -j 0 x by linarith,
        show -curl B 1 x + part 0 (E 1) x = -j 1 x by linarith,
        show -curl B 2 x + part 0 (E 2) x = -j 2 x by linarith]
  simp only [z, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  exact ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2.1, fun x => (h x).2.2.1,
    fun x => (h x).2.2.2⟩, fun h x => ⟨h.1 x, h.2.1 x, h.2.2.1 x, h.2.2.2 x⟩⟩

lemma smooth_F {E B : Field3} (hE : Smooth3 E) (hB : Smooth3 B) : ContDiff ℝ ∞ (F E B) := by
  have t {f : W → ℝ} (hf : ContDiff ℝ ∞ f) (φ : A 2) : ContDiff ℝ ∞ fun x => f x • φ :=
    hf.smul contDiff_const
  exact ((((t (hE 0) _).add (t (hE 1) _)).add (t (hE 2) _)).add (t (hB 0) _)).add (t (hB 1) _)
    |>.add (t (hB 2) _)

/-- Step 3, part (c). Conservation of charge. -/
theorem partC (E B j : Field3) (ρ : W → ℝ) (hE : Smooth3 E) (hB : Smooth3 B) (hj : Smooth3 j)
    (hρ : ContDiff ℝ ∞ ρ) (h : ∀ x, extDeriv (fun y => star (F E B y)) x = J ρ j x) (x : W) :
    part 0 ρ x + div j x = 0 := by
  have zero : extDeriv (J ρ j) x = 0 := by
    rw [← funext h]
    have s : ContDiff ℝ ∞ (fun y => star (F E B y)) := by
      simp only [star_F]; exact smooth_F (smooth_neg hB) hE
    exact congrFun (extDeriv_extDeriv s (by simp [minSmoothness_of_isRCLikeNormedField])) x
  have e4 : J ρ j = fun y => ∑ a : Fin 4, (![ρ, fun y => -j 0 y, fun y => -j 1 y, fun y => -j 2 y]
      : Fin 4 → W → ℝ) a y •
      w ((![![1, 2, 3], ![0, 2, 3], ![0, 3, 1], ![0, 1, 2]] : Fin 4 → Fin 3 → Fin 4) a) := by
    funext y
    rw [J_eq]; simp only [Fin.sum_univ_four]; rfl
  rw [e4, d_sum _ _ _ (by
    intro a
    fin_cases a
    exacts [hρ.differentiable (by simp) x, (hj 0).neg.differentiable (by simp) x,
      (hj 1).neg.differentiable (by simp) x, (hj 2).neg.differentiable (by simp) x])] at zero
  have v := congrArg (fun φ : A 4 => φ ![e 0, e 1, e 2, e 3]) zero
  simp [Fin.sum_univ_succ, w_apply, det_succ_row_zero, part_neg, e, Pi.single_apply,
    Fin.succAbove] at v
  unfold div
  linarith

/-- A function as a form of degree `0`, and its derivative as a form of degree `1`. -/
def dχ (χ : W → ℝ) (x : W) : A 1 := extDeriv (fun y => constOfIsEmpty ℝ W (Fin 0) (χ y)) x

lemma dχ_apply (χ : W → ℝ) (x v : W) : dχ χ x ![v] = fderiv ℝ χ x v := by
  rw [dχ, extDeriv_constOfIsEmpty]; simp

lemma dd (χ : W → ℝ) (hχ : ContDiff ℝ ∞ χ) (x : W) : extDeriv (dχ χ) x = 0 := by
  have s : ContDiff ℝ ∞ (fun y => constOfIsEmpty ℝ W (Fin 0) (χ y)) :=
    (constOfIsEmptyLIE ℝ W ℝ (Fin 0)).toContinuousLinearEquiv.contDiff.comp hχ
  exact congrFun (extDeriv_extDeriv s (by simp [minSmoothness_of_isRCLikeNormedField])) x

open Poincare in
/-- Step 4. A closed form of positive degree is a derivative. -/
lemma primitive {k : ℕ} (φ : W → A (k + 1)) (hφ : ContDiff ℝ ∞ φ) (h : ∀ x, extDeriv φ x = 0) :
    ∃ α : W → A k, ContDiff ℝ ∞ α ∧ ∀ x, extDeriv α x = φ x := by
  obtain ⟨s, -, c⟩ := poincare (U := univ) isOpen_univ (fun _ _ _ _ => mem_univ _) φ hφ.contDiffOn
  exact ⟨K φ, contDiffOn_univ.mp s, fun x => c (fun y _ => h y) (mem_univ x)⟩

/-- Step 4. A closed form of degree one is `dχ`. -/
lemma primitive_one (φ : W → A 1) (hφ : ContDiff ℝ ∞ φ) (h : ∀ x, extDeriv φ x = 0) :
    ∃ χ : W → ℝ, ContDiff ℝ ∞ χ ∧ ∀ x, dχ χ x = φ x := by
  obtain ⟨α, s, c⟩ := primitive φ hφ h
  refine ⟨fun x => α x ![], (ContinuousAlternatingMap.apply ℝ W ℝ ![]).contDiff.comp s, fun x => ?_⟩
  rw [← c, dχ]
  congr 1
  funext y
  ext v
  simp [Subsingleton.elim v ![]]

/-- Complex forms of degree `k`. -/
abbrev Aℂ (k : ℕ) := W [⋀^Fin k]→L[ℝ] ℂ
/-- The connection `∇ s = ds + α s` on functions with values in `ℂ`, in the direction `v`. -/
def nabla (α : W → Aℂ 1) (s : W → ℂ) (x v : W) : ℂ := fderiv ℝ s x v + α x ![v] * s x
/-- The curvature `dα + α ∧ α` of the connection with the matrix `α` of size one, at two vectors. -/
def curvature (α : W → Aℂ 1) (x v u : W) : ℂ :=
  extDeriv α x ![v, u] + (α x ![v] * α x ![u] - α x ![u] * α x ![v])
/-- The complex form `iφ`. -/
def I (φ : W → A k) (x : W) : Aℂ k :=
  (Complex.I • Complex.ofRealCLM).compContinuousAlternatingMap (φ x)

lemma I_apply (φ : W → A k) (x : W) (v : Fin k → W) : I φ x v = Complex.I * φ x v := by
  simp [I]

lemma dI (φ : W → A 1) (hφ : ContDiff ℝ ∞ φ) (x v u : W) :
    extDeriv (I φ) x ![v, u] = Complex.I * extDeriv φ x ![v, u] := by
  have dφ' : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have ev (z : Fin 1 → W) : HasFDerivAt (fun y => φ y z) (fderiv ℝ (fun y => φ y z) x) x :=
    (((ContinuousAlternatingMap.apply ℝ W ℝ z).contDiff.comp hφ).differentiable (by simp) x).hasFDerivAt
  have dI : DifferentiableAt ℝ (I φ) x :=
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ W ℝ ℂ (Fin 1)
      (Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ)).contDiff.comp hφ).differentiable (by simp) x
  have key (z : Fin 1 → W) (t : W) :
      fderiv ℝ (fun y => I φ y z) x t = Complex.I * fderiv ℝ (fun y => φ y z) x t := by
    have h := ((Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ).hasFDerivAt).comp x (ev z)
    have e : (fun y => I φ y z) = (Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ fun y => φ y z := by
      funext y; simp [I]
    rw [e, h.fderiv]; simp
  rw [extDeriv_apply dφ', extDeriv_apply dI]
  simp only [key]
  simp; ring

/-- Step 4. The curvature is `iF`, because `A ∧ A = 0`. -/
lemma curvature_I (φ : W → A 1) (hφ : ContDiff ℝ ∞ φ) (x v u : W) :
    curvature (I φ) x v u = Complex.I * extDeriv φ x ![v, u] := by
  rw [curvature, dI φ hφ, mul_comm (I φ x ![v]), sub_self, add_zero]

/-- The change of the bases. -/
def phase (χ : W → ℝ) (x : W) : ℂ := Complex.exp (Complex.I * χ x)

lemma phase_deriv (χ : W → ℝ) (hχ : ContDiff ℝ ∞ χ) (x : W) :
    HasFDerivAt (phase χ)
      (phase χ x • (Complex.I • Complex.ofRealCLM ∘L fderiv ℝ χ x)) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x (hχ.differentiable (by simp) x).hasFDerivAt
  exact (h.const_mul Complex.I).cexp

/-- Step 4. The new matrix `g⁻¹(iA)g + g⁻¹dg` is `i(A + dχ)`. -/
lemma gauge (φ : W → A 1) (χ : W → ℝ) (hχ : ContDiff ℝ ∞ χ) (x v : W) :
    (phase χ x)⁻¹ * I φ x ![v] * phase χ x + (phase χ x)⁻¹ * fderiv ℝ (phase χ) x v =
      I (fun y => φ y + dχ χ y) x ![v] := by
  have ne : phase χ x ≠ 0 := Complex.exp_ne_zero _
  rw [(phase_deriv χ hχ x).fderiv, I_apply, I_apply, _root_.add_apply, dχ_apply]
  simp
  field_simp

/-- Step 4. It is the same connection in the bases changed by `e^{iχ}`. -/
lemma same (φ : W → A 1) (χ : W → ℝ) (hχ : ContDiff ℝ ∞ χ) (s : W → ℂ) (hs : ContDiff ℝ ∞ s)
    (x v : W) : nabla (I φ) (fun y => phase χ y * s y) x v =
      phase χ x * nabla (I fun y => φ y + dχ χ y) s x v := by
  have ne : phase χ x ≠ 0 := Complex.exp_ne_zero _
  have p := (phase_deriv χ hχ x).mul (hs.differentiable (by simp) x).hasFDerivAt
  rw [nabla, nabla, ← gauge φ χ hχ, (phase_deriv χ hχ x).fderiv]
  change fderiv ℝ (phase χ * s) x v + _ = _
  rw [p.fderiv]
  simp
  field_simp
  ring

/-- Step 4, part (d). -/
theorem partD (E B : Field3) (hE : Smooth3 E) (hB : Smooth3 B)
    (h : ∀ x, extDeriv (F E B) x = 0) :
    (∃ a : W → A 1, ContDiff ℝ ∞ a ∧ ∀ x, extDeriv a x = F E B x) ∧
    ∀ a : W → A 1, ContDiff ℝ ∞ a → (∀ x, extDeriv a x = F E B x) →
      (∀ a' : W → A 1, (ContDiff ℝ ∞ a' ∧ ∀ x, extDeriv a' x = F E B x) ↔
        ∃ χ : W → ℝ, ContDiff ℝ ∞ χ ∧ ∀ x, a' x = a x + dχ χ x) ∧
      (∀ x v u, curvature (I a) x v u = I (F E B) x ![v, u]) ∧
      (∀ χ : W → ℝ, ContDiff ℝ ∞ χ →
        (∀ x v, (phase χ x)⁻¹ * I a x ![v] * phase χ x + (phase χ x)⁻¹ * fderiv ℝ (phase χ) x v =
          I (fun y => a y + dχ χ y) x ![v]) ∧
        ∀ s : W → ℂ, ContDiff ℝ ∞ s → ∀ x v, nabla (I a) (fun y => phase χ y * s y) x v =
          phase χ x * nabla (I fun y => a y + dχ χ y) s x v) := by
  refine ⟨primitive _ (smooth_F hE hB) h, fun a sa ha => ⟨fun a' => ⟨?_, ?_⟩, fun x v u => ?_,
    fun χ hχ => ⟨gauge a χ hχ, same a χ hχ⟩⟩⟩
  · rintro ⟨sa', ha'⟩
    obtain ⟨χ, sχ, hχ⟩ := primitive_one (fun x => a' x - a x) (sa'.sub sa) (fun x => by
      have e : (fun x => a' x - a x) = fun x => a' x + (-1 : ℝ) • a x := by
        funext y; ext v; simp [sub_eq_add_neg]
      have d := sa.differentiable (by simp) x
      have sum := extDeriv_fun_add (ω₁ := a') (ω₂ := fun y => (-1 : ℝ) • a y)
        (sa'.differentiable (by simp) x) (d.const_smul (-1 : ℝ))
      rw [e, sum, show extDeriv (fun x => (-1 : ℝ) • a x) x = (-1 : ℝ) • extDeriv a x from
          extDeriv_smul (-1 : ℝ) a, ha, ha']
      ext v; simp)
    exact ⟨χ, sχ, fun x => by rw [hχ]; abel⟩
  · rintro ⟨χ, sχ, hχ⟩
    have sd : ContDiff ℝ ∞ (dχ χ) := by
      have e : dχ χ = fun x => ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1) (fderiv ℝ χ x) := by
        funext x; rw [dχ, extDeriv_constOfIsEmpty]; rfl
      rw [e]
      exact (ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp
        (sχ.fderiv_right (by simp))
    rw [show a' = fun x => a x + dχ χ x from funext hχ]
    refine ⟨sa.add sd, fun x => ?_⟩
    rw [extDeriv_fun_add (sa.differentiable (by simp) x) (sd.differentiable (by simp) x), ha,
      dd χ sχ, add_zero]
  · rw [curvature_I a sa, ha, I_apply]

/-- ana.forms.maxwell.proof. Parts (a), (b), (c) and (d). -/
theorem certificate (E B j : Field3) (ρ : W → ℝ) (hE : Smooth3 E) (hB : Smooth3 B)
    (hj : Smooth3 j) (hρ : ContDiff ℝ ∞ ρ) :
    ((star (w ![1, 0]) = w ![2, 3] ∧ star (w ![2, 0]) = w ![3, 1] ∧ star (w ![3, 0]) = w ![1, 2] ∧
      star (w ![2, 3]) = -w ![1, 0] ∧ star (w ![3, 1]) = -w ![2, 0] ∧
      star (w ![1, 2]) = -w ![3, 0]) ∧
      ∀ T : A 2 →ₗ[ℝ] A 2, (T (w ![1, 0]) = w ![2, 3] ∧ T (w ![2, 0]) = w ![3, 1] ∧
        T (w ![3, 0]) = w ![1, 2] ∧ T (w ![2, 3]) = -w ![1, 0] ∧
        T (w ![3, 1]) = -w ![2, 0] ∧ T (w ![1, 2]) = -w ![3, 0]) → T = star) ∧
    ((∀ x, extDeriv (F E B) x = 0) ↔
      (∀ x, div B x = 0) ∧ ∀ a x, curl E a x = -part 0 (B a) x) ∧
    ((∀ x, extDeriv (fun y => star (F E B y)) x = J ρ j x) ↔
      (∀ x, div E x = ρ x) ∧ ∀ a x, curl B a x = j a x + part 0 (E a) x) ∧
    ((∀ x, extDeriv (fun y => star (F E B y)) x = J ρ j x) → ∀ x, part 0 ρ x + div j x = 0) ∧
    ((∀ x, extDeriv (F E B) x = 0) →
      (∃ a : W → A 1, ContDiff ℝ ∞ a ∧ ∀ x, extDeriv a x = F E B x) ∧
      ∀ a : W → A 1, ContDiff ℝ ∞ a → (∀ x, extDeriv a x = F E B x) →
        (∀ a' : W → A 1, (ContDiff ℝ ∞ a' ∧ ∀ x, extDeriv a' x = F E B x) ↔
          ∃ χ : W → ℝ, ContDiff ℝ ∞ χ ∧ ∀ x, a' x = a x + dχ χ x) ∧
        (∀ x v u, curvature (I a) x v u = I (F E B) x ![v, u]) ∧
        (∀ χ : W → ℝ, ContDiff ℝ ∞ χ →
          (∀ x v, (phase χ x)⁻¹ * I a x ![v] * phase χ x +
            (phase χ x)⁻¹ * fderiv ℝ (phase χ) x v = I (fun y => a y + dχ χ y) x ![v]) ∧
          ∀ s : W → ℂ, ContDiff ℝ ∞ s → ∀ x v, nabla (I a) (fun y => phase χ y * s y) x v =
            phase χ x * nabla (I fun y => a y + dχ χ y) s x v)) :=
  ⟨⟨star_values, star_unique⟩, partA E B hE hB, partB E B j ρ hE hB,
    partC E B j ρ hE hB hj hρ, partD E B hE hB⟩

end Arche.Lessons.Spacetime.Maxwell
