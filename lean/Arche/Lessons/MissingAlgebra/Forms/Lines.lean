import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import Arche.Lessons.MissingAlgebra.Forms.WittRing

/-! Classes of the forms `⟨a₁, …, aₙ⟩` in the Witt ring, for the certificate of the examples. -/

namespace Arche.Lessons.MissingAlgebra.Forms.Lines
open Module Shared Tensor WittRing WittRing.Space Arche.Lessons.Forms.Cancellation
open LinearMap (BilinForm)

noncomputable section
universe u
variable {K : Type u} [Field K]

/-- The bilinear map of `⟨a₁, …, aₙ⟩`. -/
def diagForm {n : ℕ} (a : Fin n → Kˣ) : BilinForm K (Fin n → K) :=
  ∑ i, (line K (a i)).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

lemma diagForm_apply {n : ℕ} (a : Fin n → Kˣ) (x y : Fin n → K) :
    diagForm a x y = ∑ i, (a i : K) * (x i * y i) := by simp [diagForm]

/-- The space with the form `⟨a₁, …, aₙ⟩`. -/
def diag {n : ℕ} (a : Fin n → Kˣ) : Space K :=
  have s : (diagForm a).IsSymm := ⟨fun x y => by simp [diagForm_apply, mul_comm]⟩
  ⟨Fin n → K, diagForm a, s, nondegenerate_of s fun x hx => funext fun i => by
    have h := hx (Pi.single i 1)
    simpa [diagForm_apply, Pi.single_apply] using h⟩

lemma diag_dim {n : ℕ} (a : Fin n → Kˣ) : finrank K (diag a).V = n := finrank_fin_fun K

/-- The form `⟨a⟩`. -/
def ln (a : Kˣ) : Space K := Space.one (a : K) a.ne_zero

lemma ln_dim (a : Kˣ) : finrank K (ln a).V = 1 := finrank_self K

/-- An orthogonal basis writes the space as `⟨a₁, …, aₙ⟩`. -/
lemma iso_diag (X : Space K) {n : ℕ} (e : Basis (Fin n) K X.V)
    (off : ∀ i j, i ≠ j → X.b (e i) (e j) = 0) (a : Fin n → Kˣ)
    (ha : ∀ i, X.b (e i) (e i) = a i) : X.Iso (diag a) := by
  refine ⟨e.equivFun, fun x => ?_⟩
  change diagForm a (e.repr x) (e.repr x) = _
  rw [diagForm_apply]
  conv_rhs => rw [← e.sum_repr x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [ha]; ring
  · intro j _ ne; simp [off j i ne]
  · simp

variable [two : NeZero (2 : K)]

/-- Every space is some `⟨a₁, …, aₙ⟩`. -/
lemma exists_diag (X : Space K) : ∃ a : Fin (finrank K X.V) → Kˣ, X.Iso (diag a) := by
  obtain ⟨e, off, on, _⟩ := diagonal two.ne X.symm X.nondeg
  exact ⟨fun i => Units.mk0 _ (on i), iso_diag X e off _ fun _ => rfl⟩

/-- The class of `⟨a⟩`. -/
def u (a : Kˣ) : W K := cls (ln a)

lemma u_one : u (1 : Kˣ) = 1 := cls_iso (Isom.refl _)

/-- `⟨a₁, …, aₙ⟩` is the sum of the `⟨a_i⟩`. -/
lemma cls_diag {n : ℕ} (a : Fin n → Kˣ) : cls (diag a) = ∑ i, u (a i) := by
  induction n with
  | zero =>
    have : Subsingleton (diag a).V := inferInstanceAs (Subsingleton (Fin 0 → K))
    exact cls_iso (isom_zero (diag a).b (Space.zero (K := K)).b)
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih fun i => a i.succ]
    refine cls_iso (Isom.symm ⟨Fin.consLinearEquiv K fun _ => K, fun (x : K × (Fin n → K)) => ?_⟩)
    change diagForm a (Fin.cons x.1 x.2) (Fin.cons x.1 x.2) =
      a 0 * (x.1 * x.1) + diagForm (fun i => a i.succ) x.2 x.2
    rw [diagForm_apply, diagForm_apply, Fin.sum_univ_succ]
    simp

omit two in
/-- Multiplication of the coordinate by `c`. -/
lemma ln_square (a c : Kˣ) : (ln (a * c ^ 2)).Iso (ln a) := by
  refine ⟨LinearEquiv.smulOfUnit c, fun (x : K) => ?_⟩
  change (a : K) * ((c * x) * (c * x)) = ((a * c ^ 2 : Kˣ) : K) * (x * x)
  push_cast
  ring

lemma u_square (a c : Kˣ) : u (a * c ^ 2) = u a := cls_iso (ln_square a c)

/-- `⟨a, -a⟩` is hyperbolic. -/
lemma u_neg (a : Kˣ) : u a + u (-a) = 0 := by
  rw [← cls_planes 1]
  have h : Isom (orthSum (line K a) (line K (-a))) (hyp K 1) :=
    (line_neg two.ne a.ne_zero).trans ((copies_congr finOneEquiv (Isom.refl _)).trans
      (copies_one _)).symm
  exact cls_iso h

/-- Each class contains at most one anisotropic form up to isometry. -/
lemma aniso_iso {X Y : Space K} (hX : Aniso X.b) (hY : Aniso Y.b) (h : cls X = cls Y) :
    X.Iso Y := by
  obtain ⟨r, s, P, Q, hP, hQ, a, b, i⟩ := cls_eq.mp h
  have x := (part_unique (r := 0) hX hP (Isom.trans (Isom.symm (sum_zero (U := Fin 0 → K × K) _ _)) a)).2
  have y := (part_unique (r := 0) hY hQ (Isom.trans (Isom.symm (sum_zero (U := Fin 0 → K × K) _ _)) b)).2
  exact Isom.trans x (Isom.trans i (Isom.symm y))

/-- Each class contains an anisotropic form. -/
lemma exists_aniso (x : W K) : ∃ P : Space K, Aniso P.b ∧ cls P = x := by
  induction x using cls_induction with
  | h X =>
    obtain ⟨r, P, hP, i⟩ := part X
    refine ⟨P, hP, ?_⟩
    rw [cls_iso i, ← cls_add, cls_planes, zero_add]

omit two in
lemma zero_aniso : Aniso (Space.zero (K := K)).b := fun _ hv => (hv (Subsingleton.elim _ _)).elim

omit two in
lemma ln_aniso (a : Kˣ) : Aniso (ln a).b := fun (_ : K) hv =>
  mul_ne_zero a.ne_zero (mul_ne_zero hv hv)

omit two in
lemma zero_dim : finrank K (Space.zero (K := K)).V = 0 := finrank_zero_of_subsingleton

omit two in
lemma iso_zero {X : Space K} (h : finrank K X.V = 0) : X.Iso Space.zero := by
  have := finrank_zero_iff.mp h
  exact isom_zero X.b (Space.zero (K := K)).b

end
end Arche.Lessons.MissingAlgebra.Forms.Lines
