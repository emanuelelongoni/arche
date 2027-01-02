import Arche.Lessons.Next.N9Grid.SequencesFunctions

/-!
# Two equations of second order without a constant

Certificate for `mod.grid.eg-no-constant`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Grid.NoConstant

open Polynomial Module Constants Divisible SequencesFunctions
open LinearOde.ConstantCoefficients (smooth D)
open scoped ContDiff

section Direct
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative. -/
def dd (u : ℝ → E) : ℝ → E := deriv (deriv u)

theorem deriv_smooth {u : ℝ → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (deriv u) :=
  (contDiff_infty_iff_deriv.1 hu).2

theorem dd_smooth {u : ℝ → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dd u) :=
  deriv_smooth (deriv_smooth hu)

theorem deriv_plus {u v : ℝ → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    deriv (u + v) = deriv u + deriv v :=
  funext fun s => deriv_add ((contDiff_infty_iff_deriv.1 hu).1 s) ((contDiff_infty_iff_deriv.1 hv).1 s)

theorem deriv_minus {u v : ℝ → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    deriv (u - v) = deriv u - deriv v :=
  funext fun s => deriv_sub ((contDiff_infty_iff_deriv.1 hu).1 s) ((contDiff_infty_iff_deriv.1 hv).1 s)

theorem dd_plus {u v : ℝ → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    dd (u + v) = dd u + dd v := by
  rw [dd, deriv_plus hu hv, deriv_plus (deriv_smooth hu) (deriv_smooth hv)]
  rfl

theorem dd_minus {u v : ℝ → E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    dd (u - v) = dd u - dd v := by
  rw [dd, deriv_minus hu hv, deriv_minus (deriv_smooth hu) (deriv_smooth hv)]
  rfl

/-- `x'' + x + y'' = f` and `x'' + y'' - y = g`, for smooth `x` and `y`. -/
def Solves (f g x y : ℝ → E) : Prop :=
  ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ dd x + x + dd y = f ∧ dd x + dd y - y = g

/-- The system has exactly one solution, and it is computed without an integral. -/
theorem solves_iff {f g : ℝ → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x y : ℝ → E) :
    Solves f g x y ↔ x = f - dd f + dd g ∧ y = dd f - dd g - g := by
  constructor
  · rintro ⟨hx, hy, e₁, e₂⟩
    -- the difference of the equations
    have sum : x + y = f - g := by rw [← e₁, ← e₂]; abel
    have sum₂ : dd x + dd y = dd f - dd g := by rw [← dd_plus hx hy, sum, dd_minus hf hg]
    constructor
    · calc x = (dd x + x + dd y) - (dd x + dd y) := by abel
        _ = f - dd f + dd g := by rw [e₁, sum₂]; abel
    · calc y = (dd x + dd y) - (dd x + dd y - y) := by abel
        _ = dd f - dd g - g := by rw [e₂, sum₂]
  · rintro ⟨hx, hy⟩
    have sx : ContDiff ℝ ∞ x := hx ▸ (hf.sub (dd_smooth hf)).add (dd_smooth hg)
    have sy : ContDiff ℝ ∞ y := hy ▸ ((dd_smooth hf).sub (dd_smooth hg)).sub hg
    have sum₂ : dd x + dd y = dd f - dd g := by
      rw [← dd_plus sx sy, ← dd_minus hf hg]
      congr 1
      rw [hx, hy]
      abel
    refine ⟨sx, sy, ?_, ?_⟩
    · rw [add_right_comm, sum₂, hx]
      abel
    · rw [sum₂, hy]
      abel

end Direct

/-- The matrix of the system. -/
def first : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X ^ 2 + 1, X ^ 2; X ^ 2, X ^ 2 - 1]

/-- The matrix of `x'' = y`, `y'' = x`. -/
def second : Matrix (Fin 2) (Fin 2) ℂ[X] := !![X ^ 2, -1; -1, X ^ 2]

theorem first_det : first.det = -1 := by
  rw [first, Matrix.det_fin_two_of]
  ring

theorem second_det : second.det = X ^ 4 - 1 := by
  rw [second, Matrix.det_fin_two_of]
  ring

theorem second_degree : second.det.natDegree = 4 := by
  rw [second_det]
  compute_degree!

/-- The matrix `first` gives the left sides of the system. -/
theorem first_system (x y : smooth) :
    act first ![AEval'.of D x, AEval'.of D y] =
      ![AEval'.of D (D (D x) + x + D (D y)), AEval'.of D (D (D x) + D (D y) - y)] := by
  have e : ![AEval'.of D x, AEval'.of D y] = fun j => AEval'.of D (![x, y] j) := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  funext i
  rw [act_of, Fin.sum_univ_two]
  fin_cases i
  · simp [first, pow_two]
  · simp [first, pow_two, add_sub_assoc]

/-- The pairs of smooth functions with `x'' + x + y'' = 0` and `x'' + y'' - y = 0`. -/
def firstSpace : Submodule ℂ (smooth × smooth) where
  carrier := {p | D (D p.1) + p.1 + D (D p.2) = 0 ∧ D (D p.1) + D (D p.2) - p.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨h₁, h₂⟩ ⟨k₁, k₂⟩
    constructor
    · rw [← add_zero (0 : smooth)]
      nth_rw 1 [← h₁]
      rw [← k₁]
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
    · rw [← add_zero (0 : smooth)]
      nth_rw 1 [← h₂]
      rw [← k₂]
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
  smul_mem' := by
    rintro c p ⟨h₁, h₂⟩
    constructor
    · rw [← smul_zero c, ← h₁]
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]
    · rw [← smul_zero c, ← h₂]
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_sub]

/-- The pairs of smooth functions with `x'' = y` and `y'' = x`. -/
def secondSpace : Submodule ℂ (smooth × smooth) where
  carrier := {p | D (D p.1) = p.2 ∧ D (D p.2) = p.1}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨h₁, h₂⟩ ⟨k₁, k₂⟩
    simp [h₁, h₂, k₁, k₂]
  smul_mem' := by
    rintro c p ⟨h₁, h₂⟩
    simp [h₁, h₂]

theorem first_count : Module.rank ℂ firstSpace = 0 := by
  have e := pairsEquiv D first firstSpace fun x y => by
    rw [Fin.forall_fin_two]
    change _ ∧ _ ↔ _
    simp [first, pow_two, add_sub_assoc]
  rw [e.rank_eq, (constants functions.count).2.1 2 first (by rw [first_det]; simp), first_det]
  simp

theorem second_count : Module.rank ℂ secondSpace = 4 := by
  have e := pairsEquiv D second secondSpace fun x y => by
    rw [Fin.forall_fin_two]
    change _ ∧ _ ↔ _
    simp [second, pow_two, ← sub_eq_add_neg, sub_eq_zero, neg_add_eq_sub]
  rw [e.rank_eq, (constants functions.count).2.1 2 second fun h => ?_, second_degree]
  · rfl
  · have := second_degree
    rw [h, natDegree_zero] at this
    omega

/-- `mod.grid.eg-no-constant`.  For smooth `f` and `g`, with values in any real normed space, the system
`x'' + x + y'' = f`, `x'' + y'' - y = g` has exactly one smooth solution, `x = f - f'' + g''` and
`y = f'' - g'' - g`.  Its matrix has the determinant `-1` of degree `0`, and the solutions for the right
side `0` form a space of dimension `0`.  For `x'' = y`, `y'' = x` the determinant is `t ^ 4 - 1`, and the
solutions form a space of dimension `4 = 2 + 2`. -/
theorem no_constant :
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : ℝ → E),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        Solves f g (f - dd f + dd g) (dd f - dd g - g) ∧
        ∀ x y, Solves f g x y → x = f - dd f + dd g ∧ y = dd f - dd g - g) ∧
    ((∀ x y : smooth, act first ![AEval'.of D x, AEval'.of D y] =
        ![AEval'.of D (D (D x) + x + D (D y)), AEval'.of D (D (D x) + D (D y) - y)]) ∧
      first.det = -1 ∧ first.det.natDegree = 0 ∧ Module.rank ℂ firstSpace = 0) ∧
    (second.det = X ^ 4 - 1 ∧ second.det.natDegree = 4 ∧ Module.rank ℂ secondSpace = 4) :=
  ⟨fun _ _ _ _ _ hf hg => ⟨(solves_iff hf hg _ _).2 ⟨rfl, rfl⟩, fun x y => (solves_iff hf hg x y).1⟩,
    ⟨first_system, first_det, by rw [first_det]; simp, first_count⟩,
    second_det, second_degree, second_count⟩

end Arche.Lessons.Next.N9Grid.NoConstant
