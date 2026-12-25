import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.AllLampsOn

/-!
Certificates for the drills of `library/drills/dev.lin.dual.transpose.all-lamps-on.yaml`.

`Module.Dual K V` is the space `V*` of the linear functionals on `V`. For a linear map `T : V → Y`,
`T.dualMap` is the dual map `T* : Y* → V*`, `T*(g) = g ∘ T`. For a subspace `U` of `V` the set of the
functionals that are zero on `U` is `U.dualAnnihilator`. For a matrix `A`, `A *ᵥ x` is the column `Ax`,
`y ᵥ* A` is the row `yA`, and `y ⬝ᵥ b` is the number `yb`.
-/

open Module Matrix

/-! ### Measure afterwards -/

/-- The map `T(x, y) = (x + 2y, 3y, x)`. -/
def pullT : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ × ℚ where
  toFun v := (v.1 + 2 * v.2, 3 * v.2, v.1)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' a v := by ext <;> simp <;> ring

/-- The functional `g(a, b, c) = 2a + b - c`. -/
def pullG : Dual ℚ (ℚ × ℚ × ℚ) where
  toFun w := 2 * w.1 + w.2.1 - w.2.2
  map_add' v w := by simp; ring
  map_smul' a v := by simp; ring

/-- The matrix of `T`, with the rows `(1, 2)`, `(0, 3)`, `(1, 0)`. -/
def pullM : Matrix (Fin 3) (Fin 2) ℚ := !![1, 2; 0, 3; 1, 0]

/-- Drill `dev.lin.dual.transpose.all-lamps-on/pull-a-functional`. `g(T(x, y)) = rx + sy` holds for all
rational `x` and `y` exactly when `r = 1` and `s = 7`. The value is `2(x + 2y) + 3y - x = x + 7y`, and
this is the value of `T*(g)` at `(x, y)`. The matrix of `T` has the rows `(1, 2)`, `(0, 3)`, `(1, 0)`, and
the row `(2, 1, -1)` times this matrix is `(1, 7)`. -/
theorem pull_a_functional :
    (∀ r s : ℚ, (∀ x y : ℚ, pullG (pullT (x, y)) = r * x + s * y) ↔ r = 1 ∧ s = 7) ∧
    (∀ x y : ℚ, pullT (x, y) = (x + 2 * y, 3 * y, x)) ∧
    (∀ a b c : ℚ, pullG (a, b, c) = 2 * a + b - c) ∧
    (∀ x y : ℚ, pullG (pullT (x, y)) = 2 * (x + 2 * y) + 3 * y - x ∧
      2 * (x + 2 * y) + 3 * y - x = x + 7 * y ∧ pullT.dualMap pullG (x, y) = x + 7 * y) ∧
    ((∀ x y : ℚ, pullM *ᵥ ![x, y] =
        ![(pullT (x, y)).1, (pullT (x, y)).2.1, (pullT (x, y)).2.2]) ∧
      (∀ a b c : ℚ, pullG (a, b, c) = ![2, 1, -1] ⬝ᵥ ![a, b, c]) ∧
      ![2, 1, -1] ᵥ* pullM = ![1, 7]) := by
  have hT : ∀ x y : ℚ, pullT (x, y) = (x + 2 * y, 3 * y, x) := fun _ _ => rfl
  have hG : ∀ a b c : ℚ, pullG (a, b, c) = 2 * a + b - c := fun _ _ _ => rfl
  refine ⟨fun r s => ⟨fun h => ?_, ?_⟩, hT, hG, fun x y => ⟨by rw [hT, hG], by ring, ?_⟩,
    fun x y => ?_, fun a b c => ?_, ?_⟩
  · have h1 := h 1 0
    have h2 := h 0 1
    rw [hT, hG] at h1 h2
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ x y
    rw [hT, hG]; ring
  · rw [LinearMap.dualMap_apply, hT, hG]; ring
  · rw [hT]
    ext i; fin_cases i <;> simp [pullM, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · rw [hG]; simp [dotProduct, Fin.sum_univ_succ]; ring
  · ext i; fin_cases i <;> norm_num [pullM, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

/-- Drill `dev.lin.dual.transpose.all-lamps-on/which-direction`, for all linear maps `S : U → V` and
`T : V → Y` of vector spaces over any field. Option 1: `(T ∘ S)* = S* ∘ T*`. No basis occurs, so
option 3 is wrong. For a functional `g` on `Y`, `g ∘ (T ∘ S) = (g ∘ T) ∘ S = S*(T*(g))`.
Option 0: `T* ∘ S*` can be written down if `U = Y`. Even if all three spaces are the same it is in
general another map: over every field there are `S` and `T` from `K²` to itself with
`(T ∘ S)* ≠ T* ∘ S*`.
Option 2: `(T ∘ S)*` goes from `Y*` to `U*`, and `T ∘ S` from `U` to `Y`. They need not even share
injectivity: over every field there are `S` and `T` such that `T ∘ S` is injective and `(T ∘ S)*` is
not. -/
theorem which_direction {K : Type*} [Field K] :
    (∀ (U V Y : Type*) [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
      [AddCommGroup Y] [Module K Y] (S : U →ₗ[K] V) (T : V →ₗ[K] Y),
      (T ∘ₗ S).dualMap = S.dualMap ∘ₗ T.dualMap ∧
      ∀ g : Dual K Y, (T ∘ₗ S).dualMap g = g ∘ₗ (T ∘ₗ S) ∧
        g ∘ₗ (T ∘ₗ S) = (g ∘ₗ T) ∘ₗ S ∧ (g ∘ₗ T) ∘ₗ S = S.dualMap (T.dualMap g)) ∧
    (∃ S T : K × K →ₗ[K] K × K, (T ∘ₗ S).dualMap ≠ T.dualMap ∘ₗ S.dualMap) ∧
    (∃ (S : K →ₗ[K] K × K) (T : K × K →ₗ[K] K × K),
      Function.Injective (T ∘ₗ S) ∧ ¬ Function.Injective (T ∘ₗ S).dualMap) := by
  refine ⟨fun U V Y _ _ _ _ _ _ S T => ⟨rfl, fun g => ⟨rfl, rfl, rfl⟩⟩, ?_, ?_⟩
  · refine ⟨LinearMap.inl K K K ∘ₗ LinearMap.snd K K K,
      LinearMap.inl K K K ∘ₗ LinearMap.fst K K K, fun h => ?_⟩
    have := LinearMap.congr_fun (LinearMap.congr_fun h (LinearMap.fst K K K)) (0, 1)
    simp [LinearMap.dualMap_apply] at this
  · refine ⟨LinearMap.inl K K K, LinearMap.id, ?_, fun h => ?_⟩
    · rw [LinearMap.id_comp]; exact LinearMap.inl_injective
    · have h0 : LinearMap.snd K K K = 0 := h (by ext; simp [LinearMap.dualMap_apply])
      have := LinearMap.congr_fun h0 (0, 1)
      simp at this

/-! ### Is there an obstruction? -/

/-- Drill `dev.lin.dual.transpose.all-lamps-on/for-which-c`. The equations `x + y = 1`, `y + z = 5`,
`x - z = c` have a rational solution exactly when `c = -4`. The first left side minus the second is
`x - z`, and `1 - 5 = -4`. For `c = -4` one solution is `x = 1`, `y = 0`, `z = 5`. -/
theorem for_which_c :
    (∀ c : ℚ, (∃ x y z : ℚ, x + y = 1 ∧ y + z = 5 ∧ x - z = c) ↔ c = -4) ∧
    (∀ x y z : ℚ, (x + y) - (y + z) = x - z) ∧ (1 - 5 : ℚ) = -4 ∧
    ((1 : ℚ) + 0 = 1 ∧ (0 : ℚ) + 5 = 5 ∧ (1 : ℚ) - 5 = -4) := by
  refine ⟨fun c => ⟨?_, ?_⟩, fun x y z => by ring, by norm_num, by norm_num⟩
  · rintro ⟨x, y, z, h1, h2, h3⟩; linarith
  · rintro rfl; exact ⟨1, 0, 5, by norm_num⟩

/-- If `b` is not of the form `Ax`, then some row `y` has `yA = 0` and `yb ≠ 0`. -/
theorem exists_obstruction {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (hb : ¬ ∃ x, A *ᵥ x = b) : ∃ y : Fin m → K, y ᵥ* A = 0 ∧ y ⬝ᵥ b ≠ 0 := by
  have hb' : b ∉ LinearMap.range A.mulVecLin := fun ⟨x, hx⟩ => hb ⟨x, hx⟩
  obtain ⟨f, hf, h0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb' inferInstance
  have hy : ∀ v, (fun i => f (Pi.single i 1)) ⬝ᵥ v = f v := by
    intro v
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  refine ⟨fun i => f (Pi.single i 1), ?_, by rwa [hy]⟩
  refine dotProduct_eq_zero _ fun x => ?_
  rw [← dotProduct_mulVec, hy]
  have : f (A *ᵥ x) ∈ (LinearMap.range A.mulVecLin).map f := ⟨_, ⟨x, rfl⟩, rfl⟩
  rw [h0] at this
  exact (Submodule.mem_bot K).1 this

/-- Drill `dev.lin.dual.transpose.all-lamps-on/no-row-no-obstruction`, for every matrix `A` over every
field, with any numbers of rows and columns. If `y = 0` is the only row with `yA = 0`, then `Ax = b` has
a solution for every `b`. The reason: if `b` is not reached, some row `y ≠ 0` has `yA = 0` and `yb ≠ 0`.
Every functional on the columns is given by a row. The next part is the note: if there is a solution
and `yA = 0`, then `yb = 0`. So `Ax = b` has a solution exactly when `yb = 0` for all `y` with `yA = 0`,
and the condition of the drill is also necessary. -/
theorem no_row_no_obstruction {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    ((∀ y : Fin m → K, y ᵥ* A = 0 → y = 0) → ∀ b : Fin m → K, ∃ x : Fin n → K, A *ᵥ x = b) ∧
    (∀ b : Fin m → K, (¬ ∃ x : Fin n → K, A *ᵥ x = b) →
      ∃ y : Fin m → K, y ᵥ* A = 0 ∧ y ⬝ᵥ b ≠ 0 ∧ y ≠ 0) ∧
    (∀ f : Dual K (Fin m → K), ∃ y : Fin m → K, ∀ v, f v = y ⬝ᵥ v) ∧
    (∀ b : Fin m → K, (∃ x : Fin n → K, A *ᵥ x = b) ↔ ∀ y : Fin m → K, y ᵥ* A = 0 → y ⬝ᵥ b = 0) ∧
    ((∀ b : Fin m → K, ∃ x : Fin n → K, A *ᵥ x = b) → ∀ y : Fin m → K, y ᵥ* A = 0 → y = 0) := by
  have nec : ∀ b : Fin m → K, (∃ x : Fin n → K, A *ᵥ x = b) →
      ∀ y : Fin m → K, y ᵥ* A = 0 → y ⬝ᵥ b = 0 := by
    rintro b ⟨x, rfl⟩ y hy
    rw [dotProduct_mulVec, hy, zero_dotProduct]
  refine ⟨fun h b => ?_, fun b hb => ?_, fun f => ⟨fun i => f (Pi.single i 1), fun v => ?_⟩,
    fun b => ⟨nec b, fun h => ?_⟩, fun h y hy => dotProduct_eq_zero _ fun b => nec b (h b) y hy⟩
  · by_contra hb
    obtain ⟨y, hy, hyb⟩ := exists_obstruction A b hb
    exact hyb (by rw [h y hy, zero_dotProduct])
  · obtain ⟨y, hy, hyb⟩ := exists_obstruction A b hb
    exact ⟨y, hy, hyb, fun h0 => hyb (by rw [h0, zero_dotProduct])⟩
  · conv_lhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  · by_contra hb
    obtain ⟨y, hy, hyb⟩ := exists_obstruction A b hb
    exact hyb (h y hy)

/-! ### Turned round -/

/-- Drill `dev.lin.dual.transpose.all-lamps-on/dimensions-of-the-dual`. For every linear map
`T : V → Y` over any field with `dim V = 5`, `dim Y = 3` and `dim ker T = 3`, the image of `T` has
dimension `2`, the kernel of `T*` dimension `1`, and the image of `T*` dimension `2`. The kernel of `T*`
consists of the functionals that vanish on the image of `T`, and the image of `T*` of those that vanish
on the kernel of `T`. The next part is the note: in finite dimension the dimensions of a subspace and
of its annihilator add up to that of the space. The last part says that over every field there is such
a map. -/
theorem dimensions_of_the_dual {K : Type*} [Field K] :
    (∀ (V Y : Type*) [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y),
      finrank K V = 5 → finrank K Y = 3 → finrank K (LinearMap.ker T) = 3 →
      (finrank K (LinearMap.range T) = 2 ∧ finrank K (LinearMap.ker T.dualMap) = 1 ∧
        finrank K (LinearMap.range T.dualMap) = 2) ∧
      (∀ g : Dual K Y, g ∈ LinearMap.ker T.dualMap ↔ ∀ y ∈ LinearMap.range T, g y = 0) ∧
      (∀ f : Dual K V, f ∈ LinearMap.range T.dualMap ↔ ∀ v ∈ LinearMap.ker T, f v = 0)) ∧
    (∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (U : Submodule K V),
      finrank K U + finrank K U.dualAnnihilator = finrank K V) ∧
    (∃ T : (Fin 5 → K) →ₗ[K] (Fin 3 → K), finrank K (Fin 5 → K) = 5 ∧ finrank K (Fin 3 → K) = 3 ∧
      finrank K (LinearMap.ker T) = 3) := by
  refine ⟨fun V Y _ _ _ _ T hV hY hk => ?_, fun V _ _ _ U =>
    Subspace.finrank_add_finrank_dualAnnihilator_eq U, ?_⟩
  · have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
    have : FiniteDimensional K Y := FiniteDimensional.of_finrank_pos (by omega)
    have h1 := T.finrank_range_add_finrank_ker
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range T)
    rw [← LinearMap.ker_dualMap_eq_dualAnnihilator_range] at h2
    have h3 := LinearMap.finrank_range_dualMap_eq_finrank_range T
    refine ⟨⟨by omega, by omega, by omega⟩, fun g => ?_, fun f => ?_⟩
    · rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, Submodule.mem_dualAnnihilator]
    · rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  · let T : (Fin 5 → K) →ₗ[K] (Fin 3 → K) :=
      LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, 0]
    let L : (Fin 5 → K) →ₗ[K] (Fin 2 → K) := LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1]
    have hk : LinearMap.ker T = LinearMap.ker L := by
      ext v
      simp [T, L, LinearMap.mem_ker, funext_iff, Fin.forall_fin_succ]
    have hL : LinearMap.range L = ⊤ := by
      refine LinearMap.range_eq_top.2 fun w => ⟨![w 0, w 1, 0, 0, 0], ?_⟩
      ext i; fin_cases i <;> simp [L]
    refine ⟨T, by simp, by simp, ?_⟩
    have := L.finrank_range_add_finrank_ker
    rw [hL, finrank_top] at this
    simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    rw [hk]; omega

open Polynomial in
/-- Every real polynomial is a derivative. -/
theorem derivative_surjective : Function.Surjective (derivative (R := ℝ)) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, by simp⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [derivative_monomial]
    congr 1
    push_cast
    field_simp

open Polynomial in
/-- Drill `dev.lin.dual.transpose.all-lamps-on/injective-dual`. `D` is the derivative on all real
polynomials, and `D*(g) = g ∘ D`. Option 0: `D*` is injective and not surjective. So options 1, 2 and 3
are wrong. `D` is surjective; it sends every constant to `0` and is not injective. The functional
`p ↦ p(0)` is not `p ↦ g(p')` for any functional `g`: it is `1` at the constant `1`, and `g(1') = 0`. The
last part is the general reason: for every linear map over a field, `T*` is injective exactly when `T`
is surjective, and surjective exactly when `T` is injective. -/
theorem injective_dual :
    let D : ℝ[X] →ₗ[ℝ] ℝ[X] := derivative
    ((Function.Injective D.dualMap ∧ ¬ Function.Surjective D.dualMap) ∧
      ¬ (Function.Surjective D.dualMap ∧ ¬ Function.Injective D.dualMap) ∧
      ¬ (Function.Injective D.dualMap ∧ Function.Surjective D.dualMap) ∧
      ¬ (¬ Function.Injective D.dualMap ∧ ¬ Function.Surjective D.dualMap)) ∧
    (∀ (g : Dual ℝ ℝ[X]) (p : ℝ[X]), D.dualMap g p = g (derivative p)) ∧
    (Function.Surjective D ∧ (∀ a : ℝ, D (C a) = 0) ∧ ¬ Function.Injective D) ∧
    ((¬ ∃ g : Dual ℝ ℝ[X], ∀ p : ℝ[X], p.eval 0 = g (derivative p)) ∧
      (1 : ℝ[X]).eval 0 = 1 ∧ ∀ g : Dual ℝ ℝ[X], g (derivative 1) = 0) ∧
    (∀ (K V Y : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
      (T : V →ₗ[K] Y), (Function.Injective T.dualMap ↔ Function.Surjective T) ∧
        (Function.Surjective T.dualMap ↔ Function.Injective T)) := by
  intro D
  have hs : Function.Surjective D := derivative_surjective
  have hi : ¬ Function.Injective D := fun h => one_ne_zero (h (by simp [D] : D 1 = D 0))
  have h1 : Function.Injective D.dualMap := LinearMap.dualMap_injective_iff.2 hs
  have h2 : ¬ Function.Surjective D.dualMap := fun h => hi (LinearMap.dualMap_surjective_iff.1 h)
  refine ⟨⟨⟨h1, h2⟩, fun h => h2 h.1, fun h => h2 h.2, fun h => h.1 h1⟩, fun g p => rfl,
    ⟨hs, fun a => derivative_C, hi⟩, ⟨?_, by simp, fun g => by simp⟩,
    fun K V Y _ _ _ _ _ T => ⟨LinearMap.dualMap_injective_iff, LinearMap.dualMap_surjective_iff⟩⟩
  rintro ⟨g, hg⟩
  have := hg 1
  simp at this

end Arche.Drills.Items.AllLampsOn
