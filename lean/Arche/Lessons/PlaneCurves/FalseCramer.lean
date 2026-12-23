import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

namespace Arche.Lessons.PlaneCurves.FalseCramer

open MvPolynomial LinearAlgebra.Projectivization

/-- A form vanishes at a point of the projective plane: at every vector that represents it. -/
def VanishesAt {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) (P : ℙ k (Fin 3 → k)) : Prop :=
  ∀ (v : Fin 3 → k) (hv : v ≠ 0), Projectivization.mk k v hv = P → eval v F = 0

/-- The refuted claim over the field `k`: through nine different points there is, up to constant
factors, exactly one nonzero form of degree three. -/
def NinePointsDetermineACubic (k : Type*) [Field k] : Prop :=
  ∀ P : Fin 9 → ℙ k (Fin 3 → k), Function.Injective P →
    ∃ F : MvPolynomial (Fin 3) k, F.IsHomogeneous 3 ∧ F ≠ 0 ∧ (∀ n, VanishesAt F (P n)) ∧
      ∀ G : MvPolynomial (Fin 3) k, G.IsHomogeneous 3 → G ≠ 0 → (∀ n, VanishesAt G (P n)) →
        ∃ c : k, c ≠ 0 ∧ G = C c * F

variable {k : Type*} [Field k]

/-- The vector `(i, j, 1)` with `i, j` in `{-1, 0, 1}`. -/
def vec (k : Type*) [Field k] (n : Fin 3 × Fin 3) : Fin 3 → k :=
  ![((n.1 : ℕ) : k) - 1, ((n.2 : ℕ) : k) - 1, 1]

lemma vec_ne_zero (n : Fin 3 × Fin 3) : vec k n ≠ 0 := by
  intro h
  simpa [vec] using congrFun h 2

/-- The nine points of the lattice. -/
def pt (k : Type*) [Field k] (n : Fin 3 × Fin 3) : ℙ k (Fin 3 → k) :=
  Projectivization.mk k (vec k n) (vec_ne_zero n)

lemma pt_injective [CharZero k] : Function.Injective (pt k) := by
  intro m n h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).1 h
  have h2 : a = 1 := by simpa [vec] using congrFun ha 2
  subst h2
  have h0 : ((n.1 : ℕ) : k) = ((m.1 : ℕ) : k) := by simpa [vec] using congrFun ha 0
  have h1 : ((n.2 : ℕ) : k) = ((m.2 : ℕ) : k) := by simpa [vec] using congrFun ha 1
  exact Prod.ext (Fin.ext (Nat.cast_injective h0).symm) (Fin.ext (Nat.cast_injective h1).symm)

/-- The three vertical lines. -/
noncomputable def F (k : Type*) [Field k] : MvPolynomial (Fin 3) k :=
  X 0 * (X 0 - X 2) * (X 0 + X 2)

/-- The three horizontal lines. -/
noncomputable def G (k : Type*) [Field k] : MvPolynomial (Fin 3) k :=
  X 1 * (X 1 - X 2) * (X 1 + X 2)

lemma F_eq : F k = X 0 ^ 3 - X 0 * X 2 ^ 2 := by rw [F]; ring

lemma G_eq : G k = X 1 ^ 3 - X 1 * X 2 ^ 2 := by rw [G]; ring

lemma combination_homogeneous (a b : k) : (C a * F k + C b * G k).IsHomogeneous 3 := by
  have hX (i : Fin 3) : (X i : MvPolynomial (Fin 3) k).IsHomogeneous 1 := isHomogeneous_X _ _
  have hF : (F k).IsHomogeneous 3 := ((hX 0).mul ((hX 0).sub (hX 2))).mul ((hX 0).add (hX 2))
  have hG : (G k).IsHomogeneous 3 := ((hX 1).mul ((hX 1).sub (hX 2))).mul ((hX 1).add (hX 2))
  have h (c : k) {H : MvPolynomial (Fin 3) k} (hH : H.IsHomogeneous 3) :
      (C c * H).IsHomogeneous 3 := by simpa using (isHomogeneous_C (Fin 3) c).mul hH
  exact (h a hF).add (h b hG)

/-- Each form of the family is zero at the nine points. -/
lemma combination_vanishes (a b : k) (n : Fin 3 × Fin 3) :
    VanishesAt (C a * F k + C b * G k) (pt k n) := by
  intro v hv h
  obtain ⟨t, rfl⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).1 h
  have key (m : Fin 3) : (((m : ℕ) : k) - 1) * (((m : ℕ) : k) - 1 - 1) * (((m : ℕ) : k) - 1 + 1) = 0 := by
    fin_cases m <;> norm_num
  simp only [F, G, vec, map_add, map_mul, map_sub, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val]
  linear_combination a * t ^ 3 * key n.1 + b * t ^ 3 * key n.2

/-- The two forms are linearly independent: look at the points `(2:0:1)` and `(0:2:1)`. -/
lemma independent [CharZero k] {a b : k} (h : C a * F k + C b * G k = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg (eval ![2, 0, 1]) h
  have h2 := congrArg (eval ![0, 2, 1]) h
  simp [F, G] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- The family of cubics refutes the claim over each field of characteristic zero. -/
lemma main.{v} (k : Type v) [Field k] [CharZero k] :
      Function.Injective (pt k) ∧
      F k = X 0 ^ 3 - X 0 * X 2 ^ 2 ∧ G k = X 1 ^ 3 - X 1 * X 2 ^ 2 ∧
      (∀ (a b : k), (C a * F k + C b * G k).IsHomogeneous 3 ∧
        ∀ n, VanishesAt (C a * F k + C b * G k) (pt k n)) ∧
      (∀ c : k, F k ≠ C c * G k) ∧ (∀ c : k, G k ≠ C c * F k) ∧
      ¬ NinePointsDetermineACubic k := by
    have hF (c : k) : F k ≠ C c * G k := fun h =>
      one_ne_zero (independent (k := k) (a := 1) (b := -c) (by rw [h]; simp)).1
    have hG (c : k) : G k ≠ C c * F k := fun h =>
      one_ne_zero (independent (k := k) (a := -c) (b := 1) (by rw [h]; simp)).2
    refine ⟨pt_injective, F_eq, G_eq,
      fun a b => ⟨combination_homogeneous a b, combination_vanishes a b⟩, hF, hG, fun h => ?_⟩
    obtain ⟨H, -, -, -, hu⟩ := h (pt k ∘ (finProdFinEquiv (m := 3) (n := 3)).symm)
      (pt_injective.comp (Equiv.injective _))
    have f3 : (F k).IsHomogeneous 3 := by simpa using combination_homogeneous (k := k) 1 0
    have g3 : (G k).IsHomogeneous 3 := by simpa using combination_homogeneous (k := k) 0 1
    have f0 : F k ≠ 0 := fun h => hF 0 (by simp [h])
    have g0 : G k ≠ 0 := fun h => hG 0 (by simp [h])
    obtain ⟨c, hc, h1⟩ := hu (F k) f3 f0 fun n => by
      simpa using combination_vanishes (k := k) 1 0 (finProdFinEquiv.symm n)
    obtain ⟨d, -, h2⟩ := hu (G k) g3 g0 fun n => by
      simpa using combination_vanishes (k := k) 0 1 (finProdFinEquiv.symm n)
    refine hG (d * c⁻¹) ?_
    rw [h2, h1, ← mul_assoc, ← C_mul, inv_mul_cancel_right₀ hc]

/-- geo.plane-curves.false-cramer.witness. Over every field of characteristic zero the nine
points `(i:j:1)` are different, all forms `aF + bG` vanish at them, and `F`, `G` are not multiples
of each other. So the claim fails over every algebraically closed field of characteristic zero,
and there is such a field. -/
theorem witness.{u} :
    (∀ (k : Type u) [Field k] [CharZero k],
      Function.Injective (pt k) ∧
      F k = X 0 ^ 3 - X 0 * X 2 ^ 2 ∧ G k = X 1 ^ 3 - X 1 * X 2 ^ 2 ∧
      (∀ (a b : k), (C a * F k + C b * G k).IsHomogeneous 3 ∧
        ∀ n, VanishesAt (C a * F k + C b * G k) (pt k n)) ∧
      (∀ c : k, F k ≠ C c * G k) ∧ (∀ c : k, G k ≠ C c * F k) ∧
      ¬ NinePointsDetermineACubic k) ∧
    ¬ ∀ (k : Type) [Field k] [IsAlgClosed k], NinePointsDetermineACubic k := by
  exact ⟨fun k => main k, fun h => (main (AlgebraicClosure ℚ)).2.2.2.2.2.2 (h _)⟩

end Arche.Lessons.PlaneCurves.FalseCramer
