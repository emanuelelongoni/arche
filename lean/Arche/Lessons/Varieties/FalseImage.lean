import Arche.Lessons.Varieties.SharedA
import Mathlib.Algebra.MvPolynomial.Funext

/-! The image of a closed set under a polynomial map need not be closed, and not even the
intersection of an open and a closed set. -/

namespace Arche.Lessons.Varieties.FalseImage

open MvPolynomial Arche.Lessons.Varieties.Shared Arche.Lessons.Varieties.SharedA

variable {K : Type*} [Field K]

/-- The polynomial map with the coordinates `p_1, …, p_m`. -/
noncomputable def polyMap {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) K) (x : Fin n → K) :
    Fin m → K := fun j => eval x (p j)

/-- A polynomial in one variable that is zero at all `c ≠ 0` is zero, as `K` is infinite; so it is
zero at `0`. Here the polynomial is `f` along the line with the coordinates `u_i(T)`. -/
theorem zero_at_zero [Infinite K] {m : ℕ} (f : MvPolynomial (Fin m) K) (u : Fin m → Polynomial K)
    (h : ∀ c : K, c ≠ 0 → eval (fun i => (u i).eval c) f = 0) :
    eval (fun i => (u i).eval 0) f = 0 := by
  have hev : ∀ c, (aeval u f).eval c = eval (fun i => (u i).eval c) f := fun c => by
    rw [← aeval_eq_eval, ← Polynomial.coe_aeval_eq_eval]
    exact congrArg (fun g : MvPolynomial (Fin m) K →ₐ[K] K => g f)
      (comp_aeval u (Polynomial.aeval c))
  have hinf : Set.Infinite {c : K | (aeval u f).IsRoot c} :=
    (Set.finite_singleton (0 : K)).infinite_compl.mono fun c hc => (hev c).trans (h c hc)
  rw [← hev, Polynomial.eq_zero_of_infinite_isRoot _ hinf, Polynomial.eval_zero]

/-- The hyperbola `xy = 1`. -/
def hyperbola : Set (Fin 2 → K) := {x | x 0 * x 1 = 1}

theorem hyperbola_closed : Closed (hyperbola : Set (Fin 2 → K)) :=
  ⟨{X 0 * X 1 - 1}, by ext x; simp [zeros, hyperbola, sub_eq_zero]⟩

/-- Its projection to the first axis is `K ∖ {0}`. -/
theorem hyperbola_image :
    polyMap ![X 0] '' (hyperbola : Set (Fin 2 → K)) = {x : Fin 1 → K | x 0 ≠ 0} := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : x 0 * x 1 = 1 := hx
    simpa [polyMap] using left_ne_zero_of_mul_eq_one hx
  · intro ha
    refine ⟨![a 0, (a 0)⁻¹], by simpa [hyperbola] using mul_inv_cancel₀ ha, ?_⟩
    funext j
    rw [Subsingleton.elim j 0]
    simp [polyMap]

theorem hyperbola_image_not_closed [Infinite K] :
    ¬ Closed (polyMap ![X 0] '' (hyperbola : Set (Fin 2 → K))) := by
  rw [hyperbola_image]
  rintro ⟨J, hJ⟩
  have h0 : (fun _ => 0 : Fin 1 → K) ∈ zeros J := fun f hf => by
    simpa using zero_at_zero f (fun _ => Polynomial.X) fun c hc => by
      have : (fun _ => c : Fin 1 → K) ∈ zeros J := hJ ▸ hc
      simpa using this f hf
  rw [← hJ] at h0
  exact h0 rfl

/-- The image `M` of the plane under `(x, y) ↦ (x, xy)`: the points with `a ≠ 0` and `(0,0)`. -/
theorem plane_image : polyMap ![X 0, X 0 * X 1] '' (Set.univ : Set (Fin 2 → K)) =
    {x | x 0 ≠ 0 ∨ x = 0} := by
  ext a
  constructor
  · rintro ⟨x, -, rfl⟩
    by_cases h : x 0 = 0
    · right
      funext j
      fin_cases j <;> simp [polyMap, h]
    · left
      simpa [polyMap] using h
  · rintro (h | rfl)
    · refine ⟨![a 0, (a 0)⁻¹ * a 1], trivial, ?_⟩
      funext j
      fin_cases j
      · simp [polyMap]
      · simp [polyMap, mul_inv_cancel_left₀ h]
    · refine ⟨0, trivial, ?_⟩
      funext j
      fin_cases j <;> simp [polyMap]

theorem plane_image_not_locally_closed [Infinite K] (O C : Set (Fin 2 → K)) (hO : Closed Oᶜ)
    (hC : Closed C) : polyMap ![X 0, X 0 * X 1] '' (Set.univ : Set (Fin 2 → K)) ≠ O ∩ C := by
  rw [plane_image]
  intro hM
  -- a polynomial that is zero on `M` is zero, so `C` is the plane
  have hCu : C = Set.univ := by
    obtain ⟨J, rfl⟩ := hC
    refine Set.eq_univ_of_forall fun x f hf => ?_
    have hf0 : ∀ y : Fin 2 → K, y 0 ≠ 0 → eval y f = 0 := fun y hy => by
      have : y ∈ O ∩ zeros J := hM ▸ Or.inl hy
      exact this.2 f hf
    have hprod : f * X 0 = 0 := MvPolynomial.funext fun y => by
      rw [map_mul, eval_X, map_zero]
      by_cases hy : y 0 = 0
      · rw [hy, mul_zero]
      · rw [hf0 y hy, zero_mul]
    rw [(mul_eq_zero.1 hprod).resolve_right (X_ne_zero _), map_zero]
  rw [hCu, Set.inter_univ] at hM
  -- so `M` is open, and its part in the line `x = 0` is the one point `(0,0)`
  obtain ⟨J, hJ⟩ := hO
  have h0 : (0 : Fin 2 → K) ∈ zeros J := fun f hf => by
    have := zero_at_zero f ![0, Polynomial.X] fun c hc => by
      have hc' : (![0, c] : Fin 2 → K) ∈ zeros J := by
        rw [← hJ, ← hM]
        rintro (h | h)
        · exact h rfl
        · exact hc (congrFun h 1)
      convert hc' f hf using 3
      funext j
      fin_cases j <;> simp
    convert this using 3
    funext j
    fin_cases j <;> simp
  rw [← hJ, ← hM] at h0
  exact h0 (Or.inr rfl)

/-- `geo.varieties.false-image.witness`. Over every algebraically closed field the image of a closed
set under a polynomial map need not be closed, and it need not be the intersection of an open set
`O` and a closed set `C`: both claims of `geo.varieties.false-image` are false. -/
theorem falseImage (K : Type*) [Field K] [IsAlgClosed K] :
    (¬ ∀ (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) K) (V : Set (Fin n → K)), Closed V →
      Closed (polyMap p '' V)) ∧
    ¬ ∀ (n m : ℕ) (p : Fin m → MvPolynomial (Fin n) K) (V : Set (Fin n → K)), Closed V →
      ∃ O C : Set (Fin m → K), Closed Oᶜ ∧ Closed C ∧ polyMap p '' V = O ∩ C := by
  have : Infinite K := IsAlgClosed.instInfinite
  refine ⟨fun h => hyperbola_image_not_closed (h _ _ _ _ hyperbola_closed), fun h => ?_⟩
  obtain ⟨O, C, hO, hC, e⟩ := h 2 2 ![X 0, X 0 * X 1] Set.univ ⟨∅, by ext; simp [zeros]⟩
  exact plane_image_not_locally_closed O C hO hC e

end Arche.Lessons.Varieties.FalseImage
