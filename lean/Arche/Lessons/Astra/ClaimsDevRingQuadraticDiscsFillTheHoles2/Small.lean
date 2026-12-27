import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Small

open Complex
noncomputable section

def point (w : ℂ) (p : ℤ × ℤ) := (p.1 : ℂ) + p.2*w

def small (w : ℂ) : Set ℂ := {z | z ∈ Set.range (point w) ∧ ‖z‖^2 ≤ 3}

def axis : Finset ℤ := {-2,-1,0,1,2}

def box (Q : ℤ × ℤ → ℤ) := (axis ×ˢ axis).filter fun p => Q p ≤ 3

lemma bound (x : ℤ) (h : x^2 ≤ 6) : x ∈ axis := by
  have h1 : x ≤ 2 := by by_contra! h'; nlinarith
  have h2 : -2 ≤ x := by by_contra! h'; nlinarith
  simp [axis]
  omega

lemma count (w : ℂ) (Q : ℤ × ℤ → ℤ) (hw : w.im ≠ 0)
    (norm : ∀ p, ‖point w p‖^2 = (Q p : ℝ))
    (low : ∀ x y, x^2 + y^2 ≤ 2 * Q (x,y)) :
    (small w).ncard = (box Q).card := by
  have inj : Function.Injective (point w) := by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    have hi := congrArg Complex.im h
    simp [point] at hi
    have e : y = b := hi.resolve_right hw
    subst b
    simpa [point] using h
  have eq : small w = point w '' (box Q : Set (ℤ × ℤ)) := by
    ext z
    constructor
    · rintro ⟨⟨⟨x,y⟩,rfl⟩,hz⟩
      rw [norm] at hz
      have hq : Q (x,y) ≤ 3 := by exact_mod_cast hz
      have hl := low x y
      refine ⟨(x,y), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨bound x (by nlinarith [sq_nonneg y]),bound y (by nlinarith [sq_nonneg x])⟩,hq⟩
    · rintro ⟨p,hp,rfl⟩
      refine ⟨⟨p,rfl⟩,?_⟩
      rw [norm]
      have hq := (Finset.mem_filter.mp hp).2
      exact_mod_cast hq
  rw [eq,Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset]

def root (n : ℤ) := (Real.sqrt n : ℂ) * I
def half (n : ℤ) := (1 + root n) / 2

lemma rect (n : ℤ) (hn : 2 ≤ n) :
    (small (root n)).ncard = (box (fun p => p.1^2 + n*p.2^2)).card := by
  have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply count
  · simp [root,(Real.sqrt_pos.mpr h).ne']
  · intro p
    rw [← Complex.normSq_eq_norm_sq]
    simp [point, root, Complex.normSq_apply]
    nlinarith [congrArg (fun z => (p.2 : ℝ)^2 * z) (Real.sq_sqrt h.le)]
  · intro x y
    dsimp
    nlinarith [mul_nonneg (show 0 ≤ n-2 by omega) (sq_nonneg y),sq_nonneg x,sq_nonneg y]

lemma finer (k : ℤ) (hk : 2 ≤ k) :
    (small (half (4*k-1))).ncard = (box (fun p => p.1^2 + p.1*p.2 + k*p.2^2)).card := by
  have h : 0 < ((4*k-1 : ℤ) : ℝ) := by exact_mod_cast (show 0 < 4*k-1 by omega)
  apply count
  · push_cast at h
    simp [half,root,(Real.sqrt_pos.mpr h).ne']
  · intro p
    rw [← Complex.normSq_eq_norm_sq]
    have e := congrArg (fun z => (p.2 : ℝ)^2 * z) (Real.sq_sqrt h.le)
    push_cast at e
    simp [point, half, root, Complex.normSq_apply]
    linear_combination e / 4
  · intro x y
    dsimp
    nlinarith [mul_nonneg (show 0 ≤ k-2 by omega) (sq_nonneg y),sq_nonneg (x+y),sq_nonneg y]

theorem certificate :
    (small (root 2)).ncard = 9 ∧ (small (root 6)).ncard = 3 ∧
    (small (half 7)).ncard = 7 ∧ (small (half 15)).ncard = 3 := by
  rw [rect 2 (by decide),rect 6 (by decide),show (7:ℤ) = 4*2-1 by decide,
    show (15:ℤ) = 4*4-1 by decide, finer 2 (by decide),finer 4 (by decide)]
  decide +kernel

end
end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Small
