import Mathlib

namespace Trial

variable {G : Type*} [Group G]

/-- Left multiplication by `a`. -/
def λ_ (a : G) : G → G := fun x => a * x

/-- Right multiplication by `a`. -/
def ρ_ (a : G) : G → G := fun x => x * a

/-- (a): rows compose as the product of their labels. -/
theorem lambda_comp (a b : G) : λ_ a ∘ λ_ b = λ_ (a * b) := by
  funext x
  exact (mul_assoc a b x).symm

/-- (a): columns compose in the opposite order. -/
theorem rho_comp (a b : G) : ρ_ a ∘ ρ_ b = ρ_ (b * a) := by
  funext x
  exact mul_assoc x b a

/-- (a): every row commutes with every column. -/
theorem lambda_commute_rho (a b : G) : λ_ a ∘ ρ_ b = ρ_ b ∘ λ_ a := by
  funext x
  exact (mul_assoc a x b).symm

/-- (b): a map that commutes with every column is left multiplication by its value at `e`. -/
theorem eq_lambda_of_commute_rho (φ : G → G) (h : ∀ b : G, φ ∘ ρ_ b = ρ_ b ∘ φ) :
    φ = λ_ (φ 1) := by
  funext x
  have hx : x = ρ_ x 1 := (one_mul x).symm
  calc
    φ x = φ (ρ_ x 1) := by rw [hx]
    _ = (φ ∘ ρ_ x) 1 := rfl
    _ = (ρ_ x ∘ φ) 1 := by rw [h x]
    _ = φ 1 * x := rfl

/-- Every result of the solution: the three identities of (a), and the characterisation (b).
Remarks on the multiplication table and the citation of the rows test are out of scope. -/
theorem main :
    (∀ {G : Type*} [Group G] (a b : G),
        ((fun x : G => a * x) ∘ (fun x : G => b * x) = fun x : G => (a * b) * x) ∧
        ((fun x : G => x * a) ∘ (fun x : G => x * b) = fun x : G => x * (b * a)) ∧
        ((fun x : G => a * x) ∘ (fun x : G => x * b) =
          (fun x : G => x * b) ∘ (fun x : G => a * x))) ∧
    (∀ {G : Type*} [Group G] (φ : G → G),
        (∀ b : G, φ ∘ (fun x : G => x * b) = (fun x : G => x * b) ∘ φ) →
        φ = fun x : G => φ 1 * x) := by
  refine ⟨?_, ?_⟩
  · intro G _ a b
    exact ⟨lambda_comp a b, rho_comp a b, lambda_commute_rho a b⟩
  · intro G _ φ h
    exact eq_lambda_of_commute_rho φ h

end Trial
