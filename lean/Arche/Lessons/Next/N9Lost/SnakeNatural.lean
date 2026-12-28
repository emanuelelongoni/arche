import Arche.Lessons.ExactSequences.Snake

/-! A map between two diagrams of the snake lemma commutes with the connecting maps
(`mod.lost.snake-natural`). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.SnakeNatural

open Function

/-- A diagram as in `mod.exact.snake`: `A → B → C → 0` and `0 → A' → B' → C'` are exact, and the
vertical maps `α, β, γ` commute with the horizontal ones. -/
structure Diagram (R A B C A' B' C' : Type*) [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    [AddCommGroup C'] [Module R C'] where
  f : A →ₗ[R] B
  g : B →ₗ[R] C
  f' : A' →ₗ[R] B'
  g' : B' →ₗ[R] C'
  α : A →ₗ[R] A'
  β : B →ₗ[R] B'
  γ : C →ₗ[R] C'
  top : Exact f g
  g_surjective : Surjective g
  f'_injective : Injective f'
  bottom : Exact f' g'
  left : ∀ a, β (f a) = f' (α a)
  right : ∀ b, γ (g b) = g' (β b)

section

variable {R A B C A' B' C' : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

/-- The rule for the connecting map: if `g(b) = c` and `f'(a') = β(b)`, then `δ(c)` is the class
of `a'`. -/
def IsConnecting (D : Diagram R A B C A' B' C')
    (δ : LinearMap.ker D.γ →ₗ[R] A' ⧸ LinearMap.range D.α) : Prop :=
  ∀ (c : LinearMap.ker D.γ) (b : B) (a' : A'), D.g b = c → D.f' a' = D.β b →
    δ c = (LinearMap.range D.α).mkQ a'

/-- The choices of `mod.exact.snake` can be made. -/
theorem choices (D : Diagram R A B C A' B' C') (c : LinearMap.ker D.γ) :
    ∃ b a', D.g b = c ∧ D.f' a' = D.β b := by
  obtain ⟨b, hb⟩ := D.g_surjective c
  obtain ⟨a', ha'⟩ := (D.bottom (D.β b)).mp (by rw [← D.right, hb]; exact c.2)
  exact ⟨b, a', hb, ha'⟩

/-- By `mod.exact.snake` exactly one linear map obeys the rule. -/
theorem existsUnique (D : Diagram R A B C A' B' C') : ∃! δ, IsConnecting D δ := by
  obtain ⟨-, -, -, -, δ, -, -, -, -, rule, -⟩ := ExactSequences.Snake.canonical D.f D.g D.f' D.g'
    D.α D.β D.γ D.top D.g_surjective D.f'_injective D.bottom D.left D.right
  refine ⟨δ, rule, fun δ' h' => LinearMap.ext fun c => ?_⟩
  obtain ⟨b, a', hb, ha'⟩ := choices D c
  exact (h' c b a' hb ha').trans (rule c b a' hb ha').symm

end

section Induced

variable {R X X' Y Y' : Type*} [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup X']
  [Module R X'] [AddCommGroup Y] [Module R Y] [AddCommGroup Y'] [Module R Y']

/-- The induced map between the kernels of `φ` and `ψ`. -/
def onKer (φ : X →ₗ[R] X') (ψ : Y →ₗ[R] Y') (p : X →ₗ[R] Y) (p' : X' →ₗ[R] Y')
    (h : ∀ x, p' (φ x) = ψ (p x)) : LinearMap.ker φ →ₗ[R] LinearMap.ker ψ :=
  p.restrict fun x hx => by
    rw [LinearMap.mem_ker, ← h, LinearMap.mem_ker.mp hx, map_zero]

/-- The induced map between the cokernels of `φ` and `ψ`. -/
def onCoker (φ : X →ₗ[R] X') (ψ : Y →ₗ[R] Y') (p : X →ₗ[R] Y) (p' : X' →ₗ[R] Y')
    (h : ∀ x, p' (φ x) = ψ (p x)) :
    (X' ⧸ LinearMap.range φ) →ₗ[R] (Y' ⧸ LinearMap.range ψ) :=
  (LinearMap.range φ).mapQ (LinearMap.range ψ) p' (by
    rintro _ ⟨x, rfl⟩
    exact ⟨p x, (h x).symm⟩)

end Induced

/-- Certifies `mod.lost.snake-natural.proof`. In each diagram exactly one map `δ` obeys the rule of
the snake lemma, and the square of `δ` and `δ₂` commutes. Here `a, b, c, a', b', c'` are the maps
from the first diagram to the second. -/
theorem snake_natural {R A B C A' B' C' A₂ B₂ C₂ A₂' B₂' C₂' : Type*} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    [AddCommGroup C'] [Module R C']
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂] [AddCommGroup C₂] [Module R C₂]
    [AddCommGroup A₂'] [Module R A₂'] [AddCommGroup B₂'] [Module R B₂']
    [AddCommGroup C₂'] [Module R C₂']
    (D : Diagram R A B C A' B' C') (D₂ : Diagram R A₂ B₂ C₂ A₂' B₂' C₂')
    (a : A →ₗ[R] A₂) (b : B →ₗ[R] B₂) (c : C →ₗ[R] C₂)
    (a' : A' →ₗ[R] A₂') (b' : B' →ₗ[R] B₂') (c' : C' →ₗ[R] C₂')
    -- the squares with two horizontal maps of the diagrams
    (_hf : ∀ x, b (D.f x) = D₂.f (a x)) (hg : ∀ y, c (D.g y) = D₂.g (b y))
    (hf' : ∀ x, b' (D.f' x) = D₂.f' (a' x)) (_hg' : ∀ y, c' (D.g' y) = D₂.g' (b' y))
    -- the squares with two vertical maps of the diagrams
    (hα : ∀ x, a' (D.α x) = D₂.α (a x)) (hβ : ∀ y, b' (D.β y) = D₂.β (b y))
    (hγ : ∀ z, c' (D.γ z) = D₂.γ (c z)) :
    (∃! δ, IsConnecting D δ) ∧ (∃! δ₂, IsConnecting D₂ δ₂) ∧
    ∀ δ δ₂, IsConnecting D δ → IsConnecting D₂ δ₂ →
      onCoker D.α D₂.α a a' hα ∘ₗ δ = δ₂ ∘ₗ onKer D.γ D₂.γ c c' hγ := by
  refine ⟨existsUnique D, existsUnique D₂, fun δ δ₂ h h₂ => LinearMap.ext fun z => ?_⟩
  -- the choices in the first diagram
  obtain ⟨y, x', hy, hx'⟩ := choices D z
  -- their images are allowed choices in the second
  have hy₂ : D₂.g (b y) = onKer D.γ D₂.γ c c' hγ z := by
    rw [← hg, hy]; rfl
  have hx₂ : D₂.f' (a' x') = D₂.β (b y) := by rw [← hf', hx', hβ]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h z y x' hy hx', h₂ _ _ _ hy₂ hx₂]
  rfl

end Arche.Lessons.Next.N9Lost.SnakeNatural
