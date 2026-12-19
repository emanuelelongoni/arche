import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Linear.DualKernel

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- lin.maps.annihilator: the functionals vanishing on every member of X. -/
def annihilator (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (X : Set V) : Set (Dual K V) := {k | ∀ x ∈ X, k x = 0}

/-- lin.maps.dual-kernel, following lin.maps.dual-kernel.proof. -/
theorem dualKernel (f : V →ₗ[K] W) :
    (LinearMap.ker (f.dualMap : Dual K W →ₗ[K] Dual K V) : Set (Dual K W)) =
      annihilator K (Set.range f) := by
  -- lin.maps.dual-kernel.proof, step 1: unfold the dual map.
  have «unfold» : ∀ k : Dual K W, k ∈ LinearMap.ker f.dualMap ↔ k.comp f = 0 := by
    intro k
    have pull : f.dualMap k = k.comp f := rfl
    rw [LinearMap.mem_ker, pull]
  -- lin.maps.dual-kernel.proof, step 2: evaluate the functional at each vector.
  have evaluate : ∀ k : Dual K W, k.comp f = 0 ↔ ∀ v : V, k (f v) = 0 := by
    intro k
    constructor
    · intro h v
      exact congrArg (fun g : Dual K V => g v) h
    · intro h
      apply LinearMap.ext
      intro v
      exact h v
  -- lin.maps.dual-kernel.proof, step 3: pass between values and the image.
  have image : ∀ k : Dual K W, (∀ v : V, k (f v) = 0) ↔ ∀ w ∈ Set.range f, k w = 0 := by
    intro k
    constructor
    · intro h w hw
      obtain ⟨v, hv⟩ := hw
      rw [← hv]
      exact h v
    · intro h v
      exact h (f v) ⟨v, rfl⟩
  -- lin.maps.dual-kernel.proof, step 4: collect all functionals by set extensionality.
  have collect : (LinearMap.ker f.dualMap : Set (Dual K W)) =
      annihilator K (Set.range f) := by
    apply Set.ext
    intro k
    exact («unfold» k).trans ((evaluate k).trans (image k))
  exact collect

end Arche.Lessons.Linear.DualKernel
