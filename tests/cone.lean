import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Cone
open LinearMap (ker range)
open Submodule.Quotient (mk)

example : (∀ x, enter bridge x = (-3*x,x)) ∧
    (∀ y z, leave bridge (y,z) = 2*y + 6*z) ∧
    (leave bridge).comp (enter bridge) = 0 := fold

example : wrong 1 = (3,1) ∧ leave bridge (wrong 1) = 12 ∧
    (leave bridge).comp wrong ≠ 0 := slip

example : (∀ x : ker (enter bridge), x = 0) ∧
    (∀ x : Middle, x = 0) ∧
    (∀ t, t ∈ range (leave bridge) ↔ (2 : ℤ) ∣ t) ∧
    (∃ e : (ℤ ⧸ range (leave bridge)) ≃ₗ[ℤ] ZMod 2, ∀ t : ℤ, e (mk t) = t) ∧
    (mk 1 : ℤ ⧸ range (leave bridge)) ≠ 0 := parity

example : (∀ x : ker (times 3), enter bridge x = (0, (x : ℤ))) ∧
    (∀ y z : ℤ, (mk (leave bridge (y,z)) : ℤ ⧸ range (times 6)) =
      upper bridge (mk y)) ∧
    (∀ y : ℤ, upper bridge (mk y) = mk (2*y)) ∧
    upper bridge (mk 1) ≠ mk (-2) ∧ (∀ c, upper bridge c ≠ mk 1) ∧
    ¬ Quasi bridge := connect
