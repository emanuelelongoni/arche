import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsSameEverywhere1.Rings
noncomputable section

variable {S C : Type*} {n : ℕ}

def evolve (step : S → C → S → S → S) (x : ZMod n → S)
    (coins : ℕ → ZMod n → C) : ℕ → ZMod n → S
  | 0 => x
  | t+1 => fun i =>
    step (evolve step x coins t i) (coins t i)
      (evolve step x coins t (i-1)) (evolve step x coins t (i+1))

theorem twins (step : S → S → S → S) (x : ZMod n → S)
    (init : ∀ i j, x i = x j) (t : ℕ) (i j : ZMod n) :
    evolve (fun s (_ : Unit) => step s) x (fun _ _ => ()) t i =
    evolve (fun s (_ : Unit) => step s) x (fun _ _ => ()) t j := by
  induction t generalizing i j with
  | zero => exact init i j
  | succ t ih =>
    simp only [evolve]
    rw [ih i j, ih (i-1) (j-1), ih (i+1) (j+1)]

def project (n : ℕ) : ZMod (2*n) →+* ZMod n :=
  ZMod.castHom (dvd_mul_left n 2) _

theorem unknown (step : S → C → S → S → S) (x : ZMod n → S) (y : ZMod (2*n) → S)
    (a : ℕ → ZMod n → C) (b : ℕ → ZMod (2*n) → C)
    (init : ∀ i, y i = x (project n i))
    (coins : ∀ t i, b t i = a t (project n i)) (t : ℕ) :
    (∀ i, evolve step y b t i = evolve step x a t (project n i)) ∧
    (∀ i : ℕ, evolve step y b t i = evolve step x a t i ∧
      evolve step y b t (↑(i+n)) = evolve step x a t i) := by
  have h (i : ZMod (2*n)) : evolve step y b t i = evolve step x a t (project n i) := by
    induction t generalizing i with
    | zero => exact init i
    | succ t ih => simp only [evolve,ih,coins,map_sub,map_one,map_add]
  exact ⟨h,fun i => by simp [h]⟩

theorem necklace (c : ZMod n → C) :
    Function.Injective (fun i : ZMod n => fun k : ZMod n => c (i+k)) ↔
      ¬ ∃ d : ZMod n, d ≠ 0 ∧ ∀ i, c (i+d) = c i := by
  constructor
  · rintro inj ⟨d,hd,h⟩
    exact hd (inj (show (fun k => c (d+k)) = (fun k => c (0+k)) from
      funext fun k => by rw [zero_add,add_comm,h]))
  · intro no i j e
    by_contra ne
    apply no
    refine ⟨i-j,sub_ne_zero.mpr ne,fun k => ?_⟩
    have t : c (i+(k-j)) = c (j+(k-j)) := congrFun e (k-j)
    rwa [show i+(k-j) = k+(i-j) by abel,show j+(k-j) = k by abel] at t

end
end Arche.Lessons.Astra.ClaimsSameEverywhere1.Rings
