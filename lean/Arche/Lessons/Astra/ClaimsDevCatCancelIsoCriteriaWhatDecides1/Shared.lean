import Mathlib
import Arche.Developments.WhatDecides.Claim1

open Arche.Lessons.Category.FunctionCategories Arche.Developments.WhatDecides.Claim1
namespace Arche.Lessons.Astra.ClaimsDevCatCancelIsoCriteriaWhatDecides1.Shared

def point (i j : ℤ) := (whole 2)^i * (whole 3)^j

def Decides (T : Set PosRat) (p : PosRat) :=
  ∀ F G : PosRat → ℤ, Adds F → Adds G → Set.EqOn F G T → F p = G p

def Powered (T : Set PosRat) (p : PosRat) :=
  ∃ n : ℕ, 1 ≤ n ∧ p^n ∈ Subgroup.closure T

private def asHom {F : PosRat → ℤ} (h : Adds F) : PosRat →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (F x)
  map_one' := by
    have e := h 1 1
    rw [one_mul] at e
    change F 1 = 0
    omega
  map_mul' x y := congrArg Multiplicative.ofAdd (h x y)

private lemma power {F : PosRat → ℤ} (h : Adds F) (x : PosRat) (z : ℤ) :
    F (x^z) = z * F x := by
  have e := map_zpow (asHom h) x z
  change Multiplicative.ofAdd (F (x^z)) = Multiplicative.ofAdd (F x) ^ z at e
  rw [← ofAdd_zsmul] at e
  exact Multiplicative.ofAdd.injective e

lemma sufficient {T : Set PosRat} {p : PosRat} (h : Powered T p) : Decides T p := by
  obtain ⟨n, hn, he⟩ := h
  intro F G hf hg hfg
  have sub : Subgroup.closure T ≤ (asHom hf).eqLocus (asHom hg) :=
    (Subgroup.closure_le _).mpr (fun x hx => congrArg Multiplicative.ofAdd (hfg hx))
  have e : F (p^n) = G (p^n) := sub he
  rw [← zpow_natCast, power hf, power hg] at e
  exact mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0) e

lemma constrain {T : Set PosRat} {a b : ℤ} (h : Decides T (point a b)) (r s : ℤ)
    (hz : ∀ i j, point i j ∈ T → i*r+j*s = 0)
    (ht : ∀ q ∈ T, ∃ i j, q = point i j) : a*r+b*s = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hw := weigh_adds 2 3 r s
  have ev (i j : ℤ) : weigh 2 3 r s (point i j) = i*r+j*s := by
    have val : weigh 2 3 r s (whole 2) = r ∧ weigh 2 3 r s (whole 3) = s := weigh_values 2 3 (by decide) r s
    rw [point, hw, power hw, power hw, val.1, val.2]
  rw [← ev]
  apply h _ (fun _ => 0) hw (by intro x y; simp)
  intro x hx
  obtain ⟨i,j,rfl⟩ := ht x hx
  exact (ev i j).trans (hz i j hx)

end Arche.Lessons.Astra.ClaimsDevCatCancelIsoCriteriaWhatDecides1.Shared
