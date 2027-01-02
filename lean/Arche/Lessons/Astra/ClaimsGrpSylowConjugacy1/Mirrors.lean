import Mathlib
import Arche.Lessons.Catalogue.Sylow.DihedralGroups

namespace Arche.Lessons.Astra.ClaimsGrpSylowConjugacy1.Mirrors
open Arche.Lessons.Catalogue.Sylow.DihedralGroups
open DihedralGroup Subgroup
open scoped Pointwise

def alike (n : ℕ) : Prop := ∀ i j : ZMod n, ∃ g : DihedralGroup n, g * sr i * g⁻¹ = sr j

lemma oddMirrors {n : ℕ} [NeZero n] (hn : Odd n) : alike n := by
  let P (i : ZMod n) := Sylow.ofCard (p := 2) (zpowers (sr i)) (by
    rw [Nat.card_zpowers,orderOf_sr,factorization_two (a := 0) (k := n) (by simp) hn]; rfl)
  intro i j
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (DihedralGroup n) (P i) (P j)
  rw [Sylow.smul_def,Sylow.ext_iff,Sylow.pointwise_smul_def,
    Subgroup.pointwise_smul_def] at hg
  have mem : g * sr i * g⁻¹ ∈ zpowers (sr j) := by
    change _ ∈ ((P j) : Subgroup (DihedralGroup n))
    rw [← hg]
    exact ⟨sr i,mem_zpowers _,rfl⟩
  obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr mem
  dsimp only at hm
  rw [← pow_mod_orderOf,orderOf_sr] at hm
  have lt : m%2 < 2 := Nat.mod_lt _ (by decide)
  refine ⟨g,?_⟩
  interval_cases m%2
  · rw [pow_zero] at hm
    have e : sr i = 1 := (MulAut.conj g).injective (hm.symm.trans (map_one _).symm)
    cases e
  · rw [pow_one] at hm
    exact hm.symm

lemma evenMirrors {n : ℕ} (hn : 2 ∣ n) : ¬ alike n := by
  intro h
  obtain ⟨g,hg⟩ := h 0 1
  cases g with
  | r i =>
    rw [inv_r,r_mul_sr,sr_mul_r,sr.injEq] at hg
    have e := congrArg (ZMod.castHom hn (ZMod 2)) hg
    simp only [map_add,map_sub,map_zero,map_neg,map_one] at e
    generalize ZMod.castHom hn (ZMod 2) i = k at e
    revert k; decide +kernel
  | sr i =>
    rw [inv_sr,sr_mul_sr,r_mul_sr,sr.injEq] at hg
    have e := congrArg (ZMod.castHom hn (ZMod 2)) hg
    simp only [map_sub,map_zero,map_one] at e
    generalize ZMod.castHom hn (ZMod 2) i = k at e
    revert k; decide +kernel

/-- Vertex x goes to −x−i under sr i. -/
def corners (n : ℕ) [NeZero n] (i : ZMod n) :=
  Finset.univ.filter fun x : ZMod n => -x-i = x

theorem which_polygons :
    alike 7 ∧ ¬ alike 8 ∧ alike 9 ∧ ¬ alike 12 ∧
    (corners 8 0).card = 2 ∧ (corners 8 1).card = 0 ∧
    (corners 12 0).card = 2 ∧ (corners 12 1).card = 0 := by
  refine ⟨oddMirrors (by decide),evenMirrors (by decide),oddMirrors (by decide),
    evenMirrors (by decide),?_⟩
  decide +kernel

/-- Each unit in the rotation index is 30 degrees, and each unit in
the reflection index changes its axis by 15 degrees modulo 180 degrees. -/
theorem twelve_corners (P : Sylow 2 (DihedralGroup 12)) :
    Nat.card P = 8 ∧ Nat.card {i : ZMod 12 // r i ∈ P} = 4 ∧
    Nat.card {i : ZMod 12 // sr i ∈ P} = 4 ∧
    (∀ i : ZMod 12, r i ∈ P ↔ i.val % 3 = 0) ∧
    ∃ j < 3, ∀ i : ZMod 12, sr i ∈ P ↔ i.val % 3 = j := by
  obtain ⟨classify,desc,_⟩ := dihedral_sylow_two_enumeration
    (n := 12) (a := 2) (k := 3) rfl (by decide)
  obtain ⟨j,hj,e⟩ := (classify P).mp ⟨P,rfl⟩
  have d := desc j hj
  change Nat.card ↥(P : Subgroup (DihedralGroup 12)) = 8 ∧
    Nat.card {i : ZMod 12 // r i ∈ (P : Subgroup (DihedralGroup 12))} = 4 ∧
    Nat.card {i : ZMod 12 // sr i ∈ (P : Subgroup (DihedralGroup 12))} = 4 ∧
    (∀ i : ZMod 12, r i ∈ (P : Subgroup (DihedralGroup 12)) ↔ i.val % 3 = 0) ∧
    ∃ j < 3, ∀ i : ZMod 12, sr i ∈ (P : Subgroup (DihedralGroup 12)) ↔ i.val % 3 = j
  rw [e]
  refine ⟨d.card_eq,d.card_rotations,d.card_reflections,?_,j,hj,?_⟩
  · intro i
    rw [H_eq_X (by decide : 3 ∣ 12),r_mem]
    revert i; decide +kernel
  · intro i
    rw [H_eq_X (by decide : 3 ∣ 12),sr_mem]
    revert i; interval_cases j <;> decide +kernel

def reflect (c : ℤ) : Equiv.Perm ℤ where
  toFun x := c - x
  invFun x := c - x
  left_inv := by intro x; dsimp; omega
  right_inv := by intro x; dsimp; omega

def allowed (g : Equiv.Perm ℤ) (c : ℤ) :=
  (∀ x, g x = x + c) ∨ (∀ x, g x = c - x)

lemma row (g : Equiv.Perm ℤ) (c : ℤ) (h : allowed g c) :
    g * reflect 0 * g⁻¹ = reflect (2*c) := by
  ext x
  change g (0 - g⁻¹ x) = 2*c-x
  have e : g (g⁻¹ x) = x := g.apply_symm_apply _
  rcases h with h|h <;> rw [h] at e ⊢ <;> omega

theorem infinite_row :
    (∀ g c, allowed g c → g * reflect 0 * g⁻¹ = reflect (2*c)) ∧
    (∀ k : ℤ, (∃ g c, allowed g c ∧ g * reflect 0 * g⁻¹ = reflect k) ↔ Even k) ∧
    ¬ ∃ g c, allowed g c ∧ g * reflect 0 * g⁻¹ = reflect 1 := by
  have iff (k : ℤ) : (∃ g c, allowed g c ∧ g * reflect 0 * g⁻¹ = reflect k) ↔ Even k := by
    constructor
    · rintro ⟨g,c,h,e⟩
      rw [row g c h] at e
      have eq : 2*c-0 = k-0 := DFunLike.congr_fun e 0
      exact ⟨c,by omega⟩
    · rintro ⟨c,rfl⟩
      exact ⟨reflect c,c,.inr (fun _ => rfl),by rw [row _ c (.inr (fun _ => rfl)),two_mul]⟩
  exact ⟨row,iff,fun h => by obtain ⟨c,hc⟩ := (iff 1).mp h; omega⟩

end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy1.Mirrors
