import Mathlib

namespace Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Classes
open DihedralGroup Finset
abbrev D := DihedralGroup 4
abbrev R : D := r 1
abbrev S : D := sr 0
abbrev Z := R^2
def cls (x : D) := univ.image fun g : D => g*x*g⁻¹
def gen (x : D) : Finset D := {x,R*x*R⁻¹,S*x*S⁻¹}
def cent (x : D) := univ.filter fun g : D => g*x = x*g
def ord : D → ℕ
  | r i => 4 / Nat.gcd 4 i.val
  | sr _ => 2

lemma orders (x : D) : orderOf x = ord x := by
  cases x
  · exact orderOf_r _
  · exact orderOf_sr _

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

lemma generated (x : D) : cls x = gen x := by
  have closed : ∀ x : D, ∀ y ∈ gen x, R*y*R⁻¹ ∈ gen x ∧ S*y*S⁻¹ ∈ gen x := by decide
  refine Finset.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨g,_,rfl⟩ := mem_image.mp hy
    have mem : x ∈ gen x := by simp [gen]
    have iter (a : D) (ha : ∀ z ∈ gen x, a*z*a⁻¹ ∈ gen x) (i : ℕ)
        (z : D) (hz : z ∈ gen x) : a^i*z*(a^i)⁻¹ ∈ gen x := by
      induction i with
      | zero => simpa
      | succ i ih =>
        simpa only [pow_succ',mul_inv_rev,mul_assoc] using ha _ ih
    obtain ⟨i,j,rfl⟩ := (by decide : ∀ g : D, ∃ i : Fin 4, ∃ j : Fin 2,
      g = R^i.val * S^j.val) g
    simpa only [mul_inv_rev,mul_assoc] using iter R (fun z h => (closed x z h).1) i.val _
      (iter S (fun z h => (closed x z h).2) j.val x mem)
  · intro y hy
    simp only [gen,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact mem_image.mpr ⟨1,mem_univ _,by simp⟩
    · exact mem_image.mpr ⟨R,mem_univ _,rfl⟩
    · exact mem_image.mpr ⟨S,mem_univ _,rfl⟩

def rot (p : ℝ × ℝ) := (-p.2,p.1)
def ref (p : ℝ × ℝ) := (-p.1,p.2)
def axis (i : ℕ) (p : ℝ × ℝ) := rot^[i] (ref p) = p
def corner (p : ℝ × ℝ) := |p.1| = 1 ∧ |p.2| = 1

lemma geometry (p : ℝ × ℝ) :
    (axis 0 p ↔ p.1 = 0) ∧ (axis 2 p ↔ p.2 = 0) ∧
    (axis 1 p ↔ p.1 = -p.2) ∧ (axis 3 p ↔ p.1 = p.2) ∧
    (corner p → ¬axis 0 p ∧ ¬axis 2 p ∧
      (axis 1 p ↔ p = (-1,1) ∨ p = (1,-1)) ∧
      (axis 3 p ↔ p = (1,1) ∨ p = (-1,-1))) := by
  simp only [axis,Function.iterate_succ_apply,Function.iterate_zero_apply,rot,ref,
    Prod.ext_iff,neg_neg,corner,abs_eq (show (0:ℝ) ≤ 1 by norm_num)]
  grind

theorem certificate :
    (∀ x : D, orderOf x = 1 ↔ x = 1) ∧
    (∀ x : D, orderOf x = 2 ↔ x ∈ ({Z,S,R*S,Z*S,R^3*S} : Finset D)) ∧
    (∀ x : D, orderOf x = 4 ↔ x = R ∨ x = R^3) ∧ (∀ x : D, orderOf x ≠ 8) ∧
    (univ.filter fun x : D => orderOf x = 1).card = 1 ∧
    (univ.filter fun x : D => orderOf x = 2).card = 5 ∧
    (univ.filter fun x : D => orderOf x = 4).card = 2 ∧
    cls 1 = {1} ∧ cls Z = {Z} ∧ cls R = {R,R^3} ∧ cls S = {S,Z*S} ∧
    cls (R*S) = {R*S,R^3*S} ∧
    (∀ x : D, x ∈ Subgroup.center D ↔ x = 1 ∨ x = Z) ∧
    Nat.card D = (cls 1).card + (cls Z).card + (cls R).card + (cls S).card + (cls (R*S)).card ∧
    cent R = {1,R,Z,R^3} ∧ (∀ x, x ∈ cent R ↔ x ∈ Subgroup.zpowers R) ∧
    cent S = {1,Z,S,Z*S} ∧ cent (R*S) = {1,Z,R*S,R^3*S} ∧
    (cent R).card = 4 ∧ (cent S).card = 4 ∧ (cent (R*S)).card = 4 ∧
    (∀ p, (axis 0 p ↔ p.1 = 0) ∧ (axis 2 p ↔ p.2 = 0) ∧
    (axis 1 p ↔ p.1 = -p.2) ∧ (axis 3 p ↔ p.1 = p.2) ∧
    (corner p → ¬axis 0 p ∧ ¬axis 2 p ∧
      (axis 1 p ↔ p = (-1,1) ∨ p = (1,-1)) ∧
      (axis 3 p ↔ p = (1,1) ∨ p = (-1,-1)))) := by
  simp only [orders,generated,DihedralGroup.nat_card,Subgroup.mem_center_iff,
    mem_zpowers_iff_mem_range_orderOf]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,geometry⟩ <;> decide

end Arche.Lessons.Astra.ZooDihedralGroupOfOrder1.Classes

