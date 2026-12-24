import Mathlib
import Arche.Lessons.Characters.Mackey
noncomputable section
namespace Arche.Lessons.Characters.Dihedral
open Representation
open scoped Classical ComplexConjugate
open InducedFormula (extChar formula vanishes)
open Shared (conjugate)
open Frobenius (pair)
open Mackey (normal)
variable {G W : Type*} [Group G] [Fintype G] (H : Subgroup G)
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ H W)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (σ : Representation ℂ G V)

open scoped ComplexOrder

open scoped MonoidAlgebra
open Module

open DihedralGroup
variable {n : ℕ} [NeZero n]

def rotations (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := Set.range r
  one_mem' := ⟨0,rfl⟩
  mul_mem' := by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩; exact ⟨i+j,rfl⟩
  inv_mem' := by rintro _ ⟨i,rfl⟩; exact ⟨-i,rfl⟩

def rot : ZMod n ≃ rotations n where
  toFun i := ⟨r i,i,rfl⟩
  invFun x := x.property.choose
  left_inv i := r.inj (Exists.choose_spec (show ∃ j, r j = r i from ⟨i,rfl⟩))
  right_inv x := Subtype.ext x.property.choose_spec

omit [NeZero n] in
lemma reflect (i j : ZMod n) : sr i * r j * (sr i)⁻¹ = r (-j) := by
  simp

omit [NeZero n] in
lemma rotate (i j : ZMod n) : r i * r j * (r i)⁻¹ = r j := by
  simp

instance : (rotations n).Normal where
  conj_mem := by
    rintro _ ⟨j,rfl⟩ (i|i)
    · exact ⟨j,(rotate i j).symm⟩
    · exact ⟨-j,(reflect i j).symm⟩

def line (k : ZMod n) : Representation ℂ (rotations n) ℂ where
  toFun h := ZMod.stdAddChar (rot.symm h * k) • LinearMap.id
  map_one' := by
    change ZMod.stdAddChar (rot.symm (rot (0 : ZMod n)) * k) • LinearMap.id = _
    simp; rfl
  map_mul' x y := by
    obtain ⟨i,rfl⟩ := rot.surjective x
    obtain ⟨j,rfl⟩ := rot.surjective y
    have eq : rot i * rot j = rot (i+j) := Subtype.ext (r_mul_r i j)
    rw [eq, rot.symm_apply_apply, rot.symm_apply_apply, rot.symm_apply_apply,
      add_mul, AddChar.map_add_eq_mul, mul_smul]
    ext
    simp [mul_comm]

lemma value (k : ZMod n) (i : ZMod n) :
    (line k).character (rot i) = ZMod.stdAddChar (i*k) := by
  change LinearMap.trace ℂ ℂ (ZMod.stdAddChar (rot.symm (rot i) * k) • LinearMap.id) = _
  simp [LinearMap.trace_id]

instance irreducibleLine (k : ZMod n) : IsIrreducible (line (n := n) k) := by
  rw [Mackey.norm_one, pair]
  simp_rw [conjugate]
  have h (x : rotations n) : (line k).character x * (line k).character x⁻¹ = 1 := by
    obtain ⟨i,rfl⟩ := rot.surjective x
    rw [show (rot i)⁻¹ = rot (-i) from Subtype.ext rfl]
    rw [value, value, ← AddChar.map_add_eq_mul]
    simp
  simp [h, Fintype.card_ne_zero]

abbrev induced (n : ℕ) [NeZero n] (k : ZMod n) :=
  coind (rotations n).subtype (line k)

/-- grp.chars.eg-dihedral, reflections. -/
theorem reflections (k : ZMod n) (j : ZMod n) : (induced n k).character (sr j) = 0 := by
  apply vanishes
  rintro (i|i) ⟨t,ht⟩ <;> simp at ht

/-- grp.chars.eg-dihedral, the two halves of the conjugation sum. -/
theorem rotationsValue (k : ZMod n) (j : ZMod n) :
    (induced n k).character (r j) =
    ZMod.stdAddChar (j*k) + ZMod.stdAddChar (-j*k) := by
  have hc : Fintype.card (rotations n) = n := by
    rw [← Fintype.card_congr rot, ZMod.card]
  have hr (i : ZMod n) : extChar (rotations n) (line k) (r i) = ZMod.stdAddChar (i*k) := by
    rw [extChar, dite_eq_left (show r i ∈ rotations n from (rot i).property)]
    exact value k i
  rw [induced, formula, hc, ← Equiv.sum_comp (DihedralGroup.equivSum (n := n)).symm,
    Fintype.sum_sum_type]
  simp [DihedralGroup.equivSum, hr, ZMod.card, nsmul_eq_mul]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

/-- grp.chars.eg-dihedral, irreducibility. -/
theorem irreducible (k : ℤ) :
    IsIrreducible (induced n k) ↔ ¬ (n : ℤ) ∣ 2*k := by
  rw [induced, normal, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_ofNat]
  have flip (i j : ZMod n) : MulAut.conjNormal (sr i) (rot j) = rot (-j) :=
    Subtype.ext (reflect i j)
  constructor
  · intro h he
    apply h (sr 0) (by rintro ⟨i,hi⟩; cases hi)
    funext y
    obtain ⟨j,rfl⟩ := rot.surjective y
    rw [flip, value, value, neg_mul, ← mul_neg]
    rw [two_mul] at he
    rw [neg_eq_of_add_eq_zero_left he]
  · rintro h (i|i) hi he
    · exact hi ⟨i,rfl⟩
    have hh := congrFun he (rot 1)
    rw [flip, value, value, neg_mul, one_mul] at hh
    apply h
    rw [two_mul, ← neg_eq_iff_add_eq_zero]
    exact ZMod.injective_stdAddChar hh

/-- grp.chars.eg-dihedral, cosine form for arbitrary integer exponents. -/
theorem cosine (k j : ℤ) :
    (induced n k).character (r j) =
    2 * Complex.cos (2 * Real.pi * j * k / n) := by
  rw [rotationsValue, ← Int.cast_mul, ← Int.cast_neg, ← Int.cast_mul,
    ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, Complex.cos]
  push_cast
  ring_nf
/-- grp.chars.eg-dihedral for the triangle. -/
theorem triangle :
    IsIrreducible (induced 3 1) ∧
    (∀ i : ZMod 3, (induced 3 1).character (r i) = if i = 0 then 2 else -1) ∧
    ∀ i : ZMod 3, (induced 3 1).character (sr i) = 0 := by
  have hi := (irreducible (n := 3) 1).mpr (by norm_num)
  generalize ht : (↑(1 : ℤ) : ZMod 3) = t at hi
  have ht1 : t = 1 := by rw [← ht, Int.cast_one]
  clear ht
  subst t
  refine ⟨by exact hi, ?_, reflections 1⟩
  have one : (induced 3 1).character (r 1) = -1 := by
    have hc := cosine (n := 3) 1 1
    generalize ht : (↑(1 : ℤ) : ZMod 3) = t at hc
    have ht1 : t = 1 := by rw [← ht, Int.cast_one]
    clear ht
    subst t
    norm_num at hc
    rw [hc]
    have eq : (2 : ℂ) * Real.pi / 3 = ↑(Real.pi - Real.pi / 3) := by push_cast; ring
    rw [eq, ← Complex.ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have two : (induced 3 1).character (r (-1)) = -1 := by
    rw [rotationsValue] at one ⊢
    rw [neg_neg, add_comm]
    exact one
  intro i
  rcases (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 by decide) i with rfl|rfl|rfl
  · rw [rotationsValue]; norm_num
  · simpa using one
  · simpa using two

def vertex : DihedralGroup 3 → Fin 3 → Fin 3
  | r i, x => x + (show Fin 3 from i)
  | sr i, x => -(x + (show Fin 3 from i))

def vertices : DihedralGroup 3 →* Equiv.Perm (Fin 3) where
  toFun g := {
    toFun := vertex g
    invFun := vertex g⁻¹
    left_inv := (show ∀ h x, vertex h⁻¹ (vertex h x) = x by decide) g
    right_inv := (show ∀ h x, vertex h (vertex h⁻¹ x) = x by decide) g }
  map_one' := Equiv.ext (show ∀ x, vertex 1 x = x by decide)
  map_mul' g h := Equiv.ext
    ((show ∀ a b x, vertex (a*b) x = vertex a (vertex b x) by decide) g h)

/-- grp.chars.eg-dihedral, identification with the permutations of three vertices. -/
theorem triangleGroup : Function.Bijective vertices := by
  have inj : Function.Injective vertices := by
    intro g h e
    have test : ∀ a b, vertex a 0 = vertex b 0 → vertex a 1 = vertex b 1 → a = b := by decide
    exact test g h (congrArg (fun f : Equiv.Perm (Fin 3) => f 0) e)
      (congrArg (fun f : Equiv.Perm (Fin 3) => f 1) e)
  apply (Fintype.bijective_iff_injective_and_card vertices).mpr
  exact ⟨inj, by rw [Fintype.card_perm, Fintype.card_fin]; decide⟩
