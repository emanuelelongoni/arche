import Arche.Lessons.Characters.EightElements
import Arche.Lessons.Induction.Support

noncomputable section
namespace Arche.Lessons.Astra.ClaimsCharacters1.Eight

open Arche.Lessons.Characters.EightElements Arche.Lessons.Induction.Support
open DihedralGroup QuaternionGroup Representation Matrix

def table : Fin 5 → Fin 5 → ℤ :=
  ![![1,1,1,1,1], ![1,1,1,-1,-1], ![1,1,-1,1,-1],
    ![1,1,-1,-1,1], ![2,-2,0,0,0]]

def cols : Fin 8 → Fin 5 := ![0,1,2,2,3,3,4,4]
def rep : Fin 5 → Fin 8 := ![0,1,2,4,6]

def colD : D → Fin 5
  | r i => if i = 0 then 0 else if i = 2 then 1 else 2
  | sr i => if i = 0 ∨ i = 2 then 3 else 4

def colQ : Q → Fin 5
  | a i => if i = 0 then 0 else if i = 2 then 1 else 2
  | xa i => if i = 0 ∨ i = 2 then 3 else 4

def cardsD : Fin 8 → D := ![r 0, r 2, r 1, r 3, sr 0, sr 2, sr 1, sr 3]
def cardsQ : Fin 8 → Q := ![a 0, a 2, a 1, a 3, xa 0, xa 2, xa 1, xa 3]

variable {G : Type} [Group G]

structure Columns (G : Type) [Group G] where
  col : G → Fin 5
  e : Fin 8 ≃ G
  labels : ∀ i, col (e i) = cols i
  first : e 0 = 1
  conj : ∀ x y, col x = col y ↔ ∃ g : G, g*x*g⁻¹ = y
  inv : ∀ x, col x⁻¹ = col x
  signs : ∀ (i : Fin 4) x y, table i.castSucc (col (x*y)) =
    table i.castSucc (col x) * table i.castSucc (col y)

set_option maxHeartbeats 1000000 in
def square : Columns D where
  col := colD
  e := Equiv.ofBijective cardsD (by
    apply (Fintype.bijective_iff_injective_and_card cardsD).mpr
    exact ⟨by unfold Function.Injective; decide, by decide⟩)
  labels := by change ∀ i, colD (cardsD i) = cols i; decide
  first := rfl
  conj := by decide
  inv := by decide
  signs := by decide

set_option maxHeartbeats 1000000 in
def quaternion : Columns Q where
  col := colQ
  e := Equiv.ofBijective cardsQ (by
    apply (Fintype.bijective_iff_injective_and_card cardsQ).mpr
    exact ⟨by unfold Function.Injective; decide, by decide⟩)
  labels := by change ∀ i, colQ (cardsQ i) = cols i; decide
  first := rfl
  conj := by decide
  inv := by decide
  signs := by decide

namespace Columns
variable (C : Columns G)

def row (i : Fin 5) (x : G) : ℂ := table i (C.col x)

lemma one : C.col 1 = 0 := C.first ▸ C.labels 0

lemma value (i : Fin 5) (j : Fin 8) : C.row i (C.e j) = table i (cols j) := by
  rw [row,C.labels]

lemma separates : Function.Injective C.row := by
  intro i j h
  have aux : ∀ i j, (∀ t : Fin 8, table i (cols t) = table j (cols t)) → i = j := by decide
  apply aux
  intro t
  have eq := congrFun h (C.e t)
  rw [value,value] at eq
  exact_mod_cast eq

def line (i : Fin 4) : G →* ℂ where
  toFun := C.row i.castSucc
  map_one' := by
    have h : ∀ i : Fin 4, table i.castSucc 0 = 1 := by decide
    simp [row, C.one,h]
  map_mul' x y := by simp [row, C.signs]

lemma linear (i : Fin 4) : C.row i.castSucc ∈ Lin G := by
  let L : Representation ℂ G ℂ :=
    { toFun := fun x => C.line i x • LinearMap.id
      map_one' := by rw [map_one,one_smul]; rfl
      map_mul' := by intro x y; rw [map_mul,mul_smul]; ext; simp }
  refine ⟨L, funext fun x => ?_⟩
  change LinearMap.trace ℂ ℂ (C.line i x • LinearMap.id) = C.line i x
  simp [LinearMap.trace_id]

variable [Finite G]
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

lemma order : Nat.card G = 8 := by
  rw [← Nat.card_congr C.e, Nat.card_fin]

lemma linearIrr (i : Fin 4) : C.row i.castSucc ∈ Irr ℂ G := by
  change (⇑(C.line i)) ∈ Irr ℂ G
  refine irr_of_norm (AddSubgroup.subset_closure (lin_sub (C.linear i))) ?_ (n := 1)
    (by simp)
  have h (x : G) : C.line i x * C.line i x⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  unfold pr
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, C.order]
  norm_num

lemma orth {f g : G → ℂ} (hf : f ∈ Irr ℂ G) (hg : g ∈ Irr ℂ G) (h : f ≠ g) :
    pr f g = 0 := by
  obtain ⟨_,ρ,_,rfl⟩ := hf
  obtain ⟨_,σ,_,rfl⟩ := hg
  exact pr_ne σ ρ h

lemma by_classes {f : G → ℂ} (hf : f ∈ Irr ℂ G) (x y : G) (h : C.col x = C.col y) :
    f x = f y := by
  obtain ⟨g,rfl⟩ := (C.conj _ _).mp h
  exact (virt_conj (AddSubgroup.subset_closure (irr_sub hf)) g x).symm

lemma pairing {f : G → ℂ} (hf : f ∈ Irr ℂ G) (g : G → ℂ) :
    pr f g = (8:ℂ)⁻¹ * ∑ i : Fin 8, f (C.e i) * g (C.e i) := by
  rw [pr, C.order, ← Equiv.sum_comp C.e, Nat.cast_ofNat]
  congr 1
  rw [← Equiv.sum_comp (C.e.trans ((Equiv.inv G).trans C.e.symm))]
  apply Finset.sum_congr rfl
  intro i _
  simp [C.by_classes hf _ _ (C.inv _)]

