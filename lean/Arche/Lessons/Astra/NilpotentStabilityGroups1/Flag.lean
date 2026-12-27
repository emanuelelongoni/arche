import Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared
import Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared

namespace Arche.Lessons.Astra.NilpotentStabilityGroups1.Flag

open Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared (U)
open Matrix Subgroup
open scoped MatrixGroups

abbrev V (p n : ℕ) := Multiplicative (Fin n → ZMod p)

variable (p n : ℕ)

def W (k : ℕ) : Subgroup (V p n) where
  carrier := {v | ∀ j : Fin n, n ≤ j.val + k → v.toAdd j = 0}
  one_mem' := fun _ _ => rfl
  mul_mem' {x y} hx hy j h := by
    change x.toAdd j + y.toAdd j = 0
    rw [hx j h,hy j h,zero_add]
  inv_mem' {x} hx j h := by
    change -x.toAdd j = 0
    rw [hx j h,neg_zero]

def flag : Chain (V p n) n where
  term := W p n
  start := eq_top_iff.mpr (fun _ _ j h => by omega)
  stop i h := eq_bot_iff.mpr (fun x hx => mem_bot.mpr
    (Multiplicative.toAdd.injective (funext fun j => hx j (by omega))))
  desc := fun i j ij _ h l hl => h l (by omega)

lemma dimension (k : ℕ) : Nat.card ((flag p n).term k) = p^(n-k) := by
  let e : W p n k ≃ (Fin (n-k) → ZMod p) :=
    { toFun := fun v i => v.val.toAdd (Fin.castLE (Nat.sub_le n k) i)
      invFun := fun f => ⟨Multiplicative.ofAdd (fun i : Fin n =>
        if h : i.val < n-k then f ⟨i.val,h⟩ else 0),fun i hi =>
          dite_eq_right (by omega : ¬ i.val < n-k)⟩
      left_inv := fun v => by
        apply Subtype.ext
        apply Multiplicative.toAdd.injective
        funext i
        change (if h : i.val < n-k then v.val.toAdd _ else 0) = _
        split
        · rfl
        · exact (v.property i (by omega)).symm
      right_inv := fun f => by
        funext i
        simp [i.isLt] }
  exact (Nat.card_congr e).trans (by rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin])

def linear : MulAut (V p n) ≃* ((Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) where
  toFun f :=
    let add : (Fin n → ZMod p) ≃+ (Fin n → ZMod p) := f.toAdditive
    { add with map_smul' := ZMod.map_smul add.toAddMonoidHom }
  invFun f := f.toAddEquiv.toMultiplicative
  left_inv _ := MulEquiv.ext fun _ => rfl
  right_inv _ := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

def matrix : MulAut (V p n) ≃* GL (Fin n) (ZMod p) :=
  (linear p n).trans
    (Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)).symm

lemma act (a : MulAut (V p n)) (x : V p n) :
    (a x).toAdd = (matrix p n a).val *ᵥ x.toAdd := by
  let e : GL (Fin n) (ZMod p) ≃* ((Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  change (linear p n a) x.toAdd = e (e.symm (linear p n a)) x.toAdd
  rw [e.apply_symm_apply]

def basis (j : Fin n) : V p n := Multiplicative.ofAdd (Pi.single j 1)

lemma col (a : MulAut (V p n)) (j i : Fin n) :
    (a (basis p n j)).toAdd i = (matrix p n a).val i j := by
  rw [act]
  simp [basis]


lemma criterion (a : MulAut (V p n)) :
    a ∈ (flag p n).stab ↔ matrix p n a ∈ U (ZMod p) n := by
  change _ ↔ (∀ i j, j < i → (matrix p n a).val i j = 0) ∧
    ∀ i, (matrix p n a).val i i = 1
  rw [← Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared.gap_iff]
  constructor
  · intro h i j hij
    let k := n - (j.val+1)
    have mem : basis p n j ∈ (flag p n).term k := by
      intro l hl
      have ne : l ≠ j := by unfold k at hl; omega
      simp [basis,ne]
    have t := h k _ mem i (by unfold k; omega)
    change -(basis p n j).toAdd i + (a (basis p n j)).toAdd i = 0 at t
    rw [col] at t
    rw [Matrix.sub_apply,sub_eq_add_neg,add_comm]
    simpa [basis,Pi.single_apply,Matrix.one_apply] using t
  · intro h k x hx i hi
    change -x.toAdd i + (a x).toAdd i = 0
    rw [add_comm,← sub_eq_add_neg,act]
    have e : ((matrix p n a).val - 1) *ᵥ x.toAdd = (matrix p n a).val *ᵥ x.toAdd - x.toAdd := by
      rw [Matrix.sub_mulVec,Matrix.one_mulVec]
    rw [← Pi.sub_apply,← e]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases l : j.val < i.val + 1
    · rw [h i j l,zero_mul]
    · rw [hx j (by omega),mul_zero]

lemma iso : Nonempty ((flag p n).stab ≃* U (ZMod p) n) := by
  refine ⟨((matrix p n).subgroupMap _).trans (MulEquiv.subgroupCongr ?_)⟩
  ext g
  obtain ⟨a,rfl⟩ := (matrix p n).surjective g
  rw [← criterion]
  exact ⟨fun ⟨x,hx,e⟩ => (matrix p n).injective e ▸ hx,fun h => ⟨a,h,rfl⟩⟩

variable [hp : Fact p.Prime]

lemma stepSize (k : ℕ) (hk : k < n) :
    Nat.card ((flag p n).term k ⧸ ((flag p n).term (k+1)).subgroupOf ((flag p n).term k)) = p := by
  let A := (flag p n).term k
  let B := (flag p n).term (k+1)
  have e : B ≤ A := (flag p n).desc (Nat.le_succ k)
  have card := card_eq_card_quotient_mul_card_subgroup (B.subgroupOf A)
  have eb : Nat.card (B.subgroupOf A) = Nat.card B := by
    rw [← card_map_of_injective A.subtype_injective,subgroupOf_map_subtype,inf_eq_left.mpr e]
  rw [eb,dimension,dimension,show n-k = n-(k+1)+1 by omega,pow_succ'] at card
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) card.symm

def Complete : Prop :=
  (∀ k < n, (flag p n).term (k+1) < (flag p n).term k ∧
    Nat.card ((flag p n).term k ⧸ ((flag p n).term (k+1)).subgroupOf ((flag p n).term k)) = p) ∧
  (∀ a : MulAut (V p n), a ∈ (flag p n).stab ↔
    (∀ i j : Fin n, j < i → (a (basis p n j)).toAdd i = 0) ∧
    ∀ i : Fin n, (a (basis p n i)).toAdd i = 1) ∧
  Nonempty ((flag p n).stab ≃* U (ZMod p) n)

include hp in
theorem complete : Complete p n := by
  refine ⟨fun k h => ⟨lt_of_le_of_ne ((flag p n).desc (Nat.le_succ k)) ?_,stepSize p n k h⟩,
    fun a => ?_,iso p n⟩
  · intro e
    have c := congrArg (fun H : Subgroup (V p n) => Nat.card H) e
    rw [dimension,dimension] at c
    have := Nat.pow_right_injective hp.out.two_le c
    omega
  · simp only [col]
    exact criterion p n a

include hp in
theorem lower (hn : 2 ≤ n) :
    (⊤ : Subgroup (flag p n).stab).lowerCentralSeries (n-2) ≠ ⊥ := by
  obtain ⟨e⟩ := iso p n
  intro h
  have t := congrArg (fun H => Subgroup.map e.toMonoidHom H) h
  rw [map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr e.surjective,Subgroup.map_bot] at t
  exact Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared.lower (ZMod p) hn t

end Arche.Lessons.Astra.NilpotentStabilityGroups1.Flag
