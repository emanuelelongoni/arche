import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! M053. Signed stride counts and positions are separate copies of the integer plane.
We represent a two-column matrix by its linear map on pairs. -/

namespace Arche.Presentation

open LinearMap (range ker)
open Submodule.Quotient (mk)

abbrev Plane := ℤ × ℤ
abbrev Coker (F : Plane →ₗ[ℤ] Plane) := Plane ⧸ range F

/-- S converts new counts to old, T converts old positions to new. -/
theorem transport (A D : Plane →ₗ[ℤ] Plane) (S T : Plane ≃ₗ[ℤ] Plane)
    (h : T.toLinearMap.comp (A.comp S.toLinearMap) = D) :
    range (A.comp S.toLinearMap) = range A ∧
    (range A).map T.toLinearMap = range D ∧
    ∃ e : Coker A ≃ₗ[ℤ] Coker D,
      (∀ z, e (mk z) = mk (T z)) ∧ ∀ z, e.symm (mk z) = mk (T.symm z) := by
  have inputs : range (A.comp S.toLinearMap) = range A :=
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr S.surjective)
  have outputs : (range A).map T.toLinearMap = range D := by
    rw [← h, LinearMap.range_comp, inputs]
  exact ⟨inputs, outputs, Submodule.Quotient.equiv _ _ T outputs,
    fun _ => rfl, fun _ => rfl⟩

/-- The diagonal presentation with columns (2,0),(0,n). -/
def step (n : ℕ) : Plane →ₗ[ℤ] Plane where
  toFun z := (2*z.1, n*z.2)
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [mul_left_comm r]

def label (n : ℕ) : Plane →ₗ[ℤ] ZMod 2 × ZMod n :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun z => (↑z.1, ↑z.2)
      map_zero' := by simp
      map_add' := by intros; simp }

theorem liftLabels (n : ℕ) : Function.Surjective (label n) := by
  rintro ⟨r,s⟩
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective r
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective s
  exact ⟨(x,y), Prod.ext hx hy⟩

theorem zeroLabels (n : ℕ) : ker (label n) = range (step n) := by
  ext ⟨x,y⟩
  change ((x : ZMod 2), (y : ZMod n)) = (0,0) ↔ _
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num only [Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
    exact ⟨(u,v), rfl⟩
  · rintro ⟨⟨u,v⟩, h⟩
    exact ⟨⟨u, (congrArg Prod.fst h).symm⟩, ⟨v, (congrArg Prod.snd h).symm⟩⟩

abbrev Labels (n : ℕ) : Prop :=
  Function.Surjective (label n) ∧ ker (label n) = range (step n) ∧
    (∃ e : Coker (step n) ≃ₗ[ℤ] ZMod 2 × ZMod n, ∀ x y : ℤ,
      e (mk (x,y)) = (↑x,↑y)) ∧ Nat.card (Coker (step n)) = 2*n

theorem diagonal (n : ℕ) (hn : 0 < n) : Labels n := by
  have onto := liftLabels n
  have zero := zeroLabels n
  let e := (Submodule.quotEquivOfEq _ _ zero.symm).trans
    ((label n).quotKerEquivOfSurjective onto)
  refine ⟨onto, zero, ⟨e, fun _ _ => rfl⟩, ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
    ZMod.card, ZMod.card]

def A : Plane →ₗ[ℤ] Plane where
  toFun z := (2*z.1 + 4*z.2, 2*z.1 + 10*z.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

def S : Plane ≃ₗ[ℤ] Plane where
  toFun z := (z.1-2*z.2,z.2)
  invFun z := (z.1+2*z.2,z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

def T : Plane ≃ₗ[ℤ] Plane where
  toFun z := (z.1,z.2-z.1)
  invFun z := (z.1,z.1+z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp; ring
  map_smul' r x := by simp [mul_sub]

theorem counts (u v : ℤ) : A (S (u,v)) = (2*u,2*u+6*v) := by
  ext <;> simp [A, S] <;> ring

theorem points : T.toLinearMap.comp (A.comp S.toLinearMap) = step 6 := by
  apply LinearMap.ext
  rintro ⟨u,v⟩
  change T (A (S (u,v))) = _
  rw [counts]
  simp [T, step]

abbrev Reduction : Prop :=
  A (1,0) = (2,2) ∧ A (0,1) = (4,10) ∧ A (-2,1) = (0,6) ∧
    S (1,0) = (1,0) ∧ S (0,1) = (-2,1) ∧
    (∀ a b, S.symm (a,b) = (a+2*b,b)) ∧
    (∀ u v, A (S (u,v)) = (2*u,2*u+6*v)) ∧
    T.symm (1,0) = (1,1) ∧ T.symm (0,1) = (0,1) ∧
    (∀ r s, T.symm (r,s) = (r,r+s)) ∧
    T.toLinearMap.comp (A.comp S.toLinearMap) = step 6

theorem reduce : Reduction :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, counts, rfl, rfl, fun _ _ => rfl, points⟩

def colour (z : Plane) : ZMod 2 × ZMod 6 := (↑z.1, ↑(z.2-z.1))

/-- The two columns of A used as rows, in the abelian catalogue convention. -/
theorem transpose (a b : ℤ) : a • (2,2) + b • (4,10) = A (a,b) := by
  ext <;> simp [A, mul_comm]

abbrev Colours : Prop :=
  (∃ e : Coker A ≃ₗ[ℤ] ZMod 2 × ZMod 6, ∀ z, e (mk z) = colour z) ∧
    (∀ z w, colour z = colour w ↔ z - w ∈ range A) ∧ Nat.card (Coker A) = 12 ∧
    (∀ a b : ℤ, a • (2,2) + b • (4,10) = A (a,b)) ∧
    (1 < 2 ∧ 1 < 6 ∧ 2 ∣ (6 : ℕ))

theorem colours : Colours := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := reduce
  obtain ⟨_,_,f,hf,_⟩ := transport A (step 6) S T h
  obtain ⟨_,_,⟨g,hg⟩,size⟩ := diagonal 6 (by decide)
  let e := f.trans g
  have read (z : Plane) : e (mk z) = colour z := by
    rw [show e = f.trans g from rfl, LinearEquiv.trans_apply, hf]
    exact hg z.1 (z.2-z.1)
  have same (z w : Plane) : colour z = colour w ↔ z - w ∈ range A := by
    rw [← read, ← read, e.injective.eq_iff]
    exact Submodule.Quotient.eq _
  have count : Nat.card (Coker A) = 12 := (Nat.card_congr f.toEquiv).trans size
  exact ⟨⟨e,read⟩, same, count, transpose, by decide⟩

theorem walk : Reduction ∧ Labels 6 ∧ Colours ∧ colour (8,14) = (0,0) ∧
    A (2,1) = (8,14) ∧ colour (8,12) = (0,4) ∧ (8,12) ∉ range A := by
  have miss : colour (8,12) = (0,4) := by decide
  refine ⟨reduce, diagonal 6 (by decide), colours, by decide, rfl, miss, ?_⟩
  intro hit
  have same := (colours.2.1 (8,12) 0).mpr (by simpa using hit)
  rw [miss] at same
  exact (by decide : (0,4) ≠ colour 0) same

/-- Allow fractions in the very same pair of columns. -/
def rational (n : ℕ) : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun z := (2*z.1, n*z.2)
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [mul_left_comm r]

theorem fullRank (n : ℕ) (lift : ∀ r s, rational n (r/2,s/n) = (r,s)) :
    Module.finrank ℚ (range (rational n)) = 2 := by
  have onto : Function.Surjective (rational n) := by
    rintro ⟨r,s⟩
    exact ⟨_, lift r s⟩
  rw [LinearMap.range_eq_top.mpr onto]
  simp

abbrev RankTrap : Prop :=
  (∀ u v, step 20 (u,v) = step 10 (u,2*v)) ∧
    (∀ r s, rational 10 (r/2,s/10) = (r,s)) ∧
    (∀ r s, rational 20 (r/2,s/20) = (r,s)) ∧
    Module.finrank ℚ (range (rational 10)) = 2 ∧
    Module.finrank ℚ (range (rational 20)) = 2 ∧
    Labels 10 ∧ Labels 20 ∧ Nat.card (Coker (step 10)) = 20 ∧
    Nat.card (Coker (step 20)) = 40 ∧
    ¬ Nonempty (Coker (step 10) ≃+ Coker (step 20))

theorem rankWitness : RankTrap := by
  have twice (u v : ℤ) : step 20 (u,v) = step 10 (u,2*v) := by
    simp [step]; ring
  have old (r s : ℚ) : rational 10 (r/2,s/10) = (r,s) := by
    ext <;> simp [rational] <;> ring
  have new (r s : ℚ) : rational 20 (r/2,s/20) = (r,s) := by
    ext <;> simp [rational] <;> ring
  have r₁ := fullRank 10 (by simpa using old)
  have r₂ := fullRank 20 (by simpa using new)
  have d₁ := diagonal 10 (by decide)
  have d₂ := diagonal 20 (by decide)
  have c₁ : Nat.card (Coker (step 10)) = 20 := d₁.2.2.2
  have c₂ : Nat.card (Coker (step 20)) = 40 := d₂.2.2.2
  refine ⟨twice, old, new, r₁, r₂, d₁, d₂, c₁, c₂, ?_⟩
  rintro ⟨e⟩
  have h := Nat.card_congr e.toEquiv
  rw [c₁, c₂] at h
  exact (by decide : (20 : ℕ) ≠ 40) h

theorem gear : RankTrap ∧ step 10 (0,1) = (0,10) ∧ (0,10) ∉ range (step 20) ∧
    (∀ v : ℚ, 20*v = 10 ↔ v = 1/2) ∧
    (∀ v : ℚ, (2*v)/2 = v ∧ 2*(v/2) = v) := by
  refine ⟨rankWitness, rfl, ?_, ?_, ?_⟩
  · rintro ⟨⟨u,v⟩,hit⟩
    have h : (20 : ℤ)*v = 10 := congrArg Prod.snd hit
    omega
  · intro v
    constructor <;> intro h <;> linarith
  · intro v
    constructor <;> ring

end Arche.Presentation
