import Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared

namespace Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Powers

open Matrix Subgroup Shared
open scoped MatrixGroups commutatorElement

variable {R : Type*} [CommRing R] {n k i j : ℕ}

def V (g : U R n) : M R n := g.val.val

lemma extV {g f : U R n} (e : V g = V f) : g = f := Subtype.ext (Units.ext e)

@[simp] lemma Vone : V (1 : U R n) = 1 := rfl
@[simp] lemma Vmul (g f : U R n) : V (g*f) = V g * V f := rfl
@[simp] lemma Vinv (g : U R n) : V g⁻¹ * V g = 1 := g.val.inv_val
@[simp] lemma Vinv' (g : U R n) : V g * V g⁻¹ = 1 := g.val.val_inv

lemma upper (g : U R n) : Gap 0 (V g) := fun r l e => g.property.1 r l (by omega)
lemma unit (g : U R n) : Gap 1 (V g-1) := (gap_iff _).mpr g.property

def level (R : Type*) [CommRing R] (n k : ℕ) : Subgroup (U R n) where
  carrier := {g | Gap k (V g - 1)}
  one_mem' := by change Gap k (V (1 : U R n) - 1); intro r l _; simp
  mul_mem' {g f} h t := Gap.prod (g := g.val) (f := f.val) h t
  inv_mem' {g} h := by
    cases k with
    | zero => exact (unit g⁻¹).weaken (by omega)
    | succ k => exact Gap.inv (g := g.val) h (by omega)

lemma level_mem {g : U R n} : g ∈ level R n k ↔ Gap k (V g-1) := Iff.rfl

lemma left {a : M R n} (h : Gap k a) (g : U R n) : Gap k (V g * a) := by
  simpa using (upper g).mul h

lemma right {a : M R n} (h : Gap k a) (g : U R n) : Gap k (a * V g) :=
  h.mul (upper g)

lemma normal (R : Type*) [CommRing R] (n k : ℕ) : (level R n k).Normal := by
  constructor
  intro x hx g
  rw [level_mem, Vmul,Vmul,show V g * V x * V g⁻¹ - 1 = V g * (V x - 1) * V g⁻¹ by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Vinv']]
  exact right (left (level_mem.mp hx) g) g⁻¹

lemma first (R : Type*) [CommRing R] (n : ℕ) : level R n 1 = ⊤ :=
  eq_top_iff.mpr (fun g _ => unit g)

lemma last (R : Type*) [CommRing R] {n k : ℕ} (h : n ≤ k) : level R n k = ⊥ := by
  refine eq_bot_iff.mpr (fun g hg => Subgroup.mem_bot.mpr (extV ?_))
  exact sub_eq_zero.mp ((level_mem.mp hg).zero h)

lemma comm (R : Type*) [CommRing R] (n i j : ℕ) :
    ⁅level R n i,level R n j⁆ ≤ level R n (i+j) := by
  rw [commutator_le]
  intro x hx y hy
  rw [level_mem] at hx hy ⊢
  have h := (hx.mul hy).add (by simpa only [Nat.add_comm j i] using (hy.mul hx).neg :
    Gap (i+j) (-((V y-1)*(V x-1))))
  rw [show (V x-1)*(V y-1) + -((V y-1)*(V x-1)) = V x * V y - V y * V x by noncomm_ring] at h
  rw [commutatorElement_def,Vmul,Vmul,Vmul,show V x * V y * V x⁻¹ * V y⁻¹ - 1 =
    (V x * V y - V y * V x) * V x⁻¹ * V y⁻¹ by
      rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc (V y),Vinv',Matrix.mul_one,Vinv']]
  exact right (right h x⁻¹) y⁻¹

lemma forward (R : Type*) [CommRing R] (n k : ℕ) :
    lowerCentralSeries (⊤ : Subgroup (U R n)) k ≤ level R n (k+1) := by
  induction k with
  | zero => rw [first]; exact le_top
  | succ k ih =>
    rw [lowerCentralSeries_succ]
    exact (commutator_mono ih (first R n).ge).trans (comm R n _ _)

lemma diff {g f : U R n} (h : Gap k (V g - V f)) : f⁻¹*g ∈ level R n k := by
  have e := left h f⁻¹
  rwa [Matrix.mul_sub,Vinv] at e

lemma entry {g f : U R n} (hg : g ∈ level R n (k+1)) (hf : f ∈ level R n (k+1))
    (r l : Fin n) (e : l.val = r.val + (k+1)) : V (g*f) r l = V g r l + V f r l := by
  have hx := ((level_mem.mp hg).mul (level_mem.mp hf)) r l (by omega)
  rw [show (V g-1)*(V f-1) = V (g*f)-V g-V f+1 by rw [Vmul]; noncomm_ring] at hx
  have ne : r ≠ l := by omega
  simp [ne] at hx
  exact sub_eq_zero.mp (by rw [← sub_sub]; exact hx)

#check Subgroup.mem_upperCentralSeries_succ_iff
#check lowerCentralSeries_eq_bot_iff_nilpotencyClass_le
#check nilpotent_iff_lowerCentralSeries
