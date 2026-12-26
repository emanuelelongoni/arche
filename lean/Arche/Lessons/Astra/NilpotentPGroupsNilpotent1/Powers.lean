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

/-- Multiply the elementary matrices for a finite part of one superdiagonal.
The cross terms vanish there by the product bound on gaps. -/
lemma matchDiag (g : U R n) (k : ℕ) (s : Finset (Fin n × Fin n))
    (good : ∀ p ∈ s, p.2.val = p.1.val + (k+1)) :
    ∃ f ∈ lowerCentralSeries (⊤ : Subgroup (U R n)) k, ∀ r l : Fin n,
      l.val = r.val + (k+1) → V f r l = if (r,l) ∈ s then V g r l else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,one_mem _,fun r l h => ?_⟩
    have ne : r ≠ l := by omega
    simp [ne]
  | @insert p s hp ih =>
    obtain ⟨f,hf,e⟩ := ih (fun q h => good q (Finset.mem_insert_of_mem h))
    obtain ⟨a,b⟩ := p
    have E : b.val = a.val + (k+1) := good (a,b) (Finset.mem_insert_self ..)
    have lt : a < b := by omega
    have hx := Xmem lt (V g a b) k E.ge
    refine ⟨f * X lt (V g a b),mul_mem hf hx,fun r l h => ?_⟩
    have ne : r ≠ l := by omega
    rw [entry (forward R n k hf) (forward R n k hx) _ _ h,e r l h]
    change _ + (1 + single a b (V g a b) : M R n) r l = _
    by_cases eq : (r,l) = (a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp [ne,hp]
    · have diff : ¬(a = r ∧ b = l) := fun z => eq (Prod.ext z.1.symm z.2.symm)
      simp [Finset.mem_insert,eq,ne,diff]

lemma backward (R : Type*) [CommRing R] (n k : ℕ) :
    level R n (k+1) ≤ lowerCentralSeries (⊤ : Subgroup (U R n)) k := by
  by_cases bound : k ≤ n
  · refine Nat.decreasingInduction (motive := fun k _ => level R n (k+1) ≤ lowerCentralSeries (⊤ : Subgroup (U R n)) k) ?_ ?_ bound
    · intro k h ih g hg
      let s : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2.val = p.1.val + (k+1)
      obtain ⟨f,hf,e⟩ := matchDiag g k s (fun p h => (Finset.mem_filter.mp h).2)
      have hd : Gap (k+2) (V g - V f) := by
        intro r l he
        rw [Matrix.sub_apply,sub_eq_zero]
        by_cases E : l.val = r.val + (k+1)
        · simpa [s,E] using (e r l E).symm
        · have eg := level_mem.mp hg r l (by omega)
          have ef := level_mem.mp (forward R n k hf) r l (by omega)
          rw [Matrix.sub_apply,sub_eq_zero] at eg ef
          exact eg.trans ef.symm
      have t := lowerCentralSeries_antitone (⊤ : Subgroup (U R n)) (Nat.le_succ k) (ih (diff hd))
      simpa using mul_mem hf t
    ·
      rw [last R (by omega : n ≤ n+1)]
      exact bot_le
  ·
    rw [last R (by omega : n ≤ k+1)]
    exact bot_le

lemma exactLevel (R : Type*) [CommRing R] (n k : ℕ) :
    lowerCentralSeries (⊤ : Subgroup (U R n)) k = level R n (k+1) :=
  le_antisymm (forward R n k) (backward R n k)

theorem powers (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (hn : 1 ≤ n) :
    (∀ k ≥ 1, (level R n k).Normal) ∧ level R n 1 = ⊤ ∧ (∀ k ≥ n, level R n k = ⊥) ∧
    (∀ i ≥ 1, ∀ j ≥ 1, ⁅level R n i,level R n j⁆ ≤ level R n (i+j)) ∧
    (∀ k ≥ 1, lowerCentralSeries (⊤ : Subgroup (U R n)) (k-1) = level R n k) ∧
    Group.IsNilpotent (U R n) ∧ Group.nilpotencyClass (U R n) = n-1 := by
  refine ⟨fun k _ => normal R n k,first R n,fun _ h => last R h,
    fun i _ j _ => comm R n i j,fun k h => ?_,?_⟩
  · rw [exactLevel,Nat.sub_add_cancel h]
  · have bot : lowerCentralSeries (⊤ : Subgroup (U R n)) (n-1) = ⊥ := by
      rw [exactLevel,Nat.sub_add_cancel hn,last R le_rfl]
    have nil : Group.IsNilpotent (U R n) := nilpotent_iff_lowerCentralSeries.mpr ⟨_,bot⟩
    refine ⟨nil,le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp bot) ?_⟩
    by_contra! small
    exact lower R (n := n) (by omega)
      (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega))

end Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Powers
