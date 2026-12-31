import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cycles
import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cyclotomy

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.Lists
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
open NumberField Module Polynomial Ideal IsDedekindDomain
open scoped Classical IntermediateField
open Arche.Lessons Frobenius DedekindZeta
open Arche.Lessons.MissingAlgebra.KroneckerWeber.Abelian
open scoped Pointwise
open Arche.Lessons.MissingAlgebra.KroneckerWeber.Theorem
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Cyclotomy

variable {f : ℤ[X]} (hf : f.Monic) (n : 0 < f.natDegree) (d : distinct f)

include hf n d

/-- Step 2. Kronecker–Weber provides one cyclotomic field. A set of
residue classes can be read using any eligible prime over each class. -/
theorem of_commutes (h : commutes (generated f)) : Listed (full f) := by
  have := galoisRoots hf d
  obtain ⟨m,hm,i⟩ := kroneckerWeber (generated f) h
  have : NeZero m := ⟨by omega⟩
  refine ⟨m,hm,residues (generated f) m,_,(divisors m).union
    (finiteBad (Discriminant.discr_ne hf n d)),?_⟩
  intro p hp _ u
  have := Fact.mk hp
  exact (Cycles.splitting hf n d (fun w => u (.inr w))).trans
    (reads (m := m) i hp fun v => u (.inl v))

/-- Step 3 does not require the splitting field to lie in the cyclotomic
field. The prime is selected in their compositum. -/
theorem one_mem {m : ℕ} (hm : 1 ≤ m) {R : Set (ZMod m)}
    (v : Decides (full f) (fun _ => True) m R) :
    1 ∈ R ∧ ∃ T : Set ℕ, T.Finite ∧
      ∀ p : ℕ, p.Prime → p ∉ T → p ≡ 1 [MOD m] → full f p := by
  have : NeZero m := ⟨by omega⟩
  have := galoisRoots hf d
  obtain ⟨T,t,h⟩ := v
  obtain ⟨p,hp,u,c,s⟩ := joint (generated f) m
    (t.union (finiteBad (Discriminant.discr_ne hf n d)))
  have := Fact.mk hp
  have w := (Cycles.splitting hf n d (fun a => u (.inr a))).mpr s
  have e := (h p hp trivial (fun a => u (.inl a))).mp w
  rw [class_one.mpr c] at e
  exact ⟨e,T,t,fun q hq mQ r => (h q hq trivial mQ).mpr (by rwa [class_one.mpr r])⟩

theorem only_if {m : ℕ} (hm : 1 ≤ m) {R : Set (ZMod m)}
    (v : Decides (full f) (fun _ => True) m R) : generated f ≤ cyc m := by
  have : NeZero m := ⟨by omega⟩
  have := galoisRoots hf d
  obtain ⟨_,T,t,u⟩ := one_mem hf n d hm v
  apply contained (t.union (finiteBad (Discriminant.discr_ne hf n d)))
  intro p hp w e
  have := Fact.mk hp
  exact (Cycles.splitting hf n d (fun a => w (.inr a))).mp
    (u p hp (fun a => w (.inl a)) e)

theorem criterion : Listed (full f) ↔ commutes (generated f) := by
  refine ⟨?_,of_commutes hf n d⟩
  rintro ⟨m,hm,R,v⟩
  have : NeZero m := ⟨by omega⟩
  exact smaller (only_if hf n d hm v)
end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.Lists
