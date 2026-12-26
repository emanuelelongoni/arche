import Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared
import Arche.Lessons.Nilpotent.CommutatorsOfSeriesTerms

namespace Arche.Lessons.Astra.NilpotentStabilityGroups1.Holomorph

open Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared
open Arche.Lessons.Nilpotent.CommutatorsOfSeriesTerms (three_subgroups)
open Subgroup SemidirectProduct
open scoped commutatorElement

variable {G : Type*} [Group G] {n : ℕ} (C : Chain G n)

abbrev Γ := G ⋊[C.stab.subtype] C.stab

def T (i : ℕ) : Subgroup (Γ C) := (C.term i).map inl

/-- Index j is the term γ_(j+1) of the stability group inside Γ. -/
def D (j : ℕ) : Subgroup (Γ C) :=
  ((⊤ : Subgroup C.stab).lowerCentralSeries j).map inr

theorem normal (h : ∀ i, (C.term i).Normal) (i : ℕ) : (T C i).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ ⟨g,a⟩
  refine ⟨_,(h i).conj_mem _ (C.preserve a.property i hx) g,?_⟩
  change inl (g * C.stab.subtype a x * g⁻¹) = _
  rw [map_mul,map_mul,map_inv,inl_aut,map_inv,mk_eq_inl_mul_inr]
  group

/-- Mathlib uses xyx⁻¹y⁻¹, so evaluate the displacement on x⁻¹. -/
lemma displacement (x : G) (a : C.stab) :
    ⁅(inl x : Γ C),(inr a : Γ C)⁆ = inl (x * (a.val x)⁻¹) := by
  change _ = inl (x * (C.stab.subtype a x)⁻¹)
  rw [commutatorElement_def,map_mul,map_inv,inl_aut,map_inv]
  group

lemma first (i : ℕ) : ⁅T C i,D C 0⁆ ≤ T C (i+1) := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨a,_,rfl⟩
  rw [displacement]
  have e := a.property i x⁻¹ ((C.term i).inv_mem hx)
  rw [inv_inv,map_inv] at e
  exact ⟨_,e,rfl⟩

lemma next (j : ℕ) : D C (j+1) = ⁅D C j,D C 0⁆ := by
  unfold D
  rw [lowerCentralSeries_succ,Subgroup.map_commutator]
  rfl

theorem depth (h : ∀ i, (C.term i).Normal) (i j : ℕ) :
    ⁅T C i,D C j⁆ ≤ T C (i+j+1) := by
  induction j generalizing i with
  | zero => exact first C i
  | succ j ih =>
    have := normal C h (i + j.succ + 1)
    rw [next, Subgroup.commutator_comm]
    apply three_subgroups
    · rw [Subgroup.commutator_comm (D C 0)]
      refine (Subgroup.commutator_mono (first C i) le_rfl).trans ?_
      rw [show i+j.succ+1 = i+1+j+1 by omega]
      exact ih (i+1)
    · exact (Subgroup.commutator_mono (ih i) le_rfl).trans (first C (i+j+1))

theorem bound (h : ∀ i, (C.term i).Normal) :
    (⊤ : Subgroup C.stab).lowerCentralSeries (n-1) = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  apply mem_bot.mpr
  apply Subtype.ext
  ext x
  have hx : (inl x : Γ C) ∈ T C 0 := ⟨x,by rw [C.start]; trivial,rfl⟩
  have hd : (inr a : Γ C) ∈ D C (n-1) := ⟨a,ha,rfl⟩
  have m := depth C h 0 (n-1) (commutator_mem_commutator hx hd)
  rw [displacement,T,C.stop _ (by omega),Subgroup.map_bot,mem_bot,← map_one
    (inl : G →* Γ C),inl_inj,mul_inv_eq_one] at m
  exact m.symm

theorem certificate (h : ∀ i, (C.term i).Normal) :
    Group.IsNilpotent C.stab ∧ Group.nilpotencyClass C.stab ≤ n-1 ∧
    (n ≤ 1 → C.stab = ⊥) ∧ (n = 2 → IsMulCommutative C.stab) := by
  have b := bound C h
  have nil : Group.IsNilpotent C.stab := nilpotent_iff_lowerCentralSeries.mpr ⟨_,b⟩
  have cl := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp b
  refine ⟨nil,cl,?_,fun h2 => Group.IsNilpotent.nilpotencyClass_le_one_iff.mp (by omega)⟩
  intro hn
  rw [show n-1=0 by omega,lowerCentralSeries_zero] at b
  exact eq_bot_iff.mpr fun x hx => mem_bot.mpr <|
    congrArg Subtype.val (show (⟨x,hx⟩ : C.stab) = 1 from
      mem_bot.mp (b ▸ (mem_top (⟨x,hx⟩ : C.stab))))

end Arche.Lessons.Astra.NilpotentStabilityGroups1.Holomorph
