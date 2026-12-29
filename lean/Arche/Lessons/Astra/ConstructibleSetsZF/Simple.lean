import Arche.Lessons.Astra.ConstructibleSetsZF.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.ConstructibleSetsZF.Simple

open ZFSet FirstOrder Language Structure
open Arche.Lessons.ModelsOfSetTheory.Reflection
open Arche.Lessons.ModelsOfSetTheory
open Arche.Lessons.Astra.ConstructibleSetsZF.Shared
universe u

variable {W : Ordinal.{u} → ZFSet.{u}} (T : Tower W)

lemma tr_iff {M : ZFSet.{u}} (h : M.IsTransitive) (x : M) :
    x.1.IsTransitive ↔ ∀ y : M, y.1 ∈ x.1 → ∀ z : M, z.1 ∈ y.1 → z.1 ∈ x.1 := by
  refine ⟨fun ht y hy z hz => ht.mem_trans hz hy,fun H y hy z hz => ?_⟩
  have k := h.mem_trans hy x.2
  exact H ⟨y,k⟩ hy ⟨z,h.mem_trans hz k⟩ hz

lemma ord_dfb {M : ZFSet.{u}} (h : M.IsTransitive) :
    Dfb Set.univ (fun v : Fin 1 → M => (v 0).1.IsOrdinal) := by
  have d : Dfb Set.univ (fun v : Fin 1 → M =>
    (∀ y : M, y.1 ∈ (v 0).1 → ∀ z : M, z.1 ∈ y.1 → z.1 ∈ (v 0).1) ∧
    ∀ x : M, x.1 ∈ (v 0).1 → ∀ y : M, y.1 ∈ x.1 → ∀ z : M, z.1 ∈ y.1 → z.1 ∈ x.1) := by dfb
  refine d.congr fun v => ?_
  rw [isOrdinal_iff_forall_mem_isTransitive,tr_iff h]
  refine and_congr_right fun _ => ⟨fun H x hx => (tr_iff h x).mp (H _ hx),fun H x hx => ?_⟩
  let y : M := ⟨x,h.mem_trans hx (v 0).2⟩
  exact (tr_iff h y).mpr (H y hx)

include T

/-- Each stage is included in the corresponding stage of the cumulative hierarchy. -/
lemma rank_bound (α : Ordinal.{u}) : ∀ x ∈ W α, rank x < α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [T.zero]
  | add_one α ih =>
    intro x hx
    have sub := ((T.next α x).mp hx).1
    exact Order.lt_succ_iff.mpr (rank_le_iff.mpr fun y hy => ih y (sub hy))
  | limit l hl ih =>
    intro x hx
    obtain ⟨β,hβ,hx⟩ := (T.cont l hl x).mp hx
    exact (ih β hβ x hx).trans hβ

/-- The ordinals in a stage form the von Neumann ordinal of its index. -/
lemma ord_mem (α : Ordinal.{u}) : α.toZFSet ∈ W (α+1) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    refine (T.next α _).mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨β,hβ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact T.mono (Order.succ_le_of_lt hβ) (ih β hβ)
    · refine (ord_dfb (T.tr α)).congr fun v => ?_
      exact ⟨(isOrdinal_toZFSet α).mem,
        fun h => Ordinal.mem_toZFSet_iff.mpr ⟨_,rank_bound T α _ (v 0).2,h.toZFSet_rank_eq⟩⟩

lemma pair_mem {α : Ordinal.{u}} {x y : ZFSet.{u}} (hx : x ∈ W α) (hy : y ∈ W α) :
    ({x,y} : ZFSet) ∈ W (α+1) := by
  refine (T.next α _).mpr ⟨?_,?_⟩
  · intro z hz
    simp only [mem_insert_iff,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  · have h : Dfb Set.univ (fun v : Fin 1 → W α => v 0 = ⟨x,hx⟩ ∨ v 0 = ⟨y,hy⟩) := by dfb
    exact h.congr fun v => by simp [Subtype.ext_iff]

lemma union_mem {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ W α) : ⋃₀ x ∈ W (α+1) := by
  refine (T.next α _).mpr ⟨?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,hz⟩ := mem_sUnion.mp hz
    exact (T.tr α).mem_trans hz ((T.tr α).mem_trans hy hx)
  · have h : Dfb Set.univ (fun v : Fin 1 → W α =>
        ∃ y : W α, y.1 ∈ (⟨x,hx⟩ : W α).1 ∧ (v 0).1 ∈ y.1) := by dfb
    refine h.congr fun v => ⟨fun hz => ?_,fun ⟨y,hy,hz⟩ => mem_sUnion_of_mem hz hy⟩
    obtain ⟨y,hy,hz⟩ := mem_sUnion.mp hz
    exact ⟨⟨_,(T.tr α).mem_trans hy hx⟩,hy,hz⟩


lemma elem {x : Cls W} {y : ZFSet.{u}} (hy : y ∈ x.1) : ∃ α, y ∈ W α := by
  obtain ⟨α,hα⟩ := x.2
  exact ⟨α,(T.tr α).mem_trans hy hα⟩

lemma extensionality : Cls W ⊨ set.extensionality := by
  refine set.realize_extensionality.mpr fun x y h => ?_
  change ∀ z : Cls W, z.1 ∈ x.1 ↔ z.1 ∈ y.1 at h
  exact Subtype.ext (ZFSet.ext fun z => ⟨fun hz => (h ⟨z,elem T (x := x) hz⟩).mp hz,
    fun hz => (h ⟨z,elem T (x := y) hz⟩).mpr hz⟩)

lemma emptySet : Cls W ⊨ set.emptySet := by
  have h := ord_mem T 0
  rw [Ordinal.toZFSet_zero] at h
  exact set.realize_emptySet.mpr ⟨⟨∅,_,h⟩,fun y => notMem_empty y.1⟩

lemma pairing : Cls W ⊨ set.pairing := by
  refine set.realize_pairing.mpr fun x y => ?_
  obtain ⟨α,hx⟩ := x.2
  obtain ⟨β,hy⟩ := y.2
  have h := pair_mem T (T.mono (le_max_left α β) hx) (T.mono (le_max_right α β) hy)
  refine ⟨⟨_,_,h⟩,?_,?_⟩
  · change x.1 ∈ ({x.1,y.1} : ZFSet)
    simp
  · change y.1 ∈ ({x.1,y.1} : ZFSet)
    simp

lemma union : Cls W ⊨ set.union := by
  refine set.realize_union.mpr fun x => ?_
  obtain ⟨α,hx⟩ := x.2
  exact ⟨⟨_,_,union_mem T hx⟩,fun y z hy hz => mem_sUnion_of_mem (y := z.1) (z := y.1) hy hz⟩

omit T in
lemma foundation : Cls W ⊨ set.foundation := by
  apply set.realize_foundation_of_wellFounded
  exact InvImage.wf (fun x : Cls W => x.1) mem_wf

/-- The von Neumann ordinal ω itself witnesses the axiom of infinity. -/
lemma infinity : Cls W ⊨ set.infinity := by
  let ω₀ := Ordinal.omega0.{u}
  let w : Cls W := ⟨ω₀.toZFSet,_,ord_mem T ω₀⟩
  have h0 : ∅ ∈ w.1 := by
    exact Ordinal.mem_toZFSet_iff.mpr ⟨0,Ordinal.omega0_pos,Ordinal.toZFSet_zero⟩
  refine set.realize_infinity.mpr ⟨w,
    ⟨⟨∅,elem T (x := w) h0⟩,h0,fun z => notMem_empty z.1⟩,fun y hy => ?_⟩
  change y.1 ∈ ω₀.toZFSet at hy
  obtain ⟨α,hα,he⟩ := Ordinal.mem_toZFSet_iff.mp hy
  have hs : insert y.1 y.1 ∈ w.1 := by
    refine Ordinal.mem_toZFSet_iff.mpr ⟨α+1,?_,by rw [Ordinal.toZFSet_add_one,he]⟩
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hα
    simpa [ω₀] using Ordinal.natCast_lt_omega0 (n+1)
  refine ⟨⟨_,elem T (x := w) hs⟩,hs,fun z => ?_⟩
  change z.1 ∈ insert y.1 y.1 ↔ z.1 ∈ y.1 ∨ z = y
  rw [mem_insert_iff,or_comm]
  exact or_congr Iff.rfl ⟨fun h => Subtype.ext h,fun h => congrArg (fun x : Cls W => x.1) h⟩

theorem simple :
    Cls W ⊨ set.extensionality ∧ Cls W ⊨ set.emptySet ∧ Cls W ⊨ set.pairing ∧
    Cls W ⊨ set.union ∧ Cls W ⊨ set.infinity ∧ Cls W ⊨ set.foundation :=
  ⟨extensionality T,emptySet T,pairing T,union T,infinity T,foundation⟩

end Arche.Lessons.Astra.ConstructibleSetsZF.Simple

