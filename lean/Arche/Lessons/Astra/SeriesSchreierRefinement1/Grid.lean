import Arche.Lessons.GroupSeries.RefineNormalSeries
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Arche.Lessons.GroupProofs.Homomorphisms.ButterflyThreeWays

namespace Arche.Lessons.Astra.SeriesSchreierRefinement1.Grid

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.SchreierRefinement Arche.Lessons.GroupSeries.RefineNormalSeries
open Arche.Lessons.GroupProofs.Homomorphisms.ButterflyThreeWays
open scoped Pointwise

namespace Example


open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.SchreierRefinement DihedralGroup Subgroup

abbrev D := DihedralGroup 4
def V : Subgroup D := Subgroup.closure {r 2, sr 0}
def S : Subgroup D := zpowers (sr 0)

lemma memV (x : D) : x ∈ V ↔ x = r 0 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2 := by
  let W : Subgroup D :=
    { carrier := {g | g = r 0 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2}
      one_mem' := .inl rfl
      mul_mem' := by simp only [Set.mem_ofPred_eq]; decide +kernel
      inv_mem' := by simp only [Set.mem_ofPred_eq]; decide +kernel }
  have le : V ≤ W := by
    rw [V,Subgroup.closure_le]
    rintro g (rfl|rfl)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  refine ⟨fun h => le h,?_⟩
  have hr : r 2 ∈ V := Subgroup.subset_closure (.inl rfl)
  have hs : sr 0 ∈ V := Subgroup.subset_closure (.inr rfl)
  rintro (rfl|rfl|rfl|rfl)
  exacts [V.one_mem,hr,hs,V.mul_mem hs hr]

lemma memS (x : D) : x ∈ S ↔ x = r 0 ∨ x = sr 0 := by
  constructor
  · intro hx
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hx
    dsimp only
    rw [← pow_mod_orderOf,orderOf_sr]
    have h : n%2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases n%2 <;> decide +kernel
  · rintro (rfl|rfl)
    exacts [S.one_mem,Subgroup.mem_zpowers _]

lemma leV : S ≤ V := by
  rw [S,zpowers_le]
  exact (memV _).mpr (.inr (.inr (.inl rfl)))

lemma normalV : V.Normal := by
  constructor
  simp only [memV]
  decide +kernel

lemma normalS : (S.subgroupOf V).Normal := by
  rw [normal_subgroupOf_iff_le_normalizer leV]
  change ∀ ⦃g : D⦄, g ∈ V → g ∈ normalizer S
  simp only [memV,mem_normalizer_iff,memS]
  decide +kernel

lemma notNormal : ¬ S.Normal := by
  intro h
  have bad := (memS _).mp (h.conj_mem (sr 0) (Subgroup.mem_zpowers _) (r 1))
  exact (by decide +kernel : ¬ ((r 1 : D) * sr 0 * (r 1)⁻¹ = r 0 ∨
    (r 1 : D) * sr 0 * (r 1)⁻¹ = sr 0)) bad

def short : Series D where
  length := 1
  term := ![⊤,⊥]
  first := rfl
  last := rfl
  step := by intro i; fin_cases i; exact bot_le

def long : Series D where
  length := 3
  term := ![⊤,V,S,⊥]
  first := rfl
  last := rfl
  step := by intro i; fin_cases i; exacts [le_top,leV,bot_le]

theorem counterexample : ∃ H K : Series (DihedralGroup 4),
    H.IsSubnormal ∧ K.IsSubnormal ∧ H.length = 1 ∧ K.length = 3 ∧
    cell H K 0 2 = Subgroup.zpowers (DihedralGroup.sr 0) ∧ ¬ (cell H K 0 2).Normal := by
  have eq : cell short long 0 2 = S := by
    change (⊥ : Subgroup D) ⊔ ⊤ ⊓ S = S
    simp
  refine ⟨short,long,?_,?_,rfl,rfl,eq,eq.symm ▸ notNormal⟩
  · intro i
    change Fin 1 at i
    fin_cases i
    change ((⊥ : Subgroup D).subgroupOf ⊤).Normal
    infer_instance
  · intro i
    change Fin 3 at i
    fin_cases i
    · have := normalV
      change (V.subgroupOf ⊤).Normal
      infer_instance
    · exact normalS
    · change ((⊥ : Subgroup D).subgroupOf S).Normal
      infer_instance


end Example

variable {G : Type*} [Group G] {S T : Series G}

/-- Identify the joins in the library grid with the actual set products. -/
lemma product_eq {A B C : Subgroup G} (h : (C : Set G) = (A : Set G) * (B : Set G)) :
    C = A ⊔ B := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ : x ∈ (A : Set G) * (B : Set G) := h ▸ hx
    exact mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
  · intro x hx
    show x ∈ (C : Set G)
    rw [h]
    exact ⟨x,hx,1,B.one_mem,mul_one x⟩
  · intro x hx
    show x ∈ (C : Set G)
    rw [h]
    exact ⟨1,A.one_mem,x,hx,one_mul x⟩

lemma cellProduct (s : S.IsSubnormal) (i : ℕ) (hi : i < S.length) (T : Series G) (j : ℕ) :
    (cell S T i j : Set G) = (tm S (i+1) : Set G) * ((tm S i ⊓ tm T j : Subgroup G) : Set G) := by
  ext x
  exact mem_sup_of_normal (isSubnormal_iff.mp s i hi) (tm_antitone S i.le_succ) inf_le_left

/-- Apply the left wing of the butterfly to a single pair of steps. The meet
calculation is Dedekind's law in the wing, requiring only relative normality. -/
lemma wing (s : S.IsSubnormal) (t : T.IsSubnormal) {i j : ℕ}
    (hi : i < S.length) (hj : j < T.length) :
    ((body S T i j).2 : Set G) =
      ((tm S (i+1) ⊓ tm T j : Subgroup G) : Set G) *
      ((tm S i ⊓ tm T (j+1) : Subgroup G) : Set G) ∧
    PerspectiveDown (cell S T i j,cell S T i (j+1)) (body S T i j) := by
  let w := leftWing (tm_antitone S i.le_succ) (tm_antitone T j.le_succ)
    (isSubnormal_iff.mp s i hi) (isSubnormal_iff.mp t j hj)
  have top : w.top = cell S T i j := product_eq (A := tm S (i+1)) (B := tm S i ⊓ tm T j) rfl
  have bot : w.bot = cell S T i (j+1) :=
    product_eq (A := tm S (i+1)) (B := tm S i ⊓ tm T (j+1)) rfl
  have prod : (w.body : Set G) =
      ((tm S (i+1) ⊓ tm T j : Subgroup G) : Set G) *
      ((tm S i ⊓ tm T (j+1) : Subgroup G) : Set G) := by
    rw [← left_overlap (tm_antitone S i.le_succ)]
    rfl
  have bodyEq : w.body = (body S T i j).2 := product_eq prod
  unfold PerspectiveDown IsQuotient
  rw [← bodyEq,← top,← bot]
  refine ⟨prod,⟨w.bot_le_top,w.bot_normal⟩,⟨w.body_le,w.body_normal⟩,w.C_le_top,
    Set.Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,w.le_bot ha,b,hb,rfl⟩
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    exact w.top.mul_mem (w.bot_le_top ha) (w.C_le_top hb)
  · exact w.meet.symm.trans (inf_comm _ _)

/-- One of the two rows of assertions, including the shared endpoint of
successive blocks. Positions are counted from zero. -/
structure Row (H K : Series G) (n : 1 ≤ K.length) : Prop where
  product : ∀ i < H.length, ∀ j ≤ K.length, (cell H K i j : Set G) =
    (tm H (i+1) : Set G) * ((tm H i ⊓ tm K j : Subgroup G) : Set G)
  bounds : ∀ i < H.length, ∀ j ≤ K.length,
    tm H (i+1) ≤ cell H K i j ∧ cell H K i j ≤ tm H i
  endpoints : ∀ i < H.length, cell H K i 0 = tm H i ∧ cell H K i K.length = tm H (i+1)
  normal : ∀ i < H.length, ∀ j < K.length,
    IsQuotient (cell H K i j,cell H K i (j+1))
  length : (grid H K n).length = H.length * K.length
  subnormal : (grid H K n).IsSubnormal
  refines : (grid H K n).Refines H
  original : ∀ i ≤ H.length, tm (grid H K n) (i*K.length) = tm H i
  position : ∀ i < H.length, ∀ j ≤ K.length, tm (grid H K n) (i*K.length+j) = cell H K i j

lemma row (s : S.IsSubnormal) (t : T.IsSubnormal) (n : 1 ≤ T.length) : Row S T n := by
  refine ⟨fun i hi j _ => cellProduct s i hi T j,
    fun i _ _ _ => ⟨le_sup_left,sup_le (tm_antitone S i.le_succ) inf_le_left⟩,
    fun i _ => ⟨cell_zero _ _ _,cell_last _ _ _⟩,
    fun _ hi _ hj => (wing s t hi hj).2.1,rfl,grid_isSubnormal s t n,grid_refines n,?_,?_⟩
  · intro i hi
    rcases hi.lt_or_eq with hi|rfl
    · simpa [cell_zero,mul_comm] using tm_grid S T n hi (Nat.zero_le _)
    · exact (tm_length (grid S T n)).trans (tm_length S).symm
  · intro i hi j hj
    rw [add_comm,mul_comm]
    exact tm_grid S T n hi hj

def pair (H K : Series G) (i j : ℕ) := (cell H K i j,cell H K i (j+1))

theorem certificate (H K : Series G) (h : H.IsSubnormal) (k : K.IsSubnormal)
    (m : 1 ≤ H.length) (n : 1 ≤ K.length) :
    Row H K n ∧ Row K H m ∧
    (∀ i < H.length, ∀ j < K.length,
      ((body H K i j).2 : Set G) = ((tm H (i+1) ⊓ tm K j : Subgroup G) : Set G) *
        ((tm H i ⊓ tm K (j+1) : Subgroup G) : Set G) ∧
      IsQuotient (body H K i j) ∧
      PerspectiveDown (pair H K i j) (body H K i j) ∧
      PerspectiveDown (pair K H j i) (body H K i j) ∧
      Projective (pair H K i j) (pair K H j i) ∧
      FactorIso (cell H K i j) (cell H K i (j+1)) (body H K i j).1 (body H K i j).2 ∧
      FactorIso (body H K i j).1 (body H K i j).2 (cell K H j i) (cell K H j (i+1)) ∧
      FactorIso (cell H K i j) (cell H K i (j+1)) (cell K H j i) (cell K H j (i+1))) ∧
    (∀ P Q : Series G, P.length = 1 → ∀ j, cell P Q 0 j = tm Q j) ∧
    (∃ P Q : Series (DihedralGroup 4),
      P.IsSubnormal ∧ Q.IsSubnormal ∧ P.length = 1 ∧ Q.length = 3 ∧
      cell P Q 0 2 = Subgroup.zpowers (DihedralGroup.sr 0) ∧ ¬ (cell P Q 0 2).Normal) := by
  refine ⟨row h k n,row k h m,?_,?_,Example.counterexample⟩
  · intro i hi j hj
    obtain ⟨e,left⟩ := wing h k hi hj
    have right := (wing k h hj hi).2
    rw [body_comm H K i j] at right
    exact ⟨e,left.2.1,left,right,projective_of_common left right,left.factorIso,
      factorIso_symm right.factorIso,cell_swap h k hi hj⟩
  · intro P Q hp j
    simp [cell,tm_zero,tm_of_le P hp.le]

end Arche.Lessons.Astra.SeriesSchreierRefinement1.Grid
