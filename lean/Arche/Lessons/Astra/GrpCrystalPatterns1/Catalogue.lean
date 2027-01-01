import Arche.Lessons.Astra.GrpCrystalPatterns1.Mirrors
import Arche.Lessons.Astra.GrpCrystalPatterns1.Distribution

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Catalogue
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Lattices Rows Point Negative Arche.Lessons.Astra.GrpCrystalPatterns1.Distribution Marks Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

inductive Direct | p1 | p2 | p3 | p4 | p6
  deriving DecidableEq, Fintype
inductive Kind | pos (r : Direct) | pm | pg | cm | mixed (r : Row)
  deriving DecidableEq, Fintype

def Direct.n : Direct → ℕ
  | .p1 => 1
  | .p2 => 2
  | .p3 => 3
  | .p4 => 4
  | .p6 => 6

def Direct.grid : Direct → Grid
  | .p3 | .p6 => .hex
  | _ => .square

def Kind.group : Kind → Group2
  | .pos r => Base r.grid r.n
  | .pm => FewSymmetries.pm
  | .pg => FewSymmetries.pg
  | .cm => FewSymmetries.cm
  | .mixed r => r.group

def RowFree : Row → List ℕ
  | .pmg | .pgg => [2,2]
  | .cmm => [2]
  | .p31m => [3]
  | .p4g => [4]
  | _ => []

def RowCorners : Row → List ℕ
  | .pmm => [2,2,2,2]
  | .cmm => [2,2]
  | .p3m1 => [3,3,3]
  | .p31m => [3]
  | .p4m => [4,4,2]
  | .p4g => [2]
  | .p6m => [6,3,2]
  | _ => []

def RowBorders : Row → ℕ
  | .pgg => 0
  | _ => 1

/-- All seventeen lists, with repeated entries for different orbits. -/
def table : Kind → Data
  | .pos r => lists (orders r.n) [] 0
  | .pm => lists [] [] 2
  | .pg => lists [] [] 0
  | .cm => lists [] [] 1
  | .mixed r => lists (RowFree r) (RowCorners r) (RowBorders r)

lemma fits (r : Direct) : Fits r.grid r.n := by
  cases r
  · exact .plain _
  · exact .twoSq
  · exact .three
  · exact .four
  · exact .six

theorem crystal (t : Kind) : IsCrystallographic t.group := by
  cases t with
  | pos r => exact base_crystal (fits r)
  | pm => exact facts_pm.1
  | pg => exact facts_pg.1
  | cm => exact facts_cm.1
  | mixed r => exact row_crystal r

variable {Γ : Group2}

lemma direct_kind {n : ℕ} (a : allowed n) : ∃ r : Direct, r.n = n := by
  rcases a with rfl|rfl|rfl|rfl|rfl
  · exact ⟨.p1,rfl⟩
  · exact ⟨.p2,rfl⟩
  · exact ⟨.p3,rfl⟩
  · exact ⟨.p4,rfl⟩
  · exact ⟨.p6,rfl⟩

lemma without_reversals (h : IsCrystallographic Γ) (v : ∀ A ∈ pointGroup Γ, dt A = 1) :
    ∃ r : Direct, Iso Γ (Kind.pos r).group := by
  obtain ⟨r,p⟩ := direct_kind (fewSymmetries.1.1 Γ h v).2.1
  have b : ∀ A ∈ pointGroup (Base r.grid r.n), dt A = 1 := by
    rw [base_point (fits r)]; exact fun _ => pos_sign (fits r).pos
  refine ⟨r,(fewSymmetries.1.2.2 Γ _ h (base_crystal (fits r)) v b).mpr ?_⟩
  rw [base_point (fits r),size (fits r).pos.ne',p]

lemma single_axis {A : Orth} (m : A ∈ pointGroup Γ) (s : dt A = -1)
    (u : ¬∃ B ∈ pointGroup Γ, dt B = 1 ∧ B ≠ 1) :
    pointGroup Γ = Subgroup.zpowers A := by
  apply le_antisymm _ (Subgroup.zpowers_le.mpr m)
  intro B t
  rcases rot_or_refl B with v|v
  · have e : B = 1 := by by_contra q; exact u ⟨_,t,v.1,q⟩
    rw [e]; exact one_mem _
  · have e : B*A = 1 := by
      by_contra q
      exact u ⟨_,mul_mem t m,by rw [dt_mul,v.1,s]; norm_num,q⟩
    rw [show B = A by rw [← refl_inv s]; exact eq_inv_of_mul_eq_one_left e]
    exact Subgroup.mem_zpowers _

theorem classify (h : IsCrystallographic Γ) : ∃ t : Kind, Iso Γ t.group := by
  by_cases a : ∃ A ∈ pointGroup Γ, dt A = -1
  · by_cases b : ∃ B ∈ pointGroup Γ, dt B = 1 ∧ B ≠ 1
    · obtain ⟨r,_,e⟩ := Higher.classify h ⟨a,b⟩
      exact ⟨.mixed r,e⟩
    · obtain ⟨A,m,s⟩ := a
      rcases fewSymmetries.2.1 Γ h ⟨_,s,single_axis m s b⟩ with e|e|e
      · exact ⟨.pm,e⟩
      · exact ⟨.pg,e⟩
      · exact ⟨.cm,e⟩
  · have v (A : Orth) (m : A ∈ pointGroup Γ) : dt A = 1 :=
      ((rot_or_refl A).resolve_right fun r => a ⟨_,m,r.1⟩).1
    obtain ⟨r,e⟩ := without_reversals h v
    exact ⟨.pos r,e⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Catalogue
