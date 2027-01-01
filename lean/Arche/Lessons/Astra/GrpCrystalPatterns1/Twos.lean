import Arche.Lessons.Astra.GrpCrystalPatterns1.Rows
import Arche.Lessons.Astra.GrpCrystalPatterns1.Residues

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Twos
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Rows Lattices Negative Residues Arche.Lessons.Astra.GrpCrystalPatterns1.Positive Arche.Lessons.Astra.GrpCrystalPatterns1.Linear

variable {Γ Δ : Group2} {φ : Γ ≃* Δ} {b : Grid} {σ : Orth} {x : ℂ} {g : Motion}

def Split (Γ : Group2) : Prop :=
  ∀ σ ∈ pointGroup Γ, dt σ = -1 → ∀ v ∈ lattice Γ,
    ∃ a ∈ lattice Γ, ∃ d ∈ lattice Γ, v = a+d ∧ σ a = a ∧ σ d = -d

lemma split_map (E : Extension φ) (p : Split Γ) : Split Δ := by
  intro A h s v t
  obtain ⟨g,rfl⟩ := back φ h
  obtain ⟨z,rfl⟩ := E.F.surjective v
  obtain ⟨a,ma,d,md,rfl,fa,fd⟩ :=
    p _ ⟨_,g.2,rfl⟩ ((E.sign g).symm.trans s) _ ((E.lat _).mp t)
  exact ⟨E.F a,(E.lat _).mpr ma,E.F d,(E.lat _).mpr md,map_add _ _ _,
    by rw [← E.acts,fa],by rw [← E.acts,fd,map_neg]⟩

lemma split_square (e : Admissible .square 2 κ x) : Split (Full .square 2 κ x) := by
  have t := splits_of_square (Γ := Full .square 2 κ x) (by intro z; rw [full_lattice e]; rfl)
  intro A m s v mv
  obtain ⟨a,ma,b,mb,d,j,k⟩ := t v mv
  rcases axes e m s with rfl|rfl
  · exact ⟨a,ma,b,mb,d,j,k⟩
  · refine ⟨b,mb,a,ma,d.trans (add_comm _ _),?_,?_⟩
    · rw [τ,mul_app,R_two,show κ b = -b from k,neg_neg]
    · rw [τ,mul_app,R_two,show κ a = a from j]

lemma centred : ¬Split Row.cmm.group := by
  intro p
  have E : lattice cm = lattice Row.cmm.group := by
    rw [row_lattice]
    ext z; exact facts_cm.2.2.1 _
  apply cm_not_splits
  unfold Splits
  rw [E]
  exact p κ (rev_point .centred 2 κ 0) κ_sign

def Lift (Γ : Group2) (σ : Orth) := ∃ g ∈ Γ, lin g = σ ∧ g * g = 1

def AllLift (Γ : Group2) := ∀ σ ∈ pointGroup Γ, dt σ = -1 → Lift Γ σ
def SomeLift (Γ : Group2) := ∃ σ, dt σ = -1 ∧ Lift Γ σ

lemma lift_map (E : Extension φ) (g : Γ) (p : Lift Γ (lin (g:Motion))) :
    Lift Δ (lin (φ g:Motion)) := by
  obtain ⟨y,m,w,sq⟩ := p
  let a : Γ := ⟨y,m⟩
  have e : a*a = 1 := Subtype.ext sq
  refine ⟨_,(φ a).2,(same_iff E a g).mpr w,?_⟩
  rw [← Subgroup.coe_mul,← map_mul,e,map_one]; rfl

lemma all_map (E : Extension φ) (p : AllLift Γ) : AllLift Δ := by
  intro A h s
  obtain ⟨g,rfl⟩ := back φ h
  exact lift_map E g (p _ ⟨_,g.2,rfl⟩ ((E.sign g).symm.trans s))

lemma some_map (E : Extension φ) (p : SomeLift Γ) : SomeLift Δ := by
  obtain ⟨A,s,y,m,rfl,sq⟩ := p
  let a : Γ := ⟨y,m⟩
  exact ⟨_,(E.sign a).trans s,lift_map E a ⟨y,m,rfl,sq⟩⟩

lemma square_iff (s : dt (lin g) = -1) : g*g = 1 ↔ g 0 + lin g (g 0) = 0 := by
  rw [← mul_zero']
  exact ⟨fun e => by rw [e]; rfl,fun e => motion_ext
    (by rw [map_mul,refl_sq s,map_one]) e⟩

lemma zero_lift (m : mirrorLift σ x ∈ Γ) (s : dt σ = -1)
    (v : x + σ x = 0) : Lift Γ σ :=
  ⟨_,m,lin_mirror _ _,(square_iff (by rw [lin_mirror]; exact s)).mpr
    (by rw [mirror_zero,lin_mirror]; exact v)⟩

lemma both : AllLift Row.pmm.group := by
  intro A m s
  rcases axes (kappa_zero .twoSq) m s with rfl|rfl
  · exact zero_lift (rev_mem .square 2 κ 0) κ_sign (by simp)
  · exact zero_lift (τ_offset (kappa_zero .twoSq)) τ_sign (by norm_num [Row.offset])

lemma has_one : SomeLift Row.pmg.group :=
  ⟨τ,τ_sign,zero_lift (τ_offset pmg_data) τ_sign (by norm_num [Row.offset])⟩

lemma miss_κ {n : ℕ} (e : Admissible .square n κ x) (t : x.re = 1/2) :
    ¬ Lift (Full .square n κ x) κ := by
  rintro ⟨g,m,v,h⟩
  have a : dt (lin g) = -1 := v.symm ▸ κ_sign
  have z := (square_iff a).mp h
  rw [v,κ_apply] at z
  have r := congrArg Complex.re z
  simp at r
  obtain ⟨i,j,k,-⟩ := sq_coord (rev_class e m a).2
  rw [Complex.sub_re,t] at k
  apply half_nonint (-i)
  rw [Int.cast_neg]; linarith

lemma miss_τ : ¬Lift Row.pgg.group τ := by
  rintro ⟨g,m,v,h⟩
  have a : dt (lin g) = -1 := v.symm ▸ τ_sign
  have z := (square_iff a).mp h
  rw [v,τ_apply] at z
  have r := congrArg Complex.im z
  simp at r
  obtain ⟨i,j,-,k⟩ := sq_coord (rev_class pgg_data m a).2
  rw [Complex.sub_im,show c.im = 1/2 by norm_num [c]] at k
  apply half_nonint (-j)
  rw [Int.cast_neg]; linarith

lemma missing : ¬AllLift Row.pmg.group :=
  fun p => miss_κ pmg_data (by norm_num) (p κ (rev_point .square 2 κ (1/2)) κ_sign)

lemma neither : ¬SomeLift Row.pgg.group := by
  rintro ⟨A,s,h⟩
  have m : A ∈ pointGroup Row.pgg.group := by
    obtain ⟨g,v,w,-⟩ := h
    exact ⟨_,v,w⟩
  rcases axes pgg_data m s with rfl|rfl
  · exact miss_κ pgg_data (by norm_num [c]) h
  · exact miss_τ h

lemma sep_centred (e : Admissible .square 2 κ x) :
    ¬Iso (Full .square 2 κ x) Row.cmm.group := by
  rintro ⟨φ⟩
  obtain ⟨E⟩ := extension (full_crystal e) (row_crystal _) φ
  exact centred (split_map E (split_square e))

lemma pmm_pmg : ¬Iso Row.pmm.group Row.pmg.group := by
  rintro ⟨φ⟩
  obtain ⟨E⟩ := extension (row_crystal _) (row_crystal _) φ
  exact missing (all_map E both)

lemma pmg_pgg : ¬Iso Row.pmg.group Row.pgg.group := by
  rintro ⟨φ⟩
  obtain ⟨E⟩ := extension (row_crystal _) (row_crystal _) φ
  exact neither (some_map E has_one)

lemma pmm_pgg : ¬Iso Row.pmm.group Row.pgg.group := by
  rintro ⟨φ⟩
  obtain ⟨E⟩ := extension (row_crystal _) (row_crystal _) φ
  exact neither (some_map E ⟨κ,κ_sign,both _ (rev_point .square 2 κ 0) κ_sign⟩)

end Arche.Lessons.Astra.GrpCrystalPatterns1.Twos
