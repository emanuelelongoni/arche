import Arche.Lessons.Astra.GrpCrystalPatterns1.Distribution
import Arche.Lessons.Astra.GrpCrystalPatterns1.Flip

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Peaks
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Marks Bundles Point Rows Negative Flip Arche.Lessons.Astra.GrpCrystalPatterns1.Positive

variable {b : Grid} {n : ℕ} {σ : Orth} {x z y : ℂ}

lemma fixed_iff (f : Fits b n) (A : pointGroup (Base b n)) :
    A • (z : Count.Cl (Base b n)) = z ↔ z - (A:Orth) z ∈ L b := by
  rw [Count.fixes_iff]
  constructor
  · rintro ⟨g,m,v,h⟩
    rw [← v,(Count.fix_iff _ _).mp h]
    exact ((base_iff f).mp m).2
  · intro l
    have d : (A:Orth) ∈ C n := by rw [← base_point f]; exact A.2
    refine ⟨mirrorLift A (z - (A:Orth) z),(base_iff f).mpr ?_,lin_mirror _ _,?_⟩
    · rw [lin_mirror,mirror_zero]
      exact ⟨d,l⟩
    · rw [mirror_apply,sub_add_cancel]

lemma at_top (e : Admissible b n σ x) :
    Count.order (half (Full b n σ x)) z = n ↔ Peak b n z := by
  have : Finite (pointGroup (Base b n)) := pointGroup_finite (base_crystal e.fits)
  have sizeP : Nat.card (pointGroup (Base b n)) = n := by
    rw [base_point e.fits,size e.fits.pos.ne']
  rw [half_full e,← Count.card_stab]
  conv_lhs => rhs; rw [← sizeP]
  rw [Subgroup.card_eq_iff_eq_top,eq_top_iff]
  constructor
  · intro h
    let A : pointGroup (Base b n) := ⟨R n,_,rot_base b n,lin_ρ _⟩
    exact (fixed_iff e.fits A).mp (h (Subgroup.mem_top A))
  · intro h A _
    have m : (A:Orth) ∈ C n := by rw [← base_point e.fits]; exact A.2
    exact (fixed_iff e.fits A).mpr (peak e.fits m h)

lemma is_centre (e : Admissible b n σ x) (q : 1 < n) (w : Peak b n z) :
    Centre (Full b n σ x) z := by
  unfold Centre
  rw [half_full e]
  refine ⟨mirrorLift (R n) (z-R n z),(base_iff e.fits).mpr ?_,?_,?_⟩
  · rw [lin_mirror,mirror_zero]; exact ⟨Subgroup.mem_zpowers _,w⟩
  · intro d
    apply R_ne q
    rw [← lin_mirror (R n) (z-R n z),d,map_one]
  · rw [mirror_apply,sub_add_cancel]

lemma translates (f : Fits b n) (w : Peak b n z) :
    (∃ g ∈ Base b n, g z = y) ↔ Cong b y z := by
  constructor
  · rintro ⟨g,m,rfl⟩
    obtain ⟨a,t⟩ := (base_iff f).mp m
    rw [Cong,apply_eq g z,add_comm,add_sub_assoc]
    exact add_mem t (Cong.symm (peak f a w))
  · intro v
    exact ⟨_,tr_base v n,by rw [tr_apply,sub_add_cancel]⟩

lemma reversed (e : Admissible b n σ x) :
    Reverses (Full b n σ x) (mirrorLift σ x) :=
  ⟨rev_mem _ _ _ _,by rw [lin_mirror]; exact e.neg⟩

lemma on_peak (e : Admissible b n σ x) (w : Peak b n z) :
    On (Full b n σ x) z ↔ Cong b (x+σ z) z := by
  rw [on_test (reversed e),half_full e,translates e.fits w,mirror_apply]

lemma same_place (e : Admissible b n σ x) (w : Peak b n z) (m : On (Full b n σ x) z) :
    fold (Full b n σ x) z = fold (Full b n σ x) y ↔ Cong b y z := by
  rw [fold_eq,← translates e.fits w,← half_full e]
  constructor
  · rintro ⟨g,p,rfl⟩
    rcases sgn_cases g with a|a
    · exact ⟨g,mem_half.mpr ⟨p,a⟩,rfl⟩
    · obtain ⟨t,u,s,f⟩ := m
      exact ⟨_,product ⟨p,a⟩ ⟨u,s⟩,by rw [Count.mul_app',f]⟩
  · rintro ⟨g,p,h⟩; exact ⟨_,p.1,h⟩

lemma corner (e : Admissible b n σ x) (q : 1 < n) (w : Peak b n z)
    (m : On (Full b n σ x) z) : fold (Full b n σ x) z ∈ Classes (Full b n σ x) n True :=
  ⟨z,is_centre e q w,(at_top e).mpr w,iff_true_intro m,rfl⟩

end Arche.Lessons.Astra.GrpCrystalPatterns1.Peaks
