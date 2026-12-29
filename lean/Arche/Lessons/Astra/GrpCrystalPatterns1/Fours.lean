import Arche.Lessons.Astra.GrpCrystalPatterns1.Rows
import Arche.Lessons.Astra.GrpCrystalPatterns1.Residues

noncomputable section
namespace Arche.Lessons.Astra.GrpCrystalPatterns1.Fours
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared

open Point Rows Lattices Negative Residues Arche.Lessons.Astra.GrpCrystalPatterns1.Positive Arche.Lessons.Astra.GrpCrystalPatterns1.Linear

/-- In p4m the zero-offset lifts form the copy of the point group at the origin. -/
lemma pure (g : Row.p4m.group) :
    ∃ h : Row.p4m.group, lin (h:Motion) = lin (g:Motion) ∧ (h:Motion) 0 = 0 := by
  refine ⟨⟨mot (lin (g:Motion)),?_⟩,lin_mot _,mot_zero _⟩
  apply (full_iff (kappa_zero .four)).mpr
  rw [lin_mot,mot_zero]
  rcases (full_iff (kappa_zero .four)).mp g.2 with m|m
  · exact Or.inl ⟨m.1,zero_mem _⟩
  · exact Or.inr ⟨m.1,Cong.refl _ _⟩

lemma at_zero {φ : Row.p4m.group ≃* Row.p4g.group} (E : Extension φ)
    {A : Orth} (m : A ∈ pointGroup Row.p4g.group) :
    ∃ g : Row.p4m.group, (g:Motion) 0 = 0 ∧ lin (φ g : Motion) = A := by
  obtain ⟨g,rfl⟩ := back φ m
  obtain ⟨h,p,s⟩ := pure g
  exact ⟨h,s,(same_iff E h g).mpr p⟩

lemma conjugacy {φ : Row.p4m.group ≃* Row.p4g.group} (E : Extension φ)
    {r t : Row.p4m.group} (hr : (r:Motion) 0 = 0) (ht : (t:Motion) 0 = 0)
    (a : lin (φ r:Motion) = R 4) (b : lin (φ t:Motion) = κ) :
    (φ t:Motion) * (φ r:Motion) = (φ r:Motion)⁻¹ * (φ t:Motion) := by
  have e : lin (φ (t*r):Motion) = lin (φ (r⁻¹*t):Motion) := by
    rw [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
      map_mul,map_mul,map_inv,a,b]
    have w := conjugate κ_sign (R_sign 4)
    exact mul_inv_eq_iff_eq_mul.mp w
  have d : t*r = r⁻¹*t := by
    apply Subtype.ext
    apply Count.stab_inj (p := 0) _ _ ((same_iff E _ _).mp e)
    · rw [Subgroup.coe_mul,Count.mul_app',hr,ht]
    · rw [Subgroup.coe_mul,Subgroup.coe_inv,Count.mul_app',ht,inv_zero',hr,map_zero,neg_zero]
  have k := congrArg (fun g => (φ g:Motion)) d
  rwa [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv] at k

lemma kappa_peak {s : ℂ} (h : Peak .square 4 s) : s - κ s ∈ L .square := by
  rcases four h with v|v
  · have m : s ∈ L .square := by simpa [Cong] using v
    exact sub_mem m (kappa_mem _ s m)
  · have t := sub_mem (show s-c ∈ L .square from v) (kappa_mem _ (s-c) v)
    rw [map_sub,κ_c] at t
    rw [show s-κ s = (s-c-(κ s-d))+Complex.I by rw [← minus]; abel]
    exact add_mem t sqI

lemma impossible {r t : Motion} (mr : r ∈ Row.p4g.group) (mt : t ∈ Row.p4g.group)
    (a : lin r = R 4) (b : lin t = κ) (e : t*r = r⁻¹*t) : False := by
  obtain ⟨s,h,u⟩ := Count.step1 (γ := r) (by rw [a,R_sign])
    (by rw [a]; exact R_ne (by decide))
  have p : Peak .square 4 s := by
    have d : r ∈ half Row.p4g.group := ⟨mr,by change dt (lin r) = 1; rw [a,R_sign]⟩
    rw [Row.group,half_full (data .p4g)] at d
    unfold Peak
    rw [← a,(Count.fix_iff r s).mp h]
    exact ((base_iff .four).mp d).2
  have tfix : t s = s := by
    apply u
    have z := congrArg (fun g : Motion => g s) e
    rw [Count.mul_app',Count.mul_app',h] at z
    apply (r⁻¹).injective
    rw [Count.inv_app,← z]
  have v := (rev_class p4g_data mt (by rw [b,κ_sign])).2
  have w := (Count.fix_iff t s).mp tfix
  rw [b] at w
  apply c_not_sq
  rw [show c = (s-κ s) - (t 0 - c) by rw [w]; abel]
  exact sub_mem (kappa_peak p) v

theorem sep : ¬Iso Row.p4m.group Row.p4g.group := by
  rintro ⟨φ⟩
  obtain ⟨E⟩ := extension (row_crystal .p4m) (row_crystal .p4g) φ
  obtain ⟨r,hr,a⟩ := at_zero E (rot_point .square 4 κ c)
  obtain ⟨t,ht,b⟩ := at_zero E (rev_point .square 4 κ c)
  exact impossible (φ r).2 (φ t).2 a b (conjugacy E hr ht a b)

end Arche.Lessons.Astra.GrpCrystalPatterns1.Fours
