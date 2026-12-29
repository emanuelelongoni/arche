import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Centres
import Arche.Lessons.Astra.GrpCrystalPatterns1.Folding

/-! Reading the p4g counts and transporting a frame around the generating glide loop. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Loop
open Set
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open scoped ComplexConjugate
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Shared
open Marks Catalogue

variable {Γ : Group2}

/-- Just the three observations made in the question suffice. -/
def Observed (Γ : Group2) : Prop :=
  (Classes Γ 4 False).ncard = 1 ∧ (Classes Γ 2 True).ncard = 1 ∧ Nat.card (Border Γ) = 1

lemma read_marks : Observed Γ ↔
    (marks Γ).free 4 = 1 ∧ (marks Γ).corners 2 = 1 ∧ (marks Γ).borders = 1 := Iff.rfl

set_option maxHeartbeats 600000 in
lemma identify (k : Kind) : Observed k.group ↔ k = .mixed .p4g := by
  rw [read_marks,Table.compute]
  cases k with
  | pos t => cases t <;> decide
  | mixed r => cases r <;> decide
  | _ => decide

theorem unique (h : Net Γ) : Observed Γ ↔ Iso Γ Row.p4g.group := by
  constructor
  · intro w
    obtain ⟨k,i⟩ := Catalogue.classify h.crystal
    rw [read_marks,(Transfer.invariant h.crystal (crystal k) i).1,← read_marks,identify] at w
    subst k; exact i
  · intro i
    rw [read_marks,(Transfer.invariant h.crystal (Rows.row_crystal .p4g) i).1,← read_marks]
    exact (identify (.mixed .p4g)).mpr rfl

theorem exactly :
    (∀ n, (Classes Row.p4g.group n True).ncard = if n = 2 then 1 else 0) ∧
    (∀ n, (Classes Row.p4g.group n False).ncard = if n = 4 then 1 else 0) ∧
    Nat.card (Border Row.p4g.group) = 1 := by
  have t := Table.compute (.mixed .p4g)
  refine ⟨fun n => ?_,fun n => ?_,Table.borders .p4g⟩
  · change (marks (Kind.mixed .p4g).group).corners n = _
    rw [t]; change [2].count n = _
    by_cases h : n = 2
    · subst n; decide
    · rw [ite_eq_right h,List.count_eq_zero_of_not_mem (by simpa using h)]
  · change (marks (Kind.mixed .p4g).group).free n = _
    rw [t]; change [4].count n = _
    by_cases h : n = 4
    · subst n; decide
    · rw [ite_eq_right h,List.count_eq_zero_of_not_mem (by simpa using h)]

def glide := mirrorLift κ (1/2)

lemma belongs : glide ∈ pg := Subgroup.subset_closure (by simp [glide,mirrorLift,κ])

lemma cover : IsCoveringMap (fold pg) :=
  Arche.Lessons.Coverings.FreeQuotient.covering (Fundamental.covering true)

/-- A path joining a point to its glide image projects to a loop. -/
def loop {z : ℂ} (p : Path z (glide z)) : Path (fold pg z) (fold pg z) where
  toFun t := fold pg (p t)
  continuous_toFun := (fold_quot _).continuous.comp p.continuous
  source' := by rw [p.source]
  target' := by rw [p.target]; exact (fold_eq.mpr ⟨_,belongs,rfl⟩).symm

lemma free {g h : Motion} (mg : g ∈ pg) (mh : h ∈ pg) {z : ℂ} (e : g z = h z) :
    g = h := by
  by_contra bad
  have m := Papers.moves (t := true) (mul_mem (inv_mem mh) mg)
    (fun q => bad (inv_mul_eq_one.mp q).symm) z
  rw [Count.mul_app',e,Count.inv_app,dist_self] at m
  norm_num at m

/-- Orientation transport in the quotient of a plane by a free action:
compare the frames in a starting and an ending sheet via the unique
element relating the endpoints. This sign is independent of the sheet. -/
theorem reversed {z : ℂ} (p : Path z (glide z)) (l : unitInterval → ℂ) (cl : Continuous l)
    (proj : ∀ t, fold pg (l t) = loop p t) :
    (∃! g : Motion, g ∈ pg ∧ g (l 0) = l 1) ∧
    ∀ g ∈ pg, g (l 0) = l 1 → dt (lin g) = -1 ∧
      ∀ u v : ℂ, D (lin g u) (lin g v) = - D u v := by
  have P (t) : fold pg (l t) = fold pg (p t) := proj t
  obtain ⟨h,mh,e⟩ := fold_eq.mp (P 0).symm
  have eq : h ∘ p = l := by
    refine cover.eq_of_comp_eq (h.continuous.comp p.continuous) cl (funext fun t => ?_) 0 e
    exact (fold_eq.mpr ⟨_,mh,rfl⟩).symm.trans (P t).symm
  let g := h*glide*h⁻¹
  have mg : g ∈ pg := mul_mem (mul_mem mh belongs) (inv_mem mh)
  have f : g (l 0) = l 1 := by
    rw [← eq,Function.comp_apply,Function.comp_apply,p.source,p.target]
    unfold g
    rw [Count.mul_app',Count.inv_app,Count.mul_app']
  have same (w : Motion) (m : w ∈ pg) (d : w (l 0) = l 1) : w = g := free m mg (d.trans f.symm)
  refine ⟨⟨g,⟨mg,f⟩,fun w u => same w u.1 u.2⟩,fun w m d => ?_⟩
  have lq : lin g = κ := by
    unfold g glide
    rw [map_mul,map_mul,map_inv,lin_mirror]
    rcases lin_cases facts_pg.2.1 mh with a|a
    · simp [a]
    · rw [show lin h = κ from a,mul_assoc,mul_inv_cancel,mul_one]
  rw [same w m d,lq]
  refine ⟨κ_sign,fun u v => ?_⟩
  simp [D]; ring

theorem certificate :
    (∀ k : Kind, Observed k.group ↔ k = .mixed .p4g) ∧
    (∀ Γ, Net Γ → (Observed Γ ↔ Iso Γ Row.p4g.group)) ∧
    ((∀ n, (Classes Row.p4g.group n True).ncard = if n = 2 then 1 else 0) ∧
     (∀ n, (Classes Row.p4g.group n False).ncard = if n = 4 then 1 else 0) ∧
      Nat.card (Border Row.p4g.group) = 1) ∧
    (∀ z, Count.order (half Row.p4m.group) z = 4 → On Row.p4m.group z) ∧
    IsCoveringMap (fold pg) ∧ pg = Subgroup.closure {tr Complex.I,glide} ∧
    (∀ z, ∃ p : Path z (glide z), ∀ t, fold pg (p t) = loop p t) ∧
    ∀ z (p : Path z (glide z)) (l : unitInterval → ℂ), Continuous l →
      (∀ t, fold pg (l t) = loop p t) →
      (∃! g : Motion, g ∈ pg ∧ g (l 0) = l 1) ∧
      ∀ g ∈ pg, g (l 0) = l 1 → dt (lin g) = -1 ∧
        ∀ u v : ℂ, D (lin g u) (lin g v) = - D u v :=
  ⟨identify,fun _ => unique,exactly,Centres.p4m_on,cover,rfl,
    fun _ => ⟨Path.segment _ _,fun _ => rfl⟩,fun _ => reversed⟩

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Loop
