import Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Features
import Arche.Lessons.Astra.GrpCrystalPatterns1.Lattices

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Stretch
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Shared
open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations
open scoped ComplexConjugate Classical
open Complex (I I_mul_I I_ne_zero)
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Features
open Arche.Lessons.Astra.GrpCrystalPatterns1


def stretch (z : ℂ) : ℂ := ⟨2*z.re,z.im⟩
def changedTurn (z : ℂ) : ℂ := ⟨-2*z.im,z.re/2⟩

lemma onto : Surjective stretch := by
  intro z
  exact ⟨⟨z.re/2,z.im⟩,by apply Complex.ext <;> simp [stretch]; ring⟩

lemma stretch_add (z v : ℂ) : stretch (z+v) = stretch z + stretch v := by
  apply Complex.ext <;> simp [stretch]; ring

lemma stretch_neg (z : ℂ) : stretch (-z) = -stretch z := by
  apply Complex.ext <;> simp [stretch]

lemma turn (z : ℂ) : ρ 4 z = I*z := by
  change R 4 z = _
  rw [Shared.R_apply,Lattices.fourth]

lemma halfTurn (z : ℂ) : ρ 2 z = -z := R_two _

lemma turns : ρ 4 ^ 2 = ρ 2 := by
  ext1 z
  rw [pow_two,AffineIsometryEquiv.coe_mul,comp_apply,turn,turn,← mul_assoc,I_mul_I,neg_one_mul,halfTurn]

lemma conjugate (z : ℂ) : changedTurn (stretch z) = stretch (ρ 4 z) := by
  apply Complex.ext <;> simp [turn,changedTurn,stretch]

theorem lengths : ‖changedTurn 1‖ ≠ ‖(1:ℂ)‖ ∧
    changedTurn ⟨2,1⟩ = ⟨-2,1⟩ ∧ ‖changedTurn ⟨2,1⟩‖ = ‖(⟨2,1⟩:ℂ)‖ := by
  have e : changedTurn ⟨2,1⟩ = ⟨-2,1⟩ := by apply Complex.ext <;> norm_num [changedTurn]
  have i : changedTurn 1 = I/2 := by apply Complex.ext <;> norm_num [changedTurn]
  refine ⟨by rw [i]; norm_num,e,?_⟩
  rw [e,Complex.norm_def,Complex.norm_def]
  norm_num [Complex.normSq_apply]

variable {Γ Δ : Group2}

lemma vertical (h : (lattice Δ : Set ℂ) = net 2 1) {A : Orth} (m : A ∈ pointGroup Δ) :
    A I = I ∨ A I = -I := by
  apply onlyVertical (a := 2) (by norm_num)
  have he : A I ∈ lattice Δ := pointGroup_maps m (show I ∈ (lattice Δ : Set ℂ) by
    rw [h]; exact mem_I _)
  have hi := unitI (a := 2) (by norm_num)
  refine ⟨by rw [← h]; exact he,?_,?_⟩
  · intro e; exact I_ne_zero (A.injective (e.trans (map_zero A).symm))
  · rw [A.norm_map]; exact hi.2.2

lemma linearSq (h : (lattice Δ : Set ℂ) = net 2 1) {A : Orth} (m : A ∈ pointGroup Δ) :
    A ^ 2 = 1 := by
  have v : A (A I) = I := by
    rcases vertical h m with e|e
    · rw [e,e]
    · rw [e,map_neg,e,neg_neg]
  rcases rot_or_refl A with ⟨-,a,rfl⟩|⟨d,-⟩
  · rw [rotation_apply,rotation_apply,← mul_assoc] at v
    have e := mul_right_cancel₀ I_ne_zero (v.trans (one_mul I).symm)
    ext1 z
    rw [pow_two,mul_app,rotation_apply,rotation_apply,← mul_assoc,e,one_mul]
    rfl
  · rw [pow_two,refl_sq d]

lemma noQuarter (h : (lattice Δ : Set ℂ) = net 2 1) : ¬quarter Δ := by
  rintro ⟨g,-,q⟩
  have m : lin (g:Motion) ∈ pointGroup Δ := ⟨_,g.2,rfl⟩
  have e := (quarter_linear _).mp q I
  rw [← mul_app,← pow_two,linearSq h m] at e
  have u := congrArg Complex.im (show I = -I from e)
  norm_num at u

lemma noFour (h : (lattice Δ : Set ℂ) = net 2 1) (g : Δ) (e : g^4 = 1) : g^2 = 1 := by
  have m : lin (g:Motion) ∈ pointGroup Δ := ⟨_,g.2,rfl⟩
  have l : lin ((g^2:Δ):Motion) = 1 := by rw [Subgroup.coe_pow,map_pow,linearSq h m]
  have sq : ((g^2:Δ):Motion) * ((g^2:Δ):Motion) = 1 := by
    rw [← Subgroup.coe_mul,← pow_two,← pow_mul,e,Subgroup.coe_one]
  have z := congrArg (fun a : Motion => a 0) sq
  change (((g^2:Δ):Motion) * ((g^2:Δ):Motion)) 0 = 0 at z
  rw [mul_zero',l] at z
  have w : ((g^2:Δ):Motion) 0 + ((g^2:Δ):Motion) 0 = 0 := z
  apply Subtype.ext
  exact motion_ext (by rw [l,Subgroup.coe_one,map_one]) (show ((g^2:Δ):Motion) 0 = 0 by linear_combination w/2)

lemma notIso (q : ρ 4 ∈ Γ) (h : (lattice Δ : Set ℂ) = net 2 1) : ¬Iso Γ Δ := by
  rintro ⟨φ⟩
  let g : Γ := ⟨ρ 4,q⟩
  have four : g ^ 4 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow,Subgroup.coe_one]
    change ρ 4 ^ (2*2) = 1
    rw [pow_mul,turns,pow_two]
    ext1 z
    rw [AffineIsometryEquiv.coe_mul,comp_apply,halfTurn,halfTurn,neg_neg]
    rfl
  have t : g^2 = 1 := φ.injective (by
    rw [map_pow,map_one]
    exact noFour h _ (by rw [← map_pow,four,map_one]))
  have p := congrArg (fun a : Motion => a 1) (congrArg Subtype.val t)
  simp only [Subgroup.coe_pow,Subgroup.coe_one] at p
  change (ρ 4 ^ 2) 1 = 1 at p
  rw [turns,halfTurn] at p
  norm_num at p
/-- A pattern may use an arbitrary set of colours, including just two for a subset. -/
def full {α : Type*} (P : ℂ → α) (Γ : Group2) : Prop :=
  ∀ g : Motion, g ∈ Γ ↔ ∀ z, P (g z) = P z

variable {α : Type*} {P Q : ℂ → α}

lemma translations (a : full P Γ) (b : full Q Δ) (s : ∀ z, Q (stretch z) = P z)
    (u : (lattice Γ : Set ℂ) = net 1 1) : (lattice Δ : Set ℂ) = net 2 1 := by
  ext y
  obtain ⟨v,rfl⟩ := onto y
  have shift : stretch v ∈ lattice Δ ↔ v ∈ lattice Γ := by
    rw [mem_lattice,mem_lattice,a,b]
    constructor
    · intro h z
      rw [tr_apply,← s,stretch_add,← tr_apply,h,s]
    · intro h x
      obtain ⟨z,rfl⟩ := onto x
      rw [tr_apply,← stretch_add,s,s,← tr_apply,h]
  rw [SetLike.mem_coe,shift,← SetLike.mem_coe,u]
  constructor
  · rintro ⟨i,j,rfl⟩
    exact ⟨i,j,by apply Complex.ext <;> simp [stretch]; ring⟩
  · rintro ⟨i,j,e⟩
    have r : 2 * v.re = i * (2:ℝ) := congrArg Complex.re e
    have t : v.im = j * (1:ℝ) := congrArg Complex.im e
    exact ⟨i,j,Complex.ext (by dsimp; linarith) t⟩

lemma kept (a : full P Γ) (b : full Q Δ) (s : ∀ z, Q (stretch z) = P z)
    (q : ρ 4 ∈ Γ) : ρ 2 ∈ Δ := by
  have m : ρ 2 ∈ Γ := turns ▸ Γ.pow_mem q 2
  rw [b]
  intro y
  obtain ⟨x,rfl⟩ := onto y
  rw [halfTurn,← stretch_neg,s,s,← halfTurn,(a _).mp m]

theorem corrected (a : full P Γ) (b : full Q Δ) (s : ∀ z, Q (stretch z) = P z)
    (u : (lattice Γ : Set ℂ) = net 1 1) (q : ρ 4 ∈ Γ) :
    ρ 2 ∈ Δ ∧ lin (ρ 2) ≠ 1 ∧ ¬ Iso Γ Δ ∧ ¬ quarter Δ ∧
    (lattice Δ : Set ℂ) = net 2 1 ∧
    (∀ z, shortest (lattice Δ) z ↔ z = I ∨ z = -I) ∧
    (∀ z, changedTurn (stretch z) = stretch (ρ 4 z)) ∧ ‖changedTurn 1‖ ≠ ‖(1:ℂ)‖ := by
  have h := translations a b s u
  refine ⟨kept a b s q,?_,notIso q h,noQuarter h,h,?_,conjugate,lengths.1⟩
  · intro l
    have e : lin (ρ 2) 1 = 1 := by rw [l]; rfl
    rw [lin_ρ,R_two] at e
    norm_num at e
  · intro z
    refine ⟨fun w => onlyVertical (a := 2) (by norm_num) (h ▸ w),?_⟩
    have w := unitI (a := 2) (by norm_num)
    rintro (rfl|rfl)
    · rw [h]; exact w
    · refine ⟨neg_mem (show I ∈ (lattice Δ : Set ℂ) by rw [h]; exact w.1),neg_ne_zero.mpr I_ne_zero,?_⟩
      rw [h,norm_neg]
      exact w.2.2

end
end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints2.Stretch
