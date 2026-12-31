import Arche.Lessons.Astra.GrpCrystalPatterns1.Folding
import Arche.Lessons.Astra.GrpCrystalPatterns1.Models
import Arche.Lessons.Astra.GrpCrystalPatterns1.Corners

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Splits

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Catalogue Lattices Rows
open Point Negative Positive Corners Residues
open Arche.Lessons.Next.N11Centres TurningHalf
open scoped ComplexConjugate

def HasFullLift (Γ : Group2) : Prop :=
  ∃ z, ∀ A ∈ pointGroup Γ, ∃ g ∈ Γ, lin g = A ∧ g z = z

def splitKind : Kind → Bool
  | .pg | .mixed .pmg | .mixed .pgg | .mixed .p4g => false
  | _ => true

private theorem lifted_base {b : Grid} {n : ℕ} (f : Fits b n) : HasFullLift (Base b n) := by
  refine ⟨0, fun A h => ⟨mirrorLift A 0, (base_iff f).mpr ?_, lin_mirror _ _, mirror_zero _ _⟩⟩
  rw [lin_mirror, mirror_zero]
  exact ⟨base_point f ▸ h, zero_mem _⟩

private theorem lifted_full {b : Grid} {n : ℕ} {σ : Orth}
    (e : Admissible b n σ 0) : HasFullLift (Full b n σ 0) := by
  refine ⟨0, fun A h => ⟨mirrorLift A 0, (full_iff e).mpr ?_, lin_mirror _ _, mirror_zero _ _⟩⟩
  rw [lin_mirror, mirror_zero]
  rcases two_halves (rev_point b n σ 0) e.neg (full_point e).1 h with p | ⟨B,hB,rfl⟩
  · exact Or.inl ⟨p, zero_mem _⟩
  · right
    rw [mul_assoc, refl_sq e.neg, mul_one]
    exact ⟨hB, Cong.refl _ _⟩

private theorem needs_corner {b : Grid} {n : ℕ} {σ : Orth} {x : ℂ}
    (e : Admissible b n σ x) (h : HasFullLift (Full b n σ x)) :
    ∃ z, Peak b n z ∧ Marks.On (Full b n σ x) z := by
  obtain ⟨z, h⟩ := h
  obtain ⟨r, hr, hR, hz⟩ := h (R n) (rot_point b n σ x)
  obtain ⟨g, hg, hσ, hgz⟩ := h σ (rev_point b n σ x)
  refine ⟨z, ?_, g, hg, hσ ▸ e.neg, hgz⟩
  have hc : r 0 = z - R n z := by
    rw [apply_eq r z, hR] at hz
    linear_combination hz
  rcases (full_iff e).mp hr with hm | hm
  · change z - R n z ∈ L b
    rw [← hc]
    exact hm.2
  · have hs := pos_sign e.fits.pos hm.1
    rw [dt_mul, hR, R_sign, e.neg, one_mul] at hs
    norm_num at hs

private theorem no_square_lift {n : ℕ} {x : ℂ} (e : Admissible .square n κ x)
    (hx : x ∉ L .square) (hc : ∀ z, Peak .square n z → Cong .square (κ z) z) :
    ¬ HasFullLift (Full .square n κ x) := by
  intro h
  obtain ⟨z, hp, hm⟩ := needs_corner e h
  have h1 := (Peaks.on_peak e hp).mp hm
  have h2 := hc z hp
  change x + κ z - z ∈ L .square at h1
  change κ z - z ∈ L .square at h2
  rw [add_sub_assoc] at h1
  exact hx ((add_mem_cancel_right h2).mp h1)

private theorem pg_excluded : ¬ HasFullLift pg := by
  rw [Models.pg_eq]
  intro h
  obtain ⟨z, _, hm⟩ := needs_corner Models.glide h
  have hp := (Peaks.on_peak Models.glide (by simp [Peak])).mp hm
  obtain ⟨⟨a,b⟩, ha⟩ := mem_L.mp hp
  have hr := congrArg Complex.re ha
  change (lc (P .square) (Q .square) (a,b)).re = ((1/2 : ℂ) + κ z - z).re at hr
  simp [lc_re, P, Q, κ_apply] at hr
  have he : (2 : ℝ) * (a : ℝ) = 1 := by linarith
  have hi : (2 : ℤ) * a = 1 := by exact_mod_cast he
  omega

theorem models : ∀ k : Kind, HasFullLift k.group ↔ splitKind k = true := by
  intro k
  cases k with
  | pos r => exact ⟨fun _ => rfl, fun _ => lifted_base (fits r)⟩
  | pm =>
    change HasFullLift pm ↔ true = true
    rw [Models.pm_eq]
    exact ⟨fun _ => rfl, fun _ =>
      lifted_full ⟨.plain .square, κ_sign, kappa_mem _, peak_zero _ _, by simp⟩⟩
  | pg => simpa [Kind.group, splitKind] using pg_excluded
  | cm =>
    change HasFullLift cm ↔ true = true
    rw [Models.cm_eq]
    exact ⟨fun _ => rfl, fun _ =>
      lifted_full ⟨.plain .centred, κ_sign, kappa_mem _, peak_zero _ _, by simp⟩⟩
  | mixed r =>
    cases r with
    | pmg =>
      change HasFullLift (Full .square 2 κ (1/2)) ↔ false = true
      have hn := no_square_lift (show Admissible .square 2 κ (1/2) from data .pmg)
        half_not_sq (fun _ => sq_fixed)
      exact ⟨fun h => False.elim (hn h), fun h => Bool.noConfusion h⟩
    | pgg =>
      change HasFullLift (Full .square 2 κ c) ↔ false = true
      have hn := no_square_lift (show Admissible .square 2 κ c from data .pgg)
        c_not_sq (fun _ => sq_fixed)
      exact ⟨fun h => False.elim (hn h), fun h => Bool.noConfusion h⟩
    | p4g =>
      change HasFullLift (Full .square 4 κ c) ↔ false = true
      have hn := no_square_lift (show Admissible .square 4 κ c from data .p4g)
        c_not_sq (fun _ => fourth_fixed)
      exact ⟨fun h => False.elim (hn h), fun h => Bool.noConfusion h⟩
    | pmm => exact ⟨fun _ => rfl, fun _ => lifted_full (data .pmm)⟩
    | cmm => exact ⟨fun _ => rfl, fun _ => lifted_full (data .cmm)⟩
    | p3m1 => exact ⟨fun _ => rfl, fun _ => lifted_full (data .p3m1)⟩
    | p31m => exact ⟨fun _ => rfl, fun _ => lifted_full (data .p31m)⟩
    | p4m => exact ⟨fun _ => rfl, fun _ => lifted_full (data .p4m)⟩
    | p6m => exact ⟨fun _ => rfl, fun _ => lifted_full (data .p6m)⟩

theorem invariant {Γ Δ : Group2} (h : IsCrystallographic Γ) (k : IsCrystallographic Δ)
    (i : Iso Γ Δ) : HasFullLift Γ ↔ HasFullLift Δ := by
  have move {Γ Δ : Group2} (h : IsCrystallographic Γ) (k : IsCrystallographic Δ)
      (i : Iso Γ Δ) (hl : HasFullLift Γ) : HasFullLift Δ := by
    obtain ⟨T⟩ := Affine.transport h k i
    obtain ⟨E⟩ := Linear.extension h k T.φ
    obtain ⟨z, hz⟩ := hl
    refine ⟨T.f z, fun B hB => ?_⟩
    obtain ⟨u, hu⟩ := back T.φ hB
    obtain ⟨g, hg, he, hf⟩ := hz (lin (u : Motion)) ⟨u, u.property, rfl⟩
    let a : Γ := ⟨g,hg⟩
    refine ⟨T.φ a, (T.φ a).property, ((same_iff E a u).mpr he).trans hu, ?_⟩
    exact (T.equivariant a z).symm.trans (congrArg T.f hf)
  exact ⟨move h k i, move k h (iso_symm i)⟩

theorem distinct {s t : Kind} (hs : splitKind s = true) (ht : splitKind t = true)
    (i : Iso s.group t.group) : s = t := by
  have he := (Transfer.invariant (crystal s) (crystal t) i).1
  rw [Table.compute, Table.compute] at he
  rcases Table.compare_rows s t (congrArg Table.sample he) with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  · contradiction
  · contradiction

theorem count :
    Fintype.card {k : Kind // splitKind k = true} = 13 ∧
    ∀ Γ : Group2, IsCrystallographic Γ → (HasFullLift Γ ↔
      ∃ k : Kind, splitKind k = true ∧ Iso Γ k.group) := by
  refine ⟨by decide, fun Γ h => ?_⟩
  constructor
  · intro j
    obtain ⟨k, i⟩ := Catalogue.classify h
    exact ⟨k, (models k).mp ((invariant h (crystal k) i).mp j), i⟩
  · rintro ⟨k, hk, i⟩
    exact (invariant h (crystal k) i).mpr ((models k).mpr hk)

end Arche.Lessons.Astra.GrpCrystalPatterns4.Splits
