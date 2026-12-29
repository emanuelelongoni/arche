import Arche.Lessons.Astra.GrpCrystalPatterns4.Patterns

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Conjugacy

open Arche.Lessons.Crystals Bieberbach PlaneGroups
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared
open Arche.Lessons.Astra.GrpCrystalPatterns4 Matrices Frames Patterns

def Conjugate (G H : Subgroup GLZ) : Prop :=
  ∃ U : GLZ, ∀ g : GLZ, U * g * U⁻¹ ∈ H ↔ g ∈ G

theorem conjugate_refl (G : Subgroup GLZ) : Conjugate G G := ⟨1, by simp⟩

theorem conjugate_symm {G H : Subgroup GLZ} (h : Conjugate G H) : Conjugate H G := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u⁻¹, fun g => ?_⟩
  have he := (hu (u⁻¹ * g * (u⁻¹)⁻¹)).symm
  simpa [mul_assoc] using he

theorem conjugate_trans {F G H : Subgroup GLZ}
    (h : Conjugate F G) (k : Conjugate G H) : Conjugate F H := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  refine ⟨v*u, fun g => ?_⟩
  simpa [mul_assoc] using (hv (u*g*u⁻¹)).trans (hu g)

private theorem crystallographic_membership {Γ : Group2} {c : ℂ}
    (hc : ∀ A ∈ pointGroup Γ, ∃ g ∈ Γ, lin g = A ∧ g c = c) (g : Motion) :
    g ∈ Γ ↔ lin g ∈ pointGroup Γ ∧ g c - c ∈ lattice Γ := by
  have same {a b : Motion} (h : lin a = lin b) (k : a c = b c) : a = b := by
    apply motion_ext h
    rw [apply_eq a c, apply_eq b c, h] at k
    exact add_left_cancel k
  have factor (a : Motion) (hl : lin a = lin g) (hf : a c = c) :
      tr (g c - c) * a = g := by
    apply same
    · simp [hl]
    · change tr (g c - c) (a c) = g c
      rw [hf, tr_apply, sub_add_cancel]
  constructor
  · intro hm
    have hp : lin g ∈ pointGroup Γ := ⟨g,hm,rfl⟩
    obtain ⟨a,ha,hl,hf⟩ := hc _ hp
    refine ⟨hp, mem_lattice.mpr ?_⟩
    have he := congrArg (fun x : Motion => x * a⁻¹) (factor a hl hf)
    rw [mul_inv_cancel_right] at he
    rw [he]
    exact mul_mem hm (inv_mem ha)
  · rintro ⟨hp,hm⟩
    obtain ⟨a,ha,hl,hf⟩ := hc _ hp
    exact factor a hl hf ▸ mul_mem (mem_lattice.mp hm) ha

private def coord (F : ℂ ≃ₗ[ℝ] ℂ) (c d : ℂ) : ℂ ≃ ℂ :=
  ((Equiv.addRight (-c)).trans F.toEquiv).trans (Equiv.addRight d)

private theorem match_coord {Γ Δ : Group2} {c d : ℂ} {F : ℂ ≃ₗ[ℝ] ℂ}
    (hc : ∀ A ∈ pointGroup Γ, ∃ g ∈ Γ, lin g = A ∧ g c = c)
    (hd : ∀ A ∈ pointGroup Δ, ∃ g ∈ Δ, lin g = A ∧ g d = d)
    (hl : ∀ z ∈ lattice Γ, F z ∈ lattice Δ)
    (hp : ∀ A ∈ pointGroup Γ, ∃ B ∈ pointGroup Δ, ∀ z, B (F z) = F (A z)) :
    Γ ≤ Chart.matching (coord F c d) Δ := by
  intro g hg
  obtain ⟨B,hB,hBF⟩ := hp (lin g) ⟨g,hg,rfl⟩
  obtain ⟨t,ht,htB,htd⟩ := hd B hB
  have hlat := ((crystallographic_membership hc g).mp hg).2
  let a := tr (F (g c - c)) * t
  refine ⟨a, mul_mem (mem_lattice.mp (hl _ hlat)) ht, ?_⟩
  intro z
  change a (F (z + -c) + d) = F (g z + -c) + d
  have ht' : ∀ w, t (w + d) = B w + d := by
    intro w
    rw [apply_eq t (w+d), map_add, add_assoc, ← apply_eq t d, htd, htB]
  rw [show a (F (z + -c) + d) = tr (F (g c-c)) (t (F (z + -c) + d)) from rfl,
    ht', tr_apply, hBF, ← add_assoc, ← map_add]
  congr 2
  rw [map_add, map_neg, apply_eq g c, apply_eq g z]
  abel

private theorem action_conj (u g : GLZ) (v : V) :
    realAction (u*g*u⁻¹) (realAction u v) = realAction u (realAction g v) := by
  rw [map_mul, map_mul, map_inv]
  change realAction u (realAction g ((realAction u).symm (realAction u v))) = _
  rw [LinearEquiv.symm_apply_apply]

variable {G H : Subgroup GLZ} {Γ Δ : Group2}

private def between (P : Pattern G Γ) (Q : Pattern H Δ) (u : GLZ) : ℂ ≃ₗ[ℝ] ℂ :=
  (P.frame.symm.trans (realAction u)).trans Q.frame

private theorem between_action (P : Pattern G Γ) (Q : Pattern H Δ) (u : GLZ) (v : V) :
    between P Q u (P.frame v) = Q.frame (realAction u v) := by
  change Q.frame (realAction u (P.frame.symm (P.frame v))) = _
  rw [P.frame.symm_apply_apply]

private theorem between_inv (P : Pattern G Γ) (Q : Pattern H Δ) (u : GLZ) :
    (between P Q u).symm = between Q P u⁻¹ := by
  ext1 z
  change P.frame ((realAction u).symm (Q.frame.symm z)) =
    P.frame (realAction u⁻¹ (Q.frame.symm z))
  rw [map_inv]
  rfl

private theorem coord_inv (F : ℂ ≃ₗ[ℝ] ℂ) (c d : ℂ) :
    (coord F c d).symm = coord F.symm d c := by
  ext1 x
  apply (coord F c d).injective
  rw [Equiv.apply_symm_apply]
  change x = F (F.symm (x + -d) + c + -c) + d
  rw [add_assoc, add_neg_cancel, add_zero, F.apply_symm_apply]
  abel

private theorem between_lattice (P : Pattern G Γ) (Q : Pattern H Δ) (u : GLZ) :
    ∀ z ∈ lattice Γ, between P Q u z ∈ lattice Δ := by
  intro z hz
  rw [P.lattice_eq] at hz
  obtain ⟨v,rfl⟩ := hz
  rw [Q.lattice_eq, between_action, action_integral]
  exact ⟨_,rfl⟩

private theorem match_between (P : Pattern G Γ) (Q : Pattern H Δ) (u : GLZ)
    (hu : ∀ g ∈ G, u*g*u⁻¹ ∈ H) :
    Γ ≤ Chart.matching (coord (between P Q u) P.centre Q.centre) Δ := by
  apply match_coord P.lift Q.lift (between_lattice P Q u)
  intro A hA
  obtain ⟨g,hg,hAg⟩ := P.point_onto A hA
  obtain ⟨B,hB,hBg⟩ := (Q.point _).mp (hu g hg)
  refine ⟨B,hB,fun z => ?_⟩
  obtain ⟨v,rfl⟩ := P.frame.surjective z
  rw [between_action, hBg, hAg, between_action, action_conj]

theorem conjugate_iso (P : Pattern G Γ) (Q : Pattern H Δ) (hc : Conjugate G H) : Iso Γ Δ := by
  obtain ⟨u,hu⟩ := hc
  apply Chart.match_iso (coord (between P Q u) P.centre Q.centre)
  · exact match_between P Q u fun g hg => (hu g).mpr hg
  · rw [coord_inv, between_inv]
    apply match_between Q P
    intro g hg
    apply (hu _).mp
    simpa [mul_assoc] using hg

theorem iso_conjugate (P : Pattern G Γ) (Q : Pattern H Δ)
    (hΓ : IsCrystallographic Γ) (hΔ : IsCrystallographic Δ) (i : Iso Γ Δ) : Conjugate G H := by
  obtain ⟨φ⟩ := i
  obtain ⟨E⟩ := Linear.extension hΓ hΔ φ
  let A := (P.frame.trans E.F).trans Q.frame.symm
  have ha (v : V) : Q.frame (A v) = E.F (P.frame v) := Q.frame.apply_symm_apply _
  have hl (v : V) : A v ∈ Set.range integral ↔ v ∈ Set.range integral := by
    rw [← coords_iff Q.frame, ← coords_iff P.frame, ← Q.lattice_eq, ← P.lattice_eq, ha, E.lat]
  obtain ⟨u, hu⟩ := integer_matrix A hl
  have transports (g : GLZ) (a : Γ) (hAg : Corresponds P.frame (lin (a : Motion)) g) :
      Corresponds Q.frame (lin (φ a : Motion)) (u*g*u⁻¹) := by
    intro w
    obtain ⟨v,rfl⟩ := (realAction u).surjective w
    rw [action_conj, hu, ha, ha, ← E.acts, hAg]
  refine ⟨u, fun g => ⟨?_,?_⟩⟩
  · intro hm
    obtain ⟨B,hB,hBg⟩ := (Q.point _).mp hm
    obtain ⟨a,ha⟩ := Rows.back φ hB
    obtain ⟨v,hv,hv'⟩ := P.point_onto (lin (a : Motion)) ⟨a,a.property,rfl⟩
    have hc := transports v a hv'
    rw [ha] at hc
    have he : u*v*u⁻¹ = u*g*u⁻¹ := by
      apply realAction_injective
      ext1 x
      exact Q.frame.injective ((hc x).symm.trans (hBg x))
    rw [← mul_left_cancel (mul_right_cancel he)]
    exact hv
  · intro hm
    obtain ⟨B,hB,hBg⟩ := (P.point g).mp hm
    obtain ⟨a,ha,ha'⟩ := hB
    let a' : Γ := ⟨a,ha⟩
    have hsource : Corresponds P.frame (lin (a' : Motion)) g := by
      change Corresponds P.frame (lin a) g
      rwa [ha']
    have hc := transports g a' hsource
    exact (Q.point _).mpr ⟨_,⟨φ a',(φ a').property,rfl⟩,hc⟩

end Arche.Lessons.Astra.GrpCrystalPatterns4.Conjugacy
