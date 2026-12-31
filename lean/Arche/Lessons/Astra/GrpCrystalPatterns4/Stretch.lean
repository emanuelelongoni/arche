import Arche.Lessons.Astra.GrpCrystalPatterns4.Rigid
import Arche.Lessons.Astra.GrpCrystalPatterns1.Models

noncomputable section

namespace Arche.Lessons.Astra.GrpCrystalPatterns4.Stretch

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Astra.GrpCrystalPatterns1 Shared Lattices Rows Catalogue
open Arche.Lessons.Astra.GrpCrystalPatterns4.Rigid
open scoped ComplexConjugate

def stretch : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := ⟨z.re, 4 * z.im⟩
  invFun z := ⟨z.re, z.im / 4⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by
    apply Complex.ext
    · rfl
    · change 4 * (z.im / 4) = z.im
      ring
  map_add' x y := by apply Complex.ext <;> simp [mul_add]
  map_smul' a z := by apply Complex.ext <;> simp [mul_left_comm]

@[simp] theorem stretch_re (z : ℂ) : (stretch z).re = z.re := rfl
@[simp] theorem stretch_im (z : ℂ) : (stretch z).im = 4 * z.im := rfl

theorem stretch_bounds (z : ℂ) : ‖z‖ ≤ ‖stretch z‖ ∧ ‖stretch z‖ ≤ 4 * ‖z‖ := by
  have ha := Complex.sq_norm z
  have hb := Complex.sq_norm (stretch z)
  simp only [Complex.normSq_apply, stretch_re, stretch_im] at ha hb
  have h1 : ‖z‖ ^ 2 ≤ ‖stretch z‖ ^ 2 := by nlinarith [sq_nonneg z.im]
  have h2 : ‖stretch z‖ ^ 2 ≤ (4 * ‖z‖) ^ 2 := by nlinarith [sq_nonneg z.re]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2⟩

def Stretched (Γ : Group2) : Group2 := Chart.matching stretch.symm.toEquiv Γ

def lift (g : Motion) : Motion := mirrorLift (lin g) (stretch (g 0))

private theorem inter_lift (g : Motion) (h : ∀ z, stretch (lin g z) = lin g (stretch z)) :
    Chart.Inter stretch.toEquiv g (lift g) := by
  intro z
  change lift g (stretch z) = stretch (g z)
  rw [lift, mirror_apply, ← h, apply_eq g z, map_add, add_comm]

theorem stretch_model {Γ : Group2} (hΓ : IsCrystallographic Γ)
    (commute : ∀ g ∈ Γ, ∀ z, stretch (lin g z) = lin g (stretch z)) :
    IsCrystallographic (Stretched Γ) ∧ Iso Γ (Stretched Γ) ∧
    ∀ z, stretch z ∈ lattice (Stretched Γ) ↔ z ∈ lattice Γ := by
  have out (g : Motion) (hg : g ∈ Γ) : lift g ∈ Stretched Γ :=
    ⟨g, hg, Chart.reversed stretch.toEquiv (inter_lift g (commute g hg))⟩
  have exact_lift (g : Motion) (hg : g ∈ Stretched Γ) :
      ∃ a ∈ Γ, g = lift a := by
    obtain ⟨a, ha, he⟩ := hg
    refine ⟨a, ha, ?_⟩
    ext1 x
    obtain ⟨z, rfl⟩ := stretch.surjective x
    exact (Chart.reversed stretch.symm.toEquiv he z).trans (inter_lift a (commute a ha) z).symm
  have hcrys : IsCrystallographic (Stretched Γ) := by
    refine ⟨?_, ?_⟩
    · intro r
      refine ((hΓ.1 r).image lift).subset ?_
      rintro g ⟨hg, hr⟩
      obtain ⟨a, ha, rfl⟩ := exact_lift g hg
      exact ⟨a, ⟨ha, (stretch_bounds _).1.trans (by simpa [lift] using hr)⟩, rfl⟩
    · obtain ⟨r, hr⟩ := hΓ.2
      refine ⟨4*r, ?_⟩
      intro x
      obtain ⟨z, rfl⟩ := stretch.surjective x
      obtain ⟨g, hg, hg0⟩ := hr z
      refine ⟨lift g, out g hg, ?_⟩
      rw [Complex.dist_eq, show lift g 0 = stretch (g 0) by simp [lift], ← map_sub]
      exact (stretch_bounds _).2.trans (mul_le_mul_of_nonneg_left (by simpa [Complex.dist_eq] using hg0)
        (by norm_num))
  have hi : Iso Γ (Stretched Γ) := by
    apply Chart.match_iso stretch.toEquiv
    · intro g hg
      exact ⟨lift g, out g hg, inter_lift g (commute g hg)⟩
    · exact le_rfl
  refine ⟨hcrys, hi, ?_⟩
  intro z
  change tr (stretch z) ∈ Stretched Γ ↔ tr z ∈ Γ
  constructor
  · intro hm
    obtain ⟨g, hg, he⟩ := hm
    have hh := Chart.reversed stretch.symm.toEquiv he
    have hg' : g = tr z := by
      ext1 x
      apply stretch.injective
      have hh' := hh x
      change tr (stretch z) (stretch x) = stretch (g x) at hh'
      rw [tr_apply, ← map_add] at hh'
      exact hh'.symm
    exact hg' ▸ hg
  · intro hz
    refine ⟨tr z, hz, ?_⟩
    apply Chart.reversed stretch.toEquiv
    intro x
    change tr (stretch z) (stretch x) = stretch (tr z x)
    simp

private theorem commutes_reflection (z : ℂ) : stretch (κ z) = κ (stretch z) := by
  apply Complex.ext <;> simp

private theorem commutes_rot {n : ℕ} (hn : n = 1 ∨ n = 2) {A : Orth} (hA : A ∈ C n) :
    ∀ z, stretch (A z) = A (stretch z) := by
  intro z
  rcases hn with rfl | rfl
  · rw [Rows.one_case hA]
    rfl
  · rcases Rows.two_case hA with rfl | rfl
    · rfl
    · simp

private theorem commutes_full {b : Grid} {n : ℕ} {x : ℂ} (hn : n = 1 ∨ n = 2)
    (e : Admissible b n κ x) (g : Motion) (hg : g ∈ Full b n κ x) :
    ∀ z, stretch (lin g z) = lin g (stretch z) := by
  rcases (Negative.full_iff e).mp hg with h | h
  · exact commutes_rot hn h.1
  · intro z
    have he : lin g = (lin g * κ) * κ := by
      rw [mul_assoc, refl_sq κ_sign, mul_one]
    calc
      stretch (lin g z) = stretch (((lin g * κ) * κ) z) := congrArg (fun A : Orth => stretch (A z)) he
      _ = ((lin g * κ) * κ) (stretch z) := by
        rw [mul_app (lin g * κ) κ z, mul_app (lin g * κ) κ (stretch z),
          commutes_rot hn h.1, commutes_reflection]
      _ = lin g (stretch z) := congrArg (fun A : Orth => A (stretch z)) he.symm

theorem low_models (k : Kind) (hk : high k = false) :
    ∃ b : Grid, (b = .square ∨ b = .centred) ∧ lattice k.group = L b ∧
      ∀ g ∈ k.group, ∀ z, stretch (lin g z) = lin g (stretch z) := by
  cases k with
  | pos q =>
    have hg (g : Motion) (h : g ∈ Base q.grid q.n) := ((Positive.base_iff (fits q)).mp h).1
    cases q
    · exact ⟨.square, Or.inl rfl, Positive.base_lattice (.plain _),
        fun g m => commutes_rot (Or.inl rfl) (hg g m)⟩
    · exact ⟨.square, Or.inl rfl, Positive.base_lattice .twoSq,
        fun g m => commutes_rot (Or.inr rfl) (hg g m)⟩
    · contradiction
    · contradiction
    · contradiction
  | pm =>
    rw [Kind.group, Models.pm_eq]
    exact ⟨.square, .inl rfl, Negative.full_lattice (kappa_zero (.plain _)),
      commutes_full (.inl rfl) (kappa_zero (.plain _))⟩
  | pg =>
    rw [Kind.group, Models.pg_eq]
    exact ⟨.square, .inl rfl, Negative.full_lattice Models.glide,
      commutes_full (.inl rfl) Models.glide⟩
  | cm =>
    rw [Kind.group, Models.cm_eq]
    exact ⟨.centred, .inr rfl, Negative.full_lattice (kappa_zero (.plain _)),
      commutes_full (.inl rfl) (kappa_zero (.plain _))⟩
  | mixed q =>
    cases q
    · exact ⟨.square, .inl rfl, row_lattice .pmm, commutes_full (.inr rfl) (data .pmm)⟩
    · exact ⟨.square, .inl rfl, row_lattice .pmg, commutes_full (.inr rfl) (data .pmg)⟩
    · exact ⟨.square, .inl rfl, row_lattice .pgg, commutes_full (.inr rfl) (data .pgg)⟩
    · exact ⟨.centred, .inr rfl, row_lattice .cmm, commutes_full (.inr rfl) (data .cmm)⟩
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction

end Arche.Lessons.Astra.GrpCrystalPatterns4.Stretch
