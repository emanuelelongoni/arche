import Arche.Lessons.CStarAlgebras.Positive
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# States show every element

`ana.cstar.enough-states`. A state is linear, normalised and nonnegative on all `star a * a`;
nothing is assumed about its continuity.
-/

namespace Arche.Lessons.CStarAlgebras.EnoughStates

open Arche.Lessons.CStarAlgebras.Positive

variable {A : Type*} [CStarAlgebra A]

/-- A state in the sense of `ana.banach-algebras.states`. -/
def IsState (ω : A →ₗ[ℂ] ℂ) : Prop :=
  (∀ a, ∃ t : ℝ, 0 ≤ t ∧ ω (star a * a) = t) ∧ ω 1 = 1

theorem IsState.pos {ω : A →ₗ[ℂ] ℂ} (h : IsState ω) {a : A} (ha : Pos a) :
    ∃ t : ℝ, 0 ≤ t ∧ ω a = t := by
  have := h.1 (root a)
  rwa [(root_pos ha).1.star_eq, root_mul_self ha] at this

/-- The intersection of all closed discs that contain `[0, R]` is `[0, R]`; here the part that is
used: such a point is a nonnegative real number. -/
theorem mem_of_discs {R : ℝ} (w : ℂ)
    (h : ∀ (z : ℂ) (ρ : ℝ), (∀ t : ℝ, 0 ≤ t → t ≤ R → ‖(t : ℂ) - z‖ ≤ ρ) → ‖w - z‖ ≤ ρ) :
    ∃ t : ℝ, 0 ≤ t ∧ w = t := by
  have sq_norm : ∀ v : ℂ, ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := fun v => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have im_eq : w.im = 0 := by
    have key : ∀ s : ℝ, w.re ^ 2 + (w.im - s) ^ 2 ≤ R ^ 2 + s ^ 2 := fun s => by
      have := h (s * Complex.I) (Real.sqrt (R ^ 2 + s ^ 2)) fun t h0 ht => by
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_norm]
        simp
        nlinarith
      have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      rw [Real.sq_sqrt (by positivity), sq_norm] at h2
      simpa using h2
    by_contra hne
    have := key (-(R ^ 2 + 1) / (2 * w.im))
    have e : w.im * (-(R ^ 2 + 1) / (2 * w.im)) = -(R ^ 2 + 1) / 2 := by field_simp
    nlinarith [sq_nonneg w.re, sq_nonneg w.im]
  have re_nonneg : 0 ≤ w.re := by
    have := h (|R| : ℝ) |R| fun t h0 ht => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have := le_abs_self R
      constructor <;> linarith
    have h2 := (Complex.abs_re_le_norm _).trans this
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h2
    linarith [h2.1]
  exact ⟨w.re, re_nonneg, Complex.ext (by simp) (by simpa using im_eq)⟩

/-- Step 1. A normalised function of norm one is a state. -/
theorem isState_of_norm_le {ω : A →ₗ[ℂ] ℂ} (h1 : ω 1 = 1) (hω : ∀ a, ‖ω a‖ ≤ ‖a‖) :
    IsState ω := by
  refine ⟨fun x => ?_, h1⟩
  have : Nontrivial A := ⟨1, 0, fun h => by simp [h] at h1⟩
  have ha := star_mul_self_pos x
  set a := star x * x
  have hn : IsStarNormal a := ha.1.isStarNormal
  refine mem_of_discs (R := ‖a‖) _ fun z ρ hz => ?_
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hz 0 le_rfl (norm_nonneg a))
  have e : a - algebraMap ℂ A z = cfc (fun x : ℂ => x - z) a := by
    rw [cfc_sub (fun x => x) (fun _ => z) a, cfc_const z a, cfc_id' ℂ a]
  have hle : ‖a - algebraMap ℂ A z‖ ≤ ρ := by
    rw [e]
    refine norm_cfc_le hρ fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := ha.2 x hx
    refine hz t ht ?_
    have := spectrum.norm_le_norm_of_mem hx
    rw [Complex.norm_real] at this
    exact (le_abs_self t).trans this
  have := (hω _).trans hle
  rwa [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one] at this

/-- Step 2. A spectral value of a normal element is the value of a state. -/
theorem exists_state_of_mem_spectrum {a : A} (ha : IsStarNormal a) {l : ℂ}
    (hl : l ∈ spectrum ℂ a) : ∃ ω : A →ₗ[ℂ] ℂ, IsState ω ∧ ω a = l := by
  have := ha
  let Φ : C(spectrum ℂ a, ℂ) →ₗᵢ[ℂ] A :=
    { (cfcHom ha : C(spectrum ℂ a, ℂ) →⋆ₐ[ℂ] A).toAlgHom.toLinearMap with
      norm_map' := fun f => norm_cfcHom a f ha }
  have hΦ : ∀ f, Φ f = cfcHom ha f := fun _ => rfl
  let E := Φ.equivRange
  let φ₀ : LinearMap.range Φ.toLinearMap →ₗ[ℂ] ℂ :=
    { toFun := fun b => E.symm b ⟨l, hl⟩
      map_add' := fun b c => by rw [map_add]; rfl
      map_smul' := fun z b => by rw [map_smul]; rfl }
  have hb : ∀ b, ‖φ₀ b‖ ≤ 1 * ‖b‖ := fun b => by
    rw [one_mul, ← E.symm.norm_map b]
    exact ContinuousMap.norm_coe_le_norm (E.symm b) ⟨l, hl⟩
  have hval : ∀ f (b : LinearMap.range Φ.toLinearMap), (b : A) = Φ f → φ₀ b = f ⟨l, hl⟩ := by
    intro f b hbf
    have : b = E f := Subtype.ext hbf
    rw [this]
    change (E.symm (E f)) ⟨l, hl⟩ = _
    rw [E.symm_apply_apply]
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq _ (φ₀.mkContinuous 1 hb)
  have hg1 : ‖g‖ ≤ 1 := by rw [hgn]; exact φ₀.mkContinuous_norm_le zero_le_one hb
  have hone : g 1 = 1 := by
    have h : (1 : A) = Φ 1 := by rw [hΦ, map_one]
    have := hg ⟨1, h ▸ ⟨1, rfl⟩⟩
    rw [show g 1 = _ from this]
    exact hval 1 _ h
  refine ⟨g.toLinearMap, isState_of_norm_le hone fun b => ?_, ?_⟩
  · exact (g.le_opNorm b).trans (mul_le_of_le_one_left (norm_nonneg _) hg1)
  · have h : a = Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ a)) := by rw [hΦ, cfcHom_id]
    have := hg ⟨a, ⟨_, h.symm⟩⟩
    rw [show g.toLinearMap a = _ from this]
    exact hval _ ⟨a, ⟨_, h.symm⟩⟩ h

/-- Step 2, second assertion. -/
theorem exists_state_norm [Nontrivial A] {a : A} (ha : IsStarNormal a) :
    ∃ ω : A →ₗ[ℂ] ℂ, IsState ω ∧ ‖ω a‖ = ‖a‖ := by
  obtain ⟨l, hl, e⟩ := spectrum.exists_eNorm_eq_spectralRadius a
  rw [ha.spectralRadius_eq_nnNorm] at e
  obtain ⟨ω, hω, h⟩ := exists_state_of_mem_spectrum ha hl
  exact ⟨ω, hω, by rw [h]; simpa using congrArg ENNReal.toReal e⟩

/-- Step 3. The norm of any element. -/
theorem exists_state_star_mul_self [Nontrivial A] (a : A) :
    ∃ ω : A →ₗ[ℂ] ℂ, IsState ω ∧ ω (star a * a) = (‖a‖ ^ 2 : ℝ) := by
  obtain ⟨ω, hω, h⟩ := exists_state_norm (IsSelfAdjoint.star_mul_self a).isStarNormal
  obtain ⟨t, ht, e⟩ := hω.1 a
  refine ⟨ω, hω, ?_⟩
  rw [e, Complex.norm_real, Real.norm_of_nonneg ht, CStarRing.norm_star_mul_self, ← sq] at h
  rw [e, h]

/-- A state is real on self-adjoint elements. -/
theorem IsState.real {ω : A →ₗ[ℂ] ℂ} (h : IsState ω) {a : A} (ha : IsSelfAdjoint a) :
    (ω a).im = 0 := by
  obtain ⟨s, -, hs⟩ := h.pos (plus_pos ha)
  obtain ⟨t, -, ht⟩ := h.pos (minus_pos ha)
  rw [plus_sub_minus ha, map_sub, hs, ht]
  simp

/-- Step 4. If all states are real at `a`, then `a` is self-adjoint. -/
theorem isSelfAdjoint_of_real [Nontrivial A] {a : A}
    (h : ∀ ω : A →ₗ[ℂ] ℂ, IsState ω → (ω a).im = 0) : IsSelfAdjoint a := by
  obtain ⟨p, k, hp, hk, e, -⟩ := exists_parts a
  have h0 : ∀ ω : A →ₗ[ℂ] ℂ, IsState ω → ω k = 0 := fun ω hω => by
    have := h ω hω
    rw [e, map_add, map_smul, Complex.add_im, hω.real hp, smul_eq_mul, Complex.I_mul_im,
      zero_add] at this
    exact Complex.ext this (hω.real hk)
  obtain ⟨ω, hω, hn⟩ := exists_state_norm hk.isStarNormal
  rw [h0 ω hω, norm_zero] at hn
  rw [e, norm_eq_zero.mp hn.symm, smul_zero, add_zero]
  exact hp

/-- Step 4. Positivity and vanishing are seen by the states. -/
theorem pos_iff_states [Nontrivial A] (a : A) :
    Pos a ↔ ∀ ω : A →ₗ[ℂ] ℂ, IsState ω → ∃ t : ℝ, 0 ≤ t ∧ ω a = t := by
  refine ⟨fun ha ω hω => hω.pos ha, fun h => ?_⟩
  have hs : IsSelfAdjoint a := isSelfAdjoint_of_real fun ω hω => by
    obtain ⟨t, -, e⟩ := h ω hω
    simp [e]
  refine ⟨hs, fun z hz => ?_⟩
  obtain ⟨ω, hω, e⟩ := exists_state_of_mem_spectrum hs.isStarNormal hz
  rw [← e]
  exact h ω hω

theorem eq_zero_of_states [Nontrivial A] {a : A}
    (h : ∀ ω : A →ₗ[ℂ] ℂ, IsState ω → ω a = 0) : a = 0 := by
  have hs : IsSelfAdjoint a := isSelfAdjoint_of_real fun ω hω => by simp [h ω hω]
  obtain ⟨ω, hω, e⟩ := exists_state_norm hs.isStarNormal
  rw [h ω hω, norm_zero] at e
  exact norm_eq_zero.mp e.symm

/-- `ana.cstar.enough-states.proof`, parts (a) to (d). -/
theorem enoughStates (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    (∀ ω : A →ₗ[ℂ] ℂ, ω 1 = 1 → (∀ a, ‖ω a‖ ≤ ‖a‖) → IsState ω) ∧
    (∀ a : A, a * star a = star a * a →
      (∀ l ∈ spectrum ℂ a, ∃ ω : A →ₗ[ℂ] ℂ, IsState ω ∧ ω a = l) ∧
      ∃ ω : A →ₗ[ℂ] ℂ, IsState ω ∧ ‖ω a‖ = ‖a‖) ∧
    (∀ a : A, ∃ ω : A →ₗ[ℂ] ℂ, IsState ω ∧ ω (star a * a) = (‖a‖ ^ 2 : ℝ)) ∧
    (∀ a : A, Pos a ↔ ∀ ω : A →ₗ[ℂ] ℂ, IsState ω → ∃ t : ℝ, 0 ≤ t ∧ ω a = t) ∧
    (∀ a : A, (∀ ω : A →ₗ[ℂ] ℂ, IsState ω → ω a = 0) → a = 0) :=
  ⟨fun _ => isState_of_norm_le,
    fun _ ha => ⟨fun _ => exists_state_of_mem_spectrum ⟨ha.symm⟩, exists_state_norm ⟨ha.symm⟩⟩,
    exists_state_star_mul_self, pos_iff_states, fun _ => eq_zero_of_states⟩

end Arche.Lessons.CStarAlgebras.EnoughStates
