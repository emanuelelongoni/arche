import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace Arche.Lessons.SecondProofs.FalseSurface
open Set

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The round circle in the plane `z = 0`. -/
def J : Set Space := {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0}

/-- The circle as a curve without double points. -/
noncomputable def wire (z : Circle) : Space := !₂[(z : ℂ).re, (z : ℂ).im, 0]

lemma wire_continuous : Continuous wire := by
  unfold wire
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

lemma wire_injective : Function.Injective wire := by
  intro z w h
  have h0 := congrArg (fun p : Space => p 0) h
  have h1 := congrArg (fun p : Space => p 1) h
  exact Circle.ext (Complex.ext (by simpa [wire] using h0) (by simpa [wire] using h1))

lemma wire_range : range wire = J := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    exact ⟨by simp [wire]; linarith, by simp [wire]⟩
  · rintro ⟨h, h2⟩
    refine ⟨⟨⟨p 0, p 1⟩, ?_⟩, ?_⟩
    · rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
        Complex.normSq_mk]
      linarith
    · ext i; fin_cases i <;> simp [wire, h2]

/-- A segment that misses `J` joins its ends outside `J`. -/
lemma join {p q : Space} (h : ∀ t ∈ Icc (0:ℝ) 1, p + t • (q - p) ∉ J) : JoinedIn Jᶜ p q := by
  refine JoinedIn.of_segment_subset ?_
  rw [segment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

/-- Two points of an open half space are joined by a segment. -/
lemma half {p q : Space} (h : 0 < p 2 * q 2) : JoinedIn Jᶜ p q := by
  refine join fun t ht hJ => ?_
  have e : p 2 + t * (q 2 - p 2) = 0 := by simpa using hJ.2
  have e2 : (1 - t) * p 2 ^ 2 + t * (p 2 * q 2) = 0 := by linear_combination p 2 * e
  have a := mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg (p 2))
  have b := mul_nonneg ht.1 h.le
  have t0 : t = 0 := (mul_eq_zero.1 (by linarith : t * (p 2 * q 2) = 0)).resolve_right h.ne'
  subst t0
  have : p 2 = 0 := by linarith
  simp [this] at h

/-- The points above and below the centre. -/
noncomputable def pole (s : ℝ) : Space := !₂[0, 0, s]

/-- The segment through the middle of the circle. -/
lemma through : JoinedIn Jᶜ (pole 1) (pole (-1)) := by
  refine join fun t _ hJ => ?_
  have := hJ.1
  simp [pole] at this

/-- The complement of the circle is path connected. -/
theorem complement_connected : IsPathConnected Jᶜ := by
  -- every point outside `J` can be joined to the point above the centre
  have up {p : Space} (h : 0 < p 2) : JoinedIn Jᶜ p (pole 1) := half (by simpa [pole] using h)
  have all {p : Space} (hp : p ∈ Jᶜ) : JoinedIn Jᶜ p (pole 1) := by
    rcases lt_trichotomy (p 2) 0 with h | h | h
    · exact (half (q := pole (-1)) (by simpa [pole] using h)).trans through.symm
    · -- a vertical segment
      have v : JoinedIn Jᶜ p (!₂[p 0, p 1, 1] : Space) := by
        refine join fun t _ hJ => hp ⟨?_, h⟩
        simpa using hJ.1
      exact v.trans (up (by simp))
    · exact up h
  exact ⟨pole 1, by simp [J, pole], @fun _ hy => (all hy).symm⟩

/-! What is true: the round circle in the plane and the round sphere in space. -/
section Sphere
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- On a path from the inside of the unit sphere to the outside the norm takes the value 1. -/
lemma crosses {x y : E} (γ : Path x y) (hx : ‖x‖ < 1) (hy : 1 < ‖y‖) : ∃ t, ‖γ t‖ = 1 := by
  have h := intermediate_value_univ (0 : unitInterval) 1 (f := fun t => ‖γ t‖) (by fun_prop)
  exact h ⟨by simpa using hx.le, by simpa using hy.le⟩

/-- The outside of the unit sphere is path connected in dimension at least 2. -/
lemma outside (h : 1 < Module.rank ℝ E) : IsPathConnected {x : E | 1 < ‖x‖} := by
  have c : ContinuousOn (fun v : E => (1 + ‖v‖⁻¹) • v) {0}ᶜ := by
    refine ContinuousOn.smul (continuousOn_const.add
      (continuous_norm.continuousOn.inv₀ fun v hv => norm_ne_zero_iff.2 hv)) continuousOn_id
  have im : (fun v : E => (1 + ‖v‖⁻¹) • v) '' {0}ᶜ = {x : E | 1 < ‖x‖} := by
    have nm (v : E) (hv : v ≠ 0) : ‖(1 + ‖v‖⁻¹) • v‖ = ‖v‖ + 1 := by
      have := norm_pos_iff.2 hv
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      change 1 < ‖(1 + ‖v‖⁻¹) • v‖
      rw [nm v hv]
      linarith [norm_pos_iff.2 hv]
    · intro hw
      have hw : 1 < ‖w‖ := hw
      have p : 0 < ‖w‖ := by linarith
      have q : 0 < ‖w‖ - 1 := by linarith
      have e : ‖((‖w‖ - 1) / ‖w‖) • w‖ = ‖w‖ - 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
      refine ⟨((‖w‖ - 1) / ‖w‖) • w, ?_, ?_⟩
      · rw [mem_compl_iff, mem_singleton_iff, ← norm_eq_zero, e]; exact q.ne'
      · simp only [e, smul_smul]
        have : (1 + (‖w‖ - 1)⁻¹) * ((‖w‖ - 1) / ‖w‖) = 1 := by field_simp; ring
        rw [this, one_smul]
  rw [← im]
  exact (isPathConnected_compl_singleton_of_one_lt_rank h 0).image' c

lemma inside : IsPathConnected {x : E | ‖x‖ < 1} := by
  have : {x : E | ‖x‖ < 1} = Metric.ball 0 1 := by ext; simp
  rw [this]
  exact (convex_ball _ _).isPathConnected ⟨0, by simp⟩
end Sphere

/-- The unit sphere of `ℝⁿ` divides the space into an inside and an outside. -/
def Divides (n : ℕ) : Prop :=
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i, x i ^ 2
  {x | q x = 1}ᶜ = {x | q x < 1} ∪ {x | 1 < q x} ∧ IsPathConnected {x | q x < 1} ∧
    IsPathConnected {x | 1 < q x} ∧
    ∀ x y, q x < 1 → 1 < q y → ∀ γ : Path x y, ∃ t, q (γ t) = 1

lemma divides {n : ℕ} (hn : 1 < n) : Divides n := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ∑ i, x i ^ 2
  have e x : q x = ‖x‖ ^ 2 := by simp [q, EuclideanSpace.norm_sq_eq]
  have lt x : q x < 1 ↔ ‖x‖ < 1 := by rw [e, sq_lt_one_iff₀ (norm_nonneg _)]
  have gt x : 1 < q x ↔ 1 < ‖x‖ := by rw [e, one_lt_sq_iff₀ (norm_nonneg _)]
  refine ⟨?_, ?_, ?_, fun x y hx hy γ => ?_⟩
  · ext x; exact ne_iff_lt_or_gt
  · convert! (inside (E := EuclideanSpace ℝ (Fin n))) using 1; ext x; exact lt x
  · convert! outside (E := EuclideanSpace ℝ (Fin n)) ?_ using 1
    · ext x; exact gt x
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, Fintype.card_fin]
    exact_mod_cast hn
  · obtain ⟨t, ht⟩ := crosses γ ((lt x).1 hx) ((gt y).1 hy)
    exact ⟨t, (e _).trans (by rw [ht, one_pow])⟩

/-- top.second-proofs.false-surface.witness. The round circle in space is a simple closed curve with
a connected complement, so it is false that the complement of every such curve has exactly two
components. The same circle divides its plane, and the round sphere divides space. -/
theorem witness :
    (Continuous wire ∧ Function.Injective wire ∧
      range wire = {p : Space | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} ∧
      IsPathConnected (range wire)ᶜ ∧ Nat.card (ConnectedComponents ↥(range wire)ᶜ) = 1) ∧
    (¬ ∀ γ : Circle → EuclideanSpace ℝ (Fin 3), Continuous γ → Function.Injective γ →
      Nat.card (ConnectedComponents ↥(range γ)ᶜ) = 2) ∧
    Divides 2 ∧ Divides 3 := by
  have pc : IsPathConnected (range wire)ᶜ := wire_range ▸ complement_connected
  have one : Nat.card (ConnectedComponents ↥(range wire)ᶜ) = 1 := by
    have : ConnectedSpace ↥(range wire)ᶜ := isConnected_iff_connectedSpace.1 pc.isConnected
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  refine ⟨⟨wire_continuous, wire_injective, wire_range, pc, one⟩, fun h => ?_,
    divides (by norm_num), divides (by norm_num)⟩
  have := h wire wire_continuous wire_injective
  omega

end Arche.Lessons.SecondProofs.FalseSurface
