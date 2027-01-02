import Mathlib
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import Arche.Lessons.CertFour.LinEuclidean.Conjugation

/-!
Certificates for worked solutions: the order of `GL_n` (exercises 18, 19) and the isometries of the
plane (exercises 1 to 6).
-/

namespace Arche.Lessons.Sol.L4.B29

open Arche.Lessons.CertFour.LinEuclidean.Shared
open Arche.Lessons.CertFour.LinEuclidean.FollowBasis
open Arche.Lessons.CertFour.LinEuclidean.Decomposition
open Arche.Lessons.CertFour.LinEuclidean
open Matrix Real
open scoped Pointwise

/-! ### Isometries of the plane -/

lemma act_rot_rot (a b : ℝ) : act (Rot a) ∘ act (Rot b) = act (Rot (a + b)) := by
  rw [← act_mul, RulesMatrices.r1]

lemma ref_rot (φ θ : ℝ) : act (Ref φ) ∘ act (Rot θ) = act (Ref (φ - θ / 2)) := by
  rw [← act_mul]
  congr 1
  rw [Ref, Ref, Rot, show 2 * (φ - θ / 2) = 2 * φ - θ by ring, Real.cos_sub, Real.sin_sub]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma rot_ref (θ φ : ℝ) : act (Rot θ) ∘ act (Ref φ) = act (Ref (φ + θ / 2)) := by
  rw [← act_mul]
  congr 1
  rw [Ref, Ref, Rot, show 2 * (φ + θ / 2) = 2 * φ + θ by ring, Real.cos_add, Real.sin_add]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma act_ref_eq_iff (φ φ' : ℝ) : act (Ref φ) = act (Ref φ') ↔ ∃ k : ℤ, φ - φ' = k * π :=
  act_injective.eq_iff.trans (ref_eq_iff φ φ')

/-- x.grp.linear.plane-isometries.01.solution -/
theorem iso01 :
    -- the other possibility occurs: `Ref 0` is an isometry fixing `0` and `e₁`, and it is not the identity
    (act (Ref 0) ∈ E2 ∧ act (Ref 0) 0 = 0 ∧ act (Ref 0) e₁ = e₁ ∧ act (Ref 0) e₂ = -e₂ ∧
      act (Ref 0) ≠ id) ∧
    -- steps (2), (3), and the conclusion of (6)
    (∀ s ∈ E2, s 0 = 0 → s e₁ = e₁ →
      ‖s e₂‖ = 1 ∧ inner ℝ (s e₂) e₁ = (0 : ℝ) ∧ (s e₂ = e₂ → s = id)) ∧
    -- step (4)
    (∀ w : Plane, ‖w‖ = 1 → inner ℝ w e₁ = (0 : ℝ) → w = e₂ ∨ w = -e₂) ∧
    -- the correct conclusion
    (∀ s ∈ E2, s 0 = 0 → s e₁ = e₁ → s = id ∨ s = act (Ref 0)) := by
  have hmem : act (Ref 0) ∈ O2 := act_mem (ref_cols 0)
  have h1 : act (Ref 0) e₁ = e₁ := by
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, e₁]
  have h2 : act (Ref 0) e₂ = -e₂ := by
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, e₂]
  have ne : -e₂ ≠ e₂ := fun h => by
    have := congrArg (fun v : Plane => v 1) h
    norm_num [e₂] at this
  have n1 : ‖e₁‖ = 1 := by
    rw [norm_eq_one_iff]; simp [e₁]
  have n2 : ‖e₂‖ = 1 := by
    rw [norm_eq_one_iff]; simp [e₂]
  have i12 : inner ℝ e₁ e₂ = (0 : ℝ) := by
    rw [inner_coord]; simp [e₁, e₂]
  have steps : ∀ s ∈ E2, s 0 = 0 → s e₁ = e₁ →
      ‖s e₂‖ = 1 ∧ inner ℝ (s e₂) e₁ = (0 : ℝ) ∧ (s e₂ = e₂ → s = id) := by
    intro s hs h0 he
    have hn : ‖s e₂‖ = 1 := by
      have := hs e₂ 0
      rw [h0, dist_zero_right, dist_zero_right] at this
      rw [this, n2]
    refine ⟨hn, ?_, fun h => ?_⟩
    · have d := hs e₂ e₁
      rw [he, dist_eq_norm, dist_eq_norm] at d
      have d2 := congrArg (· ^ 2) d
      simp only [norm_sub_sq_real] at d2
      rw [hn, n2, real_inner_comm e₁ e₂, i12] at d2
      linarith
    · have key := followBasis.1 s hs h0
      have mat : ∀ A, s = act A → A = 1 := by
        intro A hA
        apply act_injective
        rw [act_one]
        have c0 : column A 0 = e₁ := by rw [← act_e₁, ← hA, he]
        have c1 : column A 1 = e₂ := by rw [← act_e₂, ← hA, h]
        have : A = 1 := by
          ext i j
          fin_cases j
          · have := congrArg (fun v : Plane => v i) c0
            fin_cases i <;> simpa [column, e₁] using this
          · have := congrArg (fun v : Plane => v i) c1
            fin_cases i <;> simpa [column, e₂] using this
        rw [this, act_one]
      rcases key with ⟨θ, hθ⟩ | ⟨φ, hφ⟩
      · rw [hθ, mat _ hθ, act_one]
      · rw [hφ, mat _ hφ, act_one]
  have four : ∀ w : Plane, ‖w‖ = 1 → inner ℝ w e₁ = (0 : ℝ) → w = e₂ ∨ w = -e₂ := by
    intro w hw hi
    rw [inner_coord] at hi
    have w0 : w 0 = 0 := by simpa [e₁] using hi
    rw [norm_eq_one_iff, w0] at hw
    have : w 1 = 1 ∨ w 1 = -1 := by
      have : (w 1) ^ 2 = 1 := by linarith
      simpa using this
    rcases this with h | h
    · left; apply plane_ext <;> simp [e₂, w0, h]
    · right; apply plane_ext <;> simp [e₂, w0, h]
  refine ⟨⟨hmem.1, hmem.2, h1, h2, fun h => ne ?_⟩, steps, four, fun s hs h0 he => ?_⟩
  · rw [← h2, h]; rfl
  · obtain ⟨hn, hi, six⟩ := steps s hs h0 he
    rcases four _ hn hi with h | h
    · exact .inl (six h)
    · right
      rcases followBasis.1 s hs h0 with ⟨θ, hθ⟩ | ⟨φ, hφ⟩
      all_goals
        first
          | (have hA := hθ) | (have hA := hφ)
        have main : ∀ A, s = act A → s = act (Ref 0) := by
          intro A hA
          have c0 : column A 0 = e₁ := by rw [← act_e₁, ← hA, he]
          have c1 : column A 1 = -e₂ := by rw [← act_e₂, ← hA, h]
          have : A = Ref 0 := by
            ext i j
            fin_cases j
            · have := congrArg (fun v : Plane => v i) c0
              fin_cases i <;> simpa [column, e₁, Ref] using this
            · have := congrArg (fun v : Plane => v i) c1
              fin_cases i <;> simpa [column, e₂, Ref] using this
          rw [hA, this]
        exact main _ hA

/-- x.grp.linear.plane-isometries.02.solution -/
theorem iso02 (s : Plane → Plane) (hs : s ∈ E2) (h0 : s 0 = 0) (x y : Plane) :
    inner ℝ (s x) (s y) = (1 / 2 : ℝ) * (‖s x‖ ^ 2 + ‖s y‖ ^ 2 - ‖s x - s y‖ ^ 2) ∧
    ‖s x‖ = ‖x‖ ∧ ‖s y‖ = ‖y‖ ∧ ‖s x - s y‖ = ‖x - y‖ ∧
    (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) = inner ℝ x y ∧
    inner ℝ (s x) (s y) = inner ℝ x y := by
  have polar (u w : Plane) : inner ℝ u w = (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖w‖ ^ 2 - ‖u - w‖ ^ 2) := by
    rw [norm_sub_sq_real]; ring
  have n (z : Plane) : ‖s z‖ = ‖z‖ := by
    have := hs z 0
    rwa [h0, dist_zero_right, dist_zero_right] at this
  have d : ‖s x - s y‖ = ‖x - y‖ := by
    have := hs x y
    rwa [dist_eq_norm, dist_eq_norm] at this
  refine ⟨polar _ _, n x, n y, d, (polar x y).symm, ?_⟩
  rw [polar (s x), polar x, n, n, d]

/-- x.grp.linear.plane-isometries.03.solution -/
theorem iso03 :
    (∀ φ θ, act (Ref φ) ∘ act (Rot θ) = act (Ref (φ - θ / 2))) ∧
    (∀ θ φ, act (Rot θ) ∘ act (Ref φ) = act (Ref (φ + θ / 2))) ∧
    (act (Ref (π / 2)) ∘ act (Rot (π / 2)) = act (Ref (π / 4)) ∧
      act (Rot (π / 2)) ∘ act (Ref (π / 2)) = act (Ref (3 * π / 4)) ∧
      act (Ref (π / 4)) ≠ act (Ref (3 * π / 4))) ∧
    (∀ x : Plane, act (Ref (π / 4)) x 0 = x 1 ∧ act (Ref (π / 4)) x 1 = x 0) ∧
    (∀ x : Plane, act (Ref (3 * π / 4)) x 0 = -x 1 ∧ act (Ref (3 * π / 4)) x 1 = -x 0) ∧
    (∀ θ φ, act (Ref φ) ∘ act (Rot θ) = act (Rot θ) ∘ act (Ref φ) ↔ ∃ k : ℤ, θ = k * π) ∧
    (act (Ref (π / 3)) ∘ act (Ref (π / 12)) = act (Rot (π / 2)) ∧ Rot (π / 2) = !![0, -1; 1, 0]) := by
  refine ⟨ref_rot, rot_ref, ⟨?_, ?_, ?_⟩, fun x => ?_, fun x => ?_, fun θ φ => ?_, ?_, ?_⟩
  · rw [ref_rot]; congr 2; ring
  · rw [rot_ref]; congr 2; ring
  · rw [Ne, act_ref_eq_iff]
    rintro ⟨k, hk⟩
    have : (2 * k + 1 : ℝ) * π = 0 := by linear_combination -2 * hk
    rcases mul_eq_zero.1 this with h | h
    · have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h
      omega
    · exact pi_ne_zero h
  · have e : 2 * (π / 4) = π / 2 := by ring
    constructor <;> simp [act_zero_coord, act_one_coord, Ref, e]
  · have e : 2 * (3 * π / 4) = π / 2 + π := by ring
    have c : Real.cos (2 * (3 * π / 4)) = 0 := by rw [e, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have s : Real.sin (2 * (3 * π / 4)) = -1 := by rw [e, Real.sin_add_pi, Real.sin_pi_div_two]
    constructor <;> simp only [act_zero_coord, act_one_coord, Ref, c, s] <;> simp
  · rw [ref_rot, rot_ref, act_ref_eq_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linear_combination -hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linear_combination -hk⟩
  · rw [← act_mul, RulesMatrices.r2]; congr 2; ring
  · simp [Rot]

/-- x.grp.linear.plane-isometries.04.solution -/
theorem iso04 :
    -- (a) true
    (∀ θ, act (Ref (θ + π / 4)) ∘ act (Rot θ) = act (Ref (θ / 2 + π / 4))) ∧
    -- (b) false, with the exact set of angles at which it holds, and the witness
    ((∀ θ, act (Rot θ) ∘ act (Ref (θ + π / 4)) = act (Ref (3 * θ / 2 + π / 4))) ∧
      (∀ θ, act (Rot θ) ∘ act (Ref (θ + π / 4)) = act (Ref (θ / 2 + π / 4)) ↔ ∃ k : ℤ, θ = k * π) ∧
      (act (Rot (π / 2)) ∘ act (Ref (π / 2 + π / 4))) e₁ = e₁ ∧
      act (Ref (π / 2 / 2 + π / 4)) e₁ = -e₁ ∧
      ¬ ∀ θ, act (Rot θ) ∘ act (Ref (θ + π / 4)) = act (Ref (θ / 2 + π / 4))) ∧
    -- (c) false
    (act (Ref (0 + π / 4)) ∘ act (Rot 0) = act (Ref (π / 4)) ∧
      act (Ref (π / 2 + π / 4)) ∘ act (Rot (π / 2)) = act (Ref (π / 2)) ∧
      act (Ref (π / 4)) ≠ act (Ref (π / 2)) ∧
      ¬ ∃ R, ∀ θ, act (Ref (θ + π / 4)) ∘ act (Rot θ) = R) := by
  have a (θ : ℝ) : act (Ref (θ + π / 4)) ∘ act (Rot θ) = act (Ref (θ / 2 + π / 4)) := by
    rw [ref_rot]; congr 2; ring
  have b (θ : ℝ) : act (Rot θ) ∘ act (Ref (θ + π / 4)) = act (Ref (3 * θ / 2 + π / 4)) := by
    rw [rot_ref]; congr 2; ring
  have biff (θ : ℝ) : act (Rot θ) ∘ act (Ref (θ + π / 4)) = act (Ref (θ / 2 + π / 4)) ↔
      ∃ k : ℤ, θ = k * π := by
    rw [b, act_ref_eq_iff]
    exact exists_congr fun k => by constructor <;> intro h <;> linear_combination h
  have w1 : (act (Rot (π / 2)) ∘ act (Ref (π / 2 + π / 4))) e₁ = e₁ := by
    rw [b]
    have e : 2 * (3 * (π / 2) / 2 + π / 4) = 2 * π := by ring
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, e₁, e]
  have w2 : act (Ref (π / 2 / 2 + π / 4)) e₁ = -e₁ := by
    have e : 2 * (π / 2 / 2 + π / 4) = π := by ring
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Ref, e₁, e]
  have c0 : act (Ref (0 + π / 4)) ∘ act (Rot 0) = act (Ref (π / 4)) := by
    rw [a]; congr 2; ring
  have c1 : act (Ref (π / 2 + π / 4)) ∘ act (Rot (π / 2)) = act (Ref (π / 2)) := by
    rw [a]; congr 2; ring
  have cne : act (Ref (π / 4)) ≠ act (Ref (π / 2)) := by
    rw [Ne, act_ref_eq_iff]
    rintro ⟨k, hk⟩
    have : (4 * k + 1 : ℝ) * π = 0 := by linear_combination -4 * hk
    rcases mul_eq_zero.1 this with h | h
    · have : (4 * k + 1 : ℤ) = 0 := by exact_mod_cast h
      omega
    · exact pi_ne_zero h
  refine ⟨a, ⟨b, biff, w1, w2, fun h => ?_⟩, c0, c1, cne, fun ⟨R, h⟩ => ?_⟩
  · have := w1
    rw [h (π / 2), w2] at this
    have := congrArg (fun v : Plane => v 0) this
    norm_num [e₁] at this
  · exact cne (c0.symm.trans ((h 0).trans ((h (π / 2)).symm.trans c1)))

/-- The conjugate `g O₂ g⁻¹` consists of the elements of `E₂` that fix `g 0`. -/
lemma mem_conj_iff (g h : euclid) : g⁻¹ * h * g ∈ O ↔ h.1 (g.1 0) = g.1 0 := by
  change (g⁻¹ * h * g).1 ∈ orth ↔ _
  have v : (g⁻¹ * h * g).1 0 = g.1⁻¹ (h.1 (g.1 0)) := rfl
  constructor
  · intro m
    have := m.2
    rw [v, Equiv.Perm.inv_eq_iff_eq] at this
    exact this
  · intro e
    refine ⟨(g⁻¹ * h * g).2, ?_⟩
    rw [v, e]
    exact g.1.symm_apply_apply 0

/-- The half turn about `a`. -/
noncomputable def half (a : Plane) : euclid :=
  ⟨tp a, t_mem_E2 a⟩ * ⟨(RulesMatrices.rot π).1, orth_le (RulesMatrices.rot π).2⟩ *
    ⟨tp a, t_mem_E2 a⟩⁻¹

lemma half_apply (a x : Plane) : (half a).1 x = a + a - x := by
  change (RulesMatrices.rot π).1 ((tp a)⁻¹ x) + a = _
  rw [tp_inv, coe_tp, RulesMatrices.coe_rot]
  have (y : Plane) : act (Rot π) y = -y := by
    apply plane_ext <;> simp [act_zero_coord, act_one_coord, Rot]
  rw [this]
  simp only [t]; abel

/-- x.grp.linear.plane-isometries.05.solution -/
theorem iso05 :
    -- `E₂` is the group of isometries, `O₂` the stabiliser of `0`
    (∀ f, f ∈ E2 ↔ ∃ g : euclid, ⇑g.1 = f) ∧
    (∀ h : euclid, h ∈ O ↔ h.1 0 = 0) ∧
    -- (a), with the witness
    (∀ a : Plane, a ≠ 0 → (half a).1 0 = a + a ∧ a + a ≠ (0 : Plane) ∧ half a ∉ O) ∧
    ¬ O.Normal ∧
    -- (b): the conjugate is the stabiliser of `g 0`
    (∀ g h : euclid, h ∈ O.map (MulAut.conj g).toMonoidHom ↔ h.1 (g.1 0) = g.1 0) ∧
    -- one conjugate for each point of the plane
    ((∀ b : Plane, ∃ g : euclid, g.1 0 = b) ∧
      ∀ g g' : euclid, O.map (MulAut.conj g).toMonoidHom = O.map (MulAut.conj g').toMonoidHom ↔
        g.1 0 = g'.1 0) ∧
    -- (c)
    Subgroup.normalizer (O : Set euclid) = O := by
  have memO (h : euclid) : h ∈ O ↔ h.1 0 = 0 :=
    ⟨fun m => m.2, fun e => ⟨h.2, e⟩⟩
  have two (a : Plane) (ha : a ≠ 0) : a + a ≠ (0 : Plane) := by
    rw [← two_smul ℝ a]; exact smul_ne_zero two_ne_zero ha
  have wit : ∀ a : Plane, a ≠ 0 → (half a).1 0 = a + a ∧ a + a ≠ (0 : Plane) ∧ half a ∉ O := by
    intro a ha
    have e : (half a).1 0 = a + a := by rw [half_apply, sub_zero]
    exact ⟨e, two a ha, fun m => two a ha (e ▸ (memO _).1 m)⟩
  have conj (g h : euclid) : h ∈ O.map (MulAut.conj g).toMonoidHom ↔ h.1 (g.1 0) = g.1 0 := by
    rw [← mem_conj_iff, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have pts (b : Plane) : ∃ g : euclid, g.1 0 = b :=
    ⟨⟨tp b, t_mem_E2 b⟩, by change (0 : Plane) + b = b; rw [zero_add]⟩
  have a0 : (!₂[1, 0] : Plane) ≠ 0 := fun h => by
    have := congrArg (fun v : Plane => v 0) h
    norm_num at this
  have notnormal : ¬ O.Normal := by
    intro n
    have r : (⟨(RulesMatrices.rot π).1, orth_le (RulesMatrices.rot π).2⟩ : euclid) ∈ O :=
      (RulesMatrices.rot π).2
    have := n.conj_mem _ r ⟨tp !₂[1, 0], t_mem_E2 _⟩
    exact (wit _ a0).2.2 this
  -- a half turn about `b` fixes only `b`
  have only (b c : Plane) (h : (half b).1 c = c) : c = b := by
    rw [half_apply, sub_eq_iff_eq_add, ← two_smul ℝ b, ← two_smul ℝ c] at h
    exact (smul_right_injective Plane (two_ne_zero' ℝ) h).symm
  have fixb (b : Plane) : (half b).1 b = b := by rw [half_apply]; abel
  refine ⟨fun f => ⟨fun h => ?_, ?_⟩, memO, wit, notnormal, conj, ⟨pts, fun g g' => ?_⟩, ?_⟩
  · exact ⟨⟨.ofBijective f (bijective h), h⟩, rfl⟩
  · rintro ⟨g, rfl⟩; exact g.2
  · constructor
    · intro e
      have m : half (g.1 0) ∈ O.map (MulAut.conj g).toMonoidHom := (conj _ _).2 (fixb _)
      rw [e, conj] at m
      exact (only _ _ m).symm
    · intro e
      ext h
      rw [conj, conj, e]
  · apply le_antisymm
    · intro g hg
      rw [memO]
      by_contra hb
      set b := g.1 0 with hbdef
      have f := fixb b
      rw [hbdef, ← mem_conj_iff, ← hbdef] at f
      have m : half b ∈ O := by
        have := (Subgroup.mem_normalizer_iff.1 hg (g⁻¹ * half b * g)).1 f
        have e : g * (g⁻¹ * half b * g) * g⁻¹ = half b := by group
        rwa [e] at this
      have z := (memO _).1 m
      exact hb (only b 0 z).symm
    · exact Subgroup.le_normalizer

/-- x.grp.linear.plane-isometries.06.solution -/
theorem iso06 :
    -- the key identity, and the other way round
    (∀ s ∈ orth, ∀ a, s * tp a = tp (s a) * s) ∧
    (∀ s ∈ orth, ∀ a, tp a * s = s * tp (s⁻¹ a)) ∧
    -- the two products are equal
    (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane)) =
      (orth : Set (Equiv.Perm Plane)) * (transl : Set (Equiv.Perm Plane)) ∧
    -- the example
    tp !₂[1, 0] * (RulesMatrices.rot (π / 2)).1 = (RulesMatrices.rot (π / 2)).1 * tp !₂[0, -1] ∧
    -- the product is a subgroup, and it is `E₂`
    (∃ P : Subgroup (Equiv.Perm Plane),
      (P : Set (Equiv.Perm Plane)) = (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane)) ∧
      P = euclid) := by
  have k1 : ∀ s ∈ orth, ∀ a, s * tp a = tp (s a) * s := fun s hs a => Conjugation.past hs a
  have k2 : ∀ s ∈ orth, ∀ a, tp a * s = s * tp (s⁻¹ a) := by
    intro s hs a
    rw [k1 s hs, show s (s⁻¹ a) = a from s.apply_symm_apply a]
  have eq : (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane)) =
      (orth : Set (Equiv.Perm Plane)) * (transl : Set (Equiv.Perm Plane)) := by
    ext g
    simp only [Set.mem_mul, SetLike.mem_coe]
    constructor
    · rintro ⟨n, hn, s, hs, rfl⟩
      obtain ⟨a, rfl⟩ := mem_transl.1 hn
      exact ⟨s, hs, _, tp_mem _, (k2 s hs a).symm⟩
    · rintro ⟨s, hs, n, hn, rfl⟩
      obtain ⟨a, rfl⟩ := mem_transl.1 hn
      exact ⟨_, tp_mem _, s, hs, (k1 s hs a).symm⟩
  have prodE : (euclid : Set (Equiv.Perm Plane)) =
      (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane)) := by
    ext g
    simp only [Set.mem_mul, SetLike.mem_coe]
    constructor
    · intro hg
      obtain ⟨s, hs, h⟩ := product hg
      exact ⟨_, tp_mem _, s, hs, h.symm⟩
    · rintro ⟨n, hn, s, hs, rfl⟩
      exact euclid.mul_mem (transl_le hn) (orth_le hs)
  -- a subgroup, from `HK = KH` alone
  have sub : ∃ P : Subgroup (Equiv.Perm Plane), (P : Set (Equiv.Perm Plane)) =
      (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane)) := by
    have closed : ∀ x ∈ (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane)),
        ∀ y ∈ (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane)),
        x * y ∈ (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane)) := by
      rintro _ ⟨n, hn, s, hs, rfl⟩ _ ⟨m, hm, r, hr, rfl⟩
      have sm : s * m ∈ (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane)) := by
        rw [eq]; exact Set.mul_mem_mul hs hm
      obtain ⟨m', hm', s', hs', e⟩ := sm
      refine ⟨n * m', transl.mul_mem hn hm', s' * r, orth.mul_mem hs' hr, ?_⟩
      dsimp only at e ⊢
      rw [mul_assoc n m', ← mul_assoc m', e]
      simp only [mul_assoc]
    refine ⟨
      { carrier := (transl : Set (Equiv.Perm Plane)) * (orth : Set (Equiv.Perm Plane))
        mul_mem' := fun hx hy => closed _ hx _ hy
        one_mem' := ⟨1, transl.one_mem, 1, orth.one_mem, mul_one 1⟩
        inv_mem' := ?_ }, rfl⟩
    rintro _ ⟨n, hn, s, hs, rfl⟩
    rw [eq]
    exact ⟨s⁻¹, orth.inv_mem hs, n⁻¹, transl.inv_mem hn, (mul_inv_rev n s).symm⟩
  obtain ⟨Q, hQ⟩ := sub
  refine ⟨k1, k2, eq, ?_, Q, hQ, SetLike.coe_injective (hQ.trans prodE.symm)⟩
  rw [k2 _ (RulesMatrices.rot (π / 2)).2]
  congr 2
  rw [Equiv.Perm.inv_eq_iff_eq]
  change _ = act (Rot (π / 2)) _
  apply plane_ext <;> simp [act_zero_coord, act_one_coord, Rot]

/-! ### The fraction of invertible matrices -/

/-- `∏_{j=1}^n (1 - x^j)`. -/
def P (x : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 - x ^ (j + 1))

lemma card_fraction (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (Nat.card {A : Matrix (Fin n) (Fin n) F // IsUnit A} : ℝ) /
      (Nat.card (Matrix (Fin n) (Fin n) F) : ℝ) = P (Fintype.card F : ℝ)⁻¹ n := by
  classical
  set q := Fintype.card F with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  have h1 : Nat.card {A : Matrix (Fin n) (Fin n) F // IsUnit A} = ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by
    rw [← Matrix.card_GL_field (𝔽 := F) n]
    exact Nat.card_congr
      { toFun := fun A => A.2.unit
        invFun := fun u => ⟨u.1, u.isUnit⟩
        left_inv := fun A => Subtype.ext A.2.unit_spec
        right_inv := fun u => Units.ext (IsUnit.unit_spec _) }
  have h2 : Nat.card (Matrix (Fin n) (Fin n) F) = ∏ _i : Fin n, q ^ n := by
    change Nat.card (Fin n → Fin n → F) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hq]
  have hq0 : (q : ℝ) ≠ 0 := by
    have : 0 < q := by omega
    positivity
  rw [h1, h2, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib, P,
    ← Fin.prod_univ_eq_prod_range (fun j => 1 - ((q : ℝ)⁻¹) ^ (j + 1)) n]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  have hi : (i : ℕ) ≤ n := i.2.le
  have hr : ((Fin.revPerm i : Fin n) : ℕ) + 1 = n - i := by
    rw [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [hr, Nat.cast_sub (Nat.pow_le_pow_right (by omega) hi), Nat.cast_pow, Nat.cast_pow,
    inv_pow]
  have : (q : ℝ) ^ n = q ^ (i : ℕ) * q ^ (n - i) := by rw [← pow_add]; congr 1; omega
  rw [this]
  field_simp

lemma factor_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) (j : ℕ) :
    0 < 1 - x ^ (j + 1) ∧ 1 - x ^ (j + 1) < 1 := by
  have a : x ^ (j + 1) < 1 := pow_lt_one₀ h0.le (by linarith) (by omega)
  have b : 0 < x ^ (j + 1) := pow_pos h0 _
  constructor <;> linarith

lemma P_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) (n : ℕ) : 0 < P x n :=
  Finset.prod_pos fun j _ => (factor_pos h0 h1 j).1

lemma P_succ (x : ℝ) (n : ℕ) : P x (n + 1) = P x n * (1 - x ^ (n + 1)) := by
  rw [P, P, Finset.prod_range_succ]

lemma P_strictAnti {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) : StrictAnti (P x) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [P_succ]
  exact mul_lt_of_lt_one_right (P_pos h0 h1 n) (factor_pos h0 h1 n).2

lemma weierstrass (a : ℕ → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (m : ℕ) :
    1 - ∑ i ∈ Finset.range m, a i ≤ ∏ i ∈ Finset.range m, (1 - a i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have s : 0 ≤ ∑ i ∈ Finset.range m, a i := Finset.sum_nonneg fun i _ => h0 i
    have := mul_le_mul_of_nonneg_right ih (sub_nonneg.2 (h1 m))
    nlinarith [mul_nonneg s (h0 m)]

/-- The tail after `N` factors. -/
lemma P_tail {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) (N m : ℕ) :
    P x N * (1 - x ^ (N + 1) / (1 - x)) ≤ P x (N + m) := by
  have split : P x (N + m) = P x N * ∏ i ∈ Finset.range m, (1 - x ^ (N + i + 1)) := by
    rw [P, P, Finset.prod_range_add]
  rw [split]
  refine mul_le_mul_of_nonneg_left ?_ (P_pos h0 h1 N).le
  have w := weierstrass (fun i => x ^ (N + i + 1)) (fun i => pow_nonneg h0.le _)
    (fun i => pow_le_one₀ h0.le (by linarith)) m
  refine le_trans ?_ w
  have e : ∑ i ∈ Finset.range m, x ^ (N + i + 1) = x ^ (N + 1) * ∑ i ∈ Finset.range m, x ^ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← pow_add]; congr 1; omega
  have g : ∑ i ∈ Finset.range m, x ^ i ≤ (1 - x)⁻¹ := by
    have hs := summable_geometric_of_lt_one h0.le (show x < 1 by linarith)
    rw [← tsum_geometric_of_lt_one h0.le (show x < 1 by linarith)]
    exact hs.sum_le_tsum _ fun i _ => pow_nonneg h0.le _
  rw [e, div_eq_mul_inv]
  have := mul_le_mul_of_nonneg_left g (pow_nonneg h0.le (N + 1))
  linarith

lemma P_lower {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) (n : ℕ) : 1 - x - x ^ 2 + x ^ 5 ≤ P x n := by
  have h := P_tail h0 h1 2 n
  have e : P x 2 * (1 - x ^ (2 + 1) / (1 - x)) = 1 - x - x ^ 2 + x ^ 5 := by
    have : (1 - x) ≠ 0 := by intro c; linarith
    simp only [P, Finset.prod_range_succ, Finset.prod_range_zero]
    field_simp
    ring
  rw [e] at h
  exact h.trans ((P_strictAnti h0 h1).antitone (by omega))

lemma P_limit {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    ∃ L, Filter.Tendsto (P x) Filter.atTop (nhds L) ∧ (∀ n, L ≤ P x n) ∧
      ∀ c, (∀ n, c ≤ P x n) → c ≤ L := by
  have b : BddBelow (Set.range (P x)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (P_pos h0 h1 n).le⟩
  exact ⟨⨅ n, P x n, tendsto_atTop_ciInf (P_strictAnti h0 h1).antitone b,
    fun n => ciInf_le b n, fun c hc => le_ciInf hc⟩

/-- x.grp.linear.order-of-gl.18.solution -/
theorem order18 :
    -- the fraction of invertible matrices is the product
    (∀ (F : Type) [Field F] [Fintype F] (n : ℕ),
      (Nat.card {A : Matrix (Fin n) (Fin n) F // IsUnit A} : ℝ) /
        (Nat.card (Matrix (Fin n) (Fin n) F) : ℝ) =
      ∏ j ∈ Finset.range n, (1 - (Fintype.card F : ℝ)⁻¹ ^ (j + 1))) ∧
    -- the data for q = 2
    (P (1 / 2) 1 = 1 / 2 ∧ P (1 / 2) 2 = 6 / 16 ∧ P (1 / 2) 3 = 168 / 512 ∧
      P (1 / 2) 4 = 20160 / 65536 ∧ |P (1 / 2) 5 - 0.298| < 0.0005 ∧
      |P (1 / 2) 7 - 0.291| < 0.0005) ∧
    -- for every q ≥ 2
    (∀ q : ℝ, 2 ≤ q →
      (∀ n, P q⁻¹ (n + 1) < P q⁻¹ n) ∧
      (∀ n, P q⁻¹ (n + 1) - P q⁻¹ (n + 2) < P q⁻¹ n - P q⁻¹ (n + 1)) ∧
      ∃ L, Filter.Tendsto (P q⁻¹) Filter.atTop (nhds L) ∧ 0 < L ∧
        1 - 1 / q - 1 / q ^ 2 + 1 / q ^ 5 ≤ L ∧ 1 - 1 / q - 1 / q ^ 2 ≤ L ∧ L ≤ 1 - 1 / q) ∧
    -- the limit for q = 2
    (∃ L, Filter.Tendsto (P (1 / 2)) Filter.atTop (nhds L) ∧ 9 / 32 ≤ L ∧ L ≤ 21 / 64 ∧
      |L - 0.2888| < 0.0001) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨fun F _ _ n => card_fraction F n, ?_, fun q hq => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [P, Finset.prod_range_succ, Finset.prod_range_zero]
    all_goals norm_num [abs_lt]
  · have h0 : 0 < q⁻¹ := by positivity
    have h1 : q⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hq
    refine ⟨fun n => P_strictAnti h0 h1 (by omega), fun n => ?_, ?_⟩
    · have d (m : ℕ) : P q⁻¹ m - P q⁻¹ (m + 1) = P q⁻¹ m * q⁻¹ ^ (m + 1) := by
        rw [P_succ]; ring
      rw [d, d]
      refine mul_lt_mul'' (P_strictAnti h0 h1 (by omega))
        (pow_lt_pow_right_of_lt_one₀ h0 (by linarith) (by omega))
        (P_pos h0 h1 _).le (pow_nonneg h0.le _)
    · obtain ⟨L, t, up, low⟩ := P_limit h0 h1
      have lb := low _ (P_lower h0 h1)
      have x2 : q⁻¹ ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ h0.le h1 2
        norm_num at this ⊢; linarith
      have x5 : 0 < q⁻¹ ^ 5 := pow_pos h0 _
      have e : 1 - 1 / q - 1 / q ^ 2 + 1 / q ^ 5 = 1 - q⁻¹ - q⁻¹ ^ 2 + q⁻¹ ^ 5 := by
        simp only [one_div, inv_pow]
      have e' : 1 - 1 / q - 1 / q ^ 2 = 1 - q⁻¹ - q⁻¹ ^ 2 := by
        simp only [one_div, inv_pow]
      refine ⟨L, t, by linarith, e ▸ lb, by rw [e']; linarith, ?_⟩
      have := up 1
      rw [one_div]
      simpa [P] using this
  · obtain ⟨L, t, up, low⟩ := P_limit h2 le_rfl
    have lb := low _ (P_lower h2 le_rfl)
    refine ⟨L, t, by norm_num at lb ⊢; linarith, ?_, ?_⟩
    · refine (up 3).trans (le_of_eq ?_)
      simp only [P, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
    · have hi := up 12
      have lo : P (1 / 2) 12 * (1 - (1 / 2) ^ (12 + 1) / (1 - 1 / 2)) ≤ L := by
        refine low _ fun n => ?_
        exact (P_tail h2 le_rfl 12 n).trans ((P_strictAnti h2 le_rfl).antitone (by omega))
      have v : P (1 / 2) 12 < 0.28887 ∧
          0.28871 < P (1 / 2) 12 * (1 - (1 / 2) ^ (12 + 1) / (1 - 1 / 2)) := by
        simp only [P, Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
      rw [abs_lt]
      constructor <;> norm_num at v lo hi ⊢ <;> linarith [v.1, v.2]

/-! ### The Gaussian binomial coefficient as a sum over partitions in a box -/

open Polynomial TauCeti

/-- The sequences `m ≥ l 1 ≥ ⋯ ≥ l k ≥ 0`. -/
def box (m k : ℕ) : Finset (Fin k → Fin (m + 1)) := Finset.univ.filter Antitone

noncomputable def S (m k : ℕ) : ℕ[X] := ∑ l ∈ box m k, X ^ (∑ i, (l i : ℕ))

lemma mem_box {m k : ℕ} {l : Fin k → Fin (m + 1)} : l ∈ box m k ↔ Antitone l := by
  simp [box]

lemma S_k_zero (m : ℕ) : S m 0 = 1 := by
  have : box m 0 = {fun i => 0} := by
    ext l; simp [mem_box, Subsingleton.antitone, funext_iff]
  simp [S, this]

lemma S_m_zero (k : ℕ) : S 0 k = 1 := by
  have : box 0 k = {fun _ => 0} := by
    ext l
    simp only [mem_box, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact Subsingleton.elim (α := Fin 1) _ _
    · rintro rfl; exact antitone_const
  simp [S, this]

lemma S_rec (m k : ℕ) : S (m + 1) (k + 1) = S (m + 1) k + X ^ (k + 1) * S m (k + 1) := by
  unfold S
  rw [← Finset.sum_filter_add_sum_filter_not (box (m + 1) (k + 1)) (fun l => l (Fin.last k) = 0)]
  congr 1
  · refine Finset.sum_bij' (fun l _ => l ∘ Fin.castSucc) (fun l _ => Fin.snoc l 0) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_filter, mem_box] at hl
      rw [mem_box]
      exact hl.1.comp_monotone Fin.strictMono_castSucc.monotone
    · intro l hl
      rw [mem_box] at hl
      rw [Finset.mem_filter, mem_box]
      refine ⟨fun i j h => ?_, Fin.snoc_last _ _⟩
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact Fin.zero_le _
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
        | cast i =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hl (Fin.castSucc_le_castSucc_iff.1 h)
    · intro l hl
      rw [Finset.mem_filter] at hl
      funext i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last, hl.2]
      | cast i => rw [Fin.snoc_castSucc]; rfl
    · intro l _
      funext i
      exact Fin.snoc_castSucc _ _ _
    · intro l hl
      rw [Finset.mem_filter] at hl
      congr 1
      rw [Fin.sum_univ_castSucc, hl.2]
      simp
  · rw [Finset.mul_sum]
    have pos (l : Fin (k + 1) → Fin (m + 2))
        (hl : l ∈ (box (m + 1) (k + 1)).filter (fun l => ¬ l (Fin.last k) = 0)) (i) : l i ≠ 0 := by
      rw [Finset.mem_filter, mem_box] at hl
      intro h
      have := hl.1 (Fin.le_last i)
      rw [h] at this
      exact hl.2 (le_antisymm this (Fin.zero_le _))
    refine Finset.sum_bij' (fun l hl i => (l i).pred (pos l hl i)) (fun l _ i => (l i).succ)
      ?_ ?_ ?_ ?_ ?_
    · intro l hl
      have hl' := hl
      rw [Finset.mem_filter, mem_box] at hl'
      rw [mem_box]
      intro i j h
      exact Fin.pred_le_pred_iff.2 (hl'.1 h)
    · intro l hl
      rw [mem_box] at hl
      rw [Finset.mem_filter, mem_box]
      exact ⟨fun i j h => Fin.succ_le_succ_iff.2 (hl h), Fin.succ_ne_zero _⟩
    · intro l hl
      funext i
      exact Fin.succ_pred _ _
    · intro l _
      funext i
      exact Fin.pred_succ _
    · intro l hl
      rw [← pow_add]
      congr 1
      have e (i : Fin (k + 1)) : (l i : ℕ) = ((l i).pred (pos l hl i) : ℕ) + 1 := by
        conv_lhs => rw [← Fin.succ_pred (l i) (pos l hl i)]
        rw [Fin.val_succ]
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib]
      simp [add_comm]

lemma gauss_eq_S (m k : ℕ) : gaussianPoly (m + k) k = S m k := by
  induction k generalizing m with
  | zero => rw [S_k_zero, gaussianPoly_zero_right]
  | succ k ih =>
    induction m with
    | zero => rw [Nat.zero_add, gaussianPoly_self, S_m_zero]
    | succ m ih' =>
      rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega, gaussianPoly_succ_succ, ih,
        show m + 1 + k = m + (k + 1) by omega, ih', S_rec]

/-- x.grp.linear.order-of-gl.19.solution -/
theorem order19 (n k : ℕ) (hk : k ≤ n) :
    -- the identity, for the Gaussian polynomial
    gaussianPoly n k = ∑ l ∈ box (n - k) k, X ^ (∑ i, (l i : ℕ)) ∧
    -- it counts subspaces over every finite field
    (∀ (F : Type) [Field F] [Fintype F],
      Nat.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} =
        ∑ l ∈ box (n - k) k, Fintype.card F ^ (∑ i, (l i : ℕ))) ∧
    -- the product formula with the denominators cleared
    (∑ l ∈ box (n - k) k, (X : ℤ[X]) ^ (∑ i, (l i : ℕ))) * (∏ i ∈ Finset.range k, (1 - X ^ (i + 1)))
      = ∏ i ∈ Finset.range k, (1 - X ^ (n - i)) ∧
    -- coefficients
    (∀ d, (gaussianPoly n k).coeff d =
      ((box (n - k) k).filter (fun l => ∑ i, (l i : ℕ) = d)).card) ∧
    -- value at 1
    ((box (n - k) k).card = n.choose k ∧ (gaussianPoly n k).eval 1 = n.choose k) ∧
    -- leading term
    ((gaussianPoly n k).natDegree = k * (n - k) ∧ (gaussianPoly n k).leadingCoeff = 1 ∧
      ∀ l ∈ box (n - k) k, ∑ i, (l i : ℕ) = k * (n - k) → ∀ i, (l i : ℕ) = n - k) ∧
    -- the example `n = 4`, `k = 2`
    (gaussianPoly 4 2 = 1 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 ∧
      gaussianPoly 4 2 = (X ^ 2 + 1) * (X ^ 2 + X + 1)) := by
  have main : gaussianPoly n k = S (n - k) k := by
    rw [← gauss_eq_S, Nat.sub_add_cancel hk]
  have coeff (d : ℕ) : (gaussianPoly n k).coeff d =
      ((box (n - k) k).filter (fun l => ∑ i, (l i : ℕ) = d)).card := by
    rw [main, S, Polynomial.finsetSum_coeff, Finset.card_filter]
    exact Finset.sum_congr rfl fun l _ => by simp [coeff_X_pow, eq_comm]
  have ev (q : ℕ) : (gaussianPoly n k).eval q = ∑ l ∈ box (n - k) k, q ^ (∑ i, (l i : ℕ)) := by
    rw [main, S, eval_finsetSum]; simp
  have gb (q : ℕ) : gaussianBinomial q n k = (gaussianPoly n k).eval q := by
    rw [gaussianBinomial_def, aeval_def, Algebra.algebraMap_self, eval₂_id]
  have one : (gaussianPoly n k).eval 1 = n.choose k := by
    rw [← gb, gaussianBinomial_one]; simp
  have top : ∀ l ∈ box (n - k) k, ∑ i, (l i : ℕ) = k * (n - k) → ∀ i, (l i : ℕ) = n - k := by
    intro l _ h i
    by_contra c
    have lt : ∑ j, (l j : ℕ) < ∑ _j : Fin k, (n - k) :=
      Finset.sum_lt_sum (fun j _ => Nat.lt_succ_iff.1 (l j).2)
        ⟨i, Finset.mem_univ _, lt_of_le_of_ne (Nat.lt_succ_iff.1 (l i).2) c⟩
    simp at lt
    omega
  have topc : (gaussianPoly n k).coeff (k * (n - k)) = 1 := by
    have : (box (n - k) k).filter (fun l => ∑ i, (l i : ℕ) = k * (n - k)) =
        {fun _ => Fin.last (n - k)} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hl, h⟩
        funext i
        exact Fin.ext (top l hl h i)
      · rintro rfl
        exact ⟨mem_box.2 antitone_const, by simp⟩
    rw [coeff, this]; simp
  have deg : (gaussianPoly n k).natDegree = k * (n - k) := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [topc]; exact one_ne_zero))
    rw [main, S]
    refine natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_X_pow_le _).trans ?_
    calc ∑ i, (l i : ℕ) ≤ ∑ _i : Fin k, (n - k) :=
          Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.1 (l j).2
      _ = k * (n - k) := by simp
  have ex : gaussianPoly 4 2 = 1 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 := by
    simp only [gaussianPoly_succ_succ, gaussianPoly_zero_succ, gaussianPoly_zero_right]
    ring
  refine ⟨main, fun F _ _ => ?_, ?_, coeff, ⟨?_, one⟩, ⟨deg, ?_, top⟩, ex, by rw [ex]; ring⟩
  · rw [card_submodule_finrank_eq_gaussianBinomial, Module.finrank_fin_fun, gb, ev]
  · have h := gaussianBinomial_mul_qPochhammer (X : ℤ[X]) n k
    rw [qPochhammer_self, ← map_gaussianPoly (Nat.castRingHom ℤ), main, S] at h
    simpa [Polynomial.map_sum] using h
  · have := ev 1
    rw [one] at this
    simpa using this.symm
  · rw [leadingCoeff, deg, topc]

end Arche.Lessons.Sol.L4.B29
