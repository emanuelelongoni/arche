import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ASpaceFromItsRing.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.points.functions.a-space-from-its-ring`, stated in "An interval".
-/

open Set

/-- `1 - 2t` for `t ≤ 1/2`, and `0` elsewhere. -/
noncomputable def f₁ (t : ℝ) : ℝ := if t ≤ 1 / 2 then 1 - 2 * t else 0

/-- `1 - |4t - 2|` for `1/4 ≤ t ≤ 3/4`, and `0` elsewhere. -/
noncomputable def f₂ (t : ℝ) : ℝ := if 1 / 4 ≤ t ∧ t ≤ 3 / 4 then 1 - |4 * t - 2| else 0

/-- `2t - 1` for `t ≥ 1/2`, and `0` elsewhere. -/
noncomputable def f₃ (t : ℝ) : ℝ := if 1 / 2 ≤ t then 2 * t - 1 else 0

/-- The sum of the three squares. -/
noncomputable def h (t : ℝ) : ℝ := f₁ t ^ 2 + f₂ t ^ 2 + f₃ t ^ 2

theorem f₁_eq : f₁ = fun t => max (1 - 2 * t) 0 := by
  funext t
  unfold f₁
  split_ifs with c
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

theorem f₂_eq : f₂ = fun t => max (1 - |4 * t - 2|) 0 := by
  funext t
  have key : (1 / 4 ≤ t ∧ t ≤ 3 / 4) ↔ |4 * t - 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  unfold f₂
  split_ifs with c
  · exact (max_eq_left (by linarith [key.1 c])).symm
  · exact (max_eq_right (by linarith [not_le.1 (mt key.2 c)])).symm

theorem f₃_eq : f₃ = fun t => max (2 * t - 1) 0 := by
  funext t
  unfold f₃
  split_ifs with c
  · exact (max_eq_left (by linarith)).symm
  · exact (max_eq_right (by linarith)).symm

theorem none (t : ℝ) : ¬ (f₁ t = 0 ∧ f₂ t = 0 ∧ f₃ t = 0) := by
  rintro ⟨h1, h2, h3⟩
  rcases lt_trichotomy t (1 / 2) with c | c | c
  · rw [f₁, ite_eq_left c.le] at h1
    linarith
  · subst c
    norm_num [f₂] at h2
  · rw [f₃, ite_eq_left c.le] at h3
    linarith

theorem positive (t : ℝ) : 0 < h t := by
  have n := none t
  unfold h
  by_contra c
  have := sq_nonneg (f₁ t)
  have := sq_nonneg (f₂ t)
  have := sq_nonneg (f₃ t)
  exact n ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
    pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩

/-- The claim `m2`. The functions `F₁, F₂, F₃` are `f₁, f₂, f₃` as elements of the ring of the continuous functions on
`0 ≤ t ≤ 1`, and `G₁, G₂, G₃` are `f₁/h, f₂/h, f₃/h`. The last part is the conclusion of the page: an ideal that
contains the three functions is the whole ring. -/
theorem certificate :
    (Continuous f₁ ∧ Continuous f₂ ∧ Continuous f₃) ∧
    ((f₁ 1 = 0 ∧ f₂ 1 = 0) ∧ (f₂ 0 = 0 ∧ f₃ 0 = 0) ∧ (f₁ (1 / 2) = 0 ∧ f₃ (1 / 2) = 0)) ∧
    (¬ ∃ t ∈ Icc (0 : ℝ) 1, f₁ t = 0 ∧ f₂ t = 0 ∧ f₃ t = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < h t) ∧
    ∃ F₁ F₂ F₃ G₁ G₂ G₃ : C(Icc (0 : ℝ) 1, ℝ),
      (∀ t, F₁ t = f₁ t ∧ F₂ t = f₂ t ∧ F₃ t = f₃ t) ∧
      (∀ t, G₁ t = f₁ t / h t ∧ G₂ t = f₂ t / h t ∧ G₃ t = f₃ t / h t) ∧
      G₁ * F₁ + G₂ * F₂ + G₃ * F₃ = 1 ∧
      ∀ J : Ideal C(Icc (0 : ℝ) 1, ℝ), F₁ ∈ J → F₂ ∈ J → F₃ ∈ J → J = ⊤ := by
  have c1 : Continuous f₁ := by rw [f₁_eq]; fun_prop
  have c2 : Continuous f₂ := by rw [f₂_eq]; fun_prop
  have c3 : Continuous f₃ := by rw [f₃_eq]; fun_prop
  have ch : Continuous h := ((c1.pow 2).add (c2.pow 2)).add (c3.pow 2)
  have q {f : ℝ → ℝ} (c : Continuous f) : Continuous fun t : Icc (0 : ℝ) 1 => f t / h t :=
    (c.div ch fun t => (positive t).ne').comp continuous_subtypeVal
  have one : (⟨_, q c1⟩ * ⟨fun t => f₁ t, c1.comp continuous_subtypeVal⟩ +
      ⟨_, q c2⟩ * ⟨fun t => f₂ t, c2.comp continuous_subtypeVal⟩ +
      ⟨_, q c3⟩ * ⟨fun t => f₃ t, c3.comp continuous_subtypeVal⟩ : C(Icc (0 : ℝ) 1, ℝ)) = 1 := by
    ext t
    change f₁ t / h t * f₁ t + f₂ t / h t * f₂ t + f₃ t / h t * f₃ t = 1
    have p := (positive t).ne'
    field_simp
    rfl
  refine ⟨⟨c1, c2, c3⟩, by norm_num [f₁, f₂, f₃], fun ⟨t, _, ht⟩ => none t ht, fun t _ => positive t,
    _, _, _, _, _, _, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, one, fun J h1 h2 h3 => ?_⟩
  rw [Ideal.eq_top_iff_one, ← one]
  exact J.add_mem (J.add_mem (J.mul_mem_left _ h1) (J.mul_mem_left _ h2)) (J.mul_mem_left _ h3)

end Arche.Developments.ASpaceFromItsRing.Claim2
