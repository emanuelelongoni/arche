import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth2.Stones
open Metric Real

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Stone := ℝ × E

/-- Superposition of inverse-square accelerations, evaluated away from the stones. -/
def field (G : ℝ) (L : List Stone) (x : E) : E :=
  (L.map fun s => (G*s.1/‖s.2-x‖^3) • (s.2-x)).sum

def inside (c : E) (r : ℝ) (L : List Stone) : ℝ :=
  (L.map fun s => if dist s.2 c < r then s.1 else 0).sum

abbrev Flux := E → ℝ → (E → E) → ℝ

/-- The two inputs from the reading. No stone may lie on the surface. -/
structure Gauss (G : ℝ) (Φ : Flux) : Prop where
  point : ∀ (c : E) (r : ℝ), 0 < r → ∀ s : Stone, dist s.2 c ≠ r →
    Φ c r (field G [s]) = 4*π*G * (if dist s.2 c < r then s.1 else 0)
  add : ∀ (c : E) (r : ℝ), 0 < r → ∀ (s : Stone) (L : List Stone),
    (∀ u ∈ s :: L, dist u.2 c ≠ r) →
    Φ c r (field G (s :: L)) = Φ c r (field G [s]) + Φ c r (field G L)

variable {G : ℝ} {Φ : Flux}

lemma Gauss.total (h : Gauss G Φ) {c : E} {r : ℝ} (hr : 0 < r)
    {L : List Stone} (off : ∀ u ∈ L, dist u.2 c ≠ r) :
    Φ c r (field G L) = 4*π*G * inside c r L := by
  induction L with
  | nil =>
    have e := h.add c r hr (1,c) [] (by simp [hr.ne])
    simp [inside] at *
    linarith
  | cons s L ih =>
    rw [h.add c r hr s L off, h.point c r hr s (off s (by simp)),
      ih (fun u hu => off u (List.mem_cons_of_mem _ hu))]
    simp [inside, mul_add]

theorem flux_of_stones (h : Gauss G Φ) (c : E) {r : ℝ} (hr : 0 < r) :
    (∀ p : E, dist p c < r → Φ c r (field G [(3,p)]) = 4*π*G*3) ∧
    (∀ q : E, r < dist q c → Φ c r (field G [(7,q)]) = 0) ∧
    (∀ p q w : E, dist p c < r → dist q c < r → r < dist w c →
      Φ c r (field G [(1,p),(4,q),(9,w)]) = 4*π*G*5) := by
  refine ⟨fun p hp => ?_, fun q hq => ?_, fun p q w hp hq hw => ?_⟩
  · rw [h.point c r hr (3,p) hp.ne, ite_eq_left hp]
  · rw [h.point c r hr (7,q) hq.ne', ite_eq_right hq.not_gt, mul_zero]
  · rw [h.total (c := c) (L := [(1,p),(4,q),(9,w)]) hr (by simp [hp.ne,hq.ne,hw.ne'])]
    norm_num [inside,hp,hq,hw.not_gt]

def axis (i : Fin 3) : E := EuclideanSpace.single i 1

@[simp] lemma axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

def mountain : List Stone := [(1,(2:ℝ) • axis 0)]
def pair : List Stone := [(1,(2:ℝ) • axis 0),(1,(4:ℝ) • axis 1)]

def centre (L : List Stone) : E :=
  ((L.map Prod.fst).sum)⁻¹ • (L.map fun s => s.1 • s.2).sum

lemma near_far (hg : 0 < G) : ‖field G mountain (axis 0)‖ = G ∧
    ‖field G mountain (-axis 0)‖ = G/9 := by
  have e : (2:ℝ) • axis 0 - axis 0 = axis 0 := by module
  have f : (2:ℝ) • axis 0 - -axis 0 = (3:ℝ) • axis 0 := by module
  simp only [field, mountain, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e, f, norm_smul, axis_norm]
  norm_num [abs_of_pos hg]
  ring

lemma off_direction (hg : 0 < G) : ¬ ∃ t : ℝ, field G pair 0 = t • (centre pair - 0) := by
  rintro ⟨t,ht⟩
  have a := congrArg (fun y : E => y 0) ht
  have b := congrArg (fun y : E => y 1) ht
  norm_num [field,pair,centre,norm_smul,axis,EuclideanSpace.single,PiLp.norm_single,
    PiLp.single_apply] at a b
  linarith

lemma no_zero (hg : 0 < G) (x : E) (hx : x ∈ sphere (0 : E) 1) :
    field G mountain x ≠ 0 := by
  have e : (2:ℝ) • axis 0 - x ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h] at hx
    norm_num [norm_smul] at hx
  simp only [field, mountain, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact smul_ne_zero (div_ne_zero (mul_ne_zero hg.ne' one_ne_zero)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr e))) e

theorem needs_symmetry (hg : 0 < G) (h : Gauss G Φ) :
    (∀ (M f : ℝ), f = 4*π*G*M → M = 0 → f = 0) ∧
    (∀ (c : E) (r : ℝ) (L : List Stone), 0 < r → (∀ s ∈ L, dist s.2 c ≠ r) →
      inside c r L = 0 → Φ c r (field G L) = 0) ∧
    (∀ s ∈ mountain, 1 < dist s.2 0) ∧ inside 0 1 mountain = 0 ∧
    Φ 0 1 (field G mountain) = 0 ∧
    axis 0 ∈ sphere (0 : E) 1 ∧ -axis 0 ∈ sphere (0 : E) 1 ∧
    (∀ x ∈ sphere (0 : E) 1, field G mountain x ≠ 0) ∧
    ‖field G mountain (axis 0)‖ ≠ ‖field G mountain (-axis 0)‖ ∧
    (∀ s ∈ pair, s.2 ≠ 0) ∧ centre pair ≠ 0 ∧
    ¬ ∃ t : ℝ, field G pair 0 = t • (centre pair - 0) := by
  have far : ∀ s ∈ mountain, 1 < dist s.2 0 := by norm_num [mountain,norm_smul]
  have none : inside 0 1 mountain = 0 := by norm_num [inside,mountain,norm_smul]
  obtain ⟨a,b⟩ := near_far hg
  refine ⟨fun M f hM e => by rw [hM,e,mul_zero],
    fun c r L hr off e => by rw [h.total hr off,e,mul_zero], far, none, ?_,
    by simp, by simp, no_zero hg, ?_, ?_, ?_, off_direction hg⟩
  · rw [h.total (by norm_num : (0 : ℝ) < 1) (fun s hs => (far s hs).ne'), none, mul_zero]
  · rw [a,b]
    linarith
  · intro s hs
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> apply norm_pos_iff.mp <;> norm_num [norm_smul]
  · intro e
    have a0 := congrArg (fun y : E => y 0) e
    norm_num [centre,pair,axis,EuclideanSpace.single,PiLp.single_apply] at a0

end Arche.Lessons.Astra.ClaimsDevAnaFluxShellAppleAndEarth2.Stones
