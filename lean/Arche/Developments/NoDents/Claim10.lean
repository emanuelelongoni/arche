import Arche.Lessons.First.W5Near.UnitBall

set_option autoImplicit false

namespace Arche.Developments.NoDents.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.near.unit-ball.no-dents`, stated in the problem
"A length from your own shape". The proof is that of the text.

`UnitBall.two` is the usual length `√(x² + y²)` in the plane, and `UnitBall.ball N` is the set of
all `v` with `N v ≤ 1`.
-/

open Arche.Lessons.First.W5Near
open NormMetric (IsNorm)
open UnitBall (two two_isNorm ball)
open scoped Pointwise

/-- Two numbers `≥ 0` with the same upper bounds `r > 0` are equal. -/
theorem eq_of_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ r > 0, a ≤ r ↔ b ≤ r) : a = b :=
  le_antisymm (le_of_forall_pos_le_add fun ε hε => (h _ (by linarith)).2 (by linarith))
    (le_of_forall_pos_le_add fun ε hε => (h _ (by linarith)).1 (by linarith))

/-- For a norm and `r > 0` we have `v/r` in the unit ball exactly if `N v ≤ r`. -/
theorem mem_ball_iff {N : ℝ × ℝ → ℝ} (hN : IsNorm ℝ N) {r : ℝ} (hr : 0 < r) (v : ℝ × ℝ) :
    r⁻¹ • v ∈ ball N ↔ N v ≤ r := by
  simpa using UnitBall.mem_ball_iff hN.smul hr v

section
variable {B : Set (ℝ × ℝ)}

/-- All `r > 0` with `v/r` in `B`. -/
def factors (B : Set (ℝ × ℝ)) (v : ℝ × ℝ) : Set ℝ := {r | 0 < r ∧ r⁻¹ • v ∈ B}

open Classical in
/-- `0` for `v = 0`, and `sInf` of the factors for `v ≠ 0`, which is their greatest lower bound if there are
any. By `length_isLeast` it is the smallest factor of `v ≠ 0` if `B` is closed, bounded and contains a disc
around `0`. -/
noncomputable def length (B : Set (ℝ × ℝ)) (v : ℝ × ℝ) : ℝ :=
  if v = 0 then 0 else sInf (factors B v)

/-- For `v ≠ 0` there are such `r`, because `B` contains a disc of positive radius around `0`. -/
theorem factors_nonempty {ρ : ℝ} (hρ : 0 < ρ) (hd : ∀ v, two v ≤ ρ → v ∈ B) {v : ℝ × ℝ}
    (hv : v ≠ 0) : (factors B v).Nonempty := by
  have p := two_isNorm.pos hv
  refine ⟨two v / ρ, by positivity, hd _ (le_of_eq ?_)⟩
  rw [two_isNorm.smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- They are at least `|v|/R`, because `B` lies in the disc of radius `R`. For `v ≠ 0` this is positive. -/
theorem factors_bound {R : ℝ} (hR : 0 < R) (hb : ∀ v ∈ B, two v ≤ R) {v : ℝ × ℝ} {r : ℝ}
    (hr : r ∈ factors B v) : two v / R ≤ r := by
  have := hb _ hr.2
  rw [two_isNorm.smul, Real.norm_of_nonneg (inv_nonneg.2 hr.1.le), inv_mul_le_iff₀ hr.1] at this
  rwa [div_le_iff₀ hR]

/-- For `v ≠ 0` there are factors, and they have a positive lower bound. Because `B` is closed, `v` divided by
their greatest lower bound is in `B` too, so this bound is the smallest factor. -/
theorem length_isLeast (hc : IsClosed B) {ρ R : ℝ} (hρ : 0 < ρ) (hd : ∀ v, two v ≤ ρ → v ∈ B)
    (hR : 0 < R) (hb : ∀ v ∈ B, two v ≤ R) {v : ℝ × ℝ} (hv : v ≠ 0) :
    IsLeast (factors B v) (length B v) := by
  rw [length, ite_eq_right hv]
  have ne := factors_nonempty hρ hd hv
  have bdd : BddBelow (factors B v) := ⟨_, fun r hr => factors_bound hR hb hr⟩
  have pos : 0 < sInf (factors B v) :=
    (div_pos (two_isNorm.pos hv) hR).trans_le (le_csInf ne fun r hr => factors_bound hR hb hr)
  refine ⟨⟨pos, ?_⟩, fun r hr => csInf_le bdd hr⟩
  have cont : ContinuousAt (fun r : ℝ => r⁻¹ • v) (sInf (factors B v)) :=
    (continuousAt_inv₀ pos.ne').smul continuousAt_const
  have := cont.continuousWithinAt.mem_closure (csInf_mem_closure ne bdd)
    (fun r (hr : r ∈ factors B v) => hr.2)
  rwa [hc.closure_eq] at this

/-- For `r > 0` we have `N(v) ≤ r` exactly if `v/r` is in `B`. If `r` is one of the factors, so is
each larger one, because `B` is convex and contains `0`. -/
theorem length_le_iff (hconv : Convex ℝ B) (h0 : (0 : ℝ × ℝ) ∈ B)
    (hl : ∀ v, v ≠ 0 → IsLeast (factors B v) (length B v)) {r : ℝ} (hr : 0 < r) (v : ℝ × ℝ) :
    length B v ≤ r ↔ r⁻¹ • v ∈ B := by
  by_cases hv : v = 0
  · simp [hv, length, hr.le, h0]
  obtain ⟨⟨pos, mem⟩, low⟩ := hl v hv
  refine ⟨fun h => ?_, fun h => low ⟨hr, h⟩⟩
  have q : length B v / r ≤ 1 := (div_le_one hr).2 h
  have := hconv mem h0 (by positivity : 0 ≤ length B v / r) (sub_nonneg.2 q) (by ring)
  rw [smul_zero, add_zero, smul_smul] at this
  convert this using 2
  field_simp

end

/-- The claim `m10`. -/
theorem certificate (B : Set (ℝ × ℝ))
    -- `B` is convex, closed, bounded, not changed by a half-turn, and contains a disc round `0`
    (hconv : Convex ℝ B) (hclosed : IsClosed B) (hbounded : ∃ R : ℝ, ∀ v ∈ B, two v ≤ R)
    (hturn : -B = B) (hdisc : ∃ ρ > 0, ∀ v : ℝ × ℝ, two v ≤ ρ → v ∈ B) :
    -- there is exactly one norm with this unit ball
    (∃! N : ℝ × ℝ → ℝ, IsNorm ℝ N ∧ {v | N v ≤ 1} = B) ∧
    -- and its value for `v ≠ 0` is the least `r > 0` with `v/r` in `B`
    ∀ N : ℝ × ℝ → ℝ, IsNorm ℝ N → {v | N v ≤ 1} = B →
      ∀ v, v ≠ 0 → IsLeast {r : ℝ | 0 < r ∧ r⁻¹ • v ∈ B} (N v) := by
  obtain ⟨R, hR⟩ := hbounded
  obtain ⟨ρ, hρ, hd⟩ := hdisc
  have h0 : (0 : ℝ × ℝ) ∈ B := hd 0 (by rw [two_isNorm.zero]; exact hρ.le)
  have hR' : ∀ v ∈ B, two v ≤ max R 1 := fun v hv => (hR v hv).trans (le_max_left _ _)
  have least : ∀ v, v ≠ 0 → IsLeast (factors B v) (length B v) := fun v hv =>
    length_isLeast hclosed hρ hd (lt_max_of_lt_right one_pos) hR' hv
  have key : ∀ {r : ℝ}, 0 < r → ∀ v, length B v ≤ r ↔ r⁻¹ • v ∈ B :=
    fun hr v => length_le_iff hconv h0 least hr v
  have turn : ∀ v, -v ∈ B ↔ v ∈ B := fun v => by rw [← Set.mem_neg, hturn]
  have nonneg : ∀ v, 0 ≤ length B v := fun v => by
    by_cases hv : v = 0
    · simp [hv, length]
    · exact (least v hv).1.1.le
  have zero : ∀ v, length B v = 0 → v = 0 := fun v h => by
    by_contra hv
    exact (least v hv).1.1.ne' h
  have smul : ∀ (t : ℝ) v, length B (t • v) = ‖t‖ * length B v := fun t v => by
    by_cases ht : t = 0
    · simp [ht, length]
    have pt : 0 < |t| := abs_pos.2 ht
    rw [Real.norm_eq_abs]
    refine eq_of_bounds (nonneg _) (mul_nonneg pt.le (nonneg _)) fun r hr => ?_
    rw [key hr, mul_comm, ← le_div_iff₀ pt, key (div_pos hr pt), inv_div, smul_smul]
    rcases abs_choice t with e | e
    · rw [e, inv_mul_eq_div]
    · rw [e, ← turn, ← neg_smul, inv_mul_eq_div, neg_div]
  have hball : ball (length B) = B := by
    ext v
    change length B v ≤ 1 ↔ _
    rw [key one_pos, inv_one, one_smul]
  have norm : IsNorm ℝ (length B) := by
    refine (UnitBall.unitBall (𝕜 := ℝ) (length B) nonneg zero smul).1.2 ?_
    rw [hball]
    intro v hv w hw s s0 s1
    simpa using hconv hv hw (sub_nonneg.2 s1) s0 (by ring)
  -- the unit ball determines the norm
  have unique : ∀ N : ℝ × ℝ → ℝ, IsNorm ℝ N → {v | N v ≤ 1} = B → N = length B := by
    intro N hN hB
    funext v
    refine eq_of_bounds (hN.nonneg v) (nonneg v) fun r hr => ?_
    rw [key hr, ← mem_ball_iff hN hr]
    change _ ∈ {v | N v ≤ 1} ↔ _
    rw [hB]
  refine ⟨⟨length B, ⟨norm, hball⟩, fun N hN => unique N hN.1 hN.2⟩, fun N hN hB v hv => ?_⟩
  rw [unique N hN hB]
  exact least v hv

end Arche.Developments.NoDents.Claim10
