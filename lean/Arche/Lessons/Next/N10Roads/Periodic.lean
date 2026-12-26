import Arche.Lessons.Next.N10Roads.SharedA

namespace Arche.Lessons.Next.N10Roads.Periodic
open Set Complex Filter SharedA
open Arche.Lessons.Curves.Curvature (U unit)
noncomputable section

variable {γ : ℝ → ℂ} {θ κ : ℝ → ℝ} {L : ℝ}

/-- The motion that turns directions by `α` and carries `p` to `q`. -/
def motion (α : ℝ) (p q : ℂ) (w : ℂ) : ℂ := U α * (w - p) + q

/-- Step 1: two roads with the same curvature, point and direction at `0` are equal. -/
lemma step1 (h : Road univ γ θ κ) (hc : Continuous κ) (hp : Function.Periodic κ L) (s : ℝ) :
    γ (s + L) = motion (∫ x in (0 : ℝ)..L, κ x) (γ 0) (γ L) (γ s) := by
  set α := ∫ x in (0 : ℝ)..L, κ x with hα
  have ha : θ L - θ 0 = α := h.angle hc 0 L
  have h1 : Road univ (fun s => γ (s + L)) (fun s => θ (s + L)) κ := by
    have := h.shift L
    rwa [show (fun s => κ (s + L)) = κ from funext hp] at this
  have h2 : Road univ (fun s => motion α (γ 0) (γ L) (γ s)) (fun s => α + θ s) κ := by
    refine ⟨fun s _ => ?_, fun s _ => ((h.a s).const_add α).hasDerivWithinAt⟩
    rw [U_add]
    exact ((((h.v s).sub_const _).const_mul _).add_const _).hasDerivWithinAt
  refine h1.unique h2 hc (by simp [motion]) ?_ s
  simp only [zero_add]
  rw [← ha]; congr 1; ring

/-- Step 2: a motion that turns directions by no multiple of `2π` has a fixed point. -/
lemma fixed {α : ℝ} (hα : ¬∃ k : ℤ, α = k * (2 * Real.pi)) (p q : ℂ) :
    ∃ z, ∀ w, motion α p q w = z + U α * (w - z) := by
  have h1 : 1 - U α ≠ 0 := sub_ne_zero.2 fun e => hα ((U_one α).1 e.symm)
  refine ⟨(q - U α * p) / (1 - U α), fun w => ?_⟩
  have : (1 - U α) * ((q - U α * p) / (1 - U α)) = q - U α * p := mul_div_cancel₀ _ h1
  unfold motion
  linear_combination -this

/-- The powers of a turn. -/
lemma iterate {α : ℝ} {z : ℂ} (hM : ∀ s, γ (s + L) = z + U α * (γ s - z)) (n : ℕ) (s : ℝ) :
    γ (s + n * L) = z + U (n * α) * (γ s - z) := by
  induction n with
  | zero => simp [U_zero]
  | succ n ih =>
    rw [show s + ((n + 1 : ℕ) : ℝ) * L = s + n * L + L by push_cast; ring, hM, ih,
      show ((n + 1 : ℕ) : ℝ) * α = α + n * α by push_cast; ring, U_add]
    ring

lemma bounded (h : Road univ γ θ κ) (hL : 0 < L) {α : ℝ} {z : ℂ}
    (hM : ∀ s, γ (s + L) = z + U α * (γ s - z)) : Bornology.IsBounded (range γ) := by
  have hper : Function.Periodic (fun s => ‖γ s - z‖) L := fun s => by
    simp only [hM, add_sub_cancel_left, norm_mul, unit, one_mul]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L)
    ((h.cont.sub continuous_const).norm (E := ℂ) (f := fun s => γ s - z)).continuousOn
  refine (Metric.isBounded_closedBall (x := z) (r := C)).subset ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ hL s
  rw [mem_closedBall_iff_norm]
  have := hC u (Ico_subset_Icc_self hu)
  simp only [norm_norm] at this
  exact e.trans_le this

/-- Step 2: the periods of a continuous function that is not constant are the multiples of one
number, so two periods have a common multiple. -/
lemma commensurable (hc : Continuous κ) (hn : ¬∃ c, ∀ s, κ s = c) (hL : 0 < L)
    (hp : Function.Periodic κ L) {P : ℝ} (hP : 0 < P) (hq : Function.Periodic κ P) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * P = b * L := by
  let G : AddSubgroup ℝ :=
    { carrier := {p | Function.Periodic κ p}
      add_mem' := fun ha hb => ha.add_period hb
      zero_mem' := fun s => by simp
      neg_mem' := fun ha => ha.neg }
  have hcl : IsClosed (G : Set ℝ) := by
    have : (G : Set ℝ) = ⋂ s, {p | κ (s + p) = κ s} := by
      ext p; simp [G, Function.Periodic]
    rw [this]
    exact isClosed_iInter fun s => isClosed_eq (by fun_prop) continuous_const
  have hne : ¬Dense (G : Set ℝ) := fun hd => hn ⟨κ 0, fun s => by
    have : s ∈ (G : Set ℝ) := by rw [← hcl.closure_eq]; exact hd s
    simpa using (show Function.Periodic κ s from this) 0⟩
  obtain ⟨g, hg⟩ := G.dense_or_isCyclic.resolve_left hne
  have mem {p : ℝ} (h : Function.Periodic κ p) : ∃ n : ℤ, (n : ℝ) * (g : ℝ) = p := by
    obtain ⟨n, hn⟩ := hg ⟨p, h⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  obtain ⟨m, hm⟩ := mem hp
  obtain ⟨n, hn'⟩ := mem hq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hL.ne hm
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn'; exact hP.ne hn'
  refine ⟨m.natAbs, n.natAbs, Int.natAbs_pos.2 hm0, Int.natAbs_pos.2 hn0, ?_⟩
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  nth_rewrite 1 [← abs_of_pos hP]
  nth_rewrite 1 [← abs_of_pos hL]
  rw [← hm, ← hn', abs_mul, abs_mul]; ring

lemma two_points (h : Road univ γ θ κ) (z : ℂ) : ∃ s, γ s ≠ z := by
  by_contra! e
  have d := h.v 0
  rw [show γ = fun _ => z from funext e] at d
  exact U_ne _ (d.unique (hasDerivAt_const _ _))

/-- Step 2: an irrational turn has no period. -/
lemma no_period (h : Road univ γ θ κ) (hc : Continuous κ) (hn : ¬∃ c, ∀ s, κ s = c)
    (hL : 0 < L) (hp : Function.Periodic κ L) {α : ℝ} {z : ℂ}
    (hM : ∀ s, γ (s + L) = z + U α * (γ s - z)) (hi : Irrational (α / (2 * Real.pi)))
    {P : ℝ} (hP : 0 < P) : ¬Function.Periodic γ P := by
  intro hq
  obtain ⟨a, b, -, hb, e⟩ := commensurable hc hn hL hp hP (h.curv_periodic hq)
  obtain ⟨s, hs⟩ := two_points h z
  have h1 : γ (s + b * L) = γ s := by rw [← e]; exact hq.nat_mul a s
  rw [iterate hM] at h1
  have h2 : U (b * α) = 1 :=
    mul_right_cancel₀ (sub_ne_zero.2 hs) (by linear_combination h1)
  obtain ⟨k, hk⟩ := (U_one _).1 h2
  have hb' : (b : ℝ) ≠ 0 := by positivity
  refine hi ⟨k / b, ?_⟩
  push_cast
  rw [div_eq_div_iff hb' (by positivity)]
  linarith

/-- Step 3: `γ (kL) = γ 0 + k v`. -/
lemma shifts {v : ℂ} (hM : ∀ s, γ (s + L) = γ s + v) (k : ℕ) :
    γ (k * L) = γ 0 + k * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * L = k * L + L by push_cast; ring, hM, ih]; push_cast; ring

lemma unbounded {v : ℂ} (hv : v ≠ 0) (hM : ∀ s, γ (s + L) = γ s + v) :
    ¬Bornology.IsBounded (range γ) := by
  intro hb
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + ‖γ 0‖) / ‖v‖)
  rw [div_lt_iff₀ (norm_pos_iff.2 hv)] at hk
  have h1 := hC _ ⟨k * L, rfl⟩
  have h2 : (k : ℂ) * v = γ (k * L) - γ 0 := by rw [shifts hM]; ring
  have h3 := norm_sub_le (γ (k * L)) (γ 0)
  rw [← h2, norm_mul, norm_natCast] at h3
  linarith

/-- geo.roads.periodic.proof. A road whose continuous curvature has the period `L`, with
`α = ∫₀ᴸ κ`: the three parts of the statement for one motion `M`. -/
theorem periodic (hL : 0 < L) (h : Road univ γ θ κ) (hc : Continuous κ)
    (hp : Function.Periodic κ L) {α : ℝ} (hα : α = ∫ x in (0 : ℝ)..L, κ x) :
    ∃ M : ℂ → ℂ,
      -- (a) `M` is a motion that turns directions by `α`
      ((∀ w w', M w' - M w = U α * (w' - w)) ∧ ∀ s, γ (s + L) = M (γ s)) ∧
      -- (b)
      ((¬∃ k : ℤ, α = k * (2 * Real.pi)) →
        (∃ z, ∀ w, M w = z + U α * (w - z)) ∧ Bornology.IsBounded (range γ) ∧
        (∀ (m : ℤ) (q : ℕ), 1 ≤ q → α / (2 * Real.pi) = m / q → Function.Periodic γ (q * L)) ∧
        (Irrational (α / (2 * Real.pi)) → (¬∃ c, ∀ s, κ s = c) →
          ∀ P, 0 < P → ¬Function.Periodic γ P)) ∧
      -- (c)
      ((∃ k : ℤ, α = k * (2 * Real.pi)) →
        (∀ w, M w = w + (γ L - γ 0)) ∧
        (γ L - γ 0 = 0 → Function.Periodic γ L) ∧
        (γ L - γ 0 ≠ 0 → ¬Bornology.IsBounded (range γ))) := by
  have hM : ∀ s, γ (s + L) = motion α (γ 0) (γ L) (γ s) := hα ▸ step1 h hc hp
  refine ⟨motion α (γ 0) (γ L), ⟨fun w w' => by unfold motion; ring, hM⟩, fun hk => ?_,
    fun hk => ?_⟩
  · obtain ⟨z, hz⟩ := fixed hk (γ 0) (γ L)
    have hM' : ∀ s, γ (s + L) = z + U α * (γ s - z) := fun s => (hM s).trans (hz _)
    refine ⟨⟨z, hz⟩, bounded h hL hM', fun m q hq e s => ?_, fun hi hn P hP =>
      no_period h hc hn hL hp hM' hi hP⟩
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have : U (q * α) = 1 := (U_one _).2 ⟨m, by
      rw [div_eq_div_iff (by positivity) hq'] at e; linarith⟩
    rw [iterate hM', this]; ring
  · have hs : ∀ w, motion α (γ 0) (γ L) w = w + (γ L - γ 0) := fun w => by
      unfold motion; rw [(U_one α).2 hk]; ring
    have hM' : ∀ s, γ (s + L) = γ s + (γ L - γ 0) := fun s => (hM s).trans (hs _)
    exact ⟨hs, fun hv s => by rw [hM', hv, add_zero], fun hv => unbounded hv hM'⟩

end
end Arche.Lessons.Next.N10Roads.Periodic
