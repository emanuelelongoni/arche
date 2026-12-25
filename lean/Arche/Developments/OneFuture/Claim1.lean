import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.contract.picard.one-future`, stated in
the opening.
-/

open Set Filter Topology Function

/-- The film that waits until the time `c` and then begins to fill. -/
noncomputable def wait (c t : ℝ) : ℝ := if t ≤ c then 0 else (t - c) ^ 2

/-- The bucket that has the height `a` at the time `0` and runs out at the time `√a`. -/
noncomputable def bucket (a t : ℝ) : ℝ := if t ≤ √a then (√a - t) ^ 2 else 0

theorem moving (c t : ℝ) : HasDerivAt (fun z => (z - c) ^ 2) (2 * (t - c)) t := by
  simpa using ((hasDerivAt_id' t).sub_const c).fun_pow 2

theorem wait_after {c t : ℝ} (h : c ≤ t) : wait c t = (t - c) ^ 2 := by
  rcases h.eq_or_lt with rfl | h
  · simp [wait]
  · exact ite_eq_right h.not_ge

/-- After waiting, `2(t - c)` is `2√h`. -/
theorem speed_after {c t : ℝ} (h : c ≤ t) : 2 * √(wait c t) = 2 * (t - c) := by
  rw [wait_after h, Real.sqrt_sq (sub_nonneg.2 h)]

theorem wait_solves (c t : ℝ) : HasDerivAt (wait c) (2 * √(wait c t)) t := by
  have before {t : ℝ} (h : t ≤ c) : wait c t = 0 := ite_eq_left h
  rcases lt_trichotomy t c with h | rfl | h
  · rw [before h.le, Real.sqrt_zero, mul_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz using before (le_of_lt hz)
  · rw [speed_after le_rfl]
    have left : HasDerivWithinAt (wait t) (2 * (t - t)) (Iic t) t := by
      rw [sub_self, mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr (fun _ hz => before hz)
        (before le_rfl)
    have right : HasDerivWithinAt (wait t) (2 * (t - t)) (Ici t) t :=
      (moving t t).hasDerivWithinAt.congr (fun _ hz => wait_after hz) (wait_after le_rfl)
    simpa using left.union right
  · rw [speed_after h.le]
    apply (moving c t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz using wait_after (le_of_lt hz)

/-- The film played backwards obeys the law with the other sign. -/
theorem backwards {h : ℝ → ℝ} {k : ℝ} {s : Set ℝ} {t : ℝ}
    (H : HasDerivWithinAt h (k * √(h (-t))) s (-t)) :
    HasDerivWithinAt (fun t => h (-t)) (-k * √(h (-t))) (Neg.neg ⁻¹' s) t := by
  simpa [comp_def] using H.scomp t (hasDerivAt_neg' t).hasDerivWithinAt (mapsTo_preimage _ _)

/-- The bucket is a waiting film played backwards. -/
theorem bucket_eq (a : ℝ) : bucket a = fun t => wait (-√a) (-t) := by
  funext t
  rcases le_total t (√a) with h | h
  · rw [wait_after (neg_le_neg h), bucket, ite_eq_left h]; ring
  · rw [wait, ite_eq_left (neg_le_neg h), bucket]
    split_ifs with h'
    · rw [le_antisymm h h', sub_self]; norm_num
    · rfl

/-- The claim `m1`. -/
theorem certificate :
    -- the tea, for all times
    (∀ a t : ℝ, HasDerivAt (fun t => a * Real.exp (-t)) (-(a * Real.exp (-t))) t) ∧
    -- the bucket: it begins at `a`, it is empty from the time `√a` on, and it obeys the law
    (∀ a : ℝ, 0 ≤ a → bucket a 0 = a ∧ (∀ t, √a ≤ t → bucket a t = 0) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt (bucket a) (-2 * √(bucket a t)) (Ici 0) t) ∧
    -- the backward film may wait until any moment `c`
    (∀ c : ℝ, 0 ≤ c → wait c 0 = 0 ∧ ∀ t, HasDerivAt (wait c) (2 * √(wait c t)) t ∧
      (c ≤ t → HasDerivAt (wait c) (2 * (t - c)) t ∧ 2 * √(wait c t) = 2 * (t - c))) ∧
    -- or stay empty for ever
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) (2 * √0) t) ∧
    -- playing a film backwards, on any set of times
    (∀ (h : ℝ → ℝ) (s : Set ℝ), (∀ t ∈ s, HasDerivWithinAt h (-2 * √(h t)) s t) →
      ∀ t, -t ∈ s → HasDerivWithinAt (fun t => h (-t)) (2 * √(h (-t))) (Neg.neg ⁻¹' s) t) := by
  refine ⟨fun a t => ?_, fun a ha => ⟨?_, fun t ht => ?_, fun t _ => ?_⟩,
    fun c hc => ⟨ite_eq_left hc, fun t => ⟨wait_solves c t, fun h => ⟨?_, speed_after h⟩⟩⟩,
    fun t => by simpa using hasDerivAt_const t (0 : ℝ), fun h s H t ht => ?_⟩
  · simpa using (hasDerivAt_neg' t).exp.const_mul a
  · rw [bucket, ite_eq_left (Real.sqrt_nonneg a), sub_zero, Real.sq_sqrt ha]
  · rcases ht.eq_or_lt with rfl | h
    · simp [bucket]
    · exact ite_eq_right h.not_ge
  · rw [bucket_eq]
    exact (backwards (s := univ) (wait_solves _ (-t)).hasDerivWithinAt).mono (subset_univ _)
  · exact speed_after h ▸ wait_solves c t
  · simpa using backwards (H (-t) ht)

end Arche.Developments.OneFuture.Claim1
