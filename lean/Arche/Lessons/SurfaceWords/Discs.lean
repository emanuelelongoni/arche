import Mathlib

/-! The closed disc with a border that is divided into equal sides, and maps between discs that have
prescribed values on the border.

`circ k x` is the point of the border that one reaches after `x` of `k` equal sides, so the side number `i`
consists of the points `circ k (i + t)` with `0 ≤ t ≤ 1`. The main result `exists_homeo` says that every
convex compact set `C` in the plane with an interior point is a disc, by a homeomorphism that follows any
given simple parametrisation of the border of `C`. -/

open Set Topology Complex
namespace Arche.Lessons.SurfaceWords.Discs
noncomputable section

/-- The closed unit disc. -/
abbrev Disc : Type := Metric.closedBall (0 : ℂ) 1

/-- The point after `x` of `k` equal sides of the border. -/
def circ (k : ℕ) (x : ℝ) : Disc :=
  ⟨exp ((2 * Real.pi * x / k : ℝ) * I), by
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]⟩

lemma circ_val (k : ℕ) (x : ℝ) : (circ k x : ℂ) = exp ((2 * Real.pi * x / k : ℝ) * I) := rfl

@[fun_prop]
lemma continuous_circ (k : ℕ) : Continuous (circ k) := by unfold circ; fun_prop

lemma norm_circ (k : ℕ) (x : ℝ) : ‖(circ k x : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma circ_add (k : ℕ) (hk : 0 < k) (x : ℝ) : circ k (x + k) = circ k x := by
  apply Subtype.ext
  have : (k : ℝ) ≠ 0 := by positivity
  rw [circ_val, circ_val, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨1, ?_⟩
  have : (2 * Real.pi * (x + k) / k : ℝ) = 2 * Real.pi * x / k + 2 * Real.pi := by field_simp
  rw [this]; push_cast; ring

lemma circ_zero (k : ℕ) (hk : 0 < k) : circ k k = circ k 0 := by
  simpa using circ_add k hk 0

lemma circ_inj {k : ℕ} (hk : 0 < k) : InjOn (circ k) (Ico 0 (k : ℝ)) := by
  intro x hx y hy e
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e := congrArg Subtype.val e
  rw [circ_val, circ_val, Complex.exp_eq_exp_iff_exists_int] at e
  obtain ⟨n, hn⟩ := e
  have h : (2 * Real.pi * x / k : ℝ) = 2 * Real.pi * y / k + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h2 : x = y + n * k := by
    have := Real.pi_pos; field_simp at h; linarith
  have n0 : n = 0 := by
    have a1 : (n : ℝ) * k < 1 * k := by linarith [hx.2, hy.1]
    have a2 : (-1 : ℝ) * k < n * k := by linarith [hx.1, hy.2]
    have b1 := lt_of_mul_lt_mul_right a1 k0.le
    have b2 := lt_of_mul_lt_mul_right a2 k0.le
    have c1 : n < 1 := by exact_mod_cast b1
    have c2 : -1 < n := by exact_mod_cast b2
    omega
  rw [h2, n0]; simp

/-- Two quotient maps from the same space with the same fibres. -/
lemma same_fibres {P A B : Type*} [TopologicalSpace P] [TopologicalSpace A] [TopologicalSpace B]
    {q : P → A} {q' : P → B} (hq : IsQuotientMap q) (hq' : IsQuotientMap q')
    (h : ∀ p r, q p = q r ↔ q' p = q' r) : ∃ e : A ≃ₜ B, ∀ p, e (q p) = q' p := by
  let Q : C(P, A) := ⟨q, hq.continuous⟩
  let Q' : C(P, B) := ⟨q', hq'.continuous⟩
  have k1 : Function.FactorsThrough Q' Q := fun p r e => (h p r).mp e
  have k2 : Function.FactorsThrough Q Q' := fun p r e => (h p r).mpr e
  let f : C(A, B) := IsQuotientMap.lift (f := Q) hq Q' k1
  let g : C(B, A) := IsQuotientMap.lift (f := Q') hq' Q k2
  have hf (p) : f (q p) = q' p := DFunLike.congr_fun (IsQuotientMap.lift_comp (f := Q) hq Q' k1) p
  have hg (p) : g (q' p) = q p := DFunLike.congr_fun (IsQuotientMap.lift_comp (f := Q') hq' Q k2) p
  refine ⟨⟨⟨f, g, fun a => ?_, fun b => ?_⟩, f.continuous, g.continuous⟩, hf⟩
  · obtain ⟨p, rfl⟩ := hq.surjective a; rw [hf, hg]
  · obtain ⟨p, rfl⟩ := hq'.surjective b; rw [hg, hf]

/-- The rays from an interior point `c` of a convex compact set `C` to its border meet only in `c`, and
they fill `C`. -/
lemma rays {C : Set ℂ} (cv : Convex ℝ C) (cp : IsCompact C) {c : ℂ} (hc : c ∈ interior C) :
    (∀ p ∈ C, ∃ r ∈ Icc (0 : ℝ) 1, ∃ b ∈ frontier C, p = c + r • (b - c)) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ frontier C, ∀ b ∈ frontier C,
      c + r • (a - c) = c + s • (b - c) → r = s ∧ (r = 0 ∨ a = b)) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ b ∈ frontier C, c + r • (b - c) ∈ C) := by
  let h := Homeomorph.addLeft c
  let S := h ⁻¹' C
  have cl : IsClosed C := cp.isClosed
  have Scv : Convex ℝ S := cv.translate_preimage_right c
  have S0 : S ∈ 𝓝 (0 : ℂ) := by
    apply h.continuous.continuousAt.preimage_mem_nhds
    change C ∈ 𝓝 (c + 0)
    rw [add_zero]; exact mem_interior_iff_mem_nhds.mp hc
  have Scl : IsClosed S := cl.preimage h.continuous
  have Sb : Bornology.IsVonNBounded ℝ S := by
    rw [NormedSpace.isVonNBounded_iff]
    exact (h.isCompact_preimage.mpr cp).isBounded
  have fr (b : ℂ) : gauge S (b - c) = 1 ↔ b ∈ frontier C := by
    rw [gauge_eq_one_iff_mem_frontier Scv S0, ← h.preimage_frontier, mem_preimage]
    change c + (b - c) ∈ _ ↔ _
    rw [add_sub_cancel]
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · by_cases e : p = c
    · -- any point of the border will do
      have ne : C ≠ univ := fun e => by
        have := cp.isBounded; rw [e] at this
        exact NormedSpace.unbounded_univ ℝ ℂ this
      obtain ⟨b, hb⟩ : (frontier C).Nonempty :=
        nonempty_frontier_iff.mpr ⟨⟨c, interior_subset hc⟩, ne⟩
      exact ⟨0, by simp, b, hb, by simp [e]⟩
    · have pos : 0 < gauge S (p - c) := (gauge_pos (absorbent_nhds_zero S0) Sb).mpr (sub_ne_zero.mpr e)
      have le : gauge S (p - c) ≤ 1 := gauge_le_one_of_mem (by
        change c + (p - c) ∈ C; rwa [add_sub_cancel])
      refine ⟨_, ⟨pos.le, le⟩, c + (gauge S (p - c))⁻¹ • (p - c), ?_, ?_⟩
      · rw [← fr, add_sub_cancel_left, gauge_smul_of_nonneg (inv_nonneg.mpr pos.le), smul_eq_mul,
          inv_mul_cancel₀ pos.ne']
      · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ pos.ne', one_smul, add_sub_cancel]
  · intro r hr s hs a ha b hb e
    have e := add_left_cancel e
    have g := congrArg (gauge S) e
    rw [gauge_smul_of_nonneg hr.1, gauge_smul_of_nonneg hs.1, (fr a).mpr ha, (fr b).mpr hb] at g
    simp only [smul_eq_mul, mul_one] at g
    refine ⟨g, or_iff_not_imp_left.mpr fun r0 => ?_⟩
    rw [← g] at e
    exact sub_left_injective (smul_right_injective ℂ r0 e)
  · intro r hr b hb
    have := cv (interior_subset hc) (cl.frontier_subset hb) (sub_nonneg.mpr hr.2) hr.1 (by ring)
    convert this using 1
    module

lemma frontier_disc : frontier (Metric.closedBall (0 : ℂ) 1) = Metric.sphere 0 1 :=
  frontier_closedBall _ one_ne_zero

/-- Every point of norm 1 is a point `circ k x`. -/
lemma circ_surj {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ x ∈ Icc 0 (k : ℝ), (circ k x : ℂ) = z := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have pi := Real.pi_pos
  have key (x : ℝ) (e : 2 * Real.pi * x / k = arg z ∨ 2 * Real.pi * x / k = arg z + 2 * Real.pi) :
      (circ k x : ℂ) = z := by
    have hz' : exp ((arg z : ℝ) * I) = z := by
      have := Complex.norm_mul_exp_arg_mul_I z; rwa [hz, ofReal_one, one_mul] at this
    rw [circ_val]
    rcases e with e | e
    · rw [e, hz']
    · rw [e, ofReal_add, add_mul, exp_add, hz']
      have : exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by push_cast; exact exp_two_pi_mul_I
      rw [this, mul_one]
  rcases le_or_gt 0 (arg z) with h | h
  · refine ⟨k * arg z / (2 * Real.pi), ⟨by positivity, ?_⟩, key _ (Or.inl (by field_simp))⟩
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [arg_le_pi z]) k0.le
  · refine ⟨k * (arg z + 2 * Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, key _ (Or.inr (by field_simp))⟩
    · have : 0 ≤ arg z + 2 * Real.pi := by linarith [neg_pi_lt_arg z]
      positivity
    · rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) k0.le

/-- A convex compact set with an interior point is a disc, and the homeomorphism can be chosen such that
the `k` sides of the disc follow a given parametrisation `β` of the border. -/
theorem exists_homeo {C : Set ℂ} (cv : Convex ℝ C) (cp : IsCompact C) {c : ℂ} (hc : c ∈ interior C)
    {k : ℕ} (hk : 0 < k) {β : ℝ → ℂ} (cont : Continuous β)
    (maps : ∀ x ∈ Icc 0 (k : ℝ), β x ∈ frontier C)
    (onto : ∀ b ∈ frontier C, ∃ x ∈ Icc 0 (k : ℝ), β x = b)
    (inj : InjOn β (Ico 0 (k : ℝ))) (closed : β k = β 0) :
    ∃ e : Disc ≃ₜ C, ∀ x ∈ Icc 0 (k : ℝ), (e (circ k x) : ℂ) = β x := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have dint : (0 : ℂ) ∈ interior (Metric.closedBall (0 : ℂ) 1) := by
    rw [interior_closedBall _ one_ne_zero]; simp
  obtain ⟨d1, d2, d3⟩ := rays (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _) dint
  obtain ⟨c1, c2, c3⟩ := rays cv cp hc
  have cf (x : ℝ) : (circ k x : ℂ) ∈ frontier (Metric.closedBall (0 : ℂ) 1) := by
    rw [frontier_disc]; simp [norm_circ]
  let q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) k → Disc := fun p => ⟨0 + p.1.1 • ((circ k p.2.1 : ℂ) - 0), d3 _ p.1.2 _ (cf _)⟩
  let q' : Icc (0 : ℝ) 1 × Icc (0 : ℝ) k → C := fun p => ⟨c + p.1.1 • (β p.2.1 - c), c3 _ p.1.2 _ (maps _ p.2.2)⟩
  have cq : Continuous q := by
    apply Continuous.subtype_mk
    fun_prop
  have cq' : Continuous q' := by
    apply Continuous.subtype_mk
    fun_prop
  have sq : Function.Surjective q := by
    rintro ⟨p, hp⟩
    obtain ⟨r, hr, b, hb, e⟩ := d1 p hp
    obtain ⟨x, hx, rfl⟩ := circ_surj hk (z := b) (by rw [frontier_disc] at hb; simpa using hb)
    exact ⟨(⟨r, hr⟩, ⟨x, hx⟩), Subtype.ext e.symm⟩
  have sq' : Function.Surjective q' := by
    rintro ⟨p, hp⟩
    obtain ⟨r, hr, b, hb, e⟩ := c1 p hp
    obtain ⟨x, hx, rfl⟩ := onto b hb
    exact ⟨(⟨r, hr⟩, ⟨x, hx⟩), Subtype.ext e.symm⟩
  -- Both parametrisations identify only the two ends.
  have ends {γ : ℝ → ℂ} (i : InjOn γ (Ico 0 (k : ℝ))) (cl : γ k = γ 0) {x y : ℝ}
      (hx : x ∈ Icc 0 (k : ℝ)) (hy : y ∈ Icc 0 (k : ℝ)) :
      γ x = γ y ↔ x = y ∨ (x = 0 ∧ y = k) ∨ (x = k ∧ y = 0) := by
    constructor
    · intro e
      rcases hx.2.eq_or_lt with rfl | hx'
      · rcases hy.2.eq_or_lt with rfl | hy'
        · exact Or.inl rfl
        · rw [cl] at e
          exact Or.inr (Or.inr ⟨rfl, (i ⟨le_rfl, k0⟩ ⟨hy.1, hy'⟩ e).symm⟩)
      · rcases hy.2.eq_or_lt with rfl | hy'
        · rw [cl] at e
          exact Or.inr (Or.inl ⟨i ⟨hx.1, hx'⟩ ⟨le_rfl, k0⟩ e, rfl⟩)
        · exact Or.inl (i ⟨hx.1, hx'⟩ ⟨hy.1, hy'⟩ e)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [rfl, cl.symm, cl]
  have icirc : InjOn (fun x => (circ k x : ℂ)) (Ico 0 (k : ℝ)) :=
    fun x hx y hy e => circ_inj hk hx hy (Subtype.ext e)
  have same {x y : ℝ} (hx : x ∈ Icc 0 (k : ℝ)) (hy : y ∈ Icc 0 (k : ℝ)) :
      (circ k x : ℂ) = circ k y ↔ β x = β y := by
    rw [ends inj closed hx hy, ← ends icirc (congrArg Subtype.val (circ_zero k hk)) hx hy]
  have : CompactSpace C := isCompact_iff_compactSpace.mp cp
  obtain ⟨e, he⟩ := same_fibres (cq.isClosedMap.isQuotientMap cq sq)
    (cq'.isClosedMap.isQuotientMap cq' sq') (by
      rintro ⟨⟨r, hr⟩, ⟨x, hx⟩⟩ ⟨⟨s, hs⟩, ⟨y, hy⟩⟩
      constructor
      · intro e
        obtain ⟨rfl, h⟩ := d2 r hr s hs _ (cf x) _ (cf y) (congrArg Subtype.val e)
        apply Subtype.ext
        change c + r • (β x - c) = c + r • (β y - c)
        rcases h with rfl | h
        · simp
        · rw [(same hx hy).mp h]
      · intro e
        obtain ⟨rfl, h⟩ := c2 r hr s hs _ (maps x hx) _ (maps y hy) (congrArg Subtype.val e)
        apply Subtype.ext
        change (0 : ℂ) + r • ((circ k x : ℂ) - 0) = 0 + r • ((circ k y : ℂ) - 0)
        rcases h with rfl | h
        · simp
        · rw [(same hx hy).mpr h])
  refine ⟨e, fun x hx => ?_⟩
  have := he (⟨1, by simp⟩, ⟨x, hx⟩)
  have q1 : q (⟨1, by simp⟩, ⟨x, hx⟩) = circ k x := Subtype.ext (by simp [q])
  rw [q1] at this
  rw [this]; simp [q']

end
end Arche.Lessons.SurfaceWords.Discs
