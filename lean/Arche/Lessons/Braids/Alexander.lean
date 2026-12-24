import Arche.Lessons.Braids.AlexanderAxis
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Every link is a closed braid -/

namespace Arche.Lessons.Braids.Alexander

open Links AlexanderAxis Topology

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Axis E)

/-! ### Step 3: one wrong side -/

lemma crs_pt (P Q : E) (t₁ t₂ : ℝ) : crs a (pt P Q t₁) (pt P Q t₂) = (t₂ - t₁) * crs a P Q := by
  have h (t : ℝ) : pt P Q t - a.A = (1 - t) • (P - a.A) + t • (Q - a.A) := by unfold pt; module
  unfold crs
  rw [h, h]
  simp only [map_add, map_smul, smul_eq_mul]; ring

/-- `P'C` and `CQ'` are positive if `P'Q'` is negative. -/
lemma crs_top (P Q : E) (t₁ t₂ h : ℝ) :
    crs a (pt P Q t₁) (top a P Q t₁ t₂ h) = -(1 / 2) * crs a (pt P Q t₁) (pt P Q t₂) ∧
      crs a (top a P Q t₁ t₂ h) (pt P Q t₂) = -(1 / 2) * crs a (pt P Q t₁) (pt P Q t₂) := by
  have h : top a P Q t₁ t₂ h - a.A =
      (2 * h) • a.w - (1 / 2 : ℝ) • ((pt P Q t₁ - a.A) + (pt P Q t₂ - a.A)) := by
    unfold top; module
  unfold crs
  rw [h]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, a.xw, a.yw]
  constructor <;> ring

/-- The replacement of one piece. -/
lemma replace_piece {S : Set (E × E)} (hS : IsLink S) {P Q : E} (hD : crs a P Q < 0) {t₁ t₂ h : ℝ}
    (lt : t₁ < t₂) (hs : (pt P Q t₁, pt P Q t₂) ∈ S) (hc : Clean a S P Q t₁ t₂ h) :
    Elementary S (replace S (pt P Q t₁) (pt P Q t₂) (top a P Q t₁ t₂ h)) ∧
      0 < crs a (pt P Q t₁) (top a P Q t₁ t₂ h) ∧ 0 < crs a (top a P Q t₁ t₂ h) (pt P Q t₂) := by
  have nd : NonDeg (pt P Q t₁) (pt P Q t₂) (top a P Q t₁ t₂ h) := by
    intro r s e
    obtain ⟨h1, h2, -⟩ := coef a hD.ne (α := -r * (t₂ - t₁) - s * ((1 - t₁) + (2 - t₁ - t₂) / 2))
      (β := r * (t₂ - t₁) - s * (t₁ + (t₁ + t₂) / 2)) (γ := s * 2 * h)
      (α' := 0) (β' := 0) (γ' := 0) e (by unfold top pt; module)
    have hs : s = 0 := by linear_combination -(1 / 2) * h1 - (1 / 2) * h2
    rw [hs] at h2
    exact ⟨(mul_eq_zero.1 (by linarith : r * (t₂ - t₁) = 0)).resolve_right (by linarith), hs⟩
  obtain ⟨l, f⟩ := forward hS hs nd hc
  have neg : crs a (pt P Q t₁) (pt P Q t₂) < 0 := by
    rw [crs_pt]; exact mul_neg_of_pos_of_neg (by linarith) hD
  obtain ⟨c1, c2⟩ := crs_top a P Q t₁ t₂ h
  exact ⟨⟨hS, l, Or.inl f⟩, by rw [c1]; linarith, by rw [c2]; linarith⟩

/-- Replace the pieces of `PQ` one after the other, beginning with the piece number `i` of `N`. For each
piece there are infinitely many suitable points `O` of the axis, so the planes of the triangles can be
chosen different. -/
lemma replace_from {P Q : E} (hD : crs a P Q < 0) (N : ℕ) : ∀ (m i : ℕ), i + m + 1 = N →
    ∀ S : Set (E × E), IsLink S → (pt P Q (i / N), Q) ∈ S →
    (∀ j : ℕ, i ≤ j → j < N → {h | Clean a S P Q (j / N) ((j + 1) / N) h}.Infinite) →
    ∃ S', IsLink S' ∧ Relation.ReflTransGen Elementary S S' ∧
      ∀ b ∈ S', (b ∈ S ∧ b ≠ (pt P Q (i / N), Q)) ∨ 0 < crs a b.1 b.2 := by
  have pt1 : pt P Q 1 = Q := by unfold pt; module
  intro m
  induction m with
  | zero =>
    intro i hi S hS hs hc
    have Np : (0 : ℝ) < N := by have : 0 < N := by omega
                                exact_mod_cast this
    have e1 : ((i : ℝ) + 1) / N = 1 := by
      rw [div_eq_one_iff_eq Np.ne']; exact_mod_cast (by omega : i + 1 = N)
    obtain ⟨h, hh⟩ := (hc i le_rfl (by omega)).nonempty
    have hh : Clean a S P Q (i / N) ((i + 1) / N) h := hh
    obtain ⟨el, p1, p2⟩ := replace_piece a hS hD (by gcongr; linarith) (by rwa [e1, pt1]) hh
    refine ⟨_, el.2.1, .single el, ?_⟩
    rintro b (⟨hb, ne⟩ | rfl | rfl)
    · exact Or.inl ⟨hb, by rwa [e1, pt1] at ne⟩
    · exact Or.inr p1
    · exact Or.inr p2
  | succ m ih =>
    intro i hi S hS hs hc
    have Np : (0 : ℝ) < N := by have : 0 < N := by omega
                                exact_mod_cast this
    have iN : (i : ℝ) + 1 < N := by exact_mod_cast (by omega : i + 1 < N)
    have lt : (i : ℝ) / N < (i + 1) / N := by gcongr; linarith
    have lt1 : ((i : ℝ) + 1) / N < 1 := by rwa [div_lt_one Np]
    set t₁ : ℝ := i / N with ht₁
    set t₂ : ℝ := (i + 1) / N with ht₂
    -- divide `PQ` at the next point
    have cU : crs a (pt P Q t₁) Q ≠ 0 := by
      have := crs_pt a P Q t₁ 1
      rw [pt1] at this; rw [this]
      exact mul_ne_zero (by linarith) hD.ne
    obtain ⟨C, nd, cl⟩ := thin a hS hs cU
    have d0 : 0 < 1 - t₁ := by linarith
    obtain ⟨l3, r3⟩ := divide hS hs nd cl (τ := (t₂ - t₁) / (1 - t₁))
      (div_pos (by linarith) d0) (by rw [div_lt_one d0]; linarith)
    have eX : (1 - (t₂ - t₁) / (1 - t₁)) • pt P Q t₁ + ((t₂ - t₁) / (1 - t₁)) • Q = pt P Q t₂ := by
      have : (t₂ - t₁) / (1 - t₁) * (1 - t₁) = t₂ - t₁ := div_mul_cancel₀ _ d0.ne'
      set τ := (t₂ - t₁) / (1 - t₁)
      have : t₂ = t₁ + τ * (1 - t₁) := by linarith
      rw [this]; unfold pt; module
    rw [eX] at l3 r3
    set S₃ := replace S (pt P Q t₁) Q (pt P Q t₂) with hS₃
    have sub (b) (hb : b ∈ S₃) (z) (hz : z ∈ segment ℝ b.1 b.2) :
        ∃ b' ∈ S, z ∈ segment ℝ b'.1 b'.2 := by
      rcases hb with ⟨hb, -⟩ | rfl | rfl
      · exact ⟨b, hb, hz⟩
      all_goals
        refine ⟨_, hs, ?_⟩
        have conv := convex_segment (𝕜 := ℝ) (pt P Q t₁) Q
        have mid : pt P Q t₂ ∈ segment ℝ (pt P Q t₁) Q := mem_seg.2
          ⟨(t₂ - t₁) / (1 - t₁), (div_pos (by linarith) d0).le, by
            rw [div_le_one d0]; linarith, eX.symm⟩
      · exact conv.segment_subset (left_mem_segment ℝ _ _) mid hz
      · exact conv.segment_subset mid (right_mem_segment ℝ _ _) hz
    have hc3 (j : ℕ) (hj : i ≤ j) (jN : j < N) :
        {h | Clean a S₃ P Q (j / N) ((j + 1) / N) h}.Infinite := by
      refine (hc j hj jN).mono fun h hh b hb z hz ht => ?_
      obtain ⟨b', hb', hz'⟩ := sub b hb z hz
      exact hh b' hb' z hz' ht
    -- replace the first piece
    obtain ⟨h, hh⟩ := (hc3 i le_rfl (by omega)).nonempty
    obtain ⟨el, p1, p2⟩ := replace_piece a l3 hD lt (Or.inr (Or.inl rfl)) hh
    set S₄ := replace S₃ (pt P Q t₁) (pt P Q t₂) (top a P Q t₁ t₂ h) with hS₄
    have mem : (pt P Q ((i + 1 : ℕ) / N), Q) ∈ S₄ := by
      rw [Nat.cast_add, Nat.cast_one]
      refine Or.inl ⟨Or.inr (Or.inr rfl), fun e => ?_⟩
      have e : pt P Q t₂ = pt P Q t₁ := congrArg Prod.fst e
      have := crs_pt a P Q t₁ t₂
      rw [e, crs_pt, sub_self, zero_mul] at this
      exact absurd this.symm (mul_ne_zero (by linarith) hD.ne)
    obtain ⟨S', l', r', h'⟩ := ih (i + 1) (by omega) S₄ el.2.1 mem (by
      intro j hj jN
      -- the new sides are in the plane of the first triangle; choose another plane
      refine ((hc3 j (by omega) jN).sdiff (Set.finite_singleton h)).mono ?_
      rintro h₁ ⟨hh₁, ne⟩ b hb z hz ht
      have new (hz' : Tri (pt P Q t₁) (pt P Q t₂) (top a P Q t₁ t₂ h) z) :
          z ∈ segment ℝ (pt P Q (j / N)) (pt P Q ((j + 1) / N)) := by
        obtain ⟨β, γ, b0, g0, bg, e⟩ := hz'
        obtain ⟨β', γ', b0', g0', bg', e'⟩ := ht
        have k : z - a.A = z - a.A := rfl
        nth_rw 1 [e] at k
        rw [e', tri_plane, tri_plane] at k
        obtain ⟨h1, h2, h3⟩ := coef a hD.ne k rfl
        have gg : γ = γ' := by linear_combination -(1 / 2) * h1 - (1 / 2) * h2
        have : γ' * (h₁ - h) = 0 := by rw [gg] at h3; linear_combination -(1 / 2) * h3
        have g : γ' = 0 := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 ne)
        exact mem_seg.2 ⟨β', b0', by linarith, by rw [e', g]; module⟩
      rcases hb with ⟨hb, -⟩ | rfl | rfl
      · exact hh₁ b hb z hz ht
      · obtain ⟨s, s0, s1, e⟩ := mem_seg.1 hz
        exact new ⟨0, s, le_rfl, s0, by linarith, by rw [e]; module⟩
      · obtain ⟨s, s0, s1, e⟩ := mem_seg.1 hz
        exact new ⟨s, 1 - s, s0, by linarith, by linarith, by rw [e]; module⟩)
    refine ⟨S', l', (r3.tail el).trans r', fun b hb => ?_⟩
    rcases h' b hb with ⟨hb, ne⟩ | pos
    · rcases hb with ⟨⟨hb, ne'⟩ | rfl | rfl, k⟩ | rfl | rfl
      · exact Or.inl ⟨hb, ne'⟩
      · exact absurd rfl k
      · exact absurd (by rw [Nat.cast_add, Nat.cast_one]) ne
      · exact Or.inr p1
      · exact Or.inr p2
    · exact Or.inr pos

/-- Step 3: a negative side can be replaced by finitely many positive sides. -/
lemma replace_side {S : Set (E × E)} (hS : IsLink S) (hc : ∀ b ∈ S, crs a b.1 b.2 ≠ 0) {P Q : E}
    (hPQ : (P, Q) ∈ S) (hD : crs a P Q < 0) :
    ∃ S', IsLink S' ∧ Relation.ReflTransGen Elementary S S' ∧
      ∀ b ∈ S', (b ∈ S ∧ b ≠ (P, Q)) ∨ 0 < crs a b.1 b.2 := by
  -- compactness of `PQ`
  have loc (t : Set.Icc (0 : ℝ) 1) : ∃ h₀ δ : ℝ, 0 < δ ∧ ∀ t₁ t₂ h : ℝ, dist t₁ t < δ →
      dist t₂ t < δ → dist h h₀ < δ → Clean a S P Q t₁ t₂ h := by
    obtain ⟨h₀, ev⟩ := local_clean a hS hc hPQ t t.2.1 t.2.2
    obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
    refine ⟨h₀, δ, d0, fun t₁ t₂ h h1 h2 h3 => hδ (y := ((t₁, t₂), h)) ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt (max_lt h1 h2) h3
  choose h₀ δ d0 hδ using loc
  obtain ⟨ε, e0, hε⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun t : Set.Icc (0 : ℝ) 1 => Metric.ball (t : ℝ) (δ t)) (fun _ => Metric.isOpen_ball)
    (fun t ht => Set.mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (d0 _)⟩)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt e0
  have start : pt P Q ((0 : ℕ) / (M + 1 : ℕ)) = P := by
    rw [Nat.cast_zero, zero_div]; unfold pt; module
  obtain ⟨S', h1, h2, h3⟩ := replace_from a hD (M + 1) M 0 (by omega) S hS (by rwa [start]) (by
    intro j _ jN
    have Np : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    have j1 : (j : ℝ) ≤ (M + 1 : ℕ) := by exact_mod_cast jN.le
    obtain ⟨t, ht⟩ := hε (j / (M + 1 : ℕ)) ⟨by positivity, by rwa [div_le_one Np]⟩
    have b1 : dist ((j : ℝ) / (M + 1 : ℕ)) t < δ t := ht (Metric.mem_ball_self e0)
    have near : ((j : ℝ) + 1) / (M + 1 : ℕ) ∈ Metric.ball ((j : ℝ) / (M + 1 : ℕ)) ε := by
      have e : ((j : ℝ) + 1) / (M + 1 : ℕ) - j / (M + 1 : ℕ) = 1 / (M + 1) := by
        rw [← sub_div, add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
      rw [Metric.mem_ball, Real.dist_eq, e, abs_of_pos (by positivity)]
      exact hM
    have b2 : dist (((j : ℝ) + 1) / (M + 1 : ℕ)) t < δ t := ht near
    refine (Set.Ioo_infinite (a := h₀ t) (b := h₀ t + δ t) (by linarith [d0 t])).mono ?_
    rintro h ⟨k1, k2⟩
    refine hδ t _ _ h b1 b2 ?_
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  rw [start] at h3
  exact ⟨S', h1, h2, h3⟩

/-! ### Step 4: all wrong sides -/

lemma all_positive (k : ℕ) (S : Set (E × E)) (hS : IsLink S) (hc : ∀ b ∈ S, crs a b.1 b.2 ≠ 0)
    (hk : {b ∈ S | crs a b.1 b.2 < 0}.ncard = k) :
    ∃ S', IsLink S' ∧ Relation.ReflTransGen Elementary S S' ∧ ∀ b ∈ S', 0 < crs a b.1 b.2 := by
  induction k using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases h : ∃ b ∈ S, crs a b.1 b.2 < 0
    · obtain ⟨⟨P, Q⟩, hb, neg⟩ := h
      obtain ⟨S₁, l1, r1, h1⟩ := replace_side a hS hc hb neg
      have less : {b ∈ S₁ | crs a b.1 b.2 < 0}.ncard < k := by
        rw [← hk]
        refine Set.ncard_lt_ncard ⟨?_, fun q => ?_⟩ (hS.finite.subset (Set.sep_subset _ _))
        · rintro b ⟨hb, n⟩
          rcases h1 b hb with q | q
          · exact ⟨q.1, n⟩
          · exact absurd q n.not_gt
        · have := q (⟨hb, neg⟩ : (P, Q) ∈ {b ∈ S | crs a b.1 b.2 < 0})
          rcases h1 _ this.1 with r | r
          · exact r.2 rfl
          · exact absurd r neg.not_gt
      obtain ⟨S₂, l2, r2, h2⟩ := ih _ less S₁ l1 (fun b hb => by
        rcases h1 b hb with q | q
        exacts [hc b q.1, q.ne']) rfl
      exact ⟨S₂, l2, r1.trans r2, h2⟩
    · push Not at h
      exact ⟨S, hS, .refl, fun b hb => lt_of_le_of_ne (h b hb) (hc b hb).symm⟩

end

/-! ### The angle around the axis -/

/-- Space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

open scoped InnerProductSpace

/-- The segment from `P` to `Q` runs around the axis `A + ℝw` in the positive direction: along the
segment the point has the polar coordinates `ρ > 0` and `θ` in the plane of the unit vectors `u, v`,
which are orthogonal to the axis, and the angle `θ` is continuous and strictly increasing. -/
def RunsPositively (A u v P Q : Space) : Prop :=
  ∃ θ ρ : ℝ → ℝ, ContinuousOn θ (Set.Icc 0 1) ∧ StrictMonoOn θ (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ρ t ∧
      ⟪u, (1 - t) • P + t • Q - A⟫_ℝ = ρ t * Real.cos (θ t) ∧
      ⟪v, (1 - t) • P + t • Q - A⟫_ℝ = ρ t * Real.sin (θ t)

/-- A closed braid: there is a straight line `A + ℝw` that does not meet the link, such that every side
runs around it in the positive direction. The positive direction is the one from `u` to `v`, where
`u, v, w` are orthonormal. -/
def IsClosedBraid (S : Set (Space × Space)) : Prop :=
  ∃ A u v w : Space, Orthonormal ℝ ![u, v, w] ∧ (∀ z ∈ carrier S, ∀ h : ℝ, z ≠ A + h • w) ∧
    ∀ b ∈ S, RunsPositively A u v b.1 b.2

/-- If the determinant of two plane vectors is positive, the angle increases along their segment. -/
lemma angle {p₁ p₂ q₁ q₂ : ℝ} (hD : 0 < p₁ * q₂ - p₂ * q₁) :
    ∃ θ ρ : ℝ → ℝ, ContinuousOn θ (Set.Icc 0 1) ∧ StrictMonoOn θ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ρ t ∧ (1 - t) * p₁ + t * q₁ = ρ t * Real.cos (θ t) ∧
        (1 - t) * p₂ + t * q₂ = ρ t * Real.sin (θ t) := by
  let z : ℂ := ⟨p₁, p₂⟩
  let k : ℂ := ⟨q₁, q₂⟩
  have z0 : z ≠ 0 := by
    intro e
    have h1 : p₁ = 0 := congrArg Complex.re e
    have h2 : p₂ = 0 := congrArg Complex.im e
    rw [h1, h2] at hD; simp at hD
  have N0 : 0 < Complex.normSq z := Complex.normSq_pos.2 z0
  let κ := k / z
  have kim : 0 < κ.im := by
    have : κ.im = (p₁ * q₂ - p₂ * q₁) / Complex.normSq z := by
      simp only [κ, Complex.div_im, z, k]; ring
    rw [this]; exact div_pos hD N0
  let g (t : ℝ) : ℂ := 1 + (t : ℂ) * (κ - 1)
  have gre (t : ℝ) : (g t).re = 1 + t * (κ.re - 1) := by simp [g]
  have gim (t : ℝ) : (g t).im = t * κ.im := by simp [g]
  have slit (t : ℝ) (ht : 0 ≤ t) : g t ∈ Complex.slitPlane := by
    rcases ht.eq_or_lt with rfl | h
    · exact Or.inl (by rw [gre]; norm_num)
    · exact Or.inr (by rw [gim]; positivity)
  have g0 (t : ℝ) (ht : 0 ≤ t) : g t ≠ 0 := Complex.slitPlane_ne_zero (slit t ht)
  have zg (t : ℝ) : z * g t = ⟨(1 - t) * p₁ + t * q₁, (1 - t) * p₂ + t * q₂⟩ := by
    have : z * g t = (1 - t) * z + t * k := by
      simp only [g, κ]; field_simp; ring
    rw [this]
    apply Complex.ext <;> simp [z, k]
  refine ⟨fun t => z.arg + (g t).arg, fun t => ‖z‖ * ‖g t‖, ?_, ?_, ?_⟩
  · refine continuousOn_const.add fun t ht => ?_
    have : ContinuousAt (fun t => (g t).arg) t :=
      (Complex.continuousAt_arg (slit t ht.1)).comp (by simp only [g]; fun_prop)
    exact this.continuousWithinAt
  · intro s hs t ht st
    -- the sine of the difference of the angles is positive
    have ns := norm_pos_iff.2 (g0 s hs.1)
    have nt := norm_pos_iff.2 (g0 t ht.1)
    have h1 := Complex.norm_mul_cos_arg (g s)
    have h2 := Complex.norm_mul_sin_arg (g s)
    have h3 := Complex.norm_mul_cos_arg (g t)
    have h4 := Complex.norm_mul_sin_arg (g t)
    have pos : 0 < Real.sin ((g t).arg - (g s).arg) := by
      have : ‖g s‖ * ‖g t‖ * Real.sin ((g t).arg - (g s).arg) = (t - s) * κ.im := by
        rw [Real.sin_sub]
        calc _ = (‖g t‖ * Real.sin (g t).arg) * (‖g s‖ * Real.cos (g s).arg) -
            (‖g t‖ * Real.cos (g t).arg) * (‖g s‖ * Real.sin (g s).arg) := by ring
          _ = _ := by rw [h1, h2, h3, h4, gre, gre, gim, gim]; ring
      have h5 : 0 < (t - s) * κ.im := mul_pos (by linarith) kim
      rw [← this] at h5
      exact (mul_pos_iff_of_pos_left (mul_pos ns nt)).1 h5
    have a1 : 0 ≤ (g t).arg := Complex.arg_nonneg_iff.2 (by
      rw [gim]; exact mul_nonneg ht.1 kim.le)
    have a2 := Complex.arg_le_pi (g s)
    by_contra le
    simp only [not_lt] at le
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := (g t).arg - (g s).arg) (by linarith)
      (by linarith)
    linarith
  · intro t ht
    refine ⟨mul_pos (norm_pos_iff.2 z0) (norm_pos_iff.2 (g0 t ht.1)), ?_⟩
    have h1 := Complex.norm_mul_cos_arg z
    have h2 := Complex.norm_mul_sin_arg z
    have h3 := Complex.norm_mul_cos_arg (g t)
    have h4 := Complex.norm_mul_sin_arg (g t)
    have re := congrArg Complex.re (zg t)
    have im := congrArg Complex.im (zg t)
    simp only [Complex.mul_re, Complex.mul_im] at re im
    constructor
    · rw [← re, Real.cos_add, ← h1, ← h2, ← h3, ← h4]; ring
    · rw [← im, Real.sin_add, ← h1, ← h2, ← h3, ← h4]; ring

/-! ### Step 1: the position of the axis -/

lemma exists_axis (S : Set (Space × Space)) (hS : IsLink S) :
    ∃ (a : Axis Space) (u v : Space), Orthonormal ℝ ![u, v, a.w] ∧ (∀ z, a.x z = ⟪u, z⟫_ℝ) ∧
      (∀ z, a.y z = ⟪v, z⟫_ℝ) ∧ ∀ b ∈ S, crs a b.1 b.2 ≠ 0 := by
  -- a direction `(0, s, 1)` that is parallel to no side
  have dir (b) (hb : b ∈ S) : {s : ℝ | (b.2 - b.1) 0 = 0 ∧
      (b.2 - b.1) 1 = s * (b.2 - b.1) 2}.Finite := by
    refine Set.Subsingleton.finite ?_
    rintro s ⟨h0, h1⟩ s' ⟨-, h1'⟩
    have h2 : (b.2 - b.1) 2 ≠ 0 := by
      intro h2
      rw [h2, mul_zero] at h1
      apply hS.ne b hb
      symm
      rw [← sub_eq_zero]
      ext i
      fin_cases i
      exacts [h0, h1, h2]
    exact mul_right_cancel₀ h2 (h1.symm.trans h1')
  obtain ⟨s, hs⟩ := (hS.finite.biUnion dir).exists_notMem
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq] at hs
  let r := Real.sqrt (1 + s ^ 2)
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have rr : r * r = 1 + s ^ 2 := Real.mul_self_sqrt (by positivity)
  let u : Space := !₂[1, 0, 0]
  let v : Space := !₂[0, 1 / r, -s / r]
  let w : Space := !₂[0, s / r, 1 / r]
  have iu (z : Space) : ⟪u, z⟫_ℝ = z 0 := by simp [u, PiLp.inner_apply, Fin.sum_univ_three]
  have iv (z : Space) : ⟪v, z⟫_ℝ = (z 1 - s * z 2) / r := by
    simp [v, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have iw (z : Space) : ⟪w, z⟫_ℝ = (s * z 1 + z 2) / r := by
    simp [w, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have on : Orthonormal ℝ ![u, v, w] := by
    have uu : ⟪u, u⟫_ℝ = 1 := by rw [iu]; simp [u]
    have vv : ⟪v, v⟫_ℝ = 1 := by
      rw [iv]; simp only [v]; simp; field_simp; nlinarith
    have ww : ⟪w, w⟫_ℝ = 1 := by
      rw [iw]; simp only [w]; simp; field_simp; nlinarith
    have uv : ⟪u, v⟫_ℝ = 0 := by rw [iu]; simp [v]
    have uw : ⟪u, w⟫_ℝ = 0 := by rw [iu]; simp [w]
    have vw : ⟪v, w⟫_ℝ = 0 := by rw [iv]; simp only [w]; simp; left; ring
    have unit (z : Space) (h : ⟪z, z⟫_ℝ = 1) : ‖z‖ = 1 := by
      have := real_inner_self_eq_norm_sq z
      nlinarith [norm_nonneg z]
    constructor
    · intro i
      fin_cases i
      exacts [unit u uu, unit v vv, unit w ww]
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl ne
        | exact uv | exact uw | exact vw
        | exact (real_inner_comm _ _).trans uv
        | exact (real_inner_comm _ _).trans uw
        | exact (real_inner_comm _ _).trans vw
  have w0 : w ≠ 0 := by
    intro e
    have := on.norm_eq_one 2
    simp [e] at this
  -- a point `τu + τ²v` such that the axis is outside finitely many planes
  have pos (b) (hb : b ∈ S) : {τ : ℝ | ⟪u, b.1⟫_ℝ * ⟪v, b.2⟫_ℝ - ⟪v, b.1⟫_ℝ * ⟪u, b.2⟫_ℝ -
      τ * ⟪v, b.2 - b.1⟫_ℝ + τ ^ 2 * ⟪u, b.2 - b.1⟫_ℝ = 0}.Finite := by
    let f : Polynomial ℝ := Polynomial.C (⟪u, b.1⟫_ℝ * ⟪v, b.2⟫_ℝ - ⟪v, b.1⟫_ℝ * ⟪u, b.2⟫_ℝ) -
      Polynomial.C ⟪v, b.2 - b.1⟫_ℝ * Polynomial.X +
      Polynomial.C ⟪u, b.2 - b.1⟫_ℝ * Polynomial.X ^ 2
    have f0 : f ≠ 0 := by
      intro e
      have c1 := congrArg (fun f : Polynomial ℝ => f.coeff 1) e
      have c2 := congrArg (fun f : Polynomial ℝ => f.coeff 2) e
      simp [f, Polynomial.coeff_C, Polynomial.coeff_X_pow, -map_sub, -map_mul] at c1 c2
      rw [iv, div_eq_zero_iff, or_iff_left r0.ne'] at c1
      rw [iu] at c2
      exact hs b hb ⟨c2, by linarith⟩
    refine (Polynomial.finite_setOfPred_isRoot f0).subset fun τ hτ => ?_
    change Polynomial.eval τ f = 0
    rw [← hτ]
    simp only [f, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  obtain ⟨τ, hτ⟩ := (hS.finite.biUnion pos).exists_notMem
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq] at hτ
  have xw : ⟪u, w⟫_ℝ = 0 := on.2 (i := 0) (j := 2) (by decide)
  have yw : ⟪v, w⟫_ℝ = 0 := on.2 (i := 1) (j := 2) (by decide)
  have uv : ⟪u, v⟫_ℝ = 0 := on.2 (i := 0) (j := 1) (by decide)
  have uu : ⟪u, u⟫_ℝ = 1 := by
    have := on.1 0; rw [real_inner_self_eq_norm_sq]; simp at this; rw [this]; norm_num
  have vv : ⟪v, v⟫_ℝ = 1 := by
    have := on.1 1; rw [real_inner_self_eq_norm_sq]; simp at this; rw [this]; norm_num
  refine ⟨⟨τ • u + τ ^ 2 • v, w, innerSL ℝ u, innerSL ℝ v, w0, xw, yw⟩, u, v, on, fun _ => rfl,
    fun _ => rfl, fun b hb e => hτ b hb ?_⟩
  rw [← e]
  simp only [crs, innerSL_apply_apply, inner_sub_right, inner_add_right, inner_smul_right, uu, vv, uv,
    real_inner_comm u v]
  ring

/-- `grp.braids.alexander-theorem.proof`: every link can be transformed into a closed braid by finitely
many elementary deformations. -/
theorem alexander (S : Set (Space × Space)) (hS : IsLink S) :
    ∃ S', IsLink S' ∧ Relation.ReflTransGen Elementary S S' ∧ IsClosedBraid S' := by
  obtain ⟨a, u, v, on, hx, hy, hc⟩ := exists_axis S hS
  obtain ⟨S', l, tr, pos⟩ := all_positive a _ S hS hc rfl
  have run (b) (hb : b ∈ S') : RunsPositively a.A u v b.1 b.2 := by
    obtain ⟨θ, ρ, h1, h2, h3⟩ := angle (pos b hb)
    refine ⟨θ, ρ, h1, h2, fun t ht => ?_⟩
    obtain ⟨r, c1, c2⟩ := h3 t ht
    have e : (1 - t) • b.1 + t • b.2 - a.A = (1 - t) • (b.1 - a.A) + t • (b.2 - a.A) := by module
    refine ⟨r, ?_, ?_⟩
    · rw [← hx, e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, c1]
    · rw [← hy, e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, c2]
  refine ⟨S', l, tr, a.A, u, v, a.w, on, ?_, run⟩
  rintro z ⟨b, hb, hz⟩ h rfl
  obtain ⟨θ, ρ, -, -, h3⟩ := run b hb
  obtain ⟨t, t0, t1, e⟩ := mem_seg.1 hz
  obtain ⟨r, c1, c2⟩ := h3 t ⟨t0, t1⟩
  rw [← e, add_sub_cancel_left, ← hx, map_smul, a.xw, smul_zero] at c1
  rw [← e, add_sub_cancel_left, ← hy, map_smul, a.yw, smul_zero] at c2
  have s1 := (mul_eq_zero.1 c1.symm).resolve_left r.ne'
  have s2 := (mul_eq_zero.1 c2.symm).resolve_left r.ne'
  have := Real.sin_sq_add_cos_sq (θ t)
  rw [s1, s2] at this; norm_num at this

end Arche.Lessons.Braids.Alexander
