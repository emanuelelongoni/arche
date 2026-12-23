import Arche.Lessons.Tilings.Heights

/-!
# Flips connect all tilings of a region without holes (Thurston)

Where the height functions of two tilings differ, the higher one has a peak, and a flip lowers it.
-/

namespace Arche.Lessons.Tilings.Flips

open Shared Heights Relation

/-! ### Step 1: a peak -/

/-- A corner of `R` that is not on the border has all its four squares in `R`. -/
theorem interior {R : Finset Cell} {v : Corner} (hv : IsCorner R v) (hb : ¬ OnBorder R v) :
    ∀ d, left v d ∈ R := by
  have h : ∀ d, (left v d ∈ R ↔ right v d ∈ R) := by
    intro d
    by_contra h
    exact hb ⟨d, by unfold IsBorder; tauto⟩
  have h1 := h .E
  have h2 := h .N
  have h3 := h .W
  obtain ⟨e, he⟩ := isCorner_iff.1 hv
  intro d
  simp only [left, right] at h1 h2 h3
  cases e <;> cases d <;> simp only [left] at he ⊢ <;> tauto

/-- Step 1. If `h v` is as large as possible among the corners with `h v > h' v`, all four
neighbours of `v` are lower. -/
theorem peak {R : Finset Cell} {T T' : Finset (Finset Cell)} {p : Corner} {h h' : Corner → ℤ}
    (hh : IsHeight R T p h) (hh' : IsHeight R T' p h') {v : Corner} (hv : h' v < h v)
    (hmax : ∀ w, IsCorner R w → h' w < h w → h w ≤ h v) {d : Dir} (hd : IsSide R v d) :
    h (step v d) < h v := by
  have h1 := hh.2 v d hd
  have h2 := hh'.2 v d hd
  by_contra hc
  -- the difference is `1` or `3`, and the change of `h'` is not larger
  have h3 : 0 < Heights.slope T v d ∧ Heights.slope T' v d ≤ Heights.slope T v d := by
    unfold Heights.slope at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ <;> omega
  have := hmax _ hd.stop (by omega)
  omega

/-! ### Step 2: a flip at the peak -/

/-- The pair of the two squares at a side. -/
def pair (u : Corner) (d : Dir) : Finset Cell := {left u d, right u d}

theorem pair_iff (u v : Corner) (d e : Dir) :
    pair u d = pair v e ↔ (u = v ∧ d = e) ∨ (step u d = v ∧ d.opp = e) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨a, b⟩ := v
  unfold pair
  rw [pair_eq]
  cases d <;> cases e <;>
    simp only [left, right, step, Dir.opp, Prod.mk.injEq, reduceCtorEq, eq_self, and_false,
      and_true, or_false, false_or, iff_false] <;> omega

/-- Step 2. If all four neighbours of `v` are lower, two dominoes of `T` cover the squares at
`v`, and their flip lowers `h v` by `4` and changes no other height. -/
theorem flip_at_peak {R : Finset Cell} {T : Finset (Finset Cell)}
    {p : Corner} {h : Corner → ℤ} (hh : IsHeight R T p h) {v : Corner} (hvp : v ≠ p)
    (hin : ∀ d, IsSide R v d) (hlow : ∀ d, h (step v d) < h v) :
    ∃ T₁, Flip T T₁ ∧ IsHeight R T₁ p (Function.update h v (h v - 4)) := by
  -- the sides at `v` with a black square to the left are covered, the other ones are not
  have hcov : ∀ d, Covered T v d ↔ Black (left v d) := by
    intro d
    have h1 := hh.2 v d (hin d)
    have h2 := hlow d
    unfold Heights.slope at h1
    split_ifs at h1 with h3 h4 h4 <;> 
      first | exact iff_of_true h4 h3 | exact iff_of_false h4 h3 | omega
  -- these are two opposite sides
  obtain ⟨T₁, hflip, hT₁⟩ : ∃ T₁, Flip T T₁ ∧ ∀ u d, Covered T₁ u d ↔
      (Covered T u d ∧ ¬ (u = v ∨ step u d = v)) ∨
        ((u = v ∨ step u d = v) ∧ ¬ Covered T u d) := by
    have hcE := hcov .E
    have hcN := hcov .N
    have hcW := hcov .W
    have hcS := hcov .S
    -- a side at `v` is one of the four, up to the direction
    have hat : ∀ u d, (u = v ∨ step u d = v) → ∃ e, pair u d = pair v e := by
      rintro u d (h | h)
      · exact ⟨d, (pair_iff _ _ _ _).2 (Or.inl ⟨h, rfl⟩)⟩
      · exact ⟨d.opp, (pair_iff _ _ _ _).2 (Or.inr ⟨h, rfl⟩)⟩
    have hof : ∀ u d e, pair u d = pair v e → (u = v ∨ step u d = v) := by
      intro u d e h
      rcases (pair_iff _ _ _ _).1 h with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    have hnot : ∀ {d e}, d ≠ e → pair v d ≠ pair v e := by
      intro d e hde h
      rcases (pair_iff _ _ _ _).1 h with h | h
      · exact hde h.2
      · have := h.1
        cases d <;> simp [step, Prod.ext_iff] at this
    -- replacing the two covered pairs by the two others
    have key : ∀ (A B : Finset (Finset Cell)) (e f : Dir),
        (∀ d, d = e ∨ d = e.opp ∨ d = f ∨ d = f.opp) → A = {pair v e, pair v e.opp} →
        B = {pair v f, pair v f.opp} → pair v e ∈ T → pair v e.opp ∈ T → pair v f ∉ T →
        pair v f.opp ∉ T → A ⊆ T ∧ ∀ u d, Covered ((T \ A) ∪ B) u d ↔
          (Covered T u d ∧ ¬ (u = v ∨ step u d = v)) ∨
            ((u = v ∨ step u d = v) ∧ ¬ Covered T u d) := by
      rintro A B e f hall rfl rfl h1 h2 h3 h4
      refine ⟨by simp [Finset.insert_subset_iff, h1, h2], fun u d => ?_⟩
      change pair u d ∈ _ ↔ (pair u d ∈ T ∧ _) ∨ (_ ∧ pair u d ∉ T)
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hu : u = v ∨ step u d = v
      · obtain ⟨g, hg⟩ := hat u d hu
        rw [hg]
        simp only [hu, not_true, and_false, true_and, false_or]
        rcases hall g with rfl | rfl | rfl | rfl
        · have n1 : pair v g ≠ pair v f := fun h => h3 (h ▸ h1)
          have n2 : pair v g ≠ pair v f.opp := fun h => h4 (h ▸ h1)
          simp [h1, n1, n2]
        · have n1 : pair v e.opp ≠ pair v f := fun h => h3 (h ▸ h2)
          have n2 : pair v e.opp ≠ pair v f.opp := fun h => h4 (h ▸ h2)
          simp [h2, n1, n2]
        · simp [h3]
        · simp [h4]
      · have hn : ∀ e, pair u d ≠ pair v e := fun e h => hu (hof u d e h)
        simp [hu, hn]
    obtain ⟨x, y⟩ := v
    by_cases hb : (x + y) % 2 = 0
    · have bE : Black (left (x, y) .E) := hb
      have bW : Black (left (x, y) .W) := by simp only [Black, left]; omega
      have bN : ¬ Black (left (x, y) .N) := by simp only [Black, left]; omega
      have bS : ¬ Black (left (x, y) .S) := by simp only [Black, left]; omega
      obtain ⟨h1, h2⟩ := key (upright (x - 1, y - 1)) (lying (x - 1, y - 1)) .E .N
        (by intro d; cases d <;> simp [Dir.opp])
        (by simp [upright, pair, left, right, Dir.opp, Finset.pair_comm])
        (by simp [lying, pair, left, right, Dir.opp, Finset.pair_comm])
        (hcE.2 bE) (hcW.2 bW) (fun h => bN (hcN.1 h)) (fun h => bS (hcS.1 h))
      exact ⟨_, ⟨_, Or.inr ⟨h1, rfl⟩⟩, h2⟩
    · have bE : ¬ Black (left (x, y) .E) := hb
      have bW : ¬ Black (left (x, y) .W) := by simp only [Black, left]; omega
      have bN : Black (left (x, y) .N) := by simp only [Black, left]; omega
      have bS : Black (left (x, y) .S) := by simp only [Black, left]; omega
      obtain ⟨h1, h2⟩ := key (lying (x - 1, y - 1)) (upright (x - 1, y - 1)) .N .E
        (by intro d; cases d <;> simp [Dir.opp])
        (by simp [lying, pair, left, right, Dir.opp, Finset.pair_comm])
        (by simp [upright, pair, left, right, Dir.opp, Finset.pair_comm])
        (hcN.2 bN) (hcS.2 bS) (fun h => bE (hcE.1 h)) (fun h => bW (hcW.1 h))
      exact ⟨_, ⟨_, Or.inl ⟨h1, rfl⟩⟩, h2⟩
  refine ⟨T₁, hflip, ?_, ?_⟩
  · rw [Function.update_of_ne hvp.symm]; exact hh.1
  -- at `v` the change is now `1` in place of `-3`, or `3` in place of `-1`
  have hat : ∀ d, Heights.slope T₁ v d = Heights.slope T v d + 4 := by
    intro d
    have h1 := hT₁ v d
    simp only [true_or, not_true, and_false, true_and, false_or] at h1
    simp only [Heights.slope, h1, hcov]
    split_ifs <;> rfl
  have hstep : ∀ u d, step u d ≠ u := by
    rintro ⟨x, y⟩ d h; cases d <;> simp [step] at h
  intro u d hs
  by_cases hu : u = v
  · subst hu
    rw [Function.update_of_ne (hstep u d), Function.update_self, hat, ← hh.2 u d hs]; ring
  by_cases hu' : step u d = v
  · have h1 := hat d.opp
    have h2 := slope_alternating T₁ u d
    have h3 := slope_alternating T u d
    rw [hu'] at h2 h3
    rw [Function.update_of_ne hu, hu', Function.update_self]
    have h4 := hh.2 u d hs
    rw [hu'] at h4
    linarith
  · have h1 := hT₁ u d
    simp only [hu, hu', or_self, not_false_iff, and_true, false_and, or_false] at h1
    rw [Function.update_of_ne hu, Function.update_of_ne hu', hh.2 u d hs]
    simp only [Heights.slope, h1]

/-! ### Step 3: finitely many flips -/

theorem exists_corners (R : Finset Cell) : ∃ C : Finset Corner, ∀ v, v ∈ C ↔ IsCorner R v := by
  refine ⟨R.biUnion fun c => {(c.1, c.2), (c.1 + 1, c.2), (c.1, c.2 + 1), (c.1 + 1, c.2 + 1)}, ?_⟩
  rintro ⟨x, y⟩
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, IsCorner]
  exact exists_congr fun c => and_congr_right fun _ => by omega

/-- If `h` is somewhere higher than `h'`, a flip of `T` brings the height functions nearer. -/
theorem lower {R : Finset Cell} (hR : NoHoles R) {C : Finset Corner}
    (hC : ∀ v, v ∈ C ↔ IsCorner R v) {T T' : Finset (Finset Cell)} (hT : IsTiling R T)
    (hT' : IsTiling R T') {p : Corner} (hp : OnBorder R p) {h h' : Corner → ℤ}
    (hh : IsHeight R T p h) (hh' : IsHeight R T' p h') (hex : ∃ v, IsCorner R v ∧ h' v < h v) :
    ∃ T₁ h₁, Flip T T₁ ∧ IsHeight R T₁ p h₁ ∧
      ∑ v ∈ C, |h₁ v - h' v| < ∑ v ∈ C, |h v - h' v| := by
  classical
  obtain ⟨v₀, hv₀, hlt₀⟩ := hex
  obtain ⟨v, hv, hmax⟩ := (C.filter fun v => h' v < h v).exists_max_image h
    ⟨v₀, Finset.mem_filter.2 ⟨(hC _).2 hv₀, hlt₀⟩⟩
  rw [Finset.mem_filter, hC] at hv
  have hb : ¬ OnBorder R v := fun hb => by
    have := height_border hR hT hT' hp hh hh' hb
    omega
  have hin : ∀ d, IsSide R v d := fun d => Or.inl (interior hv.1 hb d)
  have hlow : ∀ d, h (step v d) < h v := fun d => peak hh hh' hv.2
    (fun w hw hlt => hmax w (Finset.mem_filter.2 ⟨(hC _).2 hw, hlt⟩)) (hin d)
  obtain ⟨T₁, hf, hT₁⟩ := flip_at_peak hh (fun e => hb (by rw [e]; exact hp)) hin hlow
  refine ⟨T₁, _, hf, hT₁, ?_⟩
  -- the difference at `v` is positive and divisible by `4`
  have h4 := height_dvd hR hp.isCorner hh hh' hv.1
  refine Finset.sum_lt_sum (fun w _ => ?_) ⟨v, (hC _).2 hv.1, ?_⟩
  · by_cases hw : w = v
    · subst hw
      rw [Function.update_self, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
    · rw [Function.update_of_ne hw]
  · rw [Function.update_self, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega

theorem exists_border {R : Finset Cell} (hne : R.Nonempty) : ∃ p, OnBorder R p := by
  obtain ⟨c, hc, hmin⟩ := R.exists_min_image Prod.fst hne
  refine ⟨c, .N, Or.inr ⟨fun h => ?_, hc⟩⟩
  have := hmin _ h
  simp [left] at this

/-- `comb.tilings.flips.proof` (Thurston): any two tilings of a region without holes are
connected by finitely many flips. -/
theorem flips {R : Finset Cell} (hR : NoHoles R) {T T' : Finset (Finset Cell)}
    (hT : IsTiling R T) (hT' : IsTiling R T') : ReflTransGen Flip T T' := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · have : T = T' := hT.eq_of_subset hT' fun d hd => by
      obtain ⟨a, b, -, rfl⟩ := hT.domino d hd
      exact absurd (hT.left_mem hd) (by simp)
    rw [this]
  obtain ⟨p, hp⟩ := exists_border hne
  obtain ⟨C, hC⟩ := exists_corners R
  have main : ∀ n : ℕ, ∀ T T' h h', IsTiling R T → IsTiling R T' → IsHeight R T p h →
      IsHeight R T' p h' → (∑ v ∈ C, |h v - h' v|).toNat = n → ReflTransGen Flip T T' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro T T' h h' hT hT' hh hh' hn
      by_cases h1 : ∃ v, IsCorner R v ∧ h' v < h v
      · obtain ⟨T₁, h₁, hf, hh₁, hlt⟩ := lower hR hC hT hT' hp hh hh' h1
        have h0 : 0 ≤ ∑ v ∈ C, |h₁ v - h' v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        exact (ih _ (by omega) T₁ T' h₁ h' (hT.flip hf) hT' hh₁ hh' rfl).head hf
      by_cases h2 : ∃ v, IsCorner R v ∧ h v < h' v
      · obtain ⟨T₁, h₁, hf, hh₁, hlt⟩ := lower hR hC hT' hT hp hh' hh h2
        have h0 : 0 ≤ ∑ v ∈ C, |h₁ v - h v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        simp only [abs_sub_comm _ (h _)] at hlt h0
        exact (ih _ (by omega) T T₁ h h₁ hT (hT'.flip hf) hh hh₁ rfl).tail (hf.symm hT')
      · push Not at h1 h2
        rw [height_determines hT hT' hh hh' fun v hv => le_antisymm (h1 v hv) (h2 v hv)]
  obtain ⟨h, hh⟩ := exists_height hR hT hp.isCorner
  obtain ⟨h', hh'⟩ := exists_height hR hT' hp.isCorner
  exact main _ T T' h h' hT hT' hh hh' rfl

end Arche.Lessons.Tilings.Flips
