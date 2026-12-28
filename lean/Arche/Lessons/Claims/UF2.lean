import Mathlib

/-!
# Certificates for claims of the inquiry "The missing three" (batch UF2)

Blocks in a splitting of a row, the numbers `a + b√-5`, Fermat's equation `x² + 2 = y³`,
and the failure of the cube argument for `k = 26`.
-/

namespace Arche.Lessons.Claims.UF2

open Complex

/-! ## Splitting a row -/

/-- `blocks`: the smallest nonzero element `d` of `B` divides `n` and every element of `B`,
and `A` is a union of blocks of length `d`. -/
theorem blocks (n : ℕ) (_hn : 2 ≤ n) (A B : Set ℕ)
    (h : Set.BijOn (fun p : ℕ × ℕ => p.1 + p.2) (A ×ˢ B) (Set.Iio n))
    (_h1 : 1 ∈ A) (d : ℕ) (hdB : d ∈ B) (hd0 : d ≠ 0) (hmin : ∀ b ∈ B, b ≠ 0 → d ≤ b) :
    d ∣ n ∧ (∀ b ∈ B, d ∣ b) ∧ (∀ a ∈ A, ∀ j < d, d * (a / d) + j ∈ A) := by
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have lt_of : ∀ a ∈ A, ∀ b ∈ B, a + b < n := fun a ha b hb =>
    h.mapsTo (x := (a, b)) ⟨ha, hb⟩
  have uniq : ∀ a ∈ A, ∀ b ∈ B, ∀ a' ∈ A, ∀ b' ∈ B, a + b = a' + b' → a = a' ∧ b = b' := by
    intro a ha b hb a' ha' b' hb' e
    have := h.injOn (x₁ := (a, b)) ⟨ha, hb⟩ (x₂ := (a', b')) ⟨ha', hb'⟩ e
    exact Prod.mk.inj this
  have surj : ∀ m < n, ∃ a ∈ A, ∃ b ∈ B, a + b = m := by
    intro m hm
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩ := h.surjOn hm
    exact ⟨a, ha, b, hb, e⟩
  obtain ⟨a0, ha0, b0, hb0, e0⟩ := surj 0 (by omega)
  have z1 : a0 = 0 := by omega
  have z2 : b0 = 0 := by omega
  rw [z1] at ha0
  rw [z2] at hb0
  have hdn : d < n := by simpa using lt_of 0 ha0 d hdB
  have first : ∀ m < d, m ∈ A := by
    intro m hm
    obtain ⟨a, ha, b, hb, e⟩ := surj m (by omega)
    have : b = 0 := by
      by_contra hb'
      have := hmin b hb hb'
      omega
    have : a = m := by omega
    exact this ▸ ha
  have H : ∀ k, (∀ b ∈ B, b < k * d → d ∣ b) ∧
      (∀ a ∈ A, a < k * d → ∀ j < d, d * (a / d) + j ∈ A) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ihB, ihA⟩ := ih
      have hsucc : (k + 1) * d = k * d + d := by ring
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        constructor
        · intro b hb hlt
          have : b = 0 := by
            by_contra hb'
            have := hmin b hb hb'
            omega
          simp [this]
        · intro a _ hlt j hj
          have : a / d = 0 := Nat.div_eq_of_lt (by omega)
          rw [this, Nat.mul_zero, Nat.zero_add]
          exact first j hj
      have hkd : d ≤ k * d := Nat.le_mul_of_pos_left d hk
      by_cases hn : n ≤ k * d
      · constructor
        · intro b hb _
          have := lt_of 0 ha0 b hb
          exact ihB b hb (by omega)
        · intro a ha _
          have := lt_of a ha 0 hb0
          exact ihA a ha (by omega)
      push Not at hn
      -- it suffices to treat the new block `[k d, k d + d)`
      suffices new : (∀ j < d, k * d + j ∈ B → d ∣ k * d + j) ∧
          (∀ j < d, k * d + j ∈ A → ∀ i < d, k * d + i ∈ A) by
        obtain ⟨nB, nA⟩ := new
        constructor
        · intro b hb hlt
          by_cases hb' : b < k * d
          · exact ihB b hb hb'
          · have e : k * d + (b - k * d) = b := by omega
            have := nB (b - k * d) (by omega) (e.symm ▸ hb)
            rwa [e] at this
        · intro a ha hlt i hi
          by_cases ha' : a < k * d
          · exact ihA a ha ha' i hi
          · have e : k * d + (a - k * d) = a := by omega
            have hq : a / d = k := by
              apply Nat.div_eq_of_lt_le
              · omega
              · omega
            rw [hq, Nat.mul_comm]
            exact nA (a - k * d) (by omega) (e.symm ▸ ha) i hi
      by_cases hsum : ∃ a ∈ A, ∃ b ∈ B, a < k * d ∧ b < k * d ∧ a + b = k * d
      · obtain ⟨a, ha, b, hb, hak, hbk, e⟩ := hsum
        obtain ⟨qb, hqb⟩ := ihB b hb hbk
        have hr : a % d = 0 := by
          have h1 : (a + b) % d = 0 := by rw [e]; exact Nat.mul_mod_left k d
          rwa [hqb, Nat.add_mul_mod_self_left] at h1
        have hqa : d * (a / d) = a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hr)
        have blk : ∀ j < d, a + j ∈ A := fun j hj => hqa ▸ ihA a ha hak j hj
        have hb0' : b ≠ 0 := by omega
        constructor
        · intro j hj hmem
          have := uniq 0 ha0 (k * d + j) hmem (a + j) (blk j hj) b hb (by omega)
          omega
        · intro j hj hmem
          have := uniq (k * d + j) hmem 0 hb0 (a + j) (blk j hj) b hb (by omega)
          exact absurd this.2.symm hb0'
      by_cases hB : k * d ∈ B
      · constructor
        · intro j hj hmem
          have := uniq 0 ha0 (k * d + j) hmem j (first j hj) (k * d) hB (by omega)
          have : j = 0 := by omega
          subst this
          exact Dvd.intro_left k rfl
        · intro j hj hmem
          have := uniq (k * d + j) hmem 0 hb0 j (first j hj) (k * d) hB (by omega)
          omega
      have hA : k * d ∈ A := by
        obtain ⟨a, ha, b, hb, e⟩ := surj (k * d) hn
        by_cases h1 : a = k * d
        · exact h1 ▸ ha
        by_cases h2 : b = k * d
        · exact absurd (h2 ▸ hb) hB
        exact absurd ⟨a, ha, b, hb, by omega, by omega, e⟩ hsum
      have noB : ∀ i, 0 < i → i < d → k * d + i ∉ B := by
        intro i hi hid hmem
        have := uniq (d - i) (first _ (by omega)) (k * d + i) hmem (k * d) hA d hdB (by omega)
        omega
      have htop : k * d + d < n := lt_of _ hA d hdB
      constructor
      · intro j hj hmem
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; exact Dvd.intro_left k rfl
        · exact absurd hmem (noB j h0 hj)
      · intro _ _ _ i hi
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; simpa using hA
        obtain ⟨a, ha, b, hb, e⟩ := surj (k * d + i) (by omega)
        by_cases h1 : k * d ≤ a
        · have : b = 0 := by
            by_contra hb'
            have := hmin b hb hb'
            omega
          have : a = k * d + i := by omega
          exact this ▸ ha
        by_cases h2 : k * d ≤ b
        · have hbi : k * d + (b - k * d) = b := by omega
          rcases Nat.eq_zero_or_pos (b - k * d) with h3 | h3
          · have : b = k * d := by omega
            exact absurd (this ▸ hb) hB
          · exact absurd (hbi.symm ▸ hb) (noB _ h3 (by omega))
        push Not at h1 h2
        obtain ⟨qb, hqb⟩ := ihB b hb h2
        have hle : d * (a / d) ≤ a := Nat.mul_div_le a d
        have hmem : d * (a / d) ∈ A := by simpa using ihA a ha h1 0 hd
        have hr : a % d = i := by
          have h3 : (a + b) % d = i := by
            rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
          rwa [hqb, Nat.add_mul_mod_self_left] at h3
        have hdm := Nat.div_add_mod a d
        exact absurd ⟨_, hmem, b, hb, by omega, h2, by omega⟩ hsum
  have big : ∀ m : ℕ, m < (m + 1) * d := fun m =>
    lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_right _ hd)
  have hBd : ∀ b ∈ B, d ∣ b := fun b hb => (H (b + 1)).1 b hb (big b)
  have hAd : ∀ a ∈ A, ∀ j < d, d * (a / d) + j ∈ A := fun a ha => (H (a + 1)).2 a ha (big a)
  refine ⟨?_, hBd, hAd⟩
  obtain ⟨a, ha, b, hb, e⟩ := surj (n - 1) (by omega)
  obtain ⟨qb, hqb⟩ := hBd b hb
  have htop := lt_of _ (hAd a ha (d - 1) (by omega)) b hb
  have hdm := Nat.div_add_mod a d
  have hr := Nat.mod_lt a hd
  have : n = d * (a / d) + b + d := by omega
  rw [this, hqb]
  exact ⟨a / d + qb + 1, by ring⟩

/-! ## The numbers `a + b√-k` -/

lemma norm_neg (k : ℕ) (z : ℤ√(-(k : ℤ))) : z.norm = z.re ^ 2 + k * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma norm_nn (k : ℕ) (z : ℤ√(-(k : ℤ))) : 0 ≤ z.norm := by
  rw [norm_neg]; positivity

lemma isUnit_iff_norm (k : ℕ) (z : ℤ√(-(k : ℤ))) : IsUnit z ↔ z.norm = 1 := by
  rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nn k z
  omega

lemma unit_pm (k : ℕ) (hk : 2 ≤ k) (z : ℤ√(-(k : ℤ))) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    rw [isUnit_iff_norm, norm_neg] at h
    have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
    have him : z.im = 0 := by
      by_contra hne
      have : 0 < z.im ^ 2 := by positivity
      nlinarith [sq_nonneg z.re]
    rw [him] at h
    have : z.re ^ 2 = 1 := by simpa using h
    rcases sq_eq_one_iff.1 this with h1 | h1
    · left; ext <;> simp [h1, him]
    · right; ext <;> simp [h1, him]
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

/-- Irreducibility from the norm: no proper splitting of the norm into two norms. -/
lemma irreducible_of_norm (k : ℕ) (z : ℤ√(-(k : ℤ))) (hz : z.norm ≠ 1)
    (h : ∀ a b : ℤ√(-(k : ℤ)), a.norm * b.norm = z.norm → a.norm = 1 ∨ b.norm = 1) :
    Irreducible z := by
  refine ⟨fun hu => hz ((isUnit_iff_norm k z).1 hu), fun a b hab => ?_⟩
  rw [isUnit_iff_norm, isUnit_iff_norm]
  exact h a b (by rw [hab, Zsqrtd.norm_mul])

lemma norm5_ne (z : ℤ√(-(5 : ℕ))) : z.norm ≠ 2 ∧ z.norm ≠ 3 := by
  rw [norm_neg]
  have him : z.im = 0 ∨ 1 ≤ z.im ^ 2 := by
    rcases eq_or_ne z.im 0 with h | h
    · exact Or.inl h
    · right
      have : 0 < z.im ^ 2 := by positivity
      omega
  rcases him with h | h
  · rw [h]
    have key : ∀ m : ℤ, m ^ 2 ≠ 2 ∧ m ^ 2 ≠ 3 := by
      intro m
      have h1 : -2 < m ∨ 4 ≤ m ^ 2 := by
        rcases lt_or_ge (-2) m with h | h
        · exact Or.inl h
        · right; nlinarith
      have h2 : m < 2 ∨ 4 ≤ m ^ 2 := by
        rcases lt_or_ge m 2 with h | h
        · exact Or.inl h
        · right; nlinarith
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
        · omega
      · omega
    simpa using key z.re
  · push_cast
    constructor <;> nlinarith [sq_nonneg z.re]

/-- `six-does-not-split`: in `ℤ[√-5]` the numbers `2`, `3`, `1 ± √-5` are irreducible
and the units are `±1`. -/
theorem six_does_not_split :
    Irreducible (2 : ℤ√(-(5 : ℕ))) ∧ Irreducible (3 : ℤ√(-(5 : ℕ))) ∧
    Irreducible (⟨1, 1⟩ : ℤ√(-(5 : ℕ))) ∧ Irreducible (⟨1, -1⟩ : ℤ√(-(5 : ℕ))) ∧
    ∀ u : ℤ√(-(5 : ℕ)), IsUnit u ↔ u = 1 ∨ u = -1 := by
  have gen : ∀ z : ℤ√(-(5 : ℕ)), z.norm = 4 ∨ z.norm = 9 ∨ z.norm = 6 → Irreducible z := by
    intro z hz
    refine irreducible_of_norm 5 z (by omega) fun a b hab => ?_
    have ha := norm_nn 5 a
    have hb := norm_nn 5 b
    have ha' := norm5_ne a
    have hb' := norm5_ne b
    have hpos : 0 < a.norm * b.norm := by omega
    have a1 : 0 < a.norm := pos_of_mul_pos_left hpos hb
    have b1 : 0 < b.norm := pos_of_mul_pos_right hpos ha
    by_contra hc
    push Not at hc
    have a4 : 4 ≤ a.norm := by omega
    have b4 : 4 ≤ b.norm := by omega
    have := mul_le_mul a4 b4 (by norm_num) ha
    omega
  refine ⟨gen _ ?_, gen _ ?_, gen _ ?_, gen _ ?_, unit_pm 5 (by norm_num)⟩
  all_goals decide

/-! ### The numbers `a + b√-5` in the complex plane -/

/-- `√-5` as a complex number. -/
noncomputable def s : ℂ := (Real.sqrt 5 : ℝ) * I

lemma s_sq : s * s = ((-(5 : ℕ) : ℤ) : ℂ) := by
  have h : ((Real.sqrt 5 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) = 5 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold s
  calc _ = (((Real.sqrt 5 : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ)) * (I * I) := by ring
    _ = _ := by rw [h, I_mul_I]; push_cast; ring

/-- The inclusion of `ℤ[√-5]` into `ℂ`. -/
noncomputable def φ : ℤ√(-(5 : ℕ)) →+* ℂ := Zsqrtd.lift ⟨s, s_sq⟩

lemma φ_apply (z : ℤ√(-(5 : ℕ))) : φ z = z.re + z.im * s := rfl

lemma φ_re (z : ℤ√(-(5 : ℕ))) : (φ z).re = z.re := by
  rw [φ_apply]; simp [s]

lemma φ_im (z : ℤ√(-(5 : ℕ))) : (φ z).im = z.im * Real.sqrt 5 := by
  rw [φ_apply]; simp [s]

lemma φ_inj : Function.Injective φ := by
  intro a b h
  have h1 := congrArg re h
  have h2 := congrArg im h
  rw [φ_re, φ_re] at h1
  rw [φ_im, φ_im] at h2
  have : Real.sqrt 5 ≠ 0 := by positivity
  ext
  · exact_mod_cast h1
  · exact_mod_cast mul_right_cancel₀ this h2

/-- `right-shape-is-principal`: a nonzero ideal of `ℤ[√-5]` is principal iff it is
`α ℤ[√-5]` for a complex `α ≠ 0`. -/
theorem principal_iff_shape (L : Ideal (ℤ√(-(5 : ℕ)))) (hL : L ≠ ⊥) :
    L.IsPrincipal ↔ ∃ α : ℂ, α ≠ 0 ∧ φ '' (L : Set (ℤ√(-(5 : ℕ)))) = {w | ∃ z, w = α * φ z} := by
  constructor
  · rintro ⟨⟨g, hg⟩⟩
    rw [Ideal.submodule_span_eq] at hg
    refine ⟨φ g, ?_, ?_⟩
    · intro h
      have : g = 0 := φ_inj (by rw [h, map_zero])
      apply hL
      rw [hg, this]
      simp
    · ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, hg, Ideal.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        exact ⟨c, map_mul _ _ _⟩
      · rintro ⟨z, rfl⟩
        refine ⟨g * z, ?_, map_mul _ _ _⟩
        rw [SetLike.mem_coe, hg, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
  · rintro ⟨α, _, h⟩
    have : α ∈ φ '' (L : Set (ℤ√(-(5 : ℕ)))) := by
      rw [h]; exact ⟨1, by simp⟩
    obtain ⟨g, hg, hgα⟩ := this
    refine ⟨⟨g, ?_⟩⟩
    rw [Ideal.submodule_span_eq]
    apply le_antisymm
    · intro x hx
      have : φ x ∈ φ '' (L : Set (ℤ√(-(5 : ℕ)))) := ⟨x, hx, rfl⟩
      rw [h] at this
      obtain ⟨z, hz⟩ := this
      have : x = g * z := φ_inj (by rw [map_mul, hgα, hz])
      rw [this, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    · exact (Ideal.span_singleton_le_iff_mem L).2 hg

instance : NoZeroDivisors (ℤ√(-(5 : ℕ))) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have h0 : ∀ z : ℤ√(-(5 : ℕ)), z.norm = 0 ↔ z = 0 := fun z =>
      Zsqrtd.norm_eq_zero_iff (by norm_num) z
    have := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero, h0, h0] at this
    exact this

instance : IsDomain (ℤ√(-(5 : ℕ))) := NoZeroDivisors.to_isDomain _

/-! ### The ideal `(2, 1 + √-5)` -/

lemma mem_two (x : ℤ√(-(5 : ℕ))) :
    x ∈ Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩} ↔ (2 : ℤ) ∣ x.re - x.im := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    have e1 : (a * 2 + b * ⟨1, 1⟩ : ℤ√(-(5 : ℕ))).re = 2 * a.re + (b.re - 5 * b.im) := by
      simp [Zsqrtd.re_mul]; ring
    have e2 : (a * 2 + b * ⟨1, 1⟩ : ℤ√(-(5 : ℕ))).im = 2 * a.im + (b.re + b.im) := by
      simp [Zsqrtd.im_mul]; ring
    rw [e1, e2]
    omega
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ√(-(5 : ℕ))), (x.im : ℤ√(-(5 : ℕ))), ?_⟩
    ext
    · simp [Zsqrtd.re_mul]; omega
    · simp [Zsqrtd.im_mul]

/-- The multiples of `2` and `1 + √-5` together are not the multiples of one number. -/
lemma two_not_principal :
    ¬ (Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩}).IsPrincipal := by
  rintro ⟨⟨g, hg⟩⟩
  rw [Ideal.submodule_span_eq] at hg
  have h2 : g ∣ 2 := by
    rw [← Ideal.mem_span_singleton, ← hg]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have h1 : g ∣ ⟨1, 1⟩ := by
    rw [← Ideal.mem_span_singleton, ← hg]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have d4 : g.norm ∣ 4 := by
    have := map_dvd Zsqrtd.normMonoidHom h2
    change g.norm ∣ (2 : ℤ√(-(5 : ℕ))).norm at this
    rwa [show (2 : ℤ√(-(5 : ℕ))).norm = 4 by decide] at this
  have d6 : g.norm ∣ 6 := by
    have := map_dvd Zsqrtd.normMonoidHom h1
    change g.norm ∣ (⟨1, 1⟩ : ℤ√(-(5 : ℕ))).norm at this
    rwa [show (⟨1, 1⟩ : ℤ√(-(5 : ℕ))).norm = 6 by decide] at this
  have d2 : g.norm ∣ 2 := by
    have := dvd_sub d6 d4
    simpa using this
  have n1 : g.norm = 1 := by
    have h0 := norm_nn 5 g
    have h3 := (norm5_ne g).1
    have := Int.le_of_dvd (by norm_num) d2
    have : g.norm ≠ 0 := by
      intro h
      rw [h] at d2
      simp at d2
    omega
  have u : IsUnit g := (isUnit_iff_norm 5 g).2 n1
  have : (1 : ℤ√(-(5 : ℕ))) ∈ Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩} := by
    rw [hg, Ideal.span_singleton_eq_top.2 u]
    trivial
  rw [mem_two] at this
  simp at this

/-- `right-shape-is-principal`: a nonzero ideal of `ℤ[√-5]` is principal iff it is
`α ℤ[√-5]` for a complex `α ≠ 0`; and the ideal `(2, 1 + √-5)` has another shape. -/
theorem right_shape_is_principal (L : Ideal (ℤ√(-(5 : ℕ)))) (hL : L ≠ ⊥) :
    (L.IsPrincipal ↔
      ∃ α : ℂ, α ≠ 0 ∧ φ '' (L : Set (ℤ√(-(5 : ℕ)))) = {w | ∃ z, w = α * φ z}) ∧
    Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩} ≠ ⊥ ∧
    ¬ (Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩}).IsPrincipal ∧
    ¬ ∃ α : ℂ, α ≠ 0 ∧ φ '' (Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩} : Set (ℤ√(-(5 : ℕ))))
      = {w | ∃ z, w = α * φ z} := by
  have hb : Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩} ≠ ⊥ := by
    intro h
    have : (2 : ℤ√(-(5 : ℕ))) ∈ Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩} :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [h, Ideal.mem_bot] at this
    exact absurd this (by decide)
  exact ⟨principal_iff_shape L hL, hb, two_not_principal,
    fun h => two_not_principal ((principal_iff_shape _ hb).2 h)⟩

/-! ### Two shapes -/

/-- The integer points of an ideal that is scaled so that `N` is a shortest nonzero element. -/
lemma reduced (M : Ideal (ℤ√(-(5 : ℕ)))) (N : ℕ) (hN : 0 < N) (hNM : (N : ℤ√(-(5 : ℕ))) ∈ M)
    (hmin : ∀ v ∈ M, v ≠ 0 → (N : ℤ) ^ 2 ≤ v.norm) :
    (∀ v, v ∈ M ↔ ∃ a b : ℤ, v = ⟨N * a, N * b⟩) ∨
    (∃ g : ℤ, 2 * g = N ∧ ∀ v, v ∈ M ↔ ∃ a b : ℤ, v = ⟨N * a + g * b, g * b⟩) := by
  classical
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  -- elements with imaginary part zero are multiples of `N`
  have real : ∀ v ∈ M, v.im = 0 → (N : ℤ) ∣ v.re := by
    intro v hv him
    have hr := Int.emod_nonneg v.re hNz.ne'
    have hr' := Int.emod_lt_of_pos v.re hNz
    have hmem : (⟨v.re % N, 0⟩ : ℤ√(-(5 : ℕ))) ∈ M := by
      have e : (⟨v.re % N, 0⟩ : ℤ√(-(5 : ℕ))) = v - (N : ℤ√(-(5 : ℕ))) * ((v.re / N : ℤ)) := by
        ext
        · simp [Int.emod_def]
        · simp [him]
      rw [e]
      exact M.sub_mem hv (M.mul_mem_right _ hNM)
    apply Int.dvd_of_emod_eq_zero
    by_contra hne
    have := hmin _ hmem (fun h => hne (congrArg Zsqrtd.re h))
    rw [norm_neg] at this
    have : (v.re % N) ^ 2 < (N : ℤ) ^ 2 := pow_lt_pow_left₀ hr' hr two_ne_zero
    simp at *
    omega
  have hex : ∃ g : ℕ, 0 < g ∧ ∃ v ∈ M, v.im = g := by
    refine ⟨N, hN, (N : ℤ√(-(5 : ℕ))) * ⟨0, 1⟩, M.mul_mem_right _ hNM, ?_⟩
    simp
  obtain ⟨hg0, v0, hv0, hv0i⟩ := Nat.find_spec hex
  set g := Nat.find hex with hg
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg0
  have imdvd : ∀ v ∈ M, (g : ℤ) ∣ v.im := by
    intro v hv
    apply Int.dvd_of_emod_eq_zero
    have hr := Int.emod_nonneg v.im hgz.ne'
    have hr' := Int.emod_lt_of_pos v.im hgz
    by_contra hne
    have hmem : v - v0 * ((v.im / g : ℤ)) ∈ M := M.sub_mem hv (M.mul_mem_right _ hv0)
    have him : (v - v0 * ((v.im / g : ℤ))).im = v.im % g := by
      simp [Int.emod_def, hv0i]
    have hlt : (v.im % g).toNat < g := by omega
    refine Nat.find_min hex hlt ⟨by omega, _, hmem, ?_⟩
    rw [him]; omega
  obtain ⟨m, hm⟩ : (g : ℤ) ∣ N := by
    have := imdvd ((N : ℤ√(-(5 : ℕ))) * ⟨0, 1⟩) (M.mul_mem_right _ hNM)
    simpa using this
  have hmpos : 0 < m := by
    have : (0 : ℤ) < g * m := hm ▸ hNz
    exact pos_of_mul_pos_right this hgz.le
  -- a second basis element with small real part
  obtain ⟨k, hkM, hk1, hk2⟩ : ∃ k : ℤ, (⟨k, g⟩ : ℤ√(-(5 : ℕ))) ∈ M ∧ -(N : ℤ) ≤ 2 * k ∧
      2 * k ≤ N := by
    refine ⟨v0.re - N * ((2 * v0.re + N) / (2 * N)), ?_, ?_⟩
    · have e : (⟨v0.re - N * ((2 * v0.re + N) / (2 * N)), g⟩ : ℤ√(-(5 : ℕ)))
          = v0 - (N : ℤ√(-(5 : ℕ))) * (((2 * v0.re + N) / (2 * N) : ℤ)) := by
        ext
        · simp
        · simp [hv0i]
      rw [e]
      exact M.sub_mem hv0 (M.mul_mem_right _ hNM)
    · have h1 := Int.emod_nonneg (2 * v0.re + N) (show (2 * (N : ℤ)) ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos (2 * v0.re + N) (show (0 : ℤ) < 2 * N by omega)
      rw [Int.emod_def] at h1 h2
      constructor <;> linarith
  -- span of `N` and `k + g s`
  have basis : ∀ v, v ∈ M ↔ ∃ a b : ℤ, v = ⟨N * a + k * b, g * b⟩ := by
    intro v
    constructor
    · intro hv
      obtain ⟨b, hb⟩ := imdvd v hv
      have hmem : v - (⟨k, g⟩ : ℤ√(-(5 : ℕ))) * (b : ℤ) ∈ M :=
        M.sub_mem hv (M.mul_mem_right _ hkM)
      obtain ⟨a, ha⟩ := real _ hmem (by simp [hb])
      refine ⟨a, b, ?_⟩
      simp at ha
      ext
      · simp; linarith
      · simpa using hb
    · rintro ⟨a, b, rfl⟩
      have e : (⟨N * a + k * b, g * b⟩ : ℤ√(-(5 : ℕ)))
          = (N : ℤ√(-(5 : ℕ))) * (a : ℤ) + ⟨k, g⟩ * (b : ℤ) := by
        ext <;> simp
      rw [e]
      exact M.add_mem (M.mul_mem_right _ hNM) (M.mul_mem_right _ hkM)
  have hm2 : m ≤ 2 := by
    have := hmin _ hkM (fun h => hgz.ne' (congrArg Zsqrtd.im h))
    rw [norm_neg] at this
    simp only [Nat.cast_ofNat] at this
    by_contra hc
    have h3 : 3 ≤ m := by omega
    have h4 : 3 * (g : ℤ) ≤ N := by rw [hm]; nlinarith
    have h5 : (2 * k) ^ 2 ≤ (N : ℤ) ^ 2 := sq_le_sq' hk1 hk2
    have h6 : (3 * (g : ℤ)) ^ 2 ≤ (N : ℤ) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    have h7 : (0 : ℤ) < (N : ℤ) ^ 2 := by positivity
    nlinarith
  have : m = 1 ∨ m = 2 := by omega
  rcases this with h1 | h2
  · left
    have hgN : (g : ℤ) = N := by rw [hm, h1, mul_one]
    have hk0 : k = 0 := by
      have hmem : (⟨k, 0⟩ : ℤ√(-(5 : ℕ))) ∈ M := by
        have e : (⟨k, 0⟩ : ℤ√(-(5 : ℕ))) = ⟨k, g⟩ - (N : ℤ√(-(5 : ℕ))) * ⟨0, 1⟩ := by
          ext
          · simp
          · simp [hgN]
        rw [e]
        exact M.sub_mem hkM (M.mul_mem_right _ hNM)
      have := real _ hmem rfl
      exact Int.eq_zero_of_abs_lt_dvd this (by
        show |k| < (N : ℤ)
        rw [abs_lt]; omega)
    intro v
    rw [basis]
    simp [hk0, hgN]
  · right
    have hgN : 2 * (g : ℤ) = N := by rw [hm, h2, mul_comm]
    have hmem : (⟨2 * k, 0⟩ : ℤ√(-(5 : ℕ))) ∈ M := by
      have e : (⟨2 * k, 0⟩ : ℤ√(-(5 : ℕ)))
          = ⟨k, g⟩ * 2 - (N : ℤ√(-(5 : ℕ))) * ⟨0, 1⟩ := by
        ext
        · simp [mul_comm]
        · simp [← hgN, mul_comm]
      rw [e]
      exact M.sub_mem (M.mul_mem_right _ hkM) (M.mul_mem_right _ hNM)
    obtain ⟨c, hc⟩ := real _ hmem rfl
    simp at hc
    have hc1 : -1 ≤ c := by
      by_contra h
      have : (N : ℤ) * c ≤ N * (-2) := mul_le_mul_of_nonneg_left (by omega) hNz.le
      omega
    have hc2 : c ≤ 1 := by
      by_contra h
      have : (N : ℤ) * 2 ≤ N * c := mul_le_mul_of_nonneg_left (by omega) hNz.le
      omega
    have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    have hk : k = g ∨ k = -g ∨ k = 0 := by
      rcases this with rfl | rfl | rfl <;> omega
    have hk0 : k ≠ 0 := by
      intro h0
      have hmem' : (⟨-5 * g, 0⟩ : ℤ√(-(5 : ℕ))) ∈ M := by
        have e : (⟨-5 * g, 0⟩ : ℤ√(-(5 : ℕ))) = ⟨k, g⟩ * ⟨0, 1⟩ := by
          ext <;> simp [h0]
        rw [e]
        exact M.mul_mem_right _ hkM
      obtain ⟨c', hc'⟩ := real _ hmem' rfl
      have e2 : (g : ℤ) * (-5) = g * (2 * c') := by
        rw [← hgN] at hc'
        simp only at hc'
        linear_combination hc'
      have := mul_left_cancel₀ hgz.ne' e2
      omega
    refine ⟨g, hgN, fun v => ?_⟩
    rw [basis]
    rcases hk with h | h | h
    · rw [h]
    · rw [h]
      constructor
      · rintro ⟨a, b, rfl⟩
        refine ⟨a - b, b, ?_⟩
        ext
        · simp [← hgN]; ring
        · rfl
      · rintro ⟨a, b, rfl⟩
        refine ⟨a + b, b, ?_⟩
        ext
        · simp [← hgN]; ring
        · rfl
    · exact absurd h hk0

lemma never_both (α β : ℂ) (hα : α ≠ 0) (_hβ : β ≠ 0)
    (h : {w : ℂ | ∃ a b : ℤ, w = α * (a + b * s)}
      = {w : ℂ | ∃ a b : ℤ, w = β * (a + b * ((1 + s) / 2))}) : False := by
  have h1 : β ∈ {w : ℂ | ∃ a b : ℤ, w = α * (a + b * s)} := by
    rw [h]; exact ⟨1, 0, by simp⟩
  have h2 : β * ((1 + s) / 2) ∈ {w : ℂ | ∃ a b : ℤ, w = α * (a + b * s)} := by
    rw [h]; exact ⟨0, 1, by simp⟩
  have h3 : α ∈ {w : ℂ | ∃ a b : ℤ, w = β * (a + b * ((1 + s) / 2))} := by
    rw [← h]; exact ⟨1, 0, by simp⟩
  obtain ⟨c, d, hcd⟩ := h1
  obtain ⟨e, f, hef⟩ := h2
  obtain ⟨a, b, hab⟩ := h3
  set γ : ℤ√(-(5 : ℕ)) := ⟨c, d⟩ with hγ
  have hcd' : β = α * φ γ := by rw [hcd, φ_apply]
  have one : φ γ * (a + b * ((1 + s) / 2)) = 1 := by
    apply mul_left_cancel₀ hα
    rw [mul_one, ← mul_assoc, ← hcd', ← hab]
  have hn := congrArg normSq one
  rw [map_mul, map_one] at hn
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have n1 : normSq (φ γ) = ((c ^ 2 + 5 * d ^ 2 : ℤ) : ℝ) := by
    rw [normSq_apply, φ_re, φ_im]
    push_cast [hγ]
    linear_combination (d : ℝ) ^ 2 * h5
  have n2 : normSq (a + b * ((1 + s) / 2)) = (((2 * a + b) ^ 2 + 5 * b ^ 2 : ℤ) : ℝ) / 4 := by
    have e : (a : ℂ) + b * ((1 + s) / 2)
        = (((2 * a + b) / 2 : ℝ) : ℂ) + ((b * Real.sqrt 5 / 2 : ℝ) : ℂ) * I := by
      unfold s; push_cast; ring
    rw [e, normSq_add_mul_I]
    push_cast
    linear_combination (b : ℝ) ^ 2 / 4 * h5
  rw [n1, n2] at hn
  have hZ : (c ^ 2 + 5 * d ^ 2) * ((2 * a + b) ^ 2 + 5 * b ^ 2) = 4 := by
    have : ((c ^ 2 + 5 * d ^ 2 : ℤ) : ℝ) * (((2 * a + b) ^ 2 + 5 * b ^ 2 : ℤ) : ℝ) = 4 := by
      linarith
    exact_mod_cast this
  have hb : b = 0 := by
    by_contra hb
    have : 0 < b ^ 2 := by positivity
    have h6 : 5 ≤ (2 * a + b) ^ 2 + 5 * b ^ 2 := by nlinarith [sq_nonneg (2 * a + b)]
    have h7 : 0 ≤ c ^ 2 + 5 * d ^ 2 := by positivity
    have h8 : c ^ 2 + 5 * d ^ 2 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hZ; omega
    have h9 : 1 ≤ c ^ 2 + 5 * d ^ 2 := by omega
    have := mul_le_mul h9 h6 (by norm_num) h7
    omega
  have hd : d = 0 := by
    by_contra hd
    have : 0 < d ^ 2 := by positivity
    have h6 : 5 ≤ c ^ 2 + 5 * d ^ 2 := by nlinarith [sq_nonneg c]
    have ha : a ≠ 0 := by
      intro ha
      rw [ha, hb] at hZ
      simp at hZ
    have : 0 < a ^ 2 := by positivity
    have h7 : 4 ≤ (2 * a + b) ^ 2 + 5 * b ^ 2 := by rw [hb]; nlinarith
    have := mul_le_mul h6 h7 (by norm_num) (by positivity)
    omega
  have := congrArg im (hef.symm.trans (show β * ((1 + s) / 2) = α * (c * ((1 + s) / 2)) by
    rw [hcd, hd]; push_cast; ring))
  have h10 := mul_left_cancel₀ hα (hef.symm.trans
    (show β * ((1 + s) / 2) = α * (c * ((1 + s) / 2)) by rw [hcd, hd]; push_cast; ring))
  have re := congrArg Complex.re h10
  have im := congrArg Complex.im h10
  simp [s] at re im
  have h5' : Real.sqrt 5 ≠ 0 := by positivity
  have hf : (2 * f : ℝ) = c := by
    have : (2 * f : ℝ) * Real.sqrt 5 = c * Real.sqrt 5 := by linear_combination 2 * im
    exact mul_right_cancel₀ h5' this
  have he : (2 * e : ℝ) = c := by linear_combination 2 * re
  have hfZ : 2 * f = c := by exact_mod_cast hf
  have hc : c ^ 2 ∣ 4 := by
    rw [hd] at hZ
    exact ⟨(2 * a + b) ^ 2 + 5 * b ^ 2, by linear_combination -hZ⟩
  have hodd : (2 * a) ^ 2 * c ^ 2 = 4 := by rw [hd, hb] at hZ; linear_combination hZ
  have : (a * c) ^ 2 = 1 := by
    have : 4 * (a * c) ^ 2 = 4 * 1 := by linear_combination hodd
    omega
  have hu : IsUnit (a * c) := by
    rcases sq_eq_one_iff.1 this with h | h <;> rw [h] <;> decide
  have hc1 := Int.isUnit_iff.1 (isUnit_of_mul_isUnit_right hu)
  omega

/-- `two-shapes`: a nonzero ideal of `ℤ[√-5]` is `α (ℤ + ℤ s)` or `α (ℤ + ℤ (1+s)/2)`,
and never both. -/
theorem two_shapes (L : Ideal (ℤ√(-(5 : ℕ)))) (hL : L ≠ ⊥) :
    ((∃ α : ℂ, α ≠ 0 ∧ φ '' (L : Set (ℤ√(-(5 : ℕ))))
        = {w | ∃ a b : ℤ, w = α * (a + b * s)}) ∨
     (∃ α : ℂ, α ≠ 0 ∧ φ '' (L : Set (ℤ√(-(5 : ℕ))))
        = {w | ∃ a b : ℤ, w = α * (a + b * ((1 + s) / 2))})) ∧
    ¬ ((∃ α : ℂ, α ≠ 0 ∧ φ '' (L : Set (ℤ√(-(5 : ℕ))))
        = {w | ∃ a b : ℤ, w = α * (a + b * s)}) ∧
     (∃ α : ℂ, α ≠ 0 ∧ φ '' (L : Set (ℤ√(-(5 : ℕ))))
        = {w | ∃ a b : ℤ, w = α * (a + b * ((1 + s) / 2))})) := by
  constructor
  swap
  · rintro ⟨⟨α, hα, h1⟩, ⟨β, hβ, h2⟩⟩
    exact never_both α β hα hβ (h1.symm.trans h2)
  classical
  have hex : ∃ N : ℕ, 0 < N ∧ ∃ w ∈ L, w.norm = N := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff L).1 hL
    have h0 : x.norm ≠ 0 := by
      rw [Ne, Zsqrtd.norm_eq_zero_iff (by norm_num)]; exact hx0
    have := norm_nn 5 x
    exact ⟨x.norm.toNat, by omega, x, hx, by omega⟩
  obtain ⟨hN, w, hwL, hw⟩ := Nat.find_spec hex
  set N := Nat.find hex with hNdef
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Zsqrtd.norm_zero] at hw; omega
  have hsw : star w ≠ 0 := star_ne_zero.2 hw0
  have hww : w * star w = (N : ℤ√(-(5 : ℕ))) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hw]; norm_cast
  let M : Ideal (ℤ√(-(5 : ℕ))) := Ideal.span {star w} * L
  have hM : ∀ v, v ∈ M ↔ ∃ z ∈ L, star w * z = v := fun v => Ideal.mem_span_singleton_mul
  have hNM : (N : ℤ√(-(5 : ℕ))) ∈ M := (hM _).2 ⟨w, hwL, by rw [mul_comm, hww]⟩
  have hmin : ∀ v ∈ M, v ≠ 0 → (N : ℤ) ^ 2 ≤ v.norm := by
    intro v hv hv0
    obtain ⟨z, hz, rfl⟩ := (hM v).1 hv
    have hz0 : z ≠ 0 := right_ne_zero_of_mul hv0
    have hnz : z.norm ≠ 0 := by
      rw [Ne, Zsqrtd.norm_eq_zero_iff (by norm_num)]; exact hz0
    have := norm_nn 5 z
    have hle : N ≤ z.norm.toNat := Nat.find_min' hex ⟨by omega, z, hz, by omega⟩
    have hle' : (N : ℤ) ≤ z.norm := by omega
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hw, sq]
    exact mul_le_mul_of_nonneg_left hle' (by positivity)
  have mem : ∀ z, z ∈ L ↔ star w * z ∈ M := by
    intro z
    refine ⟨fun hz => (hM _).2 ⟨z, hz, rfl⟩, fun h => ?_⟩
    obtain ⟨z', hz', e⟩ := (hM _).1 h
    exact mul_left_cancel₀ hsw e ▸ hz'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hφw : φ w ≠ 0 := fun h => hw0 (φ_inj (by rw [h, map_zero]))
  have hφsw : φ (star w) ≠ 0 := fun h => hsw (φ_inj (by rw [h, map_zero]))
  have hφ : φ (star w) * φ w = N := by
    rw [← map_mul, mul_comm, hww, map_natCast]
  have key : ∀ (z : ℤ√(-(5 : ℕ))) (c : ℂ), φ (star w * z) = N * c ↔ φ z = φ w * c := by
    intro z c
    rw [map_mul, ← hφ, mul_assoc]
    exact ⟨fun h => mul_left_cancel₀ hφsw h, fun h => by rw [h]⟩
  rcases reduced M N hN hNM hmin with h | ⟨g, hg, h⟩
  · left
    refine ⟨φ w, hφw, ?_⟩
    have val : ∀ a b : ℤ, φ (⟨N * a, N * b⟩ : ℤ√(-(5 : ℕ))) = N * (a + b * s) := by
      intro a b; rw [φ_apply]; push_cast; ring
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨a, b, e⟩ := (h _).1 ((mem z).1 hz)
      exact ⟨a, b, (key _ _).1 (by rw [e, val])⟩
    · rintro ⟨a, b, rfl⟩
      have hv : (⟨N * a, N * b⟩ : ℤ√(-(5 : ℕ))) ∈ M := (h _).2 ⟨a, b, rfl⟩
      obtain ⟨z, hz, e⟩ := (hM _).1 hv
      exact ⟨z, hz, (key _ _).1 (by rw [e, val])⟩
  · right
    refine ⟨φ w, hφw, ?_⟩
    have val : ∀ a b : ℤ, φ (⟨N * a + g * b, g * b⟩ : ℤ√(-(5 : ℕ)))
        = N * (a + b * ((1 + s) / 2)) := by
      intro a b
      have : (N : ℂ) = 2 * g := by exact_mod_cast hg.symm
      rw [φ_apply]; push_cast; rw [this]; ring
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨a, b, e⟩ := (h _).1 ((mem z).1 hz)
      exact ⟨a, b, (key _ _).1 (by rw [e, val])⟩
    · rintro ⟨a, b, rfl⟩
      have hv : (⟨N * a + g * b, g * b⟩ : ℤ√(-(5 : ℕ))) ∈ M := (h _).2 ⟨a, b, rfl⟩
      obtain ⟨z, hz, e⟩ := (hM _).1 hv
      exact ⟨z, hz, (key _ _).1 (by rw [e, val])⟩

/-! ### Five primes -/

lemma five_index (p : ℕ) [Fact p.Prime] (t : ZMod p) (ht : t * t = ((-(5 : ℕ) : ℤ) : ZMod p)) :
    ∃ L : Ideal (ℤ√(-(5 : ℕ))), Nat.card (ℤ√(-(5 : ℕ)) ⧸ L) = p := by
  refine ⟨RingHom.ker (Zsqrtd.lift ⟨t, ht⟩), ?_⟩
  have hs : Function.Surjective (Zsqrtd.lift ⟨t, ht⟩) := ZMod.ringHom_surjective _
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, Nat.card_zmod]

lemma five_principal (p : ℕ) (hp : p.Prime) (L : Ideal (ℤ√(-(5 : ℕ))))
    (hL : Nat.card (ℤ√(-(5 : ℕ)) ⧸ L) = p) :
    L.IsPrincipal ↔ ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 5 * b ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (ℤ√(-(5 : ℕ)) ⧸ L) := Nat.finite_of_card_ne_zero (by rw [hL]; exact hp.ne_zero)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpL : (p : ℤ√(-(5 : ℕ))) ∈ L := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one p]
    have := card_nsmul_eq_zero' (x := (1 : ℤ√(-(5 : ℕ)) ⧸ L))
    rwa [hL] at this
  have hLtop : L ≠ ⊤ := by
    intro h
    have : Subsingleton (ℤ√(-(5 : ℕ)) ⧸ L) := Ideal.Quotient.subsingleton_iff.2 h
    have : Nat.card (ℤ√(-(5 : ℕ)) ⧸ L) = 1 := Nat.card_of_subsingleton 0
    exact hp.one_lt.ne' (hL ▸ this)
  have pdvd : ∀ x y : ℤ, ((p : ℤ) : ℤ√(-(5 : ℕ))) ∣ ⟨x, y⟩ ↔ (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y :=
    fun x y => Zsqrtd.intCast_dvd (p : ℤ) ⟨x, y⟩
  constructor
  · rintro ⟨⟨g, hg⟩⟩
    rw [Ideal.submodule_span_eq] at hg
    have hgp : g ∣ (p : ℤ√(-(5 : ℕ))) := by
      rw [hg, Ideal.mem_span_singleton] at hpL; exact hpL
    obtain ⟨h, hh⟩ := hgp
    have hn : g.norm * h.norm = (p : ℤ) * p := by
      rw [← Zsqrtd.norm_mul, ← hh, Zsqrtd.norm_natCast]
    have g0 := norm_nn 5 g
    have h0 := norm_nn 5 h
    have hdvd : g.norm.toNat ∣ p ^ 2 := by
      have : g.norm ∣ (p : ℤ) * p := ⟨h.norm, hn.symm⟩
      rw [← Int.ofNat_dvd, Int.toNat_of_nonneg g0, sq]
      exact_mod_cast this
    obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    have hgn : g.norm = (p : ℤ) ^ i := by
      rw [← Int.toNat_of_nonneg g0, e]; push_cast; rfl
    interval_cases i
    · exfalso
      apply hLtop
      rw [hg, Ideal.span_singleton_eq_top, isUnit_iff_norm, hgn, pow_zero]
    · refine ⟨g.re, g.im, ?_⟩
      have := norm_neg 5 g
      rw [hgn, pow_one] at this
      exact_mod_cast this
    · exfalso
      have h1 : h.norm = 1 := by
        rw [hgn, sq] at hn
        exact mul_left_cancel₀ (mul_ne_zero hp0 hp0) (by rw [hn, mul_one])
      have hu : IsUnit h := (isUnit_iff_norm 5 h).2 h1
      have hLp : L = Ideal.span {(p : ℤ√(-(5 : ℕ)))} := by
        rw [hg, hh, Ideal.span_singleton_mul_right_unit hu]
      let f : Fin p × Fin p → ℤ√(-(5 : ℕ)) ⧸ L := fun q =>
        Ideal.Quotient.mk L ⟨(q.1 : ℤ), (q.2 : ℤ)⟩
      have finj : Function.Injective f := by
        intro q r hqr
        have := Ideal.Quotient.eq.1 hqr
        rw [hLp, Ideal.mem_span_singleton] at this
        have e : (⟨(q.1 : ℤ), (q.2 : ℤ)⟩ - ⟨(r.1 : ℤ), (r.2 : ℤ)⟩ : ℤ√(-(5 : ℕ)))
            = ⟨(q.1 : ℤ) - r.1, (q.2 : ℤ) - r.2⟩ := by
          ext <;> simp
        rw [e, ← Int.cast_natCast (R := ℤ√(-(5 : ℕ))) p, pdvd] at this
        have z : ∀ i j : Fin p, (p : ℤ) ∣ (i : ℤ) - j → i = j := by
          intro i j hij
          have := Int.eq_zero_of_abs_lt_dvd hij (by
            rw [abs_lt]
            have := i.isLt
            have := j.isLt
            omega)
          exact Fin.ext (by omega)
        exact Prod.ext (z _ _ this.1) (z _ _ this.2)
      have := Nat.card_le_card_of_injective f finj
      rw [hL, Nat.card_prod, Nat.card_fin] at this
      have := Nat.mul_le_mul_right p hp.two_le
      have := hp.pos
      omega
  · rintro ⟨a, b, hab⟩
    -- the quotient has `p` elements, so it is the field with `p` elements
    have : Nontrivial (ℤ√(-(5 : ℕ)) ⧸ L) := Ideal.Quotient.nontrivial_iff.2 hLtop
    have : Fintype (ℤ√(-(5 : ℕ)) ⧸ L) := Fintype.ofFinite _
    have hc : Fintype.card (ℤ√(-(5 : ℕ)) ⧸ L) = p := by rw [← Nat.card_eq_fintype_card, hL]
    let E := ZMod.ringEquivOfPrime _ hp hc
    let q : ℤ√(-(5 : ℕ)) →+* ZMod p := E.symm.toRingHom.comp (Ideal.Quotient.mk L)
    have qker : ∀ x, q x = 0 ↔ x ∈ L := by
      intro x
      simp [q, Ideal.Quotient.eq_zero_iff_mem]
    let t : ZMod p := q ⟨0, 1⟩
    have ht : t * t = -5 := by
      have : (⟨0, 1⟩ * ⟨0, 1⟩ : ℤ√(-(5 : ℕ))) = -5 := by decide
      show q ⟨0, 1⟩ * q ⟨0, 1⟩ = -5
      rw [← map_mul, this, map_neg, map_ofNat]
    have qv : ∀ x : ℤ√(-(5 : ℕ)), q x = x.re + x.im * t := by
      intro x
      have e : x = (x.re : ℤ√(-(5 : ℕ))) + (x.im : ℤ√(-(5 : ℕ))) * ⟨0, 1⟩ := by
        ext <;> simp
      conv_lhs => rw [e]
      rw [map_add, map_mul, map_intCast, map_intCast]
    have hab0 : ((a : ZMod p)) ^ 2 + 5 * (b : ZMod p) ^ 2 = 0 := by
      have := congrArg (fun n : ℤ => (n : ZMod p)) hab
      simpa using this.symm
    have : ((a : ZMod p) + b * t) * ((a : ZMod p) - b * t) = 0 := by
      linear_combination hab0 - (b : ZMod p) ^ 2 * ht
    obtain ⟨b', hb', hz⟩ : ∃ b' : ℤ, (p : ℤ) = a ^ 2 + 5 * b' ^ 2 ∧
        (a : ZMod p) + b' * t = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact ⟨b, hab, h⟩
      · exact ⟨-b, by rw [hab]; ring, by push_cast; linear_combination h⟩
    let g : ℤ√(-(5 : ℕ)) := ⟨a, b'⟩
    have hgL : g ∈ L := by
      rw [← qker, qv]; exact hz
    have hgg : g * star g = ((p : ℤ) : ℤ√(-(5 : ℕ))) := by
      rw [← Zsqrtd.norm_eq_mul_conj, norm_neg, hb']; norm_cast
    have hsg : star g ≠ 0 := by
      intro h
      rw [h, mul_zero] at hgg
      have := congrArg Zsqrtd.re hgg
      simp at this
      exact hp.ne_zero (by exact_mod_cast this.symm)
    refine ⟨⟨g, ?_⟩⟩
    rw [Ideal.submodule_span_eq]
    apply le_antisymm
    swap
    · exact (Ideal.span_singleton_le_iff_mem L).2 hgL
    intro x hx
    rw [Ideal.mem_span_singleton]
    have hx0 : (x.re : ZMod p) + x.im * t = 0 := by rw [← qv, qker]; exact hx
    have hp' : ((p : ℤ) : ℤ√(-(5 : ℕ))) ∣ x * star g := by
      have e : x * star g = ⟨x.re * a + 5 * x.im * b', x.im * a - x.re * b'⟩ := by
        ext
        · simp [g]
        · simp [g]; ring
      rw [e, pdvd]
      constructor
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        linear_combination (x.re : ZMod p) * hz - (b' : ZMod p) * t * hx0
          + (x.im : ZMod p) * b' * ht
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        linear_combination (x.im : ZMod p) * hz - (b' : ZMod p) * hx0
    rw [← hgg] at hp'
    exact (mul_dvd_mul_iff_right hsg).1 hp'

lemma not_form (p : ℤ) (hp : p = 3 ∨ p = 7 ∨ p = 23) : ¬ ∃ a b : ℤ, p = a ^ 2 + 5 * b ^ 2 := by
  rintro ⟨a, b, h⟩
  have hb1 : -2 ≤ b := by
    by_contra hc
    have : (3 : ℤ) ^ 2 ≤ (-b) ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
    simp only [neg_sq] at this
    have := sq_nonneg a
    have := sq_nonneg b
    omega
  have hb2 : b ≤ 2 := by
    by_contra hc
    have : (3 : ℤ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
    have := sq_nonneg a
    have := sq_nonneg b
    omega
  have ha1 : -4 ≤ a := by
    by_contra hc
    have : (5 : ℤ) ^ 2 ≤ (-a) ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
    simp only [neg_sq] at this
    have := sq_nonneg a
    have := sq_nonneg b
    omega
  have ha2 : a ≤ 4 := by
    by_contra hc
    have : (5 : ℤ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
    have := sq_nonneg a
    have := sq_nonneg b
    omega
  interval_cases a <;> interval_cases b <;> omega

/-- A wrong shape times `(2, 1 + √-5)` is a right one. -/
lemma wrong_times_two (L : Ideal (ℤ√(-(5 : ℕ)))) (hL : L ≠ ⊥) (hn : ¬ L.IsPrincipal) :
    (L * Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩}).IsPrincipal := by
  rcases (two_shapes L hL).1 with ⟨α, hα, h⟩ | ⟨α, _, h⟩
  · refine absurd ((principal_iff_shape L hL).2 ⟨α, hα, ?_⟩) hn
    rw [h]
    ext w
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨⟨a, b⟩, by rw [φ_apply]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.re, z.im, by rw [φ_apply]⟩
  have hs : s * s = -5 := by rw [s_sq]; norm_num
  have mem1 : α ∈ φ '' (L : Set (ℤ√(-(5 : ℕ)))) := by
    rw [h]; exact ⟨1, 0, by simp⟩
  have mem2 : α * ((1 + s) / 2) ∈ φ '' (L : Set (ℤ√(-(5 : ℕ)))) := by
    rw [h]; exact ⟨0, 1, by simp⟩
  obtain ⟨l1, hl1, e1⟩ := mem1
  obtain ⟨l2, hl2, e2⟩ := mem2
  have y2 : φ ⟨1, 1⟩ = 1 + s := by rw [φ_apply]; simp
  refine ⟨⟨l1, ?_⟩⟩
  rw [Ideal.submodule_span_eq]
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro x hx y hy
    have : φ x ∈ φ '' (L : Set (ℤ√(-(5 : ℕ)))) := ⟨x, hx, rfl⟩
    rw [h] at this
    obtain ⟨a, b, e⟩ := this
    rw [mem_two] at hy
    obtain ⟨k, hk⟩ := hy
    have ey : φ y = 2 * k + y.im * (1 + s) := by
      have : y.re = 2 * k + y.im := by omega
      rw [φ_apply, this]; push_cast; ring
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨2 * a * k + a * y.im + b * k + b * y.im - 3 * b * y.im,
      a * y.im + b * k + b * y.im⟩, φ_inj ?_⟩
    rw [map_mul, map_mul, e1, e, ey, φ_apply]
    push_cast
    linear_combination (α * (b : ℂ) * (y.im : ℂ) / 2) * hs
  · rw [Ideal.span_singleton_le_iff_mem]
    have two : (2 : ℤ√(-(5 : ℕ))) ∈ Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have one : (⟨1, 1⟩ : ℤ√(-(5 : ℕ))) ∈ Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have : l1 = l1 * ⟨1, 1⟩ - l2 * ⟨1, 1⟩ - l1 * 2 := by
      apply φ_inj
      simp only [map_sub, map_mul, map_ofNat, y2, e1, e2]
      linear_combination (α / 2) * hs
    rw [this]
    exact sub_mem (sub_mem (Ideal.mul_mem_mul hl1 one) (Ideal.mul_mem_mul hl2 one))
      (Ideal.mul_mem_mul hl1 two)

/-- Thue's argument: if `-5` is a square modulo the prime `p`, then `p` or `2p` is
`a² + 5b²`. -/
lemma thue (p : ℕ) (hp : p.Prime) (t : ZMod p) (ht : t ^ 2 = -5) :
    (∃ a b : ℤ, (p : ℤ) = a ^ 2 + 5 * b ^ 2) ∨ (∃ a b : ℤ, 2 * (p : ℤ) = a ^ 2 + 5 * b ^ 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set m := Nat.sqrt p with hm
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p := fun q => (q.1.1 : ZMod p) - t * (q.2.1 : ZMod p)
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨q, r, hne, hqr⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  set x : ℤ := (q.1.1 : ℤ) - r.1.1 with hx
  set y : ℤ := (q.2.1 : ℤ) - r.2.1 with hy
  have hxy : (x : ZMod p) = t * y := by
    simp only [f] at hqr
    rw [hx, hy]
    push_cast
    linear_combination hqr
  have nz : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have bx : x ^ 2 ≤ (m : ℤ) ^ 2 := by
    have := q.1.isLt
    have := r.1.isLt
    exact sq_le_sq' (by omega) (by omega)
  have by' : y ^ 2 ≤ (m : ℤ) ^ 2 := by
    have := q.2.isLt
    have := r.2.isLt
    exact sq_le_sq' (by omega) (by omega)
  have mp : (m : ℤ) ^ 2 < p := by
    have h1 : m ^ 2 ≤ p := Nat.sqrt_le' p
    have h2 : m ^ 2 ≠ p := by
      intro h
      exact (show ¬ p.Prime by rw [← h]; exact Nat.Prime.not_prime_pow le_rfl) hp
    exact_mod_cast lt_of_le_of_ne h1 h2
  have pos : 0 < x ^ 2 + 5 * y ^ 2 := by
    rcases nz with h | h
    · have : 0 < x ^ 2 := by positivity
      nlinarith [sq_nonneg y]
    · have : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg x]
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ x ^ 2 + 5 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination (y : ZMod p) ^ 2 * ht
  have p0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have k0 : 0 < k := by
    rw [hk] at pos
    exact pos_of_mul_pos_right pos p0.le
  have k6 : k < 6 := by
    have : (p : ℤ) * k < p * 6 := by rw [← hk]; omega
    exact lt_of_mul_lt_mul_left this p0.le
  have cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨x, y, by omega⟩
  · exact Or.inr ⟨x, y, by omega⟩
  · right
    have h3 : (3 : ℤ) ∣ x ^ 2 + 5 * y ^ 2 := ⟨p, by rw [hk]; ring⟩
    have key : ∀ a b : ZMod 3, a ^ 2 + 5 * b ^ 2 = 0 → a + b = 0 ∨ a - b = 0 := by decide
    have h4 := key x y (by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h3
      push_cast at this
      exact this)
    obtain ⟨z, hz, h5⟩ : ∃ z : ℤ, z ^ 2 = y ^ 2 ∧ (3 : ℤ) ∣ x + z := by
      rcases h4 with h | h
      · refine ⟨y, rfl, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_⟩
        push_cast; exact h
      · refine ⟨-y, by ring, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_⟩
        push_cast; rw [← sub_eq_add_neg]; exact h
    obtain ⟨c, hc⟩ := h5
    refine ⟨c - 2 * z, c, ?_⟩
    have e : x = 3 * c - z := by omega
    rw [← hz, e] at hk
    have : 9 * ((c - 2 * z) ^ 2 + 5 * c ^ 2) = 9 * (2 * (p : ℤ)) := by
      linear_combination 6 * hk
    omega
  · left
    have key : ∀ a b : ZMod 4, a ^ 2 + 5 * b ^ 2 = 0 →
        (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) := by decide
    have h4 := key x y (by
      have h : (4 : ℤ) ∣ x ^ 2 + 5 * y ^ 2 := ⟨p, by rw [hk]; ring⟩
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h
      push_cast at this
      exact this)
    have even : ∀ z : ℤ, ((z : ZMod 4) = 0 ∨ (z : ZMod 4) = 2) → (2 : ℤ) ∣ z := by
      intro z hz
      rcases hz with h | h
      · have := (ZMod.intCast_zmod_eq_zero_iff_dvd z 4).1 h
        omega
      · have : ((z - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h, sub_self]
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 this
        omega
    obtain ⟨c, hc⟩ := even x h4.1
    obtain ⟨d, hd⟩ := even y h4.2
    refine ⟨c, d, ?_⟩
    rw [hc, hd] at hk
    have : 4 * (c ^ 2 + 5 * d ^ 2) = 4 * (p : ℤ) := by linear_combination hk
    omega
  · left
    have h5 : (5 : ℤ) ∣ x ^ 2 := ⟨p - y ^ 2, by linear_combination hk⟩
    have : Prime (5 : ℤ) := Nat.prime_iff_prime_int.1 (by norm_num : Nat.Prime 5)
    obtain ⟨c, hc⟩ := this.dvd_of_dvd_pow h5
    refine ⟨y, c, ?_⟩
    rw [hc] at hk
    have : 5 * (y ^ 2 + 5 * c ^ 2) = 5 * (p : ℤ) := by linear_combination hk
    omega

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma legendre_five :
    legendreSym 5 (1 : ℕ) = 1 ∧ legendreSym 5 (4 : ℕ) = 1 ∧ legendreSym 5 (3 : ℕ) = -1 ∧
      legendreSym 5 (2 : ℕ) = -1 := by
  have h : ∀ n : ℤ, legendreSym 5 n = quadraticChar (ZMod 5) n := fun _ => rfl
  simp only [h]
  decide

/-- `-5` is a square modulo a prime `p ≡ 1, 3, 7, 9 (mod 20)`. -/
lemma neg_five_square (p : ℕ) [Fact p.Prime]
    (h : p % 20 = 1 ∨ p % 20 = 3 ∨ p % 20 = 7 ∨ p % 20 = 9) :
    ∃ t : ZMod p, t ^ 2 = -5 := by
  have p2 : p ≠ 2 := by rintro rfl; omega
  have h0 : ((-5 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
    intro h5
    have h5' : p ∣ 5 := by exact_mod_cast h5
    have := (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 h5'
    have := (Fact.out : p.Prime).ne_one
    omega
  have q : legendreSym p 5 = legendreSym 5 (p % 5 : ℕ) := by
    have := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) p2
    have e : legendreSym p ((5 : ℕ) : ℤ) = legendreSym p 5 := by norm_num
    rw [e] at this
    rw [this, legendreSym.mod 5 p]
    norm_num
  have m1 : legendreSym p (-1) = ZMod.χ₄ p := legendreSym.at_neg_one p2
  have one : legendreSym p (-5) = 1 := by
    rw [show (-5 : ℤ) = -1 * 5 by norm_num, legendreSym.mul, m1, q]
    have e4 : ZMod.χ₄ p = if p % 4 = 1 then 1 else -1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right (by omega)]
    obtain ⟨a, b, c, d⟩ := legendre_five
    rw [e4]
    rcases h with h | h | h | h
    · rw [ite_eq_left (by omega), show p % 5 = 1 by omega, a, one_mul]
    · rw [ite_eq_right (by omega), show p % 5 = 3 by omega, c]; norm_num
    · rw [ite_eq_right (by omega), show p % 5 = 2 by omega, d]; norm_num
    · rw [ite_eq_left (by omega), show p % 5 = 4 by omega, b, one_mul]
  obtain ⟨t, ht⟩ := (legendreSym.eq_one_iff p h0).1 one
  refine ⟨t, ?_⟩
  rw [sq, ← ht]
  push_cast
  ring

lemma congruence_rule (p : ℕ) (hp : p.Prime) :
    ((p % 20 = 1 ∨ p % 20 = 9) → ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 5 * b ^ 2) ∧
    ((p % 20 = 3 ∨ p % 20 = 7) → ∃ a b : ℤ, 2 * (p : ℤ) = a ^ 2 + 5 * b ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have no : ∀ n a b : ℤ, (n % 5 = 2 ∨ n % 5 = 3) → n = a ^ 2 + 5 * b ^ 2 → False := by
    intro n a b hn h
    have key : ∀ x : ZMod 5, x ^ 2 ≠ 2 ∧ x ^ 2 ≠ 3 := by decide
    have e : ((n % 5 : ℤ) : ZMod 5) = (a : ZMod 5) ^ 2 := by
      rw [show ((5 : ℤ)) = ((5 : ℕ) : ℤ) by norm_num, ZMod.intCast_mod, h]
      push_cast
      rw [show (5 : ZMod 5) = 0 by decide, zero_mul, add_zero]
    rcases hn with hn | hn <;> rw [hn] at e
    · exact (key a).1 (by simpa using e.symm)
    · exact (key a).2 (by simpa using e.symm)
  constructor
  · intro h
    obtain ⟨t, ht⟩ := neg_five_square p (by omega)
    rcases thue p hp t ht with h1 | ⟨a, b, h2⟩
    · exact h1
    · exact (no _ a b (by omega) h2).elim
  · intro h
    obtain ⟨t, ht⟩ := neg_five_square p (by omega)
    rcases thue p hp t ht with ⟨a, b, h1⟩ | h2
    · exact (no _ a b (by omega) h1).elim
    · exact h2

/-- `five-primes`: ideals of index `3, 7, 23, 29, 41` exist, such an ideal is principal iff
`p = a² + 5b²`, which holds for `29, 41` only; `6, 14, 46` are of this form. -/
theorem five_primes :
    (∀ p ∈ ({3, 7, 23, 29, 41} : Finset ℕ),
      (∃ L : Ideal (ℤ√(-(5 : ℕ))), Nat.card (ℤ√(-(5 : ℕ)) ⧸ L) = p) ∧
      ∀ L : Ideal (ℤ√(-(5 : ℕ))), Nat.card (ℤ√(-(5 : ℕ)) ⧸ L) = p →
        (L.IsPrincipal ↔ ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 5 * b ^ 2)) ∧
    (∀ p ∈ ({29, 41} : Finset ℤ), ∃ a b : ℤ, p = a ^ 2 + 5 * b ^ 2) ∧
    (∀ p ∈ ({3, 7, 23} : Finset ℤ), ¬ ∃ a b : ℤ, p = a ^ 2 + 5 * b ^ 2) ∧
    (∀ p ∈ ({6, 14, 46} : Finset ℤ), ∃ a b : ℤ, p = a ^ 2 + 5 * b ^ 2) ∧
    (∀ L : Ideal (ℤ√(-(5 : ℕ))), L ≠ ⊥ → ¬ L.IsPrincipal →
      (L * Ideal.span {(2 : ℤ√(-(5 : ℕ))), ⟨1, 1⟩}).IsPrincipal) ∧
    (∀ p : ℕ, p.Prime → (p % 20 = 1 ∨ p % 20 = 9) → ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 5 * b ^ 2) ∧
    (∀ p : ℕ, p.Prime → (p % 20 = 3 ∨ p % 20 = 7) →
      ∃ a b : ℤ, 2 * (p : ℤ) = a ^ 2 + 5 * b ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, wrong_times_two, fun p hp => (congruence_rule p hp).1,
    fun p hp => (congruence_rule p hp).2⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have hpp : p.Prime := by
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    refine ⟨?_, fun L hL => five_principal p hpp L hL⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · have ht : (1 : ZMod 3) * 1 = ((-(5 : ℕ) : ℤ) : ZMod 3) := by decide
      have : Fact (Nat.Prime 3) := ⟨hpp⟩
      exact five_index 3 1 ht
    · have ht : (3 : ZMod 7) * 3 = ((-(5 : ℕ) : ℤ) : ZMod 7) := by decide
      have : Fact (Nat.Prime 7) := ⟨hpp⟩
      exact five_index 7 3 ht
    · have ht : (8 : ZMod 23) * 8 = ((-(5 : ℕ) : ℤ) : ZMod 23) := by decide
      have : Fact (Nat.Prime 23) := ⟨hpp⟩
      exact five_index 23 8 ht
    · have ht : (13 : ZMod 29) * 13 = ((-(5 : ℕ) : ℤ) : ZMod 29) := by decide
      have : Fact (Nat.Prime 29) := ⟨hpp⟩
      exact five_index 29 13 ht
    · have ht : (6 : ZMod 41) * 6 = ((-(5 : ℕ) : ℤ) : ZMod 41) := by decide
      have : Fact (Nat.Prime 41) := ⟨hpp⟩
      exact five_index 41 6 ht
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨3, 2, by norm_num⟩
    · exact ⟨6, 1, by norm_num⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    exact not_form p hp
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨1, 1, by norm_num⟩
    · exact ⟨3, 1, by norm_num⟩
    · exact ⟨1, 3, by norm_num⟩

/-! ## `x² + 2 = y³` -/

instance : NoZeroDivisors (ℤ√(-(2 : ℕ))) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have h0 : ∀ z : ℤ√(-(2 : ℕ)), z.norm = 0 ↔ z = 0 := fun z =>
      Zsqrtd.norm_eq_zero_iff (by norm_num) z
    have := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero, h0, h0] at this
    exact this

instance : IsDomain (ℤ√(-(2 : ℕ))) := NoZeroDivisors.to_isDomain _

/-- Division with remainder in `ℤ[√-2]`. -/
lemma divide (a b : ℤ√(-(2 : ℕ))) (hb : b ≠ 0) :
    ∃ q : ℤ√(-(2 : ℕ)), (a - b * q).norm < b.norm := by
  have hn : 0 < b.norm := by
    have h1 := norm_nn 2 b
    have h2 : b.norm ≠ 0 := by
      rw [Ne, Zsqrtd.norm_eq_zero_iff (by norm_num)]; exact hb
    omega
  set n := b.norm with hndef
  set c := a * star b with hc
  have round : ∀ x : ℤ, ∃ q : ℤ, -n ≤ 2 * (x - n * q) ∧ 2 * (x - n * q) ≤ n := by
    intro x
    refine ⟨(2 * x + n) / (2 * n), ?_⟩
    have h1 := Int.emod_nonneg (2 * x + n) (show (2 * n) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (2 * x + n) (show (0 : ℤ) < 2 * n by omega)
    rw [Int.emod_def] at h1 h2
    constructor <;> linarith
  obtain ⟨q1, l1, u1⟩ := round c.re
  obtain ⟨q2, l2, u2⟩ := round c.im
  refine ⟨⟨q1, q2⟩, ?_⟩
  have key : (a - b * ⟨q1, q2⟩).norm * n = (c - (n : ℤ√(-(2 : ℕ))) * ⟨q1, q2⟩).norm := by
    have e : c - (n : ℤ√(-(2 : ℕ))) * ⟨q1, q2⟩ = (a - b * ⟨q1, q2⟩) * star b := by
      rw [hc, hndef, Zsqrtd.norm_eq_mul_conj b]; ring
    rw [e, Zsqrtd.norm_mul, Zsqrtd.norm_conj]
  have val : (c - (n : ℤ√(-(2 : ℕ))) * ⟨q1, q2⟩).norm
      = (c.re - n * q1) ^ 2 + 2 * (c.im - n * q2) ^ 2 := by
    rw [norm_neg]; simp
  have s1 : (2 * (c.re - n * q1)) ^ 2 ≤ n ^ 2 := sq_le_sq' l1 u1
  have s2 : (2 * (c.im - n * q2)) ^ 2 ≤ n ^ 2 := sq_le_sq' l2 u2
  have hlt : (a - b * ⟨q1, q2⟩).norm * n < n * n := by
    rw [key, val]
    have : 0 < n ^ 2 := by positivity
    nlinarith
  exact lt_of_mul_lt_mul_right hlt hn.le

instance : IsPrincipalIdealRing (ℤ√(-(2 : ℕ))) where
  principal I := by
    classical
    by_cases hI : I = ⊥
    · rw [hI]; exact bot_isPrincipal
    have hex : ∃ N : ℕ, ∃ b ∈ I, b ≠ 0 ∧ b.norm.toNat = N := by
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).1 hI
      exact ⟨_, x, hx, hx0, rfl⟩
    obtain ⟨b, hb, hb0, hbN⟩ := Nat.find_spec hex
    refine ⟨⟨b, ?_⟩⟩
    rw [Ideal.submodule_span_eq]
    apply le_antisymm
    swap
    · exact (Ideal.span_singleton_le_iff_mem I).2 hb
    intro a ha
    rw [Ideal.mem_span_singleton]
    obtain ⟨q, hq⟩ := divide a b hb0
    by_cases h0 : a - b * q = 0
    · exact ⟨q, sub_eq_zero.1 h0⟩
    have hmem : a - b * q ∈ I := I.sub_mem ha (I.mul_mem_right _ hb)
    have h1 := norm_nn 2 (a - b * q)
    have h2 : (a - b * q).norm.toNat < Nat.find hex := by rw [← hbN]; omega
    exact absurd ⟨_, hmem, h0, rfl⟩ (Nat.find_min hex h2)

/-- `fermat-twenty-six`: `x² + 2 = y³` forces `x = ±5`, `y = 3`; on the way `x` is odd and
`x ± √-2` have only the common divisors `±1`. -/
theorem fermat_twenty_six (x y : ℤ) (h : x ^ 2 + 2 = y ^ 3) :
    (x = 5 ∨ x = -5) ∧ y = 3 ∧ Odd x ∧
    ∀ e : ℤ√(-(2 : ℕ)), e ∣ ⟨x, 1⟩ → e ∣ ⟨x, -1⟩ → e = 1 ∨ e = -1 := by
  have hodd : Odd x := by
    rcases Int.even_or_odd x with ⟨m, hm⟩ | ho
    swap
    · exact ho
    exfalso
    have hx : x ^ 2 = 4 * m ^ 2 := by rw [hm]; ring
    have hy : Even y := by
      have : Even (y ^ 3) := ⟨2 * m ^ 2 + 1, by rw [← h, hx]; ring⟩
      exact (Int.even_pow.1 this).1
    obtain ⟨k, hk⟩ := hy
    have : y ^ 3 = 8 * k ^ 3 := by rw [hk]; ring
    omega
  have nx : ∀ j : ℤ, j ^ 2 = 1 → (⟨x, j⟩ : ℤ√(-(2 : ℕ))).norm = x ^ 2 + 2 := by
    intro j hj
    rw [norm_neg]; simp [hj]
  have common : ∀ e : ℤ√(-(2 : ℕ)), e ∣ ⟨x, 1⟩ → e ∣ ⟨x, -1⟩ → e = 1 ∨ e = -1 := by
    intro e h1 h2
    apply (unit_pm 2 le_rfl e).1
    rw [isUnit_iff_norm]
    have h3 : e ∣ (⟨0, 2⟩ : ℤ√(-(2 : ℕ))) := by
      have : (⟨x, 1⟩ - ⟨x, -1⟩ : ℤ√(-(2 : ℕ))) = ⟨0, 2⟩ := by
        ext <;> simp
      exact this ▸ dvd_sub h1 h2
    have d8 : e.norm ∣ 8 := by
      have := map_dvd Zsqrtd.normMonoidHom h3
      simpa [Zsqrtd.normMonoidHom, Zsqrtd.norm_def] using this
    have dx : e.norm ∣ x ^ 2 + 2 := by
      have := map_dvd Zsqrtd.normMonoidHom h1
      change e.norm ∣ (⟨x, 1⟩ : ℤ√(-(2 : ℕ))).norm at this
      rwa [nx 1 (by norm_num)] at this
    have ox : Odd (x ^ 2 + 2) := (hodd.pow).add_even even_two
    have oe : Odd e.norm := by
      rcases Int.even_or_odd e.norm with he | ho
      · exact absurd (even_iff_two_dvd.2 (dvd_trans he.two_dvd dx)) (Int.not_even_iff_odd.2 ox)
      · exact ho
    have cop : IsCoprime e.norm (2 ^ 3) := by
      apply IsCoprime.pow_right
      obtain ⟨m, hm⟩ := oe
      exact ⟨1, -m, by rw [hm]; ring⟩
    have : e.norm ∣ 1 := by
      have := cop.dvd_of_dvd_mul_right (show e.norm ∣ 1 * 2 ^ 3 by simpa using d8)
      exact this
    have := Int.eq_one_of_dvd_one (norm_nn 2 e) this
    exact this
  have cop : IsCoprime (⟨x, 1⟩ : ℤ√(-(2 : ℕ))) ⟨x, -1⟩ := by
    refine IsRelPrime.isCoprime fun e h1 h2 => ?_
    exact (unit_pm 2 le_rfl e).2 (common e h1 h2)
  have prod : (⟨x, 1⟩ * ⟨x, -1⟩ : ℤ√(-(2 : ℕ))) = (y : ℤ√(-(2 : ℕ))) ^ 3 := by
    rw [← Int.cast_pow, ← h]
    ext
    · rw [Zsqrtd.re_intCast, Zsqrtd.re_mul]; simp; ring
    · rw [Zsqrtd.im_intCast, Zsqrtd.im_mul]; simp
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' cop prod
  have hcube : ∃ w : ℤ√(-(2 : ℕ)), w ^ 3 = ⟨x, 1⟩ := by
    obtain ⟨u, hu⟩ := hd
    rcases (unit_pm 2 le_rfl (u : ℤ√(-(2 : ℕ)))).1 u.isUnit with h1 | h1
    · exact ⟨d, by rw [← hu, h1, mul_one]⟩
    · exact ⟨-d, by rw [← hu, h1]; ring⟩
  obtain ⟨⟨a, b⟩, hw⟩ := hcube
  have e3 : (⟨a, b⟩ : ℤ√(-(2 : ℕ))) ^ 3
      = ⟨a * (a ^ 2 - 6 * b ^ 2), b * (3 * a ^ 2 - 2 * b ^ 2)⟩ := by
    ext <;> simp [pow_succ] <;> ring
  rw [e3] at hw
  have hre := congrArg Zsqrtd.re hw
  have him := congrArg Zsqrtd.im hw
  simp only at hre him
  have hb : b = 1 ∨ b = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ him)
  have hb2 : b ^ 2 = 1 := sq_eq_one_iff.2 hb
  have hb1 : b = 1 := by
    rcases hb with h1 | h1
    · exact h1
    rw [h1] at him
    have : 3 * a ^ 2 = 1 := by linarith
    omega
  rw [hb1] at him
  have ha : a ^ 2 = 1 := by linarith
  have hx : x = 5 ∨ x = -5 := by
    rw [← hre, ha, hb2]
    rcases sq_eq_one_iff.1 ha with h1 | h1 <;> rw [h1] <;> norm_num
  refine ⟨hx, ?_, hodd, common⟩
  have hy : y ^ 3 = 3 ^ 3 := by
    rcases hx with h1 | h1 <;> rw [← h, h1] <;> norm_num
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective hy

/-! ## The cube argument -/

/-- `cube-form`: if `x + u = (a + b u)³` with `u² = -k`, then `b (3a² - k b²) = 1`,
so `b = ±1` and `3a²` is `k + 1` or `k - 1`. -/
theorem cube_form (k x a b : ℤ) (hk : 1 ≤ k) (u : ℂ) (hu : u ^ 2 = -(k : ℂ))
    (h : (x : ℂ) + u = (a + b * u) ^ 3) :
    b * (3 * a ^ 2 - k * b ^ 2) = 1 ∧ (b = 1 ∨ b = -1) ∧
      (3 * a ^ 2 = k + 1 ∨ 3 * a ^ 2 = k - 1) := by
  have him0 : u.im ≠ 0 := by
    intro h0
    have := congrArg re hu
    rw [sq, mul_re, h0] at this
    simp at this
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_self_nonneg u.re]
  have e : (a + b * u : ℂ) ^ 3
      = ((a ^ 3 - 3 * a * b ^ 2 * k : ℤ) : ℂ) + ((b * (3 * a ^ 2 - k * b ^ 2) : ℤ) : ℂ) * u := by
    push_cast
    linear_combination (3 * (a : ℂ) * b ^ 2 + (b : ℂ) ^ 3 * u) * hu
  rw [e] at h
  have hi := congrArg im h
  simp only [add_im, mul_im, intCast_im, intCast_re, zero_mul, add_zero, zero_add] at hi
  have h1 : b * (3 * a ^ 2 - k * b ^ 2) = 1 := by
    have : ((b * (3 * a ^ 2 - k * b ^ 2) : ℤ) : ℝ) * u.im = 1 * u.im := by
      rw [one_mul]; exact hi.symm
    exact_mod_cast mul_right_cancel₀ him0 this
  have hb : b = 1 ∨ b = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1)
  refine ⟨h1, hb, ?_⟩
  rcases hb with rfl | rfl
  · left; linarith
  · right; linarith

/-! ## `k = 26` -/

lemma norm26_ne (z : ℤ√(-(26 : ℕ))) : z.norm ≠ 3 := by
  rw [norm_neg]
  intro h
  push_cast at h
  have him : z.im = 0 := by
    by_contra hne
    have : 0 < z.im ^ 2 := by positivity
    nlinarith [sq_nonneg z.re]
  rw [him] at h
  have h' : z.re ^ 2 = 3 := by simpa using h
  have h1 : -2 < z.re := by
    by_contra hc
    have : (2 : ℤ) ^ 2 ≤ (-z.re) ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
    nlinarith
  have h2 : z.re < 2 := by
    by_contra hc
    have : (2 : ℤ) ^ 2 ≤ z.re ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
    omega
  have : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
  rcases this with h3 | h3 | h3 <;> rw [h3] at h' <;> omega

/-- `twenty-seven`: in `ℤ[√-26]` the numbers `3`, `1 ± u` are irreducible,
`27 = 3³ = (1+u)(1-u)`, the only common divisors of `1 ± u` are `±1`, neither is a cube. -/
theorem twenty_seven :
    Irreducible (3 : ℤ√(-(26 : ℕ))) ∧ Irreducible (⟨1, 1⟩ : ℤ√(-(26 : ℕ))) ∧
    Irreducible (⟨1, -1⟩ : ℤ√(-(26 : ℕ))) ∧
    (27 : ℤ√(-(26 : ℕ))) = 3 ^ 3 ∧
    (27 : ℤ√(-(26 : ℕ))) = ⟨1, 1⟩ * ⟨1, -1⟩ ∧
    (∀ e : ℤ√(-(26 : ℕ)), e ∣ ⟨1, 1⟩ → e ∣ ⟨1, -1⟩ → e = 1 ∨ e = -1) ∧
    (¬ ∃ w : ℤ√(-(26 : ℕ)), w ^ 3 = ⟨1, 1⟩) ∧ (¬ ∃ w : ℤ√(-(26 : ℕ)), w ^ 3 = ⟨1, -1⟩) ∧
    (∀ a : ℤ, (3 * a ^ 2 = 27 ∨ 3 * a ^ 2 = 25) ↔ a = 3 ∨ a = -3) ∧
    (∀ x a b : ℤ, (⟨x, 1⟩ : ℤ√(-(26 : ℕ))) = ⟨a, b⟩ ^ 3 →
      (a = 3 ∨ a = -3) ∧ (x = 207 ∨ x = -207) ∧ a ^ 2 + 26 * b ^ 2 = 35) ∧
    (⟨207, 1⟩ : ℤ√(-(26 : ℕ))) = ⟨-3, 1⟩ ^ 3 ∧
    (207 : ℤ) ^ 2 + 26 = 35 ^ 3 ∧ (1 : ℤ) ^ 2 + 26 = 3 ^ 3 := by
  have nine : ∀ a : ℤ, (3 * a ^ 2 = 27 ∨ 3 * a ^ 2 = 25) ↔ a = 3 ∨ a = -3 := by
    intro a
    constructor
    · intro h
      have h9 : a ^ 2 = 3 ^ 2 := by omega
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h9
    · rintro (rfl | rfl) <;> norm_num
  have root : ∀ x a b : ℤ, (⟨x, 1⟩ : ℤ√(-(26 : ℕ))) = ⟨a, b⟩ ^ 3 →
      (a = 3 ∨ a = -3) ∧ (x = 207 ∨ x = -207) ∧ a ^ 2 + 26 * b ^ 2 = 35 := by
    intro x a b h
    rw [pow_three] at h
    have h1 := congrArg Zsqrtd.re h
    have h2 := congrArg Zsqrtd.im h
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
    have e1 : x = a * (a ^ 2 - 78 * b ^ 2) := by rw [h1]; ring
    have e2 : b * (3 * a ^ 2 - 26 * b ^ 2) = 1 := by rw [h2]; ring
    have hb : b = 1 ∨ b = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ e2)
    have hb2 : b ^ 2 = 1 := by rcases hb with rfl | rfl <;> norm_num
    have ha : a = 3 ∨ a = -3 := by
      apply (nine a).1
      rw [hb2] at e2
      rcases hb with rfl | rfl <;> omega
    refine ⟨ha, ?_, ?_⟩
    · rw [e1, hb2]
      rcases ha with rfl | rfl <;> norm_num
    · rw [hb2]
      rcases ha with rfl | rfl <;> norm_num
  have gen : ∀ z : ℤ√(-(26 : ℕ)), z.norm = 9 ∨ z.norm = 27 → Irreducible z := by
    intro z hz
    refine irreducible_of_norm 26 z (by omega) fun a b hab => ?_
    have ha := norm_nn 26 a
    have hb := norm_nn 26 b
    have ha3 := norm26_ne a
    have hb3 := norm26_ne b
    have dv : a.norm.toNat ∣ 3 ^ 3 := by
      have : a.norm ∣ 27 := by
        rcases hz with h | h
        · exact dvd_trans ⟨b.norm, hab.symm⟩ (by rw [h]; norm_num)
        · exact ⟨b.norm, by rw [hab, h]⟩
      rw [← Int.ofNat_dvd, Int.toNat_of_nonneg ha]
      simpa using this
    obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 dv
    have ea : a.norm = 3 ^ i := by
      rw [← Int.toNat_of_nonneg ha, e]; push_cast; rfl
    interval_cases i
    · left; simpa using ea
    · exact absurd (by simpa using ea) ha3
    · rcases hz with h | h
      · right; rw [ea, h] at hab; omega
      · rw [ea, h] at hab; exact absurd (by omega) hb3
    · rcases hz with h | h
      · rw [ea, h] at hab; omega
      · right; rw [ea, h] at hab; omega
  have n1 : (⟨1, 1⟩ : ℤ√(-(26 : ℕ))).norm = 27 := by decide
  have n2 : (⟨1, -1⟩ : ℤ√(-(26 : ℕ))).norm = 27 := by decide
  have nocube : ∀ z : ℤ√(-(26 : ℕ)), z.norm = 27 → ¬ ∃ w : ℤ√(-(26 : ℕ)), w ^ 3 = z := by
    rintro z hz ⟨w, rfl⟩
    rw [pow_three, Zsqrtd.norm_mul, Zsqrtd.norm_mul] at hz
    have : w.norm = 3 := by
      have h3 : w.norm ^ 3 = 3 ^ 3 := by rw [pow_three, hz]; norm_num
      exact (Odd.strictMono_pow (by decide : Odd 3)).injective h3
    exact norm26_ne w this
  refine ⟨gen 3 (Or.inl (by decide)), gen _ (Or.inr n1), gen _ (Or.inr n2), by decide, by decide,
    ?_, nocube _ n1, nocube _ n2, nine, root, by decide, by norm_num, by norm_num⟩
  intro e h1 h2
  apply (unit_pm 26 (by norm_num) e).1
  rw [isUnit_iff_norm]
  have h3 : e ∣ 2 := by
    have : (⟨1, 1⟩ + ⟨1, -1⟩ : ℤ√(-(26 : ℕ))) = 2 := by decide
    exact this ▸ dvd_add h1 h2
  have d4 : e.norm ∣ 4 := by
    have := map_dvd Zsqrtd.normMonoidHom h3
    change e.norm ∣ (2 : ℤ√(-(26 : ℕ))).norm at this
    rwa [show (2 : ℤ√(-(26 : ℕ))).norm = 4 by decide] at this
  have d27 : e.norm ∣ 27 := by
    have := map_dvd Zsqrtd.normMonoidHom h1
    change e.norm ∣ (⟨1, 1⟩ : ℤ√(-(26 : ℕ))).norm at this
    rwa [n1] at this
  have : e.norm ∣ 1 := by
    have := dvd_sub d27 (dvd_mul_of_dvd_right d4 7)
    have := dvd_neg.2 this
    simpa using this
  exact Int.eq_one_of_dvd_one (norm_nn 26 e) this

end Arche.Lessons.Claims.UF2
