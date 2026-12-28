import Mathlib

/-!
Certificates for the solutions `x.tech.check-well-definedness.02.solution` to `.09.solution`.
-/

namespace Arche.Lessons.Sol.L8.B54

open scoped Pointwise MatrixGroups

/-! ### 02 -/

/-- `x.tech.check-well-definedness.02.solution` -/
theorem sol02 :
    (∃ f : AddCircle (1:ℝ) →+ AddCircle (1:ℝ), ∀ x : ℝ, f x = ((2*x : ℝ) : AddCircle (1:ℝ))) ∧
    (((1/3 : ℝ) : AddCircle (1:ℝ)) = ((4/3 : ℝ) : AddCircle (1:ℝ)) ∧
      (((1/3)^2 : ℝ) : AddCircle (1:ℝ)) ≠ (((4/3)^2 : ℝ) : AddCircle (1:ℝ)) ∧
      ¬ ∃ f : AddCircle (1:ℝ) → AddCircle (1:ℝ), ∀ x : ℝ, f x = ((x^2 : ℝ) : AddCircle (1:ℝ))) ∧
    (((0 : ℝ) : AddCircle (1:ℝ)) = ((1 : ℝ) : AddCircle (1:ℝ)) ∧
      Real.cos (Real.pi * 0) = 1 ∧ Real.cos (Real.pi * 1) = -1 ∧
      ¬ ∃ f : AddCircle (1:ℝ) → ℝ, ∀ x : ℝ, f x = Real.cos (Real.pi * x)) ∧
    (∃ f : AddCircle (1:ℝ) → ℂˣ,
      (∀ x : ℝ, (f x : ℂ) = (Real.cos (2*Real.pi*x) : ℂ) + Complex.I * (Real.sin (2*Real.pi*x) : ℂ)) ∧
      ∀ a b, f (a + b) = f a * f b) := by
  have h13 : ((1/3 : ℝ) : AddCircle (1:ℝ)) = ((4/3 : ℝ) : AddCircle (1:ℝ)) := by
    have : ((4/3 : ℝ)) = 1/3 + 1 := by norm_num
    rw [this, AddCircle.coe_add_period]
  have hsq : (((1/3)^2 : ℝ) : AddCircle (1:ℝ)) ≠ (((4/3)^2 : ℝ) : AddCircle (1:ℝ)) := by
    intro h
    have h' : (((4/3)^2 - (1/3)^2 : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [AddCircle.coe_sub, h, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 h'
    have hn' : (n:ℝ) = 5/3 := by
      rw [zsmul_eq_mul, mul_one] at hn
      rw [hn]; norm_num
    have : ((3*n : ℤ):ℝ) = ((5:ℤ):ℝ) := by push_cast; rw [hn']; norm_num
    have : 3*n = 5 := by exact_mod_cast this
    omega
  have h01 : ((0 : ℝ) : AddCircle (1:ℝ)) = ((1 : ℝ) : AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_period]; rfl
  refine ⟨?_, ⟨h13, hsq, ?_⟩, ⟨h01, by simp, by simp, ?_⟩, ?_⟩
  · exact ⟨nsmulAddMonoidHom 2, fun x => by
      rw [nsmulAddMonoidHom_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]; norm_num⟩
  · rintro ⟨f, hf⟩
    apply hsq
    rw [← hf, ← hf, h13]
  · rintro ⟨f, hf⟩
    have h1 := hf 0
    have h2 := hf 1
    rw [h01] at h1
    rw [h1] at h2
    rw [mul_zero, mul_one, Real.cos_zero, Real.cos_pi] at h2
    norm_num at h2
  · refine ⟨fun a => Circle.toUnits (AddCircle.toCircle a), fun x => ?_, fun a b => ?_⟩
    · show ((AddCircle.toCircle (x : AddCircle (1:ℝ)) : Circle) : ℂ) = _
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]
    · simp only [AddCircle.toCircle_add, map_mul]

/-! ### 03 -/

/-- `x.tech.check-well-definedness.03.solution` -/
theorem sol03 {G : Type*} [Group G] (H : Subgroup G) :
    (∀ g g' : G, g • (H : Set G) = g' • (H : Set G) →
      MulOpposite.op g⁻¹ • (H : Set G) = MulOpposite.op g'⁻¹ • (H : Set G)) ∧
    (∀ h ∈ H, MulOpposite.op h⁻¹ • (H : Set G) = (H : Set G)) ∧
    (∀ g : G, (g • (H : Set G))⁻¹ = MulOpposite.op g⁻¹ • (H : Set G)) ∧
    (∃ L : G ⧸ H ≃ Quotient (QuotientGroup.rightRel H),
      (∀ g : G, L g = Quotient.mk _ g⁻¹) ∧
      ∀ g : G, L.symm (Quotient.mk _ g) = ((g⁻¹ : G) : G ⧸ H)) ∧
    ((∀ g g' : G, g • (H : Set G) = g' • (H : Set G) →
      MulOpposite.op g • (H : Set G) = MulOpposite.op g' • (H : Set G)) ↔ H.Normal) := by
  have step : ∀ g g' : G, g • (H : Set G) = g' • (H : Set G) →
      MulOpposite.op g⁻¹ • (H : Set G) = MulOpposite.op g'⁻¹ • (H : Set G) := by
    intro g g' e
    rw [leftCoset_eq_iff] at e
    rw [rightCoset_eq_iff]
    simpa [mul_inv_rev] using H.inv_mem e
  refine ⟨step, ?_, ?_, ?_, ?_⟩
  · intro h hh
    exact rightCoset_mem_rightCoset H (H.inv_mem hh)
  · intro g
    ext x
    rw [Set.mem_inv, mem_leftCoset_iff, mem_rightCoset_iff, inv_inv, SetLike.mem_coe,
      SetLike.mem_coe, ← inv_mem_iff]
    simp [mul_inv_rev]
  · refine ⟨(QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm, fun g => rfl, fun g => rfl⟩
  · constructor
    · intro hc
      refine ⟨fun h hh g => ?_⟩
      have e : g • (H : Set G) = (g * h) • (H : Set G) := by
        rw [leftCoset_eq_iff]; simpa using hh
      have := hc _ _ e
      rw [rightCoset_eq_iff] at this
      simpa using this
    · intro hn g g' e
      rw [leftCoset_eq_iff] at e
      rw [rightCoset_eq_iff]
      have := hn.conj_mem _ e g
      simpa [mul_assoc] using this

/-! ### 04 -/

/-- `x.tech.check-well-definedness.04.solution` -/
theorem sol04 :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ), p.Prime →
      ∀ x : G, orderOf (x : G ⧸ N) = p →
        p ∣ orderOf x ∧ orderOf (x ^ (orderOf x / p)) = p ∧ ∃ y : G, orderOf y = p) ∧
    (let N : AddSubgroup (ZMod 6) := AddSubgroup.zmultiples 3
     (∀ a : ZMod 6, (a : ZMod 6 ⧸ N) = ((1 : ZMod 6) : ZMod 6 ⧸ N) ↔ a = 1 ∨ a = 4) ∧
     addOrderOf ((1 : ZMod 6) : ZMod 6 ⧸ N) = 3 ∧
     addOrderOf (1 : ZMod 6) = 6 ∧ addOrderOf (4 : ZMod 6) = 3 ∧
     (6/3 : ℕ) • (1 : ZMod 6) = 2 ∧ (3/3 : ℕ) • (4 : ZMod 6) = 4 ∧
     (2 : ZMod 6) ≠ 4 ∧ addOrderOf (2 : ZMod 6) = 3) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ N _ p hp x hx
    have hxk : (x : G ⧸ N) ^ orderOf x = 1 := by
      rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one, QuotientGroup.mk_one]
    have hdvd : p ∣ orderOf x := hx ▸ orderOf_dvd_of_pow_eq_one hxk
    have h0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
    have hord : orderOf (x ^ (orderOf x / p)) = p := by
      have hd : orderOf x / p ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd) hp.pos).ne'
      rw [orderOf_pow_of_dvd hd (Nat.div_dvd_of_dvd hdvd), Nat.div_div_self hdvd h0]
    exact ⟨hdvd, hord, _, hord⟩
  · intro N
    have mem : ∀ a : ZMod 6, a ∈ N ↔ a = 0 ∨ a = 3 := by
      intro a
      show a ∈ AddSubgroup.zmultiples (3 : ZMod 6) ↔ _
      constructor
      · rintro ⟨k, rfl⟩
        have h2 : ∀ k : ℤ, k • (3 : ZMod 6) = 0 ∨ k • (3 : ZMod 6) = 3 := by
          intro k
          rw [zsmul_eq_mul]
          have : ∀ c : ZMod 6, c * 3 = 0 ∨ c * 3 = 3 := by decide
          exact this _
        exact h2 k
      · rintro (rfl | rfl)
        · exact zero_mem _
        · exact AddSubgroup.mem_zmultiples _
    have o : ∀ (a : ZMod 6) (n : ℕ), 0 < n → n • a = 0 → (∀ m < n, 0 < m → m • a ≠ 0) →
        addOrderOf a = n := fun a n h1 h2 h3 => (addOrderOf_eq_iff h1).2 ⟨h2, h3⟩
    refine ⟨?_, ?_, o _ _ (by norm_num) (by decide) (by decide),
      o _ _ (by norm_num) (by decide) (by decide), by decide, by decide, by decide,
      o _ _ (by norm_num) (by decide) (by decide)⟩
    · intro a
      rw [QuotientAddGroup.eq, mem]
      revert a; decide
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      apply addOrderOf_eq_prime
      · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mem]; decide
      · rw [Ne, QuotientAddGroup.eq_zero_iff, mem]; decide

/-! ### 05 -/

open DihedralGroup in
/-- `x.tech.check-well-definedness.05.solution` -/
theorem sol05 :
    (¬ ∃ l : List (DihedralGroup 6),
      (∀ x ∈ l, ∃ i, x = sr i) ∧ Odd l.length ∧ l.prod = r 1) ∧
    (∃ i, (r 1 : DihedralGroup 6) * sr 0 = sr i) ∧
    ((r 1 : DihedralGroup 6) * sr 0) * sr 0 = r 1 ∧
    (Subgroup.zpowers (r 1 : DihedralGroup 6)).index = 2 ∧
    (Subgroup.zpowers (r 1 : DihedralGroup 6)).Normal ∧
    ∃ ε : DihedralGroup 6 →* ℤˣ, (∀ i, ε (r i) = 1) ∧ (∀ i, ε (sr i) = -1) ∧
      ε.ker = Subgroup.zpowers (r 1) := by
  let f : DihedralGroup 6 → ℤˣ := fun x => match x with
    | .r _ => 1
    | .sr _ => -1
  let ε : DihedralGroup 6 →* ℤˣ := MonoidHom.mk' f (by
    rintro (a|a) (b|b) <;> simp [f, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr])
  have hr : ∀ i, ε (r i) = 1 := fun _ => rfl
  have hs : ∀ i, ε (sr i) = -1 := fun _ => rfl
  have hker : ε.ker = Subgroup.zpowers (r 1) := by
    ext x
    rw [MonoidHom.mem_ker]
    constructor
    · intro h
      cases x with
      | r i =>
        refine ⟨(i.val : ℤ), ?_⟩
        simp
      | sr i => rw [hs] at h; exact absurd h (by decide)
    · rintro ⟨k, rfl⟩
      show ε (r 1 ^ k) = 1
      rw [map_zpow, hr, one_zpow]
  have hsurj : Function.Surjective ε := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨r 0, hr 0⟩
    · exact ⟨sr 0, hs 0⟩
  refine ⟨?_, ⟨_, r_mul_sr _ _⟩, ?_, ?_, ?_, ε, hr, hs, hker⟩
  · rintro ⟨l, hl, hodd, hprod⟩
    have key : ∀ l : List (DihedralGroup 6), (∀ x ∈ l, ∃ i, x = sr i) →
        ε l.prod = (-1) ^ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        intro h
        obtain ⟨i, rfl⟩ := h a (by simp)
        rw [List.prod_cons, map_mul, ih (fun x hx => h x (by simp [hx])), hs,
          List.length_cons, pow_succ']
    have := key l hl
    rw [hprod, hr, hodd.neg_one_pow] at this
    exact absurd this (by decide)
  · rw [mul_assoc, sr_mul_self, mul_one]
  · rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top]
    simp [Nat.card_eq_fintype_card]
  · rw [← hker]; infer_instance

/-! ### 06 -/

open DihedralGroup in
/-- the element named by a word; `true` is the letter `r`, `false` the letter `s` -/
def word (n : ℕ) (w : List Bool) : DihedralGroup n :=
  (w.map fun b => if b then r 1 else sr 0).prod

lemma word_cons (n : ℕ) (b : Bool) (w : List Bool) :
    word n (b :: w) = (if b then DihedralGroup.r 1 else DihedralGroup.sr 0) * word n w := by
  simp [word]

open DihedralGroup in
/-- `x.tech.check-well-definedness.06.solution` -/
theorem sol06 :
    -- step 1 of the argument holds
    (∀ g : DihedralGroup 3, ∃ w, word 3 w = g) ∧
    -- the omitted relation, and the two names of `r`
    ((r 1 : DihedralGroup 3) ^ 3 = 1 ∧
      word 3 [true] = r 1 ∧ word 3 [true, true, true, true] = r 1 ∧
      ((-1 : ℤˣ)) ^ ([true].count true) = -1 ∧
      ((-1 : ℤˣ)) ^ ([true, true, true, true].count true) = 1) ∧
    -- step 3 is false
    (¬ ∀ w w' : List Bool, word 3 w = word 3 w' →
      ((-1 : ℤˣ)) ^ (w.count true) = (-1) ^ (w'.count true)) ∧
    (¬ ∃ f : DihedralGroup 3 → ℤˣ, ∀ w, f (word 3 w) = (-1) ^ (w.count true)) ∧
    (¬ ∃ f : DihedralGroup 3 →* ℤˣ, f (r 1) = -1) ∧
    -- even `n`
    (∀ n : ℕ, Even n → ∃ f : DihedralGroup n →* ℤˣ, f (r 1) = -1 ∧ f (sr 0) = 1 ∧
      Function.Surjective f ∧ ∀ w, f (word n w) = (-1) ^ (w.count true)) := by
  have h1 : word 3 [true] = r 1 := by decide
  have h4 : word 3 [true, true, true, true] = r 1 := by decide
  have h3 : (r 1 : DihedralGroup 3) ^ 3 = 1 := by decide
  have a : ((-1 : ℤˣ)) ^ ([true].count true) = -1 := by decide
  have b : ((-1 : ℤˣ)) ^ ([true, true, true, true].count true) = 1 := by decide
  have ne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨?_, ⟨h3, h1, h4, a, b⟩, ?_, ?_, ?_, ?_⟩
  · have : ∀ g : DihedralGroup 3, g = word 3 [] ∨ g = word 3 [true] ∨ g = word 3 [true, true] ∨
        g = word 3 [false] ∨ g = word 3 [true, false] ∨ g = word 3 [true, true, false] := by
      decide
    intro g
    rcases this g with h|h|h|h|h|h <;> exact ⟨_, h.symm⟩
  · intro h
    have := h [true] [true, true, true, true] (h1.trans h4.symm)
    rw [a, b] at this
    exact ne this
  · rintro ⟨f, hf⟩
    have e1 := hf [true]
    have e4 := hf [true, true, true, true]
    rw [h4, ← h1, e1, a, b] at e4
    exact ne e4
  · rintro ⟨f, hf⟩
    have := congrArg f h3
    rw [map_pow, map_one, hf] at this
    exact absurd this (by decide)
  · intro n hn
    have h2 : 2 ∣ n := even_iff_two_dvd.1 hn
    let c : ZMod n →+* ZMod 2 := ZMod.castHom h2 (ZMod 2)
    let χ : ZMod 2 → ℤˣ := fun a => if a = 0 then 1 else -1
    have χadd : ∀ a b, χ (a + b) = χ a * χ b := by decide
    have χsub : ∀ a b, χ (a - b) = χ a * χ b := by decide
    have χsub' : ∀ a b, χ (b - a) = χ a * χ b := by decide
    let F : DihedralGroup n → ℤˣ := fun x => match x with
      | .r i => χ (c i)
      | .sr i => χ (c i)
    let f : DihedralGroup n →* ℤˣ := MonoidHom.mk' F (by
      rintro (i|i) (j|j) <;> simp only [F, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, map_add,
        map_sub, χadd, χsub'])
    have fr : f (r 1) = -1 := by
      show χ (c 1) = -1
      rw [map_one]; decide
    have fs : f (sr 0) = 1 := by
      show χ (c 0) = 1
      rw [map_zero]; decide
    refine ⟨f, fr, fs, ?_, ?_⟩
    · intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one f⟩
      · exact ⟨r 1, fr⟩
    · intro w
      induction w with
      | nil => simp [word]
      | cons b t ih =>
        rw [word_cons, map_mul, ih]
        cases b
        · simp [fs]
        · simp [fr, pow_succ']

/-! ### 07 -/

/-- number of cycles of a permutation, fixed points included -/
def cyc {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) : ℕ :=
  π.cycleType.card + (Fintype.card α - π.supportFinset.card)

lemma sign_cyc {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    Equiv.Perm.sign π = (-1) ^ (Fintype.card α - cyc π) ∧ cyc π ≤ Fintype.card α := by
  have hs := π.sum_cycleType
  have hle : π.supportFinset.card ≤ Fintype.card α := Finset.card_le_univ _
  have hc : π.cycleType.card ≤ π.cycleType.sum := by
    have := Multiset.card_nsmul_le_sum (s := π.cycleType) (a := 1)
      (fun x hx => le_of_lt (Equiv.Perm.one_lt_of_mem_cycleType hx))
    simpa using this
  unfold cyc
  refine ⟨?_, by omega⟩
  have e : Fintype.card α - (π.cycleType.card + (Fintype.card α - π.supportFinset.card))
      = π.cycleType.sum - π.cycleType.card := by omega
  rw [e, Equiv.Perm.sign_of_cycleType]
  have : π.cycleType.sum + π.cycleType.card
      = (π.cycleType.sum - π.cycleType.card) + 2 * π.cycleType.card := by omega
  rw [this, pow_add, pow_mul]
  simp

/-- number of inversions -/
def inv3 (π : Equiv.Perm (Fin 3)) : ℕ :=
  (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2 ∧ π p.2 < π p.1).card

/-- `x.tech.check-well-definedness.07.solution` -/
theorem sol07 :
    -- the labelling does not matter
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) (β β' : X ≃ Fin n) (σ : Equiv.Perm X),
      Equiv.Perm.sign (β'.permCongr σ) = Equiv.Perm.sign (β.permCongr σ)) ∧
    -- (a)
    (∀ (Y : Type*) [Fintype Y] [DecidableEq Y] (X : Finset Y), X.Nonempty →
      ∀ σ : Equiv.Perm Y, (∀ y ∉ X, σ y = y) →
        ∃ h : ∀ y, σ y ∈ X ↔ y ∈ X,
          ∀ (βY : Y ≃ Fin (Fintype.card Y)) (βX : X ≃ Fin X.card),
            Equiv.Perm.sign (βY.permCongr σ)
              = Equiv.Perm.sign (βX.permCongr (σ.subtypePerm h))) ∧
    -- the cycles of `σ` are those of `σ_X` together with `m - n` fixed points
    (∀ (Y : Type*) [Fintype Y] [DecidableEq Y] (X : Finset Y) (σ : Equiv.Perm Y),
      (∀ y ∉ X, σ y = y) → ∀ h : ∀ y, σ y ∈ X ↔ y ∈ X,
        cyc σ = cyc (σ.subtypePerm h) + (Fintype.card Y - X.card)) ∧
    -- labellings that fit
    (∀ (Y : Type*) [Fintype Y] [DecidableEq Y] (X : Finset Y) (σ : Equiv.Perm Y),
      (∀ y ∉ X, σ y = y) → ∀ h : ∀ y, σ y ∈ X ↔ y ∈ X,
        ∃ (βY : Y ≃ Fin (Fintype.card Y)) (βX : X ≃ Fin X.card),
          (∀ x : X, (βY x : ℕ) = (βX x : ℕ)) ∧
          (∀ j : Fin (Fintype.card Y), X.card ≤ (j : ℕ) → βY.permCongr σ j = j) ∧
          ∀ (j : Fin (Fintype.card Y)) (i : Fin X.card), (j : ℕ) = i →
            (βY.permCongr σ j : ℕ) = βX.permCongr (σ.subtypePerm h) i) ∧
    -- the sign through the number of cycles
    (∀ (N : ℕ) (π : Equiv.Perm (Fin N)), Equiv.Perm.sign π = (-1) ^ (N - cyc π)) ∧
    -- (b): yes, the number of inversions depends on the labelling
    (∃ (σ : Equiv.Perm (Fin 3)) (β β' : Fin 3 ≃ Fin 3),
      inv3 (β.permCongr σ) = 1 ∧ inv3 (β'.permCongr σ) = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ _ n β β' σ
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr]
  · intro Y _ _ X _ σ hfix
    have h : ∀ y, σ y ∈ X ↔ y ∈ X := by
      intro y
      by_cases hy : y ∈ X
      · refine iff_of_true ?_ hy
        by_contra hc
        have := σ.injective (hfix _ hc)
        exact hc (this.symm ▸ hy)
      · rw [hfix y hy]
    refine ⟨h, fun βY βX => ?_⟩
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr]
    symm
    convert Equiv.Perm.sign_subtypePerm σ h fun y hy => ?_
    by_contra hc
    exact hy (hfix y hc)
  · intro Y _ _ X σ hfix h
    have e : Equiv.Perm.ofSubtype (σ.subtypePerm h) = σ :=
      Equiv.Perm.ofSubtype_subtypePerm h fun y hy => by
        by_contra hc
        exact hy (hfix y hc)
    have ct : σ.cycleType = (σ.subtypePerm h).cycleType := by
      conv_lhs => rw [← e]
      convert Equiv.Perm.cycleType_ofSubtype (g := σ.subtypePerm h)
    have s1 := σ.sum_cycleType
    have s2 := (σ.subtypePerm h).sum_cycleType
    have l2 : (σ.subtypePerm h).supportFinset.card ≤ X.card := by
      simpa using Finset.card_le_univ (σ.subtypePerm h).supportFinset
    have l3 : X.card ≤ Fintype.card Y := Finset.card_le_univ _
    unfold cyc
    rw [ct] at s1 ⊢
    rw [Fintype.card_coe]
    omega
  · intro Y _ _ X σ hfix h
    have hc : Fintype.card {y // ¬ y ∈ X} = Fintype.card Y - X.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hle : X.card ≤ Fintype.card Y := Finset.card_le_univ _
    let βX : X ≃ Fin X.card := X.equivFin
    let βY : Y ≃ Fin (Fintype.card Y) :=
      (Equiv.sumCompl (fun y => y ∈ X)).symm.trans
        ((Equiv.sumCongr βX (Fintype.equivFinOfCardEq hc)).trans
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hle))))
    have val : ∀ x : X, (βY x : ℕ) = (βX x : ℕ) := by
      intro x
      simp [βY, Equiv.sumCompl_symm_apply_of_pos x.2]
    have pre : ∀ (j : Fin (Fintype.card Y)) (i : Fin X.card), (j : ℕ) = i →
        βY.symm j = (βX.symm i : Y) := by
      intro j i hji
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      rw [val, Equiv.apply_symm_apply, hji]
    refine ⟨βY, βX, val, ?_, ?_⟩
    · intro j hj
      have : βY.symm j ∉ X := by
        intro hm
        have h1 := val ⟨_, hm⟩
        simp only [Equiv.apply_symm_apply] at h1
        have h2 := (βX ⟨_, hm⟩).isLt
        omega
      rw [Equiv.permCongr_apply, hfix _ this, Equiv.apply_symm_apply]
    · intro j i hji
      rw [Equiv.permCongr_apply, Equiv.permCongr_apply, pre j i hji]
      exact val ⟨σ (βX.symm i : Y), (h _).2 (βX.symm i).2⟩
  · intro N π
    simpa using (sign_cyc π).1
  · refine ⟨Equiv.swap 0 1, Equiv.refl _, Equiv.swap 1 2, ?_, ?_⟩ <;> decide

/-! ### 08 -/

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `x.tech.check-well-definedness.08.solution` -/
theorem sol08 :
    -- Z, the non-zero scalar matrices, is the centre
    (Subgroup.center (GL (Fin 2) (ZMod 5))
      = (Matrix.GeneralLinearGroup.scalar (Fin 2)).range) ∧
    (∀ (l : ZMod 5) (A : Matrix (Fin 2) (Fin 2) (ZMod 5)), (l • A).det = l^2 * A.det) ∧
    -- (a) false
    (¬ ∃ f : GL (Fin 2) (ZMod 5) ⧸ Subgroup.center (GL (Fin 2) (ZMod 5)) → (ZMod 5)ˣ,
      ∀ A : GL (Fin 2) (ZMod 5), f A = Matrix.GeneralLinearGroup.det A) ∧
    -- the squares
    (∀ u : (ZMod 5)ˣ, IsSquare u ↔ (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4) ∧
    -- (b) true
    (∃ f : GL (Fin 2) (ZMod 5) ⧸ Subgroup.center (GL (Fin 2) (ZMod 5)) →* ℤˣ,
      Function.Surjective f ∧
      (∀ A : GL (Fin 2) (ZMod 5),
        f A = if IsSquare (Matrix.GeneralLinearGroup.det A) then 1 else -1) ∧
      Nat.card f.ker = 60) ∧
    Nat.card (GL (Fin 2) (ZMod 5)) = 480 ∧
    Nat.card (Subgroup.center (GL (Fin 2) (ZMod 5))) = 4 ∧
    Nat.card (GL (Fin 2) (ZMod 5) ⧸ Subgroup.center (GL (Fin 2) (ZMod 5))) = 120 := by
  have hZ := Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := ZMod 5)
  have hdet : ∀ (l : ZMod 5) (A : Matrix (Fin 2) (Fin 2) (ZMod 5)), (l • A).det = l^2 * A.det := by
    intro l A
    rw [Matrix.det_smul, Fintype.card_fin]
  have dscal : ∀ u : (ZMod 5)ˣ,
      Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = u^2 := by
    intro u
    apply Units.ext
    simp [Matrix.scalar_apply, pow_two]
  have sq : ∀ u : (ZMod 5)ˣ, IsSquare u ↔ (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4 := by
    unfold IsSquare; decide
  -- the character of the units
  let χ : (ZMod 5)ˣ →* ℤˣ := MonoidHom.mk' (fun u => if IsSquare u then 1 else -1) (by
    unfold IsSquare; decide)
  have χsq : ∀ u, χ (u^2) = 1 := by
    intro u
    show (if IsSquare (u^2) then (1:ℤˣ) else -1) = 1
    rw [if_pos (IsSquare.sq u)]
  let φ : GL (Fin 2) (ZMod 5) →* ℤˣ := χ.comp Matrix.GeneralLinearGroup.det
  have hle : Subgroup.center (GL (Fin 2) (ZMod 5)) ≤ φ.ker := by
    rw [hZ]
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    show χ _ = 1
    rw [dscal, χsq]
  let f := QuotientGroup.lift _ φ hle
  have hsurj : Function.Surjective f := by
    have d2 : (Matrix.of ![![(2:ZMod 5), 0], ![0, 1]]).det ≠ 0 := by
      rw [Matrix.det_fin_two]; decide
    let D : GL (Fin 2) (ZMod 5) := Matrix.GeneralLinearGroup.mkOfDetNeZero _ d2
    have hD : ((Matrix.GeneralLinearGroup.det D : (ZMod 5)ˣ) : ZMod 5) = 2 := by
      show (Matrix.of ![![(2:ZMod 5), 0], ![0, 1]]).det = 2
      rw [Matrix.det_fin_two]; decide
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one f⟩
    · refine ⟨(D : GL (Fin 2) (ZMod 5) ⧸ _), ?_⟩
      show (if IsSquare (Matrix.GeneralLinearGroup.det D) then (1:ℤˣ) else -1) = -1
      rw [if_neg]
      rw [sq, hD]; decide
  have hG : Nat.card (GL (Fin 2) (ZMod 5)) = 480 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two]
  have hC : Nat.card (Subgroup.center (GL (Fin 2) (ZMod 5))) = 4 := by
    have inj : Function.Injective (Matrix.GeneralLinearGroup.scalar (R := ZMod 5) (Fin 2)) := by
      intro u v h
      apply Units.ext
      have := congrArg (fun M : GL (Fin 2) (ZMod 5) => (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 0) h
      simpa [Matrix.scalar_apply] using this
    rw [hZ, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    decide
  have hQ : Nat.card (GL (Fin 2) (ZMod 5) ⧸ Subgroup.center (GL (Fin 2) (ZMod 5))) = 120 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (GL (Fin 2) (ZMod 5)))
    rw [hG, hC] at this
    omega
  have hker : Nat.card f.ker = 60 := by
    have h1 := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top, hQ] at h1
    have : Nat.card ℤˣ = 2 := by simp [Nat.card_eq_fintype_card]
    rw [this] at h1
    omega
  refine ⟨hZ, hdet, ?_, sq, ⟨f, hsurj, fun A => rfl, hker⟩, hG, hC, hQ⟩
  rintro ⟨g, hg⟩
  let u2 : (ZMod 5)ˣ := Units.mk0 2 (by decide)
  have e : ((Matrix.GeneralLinearGroup.scalar (Fin 2) u2 : GL (Fin 2) (ZMod 5)) :
      GL (Fin 2) (ZMod 5) ⧸ Subgroup.center (GL (Fin 2) (ZMod 5)))
      = ((1 : GL (Fin 2) (ZMod 5)) : GL (Fin 2) (ZMod 5) ⧸ _) := by
    rw [QuotientGroup.mk_one, QuotientGroup.eq_one_iff, hZ]
    exact ⟨u2, rfl⟩
  have := congrArg g e
  rw [hg, hg, dscal, map_one] at this
  have := congrArg Units.val this
  exact absurd this (by decide)

/-! ### 09 -/

/-- every element of `ℚ/ℤ` is `m` times an element, for `m ≠ 0` -/
lemma divisible (m : ℤ) (hm : m ≠ 0) (a : AddCircle (1:ℚ)) : ∃ b, m • b = a := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨((x / m : ℚ) : AddCircle (1:ℚ)), ?_⟩
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ x (Int.cast_ne_zero.2 hm)]

lemma finite_image_zero (f : AddCircle (1:ℚ) →+ AddCircle (1:ℚ))
    (hf : (Set.range f).Finite) : f = 0 := by
  have : Finite f.range := by
    have : (f.range : Set (AddCircle (1:ℚ))).Finite := by rwa [AddMonoidHom.coe_range]
    exact this.to_subtype
  have hm : (Nat.card f.range : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := f.range)).ne'
  refine AddMonoidHom.ext fun a => ?_
  obtain ⟨b, hb⟩ := divisible _ hm a
  have h0 : Nat.card f.range • (⟨f b, b, rfl⟩ : f.range) = 0 := card_nsmul_eq_zero'
  have h1 := congrArg Subtype.val h0
  rw [AddSubgroupClass.coe_nsmul] at h1
  rw [← hb, map_zsmul, natCast_zsmul, AddMonoidHom.zero_apply]
  exact h1

/-- `x.tech.check-well-definedness.09.solution` -/
theorem sol09 :
    (∀ f : AddCircle (1:ℚ) →+ ZMod 6, f = 0) ∧
    Nat.card (AddCircle (1:ℚ) →+ ZMod 6) = 1 ∧
    (∀ f : AddCircle (1:ℚ) →+ AddCircle (1:ℚ), (Set.range f).Finite → f = 0) ∧
    Nat.card {f : AddCircle (1:ℚ) →+ AddCircle (1:ℚ) // (Set.range f).Finite} = 1 ∧
    (∀ k : ℤ, k ≠ 0 → Function.Surjective (zsmulAddGroupHom k : AddCircle (1:ℚ) →+ _)) ∧
    (∀ k : ℤ, k ≠ 0 →
      (Set.range (zsmulAddGroupHom k : AddCircle (1:ℚ) →+ _)).Infinite) ∧
    addOrderOf ((1/6 : ℚ) : AddCircle (1:ℚ)) = 6 ∧
    Nonempty (ZMod 6 ≃+ AddSubgroup.zmultiples ((1/6 : ℚ) : AddCircle (1:ℚ))) := by
  have z6 : ∀ f : AddCircle (1:ℚ) →+ ZMod 6, f = 0 := by
    intro f
    refine AddMonoidHom.ext fun a => ?_
    obtain ⟨b, hb⟩ := divisible 6 (by norm_num) a
    rw [← hb, map_zsmul, AddMonoidHom.zero_apply]
    have : ∀ c : ZMod 6, (6:ℤ) • c = 0 := by decide
    exact this _
  have zf : Set.range (0 : AddCircle (1:ℚ) →+ AddCircle (1:ℚ)) = {0} := by
    ext; simp [eq_comm]
  have ho : addOrderOf ((1/6 : ℚ) : AddCircle (1:ℚ)) = 6 := by
    have := AddCircle.addOrderOf_period_div (p := (1:ℚ)) (n := 6) (by norm_num)
    simpa using this
  have inf : Infinite (AddCircle (1:ℚ)) := by
    refine not_finite_iff_infinite.1 fun _ => ?_
    have := Fintype.ofFinite (AddCircle (1:ℚ))
    have h := AddCircle.addOrderOf_period_div (p := (1:ℚ))
      (n := Fintype.card (AddCircle (1:ℚ)) + 1) (Nat.succ_pos _)
    have le := addOrderOf_le_card_univ
      (x := ((1 / ((Fintype.card (AddCircle (1:ℚ)) + 1 : ℕ) : ℚ) : ℚ) : AddCircle (1:ℚ)))
    rw [h] at le
    exact Nat.not_succ_le_self (Fintype.card (AddCircle (1:ℚ))) (by convert le)
  have big : ∀ k : ℤ, k ≠ 0 →
      (Set.range (zsmulAddGroupHom k : AddCircle (1:ℚ) →+ _)).Infinite := by
    intro k hk
    have hs : Function.Surjective (zsmulAddGroupHom k : AddCircle (1:ℚ) →+ _) :=
      fun a => divisible k hk a
    rw [hs.range_eq]
    exact Set.infinite_univ
  refine ⟨z6, ?_, finite_image_zero, ?_, fun k hk a => divisible k hk a, big, ho, ?_⟩
  · have : Unique (AddCircle (1:ℚ) →+ ZMod 6) := ⟨⟨0⟩, z6⟩
    exact Nat.card_unique
  · have : Unique {f : AddCircle (1:ℚ) →+ AddCircle (1:ℚ) // (Set.range f).Finite} :=
      ⟨⟨⟨0, by rw [zf]; exact Set.finite_singleton _⟩⟩,
        fun f => Subtype.ext (finite_image_zero f.1 f.2)⟩
    exact Nat.card_unique
  · have hc : Nat.card (AddSubgroup.zmultiples ((1/6 : ℚ) : AddCircle (1:ℚ))) = 6 := by
      rw [Nat.card_zmultiples, ho]
    exact ⟨(zmodAddCyclicAddEquiv inferInstance).trans (AddEquiv.refl _) |> fun e =>
      (ZMod.ringEquivCongr hc.symm).toAddEquiv.trans e⟩

end Arche.Lessons.Sol.L8.B54
