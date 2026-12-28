import Mathlib
import Arche.Lessons.Games.Soldiers

/-!
Certificates for claims of the long inquiry `kill` (`library/inquiries/kill`), batch KI4.
-/

namespace Arche.Lessons.Claims.KI4

/-! ## A strange currency -/

/-- A purse: coins of value one, three and four. -/
abbrev Purse := ℕ × ℕ × ℕ

/-- The four exchanges. -/
inductive Step : Purse → Purse → Prop
  | ones (a b c : ℕ) : Step (a + 3, b, c) (a, b + 1, c)
  | oneThree (a b c : ℕ) : Step (a + 1, b + 1, c) (a, b, c + 1)
  | twoOnesFour (a b c : ℕ) : Step (a + 2, b, c + 1) (a, b + 2, c)
  | threes (a b c : ℕ) : Step (a, b + 3, c) (a + 1, b, c + 2)

def count (p : Purse) : ℕ := p.1 + p.2.1 + p.2.2

def value (p : Purse) : ℕ := p.1 + 3 * p.2.1 + 4 * p.2.2

def Stuck (p : Purse) : Prop := ∀ p', ¬ Step p p'

lemma step_spec {a b : Purse} (h : Step a b) :
    3 * count b + b.2.1 < 3 * count a + a.2.1 ∧ count b ≤ count a ∧ value b = value a := by
  cases h <;> simp [count, value] <;> omega

lemma reach_spec {a b : Purse} (h : Relation.ReflTransGen Step a b) :
    count b ≤ count a ∧ value b = value a := by
  induction h with
  | refl => exact ⟨le_rfl, rfl⟩
  | tail _ h ih =>
    have := step_spec h
    exact ⟨by omega, by omega⟩

lemma exists_end (p : Purse) : ∃ e, Relation.ReflTransGen Step p e ∧ Stuck e := by
  induction h : 3 * count p + p.2.1 using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    by_cases hs : Stuck p
    · exact ⟨p, .refl, hs⟩
    · simp only [Stuck, not_forall, not_not] at hs
      obtain ⟨p', hp'⟩ := hs
      obtain ⟨e, he, hse⟩ := ih _ (h ▸ (step_spec hp').1) p' rfl
      exact ⟨e, .head hp' he, hse⟩

lemma stuck_bounds {p : Purse} (h : Stuck p) :
    p.1 ≤ 2 ∧ p.2.1 ≤ 2 ∧ (p.1 = 0 ∨ p.2.1 = 0) ∧ (p.1 ≤ 1 ∨ p.2.2 = 0) := by
  obtain ⟨a, b, c⟩ := p
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> by_contra hc
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
    exact h _ (.ones _ _ _)
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
    exact h _ (.threes _ _ _)
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact h _ (.oneThree _ _ _)
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    exact h _ (.twoOnesFour _ _ _)

lemma stuck_value_inj {p q : Purse} (hp : Stuck p) (hq : Stuck q) (h : value p = value q) :
    p = q := by
  have h1 := stuck_bounds hp
  have h2 := stuck_bounds hq
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  simp only [value] at h h1 h2
  simp only [Prod.mk.injEq]
  obtain ⟨ha, hb, hab, hac⟩ := h1
  obtain ⟨ha', hb', hab', hac'⟩ := h2
  interval_cases a <;> interval_cases b <;> interval_cases a' <;> interval_cases b' <;> omega

/-- The stuck purses are those of the list `c^k`, `bc^k`, `b^2c^k`, `ac^k` and `a^2`. -/
lemma stuck_iff (e : Purse) : Stuck e ↔
    (∃ k, e = (0, 0, k) ∨ e = (0, 1, k) ∨ e = (0, 2, k) ∨ e = (1, 0, k)) ∨ e = (2, 0, 0) := by
  constructor
  · intro h
    have hb := stuck_bounds h
    obtain ⟨a, b, c⟩ := e
    obtain ⟨ha, hb, hab, hac⟩ := hb
    dsimp only at ha hb hab hac
    simp only [Prod.mk.injEq]
    by_cases h2 : a = 2
    · exact Or.inr ⟨h2, by omega, by omega⟩
    · refine Or.inl ⟨c, ?_⟩
      simp only [and_true]
      omega
  · rintro (⟨k, rfl | rfl | rfl | rfl⟩ | rfl) p' hs <;> cases hs

lemma exists_stuck_value (n : ℕ) : ∃ e : Purse, Stuck e ∧ value e = n := by
  obtain ⟨e, he, hs⟩ := exists_end (n, 0, 0)
  exact ⟨e, hs, by rw [(reach_spec he).2]; simp [value]⟩

/-- strange-currency -/
theorem strange_currency :
    (¬ ∃ f : ℕ → Purse, ∀ n, Step (f n) (f (n + 1))) ∧
    (∀ p : Purse, ∃! e, Relation.ReflTransGen Step p e ∧ Stuck e) ∧
    (∀ p e : Purse, Relation.ReflTransGen Step p e → Stuck e →
      ∀ q : Purse, value q = value p → count e ≤ count q) ∧
    (∀ e : Purse, Stuck e ↔
      (∃ k, e = (0, 0, k) ∨ e = (0, 1, k) ∨ e = (0, 2, k) ∨ e = (1, 0, k)) ∨ e = (2, 0, 0)) ∧
    (∀ n : ℕ, ∃! e : Purse, Stuck e ∧ value e = n) ∧
    (value (0, 2, 0) = 6 ∧
      (∀ q : Purse, value q = 6 → q ≠ (0, 2, 0) → count (0, 2, 0) < count q) ∧
      ((6 % 4 % 3, 6 % 4 / 3, 6 / 4) : Purse) = (2, 0, 1) ∧ value (2, 0, 1) = 6 ∧
      count (0, 2, 0) = 2 ∧ count (2, 0, 1) = 3 ∧ Step (2, 0, 1) (0, 2, 0)) := by
  refine ⟨?_, ?_, ?_, stuck_iff, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have key : ∀ n, 3 * count (f n) + (f n).2.1 + n ≤ 3 * count (f 0) + (f 0).2.1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := (step_spec (hf n)).1
        omega
    have := key (3 * count (f 0) + (f 0).2.1 + 1)
    omega
  · intro p
    obtain ⟨e, he, hs⟩ := exists_end p
    refine ⟨e, ⟨he, hs⟩, ?_⟩
    rintro e' ⟨he', hs'⟩
    exact stuck_value_inj hs' hs (by rw [(reach_spec he').2, (reach_spec he).2])
  · intro p e he hs q hq
    obtain ⟨e', he', hs'⟩ := exists_end q
    have : e' = e := stuck_value_inj hs' hs
      (by rw [(reach_spec he').2, (reach_spec he).2, hq])
    exact this ▸ (reach_spec he').1
  · intro n
    obtain ⟨e, hs, hv⟩ := exists_stuck_value n
    exact ⟨e, ⟨hs, hv⟩, fun e' h' => stuck_value_inj h'.1 hs (h'.2.trans hv.symm)⟩
  · refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, .twoOnesFour 0 0 0⟩
    rintro ⟨a, b, c⟩ hv hne
    simp only [value] at hv
    simp only [ne_eq, Prod.mk.injEq] at hne
    simp only [count]
    have hc : c ≤ 1 := by omega
    have hb : b ≤ 2 := by omega
    interval_cases c <;> interval_cases b <;> omega

/-! ## Two that vanish -/

open MvPolynomial in
/-- sum-of-nilpotents -/
theorem sum_of_nilpotents (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∀ (R : Type*) [CommRing R] (u v : R), u ^ m = 0 → v ^ n = 0 →
      (u + v) ^ (m + n - 1) = 0) ∧
    (Ideal.Quotient.mk (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ) ^ m, X 1 ^ n})
      (X 0 + X 1)) ^ (m + n - 2) ≠ 0 := by
  constructor
  · intro R _ u v hu hv
    exact (Commute.all u v).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hu hv (by omega)
  · rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem]
    intro hmem
    set d : Fin 2 →₀ ℕ := Finsupp.single 0 (m - 1) + Finsupp.single 1 (n - 1) with hd
    have hc : ((X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ^ (m + n - 2)).coeff d
        = ((m + n - 2).choose (m - 1) : ℚ) := by
      rw [add_pow, coeff_sum, Finset.sum_eq_single (m - 1)]
      · have e : m + n - 2 - (m - 1) = n - 1 := by omega
        rw [e, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, ← C_eq_natCast, mul_comm,
          coeff_C_mul, coeff_monomial, ite_eq_left hd.symm]
        simp
      · intro k _ hk
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, ← C_eq_natCast, mul_comm,
          coeff_C_mul, coeff_monomial, ite_eq_right, mul_zero]
        intro h
        apply hk
        have := DFunLike.congr_fun h 0
        simpa [hd] using this.symm
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    have hne : ((X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ^ (m + n - 2)).coeff d ≠ 0 := by
      rw [hc]
      exact_mod_cast (Nat.choose_pos (by omega : m - 1 ≤ m + n - 2)).ne'
    have gens : ({(X 0 : MvPolynomial (Fin 2) ℚ) ^ m, X 1 ^ n} : Set (MvPolynomial (Fin 2) ℚ))
        = (fun s => monomial s (1 : ℚ)) '' {Finsupp.single 0 m, Finsupp.single 1 n} := by
      rw [Set.image_pair, X_pow_eq_monomial, X_pow_eq_monomial]
    rw [gens, mem_ideal_span_monomial_image] at hmem
    obtain ⟨s, hs, hle⟩ := hmem d (mem_support_iff.2 hne)
    rcases hs with rfl | rfl
    · have := hle 0
      simp [hd] at this
      omega
    · have := hle 1
      simp [hd] at this
      omega

/-! ## Eliminating a letter -/

open MvPolynomial in
/-- The ideal generated by `x^2 - 2` and `y^2 - 3`. -/
noncomputable def rootIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0 ^ 2 - 2, X 1 ^ 2 - 3}

/-- A model in which `x` and `y` are the two square roots. -/
abbrev Model := QuadraticAlgebra (QuadraticAlgebra ℚ 2 0) 3 0

def rx : Model := ⟨⟨0, 1⟩, 0⟩

def ry : Model := ⟨0, 1⟩

lemma rx_sq : rx ^ 2 = 2 := by
  rw [sq]
  ext <;> simp [rx, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat]

lemma ry_sq : ry ^ 2 = 3 := by
  rw [sq]
  ext <;> simp [ry, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat]

lemma four_solutions :
    let a : ℂ := (Real.sqrt 2 : ℝ);
    let b : ℂ := (Real.sqrt 3 : ℝ);
    [a + b, a - b, -a + b, -a - b].Nodup ∧
    ∀ t : ℂ, t ^ 4 - 10 * t ^ 2 + 1 = 0 ↔ t ∈ [a + b, a - b, -a + b, -a - b] := by
  intro a b
  have ha : a ^ 2 = 2 := by
    simp only [a, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have hb : b ^ 2 = 3 := by
    simp only [b, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    norm_num
  have a0 : a ≠ 0 := by
    intro h; rw [h] at ha; norm_num at ha
  have b0 : b ≠ 0 := by
    intro h; rw [h] at hb; norm_num at hb
  have ab : a ≠ b := by
    intro h; rw [h, hb] at ha; norm_num at ha
  have ab' : a ≠ -b := by
    intro h; rw [h, neg_sq, hb] at ha; norm_num at ha
  refine ⟨?_, fun t => ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨fun h => b0 ?_, fun h => a0 ?_, fun h => ab' ?_⟩,
      ⟨fun h => ab ?_, fun h => a0 ?_⟩, fun h => b0 ?_⟩
    · linear_combination h / 2
    · linear_combination h / 2
    · linear_combination h / 2
    · linear_combination h / 2
    · linear_combination h / 2
    · linear_combination h / 2
  · have e : t ^ 4 - 10 * t ^ 2 + 1
        = (t - (a + b)) * (t - (a - b)) * (t - (-a + b)) * (t - (-a - b)) := by
      linear_combination (2 * t ^ 2 + (1 - a ^ 2 + b ^ 2)) * ha
        + (2 * t ^ 2 - (1 - a ^ 2 + b ^ 2)) * hb
    simp only [e, mul_eq_zero, sub_eq_zero, List.mem_cons, List.not_mem_nil, or_false, or_assoc]

/-- root-sum -/
theorem root_sum :
    let s : MvPolynomial (Fin 2) ℚ ⧸ rootIdeal :=
      Ideal.Quotient.mk rootIdeal (MvPolynomial.X 0 + MvPolynomial.X 1);
    s ^ 4 - 10 * s ^ 2 + 1 = 0 ∧ LinearIndependent ℚ ![1, s, s ^ 2, s ^ 3] ∧
      (let a : ℂ := (Real.sqrt 2 : ℝ);
       let b : ℂ := (Real.sqrt 3 : ℝ);
       [a + b, a - b, -a + b, -a - b].Nodup ∧
       ∀ t : ℂ, t ^ 4 - 10 * t ^ 2 + 1 = 0 ↔ t ∈ [a + b, a - b, -a + b, -a - b]) := by
  intro s
  set x := Ideal.Quotient.mk rootIdeal (MvPolynomial.X 0) with hx
  set y := Ideal.Quotient.mk rootIdeal (MvPolynomial.X 1) with hy
  have hs : s = x + y := by simp [s, hx, hy]
  have x2 : x ^ 2 = 2 := by
    have : Ideal.Quotient.mk rootIdeal (MvPolynomial.X 0 ^ 2 - 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    rw [map_sub, map_pow, map_ofNat, sub_eq_zero] at this
    exact this
  have y2 : y ^ 2 = 3 := by
    have : Ideal.Quotient.mk rootIdeal (MvPolynomial.X 1 ^ 2 - 3) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    rw [map_sub, map_pow, map_ofNat, sub_eq_zero] at this
    exact this
  refine ⟨?_, ?_, four_solutions⟩
  · rw [hs]
    linear_combination (x ^ 2 + 4 * x * y + 6 * y ^ 2 - 8) * x2 + (4 * x * y + y ^ 2 + 5) * y2
  · let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Model := MvPolynomial.aeval ![rx, ry]
    have hI : ∀ a ∈ rootIdeal, φ a = 0 := by
      intro a ha
      have : rootIdeal ≤ RingHom.ker φ.toRingHom := by
        rw [rootIdeal, Ideal.span_le]
        rintro p (rfl | rfl)
        · simp [φ, RingHom.mem_ker, rx_sq]
        · simp [φ, RingHom.mem_ker, ry_sq]
      exact this ha
    let ψ := Ideal.Quotient.liftₐ rootIdeal φ hI
    have ψs : ψ s = rx + ry := by
      change φ (MvPolynomial.X 0 + MvPolynomial.X 1) = rx + ry
      simp [φ]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h := congrArg ψ hg
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, map_smul, map_pow, map_one, map_zero, ψs] at h
    have e2 : (rx + ry) ^ 2 = 5 + 2 * (rx * ry) := by
      linear_combination rx_sq + ry_sq
    have e3 : (rx + ry) ^ 3 = 11 * rx + 9 * ry := by
      linear_combination (rx + 3 * ry) * rx_sq + (3 * rx + ry) * ry_sq
    rw [e2, e3] at h
    have h1 := congrArg (fun z : Model => z.re.re) h
    have h2 := congrArg (fun z : Model => z.re.im) h
    have h3 := congrArg (fun z : Model => z.im.re) h
    have h4 := congrArg (fun z : Model => z.im.im) h
    simp [rx, ry, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one] at h1 h2 h3 h4
    intro i
    fin_cases i <;> simp <;> linarith

/-! ## The clock with 72 hours -/

lemma clock_aux : ∀ a : ZMod 72,
    ZMod.castHom (show 2 ∣ 72 by norm_num) (ZMod 2) a = 0 →
    ZMod.castHom (show 3 ∣ 72 by norm_num) (ZMod 3) a = 0 → ∃ b, a = 6 * b := by
  decide +kernel

/-- clock-72 -/
theorem clock_72.{u} (a : ZMod 72) :
    List.TFAE [∀ (K : Type u) [Field K] (f : ZMod 72 →+* K), f a = 0,
      ∃ b : ZMod 72, a = 6 * b,
      ∃ k : ℕ, 1 ≤ k ∧ a ^ k = 0] := by
  tfae_have 1 → 2 := by
    intro h
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h2 := h (ULift.{u} (ZMod 2))
      ((ULift.ringEquiv.symm : ZMod 2 ≃+* ULift.{u} (ZMod 2)).toRingHom.comp
        (ZMod.castHom (show 2 ∣ 72 by norm_num) (ZMod 2)))
    have h3 := h (ULift.{u} (ZMod 3))
      ((ULift.ringEquiv.symm : ZMod 3 ≃+* ULift.{u} (ZMod 3)).toRingHom.comp
        (ZMod.castHom (show 3 ∣ 72 by norm_num) (ZMod 3)))
    exact clock_aux a (congrArg ULift.down h2) (congrArg ULift.down h3)
  tfae_have 2 → 3 := by
    rintro ⟨b, rfl⟩
    refine ⟨3, by norm_num, ?_⟩
    have : (6 : ZMod 72) ^ 3 = 0 := by decide
    rw [mul_pow, this, zero_mul]
  tfae_have 3 → 1 := by
    rintro ⟨k, _, hk⟩ K _ f
    exact eq_zero_of_pow_eq_zero (n := k) (by rw [← map_pow, hk, map_zero])
  tfae_finish

/-! ## Peg soldiers -/

open Arche.Lessons.Games.Soldiers in
/-- soldiers-value -/
theorem soldiers_value {s t : Finset (ℤ × ℤ)} (hs : ∀ p ∈ s, p.2 ≤ 0)
    (h : Relation.ReflTransGen Move s t) : ∀ p ∈ t, p.2 ≠ 5 := by
  rintro ⟨a, j⟩ hp (rfl : j = 5)
  exact soldiers hs h a hp

end Arche.Lessons.Claims.KI4
