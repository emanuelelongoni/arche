import Mathlib

/-!
Certificates for claims of the inquiry `unique-factorisation`
(`library/inquiries/unique-factorisation/mathematics.yaml`), batch UF4.
-/

namespace Arche.Lessons.Claims.UF4

/-! ### Thirds -/

private theorem unit_of_norm_one3 {z : ℤ√(-3)} (h : z.re ^ 2 + 3 * z.im ^ 2 = 1) : IsUnit z := by
  apply (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mp
  rw [Zsqrtd.norm_def]
  linear_combination h

private theorem irreducible_of_norm_four3 (z : ℤ√(-3)) (hz : z.re ^ 2 + 3 * z.im ^ 2 = 4) :
    Irreducible z := by
  have hN : ∀ a : ℤ√(-3), a.norm = a.re ^ 2 + 3 * a.im ^ 2 := by
    intro a
    rw [Zsqrtd.norm_def]
    ring
  have no2 : ∀ a : ℤ√(-3), a.norm ≠ 2 := by
    intro a h
    rw [hN] at h
    have h1 : a.im = 0 := by
      have : a.im ^ 2 < 1 := by nlinarith [sq_nonneg a.re]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by nlinarith [sq_nonneg a.im])
    rw [h1] at h
    have h2 : a.re ≤ 1 := by nlinarith
    have h3 : -1 ≤ a.re := by nlinarith
    have h4 : a.re = -1 ∨ a.re = 0 ∨ a.re = 1 := by omega
    rcases h4 with e | e | e <;> rw [e] at h <;> norm_num at h
  constructor
  · intro hu
    have h1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mpr hu
    rw [hN] at h1
    omega
  · intro a b hab
    have hm : a.norm * b.norm = 4 := by
      rw [← Zsqrtd.norm_mul, ← hab, hN, hz]
    have ha0 : 0 ≤ a.norm := by rw [hN]; positivity
    have hb0 : 0 ≤ b.norm := by rw [hN]; positivity
    have hdvd : a.norm ∣ 4 := ⟨b.norm, hm.symm⟩
    have hle : a.norm ≤ 4 := Int.le_of_dvd (by norm_num) hdvd
    have h4 : a.norm = 0 ∨ a.norm = 1 ∨ a.norm = 2 ∨ a.norm = 3 ∨ a.norm = 4 := by omega
    rcases h4 with e | e | e | e | e
    · rw [e] at hm; omega
    · left
      exact unit_of_norm_one3 (by rw [← hN]; exact e)
    · exact absurd e (no2 a)
    · rw [e] at hm; omega
    · right
      rw [e] at hm
      exact unit_of_norm_one3 (by rw [← hN]; omega)

/-- The ring `ℤ[ω]` with `ω² = ω - 1`, that is `ω = (1 + √-3)/2`. -/
abbrev Eis : Type := QuadraticAlgebra ℤ (-1) 1

private def nrm (z : Eis) : ℤ := z.re ^ 2 + z.re * z.im + z.im ^ 2

private theorem nrm_mul (a b : Eis) : nrm (a * b) = nrm a * nrm b := by
  simp only [nrm, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  ring

private theorem nrm_nonneg (a : Eis) : 0 ≤ nrm a := by
  unfold nrm
  nlinarith [sq_nonneg (2 * a.re + a.im), sq_nonneg a.im]

private theorem nrm_ne_two (a : Eis) : nrm a ≠ 2 := by
  intro h
  unfold nrm at h
  have h1 : a.im ≤ 1 := by nlinarith [sq_nonneg (2 * a.re + a.im)]
  have h2 : -1 ≤ a.im := by nlinarith [sq_nonneg (2 * a.re + a.im)]
  have h3 : a.re ≤ 1 := by nlinarith [sq_nonneg (a.re + 2 * a.im)]
  have h4 : -1 ≤ a.re := by nlinarith [sq_nonneg (a.re + 2 * a.im)]
  have h5 : a.im = -1 ∨ a.im = 0 ∨ a.im = 1 := by omega
  have h6 : a.re = -1 ∨ a.re = 0 ∨ a.re = 1 := by omega
  rcases h5 with e | e | e <;> rcases h6 with f | f | f <;> rw [e, f] at h <;> norm_num at h

private theorem unit_of_nrm_one {a : Eis} (h : nrm a = 1) : IsUnit a := by
  unfold nrm at h
  refine IsUnit.of_mul_eq_one (⟨a.re + a.im, -a.im⟩ : Eis) ?_
  ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
    linear_combination h
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
    ring

private theorem nrm_of_unit {a : Eis} (h : IsUnit a) : nrm a = 1 := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have : nrm a * nrm b = 1 := by
    rw [← nrm_mul, hb]
    simp [nrm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h1 | h1
  · exact h1
  · have := nrm_nonneg a
    omega

private theorem irreducible_two_eis : Irreducible (2 : Eis) := by
  have h2 : nrm (2 : Eis) = 4 := by
    have e : (2 : Eis) = ⟨2, 0⟩ := by
      ext <;> rfl
    rw [e]
    norm_num [nrm]
  constructor
  · intro hu
    have := nrm_of_unit hu
    omega
  · intro a b hab
    have hm : nrm a * nrm b = 4 := by rw [← nrm_mul, ← hab, h2]
    have ha0 := nrm_nonneg a
    have hb0 := nrm_nonneg b
    have hdvd : nrm a ∣ 4 := ⟨nrm b, hm.symm⟩
    have hle : nrm a ≤ 4 := Int.le_of_dvd (by norm_num) hdvd
    have h4 : nrm a = 0 ∨ nrm a = 1 ∨ nrm a = 2 ∨ nrm a = 3 ∨ nrm a = 4 := by omega
    rcases h4 with e | e | e | e | e
    · rw [e] at hm; omega
    · exact Or.inl (unit_of_nrm_one e)
    · exact absurd e (nrm_ne_two a)
    · rw [e] at hm; omega
    · right
      rw [e] at hm
      exact unit_of_nrm_one (by omega)

/-- `two-and-two`. In `ℤ√(-3)`, `⟨1, 1⟩` is `1 + √-3`; in `Eis`, `√-3 = 2ω - 1`. -/
theorem two_and_two :
    (Irreducible (2 : ℤ√(-3)) ∧ Irreducible (⟨1, 1⟩ : ℤ√(-3)) ∧
      Irreducible (⟨1, -1⟩ : ℤ√(-3)) ∧
      ¬ ∃ u : ℤ√(-3), IsUnit u ∧ (⟨1, 1⟩ : ℤ√(-3)) = 2 * u) ∧
    ((4 : ℤ√(-3)) = 2 * 2 ∧ (2 : ℤ√(-3)) * 2 = ⟨1, 1⟩ * ⟨1, -1⟩) ∧
    ((2 : ℤ√(-3)).norm = 4 ∧ (⟨1, 1⟩ : ℤ√(-3)).norm = 4 ∧ (⟨1, -1⟩ : ℤ√(-3)).norm = 4 ∧
      (∀ a b : ℤ, a ^ 2 + 3 * b ^ 2 ≠ 2) ∧
      (∀ x y : ℤ√(-3), x.norm * y.norm = 4 → x ≠ 1 → x ≠ -1 → y ≠ 1 → y ≠ -1 →
        x.norm = 2 ∧ y.norm = 2)) ∧
    ∃ s : Eis, s ^ 2 = -3 ∧ (∃ u : Eis, IsUnit u ∧ 1 + s = 2 * u) ∧
      (∃ u : Eis, IsUnit u ∧ 1 - s = 2 * u) ∧ Irreducible (2 : Eis) := by
  have never : ∀ a b : ℤ, a ^ 2 + 3 * b ^ 2 ≠ 2 := by
    intro a b h
    have b0 : b = 0 := by
      by_contra c
      have := sq_pos_of_ne_zero c
      nlinarith [sq_nonneg a]
    subst b0
    have l : -1 ≤ a := by nlinarith
    have u : a ≤ 1 := by nlinarith
    interval_cases a <;> omega
  have nn : ∀ x : ℤ√(-3), x.norm = x.re ^ 2 + 3 * x.im ^ 2 := by
    intro x
    rw [Zsqrtd.norm_def]; ring
  have one : ∀ x : ℤ√(-3), x.norm = 1 → x = 1 ∨ x = -1 := by
    intro x h
    rw [nn] at h
    have b0 : x.im = 0 := by
      by_contra c
      have := sq_pos_of_ne_zero c
      nlinarith [sq_nonneg x.re]
    rw [b0] at h
    have a1 : x.re ^ 2 = 1 := by omega
    rcases sq_eq_one_iff.mp a1 with e | e
    · left; ext <;> simp [e, b0]
    · right; ext <;> simp [e, b0]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨by norm_num, by ext <;> simp⟩,
    ⟨by rw [nn]; rfl, by rw [nn]; rfl, by rw [nn]; rfl, never, ?_⟩, ?_⟩
  · exact irreducible_of_norm_four3 2 (by decide)
  · exact irreducible_of_norm_four3 ⟨1, 1⟩ (by norm_num)
  · exact irreducible_of_norm_four3 ⟨1, -1⟩ (by norm_num)
  · rintro ⟨u, -, h⟩
    have := congrArg Zsqrtd.re h
    simp [Zsqrtd.re_mul] at this
    omega
  · intro x y h x1 x2 y1 y2
    have px : 0 ≤ x.norm := by rw [nn]; positivity
    have dv : x.norm ∣ 4 := ⟨y.norm, h.symm⟩
    have le := Int.le_of_dvd (by norm_num) dv
    have nx : x.norm ≠ 1 := fun e => (one x e).elim x1 x2
    have ny : y.norm ≠ 1 := fun e => (one y e).elim y1 y2
    have : x.norm = 0 ∨ x.norm = 1 ∨ x.norm = 2 ∨ x.norm = 3 ∨ x.norm = 4 := by omega
    rcases this with e | e | e | e | e <;> rw [e] at h <;> omega
  · refine ⟨⟨-1, 2⟩, ?_, ⟨⟨0, 1⟩, ?_, ?_⟩, ⟨⟨1, -1⟩, ?_, ?_⟩, irreducible_two_eis⟩
    · rw [sq]
      ext <;> rfl
    · exact unit_of_nrm_one (by norm_num [nrm])
    · ext <;> rfl
    · exact unit_of_nrm_one (by norm_num [nrm])
    · ext <;> rfl

/-! ### The monoid of the numbers that are `1` modulo `m` -/

/-- The positive integers congruent to `1` modulo `m`, under multiplication. -/
def world (m : ℕ) : Submonoid ℕ where
  carrier := {n | 0 < n ∧ n ≡ 1 [MOD m]}
  one_mem' := ⟨Nat.one_pos, Nat.ModEq.refl 1⟩
  mul_mem' {a b} ha hb := ⟨Nat.mul_pos ha.1 hb.1, by simpa using ha.2.mul hb.2⟩

private theorem eq_one_of_unit {m : ℕ} {a : world m} (h : IsUnit a) : (a : ℕ) = 1 := by
  have := h.map (world m).subtype
  simpa using this

private theorem irreducible_split {m : ℕ} {n : world m} (hn : Irreducible n) {a b : ℕ}
    (hab : (n : ℕ) = a * b) (ha : a ≡ 1 [MOD m]) : a = 1 ∨ b = 1 := by
  have hpos : 0 < a * b := hab ▸ n.2.1
  have ha0 : 0 < a := Nat.pos_of_mul_pos_right hpos
  have hb0 : 0 < b := Nat.pos_of_mul_pos_left hpos
  have hb : b ≡ 1 [MOD m] := by
    have h1 : a * b ≡ 1 * b [MOD m] := ha.mul_right b
    rw [one_mul] at h1
    exact h1.symm.trans (hab ▸ n.2.2)
  have e : n = (⟨a, ha0, ha⟩ : world m) * ⟨b, hb0, hb⟩ := Subtype.ext hab
  rcases hn.isUnit_or_isUnit e with h | h
  · exact Or.inl (eq_one_of_unit h)
  · exact Or.inr (eq_one_of_unit h)

private theorem list_prod_eq_one {l : List ℕ} (h : ∀ p ∈ l, p.Prime) (h1 : l.prod = 1) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons p t =>
    rw [List.prod_cons] at h1
    exact absurd (Nat.eq_one_of_mul_eq_one_right h1) (h p List.mem_cons_self).ne_one

private theorem at_most_core (m : ℕ) (hm : 1 ≤ m) (n : world m) (hn : Irreducible n) :
    (n : ℕ).primeFactorsList.length ≤ m.totient := by
  have : NeZero m := ⟨by omega⟩
  by_contra hc
  rw [not_le] at hc
  set l := (n : ℕ).primeFactorsList with hl
  have hn0 : (n : ℕ) ≠ 0 := n.2.1.ne'
  have hprod : l.prod = n := Nat.prod_primeFactorsList hn0
  have hprime : ∀ p ∈ l, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hcop : Nat.Coprime (n : ℕ) m := by
    have := n.2.2.gcd_eq
    rwa [Nat.gcd_one_left] at this
  have hunit : ∀ i, IsUnit (((l.take i).prod : ℕ) : ZMod m) := by
    intro i
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.coprime_dvd_left ?_ hcop
    exact hprod ▸ (List.take_sublist i l).prod_dvd_prod
  let f : Fin (m.totient + 1) → (ZMod m)ˣ := fun i => (hunit i).unit
  have hcard : Fintype.card (ZMod m)ˣ < Fintype.card (Fin (m.totient + 1)) := by
    rw [ZMod.card_units_eq_totient, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have key : ∀ i j : ℕ, i < j → j ≤ m.totient →
      (((l.take i).prod : ℕ) : ZMod m) = (((l.take j).prod : ℕ) : ZMod m) → False := by
    intro i j hij hj he
    set s := (l.take j).drop i with hs
    have hsplit : l.take j = l.take i ++ s := by
      have h := List.take_append_drop i (l.take j)
      rwa [List.take_take, min_eq_left hij.le, ← hs, eq_comm] at h
    have hslen : s.length = j - i := by
      rw [hs, List.length_drop, List.length_take]
      omega
    have hs1 : ((s.prod : ℕ) : ZMod m) = 1 := by
      rw [hsplit, List.prod_append, Nat.cast_mul] at he
      have h2 := (hunit i).mul_left_cancel (b := 1) (c := ((s.prod : ℕ) : ZMod m))
        (by rw [mul_one]; exact he)
      exact h2.symm
    have hsmod : s.prod ≡ 1 [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, hs1, Nat.cast_one]
    have hn_eq : (n : ℕ) = s.prod * ((l.take i).prod * (l.drop j).prod) := by
      rw [← hprod]
      conv_lhs => rw [← List.take_append_drop j l, hsplit]
      rw [List.prod_append, List.prod_append]
      ring
    rcases irreducible_split hn hn_eq hsmod with h | h
    · have hmem : ∀ p ∈ s, p.Prime := fun p hp =>
        hprime p (List.mem_of_mem_take (List.mem_of_mem_drop hp))
      have := list_prod_eq_one hmem h
      rw [this] at hslen
      simp at hslen
      omega
    · have h' : (l.take i ++ l.drop j).prod = 1 := by rw [List.prod_append]; exact h
      have hmem : ∀ p ∈ l.take i ++ l.drop j, p.Prime := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hprime p (List.mem_of_mem_take hp)
        · exact hprime p (List.mem_of_mem_drop hp)
      have := congrArg List.length (list_prod_eq_one hmem h')
      rw [List.length_append, List.length_take, List.length_drop, List.length_nil] at this
      omega
  have hf' : (((l.take (i : ℕ)).prod : ℕ) : ZMod m) = (((l.take (j : ℕ)).prod : ℕ) : ZMod m) := by
    have := congrArg Units.val hf
    simpa [f] using this
  have hi := i.2
  have hj := j.2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h (by omega) hf'
  · exact key j i h (by omega) hf'.symm

/-- `at-most-h-primes`, with the pigeon step of the text. -/
theorem at_most_h_primes (m : ℕ) (hm : 1 ≤ m) :
    (∀ n : world m, Irreducible n → (n : ℕ).primeFactorsList.length ≤ m.totient) ∧
    (∀ l : List ℕ, m.totient ≤ l.length → (∀ p ∈ l, Nat.Coprime p m) →
      ∃ i j : ℕ, i < j ∧ j ≤ m.totient ∧ ((l.take j).drop i).prod ≡ 1 [MOD m]) ∧
    (∀ i j : ℕ, i < j → j ≤ 2 → ¬ (([2, 2].take j).drop i).prod ≡ 1 [MOD 4]) := by
  refine ⟨fun n hn => at_most_core m hm n hn, fun l hl hc => ?_, fun i j hij hj => ?_⟩
  · have : NeZero m := ⟨by omega⟩
    have hunit : ∀ i, IsUnit (((l.take i).prod : ℕ) : ZMod m) := by
      intro i
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.coprime_list_prod_left_iff.mpr fun p hp => hc p (List.mem_of_mem_take hp)
    let f : Fin (m.totient + 1) → (ZMod m)ˣ := fun i => (hunit i).unit
    have hcard : Fintype.card (ZMod m)ˣ < Fintype.card (Fin (m.totient + 1)) := by
      rw [ZMod.card_units_eq_totient, Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have key : ∀ i j : ℕ, i < j → j ≤ m.totient →
        (((l.take i).prod : ℕ) : ZMod m) = (((l.take j).prod : ℕ) : ZMod m) →
        ((l.take j).drop i).prod ≡ 1 [MOD m] := by
      intro i j hij hj he
      set s := (l.take j).drop i with hs
      have hsplit : l.take j = l.take i ++ s := by
        have h := List.take_append_drop i (l.take j)
        rwa [List.take_take, min_eq_left hij.le, ← hs, eq_comm] at h
      have hs1 : ((s.prod : ℕ) : ZMod m) = 1 := by
        rw [hsplit, List.prod_append, Nat.cast_mul] at he
        exact ((hunit i).mul_left_cancel (b := 1) (c := ((s.prod : ℕ) : ZMod m))
          (by rw [mul_one]; exact he)).symm
      rw [← ZMod.natCast_eq_natCast_iff, hs1, Nat.cast_one]
    have hf' : (((l.take (i : ℕ)).prod : ℕ) : ZMod m) = (((l.take (j : ℕ)).prod : ℕ) : ZMod m) := by
      have := congrArg Units.val hf
      simpa [f] using this
    have hi := i.2
    have hj := j.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i, j, h, by omega, key i j h (by omega) hf'⟩
    · exact ⟨j, i, h, by omega, key j i h (by omega) hf'.symm⟩
  · have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem ratio_core (m : ℕ) (hm : 1 ≤ m) (h2 : 2 ≤ m.totient) (x : world m) (_hx : x ≠ 1)
    (s t : List (world m)) (hs : ∀ a ∈ s, Irreducible a) (ht : ∀ a ∈ t, Irreducible a)
    (hsx : s.prod = x) (htx : t.prod = x) :
    (s.length : ℚ) ≤ (m.totient : ℚ) / 2 * t.length := by
  classical
  set h := m.totient with hh
  let good : ℕ → Bool := fun p => decide (p % m = 1 % m)
  let G : world m → ℕ := fun a => (a : ℕ).primeFactorsList.countP good
  let B : world m → ℕ := fun a => (a : ℕ).primeFactorsList.countP (fun p => !good p)
  have irr : ∀ a : world m, Irreducible a →
      (G a = 1 ∧ B a = 0) ∨ (G a = 0 ∧ 2 ≤ B a ∧ B a ≤ h) := by
    intro a ha
    have ha0 : (a : ℕ) ≠ 0 := a.2.1.ne'
    have ha1 : (a : ℕ) ≠ 1 := by
      intro e
      apply ha.not_isUnit
      have : a = 1 := Subtype.ext e
      rw [this]
      exact isUnit_one
    by_cases hg : ∃ p ∈ (a : ℕ).primeFactorsList, good p = true
    · left
      obtain ⟨p, hp, hpg⟩ := hg
      have hpp := Nat.prime_of_mem_primeFactorsList hp
      have hpm : p ≡ 1 [MOD m] := by simpa [good, Nat.ModEq] using hpg
      obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactorsList hp
      have hc1 : c = 1 := (irreducible_split ha hc hpm).resolve_left hpp.ne_one
      have hap : (a : ℕ) = p := by rw [hc, hc1, mul_one]
      simp only [G, B, hap, Nat.primeFactorsList_prime hpp]
      simp [hpg]
    · right
      have hbad : ∀ p ∈ (a : ℕ).primeFactorsList, good p = false := by
        intro p hp
        rcases Bool.eq_false_or_eq_true (good p) with e | e
        · exact absurd ⟨p, hp, e⟩ hg
        · exact e
      have hG : G a = 0 := by
        simp only [G, List.countP_eq_zero]
        intro p hp
        simp [hbad p hp]
      have hB : B a = (a : ℕ).primeFactorsList.length := by
        simp only [B, List.countP_eq_length]
        intro p hp
        simp [hbad p hp]
      refine ⟨hG, ?_, hB ▸ at_most_core m hm a ha⟩
      rw [hB]
      have hprod := Nat.prod_primeFactorsList ha0
      rcases hl : (a : ℕ).primeFactorsList with _ | ⟨p, _ | ⟨q, r⟩⟩
      · rw [hl] at hprod
        exact absurd (by simpa using hprod.symm) ha1
      · exfalso
        rw [hl] at hprod
        have hp : p = (a : ℕ) := by simpa using hprod
        have h1 := hbad p (by rw [hl]; exact List.mem_cons_self)
        have h3 : p % m = 1 % m := by rw [hp]; exact a.2.2
        simp [good, h3] at h1
      · simp
  have count : ∀ (pr : ℕ → Bool) (u : List (world m)),
      (u.prod : ℕ).primeFactorsList.countP pr =
        (u.map (fun a : world m => (a : ℕ).primeFactorsList.countP pr)).sum := by
    intro pr u
    induction u with
    | nil => simp
    | cons a u ih =>
      have hu : (u.prod : ℕ) ≠ 0 := u.prod.2.1.ne'
      rw [List.prod_cons, Submonoid.coe_mul,
        (Nat.perm_primeFactorsList_mul a.2.1.ne' hu).countP_eq, List.countP_append, ih]
      simp
  have bounds : ∀ u : List (world m), (∀ a ∈ u, Irreducible a) →
      ∃ k1 k2 : ℕ, u.length = k1 + k2 ∧ (u.map G).sum = k1 ∧
        2 * k2 ≤ (u.map B).sum ∧ (u.map B).sum ≤ h * k2 := by
    intro u
    induction u with
    | nil => intro _; exact ⟨0, 0, by simp⟩
    | cons a u ih =>
      intro hu
      obtain ⟨k1, k2, e1, e2, e3, e4⟩ := ih (fun b hb => hu b (List.mem_cons_of_mem _ hb))
      rcases irr a (hu a List.mem_cons_self) with ⟨g1, b0⟩ | ⟨g0, b2, bh⟩
      · refine ⟨k1 + 1, k2, ?_, ?_, ?_, ?_⟩
        · simp [e1]; omega
        · simp [g1, e2]; omega
        · simpa [b0] using e3
        · simpa [b0] using e4
      · refine ⟨k1, k2 + 1, ?_, ?_, ?_, ?_⟩
        · simp [e1]; omega
        · simp [g0, e2]
        · simp only [List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
  obtain ⟨k1, k2, e1, e2, e3, e4⟩ := bounds s hs
  obtain ⟨l1, l2, f1, f2, f3, f4⟩ := bounds t ht
  have hG : (s.map G).sum = (t.map G).sum := by
    change (s.map (fun a : world m => (a : ℕ).primeFactorsList.countP good)).sum =
      (t.map (fun a : world m => (a : ℕ).primeFactorsList.countP good)).sum
    rw [← count, ← count, hsx, htx]
  have hB : (s.map B).sum = (t.map B).sum := by
    change (s.map (fun a : world m => (a : ℕ).primeFactorsList.countP (fun p => !good p))).sum =
      (t.map (fun a : world m => (a : ℕ).primeFactorsList.countP (fun p => !good p))).sum
    rw [← count, ← count, hsx, htx]
  have hk : k1 = l1 := by rw [← e2, ← f2, hG]
  have main : 2 * s.length ≤ h * t.length := by
    have a1 : 2 * k2 ≤ h * l2 := e3.trans (hB ▸ f4)
    have a2 : 2 * l1 ≤ h * l1 := Nat.mul_le_mul_right _ h2
    rw [e1, f1, hk, Nat.mul_add, Nat.mul_add]
    omega
  have : (2 : ℚ) * s.length ≤ h * t.length := by exact_mod_cast main
  linarith

private theorem irreducible_world5 (n : world 5) (n1 : (n : ℕ) ≠ 1)
    (h : ∀ d ∈ (n : ℕ).divisors, d % 5 = 1 → d = 1 ∨ d = n) : Irreducible n := by
  have n0 : (n : ℕ) ≠ 0 := n.2.1.ne'
  refine ⟨fun u => n1 (eq_one_of_unit u), fun a b e => ?_⟩
  have e' : (n : ℕ) = (a : ℕ) * (b : ℕ) := by rw [e, Submonoid.coe_mul]
  have ha : (a : ℕ) % 5 = 1 := a.2.2
  rcases h a (Nat.mem_divisors.mpr ⟨⟨_, e'⟩, n0⟩) ha with c | c
  · left
    have : a = 1 := Subtype.ext c
    rw [this]; exact isUnit_one
  · right
    have : (b : ℕ) = 1 := by
      rw [c] at e'
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero n0) (by rw [mul_one]; exact e'.symm)
    have : b = 1 := Subtype.ext this
    rw [this]; exact isUnit_one

/-- `ratio-of-lengths`, with the step `5` example that reaches the bound. -/
theorem ratio_of_lengths :
    (∀ m : ℕ, 1 ≤ m → 2 ≤ m.totient → ∀ x : world m, x ≠ 1 → ∀ s t : List (world m),
      (∀ a ∈ s, Irreducible a) → (∀ a ∈ t, Irreducible a) → s.prod = x → t.prod = x →
      (s.length : ℚ) ≤ (m.totient : ℚ) / 2 * t.length) ∧
    ∃ a b c : world 5, (a : ℕ) = 6 ∧ (b : ℕ) = 16 ∧ (c : ℕ) = 81 ∧
      Irreducible a ∧ Irreducible b ∧ Irreducible c ∧
      [a, a, a, a].prod = [b, c].prod ∧
      (([a, a, a, a].length : ℕ) : ℚ) = ((5 : ℕ).totient : ℚ) / 2 * [b, c].length := by
  refine ⟨ratio_core, ⟨6, by norm_num, by decide⟩, ⟨16, by norm_num, by decide⟩,
    ⟨81, by norm_num, by decide⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact irreducible_world5 _ (by norm_num) (by decide)
  · exact irreducible_world5 _ (by norm_num) (by decide)
  · exact irreducible_world5 _ (by norm_num) (by decide +kernel)
  · apply Subtype.ext
    rfl
  · have : (5 : ℕ).totient = 4 := by decide
    rw [this]; norm_num

/-! ### Words -/

/-- Every word is in at most one way a product of the words of `C`, for words satisfying `P`. -/
def UniqueOn (C : Set (List (Fin 2))) (P : List (Fin 2) → Prop) : Prop :=
  ∀ s t : List (List (Fin 2)), (∀ a ∈ s, a ∈ C) → (∀ a ∈ t, a ∈ C) → s.flatten = t.flatten →
    P s.flatten → s = t

/-- `zero-one-ten`. -/
theorem zero_one_ten :
    UniqueOn {[0], [0, 1], [1, 0]} (fun w => w.length ≤ 2) ∧
      ([[0], [1, 0]] : List (List (Fin 2))).flatten = [0, 1, 0] ∧
      ([[0, 1], [0]] : List (List (Fin 2))).flatten = [0, 1, 0] ∧
      ([[0], [1, 0]] : List (List (Fin 2))) ≠ [[0, 1], [0]] := by
  refine ⟨?_, rfl, rfl, by decide⟩
  intro s t hs ht he hlen
  have enum : ∀ u : List (List (Fin 2)), (∀ a ∈ u, a ∈ ({[0], [0, 1], [1, 0]} : Set _)) →
      u.flatten.length ≤ 2 →
      u = [] ∨ u = [[0]] ∨ u = [[0, 1]] ∨ u = [[1, 0]] ∨ u = [[0], [0]] := by
    intro u hu hl
    match u, hu, hl with
    | [], _, _ => simp
    | [a], hu, _ =>
      have := hu a (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with rfl | rfl | rfl <;> simp
    | [a, b], hu, hl =>
      have ha := hu a (by simp)
      have hb := hu b (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at hl ⊢
    | a :: b :: c :: r, hu, hl =>
      have pos : ∀ d ∈ a :: b :: c :: r, 1 ≤ d.length := by
        intro d hd
        have := hu d hd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with rfl | rfl | rfl <;> simp
      have h1 := pos a (by simp)
      have h2 := pos b (by simp)
      have h3 := pos c (by simp)
      simp only [List.flatten_cons, List.length_append] at hl
      omega
  have h1 := enum s hs hlen
  have h2 := enum t ht (he ▸ hlen)
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exact absurd he (by decide))

private theorem suffix_code (s t : List (List (Fin 2)))
    (hs : ∀ a ∈ s, a ∈ ({[0], [0, 1], [1, 1]} : Set (List (Fin 2))))
    (ht : ∀ a ∈ t, a ∈ ({[0], [0, 1], [1, 1]} : Set (List (Fin 2))))
    (he : s.flatten = t.flatten) : s = t := by
  have ne : ∀ a ∈ ({[0], [0, 1], [1, 1]} : Set (List (Fin 2))), a ≠ [] := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simp
  induction s using List.reverseRecOn generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons b r =>
      have : b = [] := by
        have h := he.symm
        rw [List.flatten_nil, List.flatten_cons, List.append_eq_nil_iff] at h
        exact h.1
      exact absurd this (ne b (ht b List.mem_cons_self))
  | append_singleton s a ih =>
    have ha := hs a (by simp)
    induction t using List.reverseRecOn with
    | nil =>
      rw [List.flatten_nil, List.flatten_append, List.append_eq_nil_iff] at he
      exact absurd (by simpa using he.2) (ne a ha)
    | append_singleton t b _ =>
      have hb := ht b (by simp)
      have hr := congrArg List.reverse he
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.reverse_append] at hr
      have hab : a = b ∧ s.flatten = t.flatten := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          simp at hr <;> exact ⟨rfl, by simpa using hr⟩
      obtain ⟨rfl, h'⟩ := hab
      rw [ih t (fun c hc => hs c (by simp [hc])) (fun c hc => ht c (by simp [hc])) h']

private theorem flatten_replicate_ones (k : ℕ) :
    (List.replicate k ([1, 1] : List (Fin 2))).flatten = List.replicate (2 * k) 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ]
    rfl

/-- `read-from-the-end`. -/
theorem read_from_the_end :
    UniqueOn {[0], [0, 1], [1, 1]} (fun _ => True) ∧
      ∀ k : ℕ, 1 ≤ k →
        (∃ s : List (List (Fin 2)), (∀ a ∈ s, a ∈ ({[0], [0, 1], [1, 1]} : Set _)) ∧
          s.head? = some [0, 1] ∧ s.flatten = 0 :: List.replicate (2 * k - 1) 1) ∧
        (∃ s : List (List (Fin 2)), (∀ a ∈ s, a ∈ ({[0], [0, 1], [1, 1]} : Set _)) ∧
          s.head? = some [0] ∧ s.flatten = 0 :: List.replicate (2 * k) 1) := by
  refine ⟨fun s t hs ht he _ => suffix_code s t hs ht he, fun k hk => ⟨?_, ?_⟩⟩
  · refine ⟨[0, 1] :: List.replicate (k - 1) [1, 1], ?_, rfl, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · rw [List.eq_of_mem_replicate ha]; simp
    · have e : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      rw [List.flatten_cons, flatten_replicate_ones, e, List.replicate_succ]
      rfl
  · refine ⟨[0] :: List.replicate k [1, 1], ?_, rfl, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · rw [List.eq_of_mem_replicate ha]; simp
    · rw [List.flatten_cons, flatten_replicate_ones]
      rfl

/-- `four-short-words`. -/
theorem four_short_words :
    (∀ C : Set (List (Fin 2)), (∀ a ∈ C, a ≠ [] ∧ a.length ≤ 2) → UniqueOn C (fun _ => True) →
        C.Finite ∧ C.ncard ≤ 4) ∧
      (let C : Set (List (Fin 2)) := {[0, 0], [0, 1], [1, 0], [1, 1]};
        (∀ a ∈ C, a ≠ [] ∧ a.length ≤ 2) ∧ UniqueOn C (fun _ => True) ∧ C.ncard = 4) := by
  classical
  constructor
  · intro C hC hu
    let U : Finset (List (Fin 2)) := {[0], [1], [0, 0], [0, 1], [1, 0], [1, 1]}
    have hsub : C ⊆ U := by
      intro a ha
      obtain ⟨h1, h2⟩ := hC a ha
      match a, h1, h2 with
      | [x], _, _ => fin_cases x <;> simp [U]
      | [x, y], _, _ => fin_cases x <;> fin_cases y <;> simp [U]
      | _ :: _ :: _ :: _, _, h2 => simp at h2
    have hfin : C.Finite := U.finite_toSet.subset hsub
    refine ⟨hfin, ?_⟩
    have excl : ∀ x : Fin 2, [x] ∈ C → [x, x] ∈ C → False := by
      intro x h1 h2
      have := hu [[x], [x]] [[x, x]] (by simpa using h1) (by simpa using h2) rfl trivial
      simp at this
    have pick : ∀ x : Fin 2, ∃ d : List (Fin 2), ∀ a ∈ C, (a = [x] ∨ a = [x, x]) → a = d := by
      intro x
      by_cases h : [x] ∈ C
      · refine ⟨[x], fun a ha h' => ?_⟩
        rcases h' with rfl | rfl
        · rfl
        · exact absurd ha (excl x h)
      · refine ⟨[x, x], fun a ha h' => ?_⟩
        rcases h' with rfl | rfl
        · exact absurd ha h
        · rfl
    obtain ⟨d0, h0⟩ := pick 0
    obtain ⟨d1, h1⟩ := pick 1
    have hsub4 : C ⊆ ({d0, d1, [0, 1], [1, 0]} : Finset (List (Fin 2))) := by
      intro a ha
      have := hsub ha
      simp only [U, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at this ⊢
      rcases this with h | h | h | h | h | h
      · exact Or.inl (h0 a ha (Or.inl h))
      · exact Or.inr (Or.inl (h1 a ha (Or.inl h)))
      · exact Or.inl (h0 a ha (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl (h1 a ha (Or.inr h)))
    calc C.ncard ≤ (({d0, d1, [0, 1], [1, 0]} : Finset (List (Fin 2))) : Set _).ncard :=
          Set.ncard_le_ncard hsub4 (Finset.finite_toSet _)
      _ ≤ 4 := by
          rw [Set.ncard_coe_finset]
          exact Finset.card_le_four
  · let V : Finset (List (Fin 2)) := {[0, 0], [0, 1], [1, 0], [1, 1]}
    have eV : ({[0, 0], [0, 1], [1, 0], [1, 1]} : Set (List (Fin 2))) = (V : Set (List (Fin 2))) := by
      simp [V]
    intro C
    rw [show C = (V : Set (List (Fin 2))) from eV]
    have hlen : ∀ a ∈ (V : Set (List (Fin 2))), a.length = 2 := by
      intro a ha
      have : ∀ a ∈ V, a.length = 2 := by decide
      exact this a ha
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have := hlen a ha
      exact ⟨by rintro rfl; simp at this, this.le⟩
    · intro s t hs ht he _
      induction s generalizing t with
      | nil =>
        cases t with
        | nil => rfl
        | cons b r =>
          have hb := hlen b (ht b List.mem_cons_self)
          have := congrArg List.length he
          simp [hb] at this
          omega
      | cons a s ih =>
        have ha := hlen a (hs a List.mem_cons_self)
        cases t with
        | nil =>
          have := congrArg List.length he
          simp [ha] at this
        | cons b r =>
          have hb := hlen b (ht b List.mem_cons_self)
          rw [List.flatten_cons, List.flatten_cons] at he
          obtain ⟨rfl, h'⟩ := List.append_inj he (ha.trans hb.symm)
          rw [ih r (fun c hc => hs c (List.mem_cons_of_mem _ hc))
            (fun c hc => ht c (List.mem_cons_of_mem _ hc)) h']
    · rw [Set.ncard_coe_finset]
      decide

/-! ### The missing splinter -/

section Splinter

variable {α : Type*} (M : Submonoid (FreeMonoid α))

private theorem toList_inj : Function.Injective (FreeMonoid.toList : FreeMonoid α → List α) :=
  fun a b h => by simpa using congrArg FreeMonoid.ofList h

private def len (a : M) : ℕ := (a : FreeMonoid α).toList.length

private theorem len_mul (a b : M) : len M (a * b) = len M a + len M b := by
  simp [len, FreeMonoid.toList_mul]

private theorem len_eq_zero (a : M) : len M a = 0 ↔ a = 1 := by
  unfold len
  rw [List.length_eq_zero_iff]
  constructor
  · intro h
    exact Subtype.ext (toList_inj (h.trans FreeMonoid.toList_one.symm))
  · rintro rfl
    rfl

private theorem isUnit_iff_len (a : M) : IsUnit a ↔ a = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ isUnit_one⟩
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have := congrArg (len M) hb
  rw [len_mul, (len_eq_zero M 1).mpr rfl] at this
  exact (len_eq_zero M a).mp (by omega)

private theorem exists_factorisation (x : M) :
    ∃ l : List M, (∀ a ∈ l, Irreducible a) ∧ l.prod = x := by
  induction h : len M x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases h1 : x = 1
    · exact ⟨[], by simp, h1.symm⟩
    by_cases hx : Irreducible x
    · exact ⟨[x], by simpa using hx, by simp⟩
    have : ∃ a b : M, x = a * b ∧ a ≠ 1 ∧ b ≠ 1 := by
      by_contra hc
      apply hx
      refine ⟨fun hu => h1 ((isUnit_iff_len M x).mp hu), fun a b hab => ?_⟩
      by_contra h2
      rw [not_or] at h2
      exact hc ⟨a, b, hab, fun e => h2.1 (e ▸ isUnit_one), fun e => h2.2 (e ▸ isUnit_one)⟩
    obtain ⟨a, b, hab, ha, hb⟩ := this
    have ha' : len M a ≠ 0 := fun e => ha ((len_eq_zero M a).mp e)
    have hb' : len M b ≠ 0 := fun e => hb ((len_eq_zero M b).mp e)
    have hsum : n = len M a + len M b := by rw [← h, hab, len_mul]
    obtain ⟨la, ha1, ha2⟩ := ih (len M a) (by omega) a rfl
    obtain ⟨lb, hb1, hb2⟩ := ih (len M b) (by omega) b rfl
    refine ⟨la ++ lb, ?_, by rw [List.prod_append, ha2, hb2, hab]⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ha1 c hc
    · exact hb1 c hc

private theorem eq_nil_of_prod_one (l : List M) (hl : ∀ a ∈ l, Irreducible a) (h : l.prod = 1) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a r =>
    have ha := hl a List.mem_cons_self
    rw [List.prod_cons] at h
    exact absurd (IsUnit.of_mul_eq_one _ h) ha.not_isUnit

/-- `missing-splinter`. -/
theorem missing_splinter :
    (∀ x : M, ∃! l : List M, (∀ a ∈ l, Irreducible a) ∧ l.prod = x) ↔
      ∀ u v w : FreeMonoid α, u ∈ M → v ∈ M → u * w ∈ M → w * v ∈ M → w ∈ M := by
  constructor
  · intro h u v w hu hv huw hwv
    obtain ⟨fu, iu, pu⟩ := exists_factorisation M ⟨u, hu⟩
    obtain ⟨fv, iv, pv⟩ := exists_factorisation M ⟨v, hv⟩
    obtain ⟨fuw, iuw, puw⟩ := exists_factorisation M ⟨u * w, huw⟩
    obtain ⟨fwv, iwv, pwv⟩ := exists_factorisation M ⟨w * v, hwv⟩
    have i1 : ∀ a ∈ fu ++ fwv, Irreducible a := fun a ha =>
      (List.mem_append.mp ha).elim (iu a) (iwv a)
    have i2 : ∀ a ∈ fuw ++ fv, Irreducible a := fun a ha =>
      (List.mem_append.mp ha).elim (iuw a) (iv a)
    have hp : (fuw ++ fv).prod = (fu ++ fwv).prod := by
      apply Subtype.ext
      simp [List.prod_append, pu, pv, puw, pwv, mul_assoc]
    have heq : fu ++ fwv = fuw ++ fv :=
      (h (fu ++ fwv).prod).unique ⟨i1, rfl⟩ ⟨i2, hp⟩
    rcases List.append_eq_append_iff.mp heq with ⟨c, h1, -⟩ | ⟨c, h1, -⟩
    · have e : u * w = u * (c.prod : FreeMonoid α) := by
        have := congrArg (fun l : List M => ((l.prod : M) : FreeMonoid α)) h1
        simpa [List.prod_append, pu, puw] using this
      rw [mul_left_cancel e]
      exact c.prod.2
    · have e : u = u * w * (c.prod : FreeMonoid α) := by
        have := congrArg (fun l : List M => ((l.prod : M) : FreeMonoid α)) h1
        simpa [List.prod_append, pu, puw] using this
      have hl := congrArg (fun z : FreeMonoid α => z.toList.length) e
      simp only [FreeMonoid.toList_mul, List.length_append] at hl
      have hw : w = 1 := by
        have : w.toList = [] := List.length_eq_zero_iff.mp (by omega)
        exact toList_inj (this.trans FreeMonoid.toList_one.symm)
      rw [hw]
      exact one_mem M
  · intro h x
    obtain ⟨l, il, pl⟩ := exists_factorisation M x
    refine ⟨l, ⟨il, pl⟩, ?_⟩
    have uniq : ∀ s t : List M, (∀ a ∈ s, Irreducible a) → (∀ a ∈ t, Irreducible a) →
        s.prod = t.prod → s = t := by
      intro s
      induction s with
      | nil =>
        intro t _ ht he
        exact (eq_nil_of_prod_one M t ht (by simpa using he.symm)).symm
      | cons a s ih =>
        intro t hs ht he
        cases t with
        | nil => exact eq_nil_of_prod_one M _ hs (by simpa using he)
        | cons b t =>
          have ha := hs a List.mem_cons_self
          have hb := ht b List.mem_cons_self
          have heq : (a : FreeMonoid α).toList ++ (s.prod : FreeMonoid α).toList
              = (b : FreeMonoid α).toList ++ (t.prod : FreeMonoid α).toList := by
            have := congrArg (fun z : M => (z : FreeMonoid α).toList) he
            simpa [List.prod_cons, FreeMonoid.toList_mul] using this
          have key : ∀ (c d r q : M), Irreducible c → Irreducible d →
              ∀ w : List α, (d : FreeMonoid α).toList = (c : FreeMonoid α).toList ++ w →
              (r : FreeMonoid α).toList = w ++ (q : FreeMonoid α).toList →
              c = d ∧ r = q := by
            intro c d r q hc hd w h1 h2
            set w' : FreeMonoid α := FreeMonoid.ofList w with hw'
            have e1 : (d : FreeMonoid α) = c * w' := toList_inj
              (by rw [FreeMonoid.toList_mul]; exact h1)
            have e2 : (r : FreeMonoid α) = w' * q := toList_inj
              (by rw [FreeMonoid.toList_mul]; exact h2)
            have hw : w' ∈ M := h c q w' c.2 q.2 (e1 ▸ d.2) (e2 ▸ r.2)
            have e3 : d = c * ⟨w', hw⟩ := Subtype.ext e1
            rcases hd.isUnit_or_isUnit e3 with hu | hu
            · exact absurd hu hc.not_isUnit
            · have h4 := (isUnit_iff_len M _).mp hu
              have h5 : w' = 1 := congrArg Subtype.val h4
              refine ⟨?_, ?_⟩
              · rw [e3, h4, mul_one]
              · apply Subtype.ext
                rw [e2, h5, one_mul]
          have res : a = b ∧ s.prod = t.prod := by
            rcases List.append_eq_append_iff.mp heq with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
            · exact key a b s.prod t.prod ha hb w h1 h2
            · obtain ⟨r1, r2⟩ := key b a t.prod s.prod hb ha w h1 h2
              exact ⟨r1.symm, r2.symm⟩
          obtain ⟨rfl, h'⟩ := res
          rw [ih t (fun c hc => hs c (List.mem_cons_of_mem _ hc))
            (fun c hc => ht c (List.mem_cons_of_mem _ hc)) h']
    rintro y ⟨iy, py⟩
    exact uniq y l iy il (py.trans pl.symm)

end Splinter

end Arche.Lessons.Claims.UF4
