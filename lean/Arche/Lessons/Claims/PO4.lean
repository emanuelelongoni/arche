import Mathlib

/-!
# Certificates for claims of the inquiry "polynomials" (batch PO4)
-/

namespace Arche.Lessons.Claims.PO4

open Polynomial

/-! ## nine-faces -/

private theorem exists_sq (a b c : ℤ) (x : ℚ) (hx : (a : ℚ) * x ^ 2 + b * x + c = 0) :
    ∃ s : ℤ, s * s = b ^ 2 - 4 * a * c := by
  have h : IsSquare ((b ^ 2 - 4 * a * c : ℤ) : ℚ) := by
    refine ⟨2 * a * x + b, ?_⟩
    push_cast
    linear_combination (-4 * (a : ℚ)) * hx
  rw [Rat.isSquare_intCast_iff] at h
  obtain ⟨s, hs⟩ := h
  exact ⟨s, hs.symm⟩

open scoped Classical in
/-- `nine-faces`: at most `80` of the `729` polynomials `a X² + b X + c` with `1 ≤ a, b, c ≤ 9`
have a rational zero, and none with `a, b, c` odd has one. -/
theorem nine_faces :
    (Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).card = 729 ∧
    ((Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).filter
      (fun t => ∃ x : ℚ, (t.1 : ℚ) * x ^ 2 + t.2.1 * x + t.2.2 = 0)).card ≤ 80 ∧
    (∀ a b c : ℕ, a ∈ Finset.Icc 1 9 → b ∈ Finset.Icc 1 9 → c ∈ Finset.Icc 1 9 →
      Odd a → Odd b → Odd c → ¬ ∃ x : ℚ, (a : ℚ) * x ^ 2 + b * x + c = 0) ∧
    (∀ a b c : ℕ, a ∈ Finset.Icc 1 9 → b ∈ Finset.Icc 1 9 → c ∈ Finset.Icc 1 9 →
      Odd a → Odd b → Odd c →
      Irreducible (C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)) ∧
      (C (a : ZMod 2) * X ^ 2 + C (b : ZMod 2) * X + C (c : ZMod 2) = X ^ 2 + X + 1) ∧
      (∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0)) ∧
    ((Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).filter
      (fun t => Odd t.1 ∧ Odd t.2.1 ∧ Odd t.2.2)).card = 125 ∧
    2 * 125 < 729 ∧
    649 ≤ ((Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).filter
      (fun t => Irreducible (C (t.1 : ℚ) * X ^ 2 + C (t.2.1 : ℚ) * X + C (t.2.2 : ℚ)))).card ∧
    8 * 729 < 9 * ((Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).filter
      (fun t => Irreducible (C (t.1 : ℚ) * X ^ 2 + C (t.2.1 : ℚ) * X + C (t.2.2 : ℚ)))).card := by
  have irr : ∀ a b c : ℕ, 1 ≤ a → (Irreducible (C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)) ↔
      ¬ ∃ x : ℚ, (a : ℚ) * x ^ 2 + b * x + c = 0) := by
    intro a b c ha
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have d : (C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)).natDegree = 2 := natDegree_quadratic ha0
    have p0 : (C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (c : ℚ)) ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at d
      omega
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three d.ge (by omega),
      Multiset.eq_zero_iff_forall_notMem, not_exists]
    refine forall_congr' fun x => ?_
    rw [mem_roots p0, IsRoot.def]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have main : (Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).card = 729 ∧
      ((Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).filter
        (fun t => ∃ x : ℚ, (t.1 : ℚ) * x ^ 2 + t.2.1 * x + t.2.2 = 0)).card ≤ 80 ∧
      (∀ a b c : ℕ, a ∈ Finset.Icc 1 9 → b ∈ Finset.Icc 1 9 → c ∈ Finset.Icc 1 9 →
        Odd a → Odd b → Odd c → ¬ ∃ x : ℚ, (a : ℚ) * x ^ 2 + b * x + c = 0) := by
    refine ⟨by decide +kernel, ?_, ?_⟩
    · have key : ((Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).filter
          (fun t => ∃ s ∈ Finset.range 10, s * s + 4 * t.1 * t.2.2 = t.2.1 * t.2.1)).card ≤ 80 := by
        decide +kernel
      refine le_trans (Finset.card_le_card ?_) key
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      obtain ⟨hmem, x, hx⟩ := ht
      refine ⟨hmem, ?_⟩
      obtain ⟨a, b, c⟩ := t
      simp only [Finset.mem_product, Finset.mem_Icc] at hmem hx ⊢
      obtain ⟨s, hs⟩ := exists_sq a b c x (by exact_mod_cast hx)
      have hn : s.natAbs * s.natAbs + 4 * a * c = b * b := by
        have h : (s.natAbs : ℤ) * s.natAbs + 4 * a * c = b * b := by
          rw [Int.natAbs_mul_self' s]; linear_combination hs
        exact_mod_cast h
      refine ⟨s.natAbs, ?_, hn⟩
      have : s.natAbs ≤ b := Nat.mul_self_le_mul_self_iff.mp (by omega)
      rw [Finset.mem_range]; omega
    · rintro a b c - - - ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ ⟨x, hx⟩
      obtain ⟨s, hs⟩ := exists_sq (2 * i + 1 : ℕ) (2 * j + 1 : ℕ) (2 * k + 1 : ℕ) x
        (by exact_mod_cast hx)
      have h8 := congrArg (Int.cast : ℤ → ZMod 8) hs
      push_cast at h8
      have key : ∀ s i j k : ZMod 8,
          s * s ≠ (2 * j + 1) ^ 2 - 4 * (2 * i + 1) * (2 * k + 1) := by decide +kernel
      exact key _ _ _ _ h8
  obtain ⟨m1, m2, m3⟩ := main
  have many : 649 ≤ ((Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).filter
      (fun t => Irreducible (C (t.1 : ℚ) * X ^ 2 + C (t.2.1 : ℚ) * X + C (t.2.2 : ℚ)))).card := by
    classical
    have e : (Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).filter
        (fun t => Irreducible (C (t.1 : ℚ) * X ^ 2 + C (t.2.1 : ℚ) * X + C (t.2.2 : ℚ))) =
        (Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)).filter
        (fun t => ¬ ∃ x : ℚ, (t.1 : ℚ) * x ^ 2 + t.2.1 * x + t.2.2 = 0) := by
      refine Finset.filter_congr fun t ht => irr _ _ _ ?_
      simp only [Finset.mem_product, Finset.mem_Icc] at ht
      exact ht.1.1
    have s := Finset.card_filter_add_card_filter_not
      (s := (Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 ×ˢ Finset.Icc 1 9 : Finset (ℕ × ℕ × ℕ)))
      (fun t => ∃ x : ℚ, (t.1 : ℚ) * x ^ 2 + t.2.1 * x + t.2.2 = 0)
    rw [e]
    omega
  refine ⟨m1, m2, m3, ?_, by decide +kernel, by norm_num, many, by omega⟩
  intro a b c ha hb hc oa ob oc
  have two : ∀ n : ℕ, Odd n → (n : ZMod 2) = 1 := by
    intro n hn
    exact ZMod.natCast_eq_one_iff_odd.2 hn
  refine ⟨(irr a b c (Finset.mem_Icc.1 ha).1).2 (m3 a b c ha hb hc oa ob oc), ?_, by decide⟩
  rw [two a oa, two b ob, two c oc]
  simp

/-! ## three-ones -/

/-- `three-ones`: for `a > b ≥ 1`, `X² + X + 1` divides `X^a + X^b + 1` in `ℤ[X]` if and only if one
of `a, b` has remainder `1` and the other remainder `2` modulo `3`. -/
theorem three_ones (a b : ℕ) (_hb : 1 ≤ b) (_hab : b < a) :
    ((X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ a + X ^ b + 1 ↔
      (a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1)) ∧
    (110001 = 10 ^ 5 + 10 ^ 4 + 1 ∧ 111 = 10 ^ 2 + 10 + 1 ∧ 110001 = 111 * 991 ∧
      111 ∣ 110001 ∧ ¬ Nat.Prime 110001) := by
  refine ⟨?_, by norm_num⟩
  have hred : ∀ n : ℕ, (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ n - X ^ (n % 3) := by
    intro n
    have h3 : (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ 3 - 1 := ⟨X - 1, by ring⟩
    have h4 : (X ^ 3 - 1 : ℤ[X]) ∣ (X ^ 3) ^ (n / 3) - 1 := by
      simpa using sub_dvd_pow_sub_pow (X ^ 3 : ℤ[X]) 1 (n / 3)
    have e : (X ^ n - X ^ (n % 3) : ℤ[X]) = X ^ (n % 3) * ((X ^ 3) ^ (n / 3) - 1) := by
      rw [mul_sub, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [e]
    exact Dvd.dvd.mul_left (h3.trans h4) _
  have hiff : (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ a + X ^ b + 1 ↔
      (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ (a % 3) + X ^ (b % 3) + 1 := by
    refine dvd_iff_dvd_of_dvd_sub ?_
    have e : (X ^ a + X ^ b + 1 - (X ^ (a % 3) + X ^ (b % 3) + 1) : ℤ[X])
        = (X ^ a - X ^ (a % 3)) + (X ^ b - X ^ (b % 3)) := by ring
    rw [e]
    exact dvd_add (hred a) (hred b)
  rw [hiff]
  have h7 : ∀ i j : ℕ, (X ^ 2 + X + 1 : ℤ[X]) ∣ X ^ i + X ^ j + 1 →
      (2 : ZMod 7) ^ i + 2 ^ j + 1 = 0 := by
    intro i j h
    have := map_dvd (eval₂RingHom (Int.castRingHom (ZMod 7)) 2) h
    simp only [coe_eval₂RingHom, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at this
    have h0 : (2 : ZMod 7) ^ 2 + 2 + 1 = 0 := by decide
    rw [h0] at this
    exact zero_dvd_iff.mp this
  have ha : a % 3 < 3 := Nat.mod_lt _ (by omega)
  have hb : b % 3 < 3 := Nat.mod_lt _ (by omega)
  generalize a % 3 = i at ha ⊢
  generalize b % 3 = j at hb ⊢
  constructor
  · intro h
    have h' := h7 i j h
    interval_cases i <;> interval_cases j <;> first
      | omega
      | exact absurd h' (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, by ring⟩
    · exact ⟨1, by ring⟩

/-! ## one-zero-on-average -/

/-- `one-zero-on-average`: for a prime `p` and `n ≥ 1` there are exactly `p^n` pairs `(f, a)` of a
monic polynomial `f` of degree `n` over `ℤ/p` and `a` with `f(a) = 0`. -/
theorem one_zero_on_average (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    Nat.card {t : (ZMod p)[X] × ZMod p // t.1.Monic ∧ t.1.natDegree = n ∧ t.1.eval t.2 = 0}
      = p ^ n ∧
    Nat.card {f : (ZMod p)[X] // f.Monic ∧ f.natDegree = n} = p ^ n ∧
    (∑ᶠ f : {f : (ZMod p)[X] // f.Monic ∧ f.natDegree = n},
        (Nat.card {a : ZMod p // f.1.eval a = 0} : ℚ))
      / (Nat.card {f : (ZMod p)[X] // f.Monic ∧ f.natDegree = n} : ℚ) = 1 := by
  have monics : ∀ m : ℕ, Nat.card {g : (ZMod p)[X] // g.Monic ∧ g.natDegree = m} = p ^ m := by
    intro m
    rw [Nat.card_congr ((monicEquivDegreeLT (R := ZMod p) m).trans
      (degreeLTEquiv (ZMod p) m).toEquiv), Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  suffices pairs : Nat.card {t : (ZMod p)[X] × ZMod p //
      t.1.Monic ∧ t.1.natDegree = n ∧ t.1.eval t.2 = 0} = p ^ n by
    refine ⟨pairs, monics n, ?_⟩
    have : Finite {f : (ZMod p)[X] // f.Monic ∧ f.natDegree = n} :=
      Finite.of_equiv _ ((monicEquivDegreeLT (R := ZMod p) n).trans
        (degreeLTEquiv (ZMod p) n).toEquiv).symm
    have := Fintype.ofFinite {f : (ZMod p)[X] // f.Monic ∧ f.natDegree = n}
    let E : (Σ f : {f : (ZMod p)[X] // f.Monic ∧ f.natDegree = n}, {a : ZMod p // f.1.eval a = 0}) ≃
        {t : (ZMod p)[X] × ZMod p // t.1.Monic ∧ t.1.natDegree = n ∧ t.1.eval t.2 = 0} :=
      { toFun := fun x => ⟨(x.1.1, x.2.1), x.1.2.1, x.1.2.2, x.2.2⟩
        invFun := fun t => ⟨⟨t.1.1, t.2.1, t.2.2.1⟩, ⟨t.1.2, t.2.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have s : (∑ᶠ f : {f : (ZMod p)[X] // f.Monic ∧ f.natDegree = n},
        (Nat.card {a : ZMod p // f.1.eval a = 0} : ℚ)) = ((p ^ n : ℕ) : ℚ) := by
      rw [finsum_eq_sum_of_fintype, ← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr E, pairs]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [s, monics n, div_self]
    push_cast
    exact pow_ne_zero _ hp0
  have hcard : Nat.card {g : (ZMod p)[X] // g.Monic ∧ g.natDegree = n - 1} = p ^ (n - 1) := by
    rw [Nat.card_congr ((monicEquivDegreeLT (R := ZMod p) (n - 1)).trans
      (degreeLTEquiv (ZMod p) (n - 1)).toEquiv), Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  let F : {g : (ZMod p)[X] // g.Monic ∧ g.natDegree = n - 1} × ZMod p →
      {t : (ZMod p)[X] × ZMod p // t.1.Monic ∧ t.1.natDegree = n ∧ t.1.eval t.2 = 0} :=
    fun x => ⟨((X - C x.2) * x.1.1, x.2), (monic_X_sub_C _).mul x.1.2.1, by
      rw [(monic_X_sub_C x.2).natDegree_mul x.1.2.1, natDegree_X_sub_C, x.1.2.2]; omega, by simp⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨⟨g, hg⟩, a⟩ ⟨⟨g', hg'⟩, a'⟩ h
      simp only [F, Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have : g = g' := mul_left_cancel₀ (X_sub_C_ne_zero a) h1
      subst this; rfl
    · rintro ⟨⟨f, a⟩, hf, hd, hr⟩
      obtain ⟨g, hg⟩ := (dvd_iff_isRoot.mpr hr : X - C a ∣ f)
      simp only at hf hd hg
      have hgm : g.Monic := (monic_X_sub_C a).of_mul_monic_left (hg ▸ hf)
      have hgd : g.natDegree = n - 1 := by
        rw [hg, (monic_X_sub_C a).natDegree_mul hgm, natDegree_X_sub_C] at hd; omega
      refine ⟨(⟨g, hgm, hgd⟩, a), ?_⟩
      simp only [F, Subtype.mk.injEq, Prod.mk.injEq, and_true]
      exact hg.symm
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, hcard, Nat.card_zmod, ← pow_succ]
  congr 1; omega

/-! ## round-numbers -/

private theorem round_necessary (N a b c : ℤ) (h : N = a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) :
    ¬ 3 ∣ N ∨ 9 ∣ N := by
  by_cases h3 : 3 ∣ N
  swap
  · exact Or.inl h3
  right
  have e : N = (a + b + c) * ((a + b + c) ^ 2 - 3 * (a * b + b * c + c * a)) := by rw [h]; ring
  have p3 : Prime (3 : ℤ) := Int.prime_three
  have hs : (3 : ℤ) ∣ a + b + c := by
    rcases p3.dvd_or_dvd (e ▸ h3) with h1 | h1
    · exact h1
    · have : (3 : ℤ) ∣ (a + b + c) ^ 2 := (dvd_sub_left (dvd_mul_right _ _)).mp h1
      exact p3.dvd_of_dvd_pow this
  have h2 : (3 : ℤ) ∣ (a + b + c) ^ 2 - 3 * (a * b + b * c + c * a) :=
    dvd_sub (dvd_pow hs two_ne_zero) (dvd_mul_right _ _)
  have := mul_dvd_mul hs h2
  rw [e]; simpa using this

private theorem round_nat (N : ℤ) (hN : 0 ≤ N) (h : ¬ 3 ∣ N ∨ 9 ∣ N) :
    ∃ a b c : ℕ, N = (a : ℤ) ^ 3 + (b : ℤ) ^ 3 + (c : ℤ) ^ 3 - 3 * a * b * c := by
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hN
  rcases h with h | h
  · have h' : ¬ 3 ∣ M := by exact_mod_cast h
    rcases (by omega : M % 3 = 1 ∨ M % 3 = 2) with h1 | h1
    · refine ⟨M / 3, M / 3, M / 3 + 1, ?_⟩
      have e : M = 3 * (M / 3) + 1 := by omega
      conv_lhs => rw [e]
      push_cast; ring
    · refine ⟨M / 3, M / 3 + 1, M / 3 + 1, ?_⟩
      have e : M = 3 * (M / 3) + 2 := by omega
      conv_lhs => rw [e]
      push_cast; ring
  · have h' : 9 ∣ M := by exact_mod_cast h
    obtain ⟨k, rfl⟩ := h'
    cases k with
    | zero => exact ⟨0, 0, 0, by simp⟩
    | succ j =>
      refine ⟨j, j + 1, j + 2, ?_⟩
      push_cast; ring

/-- `round-numbers`: an integer is `a³ + b³ + c³ - 3abc` with integers `a, b, c` iff it is not
divisible by `3` or is divisible by `9`; for a natural number the same holds with natural `a, b, c`. -/
theorem round_numbers :
    (∀ N : ℤ, (∃ a b c : ℤ, N = a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) ↔ ¬ 3 ∣ N ∨ 9 ∣ N) ∧
    (∀ N : ℕ, (∃ a b c : ℕ, (N : ℤ) = (a : ℤ) ^ 3 + (b : ℤ) ^ 3 + (c : ℤ) ^ 3 - 3 * a * b * c) ↔
      ¬ 3 ∣ N ∨ 9 ∣ N) ∧
    (∀ a b c d e f : ℤ,
      !![a, b, c; c, a, b; b, c, a] * !![d, e, f; f, d, e; e, f, d] =
        !![a * d + b * f + c * e, a * e + b * d + c * f, a * f + b * e + c * d;
           a * f + b * e + c * d, a * d + b * f + c * e, a * e + b * d + c * f;
           a * e + b * d + c * f, a * f + b * e + c * d, a * d + b * f + c * e] ∧
      (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) * (d ^ 3 + e ^ 3 + f ^ 3 - 3 * d * e * f) =
        (a * d + b * f + c * e) ^ 3 + (a * e + b * d + c * f) ^ 3 + (a * f + b * e + c * d) ^ 3
          - 3 * (a * d + b * f + c * e) * (a * e + b * d + c * f) * (a * f + b * e + c * d)) ∧
    (∀ M N : ℤ, (∃ a b c : ℤ, M = a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) →
      (∃ a b c : ℤ, N = a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) →
      ∃ a b c : ℤ, M * N = a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) := by
  have prod : ∀ a b c d e f : ℤ,
      (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) * (d ^ 3 + e ^ 3 + f ^ 3 - 3 * d * e * f) =
        (a * d + b * f + c * e) ^ 3 + (a * e + b * d + c * f) ^ 3 + (a * f + b * e + c * d) ^ 3
          - 3 * (a * d + b * f + c * e) * (a * e + b * d + c * f) * (a * f + b * e + c * d) := by
    intro a b c d e f; ring
  refine ⟨?_, ?_, fun a b c d e f => ⟨?_, prod a b c d e f⟩, ?_⟩
  rotate_left 2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · rintro M N ⟨a, b, c, rfl⟩ ⟨d, e, f, rfl⟩
    exact ⟨_, _, _, prod a b c d e f⟩
  · intro N
    constructor
    · rintro ⟨a, b, c, h⟩
      exact round_necessary N a b c h
    · rintro (h | h)
      · rcases (by omega : N % 3 = 1 ∨ N % 3 = 2) with h1 | h1
        · refine ⟨N / 3, N / 3, N / 3 + 1, ?_⟩
          have e : N = 3 * (N / 3) + 1 := by omega
          conv_lhs => rw [e]
          ring
        · refine ⟨N / 3, N / 3 + 1, N / 3 + 1, ?_⟩
          have e : N = 3 * (N / 3) + 2 := by omega
          conv_lhs => rw [e]
          ring
      · obtain ⟨k, rfl⟩ := h
        exact ⟨k - 1, k, k + 1, by ring⟩
  · intro N
    have e3 : (3 ∣ (N : ℤ)) ↔ 3 ∣ N := by exact_mod_cast Iff.rfl
    have e9 : (9 ∣ (N : ℤ)) ↔ 9 ∣ N := by exact_mod_cast Iff.rfl
    constructor
    · rintro ⟨a, b, c, h⟩
      rw [← e3, ← e9]
      exact round_necessary _ _ _ _ h
    · intro h
      rw [← e3, ← e9] at h
      exact round_nat _ (Int.natCast_nonneg _) h

/-! ## two-lines -/

/-- `px + qy + r`. -/
private noncomputable def lin (p q r : ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C q * MvPolynomial.X 1 + MvPolynomial.C r

private noncomputable def quad (a b c d e g : ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C a * MvPolynomial.X 0 ^ 2 + MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1
    + MvPolynomial.C c * MvPolynomial.X 1 ^ 2 + MvPolynomial.C d * MvPolynomial.X 0
    + MvPolynomial.C e * MvPolynomial.X 1 + MvPolynomial.C g

private theorem lin_deg_le (p q r : ℂ) : (lin p q r).totalDegree ≤ 1 := by
  have h : ∀ (s : ℂ) (i : Fin 2),
      (MvPolynomial.C s * MvPolynomial.X i : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
    intro s i
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  unfold lin
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by simp))
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (h _ _) (h _ _))

private theorem lin_deg (p q r : ℂ) (h : p ≠ 0 ∨ q ≠ 0) : (lin p q r).totalDegree = 1 := by
  refine le_antisymm (lin_deg_le p q r) ?_
  by_contra hc
  have h0 : (lin p q r).totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  have ev : ∀ x y : ℂ, p * x + q * y + r = (lin p q r).coeff 0 := by
    intro x y
    have := congrArg (MvPolynomial.eval ![x, y]) h0
    simpa [lin] using this
  have e0 := ev 0 0
  have e1 := ev 1 0
  have e2 := ev 0 1
  rcases h with h | h
  · exact h (by linear_combination e1 - e0)
  · exact h (by linear_combination e2 - e0)

private theorem eq_lin (u : MvPolynomial (Fin 2) ℂ) (hu : u.totalDegree ≤ 1) :
    ∃ p q r : ℂ, u = lin p q r := by
  refine ⟨u.coeff (Finsupp.single 0 1), u.coeff (Finsupp.single 1 1), u.coeff 0, ?_⟩
  ext m
  by_cases hm : m 0 + m 1 ≤ 1
  · have : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
      rcases (by omega : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1))
        with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
    have n1 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by simp
    have n2 : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := by simp
    have n3 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
      intro h
      have := DFunLike.congr_fun h 0
      simp at this
    rcases this with rfl | rfl | rfl <;>
      simp [lin, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
        n1, n2, n3, n1.symm, n2.symm, n3.symm]
  · have hsum : (∑ i ∈ m.support, m i) = m 0 + m 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _) (by simp), Fin.sum_univ_two]
    have z : ∀ v : MvPolynomial (Fin 2) ℂ, v.totalDegree ≤ 1 → v.coeff m = 0 := by
      intro v hv
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      omega
    rw [z u hu, z _ (lin_deg_le _ _ _)]

private theorem lines_of_coeffs (a b c d e g p q r s t u : ℂ)
    (h1 : a = p * s) (h2 : b = p * t + q * s) (h3 : c = q * t) (h4 : d = p * u + r * s)
    (h5 : e = q * u + r * t) (h6 : g = r * u) : quad a b c d e g = lin p q r * lin s t u := by
  subst h1 h2 h3 h4 h5 h6
  simp only [quad, lin, map_add, map_mul]
  ring

private theorem coeffs_of_lines (a b c d e g p q r s t u : ℂ)
    (h : quad a b c d e g = lin p q r * lin s t u) :
    a = p * s ∧ b = p * t + q * s ∧ c = q * t ∧ d = p * u + r * s ∧ e = q * u + r * t ∧
      g = r * u := by
  have ev : ∀ x y : ℂ, a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + g
      = (p * x + q * y + r) * (s * x + t * y + u) := by
    intro x y
    have := congrArg (MvPolynomial.eval ![x, y]) h
    simpa [quad, lin] using this
  have e00 := ev 0 0
  have e10 := ev 1 0
  have e20 := ev (-1) 0
  have e01 := ev 0 1
  have e02 := ev 0 (-1)
  have e11 := ev 1 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e10 + e20) / 2 - e00
  · linear_combination e11 - e10 - e01 + e00
  · linear_combination (e01 + e02) / 2 - e00
  · linear_combination (e10 - e20) / 2
  · linear_combination (e01 - e02) / 2
  · linear_combination e00

private theorem split_of_a (a b c d e g : ℂ) (ha : a ≠ 0)
    (hdet : 8 * a * c * g - 2 * a * e ^ 2 - 2 * b ^ 2 * g + 2 * b * d * e - 2 * c * d ^ 2 = 0) :
    ∃ p q r s t u : ℂ, p ≠ 0 ∧ s ≠ 0 ∧ a = p * s ∧ b = p * t + q * s ∧ c = q * t ∧
      d = p * u + r * s ∧ e = q * u + r * t ∧ g = r * u := by
  have hsq : ∃ α β : ℂ, α ^ 2 = b ^ 2 - 4 * a * c ∧ α * β = b * d - 2 * a * e ∧
      β ^ 2 = d ^ 2 - 4 * a * g := by
    have hD : (b * d - 2 * a * e) ^ 2 = (b ^ 2 - 4 * a * c) * (d ^ 2 - 4 * a * g) := by
      linear_combination (-2 * a) * hdet
    by_cases hA : b ^ 2 - 4 * a * c = 0
    · have hB : b * d - 2 * a * e = 0 := by
        rw [hA, zero_mul] at hD
        exact pow_eq_zero_iff two_ne_zero |>.mp hD
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (d ^ 2 - 4 * a * g) (n := 2) two_pos
      exact ⟨0, w, by rw [hA]; ring, by rw [hB]; ring, hw⟩
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) (n := 2) two_pos
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hA (by rw [← hw]; ring)
      refine ⟨w, (b * d - 2 * a * e) / w, hw, by field_simp, ?_⟩
      rw [div_pow, hD, hw, mul_div_cancel_left₀ _ hA]
  obtain ⟨α, β, h1, h2, h3⟩ := hsq
  refine ⟨1 / 2, (b - α) / (4 * a), (d - β) / (4 * a), 2 * a, b + α, d + β,
    by norm_num, mul_ne_zero two_ne_zero ha, by ring, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; linear_combination h1
  · field_simp; ring
  · field_simp; linear_combination 2 * h2
  · field_simp; linear_combination h3

/-- `two-lines`: for `f = a x² + b x y + c y² + d x + e y + g` over `ℂ` of degree `2`, `f` is a
product of two polynomials of degree `1` iff the determinant of the matrix is `0`. -/
theorem two_lines (a b c d e g : ℂ) (f : MvPolynomial (Fin 2) ℂ)
    (hf : f = MvPolynomial.C a * MvPolynomial.X 0 ^ 2
      + MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1
      + MvPolynomial.C c * MvPolynomial.X 1 ^ 2 + MvPolynomial.C d * MvPolynomial.X 0
      + MvPolynomial.C e * MvPolynomial.X 1 + MvPolynomial.C g)
    (hdeg : f.totalDegree = 2) :
    (∃ u v : MvPolynomial (Fin 2) ℂ, u.totalDegree = 1 ∧ v.totalDegree = 1 ∧ f = u * v) ↔
      Matrix.det !![2 * a, b, d; b, 2 * c, e; d, e, 2 * g] = 0 := by
  have hq : f = quad a b c d e g := hf
  have hdet : Matrix.det !![2 * a, b, d; b, 2 * c, e; d, e, 2 * g]
      = 8 * a * c * g - 2 * a * e ^ 2 - 2 * b ^ 2 * g + 2 * b * d * e - 2 * c * d ^ 2 := by
    rw [Matrix.det_fin_three]
    simp
    ring
  rw [hdet]
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    obtain ⟨p, q, r, rfl⟩ := eq_lin u hu.le
    obtain ⟨s, t, w, rfl⟩ := eq_lin v hv.le
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := coeffs_of_lines a b c d e g p q r s t w (hq ▸ h)
    rw [h1, h2, h3, h4, h5, h6]
    ring
  · intro h
    by_cases ha : a ≠ 0
    · obtain ⟨p, q, r, s, t, u, hp, hs, h1, h2, h3, h4, h5, h6⟩ := split_of_a a b c d e g ha h
      exact ⟨lin p q r, lin s t u, lin_deg _ _ _ (Or.inl hp), lin_deg _ _ _ (Or.inl hs),
        hq.trans (lines_of_coeffs _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6)⟩
    by_cases hc : c ≠ 0
    · obtain ⟨p, q, r, s, t, u, hp, hs, h1, h2, h3, h4, h5, h6⟩ :=
        split_of_a c b a e d g hc (by linear_combination h)
      exact ⟨lin q p r, lin t s u, lin_deg _ _ _ (Or.inr hp), lin_deg _ _ _ (Or.inr hs),
        hq.trans (lines_of_coeffs _ _ _ _ _ _ _ _ _ _ _ _ h3 (by rw [h2]; ring) h1 h5 h4 h6)⟩
    · push Not at ha hc
      have hb : b ≠ 0 := by
        intro hb
        have : f = lin d e g := by
          rw [hq]; simp [quad, lin, ha, hb, hc]
        have h1 := lin_deg_le d e g
        rw [← this, hdeg] at h1
        omega
      have hbg : b * g = d * e := by
        have h' : (2 * b) * (b * g - d * e) = 0 := by
          rw [ha, hc] at h; linear_combination -h
        rcases mul_eq_zero.mp h' with h1 | h1
        · exact absurd h1 (mul_ne_zero two_ne_zero hb)
        · exact sub_eq_zero.mp h1
      refine ⟨lin b 0 e, lin 0 1 (d / b), lin_deg _ _ _ (Or.inl hb),
        lin_deg _ _ _ (Or.inr one_ne_zero),
        hq.trans (lines_of_coeffs _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_)⟩
      · rw [ha]; ring
      · ring
      · rw [hc]; ring
      · field_simp; ring
      · ring
      · field_simp; linear_combination hbg

/-! ## slopes-of-pairs -/

private theorem quad_deg (m p q r : ℂ) : (quad m 0 1 q (p - m) r).totalDegree = 2 := by
  refine le_antisymm ?_ ?_
  · have t : ∀ (s : ℂ) (v : MvPolynomial (Fin 2) ℂ), v.totalDegree ≤ 2 →
        (MvPolynomial.C s * v).totalDegree ≤ 2 := by
      intro s v hv
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C]; omega
    have x2 : ∀ i : Fin 2, (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 2 :=
      fun i => by rw [MvPolynomial.totalDegree_X_pow]
    have x1 : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 2 :=
      fun i => by rw [MvPolynomial.totalDegree_X]; omega
    unfold quad
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (t _ _ (x2 0)) ?_)) (t _ _ (x2 1)))) (t _ _ (x1 0)))) (t _ _ (x1 1))))
      (by rw [MvPolynomial.totalDegree_C]; omega))
    simp
  · by_contra hc
    obtain ⟨s, t, u, h⟩ := eq_lin (quad m 0 1 q (p - m) r) (by omega)
    have ev : ∀ y : ℂ, y ^ 2 + (p - m) * y + r = t * y + u := by
      intro y
      have := congrArg (MvPolynomial.eval ![0, y]) h
      simpa [quad, lin] using this
    have h0 := ev 0
    have h1 := ev 1
    have h2 := ev (-1)
    have : (2 : ℂ) = 0 := by linear_combination h1 + h2 - 2 * h0
    exact two_ne_zero this

/-- `slopes-of-pairs`: for four different complex zeros `x₁, …, x₄` of `x⁴ + p x² + q x + r` with sum
`0` and `m = -(x₁ + x₂)²`, `y² + p y + q x + r + m (x² - y)` is a product of two polynomials of degree
`1` (variables `x = X 0`, `y = X 1`). Further conjuncts: the two lines and their slopes, the three
values of `m` and no others, and the two worked examples. -/
theorem slopes_of_pairs (x₁ x₂ x₃ x₄ p q r m : ℂ)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (_h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (_h24 : x₂ ≠ x₄) (_h34 : x₃ ≠ x₄)
    (hsum : x₁ + x₂ + x₃ + x₄ = 0)
    (e1 : x₁ ^ 4 + p * x₁ ^ 2 + q * x₁ + r = 0) (e2 : x₂ ^ 4 + p * x₂ ^ 2 + q * x₂ + r = 0)
    (e3 : x₃ ^ 4 + p * x₃ ^ 2 + q * x₃ + r = 0) (_e4 : x₄ ^ 4 + p * x₄ ^ 2 + q * x₄ + r = 0)
    (hm : m = -(x₁ + x₂) ^ 2) :
    (∃ u v : MvPolynomial (Fin 2) ℂ, u.totalDegree = 1 ∧ v.totalDegree = 1 ∧
      MvPolynomial.X 1 ^ 2 + MvPolynomial.C p * MvPolynomial.X 1 + MvPolynomial.C q * MvPolynomial.X 0
        + MvPolynomial.C r + MvPolynomial.C m * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) = u * v) ∧
    ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 2 + MvPolynomial.C p * MvPolynomial.X 1
        + MvPolynomial.C q * MvPolynomial.X 0
        + MvPolynomial.C r + MvPolynomial.C m * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1)
      = (MvPolynomial.X 1 - MvPolynomial.C (x₁ + x₂) * MvPolynomial.X 0 + MvPolynomial.C (x₁ * x₂))
        * (MvPolynomial.X 1 + MvPolynomial.C (x₁ + x₂) * MvPolynomial.X 0
            + MvPolynomial.C (x₃ * x₄))) ∧
    ((x₁ ^ 2 - x₂ ^ 2) / (x₁ - x₂) = x₁ + x₂ ∧ x₃ + x₄ = -(x₁ + x₂)) ∧
    (∀ n : ℂ,
      Matrix.det !![2 * n, 0, q; 0, 2, p - n; q, p - n, 2 * r]
        = -2 * (n + (x₁ + x₂) ^ 2) * (n + (x₁ + x₃) ^ 2) * (n + (x₁ + x₄) ^ 2)) ∧
    (∀ n : ℂ,
      (∃ u v : MvPolynomial (Fin 2) ℂ, u.totalDegree = 1 ∧ v.totalDegree = 1 ∧
        MvPolynomial.X 1 ^ 2 + MvPolynomial.C p * MvPolynomial.X 1
          + MvPolynomial.C q * MvPolynomial.X 0 + MvPolynomial.C r
          + MvPolynomial.C n * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) = u * v) ↔
        n = -(x₁ + x₂) ^ 2 ∨ n = -(x₁ + x₃) ^ 2 ∨ n = -(x₁ + x₄) ^ 2) ∧
    ((x₁ + x₂) ^ 2 ≠ (x₁ + x₃) ^ 2 ∧ (x₁ + x₂) ^ 2 ≠ (x₁ + x₄) ^ 2 ∧
      (x₁ + x₃) ^ 2 ≠ (x₁ + x₄) ^ 2) ∧
    ((∀ n : ℂ, Matrix.det !![2 * n, 0, -6; 0, 2, -7 - n; -6, -7 - n, 0]
        = -2 * n * (7 + n) ^ 2 - 72) ∧
      (∀ n : ℂ, -2 * n * (7 + n) ^ 2 - 72 = 0 ↔ n = -1 ∨ n = -4 ∨ n = -9) ∧
      (∀ x y : ℂ, y ^ 2 - 6 * y - 6 * x - x ^ 2 = (y - 3) ^ 2 - (x + 3) ^ 2 ∧
        (y - 3) ^ 2 - (x + 3) ^ 2 = (y - x - 6) * (y + x)) ∧
      (∀ x : ℂ, x ^ 4 - 7 * x ^ 2 - 6 * x = (x ^ 2 - x - 6) * (x ^ 2 + x)) ∧
      (∀ x : ℂ, x ^ 4 - 7 * x ^ 2 - 6 * x = 0 ↔ x = 3 ∨ x = -2 ∨ x = 0 ∨ x = -1) ∧
      ((3 : ℤ) + (-2) = 1 ∧ (3 : ℤ) + 0 = 3 ∧ (3 : ℤ) + (-1) = 2)) ∧
    ((∀ x y : ℂ, y ^ 2 - 2 * y + 8 * x - 3 + (-4) * (x ^ 2 - y)
          = y ^ 2 + 2 * y - 4 * x ^ 2 + 8 * x - 3 ∧
        y ^ 2 + 2 * y - 4 * x ^ 2 + 8 * x - 3 = (y + 1) ^ 2 - (2 * x - 2) ^ 2 ∧
        (y + 1) ^ 2 - (2 * x - 2) ^ 2 = (y - 2 * x + 3) * (y + 2 * x - 1)) ∧
      (∀ x : ℂ, x ^ 4 - 2 * x ^ 2 + 8 * x - 3 = (x ^ 2 - 2 * x + 3) * (x ^ 2 + 2 * x - 1)) ∧
      (∀ x : ℂ, x ^ 4 - 2 * x ^ 2 + 8 * x - 3 = 0 ↔
        x = 1 + Complex.I * (Real.sqrt 2 : ℂ) ∨ x = 1 - Complex.I * (Real.sqrt 2 : ℂ) ∨
        x = -1 + (Real.sqrt 2 : ℂ) ∨ x = -1 - (Real.sqrt 2 : ℂ))) := by
  have ex1 : (∀ n : ℂ, Matrix.det !![2 * n, 0, -6; 0, 2, -7 - n; -6, -7 - n, 0]
        = -2 * n * (7 + n) ^ 2 - 72) ∧
      (∀ n : ℂ, -2 * n * (7 + n) ^ 2 - 72 = 0 ↔ n = -1 ∨ n = -4 ∨ n = -9) ∧
      (∀ x y : ℂ, y ^ 2 - 6 * y - 6 * x - x ^ 2 = (y - 3) ^ 2 - (x + 3) ^ 2 ∧
        (y - 3) ^ 2 - (x + 3) ^ 2 = (y - x - 6) * (y + x)) ∧
      (∀ x : ℂ, x ^ 4 - 7 * x ^ 2 - 6 * x = (x ^ 2 - x - 6) * (x ^ 2 + x)) ∧
      (∀ x : ℂ, x ^ 4 - 7 * x ^ 2 - 6 * x = 0 ↔ x = 3 ∨ x = -2 ∨ x = 0 ∨ x = -1) ∧
      ((3 : ℤ) + (-2) = 1 ∧ (3 : ℤ) + 0 = 3 ∧ (3 : ℤ) + (-1) = 2) := by
    refine ⟨?_, ?_, fun x y => ⟨by ring, by ring⟩, fun x => by ring, ?_, by norm_num⟩
    · intro n
      rw [Matrix.det_fin_three]
      simp
      ring
    · intro n
      have e : -2 * n * (7 + n) ^ 2 - 72 = -2 * ((n + 1) * (n + 4) * (n + 9)) := by ring
      rw [e, mul_eq_zero, or_iff_right (by norm_num : (-2 : ℂ) ≠ 0), mul_eq_zero, mul_eq_zero,
        add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, or_assoc]
    · intro x
      have e : x ^ 4 - 7 * x ^ 2 - 6 * x = (x - 3) * (x - -2) * (x - 0) * (x - -1) := by ring
      simp only [e, mul_eq_zero, sub_eq_zero, or_assoc]
  have ex2 : (∀ x y : ℂ, y ^ 2 - 2 * y + 8 * x - 3 + (-4) * (x ^ 2 - y)
          = y ^ 2 + 2 * y - 4 * x ^ 2 + 8 * x - 3 ∧
        y ^ 2 + 2 * y - 4 * x ^ 2 + 8 * x - 3 = (y + 1) ^ 2 - (2 * x - 2) ^ 2 ∧
        (y + 1) ^ 2 - (2 * x - 2) ^ 2 = (y - 2 * x + 3) * (y + 2 * x - 1)) ∧
      (∀ x : ℂ, x ^ 4 - 2 * x ^ 2 + 8 * x - 3 = (x ^ 2 - 2 * x + 3) * (x ^ 2 + 2 * x - 1)) ∧
      (∀ x : ℂ, x ^ 4 - 2 * x ^ 2 + 8 * x - 3 = 0 ↔
        x = 1 + Complex.I * (Real.sqrt 2 : ℂ) ∨ x = 1 - Complex.I * (Real.sqrt 2 : ℂ) ∨
        x = -1 + (Real.sqrt 2 : ℂ) ∨ x = -1 - (Real.sqrt 2 : ℂ)) := by
    refine ⟨fun x y => ⟨by ring, by ring, by ring⟩, fun x => by ring, fun x => ?_⟩
    have s2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have e : x ^ 4 - 2 * x ^ 2 + 8 * x - 3 =
        (x - (1 + Complex.I * (Real.sqrt 2 : ℂ))) * (x - (1 - Complex.I * (Real.sqrt 2 : ℂ)))
          * (x - (-1 + (Real.sqrt 2 : ℂ))) * (x - (-1 - (Real.sqrt 2 : ℂ))) := by
      have a : (x - (1 + Complex.I * (Real.sqrt 2 : ℂ))) * (x - (1 - Complex.I * (Real.sqrt 2 : ℂ)))
          = x ^ 2 - 2 * x + 3 := by
        linear_combination (-(Real.sqrt 2 : ℂ) ^ 2) * Complex.I_sq + s2
      have b : (x - (-1 + (Real.sqrt 2 : ℂ))) * (x - (-1 - (Real.sqrt 2 : ℂ)))
          = x ^ 2 + 2 * x - 1 := by linear_combination -s2
      rw [a, mul_assoc, b]
      ring
    simp only [e, mul_eq_zero, sub_eq_zero, or_assoc]
  have hx4 : x₄ = -x₁ - x₂ - x₃ := by linear_combination hsum
  set β := p - (x₁ * x₂ + x₃ * x₄ - (x₁ + x₂) ^ 2) with hβ
  set γ := q - (x₁ + x₂) * (x₁ * x₂ - x₃ * x₄) with hγ
  set δ := r - x₁ * x₂ * (x₃ * x₄) with hδ
  have root : ∀ x : ℂ, x ^ 4 + p * x ^ 2 + q * x + r = 0 →
      (x - x₁) * (x - x₂) * (x - x₃) * (x - x₄) = 0 → β * x ^ 2 + γ * x + δ = 0 := by
    intro x hx h0
    rw [hβ, hγ, hδ]
    rw [hx4] at h0 ⊢
    linear_combination hx - h0
  have r1 := root x₁ e1 (by ring)
  have r2 := root x₂ e2 (by ring)
  have r3 := root x₃ e3 (by ring)
  have cancel : ∀ y z : ℂ, y ≠ z → β * y ^ 2 + γ * y + δ = 0 → β * z ^ 2 + γ * z + δ = 0 →
      β * (y + z) + γ = 0 := by
    intro y z hne hy hz
    have h : (y - z) * (β * (y + z) + γ) = 0 := by linear_combination hy - hz
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have c12 := cancel _ _ h12 r1 r2
  have c13 := cancel _ _ h13 r1 r3
  have hb0 : β = 0 := by
    have h : (x₂ - x₃) * β = 0 := by linear_combination c12 - c13
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h23)
  have hg0 : γ = 0 := by linear_combination c12 - (x₁ + x₂) * hb0
  have hd0 : δ = 0 := by linear_combination r1 - x₁ ^ 2 * hb0 - x₁ * hg0
  have hp : p = x₁ * x₂ + x₃ * x₄ - (x₁ + x₂) ^ 2 := by linear_combination hb0 - hβ
  have hq : q = (x₁ + x₂) * (x₁ * x₂ - x₃ * x₄) := by linear_combination hg0 - hγ
  have hr : r = x₁ * x₂ * (x₃ * x₄) := by linear_combination hd0 - hδ
  have split : MvPolynomial.X 1 ^ 2 + MvPolynomial.C p * MvPolynomial.X 1
      + MvPolynomial.C q * MvPolynomial.X 0 + MvPolynomial.C r
      + MvPolynomial.C m * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1)
      = lin (-(x₁ + x₂)) 1 (x₁ * x₂) * lin (x₁ + x₂) 1 (x₃ * x₄) := by
    rw [hm, hp, hq, hr]
    simp only [lin, map_add, map_mul, map_neg, map_sub, map_pow, map_one]
    ring
  have det : ∀ n : ℂ, Matrix.det !![2 * n, 0, q; 0, 2, p - n; q, p - n, 2 * r]
      = -2 * (n + (x₁ + x₂) ^ 2) * (n + (x₁ + x₃) ^ 2) * (n + (x₁ + x₄) ^ 2) := by
    intro n
    rw [Matrix.det_fin_three]
    simp
    rw [hp, hq, hr, hx4]
    ring
  have ne23 : (x₁ + x₂) ^ 2 ≠ (x₁ + x₃) ^ 2 := by
    intro h
    have : (x₂ - x₃) * (x₁ - x₄) = 0 := by rw [hx4]; linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact h23 (sub_eq_zero.mp h')
    · exact _h14 (sub_eq_zero.mp h')
  have ne24 : (x₁ + x₂) ^ 2 ≠ (x₁ + x₄) ^ 2 := by
    intro h
    have : (x₂ - x₄) * (x₁ - x₃) = 0 := by rw [hx4] at h ⊢; linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact _h24 (sub_eq_zero.mp h')
    · exact h13 (sub_eq_zero.mp h')
  have ne34 : (x₁ + x₃) ^ 2 ≠ (x₁ + x₄) ^ 2 := by
    intro h
    have : (x₃ - x₄) * (x₁ - x₂) = 0 := by rw [hx4] at h ⊢; linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact _h34 (sub_eq_zero.mp h')
    · exact h12 (sub_eq_zero.mp h')
  refine ⟨⟨_, _, lin_deg _ _ _ (Or.inr one_ne_zero), lin_deg _ _ _ (Or.inr one_ne_zero), split⟩,
    ?_, ⟨?_, by linear_combination hsum⟩, det, ?_, ⟨ne23, ne24, ne34⟩, ex1, ex2⟩
  · refine split.trans ?_
    simp only [lin, map_add, map_mul, map_neg, map_one]
    ring
  · rw [div_eq_iff (sub_ne_zero.2 h12)]
    ring
  · intro n
    have e : MvPolynomial.X 1 ^ 2 + MvPolynomial.C p * MvPolynomial.X 1
        + MvPolynomial.C q * MvPolynomial.X 0 + MvPolynomial.C r
        + MvPolynomial.C n * (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) = quad n 0 1 q (p - n) r := by
      simp only [quad, map_sub, map_one, map_zero]
      ring
    have t := two_lines n 0 1 q (p - n) r _ rfl (quad_deg n p q r)
    rw [mul_one, det n] at t
    rw [e]
    refine t.trans ?_
    rw [mul_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right (by norm_num : (-2 : ℂ) ≠ 0),
      add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, or_assoc]

/-! ## difference-of-squares -/

/-- `difference-of-squares`: each odd composite `n > 1` is `X² - k²` with `X > k + 1`; if `n = 3p`
with a prime `p > 3`, then `X = (p + 3) / 2` is the only such `X`. -/
theorem difference_of_squares :
    (∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → ∃ X k : ℕ, k + 1 < X ∧ n + k ^ 2 = X ^ 2) ∧
    (∀ p : ℕ, p.Prime → 3 < p → ∀ X : ℕ,
      (∃ k : ℕ, k + 1 < X ∧ 3 * p + k ^ 2 = X ^ 2) ↔ X = (p + 3) / 2) ∧
    (8051 + 7 ^ 2 = 90 ^ 2 ∧ 89 ^ 2 < 8051 ∧ 8051 < 90 ^ 2 ∧ 8051 = 97 * 83 ∧
      9991 + 3 ^ 2 = 100 ^ 2 ∧ 9991 = 103 * 97) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      (∀ X : ℕ, 3 * p < X ^ 2 ↔ Nat.sqrt (3 * p) + 1 ≤ X) ∧
      (Finset.Icc (Nat.sqrt (3 * p) + 1) ((p + 3) / 2)).card = (p + 3) / 2 - Nat.sqrt (3 * p) ∧
      (p : ℝ) / 2 - Real.sqrt (3 * p) <
        ((Finset.Icc (Nat.sqrt (3 * p) + 1) ((p + 3) / 2)).card : ℝ) ∧
      ((Finset.Icc (Nat.sqrt (3 * p) + 1) ((p + 3) / 2)).card : ℝ) ≤
        (p : ℝ) / 2 - Real.sqrt (3 * p) + 5 / 2 ∧
      ¬ 2 ∣ 3 * p ∧ 3 ∣ 3 * p) ∧
    (Nat.Prime 1000003 ∧
      (Finset.Icc (Nat.sqrt (3 * 1000003) + 1) ((1000003 + 3) / 2)).card = 498271) := by
  have count : ∀ p : ℕ, (Finset.Icc (Nat.sqrt (3 * p) + 1) ((p + 3) / 2)).card
      = (p + 3) / 2 - Nat.sqrt (3 * p) := by
    intro p
    rw [Nat.card_Icc]
    omega
  have big : Nat.sqrt (3 * 1000003) = 1732 := by
    rw [eq_comm, Nat.eq_sqrt]
    norm_num
  refine ⟨?_, ?_, by norm_num, ?_, by norm_num, by rw [count, big]⟩
  rotate_left 2
  · intro p hp hp3
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    have h3 : (p + 3) / 2 = j + 2 := by omega
    have le : Nat.sqrt (3 * p) ≤ j + 2 := by
      have : Nat.sqrt (3 * p) < j + 3 := by
        rw [Nat.sqrt_lt]
        nlinarith [sq_nonneg ((j : ℤ) - 1)]
      omega
    have c : ((Finset.Icc (Nat.sqrt (3 * p) + 1) ((p + 3) / 2)).card : ℝ)
        = (p : ℝ) / 2 + 3 / 2 - (Nat.sqrt (3 * p) : ℝ) := by
      rw [count, h3, Nat.cast_sub le, hj]
      push_cast
      ring
    have s1 : (Nat.sqrt (3 * p) : ℝ) ≤ Real.sqrt (3 * p) := by
      have := Real.nat_sqrt_le_real_sqrt (a := 3 * p)
      exact_mod_cast this
    have s2 : Real.sqrt (3 * p) ≤ (Nat.sqrt (3 * p) : ℝ) + 1 := by
      have := Real.real_sqrt_le_nat_sqrt_succ (a := 3 * p)
      exact_mod_cast this
    refine ⟨fun X => ?_, count p, by rw [c]; linarith, by rw [c]; linarith, by omega,
      dvd_mul_right _ _⟩
    rw [← Nat.sqrt_lt', Nat.lt_iff_add_one_le]
  · intro n hn hodd hcomp
    obtain ⟨a, ha, ha1, han⟩ := Nat.exists_dvd_of_not_prime2 hn hcomp
    obtain ⟨b, rfl⟩ := ha
    obtain ⟨hao, hbo⟩ := Nat.odd_mul.mp hodd
    have hb1 : 1 < b := by
      rcases hbo with ⟨j, hj⟩
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h
        have : b = 1 := by omega
        subst this
        omega
      · omega
    have main : ∀ x y : ℕ, Odd x → Odd y → 1 < y → y ≤ x →
        ∃ X k : ℕ, k + 1 < X ∧ x * y + k ^ 2 = X ^ 2 := by
      rintro x y ⟨i, rfl⟩ ⟨j, rfl⟩ hy hle
      obtain ⟨t, rfl⟩ : ∃ t, i = j + t := ⟨i - j, by omega⟩
      exact ⟨2 * j + t + 1, t, by omega, by ring⟩
    rcases le_total b a with h | h
    · exact main a b hao hbo hb1 h
    · rw [mul_comm]
      exact main b a hbo hao (by omega) h
  · intro p hp hp3 X
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    constructor
    · rintro ⟨k, hk, h⟩
      obtain ⟨d, rfl⟩ : ∃ d, X = k + d := ⟨X - k, by omega⟩
      have hd1 : 1 < d := by omega
      have hmul : d * (2 * k + d) = 3 * p := by nlinarith
      have h3 : 3 ∣ d * (2 * k + d) := hmul ▸ dvd_mul_right _ _
      have key : ∀ e y : ℕ, e * y = p → (e = 1 ∧ y = p) ∨ (e = p ∧ y = 1) := by
        intro e y h
        rcases (Nat.dvd_prime hp).mp ⟨y, h.symm⟩ with h1 | h1
        · rw [h1, one_mul] at h; exact Or.inl ⟨h1, h⟩
        · refine Or.inr ⟨h1, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
          rw [mul_one]; rw [h1] at h; exact h
      rcases Nat.prime_three.dvd_mul.mp h3 with ⟨e, he⟩ | ⟨e, he⟩
      · have hep : e * (2 * k + d) = p := by
          have : 3 * (e * (2 * k + d)) = 3 * p := by rw [← hmul, ← mul_assoc, ← he]
          omega
        rcases key _ _ hep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have hep : d * e = p := by
          have : 3 * (d * e) = 3 * p := by rw [← hmul, he, mul_left_comm]
          omega
        rcases key _ _ hep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rintro rfl
      refine ⟨j - 1, by omega, ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
      have e1 : (p + 3) / 2 = t + 3 := by omega
      rw [e1, hj, Nat.add_sub_cancel]
      ring

end Arche.Lessons.Claims.PO4
