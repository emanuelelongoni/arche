import Arche.Lessons.Next.N3Equation.OtherRoots
import Arche.Lessons.Next.N3Equation.SharedB

/-!
# The other two roots: three discriminants

Certifies `x.fld.equation.one-root.solution`.
-/

namespace Arche.Lessons.Next.N3Equation.OneRoot

open Polynomial IntermediateField Module

/-- Step 1. The square of `δ` is 49, and `f'(a) (6a² + 9a - 28) = 7`. -/
theorem first {E : Type*} [Field E] [Algebra ℚ E] (a b c : E) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a ^ 3 - 7 * a + 7 = 0) (hb : b ^ 3 - 7 * b + 7 = 0)
    (hc : c ^ 3 - 7 * c + 7 = 0) :
    (b = 3 * a ^ 2 + 4 * a - 14 ∧ c = -3 * a ^ 2 - 5 * a + 14) ∨
    (c = 3 * a ^ 2 + 4 * a - 14 ∧ b = -3 * a ^ 2 - 5 * a + 14) := by
  have key (b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hb : b ^ 3 - 7 * b + 7 = 0)
      (hc : c ^ 3 - 7 * c + 7 = 0) :
      ((a - b) * (a - c) * (b - c)) ^ 2 = 49 ∧ ((a - b) * (a - c) * (b - c) = 7 →
        b = 3 * a ^ 2 + 4 * a - 14 ∧ c = -3 * a ^ 2 - 5 * a + 14) := by
    obtain ⟨hD, ⟨e, h0, fb, fc⟩, -⟩ := OtherRoots.other_roots (K := ℚ) two_ne_zero (-7) 7 a b c
      hab hac hbc (by simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat]
                      linear_combination ha)
      (by simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat]
          linear_combination hb)
      (by simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat]
          linear_combination hc) _ _ rfl rfl
    refine ⟨by rw [hD, show (-4 * (-7) ^ 3 - 27 * 7 ^ 2 : ℚ) = 49 by norm_num, map_ofNat],
      fun h7 => ?_⟩
    rw [h7] at fb fc
    rw [show algebraMap ℚ E (-7) = -7 by rw [map_neg, map_ofNat]] at e
    have a4 : a ^ 4 = 7 * a ^ 2 - 7 * a := by linear_combination a * ha
    have hq := (div_eq_iff h0).mpr (show (7 : E) = (6 * a ^ 2 + 9 * a - 28) * _ by
      rw [e]
      linear_combination -18 * a4 - 27 * ha)
    have : CharZero E := algebraRat.charZero E
    rw [hq] at fb fc
    constructor
    · linear_combination fb
    · linear_combination fc
  obtain ⟨h1, h2⟩ := key b c hab hac hbc hb hc
  have : ((a - b) * (a - c) * (b - c) - 7) * ((a - b) * (a - c) * (b - c) + 7) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (h2 (sub_eq_zero.mp h))
  · exact Or.inr ((key c b hac hab hbc.symm hc hb).2 (by linear_combination -h))

/-- An irreducible cubic has two further roots in `ℂ`, and by `fld.equation.other-roots` the field of
one root contains them if and only if the discriminant is a square. -/
theorem criterion {K : Type*} [Field K] [Algebra K ℂ] (p q : K)
    (irr : Irreducible (X ^ 3 + C p * X + C q)) (a : ℂ)
    (ha : aeval a (X ^ 3 + C p * X + C q) = 0) :
    (∀ x : ℂ, aeval x (X ^ 3 + C p * X + C q) = 0 → x ∈ K⟮a⟯) ↔
      IsSquare (-4 * p ^ 3 - 27 * q ^ 2) := by
  classical
  have : CharZero K := (algebraMap K ℂ).charZero
  set f : K[X] := X ^ 3 + C p * X + C q with hf
  have hs : (f.rootSet ℂ).toFinset.card = 3 := by
    rw [Set.toFinset_card, card_rootSet_eq_natDegree irr.separable (IsAlgClosed.splits _), hf]
    compute_degree!
  have mem (x : ℂ) : x ∈ (f.rootSet ℂ).toFinset ↔ aeval x f = 0 := by
    rw [Set.mem_toFinset, mem_rootSet, and_iff_right irr.ne_zero]
  have h2 := Finset.card_erase_of_mem ((mem a).mpr ha)
  rw [hs] at h2
  obtain ⟨b, c, hbc, he⟩ := Finset.card_eq_two.mp h2
  have he' (x : ℂ) : (x ≠ a ∧ aeval x f = 0) ↔ (x = b ∨ x = c) := by
    rw [← mem, ← Finset.mem_erase, he, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨hba, hb⟩ := (he' b).mpr (Or.inl rfl)
  obtain ⟨hca, hc⟩ := (he' c).mpr (Or.inr rfl)
  rw [← (OtherRoots.other_roots two_ne_zero p q a b c hba.symm hca.symm hbc ha hb hc
    _ _ rfl rfl).2.2 irr]
  constructor
  · exact fun h => ⟨h b hb, h c hc⟩
  · rintro ⟨mb, mc⟩ x hx
    by_cases e : x = a
    · exact e ▸ mem_adjoin_simple_self K a
    · rcases (he' x).mp ⟨e, hx⟩ with rfl | rfl
      · exact mb
      · exact mc

/-- Step 2, for one cubic with whole coefficients. -/
theorem second (p q : ℤ) (h : ∀ n : ℤ, n ∣ q → n ^ 3 + p * n + q ≠ 0) (a : ℂ)
    (ha : a ^ 3 + p * a + q = 0) :
    (∀ x : ℂ, x ^ 3 + p * x + q = 0 → x ∈ ℚ⟮a⟯) ↔
      IsSquare (-4 * (p : ℚ) ^ 3 - 27 * (q : ℚ) ^ 2) := by
  have := criterion (p : ℚ) (q : ℚ) (SharedB.irreducible_cubic p q h) a (by simpa using ha)
  simpa using this

/-- Two cube roots of 2 differ by a power of `ω`. -/
theorem quotient {a b ω : ℂ} (ha : a ^ 3 = 2) (hb : b ^ 3 = 2) (hω : ω ^ 2 + ω + 1 = 0) :
    b = a ∨ b = ω * a ∨ b = ω ^ 2 * a := by
  have : (b - a) * ((b - ω * a) * (b - ω ^ 2 * a)) = 0 := by
    linear_combination hb - ha + (-a * b ^ 2 + ω * a ^ 2 * b - (ω - 1) * a ^ 3) * hω
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr ((mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp)

/-- Step 3. The fields with the property are those that contain `ω`. -/
theorem third (s ω : ℂ) (hs : s ^ 2 = -3) (hω : ω = (-1 + s) / 2) (K : IntermediateField ℚ ℂ) :
    (∀ a : ℂ, a ^ 3 = 2 → ∀ b : ℂ, b ^ 3 = 2 → b ∈ K⟮a⟯) ↔ ω ∈ K := by
  have hω2 : ω ^ 2 + ω + 1 = 0 := by rw [hω]; linear_combination hs / 4
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω2
  have root (x : ℂ) : aeval x (X ^ 3 + C (0 : K) * X + C (-2 : K)) = 0 ↔ x ^ 3 = 2 := by
    rw [← sub_eq_zero (a := x ^ 3)]
    simp only [map_zero, zero_mul, add_zero, map_add, map_pow, aeval_X, map_neg,
      map_ofNat, sub_eq_add_neg]
  constructor
  · intro h
    by_cases irr : Irreducible (X ^ 3 + C (0 : K) * X + C (-2 : K))
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (n := 3) (by norm_num)
      obtain ⟨d, hd⟩ := (criterion (0 : K) (-2) irr a ((root a).mpr ha)).mp
        fun x hx => h a ha x ((root x).mp hx)
      have hd' : (d : ℂ) ^ 2 = -108 := by
        have := congrArg (algebraMap K ℂ) hd
        rw [map_mul] at this
        rw [pow_two]
        refine this.symm.trans ?_
        rw [show (-4 * 0 ^ 3 - 27 * (-2) ^ 2 : K) = -108 by norm_num, map_neg, map_ofNat]
      have ms : s ∈ K := by
        have : ((d : ℂ) - 6 * s) * (d + 6 * s) = 0 := by linear_combination hd' - 36 * hs
        have h6 : (6 : ℂ) ∈ K := by simpa only [map_ofNat] using K.algebraMap_mem 6
        rcases mul_eq_zero.mp this with h | h
        · rw [show s = d / 6 by linear_combination -h / 6]
          exact div_mem d.2 h6
        · rw [show s = -(d / 6) by linear_combination h / 6]
          exact neg_mem (div_mem d.2 h6)
      have h2 : (2 : ℂ) ∈ K := by simpa only [map_ofNat] using K.algebraMap_mem 2
      rw [hω]
      exact div_mem (add_mem (neg_mem (one_mem K)) ms) h2
    · -- one root lies in `K`, so all do
      obtain ⟨r, hr⟩ : ∃ r : K, IsRoot (X ^ 3 + C (0 : K) * X + C (-2 : K)) r := by
        by_contra hn
        have deg : (X ^ 3 + C (0 : K) * X + C (-2 : K)).natDegree = 3 := by compute_degree!
        exact irr (irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
          (not_exists.mp hn))
      have hr' : (r : ℂ) ^ 3 = 2 := by
        refine (root r).mp ?_
        have := aeval_algebraMap_apply ℂ r (X ^ 3 + C (0 : K) * X + C (-2 : K))
        refine this.trans ?_
        rw [coe_aeval_eq_eval, hr.eq_zero, map_zero]
      have r0 : (r : ℂ) ≠ 0 := fun h0 => by norm_num [h0] at hr'
      have m := h r hr' (ω * r) (by rw [mul_pow, hω3, hr', one_mul])
      have hb : K⟮(r : ℂ)⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨r, rfl⟩)
      rw [hb, mem_bot] at m
      obtain ⟨y, hy⟩ := m
      have hy : (y : ℂ) = ω * r := hy
      rw [show ω = y / r by rw [hy, mul_div_cancel_right₀ _ r0]]
      exact div_mem y.2 r.2
  · intro m a ha b hb
    have ma := mem_adjoin_simple_self K a
    have mω : ω ∈ K⟮a⟯ := (K⟮a⟯).algebraMap_mem ⟨ω, m⟩
    rcases quotient ha hb hω2 with rfl | rfl | rfl
    · exact ma
    · exact mul_mem mω ma
    · exact mul_mem (pow_mem mω 2) ma

/-- `x.fld.equation.one-root.solution`. (a) for any three different roots `a, b, c` of
`x³ - 7x + 7` in a field over `ℚ`; (b) for every complex root `a` of the three cubics; (c) the
fields between `ℚ` and `ℂ` with the property are those that contain `ω`, and `ℚ(√-3) = ℚ(ω)` is the
smallest. -/
theorem one_root :
    (∀ (E : Type*) [Field E] [Algebra ℚ E] (a b c : E), a ≠ b → a ≠ c → b ≠ c →
      a ^ 3 - 7 * a + 7 = 0 → b ^ 3 - 7 * b + 7 = 0 → c ^ 3 - 7 * c + 7 = 0 →
      (b = 3 * a ^ 2 + 4 * a - 14 ∧ c = -3 * a ^ 2 - 5 * a + 14) ∨
      (c = 3 * a ^ 2 + 4 * a - 14 ∧ b = -3 * a ^ 2 - 5 * a + 14)) ∧
    (∀ a : ℂ, a ^ 3 - 3 * a + 1 = 0 → ∀ x : ℂ, x ^ 3 - 3 * x + 1 = 0 → x ∈ ℚ⟮a⟯) ∧
    (∀ a : ℂ, a ^ 3 - 4 * a + 1 = 0 → ¬ ∀ x : ℂ, x ^ 3 - 4 * x + 1 = 0 → x ∈ ℚ⟮a⟯) ∧
    (∀ a : ℂ, a ^ 3 - 21 * a - 7 = 0 → ∀ x : ℂ, x ^ 3 - 21 * x - 7 = 0 → x ∈ ℚ⟮a⟯) ∧
    (∀ s ω : ℂ, s ^ 2 = -3 → ω = (-1 + s) / 2 →
      (∀ K : IntermediateField ℚ ℂ,
        (∀ a : ℂ, a ^ 3 = 2 → ∀ b : ℂ, b ^ 3 = 2 → b ∈ K⟮a⟯) ↔ ω ∈ K) ∧
      ℚ⟮ω⟯ = ℚ⟮s⟯ ∧
      IsLeast {K : IntermediateField ℚ ℂ |
        ∀ a : ℂ, a ^ 3 = 2 → ∀ b : ℂ, b ^ 3 = 2 → b ∈ K⟮a⟯} ℚ⟮s⟯) := by
  have one (n : ℤ) (h : n ∣ 1) : n = 1 ∨ n = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one h)
  have seven (n : ℤ) (h : n ∣ -7) : n = 1 ∨ n = -1 ∨ n = 7 ∨ n = -7 := by
    have h1 : n ≤ 7 := Int.le_of_dvd (by norm_num) (by simpa using h)
    have h2 : -n ≤ 7 := Int.le_of_dvd (by norm_num) (by simpa using h)
    have h3 : -7 ≤ n := by omega
    interval_cases n <;> revert h <;> decide
  refine ⟨fun E _ _ => first, fun a ha x hx => ?_, fun a ha h => ?_, fun a ha x hx => ?_,
    fun s ω hs hω => ?_⟩
  · refine (second (-3) 1 (fun n hn => ?_) a ?_).mpr ⟨9, by norm_num⟩ x ?_
    · rcases one n hn with rfl | rfl <;> norm_num
    · push_cast; linear_combination ha
    · push_cast; linear_combination hx
  · have := (second (-4) 1 (fun n hn => ?_) a ?_).mp fun x hx => h x ?_
    · rw [show -4 * ((-4 : ℤ) : ℚ) ^ 3 - 27 * ((1 : ℤ) : ℚ) ^ 2 = ((229 : ℕ) : ℚ) by norm_num,
        Rat.isSquare_natCast_iff] at this
      obtain ⟨r, hr⟩ := this
      have : r ≤ 15 := by nlinarith
      interval_cases r <;> omega
    · rcases one n hn with rfl | rfl <;> norm_num
    · push_cast; linear_combination ha
    · push_cast at hx; linear_combination hx
  · refine (second (-21) (-7) (fun n hn => ?_) a ?_).mpr ⟨189, by norm_num⟩ x ?_
    · rcases seven n hn with rfl | rfl | rfl | rfl <;> norm_num
    · push_cast; linear_combination ha
    · push_cast; linear_combination hx
  · have eq : ℚ⟮ω⟯ = ℚ⟮s⟯ := by
      have two (F : IntermediateField ℚ ℂ) : (2 : ℂ) ∈ F := by
        simpa only [map_ofNat] using F.algebraMap_mem 2
      apply le_antisymm <;> rw [adjoin_simple_le_iff]
      · rw [hω]
        exact div_mem (add_mem (neg_mem (one_mem _)) (mem_adjoin_simple_self ℚ s)) (two _)
      · rw [show s = 2 * ω + 1 by rw [hω]; ring]
        exact add_mem (mul_mem (two _) (mem_adjoin_simple_self ℚ ω)) (one_mem _)
    refine ⟨third s ω hs hω, eq, ?_, fun K hK => ?_⟩
    · exact (third s ω hs hω _).mpr (eq ▸ mem_adjoin_simple_self ℚ ω)
    · rw [← eq]
      exact adjoin_simple_le_iff.mpr ((third s ω hs hω K).mp hK)

end Arche.Lessons.Next.N3Equation.OneRoot
