import Mathlib.Order.Setoid.Partition
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
Solution of the problem on two equivalence relations on one set: when is the map to the pairs
of classes surjective?
-/

namespace Arche.Lessons.First.W1Maps.ProblemsQuotients

open Function

universe u

section General

variable {X : Type u} (r s : Setoid X)

/-- The map `f x = ([x], ⟨x⟩)` to the product of the two quotient sets. -/
def pairMap : X → Quotient r × Quotient s := fun x => (Quotient.mk r x, Quotient.mk s x)

/-- Step 1: `f x = f y` if and only if `x ∼ y` and `x ≈ y`. -/
lemma pairMap_eq_iff (x y : X) : pairMap r s x = pairMap r s y ↔ r x y ∧ s x y := by
  -- two pairs are equal when both entries are, and two classes when the elements are related
  rw [pairMap, pairMap, Prod.mk.injEq]
  exact and_congr Quotient.eq Quotient.eq

/-- The relation of part (a) is an equivalence relation. -/
lemma both_equivalence : Equivalence fun x y => r x y ∧ s x y :=
  ⟨fun x => ⟨r.refl' x, s.refl' x⟩, fun h => ⟨r.symm' h.1, s.symm' h.2⟩,
    fun h k => ⟨r.trans' h.1 k.1, s.trans' h.2 k.2⟩⟩

/-- Step 2, for the classes of `a` and `b`: `f x` is the pair of these classes exactly when `x`
lies in both. -/
lemma pairMap_eq_pair_iff (a b x : X) :
    pairMap r s x = (Quotient.mk r a, Quotient.mk s b) ↔
      x ∈ {z | r z a} ∧ x ∈ {z | s z b} := by
  rw [pairMap, Prod.mk.injEq]
  exact and_congr Quotient.eq Quotient.eq

/-- Step 2: `f` is surjective if and only if every class of `∼` meets every class of `≈`. -/
lemma pairMap_surjective_iff :
    Surjective (pairMap r s) ↔ ∀ C ∈ r.classes, ∀ D ∈ s.classes, (C ∩ D).Nonempty := by
  constructor
  · rintro hf _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨x, hx⟩ := hf (Quotient.mk r a, Quotient.mk s b)
    exact ⟨x, (pairMap_eq_pair_iff r s a b x).mp hx⟩
  · rintro h ⟨p, q⟩
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    obtain ⟨x, hx⟩ := h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨x, (pairMap_eq_pair_iff r s a b x).mpr hx⟩

end General

section Integers

/-- Congruence modulo `m` on the integers: `m` divides the difference. -/
def cong (m : ℕ) : Setoid ℤ where
  r a b := (m : ℤ) ∣ a - b
  iseqv :=
    ⟨fun a => by simp, fun {a b} h => by simpa using (dvd_neg.mpr h),
      fun {a b c} h k => by simpa using dvd_add h k⟩

lemma cong_iff (m : ℕ) (a b : ℤ) : cong m a b ↔ (m : ℤ) ∣ a - b := Iff.rfl

/-- Step 3: if `f` is surjective, a common divisor `d` of `m` and `n` is `1`. -/
lemma common_divisor_eq_one {m n : ℕ} (hf : Surjective (pairMap (cong m) (cong n)))
    {d : ℕ} (hdm : d ∣ m) (hdn : d ∣ n) : d = 1 := by
  -- the class of `0` modulo `m` meets the class of `1` modulo `n`
  obtain ⟨x, hx0, hx1⟩ := (pairMap_surjective_iff _ _).mp hf _ ⟨0, rfl⟩ _ ⟨1, rfl⟩
  have hmx : (m : ℤ) ∣ x := by simpa using (cong_iff m x 0).mp hx0
  have hnx : (n : ℤ) ∣ x - 1 := (cong_iff n x 1).mp hx1
  have h1 : (d : ℤ) ∣ x := (Int.natCast_dvd_natCast.mpr hdm).trans hmx
  have h2 : (d : ℤ) ∣ x - 1 := (Int.natCast_dvd_natCast.mpr hdn).trans hnx
  have h3 : (d : ℤ) ∣ 1 := by simpa using dvd_sub h1 h2
  exact Nat.dvd_one.mp (by exact_mod_cast h3)

/-- Step 4: without a common divisor greater than `1`, `f` is surjective. -/
lemma surjective_of_no_common_divisor {m n : ℕ} (hm : 1 ≤ m)
    (h : ¬ ∃ d : ℕ, 1 < d ∧ d ∣ m ∧ d ∣ n) : Surjective (pairMap (cong m) (cong n)) := by
  -- Bézout
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * m + v * n = 1 := by
    have hpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    have hle : ¬ 1 < Nat.gcd m n := fun hlt =>
      h ⟨_, hlt, Nat.gcd_dvd_left m n, Nat.gcd_dvd_right m n⟩
    have hg : Nat.gcd m n = 1 := by omega
    refine ⟨Nat.gcdA m n, Nat.gcdB m n, ?_⟩
    have := Nat.gcd_eq_gcd_ab m n
    rw [hg] at this
    push_cast at this
    linarith
  rintro ⟨p, q⟩
  induction p using Quotient.inductionOn with | _ a => ?_
  induction q using Quotient.inductionOn with | _ b => ?_
  refine ⟨a * v * n + b * u * m, (pairMap_eq_pair_iff _ _ a b _).mpr ⟨?_, ?_⟩⟩
  · have e : a * v * n + b * u * m - a = (b - a) * u * m := by linear_combination a * huv
    exact (cong_iff m _ a).mpr (e ▸ dvd_mul_left _ _)
  · have e : a * v * n + b * u * m - b = (a - b) * v * n := by linear_combination b * huv
    exact (cong_iff n _ b).mpr (e ▸ dvd_mul_left _ _)

end Integers

/-- `x.set.maps.two-quotients.solution`: (a) `f x = f y` exactly when `x ∼ y` and `x ≈ y`, and
this is an equivalence relation; (b) `f` is surjective iff every class of `∼` has an element in
common with every class of `≈`; (c) for congruence modulo `m` and `n` on `ℤ`, with `m, n ≥ 1`,
`f` is surjective iff `m` and `n` have no common divisor greater than `1`. -/
theorem two_quotients_solution :
    (∀ (X : Type u) (r s : Setoid X),
        (Equivalence (fun x y => r x y ∧ s x y) ∧
          ∀ x y, pairMap r s x = pairMap r s y ↔ r x y ∧ s x y) ∧
        (Surjective (pairMap r s) ↔
          ∀ C ∈ r.classes, ∀ D ∈ s.classes, (C ∩ D).Nonempty)) ∧
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        (Surjective (pairMap (cong m) (cong n)) ↔ ¬ ∃ d : ℕ, 1 < d ∧ d ∣ m ∧ d ∣ n) := by
  refine ⟨fun X r s => ⟨⟨both_equivalence r s, pairMap_eq_iff r s⟩,
    pairMap_surjective_iff r s⟩, fun m n hm _ => ⟨?_, surjective_of_no_common_divisor hm⟩⟩
  rintro hf ⟨d, hd, hdm, hdn⟩
  exact absurd (common_divisor_eq_one hf hdm hdn) hd.ne'

/-! ### The remarks -/

/-- The classes modulo `m ≥ 1` are those of the remainders `0, …, m - 1`, each once. -/
lemma remainder_bijective {m : ℕ} (hm : 1 ≤ m) :
    Bijective fun i : Fin m => Quotient.mk (cong m) ((i : ℕ) : ℤ) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  constructor
  · intro i j hij
    have h : (m : ℤ) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) := Quotient.eq.mp hij
    have hi := i.2
    have hj := j.2
    have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  · intro q
    induction q using Quotient.inductionOn with | _ a => ?_
    have h0 := Int.emod_nonneg a hm'.ne'
    have h1 := Int.emod_lt_of_pos a hm'
    refine ⟨⟨(a % m).toNat, by omega⟩, Quotient.eq.mpr ((cong_iff m _ a).mpr ?_)⟩
    simp only [Int.toNat_of_nonneg h0]
    exact ⟨-(a / m), by linarith [Int.emod_add_mul_ediv a m]⟩

lemma card_quotient {m : ℕ} (hm : 1 ≤ m) : Nat.card (Quotient (cong m)) = m := by
  rw [← Nat.card_eq_of_bijective _ (remainder_bijective hm), Nat.card_fin]

/-- The remarks of `x.set.maps.two-quotients.solution`. For `2` and `3` the six remainders modulo
`6` give all pairs, of which there are six. For `2` and `6` there are twelve pairs, only six are
values, and the pair of `0` modulo `2` and `1` modulo `6` is not a value. -/
theorem two_quotients_remarks :
    (Bijective fun i : Fin 6 => pairMap (cong 2) (cong 3) ((i : ℕ) : ℤ)) ∧
      Nat.card (Quotient (cong 2) × Quotient (cong 6)) = 12 ∧
      (Set.range (pairMap (cong 2) (cong 6))).ncard = 6 ∧
      (Quotient.mk (cong 2) 0, Quotient.mk (cong 6) 1) ∉
        Set.range (pairMap (cong 2) (cong 6)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨h2, h3⟩ := (pairMap_eq_iff _ _ _ _).mp hij
    rw [cong_iff] at h2 h3
    exact Fin.ext (by omega)
  · rintro ⟨p, q⟩
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    refine ⟨⟨((3 * a + 4 * b) % 6).toNat, by omega⟩,
      (pairMap_eq_pair_iff _ _ a b _).mpr ⟨(cong_iff 2 _ a).mpr ?_, (cong_iff 3 _ b).mpr ?_⟩⟩
    all_goals
      push_cast
      omega
  · rw [Nat.card_prod, card_quotient (by norm_num), card_quotient (by norm_num)]
  · -- the value at `x` depends only on the class of `x` modulo `6`
    have e : Set.range (pairMap (cong 2) (cong 6)) =
        Set.range fun i : Fin 6 => pairMap (cong 2) (cong 6) ((i : ℕ) : ℤ) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, rfl⟩
        refine ⟨⟨(x % 6).toNat, by omega⟩, (pairMap_eq_iff _ _ _ _).mpr
          ⟨(cong_iff 2 _ x).mpr ?_, (cong_iff 6 _ x).mpr ?_⟩⟩
        all_goals
          push_cast
          omega
      · rintro _ ⟨i, rfl⟩
        exact ⟨_, rfl⟩
    have inj : Injective fun i : Fin 6 => pairMap (cong 2) (cong 6) ((i : ℕ) : ℤ) := by
      intro i j hij
      have h6 := ((pairMap_eq_iff _ _ _ _).mp hij).2
      rw [cong_iff] at h6
      exact Fin.ext (by omega)
    rw [e, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj, Nat.card_fin]
  · rintro ⟨x, hx⟩
    obtain ⟨h2, h6⟩ := (pairMap_eq_pair_iff _ _ 0 1 x).mp hx
    have h2' := (cong_iff 2 x 0).mp h2
    have h6' := (cong_iff 6 x 1).mp h6
    omega

end Arche.Lessons.First.W1Maps.ProblemsQuotients
