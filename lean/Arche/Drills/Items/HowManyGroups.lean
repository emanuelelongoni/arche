import Arche.Developments.SylowOrderPqHowManyGroups.Check02
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.IntegralDomain

/-! Certificates for the fixed drills of `dev.grp.sylow.order-pq.how-many-groups`. Lines, rows and
options are counted from `0`, as in the keys. -/

set_option autoImplicit false

namespace Arche.Drills.Items.HowManyGroups

open Subgroup Arche.Developments.SylowOrderPqHowManyGroups

/-! ### Nine elements -/

/-- The pairs of residues modulo `3`, with addition, written as a multiplicative group. -/
abbrev Pairs : Type := Multiplicative (ZMod 3 × ZMod 3)

/-- One generator for each of the four subgroups with three elements. -/
def gen : Fin 4 → Pairs := fun i =>
  Multiplicative.ofAdd (![((1 : ZMod 3), (0 : ZMod 3)), (0, 1), (1, 1), (1, 2)] i)

lemma gen_ne : ∀ i : Fin 4, gen i ≠ 1 := by decide

lemma pairs_cube : ∀ g : Pairs, g ^ 3 = 1 := by decide

lemma pairs_order (g : Pairs) (h : g ≠ 1) : orderOf g = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime (pairs_cube g) h

/-- The four generators give all the subgroups with three elements, each once. -/
lemma pairs_subgroups :
    Function.Bijective (fun i : Fin 4 =>
      (⟨zpowers (gen i), by
        rw [Nat.card_zpowers]; exact pairs_order _ (gen_ne i)⟩ :
        {H : Subgroup Pairs // Nat.card H = 3})) := by
  constructor
  · intro i j h
    have h1 : gen i ∈ zpowers (gen j) := by
      have h0 : zpowers (gen i) = zpowers (gen j) := congrArg Subtype.val h
      rw [← h0]; exact mem_zpowers _
    obtain ⟨n, hn, h2⟩ := (isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf.mp h1
      |> Finset.mem_image.mp
    rw [pairs_order _ (gen_ne j), Finset.mem_range] at hn
    have key : ∀ i j : Fin 4, ∀ n < 3, gen j ^ n = gen i → i = j := by decide
    exact key i j n hn h2
  · rintro ⟨H, hH⟩
    have h1 : ∃ g ∈ H, g ≠ 1 := by
      by_contra h
      push Not at h
      rw [(eq_bot_iff_forall H).mpr h, card_bot] at hH
      omega
    obtain ⟨g, hg, h1⟩ := h1
    have key : ∀ g : Pairs, g ≠ 1 → ∃ i : Fin 4, gen i = g ∨ gen i = g ^ 2 := by decide
    obtain ⟨i, hi⟩ := key g h1
    refine ⟨i, Subtype.ext ?_⟩
    have hle : zpowers (gen i) ≤ H := by
      rw [zpowers_le]
      rcases hi with hi | hi <;> rw [hi]
      · exact hg
      · exact pow_mem hg 2
    refine eq_of_le_of_card_ge hle ?_
    rw [hH, Nat.card_zpowers, pairs_order _ (gen_ne i)]

/-- `…/nine-elements`: the first line that does not follow is line `1`. For every group with `9`
elements the number of Sylow `3`-subgroups divides `1`, so it is `1` (line `0`), and the only one is
the whole group. But not every group with `9` elements has only one subgroup with `3` elements
(line `1`): the pairs of residues modulo `3` have four, eight elements of order `3` and none of
order `9`, and they are not cyclic. Lines `2` and `3` do follow from line `1`. -/
theorem nine_elements :
    (∀ (G : Type*) [Group G], Nat.card G = 9 →
      Nat.card (Sylow 3 G) ∣ 1 ∧ Nat.card (Sylow 3 G) = 1 ∧
      ∀ S : Sylow 3 G, S.toSubgroup = ⊤) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 9 →
      Nat.card {H : Subgroup G // Nat.card H = 3} = 1) ∧
    (Nat.card Pairs = 9 ∧ Nat.card {H : Subgroup Pairs // Nat.card H = 3} = 4 ∧
      Nat.card {g : Pairs // orderOf g = 3} = 8 ∧ (∀ g : Pairs, g ≠ 1 → orderOf g = 3) ∧
      (∀ g : Pairs, orderOf g ≠ 9) ∧ ¬ IsCyclic Pairs) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 9 →
      Nat.card {H : Subgroup G // Nat.card H = 3} = 1 →
      (∀ H : Subgroup G, Nat.card H = 3 → ∀ g : G, orderOf g = 3 → g ∈ H) ∧
      Nat.card {g : G // orderOf g = 3} = 2 ∧ Nat.card {g : G // orderOf g = 9} = 6 ∧
      ∀ g : G, orderOf g = 1 ∨ orderOf g = 3 ∨ (orderOf g = 9 ∧ zpowers g = ⊤)) := by
  have cardP : Nat.card Pairs = 9 := by simp [Pairs]
  have four : Nat.card {H : Subgroup Pairs // Nat.card H = 3} = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ pairs_subgroups), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have no9 : ∀ g : Pairs, orderOf g ≠ 9 := fun g h => by
    have := orderOf_dvd_of_pow_eq_one (pairs_cube g)
    rw [h] at this
    omega
  refine ⟨?_, fun h => ?_, ⟨cardP, four, ?_, pairs_order, no9, fun h => ?_⟩, ?_⟩
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have top (S : Sylow 3 G) : S.toSubgroup = ⊤ :=
      S.maximal_isPGroup.eq_of_le (IsPGroup.of_card (n := 2) (by rw [card_top, hG]; norm_num)) le_top
    have one : Nat.card (Sylow 3 G) = 1 :=
      Nat.card_eq_one_iff_unique.mpr
        ⟨⟨fun S T => Sylow.ext ((top S).trans (top T).symm)⟩, inferInstance⟩
    exact ⟨one ▸ dvd_rfl, one, top⟩
  · have := h Pairs cardP
    omega
  · have h2 : ∀ g : Pairs, orderOf g = 3 ↔ g ≠ 1 := fun g =>
      ⟨by rintro h rfl; simp at h, pairs_order g⟩
    simp only [h2]
    rw [Nat.card_eq_fintype_card]
    decide
  · obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp h
    exact no9 g (hg.trans cardP)
  · intro G _ hG h1
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨⟨sub⟩, ⟨⟨K, hK⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp h1
    have uniq (H : Subgroup G) (hH : Nat.card H = 3) : H = K :=
      congrArg Subtype.val (sub ⟨H, hH⟩ ⟨K, hK⟩)
    have mem (g : G) (hg : orderOf g = 3) : g ∈ K := by
      rw [← uniq (zpowers g) (by rw [Nat.card_zpowers, hg])]
      exact mem_zpowers g
    have ords (g : G) : orderOf g = 1 ∨ orderOf g = 3 ∨ orderOf g = 9 := by
      have hd := orderOf_dvd_natCard g
      rw [hG] at hd
      have h2 : Nat.divisors 9 = {1, 3, 9} := by decide
      have h3 := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
      rw [h2] at h3
      simpa using h3
    have small (g : G) (hg : g ∈ K) : orderOf g ∣ 3 := by
      have := orderOf_dvd_natCard (⟨g, hg⟩ : K)
      rwa [hK, orderOf_mk] at this
    refine ⟨fun H hH g hg => uniq H hH ▸ mem g hg, ?_, ?_, fun g => ?_⟩
    · have hs : {g : G | orderOf g = 3} = (K : Set G) \ {1} := by
        ext g
        constructor
        · intro hg
          refine ⟨mem g hg, ?_⟩
          rintro rfl
          simp at hg
        · rintro ⟨hg, h2⟩
          exact ((Nat.dvd_prime (by norm_num)).mp (small g hg)).resolve_left
            fun h3 => h2 (orderOf_eq_one_iff.mp h3)
      change Nat.card {g : G | orderOf g = 3} = 2
      rw [hs, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem K.one_mem,
        ← Nat.card_coe_set_eq]
      exact congrArg (· - 1) hK
    · have hs : {g : G | orderOf g = 9} = (K : Set G)ᶜ := by
        ext g
        constructor
        · intro hg hgK
          have h2 := small g hgK
          rw [show orderOf g = 9 from hg] at h2
          omega
        · intro hg
          rcases ords g with h2 | h2 | h2
          · exact absurd (orderOf_eq_one_iff.mp h2 ▸ K.one_mem) hg
          · exact absurd (mem g h2) hg
          · exact h2
      have h2 := Set.ncard_add_ncard_compl (K : Set G)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hG, ← hs] at h2
      have h3 : Nat.card (K : Set G) = 3 := hK
      change Nat.card {g : G | orderOf g = 9} = 6
      omega
    · rcases ords g with h2 | h2 | h2
      · exact .inl h2
      · exact .inr (.inl h2)
      · exact .inr (.inr ⟨h2, eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h2, hG])⟩)

/-! ### Roots of one -/

/-- For primes `p` and `q` the equation `c ^ p = 1` has `gcd (q - 1) p` solutions modulo `q`. -/
lemma card_roots (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    Nat.card {c : ZMod q // c ^ p = 1} = (q - 1).gcd p := by
  have := Fact.mk hq
  have h := IsCyclic.card_powMonoidHom_ker (G := (ZMod q)ˣ) p
  rw [Nat.card_eq_fintype_card (α := (ZMod q)ˣ), ZMod.card_units] at h
  rw [← h]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun u : (powMonoidHom p : (ZMod q)ˣ →* (ZMod q)ˣ).ker =>
      (⟨((u : (ZMod q)ˣ) : ZMod q), by
        have h1 : (u : (ZMod q)ˣ) ^ p = 1 := u.2
        rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]⟩ : {c : ZMod q // c ^ p = 1}))
    ⟨fun u v h => Subtype.ext (Units.ext (congrArg Subtype.val h)), fun c => ?_⟩)
  have h1 : (Units.ofPowEqOne c.1 p c.2 hp.ne_zero) ^ p = 1 := Units.pow_ofPowEqOne _ _
  exact ⟨⟨Units.ofPowEqOne c.1 p c.2 hp.ne_zero, h1⟩, Subtype.ext rfl⟩

/-- `…/how-many-roots`: the numbers of solutions are `3`, `1`, `5`, `1`. The residues other than `0`
modulo a prime `q` form a cyclic group with `q - 1` elements, and for primes `p` and `q` the equation
`c ^ p = 1` has `p` solutions if `p` divides `q - 1` and otherwise only `c = 1`. The solutions of
`c ^ 3 = 1` modulo `13` and of `c ^ 5 = 1` modulo `31` are listed. -/
theorem how_many_roots :
    (Nat.card {c : ZMod 13 // c ^ 3 = 1} = 3 ∧ Nat.card {c : ZMod 11 // c ^ 3 = 1} = 1 ∧
      Nat.card {c : ZMod 31 // c ^ 5 = 1} = 5 ∧ Nat.card {c : ZMod 7 // c ^ 5 = 1} = 1) ∧
    (∀ q : ℕ, q.Prime → IsCyclic (ZMod q)ˣ ∧ Nat.card (ZMod q)ˣ = q - 1 ∧
      ∀ c : ZMod q, c ≠ 0 ↔ IsUnit c) ∧
    (∀ p q : ℕ, p.Prime → q.Prime →
      (p ∣ q - 1 → Nat.card {c : ZMod q // c ^ p = 1} = p) ∧
      (¬ p ∣ q - 1 → ∀ c : ZMod q, c ^ p = 1 ↔ c = 1)) ∧
    (∀ c : ZMod 13, c ^ 3 = 1 ↔ c = 1 ∨ c = 3 ∨ c = 9) ∧
    (∀ c : ZMod 31, c ^ 5 = 1 ↔ c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 8 ∨ c = 16) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun q hq => ?_, fun p q hp hq => ⟨fun h => ?_, fun h c => ?_⟩,
    by decide, by decide⟩
  · exact card_roots 3 13 (by norm_num) (by norm_num)
  · exact card_roots 3 11 (by norm_num) (by norm_num)
  · exact card_roots 5 31 (by norm_num) (by norm_num)
  · exact card_roots 5 7 (by norm_num) (by norm_num)
  · have := Fact.mk hq
    exact ⟨inferInstance, by rw [Nat.card_eq_fintype_card, ZMod.card_units],
      fun c => isUnit_iff_ne_zero.symm⟩
  · rw [card_roots p q hp hq, Nat.gcd_eq_right h]
  · have h1 := card_roots p q hp hq
    rw [((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm] at h1
    obtain ⟨⟨sub⟩, -⟩ := Nat.card_eq_one_iff_unique.mp h1
    exact ⟨fun hc => congrArg Subtype.val (sub ⟨c, hc⟩ ⟨1, one_pow p⟩), by rintro rfl; simp⟩

/-! ### Passing a letter `b` by a letter `a` -/

section Sorting

variable {G : Type*} [Group G] {a b : G} {q p s : ℕ}

/-- `b ^ j` passes `a ^ n` and multiplies the exponent by `s ^ j`. -/
lemma pass (h : b * a * b⁻¹ = a ^ s) (j n : ℕ) : b ^ j * a ^ n = a ^ (s ^ j * n) * b ^ j := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have h1 (m : ℕ) : b * a ^ m = a ^ (s * m) * b := by
      rw [pow_mul, ← h, conj_pow]; group
    rw [pow_succ, mul_assoc, h1, ← mul_assoc, ih, mul_assoc]
    congr 2
    ring

/-- Conjugating `j` times by `b` multiplies the exponent `j` times by `s`. -/
lemma conj_times (h : b * a * b⁻¹ = a ^ s) (j : ℕ) : b ^ j * a * (b ^ j)⁻¹ = a ^ s ^ j := by
  have := pass h j 1
  rw [pow_one, mul_one] at this
  rw [this, mul_inv_cancel_right]

/-- Two elements that obey the three rules generate only products `a ^ i * b ^ j`. -/
lemma sorted (hq : 0 < q) (hp : 0 < p) (ha : a ^ q = 1) (hb : b ^ p = 1)
    (h : b * a * b⁻¹ = a ^ s) (hgen : closure {a, b} = ⊤) (g : G) :
    ∃ i < q, ∃ j < p, g = a ^ i * b ^ j := by
  have all : ∃ n m : ℕ, g = a ^ n * b ^ m := by
    have hg : g ∈ closure {a, b} := hgen ▸ mem_top g
    have stepa (x : G) (hx : ∃ n m : ℕ, x = a ^ n * b ^ m) (k : ℕ) :
        ∃ n m : ℕ, a ^ k * x = a ^ n * b ^ m := by
      obtain ⟨n, m, rfl⟩ := hx
      exact ⟨k + n, m, by rw [pow_add, mul_assoc]⟩
    have stepb (x : G) (hx : ∃ n m : ℕ, x = a ^ n * b ^ m) (k : ℕ) :
        ∃ n m : ℕ, b ^ k * x = a ^ n * b ^ m := by
      obtain ⟨n, m, rfl⟩ := hx
      exact ⟨s ^ k * n, k + m, by rw [← mul_assoc, pass h, mul_assoc, pow_add]⟩
    have inva : a⁻¹ = a ^ (q - 1) :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hq, ha])
    have invb : b⁻¹ = b ^ (p - 1) :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hp, hb])
    induction hg using closure_induction_left with
    | one => exact ⟨0, 0, by simp⟩
    | mul_left x hx y _ ih =>
      rcases hx with rfl | rfl
      · simpa using stepa y ih 1
      · simpa using stepb y ih 1
    | inv_mul_cancel x hx y _ ih =>
      rcases hx with rfl | rfl
      · rw [inva]; exact stepa y ih _
      · rw [invb]; exact stepb y ih _
  obtain ⟨n, m, rfl⟩ := all
  exact ⟨n % q, Nat.mod_lt _ hq, m % p, Nat.mod_lt _ hp, by
    rw [← pow_eq_pow_mod n ha, ← pow_eq_pow_mod m hb]⟩

/-- If the orders of `a` and `b` have no common factor, different pairs of exponents below the
orders give different products `a ^ i * b ^ j`. -/
lemma distinct (ha : orderOf a = q) (hb : orderOf b = p) (hco : q.Coprime p) {i i' j j' : ℕ}
    (hi : i < q) (hi' : i' < q) (hj : j < p) (hj' : j' < p)
    (h : a ^ i * b ^ j = a ^ i' * b ^ j') : i = i' ∧ j = j' := by
  have h1 : (a ^ i')⁻¹ * a ^ i = b ^ j' * (b ^ j)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  have h2 : (a ^ i')⁻¹ * a ^ i = 1 := by
    have hd := (disjoint_of_coprime_natCard (H := zpowers a) (K := zpowers b)
      (by rwa [Nat.card_zpowers, Nat.card_zpowers, ha, hb])).eq_bot
    rw [← mem_bot, ← hd]
    refine mem_inf.mpr ⟨mul_mem (inv_mem (npow_mem_zpowers a _)) (npow_mem_zpowers a _), ?_⟩
    rw [h1]
    exact mul_mem (npow_mem_zpowers b _) (inv_mem (npow_mem_zpowers b _))
  have h3 : b ^ j' * (b ^ j)⁻¹ = 1 := h1 ▸ h2
  refine ⟨?_, ?_⟩
  · have := pow_inj_mod.mp (inv_mul_eq_one.mp h2)
    rw [ha, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at this
    exact this.symm
  · have := pow_inj_mod.mp (mul_inv_eq_one.mp h3)
    rw [hb, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
    exact this.symm

end Sorting

/-! ### Models: maps on the residues modulo `q` -/

section Model

variable (q p : ℕ) [Fact q.Prime] [NeZero p]

/-- The map `x ↦ x + 1`. -/
def shift : Check02.aff q p := Check02.mk q p 1 1 (one_pow p)

/-- The map `x ↦ s x`, where `s ^ p = 1`. -/
def times (s : ZMod q) (hs : s ^ p = 1) : Check02.aff q p := Check02.mk q p s 0 hs

variable {q p}

omit [NeZero p] in
lemma aff_ext {f g : Check02.aff q p}
    (h : ∀ x, (f : Equiv.Perm (ZMod q)) x = (g : Equiv.Perm (ZMod q)) x) : f = g :=
  Subtype.ext (Equiv.ext h)

lemma shift_pow (n : ℕ) (x : ZMod q) :
    ((shift q p ^ n : Check02.aff q p) : Equiv.Perm (ZMod q)) x = x + n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change ((shift q p ^ n : Check02.aff q p) : Equiv.Perm (ZMod q)) (1 * x + 1) = _
    rw [ih]; push_cast; ring

lemma times_pow (s : ZMod q) (hs : s ^ p = 1) (n : ℕ) (x : ZMod q) :
    ((times q p s hs ^ n : Check02.aff q p) : Equiv.Perm (ZMod q)) x = s ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change ((times q p s hs ^ n : Check02.aff q p) : Equiv.Perm (ZMod q)) (s * x + 0) = _
    rw [ih]; ring

lemma shift_q : shift q p ^ q = 1 := aff_ext fun x => by rw [shift_pow]; simp

lemma times_p (s : ZMod q) (hs : s ^ p = 1) : times q p s hs ^ p = 1 :=
  aff_ext fun x => by rw [times_pow, hs]; simp

lemma model_rule (s : ℕ) (hs : (s : ZMod q) ^ p = 1) :
    times q p s hs * shift q p * (times q p s hs)⁻¹ = shift q p ^ s := by
  rw [mul_inv_eq_iff_eq_mul]
  refine aff_ext fun x => ?_
  change (s : ZMod q) * (1 * x + 1) + 0 =
    ((shift q p ^ s : Check02.aff q p) : Equiv.Perm (ZMod q)) (s * x + 0)
  rw [shift_pow]; ring

lemma shift_order : orderOf (shift q p) = q := by
  refine orderOf_eq_prime shift_q fun h => ?_
  have h1 := shift_pow (q := q) (p := p) 1 0
  rw [pow_one, h] at h1
  simp at h1

lemma times_order (hp : p.Prime) (s : ZMod q) (hs : s ^ p = 1) (h1 : s ≠ 1) :
    orderOf (times q p s hs) = p := by
  have := Fact.mk hp
  refine orderOf_eq_prime (times_p s hs) fun h => h1 ?_
  have h2 := times_pow (q := q) (p := p) s hs 1 1
  rw [pow_one, h] at h2
  simpa using h2.symm

end Model

instance fact_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- `…/new-generators`: in every group, if `a` has order `11`, `b` has order `5` and
`b a b⁻¹ = a ^ 3`, the only exponents between `1` and `10` are `9`, `5`, `4` and `3`. Conjugating
`j` times by `b` gives the exponent `3 ^ j`, and every power `c` of `a` has `b c b⁻¹ = c ^ 3`. Such
a group exists. -/
theorem new_generators :
    (∀ (G : Type*) [Group G] (a b : G), orderOf a = 11 → orderOf b = 5 → b * a * b⁻¹ = a ^ 3 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 10 →
        (b ^ 2 * a * (b ^ 2)⁻¹ = a ^ k ↔ k = 9) ∧ (b ^ 3 * a * (b ^ 3)⁻¹ = a ^ k ↔ k = 5) ∧
        (b ^ 4 * a * (b ^ 4)⁻¹ = a ^ k ↔ k = 4) ∧
        (b * a ^ 2 * b⁻¹ = (a ^ 2) ^ k ↔ k = 3)) ∧
      (∀ j : ℕ, b ^ j * a * (b ^ j)⁻¹ = a ^ 3 ^ j) ∧
      (∀ c ∈ zpowers a, b * c * b⁻¹ = c ^ 3)) ∧
    (∃ (G : Type) (_ : Group G) (a b : G),
      orderOf a = 11 ∧ orderOf b = 5 ∧ b * a * b⁻¹ = a ^ 3) := by
  constructor
  · intro G _ a b ha _ h
    have hc : ∀ c ∈ zpowers a, b * c * b⁻¹ = c ^ 3 := by
      rintro _ ⟨n, rfl⟩
      change b * a ^ n * b⁻¹ = (a ^ n) ^ 3
      rw [← conj_zpow, h, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    refine ⟨fun k h1 h2 => ?_, conj_times h, hc⟩
    rw [conj_times h, conj_times h, conj_times h, hc _ (npow_mem_zpowers a 2), ← pow_mul,
      ← pow_mul]
    simp only [pow_inj_mod, ha]
    omega
  · exact ⟨Check02.aff 11 5, inferInstance, shift 11 5, times 11 5 ((3 : ℕ) : ZMod 11) (by decide),
      shift_order, times_order (by norm_num) _ _ (by decide), model_rule 3 (by decide)⟩

/-- `…/sort-the-product`: in every group, if `a` has order `7`, `b` has order `3` and
`b a = a ^ 2 b`, the only `i ≤ 6`, `j ≤ 2` with `a ^ i b ^ j` equal to `b a ^ 3`, `b ^ 2 a`,
`(a b) ^ 2`, `(a b) ^ 3` are `(6, 1)`, `(4, 2)`, `(3, 2)`, `(0, 0)`. Whenever `b` passes a power of
`a`, the exponent is doubled. Such a group exists. -/
theorem sort_the_product :
    (∀ (G : Type*) [Group G] (a b : G), orderOf a = 7 → orderOf b = 3 → b * a = a ^ 2 * b →
      (∀ i j : ℕ, i ≤ 6 → j ≤ 2 →
        (b * a ^ 3 = a ^ i * b ^ j ↔ i = 6 ∧ j = 1) ∧
        (b ^ 2 * a = a ^ i * b ^ j ↔ i = 4 ∧ j = 2) ∧
        ((a * b) ^ 2 = a ^ i * b ^ j ↔ i = 3 ∧ j = 2) ∧
        ((a * b) ^ 3 = a ^ i * b ^ j ↔ i = 0 ∧ j = 0)) ∧
      (∀ n : ℕ, b * a ^ n = a ^ (2 * n) * b) ∧ (a * b) ^ 3 = 1) ∧
    (∃ (G : Type) (_ : Group G) (a b : G),
      orderOf a = 7 ∧ orderOf b = 3 ∧ b * a = a ^ 2 * b) := by
  constructor
  · intro G _ a b ha hb h
    have h' : b * a * b⁻¹ = a ^ 2 := by rw [h, mul_inv_cancel_right]
    have e1 (n : ℕ) : b * a ^ n = a ^ (2 * n) * b := by simpa using pass h' 1 n
    have e2 : b ^ 2 * a = a ^ 4 * b ^ 2 := by simpa using pass h' 2 1
    have e3 : (a * b) ^ 2 = a ^ 3 * b ^ 2 := by
      calc (a * b) ^ 2 = a * (b * a) * b := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = a ^ 3 * b ^ 2 := by rw [h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have e4 : (a * b) ^ 3 = 1 := by
      calc (a * b) ^ 3 = (a * b) ^ 2 * a * b := by rw [pow_succ, mul_assoc]
        _ = a ^ 3 * (b ^ 2 * a) * b := by rw [e3]; simp only [mul_assoc]
        _ = a ^ 7 * b ^ 3 := by rw [e2]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = 1 := by rw [← ha, pow_orderOf_eq_one, ← hb, pow_orderOf_eq_one, one_mul]
    have key {x : G} {i₀ j₀ : ℕ} (hx : x = a ^ i₀ * b ^ j₀) (hi₀ : i₀ < 7) (hj₀ : j₀ < 3)
        {i j : ℕ} (hi : i ≤ 6) (hj : j ≤ 2) : x = a ^ i * b ^ j ↔ i = i₀ ∧ j = j₀ := by
      constructor
      · intro h1
        exact distinct ha hb (by norm_num) (by omega) hi₀ (by omega) hj₀ (h1.symm.trans hx)
      · rintro ⟨rfl, rfl⟩
        exact hx
    exact ⟨fun i j hi hj => ⟨key (by simpa using e1 3) (by norm_num) (by norm_num) hi hj,
      key e2 (by norm_num) (by norm_num) hi hj, key e3 (by norm_num) (by norm_num) hi hj,
      key (by simpa using e4) (by norm_num) (by norm_num) hi hj⟩, e1, e4⟩
  · exact ⟨Check02.aff 7 3, inferInstance, shift 7 3, times 7 3 ((2 : ℕ) : ZMod 7) (by decide),
      shift_order, times_order (by norm_num) _ _ (by decide),
      mul_inv_eq_iff_eq_mul.mp (model_rule 2 (by decide))⟩

/-! ### The largest group with three rules -/

/-- The rules `a ^ q = e`, `b ^ p = e`, `b a b⁻¹ = a ^ s` on two letters, `0` for `a` and `1` for
`b`. -/
def rules (q p s : ℕ) : Set (FreeGroup (Fin 2)) :=
  {.of 0 ^ q, .of 1 ^ p, .of 1 * .of 0 * (.of 1)⁻¹ * (.of 0 ^ s)⁻¹}

/-- The largest group that two elements obeying the rules can generate: the presented group. That
it is the largest is `largest`. -/
abbrev Largest (q p s : ℕ) : Type := PresentedGroup (rules q p s)

/-- The generator `a`. -/
def A (q p s : ℕ) : Largest q p s := .of 0

/-- The generator `b`. -/
def B (q p s : ℕ) : Largest q p s := .of 1

section Presented

variable {q p s : ℕ}

lemma A_pow : A q p s ^ q = 1 := PresentedGroup.one_of_mem (.inl rfl)

lemma B_pow : B q p s ^ p = 1 := PresentedGroup.one_of_mem (.inr (.inl rfl))

lemma AB_rule : B q p s * A q p s * (B q p s)⁻¹ = A q p s ^ s :=
  mul_inv_eq_one.mp (PresentedGroup.one_of_mem (rels := rules q p s) (.inr (.inr rfl)))

lemma gen_AB : closure {A q p s, B q p s} = ⊤ := by
  rw [← PresentedGroup.closure_range_of (rules q p s)]
  congr 1
  ext x
  simp [A, B, Fin.exists_fin_two, eq_comm]

/-- The presented group obeys the rules and is generated by `a` and `b`, and every group generated by
two elements that obey them is an image of it. -/
theorem largest {G : Type*} [Group G] (x y : G) (hx : x ^ q = 1) (hy : y ^ p = 1)
    (h : y * x * y⁻¹ = x ^ s) :
    ∃ f : Largest q p s →* G, f (A q p s) = x ∧ f (B q p s) = y ∧
      (closure {x, y} = ⊤ → Function.Surjective f) := by
  have hr : ∀ r ∈ rules q p s, FreeGroup.lift ![x, y] r = 1 := by
    rintro r (rfl | rfl | rfl)
    · simpa using hx
    · simpa using hy
    · simpa [mul_inv_eq_one] using h
  have h0 : PresentedGroup.toGroup hr (A q p s) = x := PresentedGroup.toGroup.of hr
  have h1 : PresentedGroup.toGroup hr (B q p s) = y := PresentedGroup.toGroup.of hr
  refine ⟨PresentedGroup.toGroup hr, h0, h1, fun hg => ?_⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hg, closure_le]
  rintro z (rfl | rfl)
  · exact ⟨_, h0⟩
  · exact ⟨_, h1⟩

/-- If `s ^ p = 1` modulo the prime `q`, the `q * p` products `a ^ i * b ^ j` are different and are
all the elements. -/
theorem no_collapse [Fact q.Prime] [NeZero p] (hs : (s : ZMod q) ^ p = 1) :
    Function.Bijective
      (fun x : Fin q × Fin p => A q p s ^ (x.1 : ℕ) * B q p s ^ (x.2 : ℕ)) := by
  constructor
  · obtain ⟨f, fa, fb, -⟩ := largest (q := q) (p := p) (s := s)
      (shift q p, (1 : Multiplicative (ZMod p))) (times q p s hs, Multiplicative.ofAdd 1)
      (by rw [Prod.pow_mk, shift_q, one_pow]; rfl)
      (by rw [Prod.pow_mk, times_p, ← ofAdd_nsmul]; simp)
      (by
        rw [Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk, Prod.pow_mk, model_rule]
        simp)
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h1 := congrArg f h
    simp only [map_mul, map_pow, fa, fb, Prod.pow_mk, Prod.mk_mul_mk, one_pow, one_mul,
      ← ofAdd_nsmul, nsmul_eq_mul, mul_one, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h1
    obtain ⟨h2, h3⟩ := h1
    have hj : j = j' := Fin.ext (by
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
      rwa [Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at this)
    subst hj
    have h4 := DFunLike.congr_fun (congrArg Subtype.val (mul_right_cancel h2)) (0 : ZMod q)
    rw [shift_pow, shift_pow, zero_add, zero_add] at h4
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h4
    rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i'.2] at this
    rw [Fin.ext this]
  · intro g
    obtain ⟨i, hi, j, hj, h⟩ := sorted (Nat.Prime.pos Fact.out) (NeZero.pos p) A_pow B_pow AB_rule
      gen_AB g
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), h.symm⟩

theorem card_no_collapse [Fact q.Prime] [NeZero p] (hs : (s : ZMod q) ^ p = 1) :
    Nat.card (Largest q p s) = q * p := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (no_collapse hs))]
  simp

/-- Conjugating `p` times gives `a ^ (s ^ p) = a`, so `a = e` if `s ^ p` is not `1` modulo the prime
`q`. This holds for all elements that obey the rules. -/
theorem collapse {G : Type*} [Group G] {a b : G} (hq : q.Prime) (ha : a ^ q = 1) (hb : b ^ p = 1)
    (h : b * a * b⁻¹ = a ^ s) : a ^ s ^ p = a ∧ ((s : ZMod q) ^ p ≠ 1 → a = 1) := by
  have h1 : a ^ s ^ p = a := by rw [← conj_times h p, hb]; simp
  refine ⟨h1, fun hs => ?_⟩
  by_contra hne
  have := Fact.mk hq
  have h2 : a ^ s ^ p = a ^ 1 := by rw [h1, pow_one]
  rw [pow_inj_mod, orderOf_eq_prime ha hne] at h2
  have h3 := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr h2
  exact hs (by exact_mod_cast h3)

/-- Then only the `p` powers of `b` are left. -/
theorem card_collapse [NeZero p] (hq : q.Prime) (hs : (s : ZMod q) ^ p ≠ 1) :
    A q p s = 1 ∧ Nat.card (Largest q p s) = p := by
  have hA : A q p s = 1 := (collapse hq A_pow B_pow AB_rule).2 hs
  refine ⟨hA, ?_⟩
  obtain ⟨f, -, fb, -⟩ := largest (q := q) (p := p) (s := s)
    (1 : Multiplicative (ZMod p)) (Multiplicative.ofAdd 1) (one_pow _)
    (by rw [← ofAdd_nsmul]; simp) (by simp)
  have bij : Function.Bijective (fun j : Fin p => B q p s ^ (j : ℕ)) := by
    constructor
    · intro j j' h
      have h1 := congrArg f h
      simp only [map_pow, fb, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
        EmbeddingLike.apply_eq_iff_eq] at h1
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
      rw [Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt j'.2] at this
      exact Fin.ext this
    · intro g
      obtain ⟨i, -, j, hj, h⟩ := sorted hq.pos (NeZero.pos p) A_pow B_pow AB_rule gen_AB g
      exact ⟨⟨j, hj⟩, by rw [h, hA, one_pow, one_mul]⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ bij)]
  simp

end Presented

/-- For `s = 2` and `s = 4` the group is the one of the maps `x ↦ c x + d` modulo `7`. -/
lemma iso_maps {s : ℕ} (hs : (s : ZMod 7) ^ 3 = 1)
    (hd : ∀ j j' : Fin 3, (s : ZMod 7) ^ (j : ℕ) = (s : ZMod 7) ^ (j' : ℕ) → j = j') :
    Nonempty (Largest 7 3 s ≃* Check02.aff 7 3) := by
  obtain ⟨f, fa, fb, -⟩ := largest (q := 7) (p := 3) (s := s) (shift 7 3) (times 7 3 s hs)
    shift_q (times_p _ hs) (model_rule s hs)
  have bij := no_collapse (q := 7) (p := 3) hs
  have : Finite (Check02.aff 7 3) := inferInstance
  have inj : Function.Injective f := by
    intro g g' h
    obtain ⟨⟨i, j⟩, rfl⟩ := bij.2 g
    obtain ⟨⟨i', j'⟩, rfl⟩ := bij.2 g'
    simp only [map_mul, map_pow, fa, fb] at h
    have val (i j : ℕ) (x : ZMod 7) : ((shift 7 3 ^ i * times 7 3 s hs ^ j : Check02.aff 7 3) :
        Equiv.Perm (ZMod 7)) x = (s : ZMod 7) ^ j * x + i := by
      rw [← times_pow s hs j x, ← shift_pow (q := 7) (p := 3)]; rfl
    have h1 (x : ZMod 7) := DFunLike.congr_fun (congrArg Subtype.val h) x
    simp only [val] at h1
    have h2 : ((i : ℕ) : ZMod 7) = (i' : ℕ) := by simpa using h1 0
    have h3 := h1 1
    rw [h2, mul_one, mul_one] at h3
    have hi := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
    rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i'.2] at hi
    rw [hd j j' (add_right_cancel h3), Fin.ext hi]
  exact ⟨MulEquiv.ofBijective f (inj.bijective_of_nat_card_le (by
    rw [card_no_collapse hs, Check02.certificate.2.1]))⟩

/-- `…/which-rules-collapse`: the largest group that `a` and `b` can generate under the rules
`a ^ 7 = e`, `b ^ 3 = e`, `b a b⁻¹ = a ^ s` has `21` elements for `s = 1, 2, 4` and `3` for
`s = 3, 6`. Every group generated by two elements that obey the rules is an image of `Largest 7 3 s`.
The rules give `a ^ (s ^ 3) = a`, and `a = e` unless `s ^ 3 = 1` modulo `7`. For `s = 1, 2, 4` the
`21` products are different; for `s = 1` the group is cyclic, and for `s = 2, 4` it is the group of
the maps `x ↦ c x + d` modulo `7` with `c ^ 3 = 1`, which is not abelian. -/
theorem which_rules_collapse :
    (Nat.card (Largest 7 3 1) = 21 ∧ Nat.card (Largest 7 3 2) = 21 ∧
      Nat.card (Largest 7 3 3) = 3 ∧ Nat.card (Largest 7 3 4) = 21 ∧
      Nat.card (Largest 7 3 6) = 3) ∧
    (∀ s : ℕ, (A 7 3 s ^ 7 = 1 ∧ B 7 3 s ^ 3 = 1 ∧ B 7 3 s * A 7 3 s * (B 7 3 s)⁻¹ = A 7 3 s ^ s ∧
      closure {A 7 3 s, B 7 3 s} = ⊤) ∧
      ∀ (G : Type*) [Group G] (x y : G), x ^ 7 = 1 → y ^ 3 = 1 → y * x * y⁻¹ = x ^ s →
        (∃ f : Largest 7 3 s →* G, f (A 7 3 s) = x ∧ f (B 7 3 s) = y ∧
          (closure {x, y} = ⊤ → Function.Surjective f)) ∧
        x ^ s ^ 3 = x ∧ ((s : ZMod 7) ^ 3 ≠ 1 → x = 1)) ∧
    ((1 : ZMod 7) ^ 3 = 1 ∧ (2 : ZMod 7) ^ 3 = 1 ∧ (4 : ZMod 7) ^ 3 = 1 ∧
      (3 : ZMod 7) ^ 3 = 6 ∧ (6 : ZMod 7) ^ 3 = 6) ∧
    (∀ s : ℕ, s = 1 ∨ s = 2 ∨ s = 4 → Function.Bijective
      (fun x : Fin 7 × Fin 3 => A 7 3 s ^ (x.1 : ℕ) * B 7 3 s ^ (x.2 : ℕ))) ∧
    IsCyclic (Largest 7 3 1) ∧ Nonempty (Largest 7 3 2 ≃* Check02.aff 7 3) ∧
    Nonempty (Largest 7 3 4 ≃* Check02.aff 7 3) ∧ ∃ f g : Check02.aff 7 3, f * g ≠ g * f := by
  have h7 : Nat.Prime 7 := by norm_num
  have c1 : Nat.card (Largest 7 3 1) = 21 := card_no_collapse (by decide)
  refine ⟨⟨c1, card_no_collapse (by decide), (card_collapse h7 (by decide)).2,
    card_no_collapse (by decide), (card_collapse h7 (by decide)).2⟩,
    fun s => ⟨⟨A_pow, B_pow, AB_rule, gen_AB⟩, fun G _ x y hx hy h =>
      ⟨largest x y hx hy h, collapse h7 hx hy h⟩⟩, by decide, ?_, ?_,
    iso_maps (by decide) (by decide), iso_maps (by decide) (by decide),
    Check02.not_comm_aff 7 3 2 (by decide) (by decide)⟩
  · rintro s (rfl | rfl | rfl) <;> exact no_collapse (by decide)
  · have bij := no_collapse (q := 7) (p := 3) (s := 1) (by decide)
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have oa : orderOf (A 7 3 1) = 7 := orderOf_eq_prime A_pow fun h => by
      have := @bij.1 (1, 0) (0, 0) (by simp [h])
      simp at this
    have ob : orderOf (B 7 3 1) = 3 := orderOf_eq_prime B_pow fun h => by
      have := @bij.1 (0, 1) (0, 0) (by simp [h])
      simp at this
    have hc : Commute (A 7 3 1) (B 7 3 1) := by
      have h := mul_inv_eq_iff_eq_mul.mp (AB_rule (q := 7) (p := 3) (s := 1))
      rw [pow_one] at h
      exact h.symm
    have : Finite (Largest 7 3 1) := Nat.finite_of_card_ne_zero (by omega)
    exact isCyclic_of_orderOf_eq_card (A 7 3 1 * B 7 3 1)
      (by rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oa, ob]; norm_num), oa, ob, c1])

end Arche.Drills.Items.HowManyGroups
