import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# Words in a set, the generated subgroup, and generators of cyclic groups
-/

namespace Arche.Lessons.GroupProofs.Foundations.WordsAndGenerators

open Subgroup

section Words

variable {G : Type*} [Group G]

/-- The value of a letter `(x, ε)` in `S`; `true` stands for the sign `1`, `false` for `-1`. -/
def letter {S : Set G} (p : S × Bool) : G := if p.2 then (p.1 : G) else (p.1 : G)⁻¹

/-- The value of a word in `S`. -/
def value {S : Set G} (l : List (S × Bool)) : G := (l.map letter).prod

/-- `W(S)`: the set of values of words in `S`. -/
def W (S : Set G) : Set G := {w | ∃ l : List (S × Bool), w = value l}

/-- `⟨S⟩`: the intersection of all subgroups that contain `S`, as a set. -/
def gen (S : Set G) : Set G := ⋂ H ∈ {H : Subgroup G | S ⊆ H}, (H : Set G)

theorem mem_gen {S : Set G} {x : G} : x ∈ gen S ↔ ∀ H : Subgroup G, S ⊆ H → x ∈ H := by
  simp [gen]

theorem value_append {S : Set G} (u v : List (S × Bool)) :
    value (u ++ v) = value u * value v := by
  simp [value]

/-- Change every sign and reverse the order. -/
theorem value_inv {S : Set G} (l : List (S × Bool)) :
    (value l)⁻¹ = value (l.reverse.map fun p => (p.1, !p.2)) := by
  have h : ∀ p : S × Bool, letter (p.1, !p.2) = (letter p)⁻¹ := by
    rintro ⟨x, ε⟩; cases ε <;> simp [letter]
  unfold value
  rw [List.prod_inv_reverse, List.map_map, List.map_map, List.map_reverse]
  congr 2
  exact List.map_congr_left fun p _ => (h p).symm

/-- Step 1: the values of words form a subgroup. -/
def wordSubgroup (S : Set G) : Subgroup G where
  carrier := W S
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u ++ v, (value_append u v).symm⟩
  inv_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨_, value_inv u⟩

theorem subset_W (S : Set G) : S ⊆ W S := fun x hx =>
  ⟨[(⟨x, hx⟩, true)], by simp [value, letter]⟩

/-- Step 2: a subgroup that contains `S` contains every word, by induction on the length. -/
theorem value_mem {S : Set G} (H : Subgroup G) (hS : S ⊆ H) (l : List (S × Bool)) :
    value l ∈ H := by
  induction l using List.reverseRecOn with
  | nil => exact H.one_mem
  | append_singleton l p ih =>
    rw [value_append]
    refine H.mul_mem ih ?_
    obtain ⟨⟨x, hx⟩, ε⟩ := p
    cases ε
    · simpa [value, letter] using hS hx
    · simpa [value, letter] using hS hx

/-- Step 3: the intersection is the set of values of words. -/
theorem gen_eq_W (S : Set G) : gen S = W S := by
  apply Set.Subset.antisymm
  · intro x hx
    exact mem_gen.mp hx (wordSubgroup S) (subset_W S)
  · rintro _ ⟨l, rfl⟩
    exact mem_gen.mpr fun H hH => value_mem H hH l

/-- Step 4: the power `x ^ k` is the value of a word of `|k|` letters of one sign. -/
theorem zpow_word {S : Set G} (x : S) (k : ℤ) :
    (x : G) ^ k = value (List.replicate k.natAbs (x, decide (0 ≤ k))) := by
  rcases le_total 0 k with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [value, letter]
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [value]
    · have : ¬ (0 : ℤ) ≤ -(n : ℤ) := by omega
      simp [value, letter, hn.ne']

/-- A product of integer powers of elements of `S`. -/
def powerProduct {S : Set G} (l : List (S × ℤ)) : G := (l.map fun p => (p.1 : G) ^ p.2).prod

theorem W_eq_powerProducts (S : Set G) : W S = {w | ∃ l : List (S × ℤ), w = powerProduct l} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨l, rfl⟩
    refine ⟨l.map fun p => (p.1, if p.2 then 1 else -1), ?_⟩
    unfold value powerProduct
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    obtain ⟨x, ε⟩ := p
    cases ε <;> simp [letter]
  · rintro _ ⟨l, rfl⟩
    refine ⟨l.flatMap fun p => List.replicate p.2.natAbs (p.1, decide (0 ≤ p.2)), ?_⟩
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.flatMap_cons, value_append, ← ih, ← zpow_word]
      simp [powerProduct]

/-- Step 5: a word in `{a}` is a power of `a`, by adding exponents. -/
theorem value_singleton (a : G) (l : List (({a} : Set G) × Bool)) : ∃ k : ℤ, value l = a ^ k := by
  induction l with
  | nil => exact ⟨0, by simp [value]⟩
  | cons p l ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨⟨x, hx⟩, ε⟩ := p
    have hxa : x = a := hx
    have hc : value ((⟨x, hx⟩, ε) :: l) = letter (S := {a}) (⟨x, hx⟩, ε) * value l := by
      simp [value]
    rw [hc, hk]
    cases ε
    · exact ⟨-1 + k, by rw [zpow_add]; simp [letter, hxa]⟩
    · exact ⟨1 + k, by rw [zpow_add]; simp [letter, hxa]⟩

/-- `grp.foundations.generated-subgroup.proof-words-form-the-smallest-subgroup`. Parts 1 to 4;
`gen S` is the intersection of all subgroups containing `S`, and the last clause says that it is
the subgroup that Mathlib writes `Subgroup.closure S`. -/
theorem generated_subgroup (S : Set G) :
    ((∃ H : Subgroup G, S ⊆ H) ∧
      ∃ I : Subgroup G, (I : Set G) = gen S ∧ S ⊆ I ∧ ∀ H : Subgroup G, S ⊆ H → I ≤ H) ∧
    gen S = W S ∧
    gen S = {w | ∃ l : List (S × ℤ), w = powerProduct l} ∧
    (gen (∅ : Set G) = {1} ∧ ∀ a : G, gen ({a} : Set G) = {w | ∃ k : ℤ, w = a ^ k}) ∧
    gen S = (Subgroup.closure S : Set G) := by
  have part1 : ((wordSubgroup S : Subgroup G) : Set G) = gen S := (gen_eq_W S).symm
  have least : ∀ H : Subgroup G, S ⊆ H → wordSubgroup S ≤ H := by
    rintro H hH _ ⟨l, rfl⟩
    exact value_mem H hH l
  refine ⟨⟨⟨⊤, fun _ _ => Subgroup.mem_top _⟩, wordSubgroup S, part1, subset_W S, least⟩,
    gen_eq_W S, (gen_eq_W S).trans (W_eq_powerProducts S), ⟨?_, fun a => ?_⟩, ?_⟩
  · rw [gen_eq_W]
    apply Set.Subset.antisymm
    · rintro _ ⟨l, rfl⟩
      cases l with
      | nil => rfl
      | cons p l => exact p.1.2.elim
    · rintro _ rfl
      exact ⟨[], rfl⟩
  · rw [gen_eq_W]
    apply Set.Subset.antisymm
    · rintro _ ⟨l, rfl⟩
      exact value_singleton a l
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, zpow_word (S := {a}) ⟨a, rfl⟩ k⟩
  · rw [← part1]
    exact congrArg _ (le_antisymm (least _ Subgroup.subset_closure)
      ((Subgroup.closure_le _).mpr (subset_W S)))

end Words

/-- In a finite group an element generates exactly when its order is the order of the group. -/
theorem generates_iff_orderOf {G : Type*} [Group G] [Finite G] (x : G) :
    zpowers x = ⊤ ↔ orderOf x = Nat.card G := by
  rw [← Nat.card_zpowers]
  exact ⟨fun h => by rw [h, Subgroup.card_top], fun h => Subgroup.eq_top_of_card_eq _ h⟩

/-- `grp.foundations.generator-test.proof-a-proper-divisor-divides-a-maximal-one`. If the order
`k` is not `m`, a prime `q` dividing `m / k` makes `m / q` a multiple of `k`. The second part is
the case `m = |G|`. -/
theorem generator_test {G : Type*} [Group G] (g : G) :
    (∀ m : ℕ, 1 ≤ m → g ^ m = 1 →
      (orderOf g = m ↔ ∀ q : ℕ, q.Prime → q ∣ m → g ^ (m / q) ≠ 1)) ∧
    (Finite G → (zpowers g = ⊤ ↔
      ∀ q : ℕ, q.Prime → q ∣ Nat.card G → g ^ (Nat.card G / q) ≠ 1)) := by
  have main : ∀ m : ℕ, 1 ≤ m → g ^ m = 1 →
      (orderOf g = m ↔ ∀ q : ℕ, q.Prime → q ∣ m → g ^ (m / q) ≠ 1) := by
    intro m hm hgm
    constructor
    · intro hk q hq hqm h1
      have hpos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hqm) hq.pos
      have hlt : m / q < m := Nat.div_lt_self hm hq.one_lt
      have := orderOf_le_of_pow_eq_one hpos h1
      omega
    · intro hcond
      by_contra hne
      obtain ⟨c, hc⟩ : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hgm
      have hc1 : c ≠ 1 := by rintro rfl; exact hne (by rw [hc, mul_one])
      obtain ⟨q, hq, r, hr⟩ := Nat.exists_prime_and_dvd hc1
      have hm' : m = orderOf g * r * q := by rw [hc, hr]; ring
      have hdiv : m / q = orderOf g * r := by rw [hm']; exact Nat.mul_div_cancel _ hq.pos
      exact hcond q hq ⟨orderOf g * r, by rw [hm']; ring⟩
        (by rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow])
  refine ⟨main, fun hfin => ?_⟩
  rw [generates_iff_orderOf]
  exact main _ Nat.card_pos pow_card_eq_one'

/-- The claim of `grp.foundations.generators-of-cyclic`. A generator is an `x` with
`zpowers x = ⊤`; a one-element generating set is a `T` with one element and `closure T = ⊤`. -/
def GeneratorsClaim.{u} : Prop :=
  ∀ (G : Type u) [Group G] (g : G), zpowers g = ⊤ →
    (∀ n : ℕ, 1 ≤ n → orderOf g = n →
      Nat.card G = n ∧
      (∀ k : ℤ, zpowers (g ^ k) = ⊤ ↔ Int.gcd k n = 1) ∧
      {x : G | zpowers x = ⊤} = {x | ∃ k : ℕ, k ≤ n - 1 ∧ Nat.gcd k n = 1 ∧ x = g ^ k} ∧
      (∀ i j : ℕ, i ≤ n - 1 → j ≤ n - 1 → g ^ i = g ^ j → i = j) ∧
      {x : G | zpowers x = ⊤}.ncard = Nat.totient n ∧
      {T : Set G | T.ncard = 1 ∧ closure T = ⊤} =
        {T | ∃ k : ℕ, k ≤ n - 1 ∧ Nat.gcd k n = 1 ∧ T = {g ^ k}} ∧
      {T : Set G | T.ncard = 1 ∧ closure T = ⊤}.ncard = Nat.totient n) ∧
    (orderOf g = 0 →
      (∀ k : ℤ, zpowers (g ^ k) = ⊤ ↔ k = 1 ∨ k = -1) ∧
      {x : G | zpowers x = ⊤} = {g, g⁻¹} ∧ g ≠ g⁻¹ ∧
      {x : G | zpowers x = ⊤}.ncard = 2 ∧
      {T : Set G | T.ncard = 1 ∧ closure T = ⊤} = {{g}, {g⁻¹}} ∧
      {T : Set G | T.ncard = 1 ∧ closure T = ⊤}.ncard = 2)

section Generators

variable {G : Type*} [Group G]

/-- One-element generating sets are the singletons of generators. -/
theorem singleton_sets : {T : Set G | T.ncard = 1 ∧ closure T = ⊤} =
    (fun x : G => ({x} : Set G)) '' {x | zpowers x = ⊤} := by
  ext T
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
    exact ⟨x, by rw [Set.mem_ofPred_eq, zpowers_eq_closure]; exact h2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Set.ncard_singleton x, by rw [← zpowers_eq_closure]; exact hx⟩

theorem singleton_sets_ncard : {T : Set G | T.ncard = 1 ∧ closure T = ⊤}.ncard =
    {x : G | zpowers x = ⊤}.ncard := by
  rw [singleton_sets, Set.ncard_image_of_injective _ Set.singleton_injective]

/-- The listing and the count, common to both proofs: every element is `g ^ k` for exactly one
`k` in `0, …, n - 1`, so the generators are counted by the exponents coprime to `n`. -/
theorem finite_listing (g : G) (hg : zpowers g = ⊤) (n : ℕ) (hn : 1 ≤ n) (ho : orderOf g = n)
    (hcrit : ∀ k : ℤ, zpowers (g ^ k) = ⊤ ↔ Int.gcd k n = 1) :
    {x : G | zpowers x = ⊤} = {x | ∃ k : ℕ, k ≤ n - 1 ∧ Nat.gcd k n = 1 ∧ x = g ^ k} ∧
      (∀ i j : ℕ, i ≤ n - 1 → j ≤ n - 1 → g ^ i = g ^ j → i = j) ∧
      {x : G | zpowers x = ⊤}.ncard = Nat.totient n ∧
      {T : Set G | T.ncard = 1 ∧ closure T = ⊤} =
        {T | ∃ k : ℕ, k ≤ n - 1 ∧ Nat.gcd k n = 1 ∧ T = {g ^ k}} ∧
      {T : Set G | T.ncard = 1 ∧ closure T = ⊤}.ncard = Nat.totient n := by
  classical
  have hcritN : ∀ k : ℕ, zpowers (g ^ k) = ⊤ ↔ Nat.gcd k n = 1 := by
    intro k
    have := hcrit k
    rwa [zpow_natCast, Int.gcd_natCast_natCast] at this
  have hinj : ∀ i j : ℕ, i ≤ n - 1 → j ≤ n - 1 → g ^ i = g ^ j → i = j := by
    intro i j hi hj h
    exact pow_injOn_Iio_orderOf (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h
  have hlist : {x : G | zpowers x = ⊤} =
      {x | ∃ k : ℕ, k ≤ n - 1 ∧ Nat.gcd k n = 1 ∧ x = g ^ k} := by
    ext x
    constructor
    · intro hx
      have hxg : x ∈ zpowers g := hg ▸ mem_top x
      have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (by omega)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp
        (hfin.mem_zpowers_iff_mem_range_orderOf.mp hxg)
      exact ⟨k, by have := Finset.mem_range.mp hk; omega, (hcritN k).mp hx, rfl⟩
    · rintro ⟨k, -, hk, rfl⟩
      exact (hcritN k).mpr hk
  have hcount : {x : G | zpowers x = ⊤}.ncard = Nat.totient n := by
    have himg : {x : G | zpowers x = ⊤} =
        (fun k : ℕ => g ^ k) '' (((Finset.range n).filter fun k => n.Coprime k : Finset ℕ)) := by
      rw [hlist]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_range]
      constructor
      · rintro ⟨k, h1, h2, rfl⟩
        exact ⟨k, ⟨by omega, Nat.Coprime.symm h2⟩, rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
        exact ⟨k, by omega, Nat.Coprime.symm h2, rfl⟩
    rw [himg, Set.InjOn.ncard_image, Set.ncard_coe_finset, Nat.totient]
    intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    exact hinj i j (by omega) (by omega) h
  refine ⟨hlist, hinj, hcount, ?_, singleton_sets_ncard.trans hcount⟩
  rw [singleton_sets, hlist]
  ext T
  constructor
  · rintro ⟨_, ⟨k, h1, h2, rfl⟩, rfl⟩
    exact ⟨k, h1, h2, rfl⟩
  · rintro ⟨k, h1, h2, rfl⟩
    exact ⟨g ^ k, ⟨k, h1, h2, rfl⟩, rfl⟩

/-- The listing in the infinite case, common to both proofs. -/
theorem infinite_listing (g : G) (hg : zpowers g = ⊤) (hne : g ≠ g⁻¹)
    (hcrit : ∀ k : ℤ, zpowers (g ^ k) = ⊤ ↔ k = 1 ∨ k = -1) :
    {x : G | zpowers x = ⊤} = {g, g⁻¹} ∧ g ≠ g⁻¹ ∧
      {x : G | zpowers x = ⊤}.ncard = 2 ∧
      {T : Set G | T.ncard = 1 ∧ closure T = ⊤} = {{g}, {g⁻¹}} ∧
      {T : Set G | T.ncard = 1 ∧ closure T = ⊤}.ncard = 2 := by
  have hlist : {x : G | zpowers x = ⊤} = {g, g⁻¹} := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg ▸ mem_top x : x ∈ zpowers g)
      rcases (hcrit k).mp hx with rfl | rfl
      · left; exact zpow_one g
      · right; exact zpow_neg_one g
    · rintro (rfl | rfl)
      · exact hg
      · have := (hcrit (-1)).mpr (Or.inr rfl)
        rwa [zpow_neg_one] at this
  have hcount : {x : G | zpowers x = ⊤}.ncard = 2 := by rw [hlist, Set.ncard_pair hne]
  refine ⟨hlist, hne, hcount, ?_, singleton_sets_ncard.trans hcount⟩
  rw [singleton_sets, hlist, Set.image_pair]

end Generators

/-- `grp.foundations.generators-of-cyclic.proof-order-of-power` (Proof A). In the finite case the
generators are the elements of order `n`, and `g ^ k` has order `n / gcd(n, k)`. In the infinite
case `g ∈ ⟨g ^ k⟩` forces `k = ±1`, and `g⁻¹` generates the same subgroup as `g`. -/
theorem generators_by_order.{u} : GeneratorsClaim.{u} := by
  intro G _ g hg
  constructor
  · intro n hn ho
    have hcard : Nat.card G = n := by rw [← ho, ← Nat.card_zpowers, hg, Subgroup.card_top]
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have hcrit : ∀ k : ℤ, zpowers (g ^ k) = ⊤ ↔ Int.gcd k n = 1 := by
      intro k
      have hpow : orderOf (g ^ k) = n / Nat.gcd n k.natAbs := by
        have h1 : orderOf (g ^ k) = orderOf (g ^ k.natAbs) := by
          rcases Int.natAbs_eq k with h | h
          · conv_lhs => rw [h, zpow_natCast]
          · conv_lhs => rw [h, zpow_neg, zpow_natCast, orderOf_inv]
        rw [h1, orderOf_pow, ho]
      rw [generates_iff_orderOf, hcard, hpow, Nat.div_eq_self, Int.gcd_comm]
      constructor
      · rintro (h | h)
        · omega
        · exact h
      · exact Or.inr
    exact ⟨hcard, hcrit, finite_listing g hg n hn ho hcrit⟩
  · intro ho
    have hinf : ¬ IsOfFinOrder g := orderOf_eq_zero_iff.mp ho
    have hne : g ≠ g⁻¹ := by
      intro h
      refine hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, ?_⟩)
      calc g ^ 2 = g * g := pow_two g
        _ = g * g⁻¹ := congrArg (g * ·) h
        _ = 1 := mul_inv_cancel g
    have hcrit : ∀ k : ℤ, zpowers (g ^ k) = ⊤ ↔ k = 1 ∨ k = -1 := by
      intro k
      constructor
      · intro h
        obtain ⟨u, hu⟩ := mem_zpowers_iff.mp (h ▸ mem_top g : g ∈ zpowers (g ^ k))
        have h1 : g ^ (k * u) = g ^ (1 : ℤ) := by rw [zpow_mul, hu, zpow_one]
        have h2 : k * u = 1 := (injective_zpow_iff_not_isOfFinOrder.mpr hinf) h1
        exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one u h2)
      · rintro (rfl | rfl)
        · rwa [zpow_one]
        · rwa [zpow_neg_one, zpowers_inv]
    exact ⟨hcrit, infinite_listing g hg hne hcrit⟩

/-- The criterion `(∗)` of Proof B: `g ^ k` generates exactly when `g = g ^ (k u)` for some `u`. -/
theorem generates_iff_recovers {G : Type*} [Group G] (g : G) (hg : zpowers g = ⊤) (k : ℤ) :
    zpowers (g ^ k) = ⊤ ↔ ∃ u : ℤ, g ^ (1 : ℤ) = g ^ (k * u) := by
  have h1 : zpowers (g ^ k) = ⊤ ↔ g ∈ zpowers (g ^ k) := by
    constructor
    · intro h; rw [h]; exact mem_top g
    · intro h
      exact top_le_iff.mp (hg ▸ zpowers_le.mpr h)
  rw [h1, mem_zpowers_iff]
  refine exists_congr fun u => ?_
  rw [zpow_one, zpow_mul]
  exact eq_comm

/-- `grp.foundations.generators-of-cyclic.proof-bezout-recovers-g` (Proof B). By `(∗)` the
question is the congruence `k u ≡ 1 (mod n)`, settled by Bézout, or the equation `k u = 1`. -/
theorem generators_by_bezout.{u} : GeneratorsClaim.{u} := by
  intro G _ g hg
  constructor
  · intro n hn ho
    have hcard : Nat.card G = n := by rw [← ho, ← Nat.card_zpowers, hg, Subgroup.card_top]
    have hcrit : ∀ k : ℤ, zpowers (g ^ k) = ⊤ ↔ Int.gcd k n = 1 := by
      intro k
      rw [generates_iff_recovers g hg k]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨v, hv⟩ : (n : ℤ) ∣ k * u - 1 := by
          rw [← ho]; exact (zpow_eq_zpow_iff_modEq.mp hu).dvd
        -- a common divisor of `k` and `n` divides `k u - n v = 1`
        have hd : (Int.gcd k n : ℤ) ∣ 1 := by
          have h1 : (Int.gcd k n : ℤ) ∣ k * u := (Int.gcd_dvd_left ..).mul_right u
          have h2 : (Int.gcd k n : ℤ) ∣ n * v := (Int.gcd_dvd_right ..).mul_right v
          have h3 := dvd_sub h1 h2
          rwa [← hv, sub_sub_cancel] at h3
        exact Nat.dvd_one.mp (by exact_mod_cast hd)
      · intro h
        have hb := Int.gcd_eq_gcd_ab k n
        rw [h] at hb
        refine ⟨Int.gcdA k n, zpow_eq_zpow_iff_modEq.mpr ?_⟩
        rw [ho]
        refine Int.modEq_iff_dvd.mpr ⟨-Int.gcdB k n, ?_⟩
        push_cast at hb
        linear_combination -hb
    exact ⟨hcard, hcrit, finite_listing g hg n hn ho hcrit⟩
  · intro ho
    have hinj : Function.Injective fun k : ℤ => g ^ k :=
      injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp ho)
    have hcrit : ∀ k : ℤ, zpowers (g ^ k) = ⊤ ↔ k = 1 ∨ k = -1 := by
      intro k
      rw [generates_iff_recovers g hg k]
      constructor
      · rintro ⟨u, hu⟩
        have h : (1 : ℤ) = k * u := hinj hu
        exact Int.eq_one_or_neg_one_of_mul_eq_one h.symm
      · rintro (rfl | rfl)
        · exact ⟨1, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
    have hne : g ≠ g⁻¹ := by
      intro h
      have h' : g ^ (1 : ℤ) = g ^ (-1 : ℤ) := by rw [zpow_one, zpow_neg_one]; exact h
      have := hinj h'
      omega
    exact ⟨hcrit, infinite_listing g hg hne hcrit⟩

/-- A non-trivial subgroup of an infinite cyclic group `⟨g⟩` is `⟨g ^ m⟩` with `m ≥ 1`, and
`g ^ m` has infinite order. -/
theorem subgroup_of_infinite_cyclic {G : Type*} [Group G] (g : G) (hg : zpowers g = ⊤)
    (ho : orderOf g = 0) (H : Subgroup G) (hH : H ≠ ⊥) :
    ∃ m : ℕ, 1 ≤ m ∧ H = zpowers (g ^ m) ∧ orderOf (g ^ m) = 0 := by
  have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hg⟩
  obtain ⟨h, hh⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp inferInstance
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg ▸ mem_top h : h ∈ zpowers g)
  have hk : k ≠ 0 := by
    rintro rfl
    exact hH (by rw [← hh, zpow_zero, zpowers_one_eq_bot])
  refine ⟨k.natAbs, Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk), ?_, ?_⟩
  · rw [← hh]
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h, zpow_natCast]
    · conv_lhs => rw [h, zpow_neg, zpow_natCast, zpowers_inv]
  · refine orderOf_eq_zero_iff'.mpr fun j hj h1 => ?_
    rw [← pow_mul] at h1
    exact orderOf_eq_zero_iff'.mp ho _
      (Nat.mul_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk)) hj) h1

/-- `grp.foundations.infinite-cyclic-by-subgroups.proof-look-at-one-cyclic-subgroup`. If `G` is
cyclic, its non-trivial subgroups are infinite cyclic, and infinite cyclic groups are isomorphic.
Conversely, an isomorphism from `⟨x⟩`, `x ≠ 1`, carries the generator `x` to a generator. -/
theorem infinite_cyclic_iff {G : Type*} [Group G] [Infinite G] :
    (∃ g : G, zpowers g = ⊤) ↔ ∀ H : Subgroup G, H ≠ ⊥ → Nonempty (G ≃* H) := by
  constructor
  · rintro ⟨g, hg⟩ H hH
    have hG : Nat.card G = 0 := Nat.card_eq_zero_of_infinite
    have ho : orderOf g = 0 := by rw [← Nat.card_zpowers, hg, Subgroup.card_top, hG]
    have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hg⟩
    obtain ⟨m, -, rfl, hm⟩ := subgroup_of_infinite_cyclic g hg ho H hH
    exact ⟨mulEquivOfCyclicCardEq (by rw [hG, Nat.card_zpowers, hm])⟩
  · intro hall
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    obtain ⟨e⟩ := hall (zpowers x) (fun h => hx (zpowers_eq_bot.mp h))
    let f : zpowers x ≃* G := e.symm
    refine ⟨f ⟨x, mem_zpowers x⟩, eq_top_iff.mpr fun y _ => ?_⟩
    obtain ⟨⟨z, hz⟩, rfl⟩ := f.surjective y
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hz
    refine mem_zpowers_iff.mpr ⟨k, ?_⟩
    rw [← map_zpow]
    rfl

end Arche.Lessons.GroupProofs.Foundations.WordsAndGenerators
