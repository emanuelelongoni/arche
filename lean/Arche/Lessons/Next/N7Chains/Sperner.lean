import Arche.Lessons.Matchings.Sperner

namespace Arche.Lessons.Next.N7Chains.Sperner
open Finset Arche.Lessons.Matchings.Sperner
open scoped Classical Nat
variable {n : ℕ}

/-! ### Families of the largest size -/

/-- The full chain that adds the elements in the order `p 0, p 1, …` passes through `s`: the first
`|s|` elements are those of `s`. -/
def Through (p : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Prop := Hit (first n s.card) s p

lemma le_n (s : Finset (Fin n)) : s.card ≤ n := by simpa using card_le_univ s

lemma through_card (s : Finset (Fin n)) :
    (univ.filter fun p => Through p s).card = s.card ! * (n - s.card)! := by
  have r := first_card (le_n s)
  have c := count (first n s.card) s r
  rw [r] at c
  exact c

-- Of two sets on one full chain the smaller one lies in the larger one.
lemma nested {p : Equiv.Perm (Fin n)} {s t : Finset (Fin n)} (hs : Through p s) (ht : Through p t)
    (le : s.card ≤ t.card) : s ⊆ t := by
  intro x hx
  obtain ⟨y, rfl⟩ := p.surjective x
  exact (ht y).mp (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ((hs y).mpr hx)).2.trans_le le⟩)

lemma one_member {F : Family n} (h : Anti F) {p : Equiv.Perm (Fin n)} {s t : Finset (Fin n)}
    (hs : s ∈ F) (ht : t ∈ F) (ps : Through p s) (pt : Through p t) : s = t :=
  (le_total s.card t.card).elim (fun l => h s hs t ht (nested ps pt l))
    fun l => (h t ht s hs (nested pt ps l)).symm

-- The largest binomial coefficients are the middle one or the two middle ones.
lemma largest {k : ℕ} (hk : k ≤ n) (eq : n.choose k = n.choose (n / 2)) :
    k = n / 2 ∨ k = n - n / 2 := by
  have low : ∀ j, j < n / 2 → n.choose j < n.choose (n / 2) := by
    intro j hj
    refine lt_of_lt_of_le ?_ (middle (j + 1) n)
    have pos : 0 < n.choose j := Nat.choose_pos (by omega)
    refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le (j + 1))
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) pos
  by_contra! no
  rcases lt_or_ge k (n / 2) with h | h
  · exact (low k h).ne eq
  · exact (low (n - k) (by omega)).ne ((Nat.choose_symm hk).trans eq)

/-- Step 1: the sizes are the middle ones, and every full chain contains a member. -/
lemma step1 (F : Family n) (h : Anti F) (size : F.card = n.choose (n / 2)) :
    (∀ s ∈ F, s.card = n / 2 ∨ s.card = n - n / 2) ∧
    ∀ p : Equiv.Perm (Fin n), ∃ s ∈ F, Through p s := by
  -- the least value of a term, and the number of terms
  let w := (n / 2)! * (n - n / 2)!
  have whole : F.card * w = n ! := by
    rw [size, ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self n 2)
  have term : ∀ s ∈ F, w ≤ s.card ! * (n - s.card)! := by
    intro s _
    refine le_of_mul_le_mul_left ?_ (Nat.choose_pos (Nat.div_le_self n 2) : 0 < n.choose (n / 2))
    calc n.choose (n / 2) * w = n.choose s.card * (s.card ! * (n - s.card)!) := by
          rw [← size, whole, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial (le_n s)]
      _ ≤ _ := Nat.mul_le_mul_right _ (middle _ _)
  have upper := chains F h
  have const : ∑ _s ∈ F, w = n ! := by rw [sum_const, smul_eq_mul, whole]
  -- so the sum is as large as possible, and all terms have the least value
  have sum : ∑ s ∈ F, s.card ! * (n - s.card)! = n ! :=
    le_antisymm upper (const ▸ sum_le_sum term)
  have equal := (sum_eq_sum_iff_of_le term).mp (const.trans sum.symm)
  constructor
  · intro s hs
    refine largest (le_n s) ?_
    have pos : 0 < w := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right pos ?_
    rw [← size, whole, equal s hs, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial (le_n s)]
  · -- the full chains with a member are counted without repetition
    have num : (F.biUnion fun s => univ.filter fun p => Through p s).card = n ! := by
      rw [card_biUnion, ← sum]
      · exact sum_congr rfl fun s _ => through_card s
      · intro s hs t ht ne
        refine disjoint_left.mpr fun p a b => ne ?_
        exact one_member h hs ht (mem_filter.mp a).2 (mem_filter.mp b).2
    have all := eq_univ_of_card _ (num.trans (by rw [Fintype.card_perm, Fintype.card_fin]))
    intro p
    obtain ⟨s, hs, i⟩ := mem_biUnion.mp (all ▸ mem_univ p)
    exact ⟨s, hs, (mem_filter.mp i).2⟩

-- A family with the right number of members, all of the size `k`, is a whole level.
lemma level {F : Family n} {k : ℕ} (all : ∀ s ∈ F, s.card = k) (num : F.card = n.choose k) :
    F = powersetCard k univ :=
  eq_of_subset_of_card_le (fun s hs => mem_powersetCard.mpr ⟨subset_univ _, all s hs⟩)
    (by simp [num])

/-- Replacing one element at a time leads from a member with `m` elements to a set with `m`
elements that is not a member. At some place one leaves the family. -/
lemma leave (F : Family n) (m : ℕ) : ∀ (d : ℕ) (S S' : Finset (Fin n)), (S' \ S).card = d →
    S ∈ F → S' ∉ F → S.card = m → S'.card = m →
    ∃ A ∈ F, ∃ B ∉ F, A.card = m ∧ B.card = m ∧ (A ∪ B).card = m + 1 := by
  intro d
  induction d with
  | zero =>
    intro S S' d hS hS' a b
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp d)
    exact (hS' (eq_of_subset_of_card_le sub (by omega) ▸ hS)).elim
  | succ d ih =>
    intro S S' e hS hS' a b
    have e' : (S \ S').card = d + 1 := by
      have := card_sdiff_add_card_inter S S'
      have := card_sdiff_add_card_inter S' S
      rw [inter_comm] at this
      omega
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (S' \ S).card)
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (S \ S').card)
    obtain ⟨y1, y2⟩ := mem_sdiff.mp hy
    obtain ⟨x1, x2⟩ := mem_sdiff.mp hx
    let R := insert y (S.erase x)
    have r : R.card = m := by
      rw [card_insert_of_notMem fun i => y2 (mem_of_mem_erase i), card_erase_of_mem x1]
      have := card_pos.mpr ⟨x, x1⟩
      omega
    by_cases hR : R ∈ F
    · refine ih R S' ?_ hR hS' r b
      have : S' \ R = (S' \ S).erase y := by
        ext z
        simp only [R, mem_sdiff, mem_insert, mem_erase, not_or, not_and]
        constructor
        · rintro ⟨i, ne, k⟩
          exact ⟨ne, i, k fun q => x2 (q ▸ i)⟩
        · rintro ⟨ne, i, k⟩
          exact ⟨i, ne, fun _ => k⟩
      rw [this, card_erase_of_mem hy, e, Nat.add_sub_cancel]
    · refine ⟨S, hS, R, hR, a, r, ?_⟩
      have : S ∪ R = insert y S := by
        ext z
        simp only [R, mem_union, mem_insert, mem_erase]
        tauto
      rw [this, card_insert_of_notMem y2, a]

-- There is a full chain through a set and the set with one more element.
lemma pass {S : Finset (Fin n)} {y : Fin n} (hy : y ∉ S) :
    ∃ p : Equiv.Perm (Fin n), Through p S ∧ Through p (insert y S) := by
  have pos : 0 < (univ.filter fun p => Through p S).card := by
    rw [through_card]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  obtain ⟨p, hp⟩ := card_pos.mp pos
  replace hp : ∀ x, x.val < S.card ↔ p x ∈ S := fun x => by
    simpa [first] using (mem_filter.mp hp).2 x
  have lt : S.card < n := by
    have := le_n (insert y S)
    rw [card_insert_of_notMem hy] at this
    omega
  let q : Fin n := ⟨S.card, lt⟩
  have hq : p q ∉ S := fun i => lt_irrefl _ ((hp q).mpr i)
  -- let `y` follow directly after the elements of `S`
  let g := p.trans (Equiv.swap (p q) y)
  have same : ∀ x, g x ∈ S ↔ p x ∈ S := by
    intro x
    change Equiv.swap (p q) y (p x) ∈ S ↔ _
    by_cases a : p x = p q
    · rw [a, Equiv.swap_apply_left]
      exact iff_of_false hy hq
    by_cases b : p x = y
    · rw [b, Equiv.swap_apply_right]
      exact iff_of_false hq hy
    rw [Equiv.swap_apply_of_ne_of_ne a b]
  have at_q : g q = y := Equiv.swap_apply_left _ _
  refine ⟨g, fun x => ?_, fun x => ?_⟩
  · simpa [first, same] using hp x
  · have : g x = y ↔ x = q := by rw [← at_q]; exact g.injective.eq_iff
    simp only [first, mem_filter, mem_univ, true_and, card_insert_of_notMem hy, mem_insert, same,
      this, ← hp x, Fin.ext_iff]
    change x.val < S.card + 1 ↔ x.val = S.card ∨ x.val < S.card
    omega

/-- comb.chains.sperner-equality.proof -/
theorem equality (n : ℕ) (F : Finset (Finset (Fin n))) (h : ∀ s ∈ F, ∀ t ∈ F, s ⊆ t → s = t)
    (size : F.card = n.choose (n / 2)) :
    (Even n → F = powersetCard (n / 2) univ) ∧
    (Odd n → F = powersetCard ((n - 1) / 2) univ ∨ F = powersetCard ((n + 1) / 2) univ) := by
  obtain ⟨sizes, meets⟩ := step1 F h size
  constructor
  · -- Step 2
    rintro ⟨m, rfl⟩
    exact level (fun s hs => by have := sizes s hs; omega) size
  · -- Step 3
    rintro ⟨m, rfl⟩
    rw [show (2 * m + 1) / 2 = m by omega] at sizes size
    rw [show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    replace sizes : ∀ s ∈ F, s.card = m ∨ s.card = m + 1 := fun s hs => by
      have := sizes s hs; omega
    have all_or_none : (∀ S : Finset (Fin (2 * m + 1)), S.card = m → S ∈ F) ∨
        ∀ S : Finset (Fin (2 * m + 1)), S.card = m → S ∉ F := by
      by_contra! no
      obtain ⟨⟨S', b, hS'⟩, S, a, hS⟩ := no
      obtain ⟨A, hA, B, hB, a, b, u⟩ := leave F m _ S S' rfl hS hS' a b
      have hT : A ∪ B ∉ F := fun i => by
        have := congrArg card (h A hA _ i subset_union_left)
        omega
      obtain ⟨y, hy, eq⟩ : ∃ y ∉ B, insert y B = A ∪ B := by
        obtain ⟨y, i, j⟩ := exists_mem_notMem_of_card_lt_card (by omega : B.card < (A ∪ B).card)
        refine ⟨y, j, eq_of_subset_of_card_le (insert_subset i subset_union_right) ?_⟩
        rw [card_insert_of_notMem j]
        omega
      obtain ⟨p, pB, pT⟩ := pass hy
      rw [eq] at pT
      obtain ⟨s, hs, ps⟩ := meets p
      rcases sizes s hs with c | c
      · exact hB (eq_of_subset_of_card_le (nested ps pB (by omega)) (by omega) ▸ hs)
      · exact hT (eq_of_subset_of_card_le (nested ps pT (by omega)) (by omega) ▸ hs)
    rcases all_or_none with all | none
    · refine Or.inl (level (fun s hs => (sizes s hs).resolve_right fun c => ?_) size)
      obtain ⟨t, sub, d⟩ := exists_subset_card_eq (by omega : m ≤ s.card)
      have := congrArg card (h t (all t d) s hs sub)
      omega
    · refine Or.inr (level (fun s hs => (sizes s hs).resolve_left fun c => none s c hs) ?_)
      rw [size]
      exact (Nat.choose_symm_half m).symm

/-! ### A family to which nothing can be added -/

abbrev stuck : Family 4 := {{0}, {1, 2, 3}}

-- With 1 (here 0) a set contains the first member, and without it the set lies in the second one.
lemma nothing (s : Finset (Fin 4)) : {0} ⊆ s ∨ s ⊆ {1, 2, 3} := by
  by_cases h : (0 : Fin 4) ∈ s
  · exact Or.inl (singleton_subset_iff.mpr h)
  · refine Or.inr fun x hx => ?_
    have others : ∀ x : Fin 4, x ≠ 0 → x ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
    exact others x fun e => h (e ▸ hx)

/-- comb.chains.false-cannot-add.witness. The elements `1, 2, 3, 4` are written `0, 1, 2, 3`. -/
theorem falseCannotAdd :
    -- the claim is false
    (¬ ∀ (n : ℕ) (F : Family n), 1 ≤ n → Anti F → (∀ s ∉ F, ¬ Anti (insert s F)) →
      F.card = n.choose (n / 2)) ∧
    -- the example
    Anti stuck ∧ (∀ s ∉ stuck, ¬ Anti (insert s stuck)) ∧ stuck.card = 2 ∧
    -- the six sets with two elements, the largest number, do not contain the example
    Anti (powersetCard 2 (univ : Finset (Fin 4))) ∧
    (powersetCard 2 (univ : Finset (Fin 4))).card = 6 ∧ Nat.choose 4 2 = 6 ∧
    (∀ G : Family 4, Anti G → G.card ≤ 6) ∧
    ¬ stuck ⊆ powersetCard 2 (univ : Finset (Fin 4)) := by
  have anti : Anti stuck := by unfold Anti; decide
  have full : ∀ s ∉ stuck, ¬ Anti (insert s stuck) := by
    intro s hs a
    rcases nothing s with h | h
    · exact hs (a _ (by simp) s (mem_insert_self _ _) h ▸ (by simp))
    · exact hs (a s (mem_insert_self _ _) _ (by simp) h ▸ (by simp))
  have two : stuck.card = 2 := by decide
  refine ⟨fun claim => ?_, anti, full, two, (sharp 4).1, by simp; decide, by decide,
    fun G g => (random G g).1, by decide⟩
  have := claim 4 stuck (by omega) anti full
  rw [two] at this
  exact absurd this (by decide)

/-! ### Divisors -/

/-- `k` is the largest number of divisors of `N` of which none divides another one. -/
def Most (N k : ℕ) : Prop :=
  IsGreatest {c | ∃ D ⊆ N.divisors, (∀ x ∈ D, ∀ y ∈ D, x ∣ y → x = y) ∧ D.card = c} k

abbrev prime6 : Fin 6 → ℕ := ![2, 3, 5, 7, 11, 13]

lemma prime6_prime (i : Fin 6) : (prime6 i).Prime := by
  fin_cases i <;> norm_num [prime6]

lemma prime6_inj : Function.Injective prime6 := by decide

abbrev prod6 (S : Finset (Fin 6)) : ℕ := ∏ i ∈ S, prime6 i

-- One divisor divides another one exactly if the first subset is contained in the second.
lemma prod6_dvd {S T : Finset (Fin 6)} : prod6 S ∣ prod6 T ↔ S ⊆ T := by
  refine ⟨fun h i hi => ?_, prod_dvd_prod_of_subset _ _ _⟩
  obtain ⟨j, hj, d⟩ := (prime6_prime i).prime.exists_mem_finset_dvd
    ((dvd_prod_of_mem prime6 hi).trans h)
  exact prime6_inj ((Nat.prime_dvd_prime_iff_eq (prime6_prime i) (prime6_prime j)).mp d) ▸ hj

lemma prod6_inj : Function.Injective prod6 := fun _ _ e =>
  (prod6_dvd.mp e.dvd).antisymm (prod6_dvd.mp e.symm.dvd)

-- A divisor is the product of a subset of the six primes.
lemma divisor (T : Finset (Fin 6)) : ∀ d, d ∣ prod6 T → ∃ S, d = prod6 S := by
  induction T using Finset.induction_on with
  | empty => exact fun d h => ⟨∅, by simpa [prod6] using h⟩
  | @insert i T hi ih =>
    intro d h
    rw [prod6, prod_insert hi] at h
    obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).mp h
    obtain ⟨S, rfl⟩ := ih b hb
    rcases (Nat.dvd_prime (prime6_prime i)).mp ha with rfl | rfl
    · exact ⟨S, one_mul _⟩
    · have hS : i ∉ S := fun k => hi (prod6_dvd.mp hb k)
      exact ⟨insert i S, (prod_insert hS).symm⟩

lemma all6 : prod6 univ = 30030 := by decide

lemma cube : Most 30030 20 := by
  constructor
  · refine ⟨(powersetCard 3 univ).image prod6, fun d hd => ?_, ?_, ?_⟩
    · obtain ⟨S, -, rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨all6 ▸ prod6_dvd.mpr (subset_univ S), by norm_num⟩
    · intro x hx y hy d
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
      obtain ⟨T, hT, rfl⟩ := mem_image.mp hy
      rw [(sharp 6).1 S hS T hT (prod6_dvd.mp d)]
    · rw [card_image_of_injective _ prod6_inj]
      exact (sharp 6).2
  · rintro c ⟨D, sub, free, rfl⟩
    let F := univ.filter fun S => prod6 S ∈ D
    have eq : D = F.image prod6 := by
      ext d
      refine ⟨fun hd => ?_, fun hd => ?_⟩
      · obtain ⟨S, rfl⟩ := divisor univ d (all6 ▸ Nat.dvd_of_mem_divisors (sub hd))
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hd⟩)
      · obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
        exact (mem_filter.mp hS).2
    rw [eq, card_image_of_injective _ prod6_inj]
    exact (random F fun _ hS _ hT l => prod6_inj
      (free _ (mem_filter.mp hS).2 _ (mem_filter.mp hT).2 (prod6_dvd.mpr l))).1

-- Divisibility compares the exponents.
lemma compare {i j k l : ℕ} : 2 ^ i * 3 ^ j ∣ 2 ^ k * 3 ^ l ↔ i ≤ k ∧ j ≤ l := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => mul_dvd_mul (pow_dvd_pow _ h.1) (pow_dvd_pow _ h.2)⟩
  · have c : Nat.Coprime (2 ^ i) (3 ^ l) := Nat.Coprime.pow _ _ (by norm_num)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp
      (c.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans h))
  · have c : Nat.Coprime (3 ^ j) (2 ^ k) := Nat.Coprime.pow _ _ (by norm_num)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp
      (c.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans h))

lemma shape {a b d : ℕ} (h : d ∣ 2 ^ a * 3 ^ b) : ∃ i ≤ a, ∃ j ≤ b, d = 2 ^ i * 3 ^ j := by
  obtain ⟨u, v, hu, hv, rfl⟩ := (Nat.dvd_mul).mp h
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv
  exact ⟨i, hi, j, hj, rfl⟩

lemma rectangle (a b : ℕ) : Most (2 ^ a * 3 ^ b) (min a b + 1) := by
  constructor
  · -- the divisors on a diagonal
    let c := min a b
    have ca : c ≤ a := min_le_left _ _
    have cb : c ≤ b := min_le_right _ _
    refine ⟨(range (c + 1)).image fun i => 2 ^ i * 3 ^ (c - i), fun d hd => ?_, ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      have := mem_range.mp hi
      exact Nat.mem_divisors.mpr ⟨compare.mpr (by omega), by positivity⟩
    · intro x hx y hy d
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      have := compare.mp d
      have := mem_range.mp hi
      have := mem_range.mp hj
      rw [show i = j by omega]
    · rw [card_image_of_injOn, card_range]
      intro i hi j hj (e : 2 ^ i * 3 ^ (c - i) = 2 ^ j * 3 ^ (c - j))
      have := compare.mp e.dvd
      have := compare.mp e.symm.dvd
      omega
  · rintro _ ⟨D, sub, free, rfl⟩
    have ex : ∀ d ∈ D, ∃ i j, i ≤ a ∧ j ≤ b ∧ d = 2 ^ i * 3 ^ j := fun d hd => by
      obtain ⟨i, hi, j, hj, e⟩ := shape (Nat.dvd_of_mem_divisors (sub hd))
      exact ⟨i, j, hi, hj, e⟩
    choose! f g fa gb eq using ex
    have first : D.card ≤ a + 1 := by
      rw [← card_range (a + 1)]
      refine card_le_card_of_injOn f (fun d hd => by have := fa d hd; simp; omega) ?_
      intro x hx y hy (e : f x = f y)
      rcases le_total (g x) (g y) with l | l
      · exact free x hx y hy (by rw [eq x hx, eq y hy]; exact compare.mpr ⟨e.le, l⟩)
      · exact (free y hy x hx (by rw [eq x hx, eq y hy]; exact compare.mpr ⟨e.ge, l⟩)).symm
    have second : D.card ≤ b + 1 := by
      rw [← card_range (b + 1)]
      refine card_le_card_of_injOn g (fun d hd => by have := gb d hd; simp; omega) ?_
      intro x hx y hy (e : g x = g y)
      rcases le_total (f x) (f y) with l | l
      · exact free x hx y hy (by rw [eq x hx, eq y hy]; exact compare.mpr ⟨l, e.le⟩)
      · exact (free y hy x hx (by rw [eq x hx, eq y hy]; exact compare.mpr ⟨l, e.ge⟩)).symm
    omega

/-- x.comb.chains.divisors.solution -/
theorem divisors :
    2 * 3 * 5 * 7 * 11 * 13 = 30030 ∧ Most 30030 20 ∧
    ∀ a b : ℕ, Most (2 ^ a * 3 ^ b) (min a b + 1) :=
  ⟨by norm_num, cube, rectangle⟩

end Arche.Lessons.Next.N7Chains.Sperner
