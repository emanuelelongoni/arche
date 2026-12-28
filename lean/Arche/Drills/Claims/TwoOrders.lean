import Arche.Lessons.First.W2Closure.Subalgebras
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Count
import Mathlib.Order.WellFounded
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for what the assignments in `library/inquiries/two-orders.yaml` assert.

A closure operator on a set `X` is Mathlib's `ClosureOperator (Set X)`: `A ⊆ c A`, `c (c A) = c A`, and
`A ⊆ B` gives `c A ⊆ c B`. -/

namespace Arche.Drills.Claims.TwoOrders

open Arche.Lessons.First.W2Closure.Subalgebras

universe u v

/-! ### In how many ways can one close? -/

section operators
variable {X : Type u}

/-- The property of part 3: `c ∅ = ∅` and `c (A ∪ B) = c A ∪ c B`. -/
def Additive (c : ClosureOperator (Set X)) : Prop :=
  c ∅ = ∅ ∧ ∀ A B, c (A ∪ B) = c A ∪ c B

lemma closedSets_injective : Function.Injective (closedSets (X := X)) := fun c c' h =>
  ClosureOperator.ext _ _ fun S => by rw [apply_eq c, apply_eq c', h]

/-- Assignment `how-many-ways-to-close`, why the families of closed sets count the operators: a closure
operator is determined by its closed sets, and a family of subsets of `X` is the family of the closed sets
of an operator exactly if the intersection of each subfamily is a member (for the empty subfamily this is
`X`). The operators with the property of part 3 belong to the families that contain `∅` and with two sets
their union. -/
theorem operators_as_families :
    Function.Injective (closedSets (X := X)) ∧
    (∀ F : Set (Set X), (∃ c, closedSets c = F) ↔ InterClosed F) ∧
    ∀ c : ClosureOperator (Set X), Additive c ↔
      ∅ ∈ closedSets c ∧ ∀ A ∈ closedSets c, ∀ B ∈ closedSets c, A ∪ B ∈ closedSets c := by
  refine ⟨closedSets_injective, fun F => ⟨?_, fun h => ⟨ofFamily F h, closedSets_ofFamily h⟩⟩,
    fun c => ⟨fun h => ⟨h.1, fun A hA B hB => ?_⟩, fun h => ⟨h.1, fun A B => ?_⟩⟩⟩
  · rintro ⟨c, rfl⟩
    exact interClosed c
  · exact (h.2 A B).trans (congrArg₂ _ hA hB)
  · refine Set.Subset.antisymm ?_ (Set.union_subset (c.monotone Set.subset_union_left)
      (c.monotone Set.subset_union_right))
    have e : c (c A ∪ c B) = c A ∪ c B := h.2 _ (c.idempotent A) _ (c.idempotent B)
    exact (c.monotone (Set.union_subset_union (c.le_closure A) (c.le_closure B))).trans_eq e

/-- "Of the same kind": one operator becomes the other when the elements are renamed by `π`. -/
def SameKind (c c' : ClosureOperator (Set X)) : Prop :=
  ∃ π : Equiv.Perm X, ∀ A, c' (π '' A) = π '' c A

/-- "Of the same kind" is an equivalence relation. -/
def kinds (X : Type u) : Setoid (ClosureOperator (Set X)) where
  r := SameKind
  iseqv := by
    refine ⟨fun c => ⟨1, fun A => by simp⟩, ?_, ?_⟩
    · rintro c c' ⟨π, h⟩
      refine ⟨π.symm, fun A => ?_⟩
      have := h (π.symm '' A)
      rw [Equiv.image_symm_image] at this
      rw [this, Equiv.symm_image_image]
    · rintro c c' c'' ⟨π, h⟩ ⟨ρ, k⟩
      refine ⟨π.trans ρ, fun A => ?_⟩
      have e (B : Set X) : (π.trans ρ) '' B = ρ '' (π '' B) := by
        rw [Set.image_image]; rfl
      rw [e, e, k, h]

lemma sameKind_iff (c c' : ClosureOperator (Set X)) :
    SameKind c c' ↔ ∃ π : Equiv.Perm X, ∀ S, π '' S ∈ closedSets c' ↔ S ∈ closedSets c := by
  refine exists_congr fun π => ⟨fun h S => ?_, fun h A => ?_⟩
  · change c' (π '' S) = π '' S ↔ c S = S
    rw [h, Set.image_eq_image π.injective]
  · apply Set.Subset.antisymm
    · have e : c' (π '' c A) = π '' c A := (h _).mpr (c.idempotent A)
      exact (c'.monotone (Set.image_mono (c.le_closure A))).trans_eq e
    · have e : π '' (π ⁻¹' c' (π '' A)) = c' (π '' A) := Set.image_preimage_eq _ π.surjective
      have k : c (π ⁻¹' c' (π '' A)) = π ⁻¹' c' (π '' A) :=
        (h _).mp (by rw [e]; exact c'.idempotent _)
      exact Set.image_subset_iff.mpr
        ((c.monotone (Set.image_subset_iff.mp (c'.le_closure (π '' A)))).trans_eq k)

end operators

/-! #### Subsets and families as numbers

A subset of `Fin n` is a number `a < 2 ^ n`, and a family of such subsets is a number `m < 2 ^ 2 ^ n`. -/

/-- The subset with the number `a`. -/
def dec (n a : ℕ) : Set (Fin n) := {i | a.testBit i = true}

lemma dec_injective {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : dec n a = dec n b) : a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · exact Bool.eq_iff_iff.mpr (Set.ext_iff.mp h ⟨i, hi⟩)
  · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le this), Nat.testBit_lt_two_pow (hb.trans_le this)]

lemma dec_surjective (n : ℕ) (S : Set (Fin n)) : ∃ a < 2 ^ n, dec n a = S := by
  classical
  refine ⟨Nat.ofBits fun i => decide (i ∈ S), Nat.ofBits_lt_two_pow _, Set.ext fun i => ?_⟩
  change (Nat.ofBits _).testBit i = true ↔ _
  rw [Nat.testBit_ofBits_lt _ _ i.2]
  exact decide_eq_true_iff

/-- The family with the number `m`. -/
def fam (n m : ℕ) : Set (Set (Fin n)) := {S | ∃ a < 2 ^ n, dec n a = S ∧ m.testBit a = true}

lemma mem_fam {n m a : ℕ} (ha : a < 2 ^ n) : dec n a ∈ fam n m ↔ m.testBit a = true :=
  ⟨fun ⟨_, hb, e, h⟩ => dec_injective hb ha e ▸ h, fun h => ⟨a, ha, rfl, h⟩⟩

lemma fam_injective {n m m' : ℕ} (hm : m < 2 ^ 2 ^ n) (hm' : m' < 2 ^ 2 ^ n) (h : fam n m = fam n m') :
    m = m' :=
  dec_injective hm hm' (Set.ext fun i => by
    change m.testBit i = true ↔ m'.testBit i = true
    rw [← mem_fam i.2, ← mem_fam i.2, h])

lemma fam_surjective (n : ℕ) (F : Set (Set (Fin n))) : ∃ m < 2 ^ 2 ^ n, fam n m = F := by
  obtain ⟨m, hm, h⟩ := dec_surjective (2 ^ n) {i | dec n i ∈ F}
  refine ⟨m, hm, Set.ext fun S => ?_⟩
  obtain ⟨a, ha, rfl⟩ := dec_surjective n S
  rw [mem_fam ha]
  exact Set.ext_iff.mp h ⟨a, ha⟩

/-- `f` holds for all numbers below `k`. -/
def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allB k f

lemma allB_iff (k : ℕ) (f : ℕ → Bool) : allB k f = true ↔ ∀ a < k, f a = true := by
  induction k with
  | zero => simp [allB]
  | succ k ih => simp only [allB, Bool.and_eq_true, ih, Nat.lt_succ_iff_lt_or_eq, or_imp, forall_and,
      forall_eq, and_comm]

/-- The family contains the whole set, and with two sets their intersection. -/
def interB (n m : ℕ) : Bool :=
  m.testBit (2 ^ n - 1) &&
    allB (2 ^ n) fun a => !m.testBit a || allB a fun b => !m.testBit b || m.testBit (a &&& b)

/-- The family contains the empty set, and with two sets their union. -/
def unionB (n m : ℕ) : Bool :=
  m.testBit 0 &&
    allB (2 ^ n) fun a => !m.testBit a || allB a fun b => !m.testBit b || m.testBit (a ||| b)

lemma pairs_iff (n m : ℕ) (f : ℕ → ℕ → ℕ) (g : Set (Fin n) → Set (Fin n) → Set (Fin n))
    (hf : ∀ a < 2 ^ n, ∀ b < 2 ^ n, f a b < 2 ^ n) (hg : ∀ a b, dec n (f a b) = g (dec n a) (dec n b))
    (hc : ∀ A B, g A B = g B A) (hi : ∀ A, g A A = A) :
    (allB (2 ^ n) fun a => !m.testBit a || allB a fun b => !m.testBit b || m.testBit (f a b)) = true ↔
      ∀ A ∈ fam n m, ∀ B ∈ fam n m, g A B ∈ fam n m := by
  simp only [allB_iff, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ← imp_iff_not_or]
  constructor
  · rintro h _ ⟨a, ha, rfl, ma⟩ _ ⟨b, hb, rfl, mb⟩
    rcases lt_trichotomy b a with l | rfl | l
    · rw [← hg, mem_fam (hf a ha b hb)]
      exact h a ha ma b l mb
    · rw [hi]
      exact ⟨b, hb, rfl, mb⟩
    · rw [hc, ← hg, mem_fam (hf b hb a ha)]
      exact h b hb mb a l ma
  · intro h a ha ma b l mb
    have hb := l.trans ha
    rw [← mem_fam (hf a ha b hb), hg]
    exact h _ ⟨a, ha, rfl, ma⟩ _ ⟨b, hb, rfl, mb⟩

lemma interB_iff (n m : ℕ) : interB n m = true ↔ InterClosed (fam n m) := by
  have top : dec n (2 ^ n - 1) = Set.univ := Set.eq_univ_of_forall fun i => by
    change (2 ^ n - 1).testBit i = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true i.2
  rw [interB, Bool.and_eq_true, ← mem_fam (Nat.sub_lt (Nat.two_pow_pos n) one_pos), top,
    pairs_iff n m (· &&& ·) (· ∩ ·) (fun a _ _ hb => Nat.and_lt_two_pow a hb)
      (fun a b => Set.ext fun i => by
        change (a &&& b).testBit i = true ↔ a.testBit i = true ∧ b.testBit i = true
        rw [Nat.testBit_and, Bool.and_eq_true]) Set.inter_comm Set.inter_self]
  constructor
  · rintro ⟨h0, h⟩ G hG
    induction G, G.toFinite using Set.Finite.induction_on with
    | empty => rwa [Set.sInter_empty]
    | @insert A G _ _ ih =>
      rw [Set.sInter_insert]
      exact h _ (hG (Set.mem_insert _ _)) _ (ih ((Set.subset_insert _ _).trans hG))
  · intro h
    refine ⟨?_, fun A hA B hB => ?_⟩
    · have := h ∅ (Set.empty_subset _)
      rwa [Set.sInter_empty] at this
    · have := h {A, B} (Set.insert_subset hA (Set.singleton_subset_iff.mpr hB))
      rwa [Set.sInter_pair] at this

lemma unionB_iff (n m : ℕ) : unionB n m = true ↔
    ∅ ∈ fam n m ∧ ∀ A ∈ fam n m, ∀ B ∈ fam n m, A ∪ B ∈ fam n m := by
  have bot : dec n 0 = ∅ := Set.eq_empty_of_forall_notMem fun i h => by
    have h' : (0 : ℕ).testBit i = true := h
    simp at h'
  rw [unionB, Bool.and_eq_true, ← mem_fam (Nat.two_pow_pos n), bot,
    pairs_iff n m (· ||| ·) (· ∪ ·) (fun a ha b hb => Nat.or_lt_two_pow ha hb)
      (fun a b => Set.ext fun i => by
        change (a ||| b).testBit i = true ↔ a.testBit i = true ∨ b.testBit i = true
        rw [Nat.testBit_or, Bool.or_eq_true]) Set.union_comm Set.union_self]

/-- The number of `i` with `lo ≤ i < lo + 2 ^ k` for which `p` holds. -/
def cnt (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => bif p lo then 1 else 0
  | k + 1, lo => cnt p k lo + cnt p k (lo + 2 ^ k)

lemma cnt_eq (p : ℕ → Bool) (k lo : ℕ) : cnt p k lo = Nat.count (fun i => p (lo + i) = true) (2 ^ k) := by
  induction k generalizing lo with
  | zero =>
    rw [pow_zero, ← Nat.zero_add 1, Nat.count_succ, Nat.count_zero, Nat.zero_add, Nat.add_zero]
    cases h : p lo <;> simp [cnt, h]
  | succ k ih => rw [cnt, ih, ih, pow_succ, mul_two, Nat.count_add]; simp only [Nat.add_assoc]

/-- Counting operators is counting the numbers of their families. -/
lemma count_operators (n : ℕ) (Q : ClosureOperator (Set (Fin n)) → Prop) (q : ℕ → Bool)
    (h : ∀ c m, closedSets c = fam n m → (Q c ↔ q m = true)) :
    {c | Q c}.ncard = cnt (fun m => interB n m && q m) (2 ^ n) 0 := by
  rw [cnt_eq, Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ closedSets_injective]
  refine Eq.trans ?_ (Set.InjOn.ncard_image (f := fam n) ?_)
  · congr 1
    ext F
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨m, hm, e⟩ := fam_surjective n (closedSets c)
      refine ⟨m, ?_, e⟩
      have h1 : interB n m = true := (interB_iff n m).mpr (e ▸ interClosed c)
      simpa [h1, (h c m e.symm).mp hc] using hm
    · rintro ⟨m, hm, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_range, Nat.zero_add, Bool.and_eq_true,
        Set.mem_ofPred_eq] at hm
      have hF := (interB_iff n m).mp hm.2.1
      exact ⟨ofFamily _ hF, (h _ m (closedSets_ofFamily hF)).mpr hm.2.2, closedSets_ofFamily hF⟩
  · intro m hm m' hm' e
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hm hm'
    exact fam_injective hm.1 hm'.1 e

lemma additive_test (n : ℕ) (c : ClosureOperator (Set (Fin n))) (m : ℕ) (e : closedSets c = fam n m) :
    Additive c ↔ unionB n m = true := by
  rw [unionB_iff, ← e]
  exact operators_as_families.2.2 c

lemma card_all (n : ℕ) :
    Nat.card (ClosureOperator (Set (Fin n))) = cnt (fun m => interB n m && true) (2 ^ n) 0 := by
  rw [← Set.ncard_univ]
  exact count_operators n (fun _ => True) (fun _ => true) fun _ _ _ => by simp

/-- Assignment `how-many-ways-to-close`, parts 1 to 3 and note: on sets with one, two and three elements
there are `2`, `7` and `61` closure operators, and `1`, `4` and `29` of them have the property of
part 3. -/
theorem numbers_of_operators :
    (Nat.card (ClosureOperator (Set (Fin 1))) = 2 ∧ Nat.card (ClosureOperator (Set (Fin 2))) = 7 ∧
      Nat.card (ClosureOperator (Set (Fin 3))) = 61) ∧
    {c : ClosureOperator (Set (Fin 1)) | Additive c}.ncard = 1 ∧
    {c : ClosureOperator (Set (Fin 2)) | Additive c}.ncard = 4 ∧
    {c : ClosureOperator (Set (Fin 3)) | Additive c}.ncard = 29 := by
  rw [card_all, card_all, card_all, count_operators 1 _ _ (additive_test 1),
    count_operators 2 _ _ (additive_test 2), count_operators 3 _ _ (additive_test 3)]
  decide +kernel

/-- `k` is the intersection of `a` and a member of the list. -/
def hit (k a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: l => Nat.beq (a &&& b) k || hit k a l

/-- `k` is the intersection of two members of the list. -/
def forced (k : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => hit k a l || forced k l

/-- `c` is a member of the list. -/
def occurs (c : ℕ) : List ℕ → Bool
  | [] => false
  | b :: l => Nat.beq b c || occurs c l

/-- The union of `k` with some member of the second list is not in `L`. -/
def missing (k : ℕ) (L : List ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => !occurs (a ||| k) L || missing k L l

/-- The number of families, where the list has the members with the numbers `k` and higher, and those below
`k` are not yet decided. The next subset is left out if it is not the intersection of two members, and it is
put in. For `u = true` only families with `∅` and with all unions are counted. -/
def search (u : Bool) : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k + 1, l => (bif forced k l || (u && Nat.beq k 0) then 0 else search u k l) +
      (bif u && missing k l l then 0 else search u k (k :: l))

lemma hit_iff (k a : ℕ) (l : List ℕ) : hit k a l = true ↔ ∃ b ∈ l, a &&& b = k := by
  induction l with
  | nil => simp [hit]
  | cons b l ih => simp [hit, ih]

lemma forced_iff (k : ℕ) (l : List ℕ) (hk : k ∉ l) :
    forced k l = true ↔ ∃ a ∈ l, ∃ b ∈ l, a &&& b = k := by
  induction l with
  | nil => simp [forced]
  | cons c l ih =>
    have hk' : k ≠ c ∧ k ∉ l := by simpa using hk
    rw [forced, Bool.or_eq_true, hit_iff, ih hk'.2]
    constructor
    · rintro (⟨b, hb, e⟩ | ⟨a, ha, b, hb, e⟩)
      · exact ⟨c, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, e⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, e⟩
    · rintro ⟨a, ha, b, hb, e⟩
      rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
      · rw [ea, eb, Nat.and_self] at e
        exact absurd e.symm hk'.1
      · exact Or.inl ⟨b, hb, ea ▸ e⟩
      · exact Or.inl ⟨a, ha, (Nat.and_comm _ _).trans (eb ▸ e)⟩
      · exact Or.inr ⟨a, ha, b, hb, e⟩

lemma occurs_iff (c : ℕ) (l : List ℕ) : occurs c l = true ↔ c ∈ l := by
  induction l with
  | nil => simp [occurs]
  | cons b l ih => rw [occurs, Bool.or_eq_true, ih, List.mem_cons, Nat.beq_eq, eq_comm]

lemma missing_iff (k : ℕ) (L l : List ℕ) : missing k L l = true ↔ ∃ a ∈ l, a ||| k ∉ L := by
  induction l with
  | nil => simp [missing]
  | cons b l ih => simp [missing, ih, ← occurs_iff]

lemma pairs_nat (N m : ℕ) (f : ℕ → ℕ → ℕ) (hc : ∀ a b, f a b = f b a) (hi : ∀ a, f a a = a) :
    (allB N fun a => !m.testBit a || allB a fun b => !m.testBit b || m.testBit (f a b)) = true ↔
      ∀ a < N, ∀ b < N, m.testBit a = true → m.testBit b = true → m.testBit (f a b) = true := by
  simp only [allB_iff, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, ← imp_iff_not_or]
  constructor
  · intro h a ha b hb ma mb
    rcases lt_trichotomy b a with l | rfl | l
    · exact h a ha ma b l mb
    · rwa [hi]
    · rw [hc]
      exact h b hb mb a l ma
  · exact fun h a ha ma b l mb => h a ha b (l.trans ha) ma mb

lemma cnt_zero (p : ℕ → Bool) (k lo : ℕ) (h : ∀ i < 2 ^ k, ¬ p (lo + i) = true) : cnt p k lo = 0 := by
  rw [cnt_eq, Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i hi => h i (Finset.mem_range.mp hi)

/-- The test for the families that `search u` counts. -/
def good (n : ℕ) (u : Bool) (m : ℕ) : Bool := interB n m && (!u || unionB n m)

lemma good_iff (n : ℕ) (u : Bool) (m : ℕ) : good n u m = true ↔
    (m.testBit (2 ^ n - 1) = true ∧
      ∀ a < 2 ^ n, ∀ b < 2 ^ n, m.testBit a = true → m.testBit b = true → m.testBit (a &&& b) = true) ∧
    (u = true → m.testBit 0 = true ∧
      ∀ a < 2 ^ n, ∀ b < 2 ^ n, m.testBit a = true → m.testBit b = true → m.testBit (a ||| b) = true) := by
  rw [good, Bool.and_eq_true, interB, Bool.and_eq_true, unionB, Bool.or_eq_true, Bool.and_eq_true,
    pairs_nat _ _ (· &&& ·) Nat.and_comm Nat.and_self, pairs_nat _ _ (· ||| ·) Nat.or_comm Nat.or_self]
  cases u <;> simp

/-- The search counts the families whose members with the numbers `k` and higher are those of the list. -/
lemma search_eq (n : ℕ) (u : Bool) (k h : ℕ) (l : List ℕ)
    (bits : ∀ j, (2 ^ k * h).testBit j = true ↔ j ∈ l) (top : 2 ^ n - 1 ∈ l) (lt : ∀ a ∈ l, a < 2 ^ n)
    (hk : k < 2 ^ n) (inter : ∀ a ∈ l, ∀ b ∈ l, k ≤ a &&& b → a &&& b ∈ l)
    (union : u = true → ∀ a ∈ l, ∀ b ∈ l, a ||| b ∈ l) (zero : u = true → k = 0 → 0 ∈ l) :
    search u k l = cnt (good n u) k (2 ^ k * h) := by
  induction k generalizing h l with
  | zero =>
    have : good n u (2 ^ 0 * h) = true := by
      simp only [good_iff, bits]
      exact ⟨⟨top, fun a _ b _ ha hb => inter a ha b hb (Nat.zero_le _)⟩,
        fun hu => ⟨zero hu rfl, fun a _ b _ ha hb => union hu a ha b hb⟩⟩
    rw [search, cnt, this, Bool.cond_true]
  | succ k ih =>
    have e1 : 2 ^ (k + 1) * h = 2 ^ k * (2 * h) := by ring
    have e2 : 2 ^ (k + 1) * h + 2 ^ k = 2 ^ k * (2 * h + 1) := by ring
    have hkl : ∀ a ∈ l, k < a := fun a ha => by
      have := (bits a).mpr ha
      rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_iff] at this
      exact this.1
    have knot : k ∉ l := fun hh => lt_irrefl _ (hkl k hh)
    -- the subsets with numbers above `k` are decided
    have high (i : ℕ) (hi : i < 2 ^ (k + 1)) (j : ℕ) (hj : k < j) :
        (2 ^ (k + 1) * h + i).testBit j = true ↔ j ∈ l := by
      rw [← bits, Nat.testBit_two_pow_mul_add _ hi, Nat.testBit_two_pow_mul,
        ite_eq_right (not_lt.mpr (Nat.succ_le_of_lt hj)), decide_eq_true (Nat.succ_le_of_lt hj),
        Bool.true_and]
    have pw : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rw [search, cnt]
    congr 1
    · cases hf : (forced k l || (u && Nat.beq k 0)) with
      | true =>
        rw [Bool.cond_true, cnt_zero]
        intro i hi hp
        have hi' : i < 2 ^ (k + 1) := by omega
        have no : ¬ (2 ^ (k + 1) * h + i).testBit k = true := by
          rw [Nat.testBit_two_pow_mul_add _ hi', ite_eq_left (Nat.lt_succ_self k),
            Nat.testBit_lt_two_pow hi]
          exact Bool.false_ne_true
        rw [good_iff] at hp
        rcases Bool.or_eq_true _ _ ▸ hf with hf | hf
        · obtain ⟨a, ha, b, hb, e⟩ := (forced_iff k l knot).mp hf
          exact no (e ▸ hp.1.2 a (lt a ha) b (lt b hb) ((high i hi' a (hkl a ha)).mpr ha)
            ((high i hi' b (hkl b hb)).mpr hb))
        · rw [Bool.and_eq_true, Nat.beq_eq] at hf
          exact no (hf.2 ▸ (hp.2 hf.1).1)
      | false =>
        rw [Bool.or_eq_false_iff, ← Bool.not_eq_true, forced_iff k l knot, ← Bool.not_eq_true,
          Bool.and_eq_true, Nat.beq_eq] at hf
        rw [Bool.cond_false, e1]
        refine ih (2 * h) l (fun j => e1 ▸ bits j) top lt (by omega) (fun a ha b hb hab => ?_) union
          fun hu h0 => absurd ⟨hu, h0⟩ hf.2
        rcases Nat.eq_or_lt_of_le hab with e | e
        · exact absurd ⟨a, ha, b, hb, e.symm⟩ hf.1
        · exact inter a ha b hb e
    · cases hf : (u && missing k l l) with
      | true =>
        rw [Bool.cond_true, cnt_zero]
        intro i hi hp
        rw [Bool.and_eq_true, missing_iff] at hf
        obtain ⟨hu, a, ha, hn⟩ := hf
        rw [good_iff, Nat.add_assoc] at hp
        have hi' : 2 ^ k + i < 2 ^ (k + 1) := by omega
        have yes : (2 ^ (k + 1) * h + (2 ^ k + i)).testBit k = true := by
          rw [Nat.testBit_two_pow_mul_add _ hi', ite_eq_left (Nat.lt_succ_self k),
            Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
          rfl
        exact hn ((high _ hi' _ ((hkl a ha).trans_le Nat.left_le_or)).mp
          ((hp.2 hu).2 a (lt a ha) k (by omega) ((high _ hi' a (hkl a ha)).mpr ha) yes))
      | false =>
        rw [← Bool.not_eq_true, Bool.and_eq_true, missing_iff] at hf
        push Not at hf
        rw [Bool.cond_false, e2]
        refine ih (2 * h + 1) (k :: l) (fun j => ?_) (List.mem_cons_of_mem _ top) ?_ (by omega) ?_ ?_
          fun _ h0 => h0 ▸ List.mem_cons_self
        · rw [← e2, List.mem_cons]
          rcases lt_trichotomy j k with hj | rfl | hj
          · rw [e2, Nat.testBit_two_pow_mul, decide_eq_false (not_le.mpr hj)]
            exact ⟨fun h => absurd h Bool.false_ne_true, fun h =>
              absurd (h.resolve_left hj.ne) fun hh => lt_asymm hj (hkl j hh)⟩
          · refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
            rw [e2, Nat.testBit_two_pow_mul]
            simp
          · rw [high (2 ^ k) (by have := Nat.two_pow_pos k; omega) j hj]
            exact ⟨Or.inr, fun h => h.resolve_left hj.ne'⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · omega
          · exact lt a ha
        · intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha
          · exact List.mem_cons.mpr (Or.inl (le_antisymm Nat.and_le_left hab))
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact List.mem_cons.mpr (Or.inl (le_antisymm Nat.and_le_right hab))
            · rcases Nat.eq_or_lt_of_le hab with e | e
              · exact List.mem_cons.mpr (Or.inl e.symm)
              · exact List.mem_cons_of_mem _ (inter a ha b hb e)
        · intro hu a ha b hb
          rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
          · rw [ea, eb, Nat.or_self]; exact List.mem_cons_self
          · rw [ea, Nat.or_comm]; exact List.mem_cons_of_mem _ (hf hu b hb)
          · rw [eb]; exact List.mem_cons_of_mem _ (hf hu a ha)
          · exact List.mem_cons_of_mem _ (union hu a ha b hb)

/-- The search with the whole set as the only member. -/
lemma search_all (n : ℕ) (u : Bool) (hn : 0 < n) :
    cnt (good n u) (2 ^ n) 0 = search u (2 ^ n - 1) [2 ^ n - 1] := by
  have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow hn.ne' 2
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = k + 1 := ⟨2 ^ n - 1, by omega⟩
  have top : 2 ^ n - 1 = k := by omega
  have zero : cnt (good n u) k 0 = 0 := cnt_zero _ _ _ fun i hi hp => by
    rw [good_iff, top, Nat.zero_add, Nat.testBit_lt_two_pow hi] at hp
    exact Bool.false_ne_true hp.1.1
  rw [top]
  conv_lhs => rw [hk]
  rw [cnt, zero, Nat.zero_add, Nat.zero_add]
  have := search_eq n u k 1 [k] (fun j => ?_) (by simp [top]) (by simp [hk]) (by omega) (by simp) (by simp)
    fun _ h0 => by omega
  · rw [this, Nat.mul_one]
  · rw [Nat.mul_one, Nat.testBit_two_pow, decide_eq_true_iff, List.mem_singleton, eq_comm]

/-- Assignment `how-many-ways-to-close`, note: on a set with four elements there are `2480` closure
operators, and `355` of them have the property of part 3. -/
theorem numbers_on_four :
    Nat.card (ClosureOperator (Set (Fin 4))) = 2480 ∧
      {c : ClosureOperator (Set (Fin 4)) | Additive c}.ncard = 355 := by
  rw [card_all, count_operators 4 _ _ (additive_test 4)]
  change cnt (good 4 false) _ 0 = _ ∧ cnt (good 4 true) _ 0 = _
  rw [search_all 4 _ (by norm_num), search_all 4 _ (by norm_num)]
  decide +kernel

/-- The six ways to rename `0, 1, 2`. -/
def names : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]

/-- The number of the renamed subset. -/
def ren (p : ℕ × ℕ × ℕ) (a : ℕ) : ℕ :=
  (bif a.testBit 0 then 2 ^ p.1 else 0) + (bif a.testBit 1 then 2 ^ p.2.1 else 0) +
    (bif a.testBit 2 then 2 ^ p.2.2 else 0)

/-- A renaming takes the family `m` to the family `m'`. -/
def relB (m m' : ℕ) : Bool := names.any fun p => allB 8 fun a => m'.testBit (ren p a) == m.testBit a

/-- A renaming as a triple. -/
def triple (π : Equiv.Perm (Fin 3)) : ℕ × ℕ × ℕ := (π 0, π 1, π 2)

lemma ren_spec : ∀ (π : Equiv.Perm (Fin 3)) (a : Fin 8), ren (triple π) a < 8 ∧
    ∀ i : Fin 3, (ren (triple π) a).testBit i = true ↔ ∃ j : Fin 3, (a : ℕ).testBit j = true ∧ π j = i := by
  decide

lemma names_spec : (∀ π, triple π ∈ names) ∧ ∀ p ∈ names, ∃ π, triple π = p := by decide

lemma relB_iff (c c' : ClosureOperator (Set (Fin 3))) (m m' : ℕ) (e : closedSets c = fam 3 m)
    (e' : closedSets c' = fam 3 m') : SameKind c c' ↔ relB m m' = true := by
  have key (π : Equiv.Perm (Fin 3)) : (∀ S, π '' S ∈ closedSets c' ↔ S ∈ closedSets c) ↔
      ∀ a < 8, m'.testBit (ren (triple π) a) = m.testBit a := by
    have im (a : ℕ) (ha : a < 8) : π '' dec 3 a = dec 3 (ren (triple π) a) :=
      Set.ext fun i => ((ren_spec π ⟨a, ha⟩).2 i).symm
    have one (a : ℕ) (ha : a < 8) : (π '' dec 3 a ∈ closedSets c' ↔ dec 3 a ∈ closedSets c) ↔
        m'.testBit (ren (triple π) a) = m.testBit a := by
      rw [im a ha, e, e', mem_fam (n := 3) (ren_spec π ⟨a, ha⟩).1, mem_fam (n := 3) ha]
      exact Bool.eq_iff_iff.symm
    constructor
    · exact fun h a ha => (one a ha).mp (h _)
    · intro h S
      obtain ⟨a, ha, rfl⟩ := dec_surjective 3 S
      exact (one a ha).mpr (h a ha)
  rw [sameKind_iff, relB, List.any_eq_true]
  simp only [key, allB_iff, beq_iff_eq]
  constructor
  · rintro ⟨π, h⟩
    exact ⟨_, names_spec.1 π, h⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨π, rfl⟩ := names_spec.2 p hp
    exact ⟨π, h⟩

/-- One family of each kind. -/
def reps : List ℕ := [128, 129, 130, 131, 135, 136, 137, 138, 139, 143, 151, 153,
  155, 159, 170, 171, 175, 191, 255]

/-- One family of each kind with the property. -/
def reps' : List ℕ := [129, 131, 137, 139, 143, 153, 171, 175, 255]

/-- If `L` holds the number of exactly one family of each kind with the property `q`, then there are as
many kinds as members of `L`. -/
lemma count_kinds (Q : ClosureOperator (Set (Fin 3)) → Prop) (q : ℕ → Bool)
    (h : ∀ c m, closedSets c = fam 3 m → (Q c ↔ q m = true)) (L : List ℕ)
    (h1 : (allB 256 fun m => !(interB 3 m && q m) || L.any fun r => relB r m) = true)
    (h2 : (L.all fun r => interB 3 r && q r && L.all fun r' => !relB r r' || r == r') = true)
    (h3 : L.Nodup) :
    {k : Quotient (kinds (Fin 3)) | ∃ c, Q c ∧ Quotient.mk _ c = k}.ncard = L.length := by
  classical
  have ex : ∀ r ∈ L, ∃ c, closedSets c = fam 3 r ∧ Q c := fun r hr => by
    have := List.all_eq_true.mp h2 r hr
    simp only [Bool.and_eq_true] at this
    have hF := (interB_iff 3 r).mp this.1.1
    exact ⟨ofFamily _ hF, closedSets_ofFamily hF, (h _ r (closedSets_ofFamily hF)).mpr this.1.2⟩
  choose! f hf using ex
  rw [← List.toFinset_card_of_nodup h3, ← Set.ncard_coe_finset]
  refine Eq.trans ?_ (Set.InjOn.ncard_image (f := fun r => Quotient.mk (kinds (Fin 3)) (f r)) ?_)
  · congr 1
    ext k
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨m, hm, e⟩ := fam_surjective 3 (closedSets c)
      have t := (allB_iff _ _).mp h1 m hm
      rw [(interB_iff 3 m).mpr (e ▸ interClosed c), (h c m e.symm).mp hc] at t
      obtain ⟨r, hr, hrm⟩ := List.any_eq_true.mp (by simpa using t : (L.any fun r => relB r m) = true)
      exact ⟨r, List.mem_toFinset.mpr hr,
        Quotient.sound ((relB_iff _ _ r m (hf r hr).1 e.symm).mpr hrm)⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, (hf r (List.mem_toFinset.mp hr)).2, rfl⟩
  · intro r hr r' hr' e
    have hr := List.mem_toFinset.mp hr
    have hr' := List.mem_toFinset.mp hr'
    have k := (relB_iff _ _ r r' (hf r hr).1 (hf r' hr').1).mp (Quotient.exact e)
    have := List.all_eq_true.mp h2 r hr
    simp only [Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.2 r' hr'
    rw [k] at this
    simpa using this

/-- Assignment `how-many-ways-to-close`, part 4 and note: on three elements there are `19` kinds of closure
operators, and `9` of them have the property of part 3 (which all operators of a kind share). -/
theorem numbers_of_kinds :
    Nat.card (Quotient (kinds (Fin 3))) = 19 ∧
    {k : Quotient (kinds (Fin 3)) | ∃ c, Additive c ∧ Quotient.mk _ c = k}.ncard = 9 ∧
    ∀ c c' : ClosureOperator (Set (Fin 3)), SameKind c c' → (Additive c ↔ Additive c') := by
  refine ⟨?_, ?_, ?_⟩
  · have := count_kinds (fun _ => True) (fun _ => true) (fun _ _ _ => by simp) reps
      (by decide +kernel) (by decide +kernel) (by decide)
    rw [← Set.ncard_univ, ← show reps.length = 19 from rfl, ← this]
    congr 1
    ext k
    obtain ⟨c, rfl⟩ := Quotient.exists_rep k
    exact ⟨fun _ => ⟨c, trivial, rfl⟩, fun _ => trivial⟩
  · exact count_kinds Additive (unionB 3) (additive_test 3) reps'
      (by decide +kernel) (by decide +kernel) (by decide)
  · rintro c c' ⟨π, h⟩
    have im (P : Set (Fin 3) → Prop) : (∀ A, P A) ↔ ∀ A, P (π '' A) :=
      (Set.image_surjective.mpr π.surjective).forall
    unfold Additive
    rw [im fun A => ∀ B, c' (A ∪ B) = c' A ∪ c' B]
    refine and_congr ?_ (forall_congr' fun A => ?_)
    · have := h ∅
      rw [Set.image_empty] at this
      rw [this, Set.image_eq_empty]
    · rw [im fun B => c' (π '' A ∪ B) = c' (π '' A) ∪ c' B]
      refine forall_congr' fun B => ?_
      rw [← Set.image_union, h, h, h, ← Set.image_union, Set.image_eq_image π.injective]

/-- Assignment `how-many-ways-to-close`, part 3: for a finite set `X` the closure operators with
`c ∅ = ∅` and `c (A ∪ B) = c A ∪ c B` correspond to the reflexive and transitive relations on `X`. The
relation of `c` is `x ∈ c {y}`, and the closure of `A` consists of the `x` that are related to an element
of `A`. -/
theorem operators_as_relations (X : Type u) [Finite X] :
    ∃ e : {c : ClosureOperator (Set X) // Additive c} ≃
        {r : X → X → Prop // (∀ x, r x x) ∧ ∀ x y z, r x y → r y z → r x z},
      (∀ c x y, (e c).1 x y ↔ x ∈ c.1 {y}) ∧ ∀ r A, (e.symm r).1 A = {x | ∃ y ∈ A, r.1 x y} := by
  have val (c : ClosureOperator (Set X)) (hc : Additive c) (A : Set X) :
      c A = {x | ∃ y ∈ A, x ∈ c {y}} := by
    induction A, A.toFinite using Set.Finite.induction_on with
    | empty => rw [hc.1]; simp
    | @insert a A _ _ ih =>
      rw [Set.insert_eq, hc.2, ih]
      ext x
      simp
  refine ⟨⟨fun c => ⟨fun x y => x ∈ c.1 {y}, fun x => c.1.le_closure {x} rfl, fun x y z h k => ?_⟩,
    fun r => ⟨.mk' (fun A => {x | ∃ y ∈ A, r.1 x y}) (fun A B h x ⟨y, hy, k⟩ => ⟨y, h hy, k⟩)
      (fun A x hx => ⟨x, hx, r.2.1 x⟩)
      (fun A x ⟨y, ⟨z, hz, k⟩, l⟩ => ⟨z, hz, r.2.2 _ _ _ l k⟩), ?_, fun A B => ?_⟩,
    fun c => ?_, fun r => ?_⟩, fun _ _ _ => Iff.rfl, fun _ _ => rfl⟩
  · have := c.1.monotone (Set.singleton_subset_iff.mpr k)
    rw [c.1.idempotent] at this
    exact this h
  · exact Set.eq_empty_of_forall_notMem fun x ⟨y, hy, _⟩ => hy
  · ext x
    change (∃ y ∈ A ∪ B, r.1 x y) ↔ (∃ y ∈ A, r.1 x y) ∨ ∃ y ∈ B, r.1 x y
    simp only [Set.mem_union, or_and_right, exists_or]
  · exact Subtype.ext (ClosureOperator.ext _ _ fun A => (val c.1 c.2 A).symm)
  · refine Subtype.ext (funext fun x => funext fun y => propext ?_)
    change (∃ z ∈ ({y} : Set X), r.1 x z) ↔ r.1 x y
    simp

/-- Assignment `how-many-ways-to-close`, part 3, "where is it used that `X` is finite?": it is needed. On the
natural numbers the operator that changes nothing, and the one that keeps finite sets and sends infinite
sets to the whole set, both have the property, are different, and have the same relation. -/
theorem finite_needed : ∃ c c' : ClosureOperator (Set ℕ), Additive c ∧ Additive c' ∧ c ≠ c' ∧
    ∀ x y, x ∈ c {y} ↔ x ∈ c' {y} := by
  let F : Set (Set ℕ) := {A | A.Finite ∨ A = Set.univ}
  have hF : InterClosed F := fun G hG => by
    by_cases h : ∃ A ∈ G, A.Finite
    · obtain ⟨A, hA, fA⟩ := h
      exact Or.inl (fA.subset (Set.sInter_subset_of_mem hA))
    · push Not at h
      exact Or.inr (Set.sInter_eq_univ.mpr fun A hA => (hG hA).resolve_left (h A hA))
  have hU : InterClosed (Set.univ : Set (Set ℕ)) := fun _ _ => trivial
  have cl : closedSets (ofFamily F hF) = F := closedSets_ofFamily hF
  have cl' : closedSets (ofFamily _ hU) = Set.univ := closedSets_ofFamily hU
  refine ⟨ofFamily _ hU, ofFamily F hF, ?_, ?_, fun h => ?_, fun x y => ?_⟩
  · rw [operators_as_families.2.2, cl']
    exact ⟨trivial, fun _ _ _ _ => trivial⟩
  · rw [operators_as_families.2.2, cl]
    refine ⟨Or.inl Set.finite_empty, ?_⟩
    rintro A (hA | rfl) B (hB | rfl)
    · exact Or.inl (hA.union hB)
    · exact Or.inr (Set.union_univ _)
    · exact Or.inr (Set.univ_union _)
    · exact Or.inr (Set.union_univ _)
  · have e : (Set.Ioi 0 : Set ℕ) ∈ F := by
      rw [← cl, ← h, cl']
      trivial
    rcases e with e | e
    · exact Set.Ioi_infinite 0 e
    · exact lt_irrefl 0 (e ▸ Set.mem_univ 0 : (0 : ℕ) ∈ Set.Ioi 0)
  · have e1 : ofFamily _ hU ({y} : Set ℕ) = {y} := cl'.ge trivial
    have e2 : ofFamily F hF ({y} : Set ℕ) = {y} := cl.ge (Or.inl (Set.finite_singleton y))
    rw [e1, e2]

/-! ### From below and from above -/

section rules
variable {X : Type u}

/-- A set is closed under the rules `R` (pairs of a set of premises and a conclusion) if it contains the
conclusion of each rule whose premises it contains. -/
def ClosedUnder (R : Set (Set X × X)) (C : Set X) : Prop := ∀ ρ ∈ R, ρ.1 ⊆ C → ρ.2 ∈ C

/-- The closure from above: the intersection of all closed sets around `A`. -/
def above (R : Set (Set X × X)) (A : Set X) : Set X := ⋂₀ {C | A ⊆ C ∧ ClosedUnder R C}

/-- The steps from below: `A₀ = A`, and `Aₙ₊₁` consists of `Aₙ` and all conclusions of rules whose
premises lie in `Aₙ`. -/
def stage (R : Set (Set X × X)) (A : Set X) : ℕ → Set X
  | 0 => A
  | n + 1 => stage R A n ∪ {x | ∃ ρ ∈ R, ρ.1 ⊆ stage R A n ∧ ρ.2 = x}

/-- Assignment `from-below-and-from-above`, part 1: there is a smallest closed set around each subset. -/
theorem smallest_closed (R : Set (Set X × X)) (A : Set X) :
    IsLeast {C | A ⊆ C ∧ ClosedUnder R C} (above R A) :=
  ⟨⟨Set.subset_sInter fun _ h => h.1, fun ρ hρ h => Set.mem_sInter.mpr fun _ hC =>
    hC.2 ρ hρ (h.trans (Set.sInter_subset_of_mem hC))⟩, fun _ hC => Set.sInter_subset_of_mem hC⟩

lemma stage_mono (R : Set (Set X × X)) (A : Set X) : Monotone (stage R A) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

lemma stage_le (R : Set (Set X × X)) (A : Set X) : ⋃ n, stage R A n ⊆ above R A := by
  have h := (smallest_closed R A).1
  refine Set.iUnion_subset fun n => ?_
  induction n with
  | zero => exact h.1
  | succ n ih =>
    refine Set.union_subset ih ?_
    rintro _ ⟨ρ, hρ, k, rfl⟩
    exact h.2 ρ hρ (k.trans ih)

lemma union_eq_iff (R : Set (Set X × X)) (A : Set X) :
    ⋃ n, stage R A n = above R A ↔ ClosedUnder R (⋃ n, stage R A n) :=
  ⟨fun h => h ▸ (smallest_closed R A).1.2, fun h => (stage_le R A).antisymm
    ((smallest_closed R A).2 ⟨Set.subset_iUnion (stage R A) 0, h⟩)⟩

/-- Assignment `from-below-and-from-above`, part 2: if each rule has only finitely many premises, then the
union of all `Aₙ` is the closure of `A`. -/
theorem from_below (R : Set (Set X × X)) (hR : ∀ ρ ∈ R, ρ.1.Finite) (A : Set X) :
    ⋃ n, stage R A n = above R A := by
  rw [union_eq_iff]
  intro ρ hρ h
  obtain ⟨n, hn⟩ : ∃ n, ρ.1 ⊆ stage R A n := by
    have := (stage_mono R A).directed_le.exists_mem_subset_of_finset_subset_biUnion
      (s := (hR ρ hρ).toFinset) (by simpa using h)
    simpa using this
  exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨ρ, hρ, hn, rfl⟩⟩

end rules

/-- The rules of the note, on the numbers and one more element `∞` (`none`): "from `n` make `n + 1`" and
"from all numbers make `∞`". -/
def omegaRules : Set (Set (Option ℕ) × Option ℕ) :=
  {ρ | ∃ n : ℕ, ρ = ({some n}, some (n + 1))} ∪ {(Set.range some, none)}

lemma omega_stage (n : ℕ) : stage omegaRules {some 0} n = {x | ∃ k ≤ n, x = some k} := by
  induction n with
  | zero => ext x; simp [stage]
  | succ n ih =>
    rw [stage, ih]
    ext x
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨ρ, ⟨k, rfl⟩ | rfl, h, rfl⟩)
      · exact ⟨k, by omega, rfl⟩
      · obtain ⟨j, hj, e⟩ := h rfl
        exact ⟨k + 1, by have := Option.some.inj e; omega, rfl⟩
      · obtain ⟨j, hj, e⟩ := h ⟨n + 1, rfl⟩
        have := Option.some.inj e
        omega
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge n k with h | h
      · obtain rfl : k = n + 1 := by omega
        refine Or.inr ⟨_, Or.inl ⟨n, rfl⟩, ?_, rfl⟩
        rintro _ rfl
        exact ⟨n, le_rfl, rfl⟩
      · exact Or.inl ⟨k, h, rfl⟩

lemma omega_union : ⋃ n, stage omegaRules {some 0} n = Set.range some := by
  ext x
  simp only [omega_stage, Set.mem_iUnion]
  constructor
  · rintro ⟨_, k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, k, le_rfl, rfl⟩

lemma omega_step : Set.range some ∪ {x | ∃ ρ ∈ omegaRules, ρ.1 ⊆ Set.range some ∧ ρ.2 = x} =
    Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  cases x with
  | none => exact Or.inr ⟨_, Or.inr rfl, subset_rfl, rfl⟩
  | some k => exact Or.inl ⟨k, rfl⟩

/-- Assignment `from-below-and-from-above`, part 3 and note, with `A = {0}`: `Aₙ` consists of the numbers up
to `n`, so that `n` comes in at step `n`; the union of the `Aₙ` consists of all numbers; it is not closed,
since `∞` is missing; one step after all of these gives everything, which is the closure. -/
theorem omega_example :
    (∀ n, stage omegaRules {some 0} n = {x | ∃ k ≤ n, x = some k}) ∧
    ⋃ n, stage omegaRules {some 0} n = Set.range some ∧
    ¬ ClosedUnder omegaRules (⋃ n, stage omegaRules {some 0} n) ∧
    (none ∉ ⋃ n, stage omegaRules {some 0} n) ∧
    stage omegaRules (⋃ n, stage omegaRules {some 0} n) 1 = Set.univ ∧
    above omegaRules {some 0} = Set.univ := by
  have miss : none ∉ ⋃ n, stage omegaRules {some 0} n := by rw [omega_union]; simp
  have rule : (Set.range some, none) ∈ omegaRules := Or.inr rfl
  refine ⟨omega_stage, omega_union, fun h => miss (h _ rule omega_union.ge), miss, ?_, ?_⟩
  · rw [omega_union]
    exact omega_step
  · have hs := stage_le omegaRules {some 0}
    rw [omega_union] at hs
    refine Set.eq_univ_of_forall fun x => ?_
    cases x with
    | none => exact (smallest_closed omegaRules {some 0}).1.2 _ rule hs
    | some k => exact hs ⟨k, rfl⟩

/-- Assignment `from-below-and-from-above`, "for this `A` no rule can be spared": if any one of the rules is
taken away, its conclusion is missing in the closure of `{0}` under the others. -/
theorem omega_no_rule_spared (ρ : Set (Option ℕ) × Option ℕ) (hρ : ρ ∈ omegaRules) :
    ρ.2 ∉ above (omegaRules \ {ρ}) {some 0} := by
  intro h
  refine Set.mem_sInter.mp h {x | x ≠ ρ.2} ⟨?_, ?_⟩ rfl
  · rintro _ rfl
    rcases hρ with ⟨n, rfl⟩ | rfl
    · simp
    · simp
  · rintro τ ⟨hτ, ne⟩ - e
    refine ne ?_
    rcases hρ with ⟨n, rfl⟩ | rfl <;> rcases hτ with ⟨m, rfl⟩ | rfl
    · obtain rfl : m = n := by simpa using e
      rfl
    · simp at e
    · simp at e
    · rfl

/-- Assignment `from-below-and-from-above`, note: not every rule with infinitely many premises does it. With
"from all numbers make `∞`" as the only rule, the union of the `Aₙ` is the closure for every `A`. -/
theorem infinite_rule_harmless (A : Set (Option ℕ)) :
    let R : Set (Set (Option ℕ) × Option ℕ) := {(Set.range some, none)}
    ⋃ n, stage R A n = above R A := by
  intro R
  have low (n k : ℕ) (h : some k ∈ stage R A n) : some k ∈ A := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rcases h with h | ⟨ρ, rfl, -, e⟩
      · exact ih h
      · cases e
  rw [union_eq_iff]
  rintro _ rfl h
  refine Set.mem_iUnion.mpr ⟨1, Or.inr ⟨_, rfl, ?_, rfl⟩⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (h ⟨k, rfl⟩)
  exact low n k hn

/-! ### A table of your own -/

section tables
variable {X : Type u} {Y : Type v}

/-- The columns that fit all rows of `A`. -/
def cols (T : X → Y → Prop) (A : Set X) : Set Y := {y | ∀ x ∈ A, T x y}

/-- The rows that fit all columns of `B`. -/
def rows (T : X → Y → Prop) (B : Set Y) : Set X := {x | ∀ y ∈ B, T x y}

/-- The closed sets of rows: ask for everything that fits, and ask back. They are ordered by inclusion. -/
abbrev ClosedRows (T : X → Y → Prop) : Type u := {A : Set X // rows T (cols T A) = A}

lemma subset_back (T : X → Y → Prop) (A : Set X) : A ⊆ rows T (cols T A) := fun _ hx _ hy => hy _ hx

lemma rows_closed (T : X → Y → Prop) (B : Set Y) : rows T (cols T (rows T B)) = rows T B :=
  Set.Subset.antisymm (fun _ hx y hy => hx y fun _ hz => hz y hy) (subset_back T _)

/-- Assignment `table-of-your-own`, part 3 and note: take all elements of a finite lattice (an ordered set in
which every subset has a supremum and an infimum) as rows and as columns, and let `x` fit `y` if `x ≤ y`.
The closed sets of rows, ordered by inclusion, are isomorphic to the lattice: the element `x` belongs to the
set of all elements `≤ x`. (Finiteness is not needed.) -/
theorem lattice_table (L : Type u) [CompleteLattice L] :
    ∃ e : L ≃o ClosedRows (fun x y : L => x ≤ y), ∀ x, (e x).1 = Set.Iic x := by
  have cl (x : L) : rows (fun x y : L => x ≤ y) (cols (fun x y : L => x ≤ y) (Set.Iic x)) = Set.Iic x :=
    Set.Subset.antisymm (fun _ h => h x fun _ hz => hz) (subset_back _ _)
  refine ⟨⟨⟨fun x => ⟨Set.Iic x, cl x⟩, fun A => sSup A.1, fun x => ?_, fun A => ?_⟩, ?_⟩, fun _ => rfl⟩
  · exact isLUB_Iic.sSup_eq
  · refine Subtype.ext (Set.Subset.antisymm (fun x hx => ?_) fun x hx => le_sSup hx)
    rw [← A.2]
    exact fun y hy => le_trans hx (sSup_le hy)
  · exact Set.Iic_subset_Iic

/-- The table of which only the rows in `K` are kept. -/
def keep (T : X → Y → Prop) (K : Set X) : K → Y → Prop := fun x => T x

/-- If the set of columns of each row is the intersection of the sets of some rows in `K`, then the rows
outside `K` can be left out together: the closed sets of rows stay the same up to isomorphism, by
`A ↦ A ∩ K`. -/
theorem keep_rows (T : X → Y → Prop) (K : Set X) (h : ∀ x, ∃ S ⊆ K, {y | T x y} = cols T S) :
    ∃ e : ClosedRows T ≃o ClosedRows (keep T K), ∀ A, (e A).1 = {k | k.1 ∈ A.1} := by
  -- a closed set is the closure of its part in `K`
  have back (A : Set X) (hA : rows T (cols T A) = A) : cols T (A ∩ K) ⊆ cols T A := by
    intro y hy x hx
    obtain ⟨S, hS, e⟩ := h x
    have : y ∈ cols T S := fun s hs => hy s ⟨?_, hS hs⟩
    · rwa [← e] at this
    · rw [← hA]
      intro z hz
      have : z ∈ cols T S := e ▸ (hz x hx : T x z)
      exact this s hs
  have tr (A : Set X) : cols (keep T K) {k | k.1 ∈ A} = cols T (A ∩ K) :=
    Set.ext fun y => ⟨fun hy x hx => hy ⟨x, hx.2⟩ hx.1, fun hy k hk => hy k.1 ⟨hk, k.2⟩⟩
  have cl (A : Set X) (hA : rows T (cols T A) = A) :
      rows (keep T K) (cols (keep T K) {k | k.1 ∈ A}) = {k | k.1 ∈ A} := by
    refine Set.Subset.antisymm (fun k hk => ?_) (subset_back _ _)
    rw [tr] at hk
    change k.1 ∈ A
    rw [← hA]
    exact fun y hy => hk y fun x hx => hy x hx.1
  let f : ClosedRows T → ClosedRows (keep T K) := fun A => ⟨{k | k.1 ∈ A.1}, cl A.1 A.2⟩
  have hf (A B : ClosedRows T) : f A ≤ f B ↔ A ≤ B := by
    constructor
    · intro hAB x hx
      rw [← A.2] at hx
      rw [← B.2]
      exact fun y hy => hx y (back A.1 A.2 fun z hz => hy z (hAB (a := ⟨z, hz.2⟩) hz.1))
    · exact fun hAB k hk => hAB hk
  have sf : Function.Surjective f := by
    rintro ⟨B, hB⟩
    refine ⟨⟨rows T (cols (keep T K) B), rows_closed T _⟩, Subtype.ext ?_⟩
    exact hB
  exact ⟨⟨Equiv.ofBijective f ⟨fun A B e => le_antisymm ((hf A B).mp e.le) ((hf B A).mp e.ge), sf⟩,
    fun {A B} => hf A B⟩, fun _ => rfl⟩

/-- The row `x` can be left out by the rule of the note: its set of columns is the intersection of the sets
of some other rows. (The intersection of no sets is the set of all columns.) -/
def Spare (T : X → Y → Prop) (x : X) : Prop := ∃ S : Set X, x ∉ S ∧ {y | T x y} = cols T S

/-- Assignment `table-of-your-own`, part 2 and note: a row whose set of columns is the intersection of the
sets of some other rows can be left out; the closed sets of rows keep their order. -/
theorem leave_out_row (T : X → Y → Prop) (x : X) (h : Spare T x) :
    ∃ e : ClosedRows T ≃o ClosedRows (keep T {x}ᶜ), ∀ A, (e A).1 = {k | k.1 ∈ A.1} := by
  refine keep_rows T _ fun z => ?_
  by_cases hz : z = x
  · subst hz
    obtain ⟨S, hS, e⟩ := h
    exact ⟨S, fun s hs he => hS (he ▸ hs), e⟩
  · exact ⟨{z}, Set.singleton_subset_iff.mpr hz, by simp [cols]⟩

/-- Assignment `table-of-your-own`, note: of equal rows one may keep only one. Here `K` contains, for each
row, a row that is equal to it. -/
theorem equal_rows (T : X → Y → Prop) (K : Set X) (h : ∀ x, ∃ k ∈ K, ∀ y, T x y ↔ T k y) :
    ∃ e : ClosedRows T ≃o ClosedRows (keep T K), ∀ A, (e A).1 = {k | k.1 ∈ A.1} :=
  keep_rows T K fun x => by
    obtain ⟨k, hk, e⟩ := h x
    exact ⟨{k}, Set.singleton_subset_iff.mpr hk, by simp [cols, e]⟩

/-- With finitely many different rows, the set of columns of each row is the intersection of the sets of some
rows that are not spare. -/
lemma from_kept [Finite X] (T : X → Y → Prop) (inj : ∀ x x', (∀ y, T x y ↔ T x' y) → x = x') (x : X) :
    ∃ S ⊆ {x | ¬ Spare T x}, {y | T x y} = cols T S := by
  -- by induction, beginning with the rows that have the most columns
  have wf : WellFounded fun a b : X => {y | T b y} ⊂ {y | T a y} :=
    @Finite.wellFounded_of_trans_of_irrefl X _ _ ⟨fun _ _ _ h k => k.trans h⟩ ⟨fun _ h => h.ne rfl⟩
  induction x using wf.induction with
  | _ x ih =>
    by_cases hx : Spare T x
    · obtain ⟨S, hS, e⟩ := hx
      have lt (s : X) (hs : s ∈ S) : {y | T x y} ⊂ {y | T s y} := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨fun y hy => ?_, fun h => hS ?_⟩
        · exact (e ▸ hy : y ∈ cols T S) s hs
        · exact inj x s (fun y => Set.ext_iff.mp h y) ▸ hs
      choose! U hU eU using fun s hs => ih s (lt s hs)
      refine ⟨⋃ s ∈ S, U s, Set.iUnion₂_subset hU, e.trans (Set.ext fun y => ?_)⟩
      constructor
      · intro hy u hu
        obtain ⟨s, hs, hu⟩ := Set.mem_iUnion₂.mp hu
        exact (eU s hs ▸ (hy s hs : y ∈ {y | T s y}) : y ∈ cols T (U s)) u hu
      · intro hy s hs
        have : y ∈ cols T (U s) := fun u hu => hy u (Set.mem_iUnion₂.mpr ⟨s, hs, hu⟩)
        rwa [← eU s hs] at this
    · exact ⟨{x}, Set.singleton_subset_iff.mpr hx, by simp [cols]⟩

/-- Assignment `table-of-your-own`, note: if there are finitely many rows and no two are equal, then all rows
whose set of columns is the intersection of the sets of some other rows can be left out together. -/
theorem leave_out_together [Finite X] (T : X → Y → Prop)
    (inj : ∀ x x', (∀ y, T x y ↔ T x' y) → x = x') :
    ∃ e : ClosedRows T ≃o ClosedRows (keep T {x | ¬ Spare T x}), ∀ A, (e A).1 = {k | k.1 ∈ A.1} :=
  keep_rows T _ (from_kept T inj)

/-- Assignment `table-of-your-own`, note: the same holds for columns. The closed sets of rows are even the
same sets if only the columns in `K` are kept, provided that the set of rows of each column is the
intersection of the sets of some columns in `K`. -/
theorem keep_columns (T : X → Y → Prop) (K : Set Y) (h : ∀ y, ∃ S ⊆ K, {x | T x y} = rows T S)
    (A : Set X) :
    rows (fun x (y : K) => T x y) (cols (fun x (y : K) => T x y) A) = A ↔ rows T (cols T A) = A := by
  have e : rows (fun x (y : K) => T x y) (cols (fun x (y : K) => T x y) A) = rows T (cols T A) := by
    refine Set.Subset.antisymm (fun x hx y hy => ?_) fun x hx y hy => hx y.1 hy
    obtain ⟨S, hS, e⟩ := h y
    have : x ∈ rows T S := fun s hs => hx ⟨s, hS hs⟩ fun a ha =>
      (e ▸ (hy a ha : a ∈ {x | T x y}) : a ∈ rows T S) s hs
    rwa [← e] at this
  rw [e]

/-- Assignment `table-of-your-own`, note: if there are finitely many columns and no two are equal, then all
columns whose set of rows is the intersection of the sets of some other columns can be left out together. -/
theorem leave_out_columns [Finite Y] (T : X → Y → Prop)
    (inj : ∀ y y', (∀ x, T x y ↔ T x y') → y = y') (A : Set X) :
    let K : Set Y := {y | ¬ Spare (fun y x => T x y) y}
    rows (fun x (y : K) => T x y) (cols (fun x (y : K) => T x y) A) = A ↔ rows T (cols T A) = A :=
  keep_columns T _ (from_kept (fun y x => T x y) inj) A

/-- Assignment `table-of-your-own`, note: in the table `x ≤ y` of a lattice a row can be left out if its
element is the supremum of the elements strictly below it, and a column if its element is the infimum of
those strictly above it. -/
theorem lattice_spare (L : Type u) [CompleteLattice L] :
    (∀ x : L, x = sSup (Set.Iio x) → Spare (fun x y : L => x ≤ y) x) ∧
    ∀ y : L, y = sInf (Set.Ioi y) → Spare (fun y x : L => x ≤ y) y := by
  refine ⟨fun x h => ⟨Set.Iio x, lt_irrefl x, Set.ext fun y => ?_⟩,
    fun y h => ⟨Set.Ioi y, lt_irrefl y, Set.ext fun x => ?_⟩⟩
  · change x ≤ y ↔ ∀ z < x, z ≤ y
    conv_lhs => rw [h]
    exact sSup_le_iff
  · change x ≤ y ↔ ∀ z > y, x ≤ z
    conv_lhs => rw [h]
    exact le_sInf_iff

end tables

end Arche.Drills.Claims.TwoOrders
