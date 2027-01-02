import Arche.Lessons.FiniteChance.Entropy

/-!
# Send only what is new, without knowing what is new

The lists are the elements of `Fin n → ZMod 2`. Chances, entropies and conditional entropies are those
of `FiniteChance.Entropy`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.KnownToReceiver
open Finset Real
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Entropy
open scoped Classical

/-- The lists of `n` elements of `𝔽₂`. -/
abbrev V (n : ℕ) := Fin n → ZMod 2

variable {n r : ℕ}

/-- At most one entry is `1`. -/
def Few (e : V n) : Prop := #(univ.filter fun i => e i = 1) ≤ 1

/-- The list without `1`, or the list with its only `1` at the place `i`. -/
def mark : Option (Fin n) → V n
  | none => 0
  | some i => Pi.single i 1

lemma zmod_two : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide

lemma few_iff (e : V n) : Few e ↔ ∃ o, mark o = e := by
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
    · refine ⟨none, funext fun i => (zmod_two _ fun c => ?_).symm⟩
      simpa [c] using (card_eq_zero.mp h).le (mem_filter.mpr ⟨mem_univ i, c⟩)
    · obtain ⟨i, hi⟩ := card_eq_one.mp h
      have m (j : Fin n) : e j = 1 ↔ j = i := by
        simpa using Finset.ext_iff.mp hi j
      refine ⟨some i, funext fun j => ?_⟩
      by_cases c : j = i
      · subst c; simp [mark, (m j).mpr rfl]
      · simp [mark, c, zmod_two _ (mt (m j).mp c)]
  · rintro ⟨_ | i, rfl⟩
    · simp [Few, mark]
    · refine card_le_one.mpr fun a ha b hb => ?_
      have k (j : Fin n) (hj : j ∈ univ.filter fun j => mark (some i) j = 1) : j = i := by
        by_contra c
        have := (mem_filter.mp hj).2
        simp [mark, c] at this
      rw [k a ha, k b hb]

lemma mark_injective : Function.Injective (mark : Option (Fin n) → V n) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · simpa [mark] using congrFun h j
  · simpa [mark] using congrFun h i
  · by_contra c
    have : i ≠ j := fun e => c (congrArg some e)
    simpa [mark, this] using congrFun h i

/-- There are `n + 1` lists with at most one entry `1`. -/
lemma card_few : #(univ.filter fun e : V n => Few e) = n + 1 := by
  have : (univ.filter fun e : V n => Few e) = univ.image mark := by
    ext e; simp [few_iff]
  rw [this, card_image_of_injective _ mark_injective, card_univ, Fintype.card_option,
    Fintype.card_fin]

/-- `Y` is uniformly distributed on all lists, `E` is uniformly distributed on the `n + 1` lists with
at most one entry `1`, and the two are independent. -/
structure Model {Ω : Type} [Fintype Ω] (p : Law Ω) (Y E : Ω → V n) : Prop where
  receiver : ∀ y, mass p Y y = ((2 : ℝ) ^ n)⁻¹
  change : ∀ e, mass p E e = if Few e then ((n : ℝ) + 1)⁻¹ else 0
  indep : ∀ e y, mass p (pair E Y) (e, y) = mass p E e * mass p Y y

/-- There are such variables for every `n`. -/
lemma model_exists (n : ℕ) : ∃ p : Law (V n × V n), Model p Prod.fst Prod.snd := by
  have t : ∑ e : V n, (if Few e then ((n : ℝ) + 1)⁻¹ else 0) = 1 := by
    rw [← sum_filter, sum_const, card_few, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  have u : ∑ _y : V n, ((2 : ℝ) ^ n)⁻¹ = 1 := by simp [ZMod.card]
  let p : Law (V n × V n) := {
    w := fun z => ((2 : ℝ) ^ n)⁻¹ * if Few z.2 then ((n : ℝ) + 1)⁻¹ else 0
    pos := fun z => by split_ifs <;> positivity
    total := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, t, mul_one, u] }
  have a (y : V n) : mass p Prod.fst y = ((2 : ℝ) ^ n)⁻¹ := by
    simp only [mass, p, Fintype.sum_prod_type]
    rw [sum_eq_single y (fun b _ ne => by simp [ne]) (by simp)]
    simp only [ite_true, ← mul_sum, t, mul_one]
  have b (e : V n) : mass p Prod.snd e = if Few e then ((n : ℝ) + 1)⁻¹ else 0 := by
    simp only [mass, p, Fintype.sum_prod_type, sum_ite_eq', mem_univ, ite_true]
    have k := congrArg (· * if Few e then ((n : ℝ) + 1)⁻¹ else 0) u
    simp only [sum_mul, one_mul] at k
    exact k
  refine ⟨p, a, b, fun e y => ?_⟩
  rw [a, b, mul_comm, mass, sum_eq_single (y, e)]
  · simp [pair, p]
  · rintro ⟨y', e'⟩ _ ne
    refine ite_eq_right fun c => ne ?_
    simp only [pair, Prod.mk.injEq] at c
    rw [c.1, c.2]
  · simp

variable {Ω : Type} [Fintype Ω] {p : Law Ω} {Y E : Ω → V n}

lemma log_pow_two (k : ℕ) : log (((2 ^ k : ℕ) : ℝ)) / log 2 = k := by
  push_cast; rw [log_pow, mul_div_cancel_right₀ _ two.ne']

/-- A uniformly distributed list has the entropy `n`. -/
lemma uniform_entropy {Z : Ω → V n} (h : ∀ z, mass p Z z = ((2 : ℝ) ^ n)⁻¹) : H p Z = n := by
  have c : Fintype.card (V n) = 2 ^ n := by simp [ZMod.card]
  rw [(bounds p Z).2.2.mpr (funext fun z => by rw [h]; simp only [uniform, c]; push_cast; rfl), c,
    log_pow_two]

/-- Step 1: for each value `e` of `E` the element `Y + e` is uniformly distributed. -/
lemma sum_uniform (h : Model p Y E) (x : V n) :
    mass p (fun ω => Y ω + E ω) x = ((2 : ℝ) ^ n)⁻¹ := by
  have s : mass p (fun ω => Y ω + E ω) x = ∑ e, mass p (pair E Y) (e, x - e) := by
    simp only [mass]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_eq_single (E ω) ?_ (by simp)]
    · simp [pair, eq_sub_iff_add_eq]
    · exact fun e _ ne => ite_eq_right fun c => ne (congrArg Prod.fst c).symm
  simp_rw [s, h.indep, h.receiver, ← sum_mul]
  have t : ∑ e, mass p E e = 1 := (law p E).total
  rw [t, one_mul]

/-- Step 1: the pair arises from `(E, Y)` by a bijection, and it has `2 ^ (n + r)` values with the same
chance. -/
lemma pair_entropy (h : Model p Y E) (hn : n + 1 = 2 ^ r) :
    H p (pair (fun ω => Y ω + E ω) Y) = n + r := by
  have b : H p (pair (fun ω => Y ω + E ω) Y) = H p (pair E Y) := by
    refine same p _ _ fun i j => ?_
    simp only [pair, Prod.mk.injEq]
    constructor <;> rintro ⟨a, b⟩ <;> refine ⟨?_, b⟩
    · rwa [b, add_right_inj] at a
    · rw [a, b]
  have m (z : V n × V n) : mass p (pair E Y) z =
      if Few z.1 then ((n : ℝ) + 1)⁻¹ * ((2 : ℝ) ^ n)⁻¹ else 0 := by
    rw [← Prod.mk.eta (p := z), h.indep, h.receiver, h.change]; split_ifs <;> simp
  have s : supp p (pair E Y) = (univ.filter fun e : V n => Few e) ×ˢ univ := by
    ext z
    simp only [supp, mem_filter, mem_univ, true_and, mem_product, and_true, m]
    split_ifs with c
    · exact iff_of_true (by positivity) c
    · exact iff_of_false (lt_irrefl _) c
  have c : #(supp p (pair E Y)) = 2 ^ (n + r) := by
    rw [s, card_product, card_few, card_univ, hn, pow_add]; simp [ZMod.card, mul_comm]
  rw [b, (supportBound p (pair E Y) _ c.le).2.2.mpr ⟨c, fun z hz => ?_⟩, log_pow_two]
  · push_cast; rfl
  · rw [s] at hz
    have : ((n : ℝ) + 1) = 2 ^ r := by exact_mod_cast hn
    rw [m, ite_eq_left (mem_filter.mp (mem_product.mp hz).1).2, this]
    push_cast
    rw [pow_add, mul_inv, mul_comm]

/-- Every list `y + e` with at most one entry `1` in `e` occurs together with `y`. -/
lemma occurs (h : Model p Y E) (e y : V n) (few : Few e) :
    ∃ ω, 0 < p.w ω ∧ Y ω = y ∧ Y ω + E ω = y + e := by
  have pos : 0 < mass p (pair E Y) (e, y) := by
    rw [h.indep, h.receiver, h.change, ite_eq_left few]; positivity
  obtain ⟨ω, _, hω⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
    (g := fun ω => if pair E Y ω = (e, y) then p.w ω else 0)
    (by rw [sum_const_zero]; unfold mass at pos; convert pos)
  by_cases c : pair E Y ω = (e, y)
  · rw [ite_eq_left c] at hω
    simp only [pair, Prod.mk.injEq] at c
    exact ⟨ω, hω, c.2, by rw [c.1, c.2]⟩
  · rw [ite_eq_right c] at hω; exact absurd hω (lt_irrefl _)

/-- What occurs has at most one entry `1` in `E`. -/
lemma only_few (h : Model p Y E) {ω : Ω} (hω : 0 < p.w ω) : Few (E ω) := by
  by_contra c
  have := atom p E ω hω
  rw [h.change, ite_eq_right c] at this
  exact lt_irrefl _ this

/-- Step 2: the sum of the numbers of the marked places. The places are numbered by the elements of
`𝔽₂ ^ r` other than `0`. -/
lemma message (hn : n + 1 = 2 ^ r) : ∃ (s : V n → V r) (g : V r → V n → V n),
    ∀ y e, Few e → g (s (y + e)) y = y + e := by
  have c : Fintype.card (Fin n) = Fintype.card {v : V r // v ≠ 0} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [ZMod.card, ← hn]
  let h : Fin n ≃ {v : V r // v ≠ 0} := Fintype.equivOfCardEq c
  let s : V n → V r := fun x => ∑ i, x i • (h i).1
  have add (x y : V n) : s (x + y) = s x + s y := by simp [s, add_smul, sum_add_distrib]
  -- the `n + 1` values of `s` at the possible `E` are all different
  have at_mark (o : Option (Fin n)) : s (mark o) = o.elim 0 fun i => (h i).1 := by
    cases o with
    | none => simp [s, mark]
    | some i =>
      simp only [s, mark, Option.elim]
      rw [sum_eq_single i (fun j _ ne => by simp [ne]) (by simp)]
      simp
  have differ : Function.Injective fun o : Option (Fin n) => s (mark o) := by
    intro a b e
    simp only [at_mark] at e
    cases a <;> cases b <;> simp only [Option.elim] at e
    · rfl
    · exact ((h _).2 e.symm).elim
    · exact ((h _).2 e).elim
    · exact congrArg some (h.injective (Subtype.ext e))
  -- the receiver computes `s(X) + s(Y) = s(E)` and finds `E`
  refine ⟨s, fun m y => y + mark (Function.invFun (fun o => s (mark o)) (m + s y)), ?_⟩
  intro y e few
  obtain ⟨o, rfl⟩ := (few_iff e).mp few
  have twice : s y + s y = 0 := funext fun i => CharTwo.add_self_eq_zero (s y i)
  have : s (y + mark o) + s y = s (mark o) := by
    rw [add, add_right_comm, twice, zero_add]
  simp only [this]
  rw [Function.leftInverse_invFun differ o]

/-- prob.entropy.known-to-receiver.proof. Here `n = 2 ^ r - 1` and `X = Y + E`; the case
`r = 0` is allowed too. "In every case" means
for every result with a positive chance.
(a) `H(X) = n` and `H(X | Y) = r`. (b) A message `s(X)` in `𝔽₂ ^ r` is enough for the owner of `Y`.
(c) Fewer than `2 ^ r` messages are not enough, even if the sender knows `Y`. -/
theorem known_to_receiver (hn : n = 2 ^ r - 1) (h : Model p Y E) :
    (H p (fun ω => Y ω + E ω) = n ∧ C p (fun ω => Y ω + E ω) Y = r) ∧
    (∃ (s : V n → V r) (g : V r × V n → V n),
      ∀ ω, 0 < p.w ω → g (s (Y ω + E ω), Y ω) = Y ω + E ω) ∧
    ∀ (M : Type) [Fintype M] (t : V n × V n → M) (g : M × V n → V n),
      (∀ ω, 0 < p.w ω → g (t (Y ω + E ω, Y ω), Y ω) = Y ω + E ω) → 2 ^ r ≤ Fintype.card M := by
  have hn' : n + 1 = 2 ^ r := by have := Nat.one_le_two_pow (n := r); omega
  refine ⟨⟨uniform_entropy (sum_uniform h), ?_⟩, ?_, ?_⟩
  · rw [C, pair_entropy h hn', uniform_entropy h.receiver]; ring
  · obtain ⟨s, g, k⟩ := message hn'
    exact ⟨s, fun z => g z.1 z.2, fun ω hω => k _ _ (only_few h hω)⟩
  · intro M _ t g k
    -- Step 3: take the value `0` of `Y`; the `n + 1` possible values of `X` need different messages
    have good (e : V n) (few : Few e) : g (t (0 + e, 0), 0) = 0 + e := by
      obtain ⟨ω, hω, a, b⟩ := occurs h e 0 few
      have := k ω hω
      rwa [b, a] at this
    have inj : Set.InjOn (fun e : V n => t (0 + e, 0)) (univ.filter fun e : V n => Few e) := by
      intro a ha b hb eq
      have ga := good a (mem_filter.mp ha).2
      have gb := good b (mem_filter.mp hb).2
      simp only at eq
      rw [eq, gb] at ga
      exact (add_left_cancel ga).symm
    rw [← hn', ← card_few, ← card_univ]
    exact card_le_card_of_injOn _ (fun _ _ => mem_univ _) inj

end Arche.Lessons.Next.N12Entropy.KnownToReceiver
