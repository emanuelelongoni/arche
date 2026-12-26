import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-!
# Five objects can compute an and

The theorem grp.layers.five-objects. A program is a list of triples; its value is the product in
the order of the list. Permutations are composed from right to left.
-/

namespace Arche.Lessons.Next.N2Solvable.FiveObjects
open Equiv Equiv.Perm

universe u

/-- A program over `G` for the switches in `ι`: a finite list of triples `(i, g, h)`. -/
abbrev Program (G : Type*) (ι : Type*) := List (ι × G × G)

section
variable {G : Type*} [Group G] {ι κ : Type*}

/-- The value for the positions `x`: the product, in the order of the list, of the elements `g` if
the switch `x i` is on and `h` if it is off. -/
def value (P : Program G ι) (x : ι → Bool) : G :=
  (P.map fun t => if x t.1 = true then t.2.1 else t.2.2).prod

@[simp] lemma value_nil (x : ι → Bool) : value ([] : Program G ι) x = 1 := rfl

@[simp] lemma value_cons (t : ι × G × G) (P : Program G ι) (x : ι → Bool) :
    value (t :: P) x = (if x t.1 = true then t.2.1 else t.2.2) * value P x := by
  simp [value]

/-- Programs run one after the other. -/
lemma value_append (P Q : Program G ι) (x : ι → Bool) :
    value (P ++ Q) x = value P x * value Q x := by
  simp [value]

/-- The reversed list with all elements replaced by their inverses. -/
def inverse (P : Program G ι) : Program G ι := (P.map fun t => (t.1, t.2.1⁻¹, t.2.2⁻¹)).reverse

/-- It has the inverse value for the same positions. -/
lemma value_inverse (P : Program G ι) (x : ι → Bool) : value (inverse P) x = (value P x)⁻¹ := by
  induction P with
  | nil => simp [inverse]
  | cons t P ih =>
    have e : inverse (t :: P) = inverse P ++ [(t.1, t.2.1⁻¹, t.2.2⁻¹)] := by simp [inverse]
    rw [e, value_append, ih, value_cons, value_cons, value_nil, mul_one, mul_inv_rev]
    split_ifs <;> rfl

/-- Run `P`, `Q`, `P⁻¹`, `Q⁻¹` one after the other. -/
def join (P Q : Program G ι) : Program G ι := P ++ Q ++ inverse P ++ inverse Q

lemma length_join (P Q : Program G ι) : (join P Q).length = 2 * (P.length + Q.length) := by
  simp only [join, inverse, List.length_append, List.length_reverse, List.length_map]; ring

lemma value_join (P Q : Program G ι) (x : ι → Bool) :
    value (join P Q) x = value P x * value Q x * (value P x)⁻¹ * (value Q x)⁻¹ := by
  simp only [join, value_append, value_inverse]

/-- The same program that reads other switches. -/
def relabel (f : ι → κ) (P : Program G ι) : Program G κ := P.map fun t => (f t.1, t.2)

omit [Group G] in
@[simp] lemma length_relabel (f : ι → κ) (P : Program G ι) :
    (relabel f P).length = P.length := by simp [relabel]

@[simp] lemma value_relabel (f : ι → κ) (P : Program G ι) (x : κ → Bool) :
    value (relabel f P) x = value P (x ∘ f) := by
  simp [value, relabel, Function.comp_def]
end

/-- The cycle `(a b c)`, for distinct letters. -/
def cyc {α : Type*} [DecidableEq α] (a b c : α) : Perm α := swap a b * swap b c

lemma cyc_three {α : Type*} [DecidableEq α] [Fintype α] {a b c : α} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : (cyc a b c).IsThreeCycle := by
  rw [cyc, swap_comm a b]; exact isThreeCycle_swap_mul_swap_same ab.symm bc ac

/-- The cited identity `(a b c) = [(a b d), (a c e)]`, point by point. -/
lemma identity {α : Type*} [DecidableEq α] {a b c d e : α} (h : [a, b, c, d, e].Nodup) :
    cyc a b c = cyc a b d * cyc a c e * (cyc a b d)⁻¹ * (cyc a c e)⁻¹ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  ext z
  simp only [cyc, mul_inv_rev, swap_inv, Perm.mul_apply]
  by_cases za : z = a
  · grind
  by_cases zb : z = b
  · grind
  by_cases zc : z = c
  · grind
  by_cases zd : z = d
  · grind
  by_cases ze : z = e
  · grind
  grind

/-- Step 2. A cycle of three letters of five is a commutator of two such cycles. -/
lemma cycle_commutator (σ : Perm (Fin 5)) (h : σ.IsThreeCycle) :
    ∃ α β : Perm (Fin 5), α.IsThreeCycle ∧ β.IsThreeCycle ∧ σ = α * β * α⁻¹ * β⁻¹ := by
  obtain ⟨a, ha⟩ : σ.supportFinset.Nonempty := by
    rw [← Finset.card_pos, h.card_supportFinset]; decide
  have e : σ = cyc a (σ a) (σ (σ a)) := (h.eq_swap_mul_swap_iff_mem_supportFinset).2 ha
  have nd := (h.nodup_iff_mem_supportFinset).2 ha
  -- the two other letters
  have others : ∀ a b c : Fin 5, [a, b, c].Nodup → ∃ d e, [a, b, c, d, e].Nodup := by decide
  obtain ⟨d, e', n⟩ := others _ _ _ nd
  refine ⟨cyc a (σ a) d, cyc a (σ (σ a)) e', ?_, ?_, e.trans (identity n)⟩
  all_goals
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
    exact cyc_three (by tauto) (by tauto) (by tauto)

/-- The same in `A₅`. -/
lemma cycle_commutator' (σ : alternatingGroup (Fin 5)) (h : (σ : Perm (Fin 5)).IsThreeCycle) :
    ∃ α β : alternatingGroup (Fin 5), (α : Perm (Fin 5)).IsThreeCycle ∧
      (β : Perm (Fin 5)).IsThreeCycle ∧ σ = α * β * α⁻¹ * β⁻¹ := by
  obtain ⟨α, β, hα, hβ, e⟩ := cycle_commutator σ h
  exact ⟨⟨α, hα.mem_alternatingGroup⟩, ⟨β, hβ.mem_alternatingGroup⟩, hα, hβ, Subtype.ext e⟩

/-- The value of `P` is `s` if all switches are on, and `e` otherwise. -/
def ComputesAnd {G : Type*} [Group G] {n : ℕ} (P : Program G (Fin n)) (s : G) : Prop :=
  ∀ x : Fin n → Bool, ((∀ i, x i = true) → value P x = s) ∧ ((∃ i, x i = false) → value P x = 1)

/-- The first and the second half of `2 ^ (k + 1)` switches. -/
def first (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) := ⟨i, by have := i.2; rw [pow_succ]; omega⟩

@[inherit_doc first]
def second (k : ℕ) (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i, by have := i.2; rw [pow_succ]; omega⟩

lemma halves (k : ℕ) (i : Fin (2 ^ (k + 1))) : (∃ j, first k j = i) ∨ ∃ j, second k j = i := by
  by_cases h : (i : ℕ) < 2 ^ k
  · exact Or.inl ⟨⟨i, h⟩, rfl⟩
  · have := i.2.trans_eq (pow_succ 2 k)
    exact Or.inr ⟨⟨i - 2 ^ k, by omega⟩, Fin.ext (by simp only [second]; omega)⟩

/-- Steps 1 and 2, part (a). -/
theorem power_of_two (k : ℕ) : ∀ σ : alternatingGroup (Fin 5), (σ : Perm (Fin 5)).IsThreeCycle →
    ∃ P : Program (alternatingGroup (Fin 5)) (Fin (2 ^ k)), P.length = 4 ^ k ∧ ComputesAnd P σ := by
  induction k with
  | zero =>
    -- Step 1: the program with one triple
    intro σ _
    refine ⟨[(⟨0, by simp⟩, σ, 1)], by simp, fun x => ⟨fun h => by simp [h], ?_⟩⟩
    rintro ⟨i, hi⟩
    have : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this ⊢)
    subst this
    rw [value_cons, hi]
    simp
  | succ k ih =>
    intro σ hσ
    obtain ⟨α, β, hα, hβ, e⟩ := cycle_commutator' σ hσ
    obtain ⟨P, lP, cP⟩ := ih α hα
    obtain ⟨Q, lQ, cQ⟩ := ih β hβ
    refine ⟨join (relabel (first k) P) (relabel (second k) Q), ?_, fun x => ⟨fun h => ?_, ?_⟩⟩
    · rw [length_join, length_relabel, length_relabel, lP, lQ, pow_succ]; ring
    · rw [value_join, value_relabel, value_relabel, (cP (x ∘ first k)).1 fun i => h _,
        (cQ (x ∘ second k)).1 fun i => h _, ← e]
    · rintro ⟨i, hi⟩
      rw [value_join, value_relabel, value_relabel]
      rcases halves k i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [(cP (x ∘ first k)).2 ⟨j, hi⟩]; group
      · rw [(cQ (x ∘ second k)).2 ⟨j, hi⟩]; group

/-- Step 3. The smallest `k` with `2 ^ k ≥ n` has `2 ^ k < 2 n`. -/
lemma smallest_power {n : ℕ} (hn : 1 ≤ n) : ∃ k, n ≤ 2 ^ k ∧ 2 ^ k < 2 * n := by
  have ex : ∃ k, n ≤ 2 ^ k := ⟨n, Nat.lt_two_pow_self.le⟩
  classical
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  rcases hk : Nat.find ex with _ | k
  · omega
  · have := Nat.find_min ex (m := k) (by omega)
    rw [pow_succ]; omega

/-- Step 3, part (b): the switches after the `n`th one are copies of the first. -/
theorem any_number {n : ℕ} (hn : 1 ≤ n) (σ : alternatingGroup (Fin 5))
    (hσ : (σ : Perm (Fin 5)).IsThreeCycle) :
    ∃ P : Program (alternatingGroup (Fin 5)) (Fin n), P.length < 4 * n ^ 2 ∧ ComputesAnd P σ := by
  obtain ⟨k, hk, hk'⟩ := smallest_power hn
  obtain ⟨P, lP, cP⟩ := power_of_two k σ hσ
  let f : Fin (2 ^ k) → Fin n := fun i => if h : (i : ℕ) < n then ⟨i, h⟩ else ⟨0, hn⟩
  refine ⟨relabel f P, ?_, fun x => ⟨fun h => ?_, ?_⟩⟩
  · rw [length_relabel, lP, show 4 = 2 ^ 2 from rfl, ← pow_mul, mul_comm 2 k, pow_mul]
    nlinarith
  · rw [value_relabel]; exact (cP _).1 fun i => h _
  · rintro ⟨i, hi⟩
    rw [value_relabel]
    refine (cP _).2 ⟨⟨i, i.2.trans_le hk⟩, ?_⟩
    simpa [f] using hi

section
variable {G : Type u} [CommGroup G]

/-- The product of the factors that belong to the switch `i`, in the position `b`. -/
def part (P : Program G (Fin 2)) (i : Fin 2) (b : Bool) : G :=
  value (P.filter fun t => t.1 = i) fun _ => b

/-- Step 4. In a commutative group the factors may be sorted by the switch. -/
lemma sorted (P : Program G (Fin 2)) (x : Fin 2 → Bool) :
    value P x = part P 0 (x 0) * part P 1 (x 1) := by
  induction P with
  | nil => simp [part]
  | cons t P ih =>
    obtain ⟨i, g, h⟩ := t
    rw [value_cons, ih]
    fin_cases i
    · simp [part, mul_assoc]
    · simp [part, mul_left_comm]

/-- Step 4, part (c). -/
theorem commutative (P : Program G (Fin 2))
    (h : ∀ x : Fin 2 → Bool, (∃ i, x i = false) → value P x = 1) :
    value P (fun _ => true) = 1 := by
  have h10 := h ![true, false] ⟨1, rfl⟩
  have h01 := h ![false, true] ⟨0, rfl⟩
  have h00 := h ![false, false] ⟨0, rfl⟩
  have key : (part P 0 true * part P 1 true) * (part P 0 false * part P 1 false) =
      (part P 0 true * part P 1 false) * (part P 0 false * part P 1 true) := by
    rw [mul_mul_mul_comm, mul_comm (part P 1 true), ← mul_mul_mul_comm]
  rw [sorted] at h10 h01 h00 ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h01 h00
  rwa [h10, h01, h00, mul_one, mul_one] at key
end

/-- Atom: `grp.layers.five-objects.proof`. Parts (a), (b) and (c). -/
theorem five_objects :
    (∀ (k n : ℕ), n = 2 ^ k → ∀ σ : alternatingGroup (Fin 5), (σ : Perm (Fin 5)).IsThreeCycle →
      ∃ P : Program (alternatingGroup (Fin 5)) (Fin n),
        P.length = 4 ^ k ∧ 4 ^ k = n ^ 2 ∧ ComputesAnd P σ) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ σ : alternatingGroup (Fin 5), (σ : Perm (Fin 5)).IsThreeCycle →
      ∃ P : Program (alternatingGroup (Fin 5)) (Fin n), P.length < 4 * n ^ 2 ∧ ComputesAnd P σ) ∧
    (∀ (G : Type u) [CommGroup G] (P : Program G (Fin 2)),
      (∀ x : Fin 2 → Bool, (∃ i, x i = false) → value P x = 1) →
        value P (fun _ => true) = 1) := by
  refine ⟨?_, fun n hn σ hσ => any_number hn σ hσ, fun G _ P h => commutative P h⟩
  rintro k _ rfl σ hσ
  obtain ⟨P, lP, cP⟩ := power_of_two k σ hσ
  exact ⟨P, lP, by rw [← pow_mul, mul_comm, pow_mul]; norm_num, cP⟩

end Arche.Lessons.Next.N2Solvable.FiveObjects
