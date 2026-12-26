import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
# Binary linear codes: distance as weight, and the Hamming codes

Words of length `n` are functions `Fin n → ZMod 2`. The distance of two words and the weight of a
word are Mathlib's `hammingDist` and `hammingNorm`.
-/

namespace Arche.Lessons.PGroups.HammingCodes

/-- The words of length `n`. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The distances between two different codewords. -/
def distances {n : ℕ} (C : Set (Word n)) : Set ℕ :=
  {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ hammingDist u v = d}

/-- The weights of the non-zero codewords. -/
def weights {n : ℕ} (C : Set (Word n)) : Set ℕ :=
  {d | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = d}

/-- The minimum distance `d(C)`. -/
noncomputable def minDist {n : ℕ} (C : Set (Word n)) : ℕ := sInf (distances C)

variable {n : ℕ}

theorem add_self (v : Word n) : v + v = 0 := funext fun i => CharTwo.add_self_eq_zero (v i)

theorem neg_word (v : Word n) : -v = v := neg_eq_of_add_eq_zero_right (add_self v)

/-- The distance of two words is the weight of their sum. -/
theorem dist_eq (u v : Word n) : hammingDist u v = hammingNorm (u + v) := by
  rw [hammingDist_eq_hammingNorm, neg_word]

/-- The two sets of numbers agree. -/
theorem distances_eq_weights (C : AddSubgroup (Word n)) :
    distances (C : Set (Word n)) = weights (C : Set (Word n)) := by
  ext d
  constructor
  · rintro ⟨u, hu, v, hv, ne, rfl⟩
    refine ⟨u + v, C.add_mem hu hv, fun h => ne ?_, (dist_eq u v).symm⟩
    rw [eq_neg_of_add_eq_zero_left h, neg_word]
  · rintro ⟨c, hc, ne, rfl⟩
    exact ⟨c, hc, 0, C.zero_mem, ne, hammingDist_zero_right c⟩

/-- Certificate for
`grp.pgroups.linear-code-distance-is-weight.proof-translate-by-a-codeword`. A linear code is a
subgroup with at least two elements. -/
theorem translate_by_a_codeword (C : AddSubgroup (Word n)) (two : (C : Set (Word n)).Nontrivial) :
    IsLeast (distances (C : Set (Word n))) (minDist (C : Set (Word n))) ∧
    IsLeast (weights (C : Set (Word n))) (minDist (C : Set (Word n))) := by
  have ne : (distances (C : Set (Word n))).Nonempty := by
    obtain ⟨u, hu, v, hv, ne⟩ := two
    exact ⟨_, u, hu, v, hv, ne, rfl⟩
  have least : IsLeast (distances (C : Set (Word n))) (minDist (C : Set (Word n))) :=
    ⟨Nat.sInf_mem ne, fun _ h => Nat.sInf_le h⟩
  exact ⟨least, distances_eq_weights C ▸ least⟩

/-! ## The check matrix and the syndrome -/

/-- The number `k` in binary with `r` digits, the most significant digit first. -/
def binary (r k : ℕ) : Word r := fun i => if k.testBit (r - 1 - i) then 1 else 0

/-- The word `ε_i` with a single letter `1`. -/
def eps (i : Fin n) : Word n := Pi.single i 1

/-- The check matrix `M_r`. The index `k : Fin (2 ^ r - 1)` stands for the position `k + 1`. -/
def M (r : ℕ) : Matrix (Fin r) (Fin (2 ^ r - 1)) (ZMod 2) := fun i k => binary r (k + 1) i

/-- The syndrome map. -/
def syndrome (r : ℕ) (v : Word (2 ^ r - 1)) : Word r := (M r).mulVec v

theorem syndrome_add (r : ℕ) (u v : Word (2 ^ r - 1)) :
    syndrome r (u + v) = syndrome r u + syndrome r v := Matrix.mulVec_add _ _ _

/-- The syndrome map as a homomorphism. -/
def synHom (r : ℕ) : Word (2 ^ r - 1) →+ Word r := AddMonoidHom.mk' (syndrome r) (syndrome_add r)

/-- The Hamming code `H_r`. -/
def H (r : ℕ) : AddSubgroup (Word (2 ^ r - 1)) := (synHom r).ker

theorem mem_H {r : ℕ} {v : Word (2 ^ r - 1)} : v ∈ H r ↔ syndrome r v = 0 := Iff.rfl

theorem syndrome_eps {r : ℕ} (i : Fin (2 ^ r - 1)) : syndrome r (eps i) = binary r (i + 1) :=
  (M r).mulVec_single_one i

/-- Different numbers have different binary expansions. -/
theorem binary_injective {r a b : ℕ} (ha : a < 2 ^ r) (hb : b < 2 ^ r)
    (h : binary r a = binary r b) : a = b := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < r
  · have := congrFun h ⟨r - 1 - j, by omega⟩
    simp only [binary, show r - 1 - (r - 1 - j) = j by omega] at this
    cases h1 : a.testBit j <;> cases h2 : b.testBit j <;> simp [h1, h2] at this ⊢
  · have le : 2 ^ r ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le le), Nat.testBit_lt_two_pow (hb.trans_le le)]

theorem binary_zero (r : ℕ) : binary r 0 = 0 := by
  funext i; simp [binary]

theorem column_ne_zero {r : ℕ} (i : Fin (2 ^ r - 1)) : binary r (i + 1) ≠ 0 := fun h => by
  have := i.2
  have := binary_injective (by omega) (by omega) (h.trans (binary_zero r).symm)
  omega

theorem column_injective {r : ℕ} {i j : Fin (2 ^ r - 1)}
    (h : binary r (i + 1) = binary r (j + 1)) : i = j :=
  Fin.ext (by have := binary_injective (by omega) (by omega) h; omega)

/-- The powers of `2` give the standard basis. -/
theorem binary_two_pow {r : ℕ} (i : Fin r) : binary r (2 ^ (r - 1 - i : ℕ)) = Pi.single i 1 := by
  funext j
  rw [binary, Nat.testBit_two_pow, Pi.single_apply]
  congr 1
  simp only [decide_eq_true_eq, eq_iff_iff, Fin.ext_iff]
  omega

/-- The image contains a basis, so the syndrome map is onto. -/
theorem syndrome_surjective (r : ℕ) : Function.Surjective (synHom r) := by
  intro t
  have pos (i : Fin r) : 2 ^ (r - 1 - i : ℕ) - 1 < 2 ^ r - 1 := by
    have h1 : 2 ^ (r - 1 - i : ℕ) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
    have h2 : 0 < 2 ^ (r - 1 - i : ℕ) := by positivity
    omega
  have col (i : Fin r) : synHom r (eps ⟨_, pos i⟩) = Pi.single i 1 := by
    refine (syndrome_eps _).trans ?_
    rw [← binary_two_pow i]
    congr 1
    exact Nat.sub_add_cancel Nat.one_le_two_pow
  have mem : t ∈ (synHom r).range := by
    rw [← Finset.univ_sum_single t]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (t i) with h | h
    · rw [h, Pi.single_zero]; exact AddSubgroup.zero_mem _
    · rw [h]; exact ⟨_, col i⟩
  exact mem

/-- The first isomorphism theorem gives the number of codewords. -/
theorem card_H (r : ℕ) : Nat.card (H r) = 2 ^ (2 ^ r - 1 - r) := by
  have h := (H r).card_eq_card_quotient_mul_card_addSubgroup
  have e : Nat.card (Word (2 ^ r - 1) ⧸ H r) = Nat.card (Word r) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (synHom r)
      (syndrome_surjective r)).toEquiv
  rw [e] at h
  have c (m : ℕ) : Nat.card (Word m) = 2 ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [c, c] at h
  have le : r ≤ 2 ^ r - 1 := by have := Nat.lt_two_pow_self (n := r); omega
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ r by positivity) (h.symm.trans ?_)
  rw [← pow_add]; congr 1; omega

/-! ## The weights -/

/-- A word is the sum of the `ε_i` over the positions of its letters `1`. -/
theorem word_eq_sum (v : Word n) : v = ∑ i ∈ Finset.univ.filter (fun i => v i ≠ 0), eps i := by
  rw [Finset.sum_filter]
  conv_lhs => rw [← Finset.univ_sum_single v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (v i) with h | h <;> simp [h, eps]

/-- No non-zero codeword has weight `1` or `2`. -/
theorem three_le_weight {r : ℕ} {c : Word (2 ^ r - 1)} (hc : c ∈ H r) (ne : c ≠ 0) :
    3 ≤ hammingNorm c := by
  have sum := word_eq_sum c
  have card : hammingNorm c = (Finset.univ.filter (fun i => c i ≠ 0)).card := rfl
  rw [mem_H] at hc
  by_contra! lt
  have : hammingNorm c ≠ 0 := hammingNorm_ne_zero_iff.2 ne
  rcases (show hammingNorm c = 1 ∨ hammingNorm c = 2 by omega) with h | h <;> rw [card] at h
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
    rw [hi, Finset.sum_singleton] at sum
    rw [sum, syndrome_eps] at hc
    exact column_ne_zero i hc
  · obtain ⟨i, j, ij, hi⟩ := Finset.card_eq_two.1 h
    rw [hi, Finset.sum_pair ij] at sum
    rw [sum, syndrome_add, syndrome_eps, syndrome_eps] at hc
    exact ij (column_injective ((eq_neg_of_add_eq_zero_left hc).trans (neg_word _)))

/-- The codeword `ε_1 + ε_2 + ε_3`. -/
theorem exists_weight_three {r : ℕ} (hr : 2 ≤ r) :
    ∃ c ∈ H r, c ≠ 0 ∧ hammingNorm c = 3 := by
  have three : 3 ≤ 2 ^ r - 1 := by
    have : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  let i : Fin (2 ^ r - 1) := ⟨0, by omega⟩
  let j : Fin (2 ^ r - 1) := ⟨1, by omega⟩
  let k : Fin (2 ^ r - 1) := ⟨2, by omega⟩
  have ij : i ≠ j := fun h => absurd (congrArg Fin.val h) (by decide : (0 : ℕ) ≠ 1)
  have ik : i ≠ k := fun h => absurd (congrArg Fin.val h) (by decide : (0 : ℕ) ≠ 2)
  have jk : j ≠ k := fun h => absurd (congrArg Fin.val h) (by decide : (1 : ℕ) ≠ 2)
  have mem : eps i + eps j + eps k ∈ H r := by
    rw [mem_H, syndrome_add, syndrome_add, syndrome_eps, syndrome_eps, syndrome_eps]
    funext l
    change (if Nat.testBit 1 _ then (1 : ZMod 2) else 0) + (if Nat.testBit 2 _ then 1 else 0) +
      (if Nat.testBit 3 _ then 1 else 0) = 0
    rw [show (3 : ℕ) = 1 ^^^ 2 by decide, Nat.testBit_xor]
    cases Nat.testBit 1 (r - 1 - l) <;> cases Nat.testBit 2 (r - 1 - l) <;> decide
  have norm : hammingNorm (eps i + eps j + eps k) = 3 := by
    have : Finset.univ.filter (fun l => (eps i + eps j + eps k) l ≠ 0) = {i, j, k} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, eps, Pi.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : l = i
      · subst h1; simp [ij, ik]
      by_cases h2 : l = j
      · subst h2; simp [ij.symm, jk]
      by_cases h3 : l = k
      · subst h3; simp [ik.symm, jk.symm]
      simp [h1, h2, h3]
    change (Finset.univ.filter (fun l => (eps i + eps j + eps k) l ≠ 0)).card = 3
    rw [this, Finset.card_eq_three]
    exact ⟨i, j, k, ij, ik, jk, rfl⟩
  exact ⟨_, mem, hammingNorm_ne_zero_iff.1 (by rw [norm]; decide), norm⟩

theorem two_codewords {r : ℕ} (hr : 2 ≤ r) : (H r : Set (Word (2 ^ r - 1))).Nontrivial := by
  obtain ⟨c, hc, ne, -⟩ := exists_weight_three hr
  exact ⟨c, hc, 0, (H r).zero_mem, ne⟩

/-- Part 2. -/
theorem minDist_H {r : ℕ} (hr : 2 ≤ r) : minDist (H r : Set (Word (2 ^ r - 1))) = 3 := by
  refine (translate_by_a_codeword (H r) (two_codewords hr)).2.unique ⟨exists_weight_three hr, ?_⟩
  rintro _ ⟨c, hc, ne, rfl⟩
  exact three_le_weight hc ne

/-! ## Decoding -/

/-- Change the letter at position `i`. -/
def flip (v : Word n) (i : Fin n) : Word n := Function.update v i (v i + 1)

theorem flip_eq (v : Word n) (i : Fin n) : flip v i = v + eps i := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip, eps]
  · simp [flip, eps, h]

/-- A word that differs from `c` exactly at `i` is `c + ε_i`. -/
theorem eq_add_eps {c v : Word n} {i : Fin n} (h : ∀ j, v j ≠ c j ↔ j = i) : v = c + eps i := by
  funext j
  by_cases hj : j = i
  · subst hj
    have := (h j).2 rfl
    simp only [Pi.add_apply, eps, Pi.single_eq_same]
    exact (show ∀ a b : ZMod 2, a ≠ b → a = b + 1 by decide) _ _ this
  · simpa [eps, hj] using not_not.1 (mt (h j).1 hj)

/-- Every word is at distance at most `1` from exactly one codeword. -/
theorem perfect {r : ℕ} (v : Word (2 ^ r - 1)) : ∃! c, c ∈ H r ∧ hammingDist v c ≤ 1 := by
  have ex : ∃ c, c ∈ H r ∧ hammingDist v c ≤ 1 := by
    by_cases h : syndrome r v = 0
    · exact ⟨v, h, by simp⟩
    · -- the syndrome is a number between `1` and `2 ^ r - 1` in binary
      have inj : Function.Injective fun k : Fin (2 ^ r) => binary r k := fun a b e =>
        Fin.ext (binary_injective a.2 b.2 e)
      obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card _).2
        ⟨inj, by simp [ZMod.card]⟩).2 (syndrome r v)
      change binary r k = _ at hk
      have k0 : (k : ℕ) ≠ 0 := fun e => h (by rw [← hk, e, binary_zero])
      let i : Fin (2 ^ r - 1) := ⟨k - 1, by omega⟩
      refine ⟨v + eps i, ?_, ?_⟩
      · rw [mem_H, syndrome_add, syndrome_eps, ← hk, show (i : ℕ) + 1 = k by
          change (k : ℕ) - 1 + 1 = k; omega]
        exact add_self _
      · rw [dist_eq, ← add_assoc, add_self, zero_add]
        change (Finset.univ.filter (fun l => eps i l ≠ 0)).card ≤ 1
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        have (a) (ha : a ∈ Finset.univ.filter (fun l => eps i l ≠ 0)) : a = i := by
          by_contra ne
          exact (Finset.mem_filter.1 ha).2 (Pi.single_eq_of_ne ne _)
        rw [this a ha, this b hb]
  obtain ⟨c, hc, d⟩ := ex
  refine ⟨c, ⟨hc, d⟩, fun c' ⟨hc', d'⟩ => ?_⟩
  by_contra ne
  have h1 : 3 ≤ hammingDist c' c := by
    rw [dist_eq]
    refine three_le_weight ((H r).add_mem hc' hc) fun h => ne ?_
    rw [eq_neg_of_add_eq_zero_left h, neg_word]
  have h2 := hammingDist_triangle_left c' c v
  omega

/-- `H_2 = {000, 111}`. -/
theorem H_two (v : Word (2 ^ 2 - 1)) : v ∈ H 2 ↔ v = 0 ∨ v = 1 := by
  rw [mem_H]
  revert v
  unfold syndrome Matrix.mulVec dotProduct M binary
  decide

/-- The parameters for `r = 2, 3, 4, 5`. -/
theorem small_parameters :
    (2 ^ 2 - 1 = 3 ∧ Nat.card (H 2) = 2) ∧ (2 ^ 3 - 1 = 7 ∧ Nat.card (H 3) = 16) ∧
    (2 ^ 4 - 1 = 15 ∧ Nat.card (H 4) = 2048) ∧ (2 ^ 5 - 1 = 31 ∧ Nat.card (H 5) = 2 ^ 26) := by
  simp only [card_H]
  decide

/-- Certificate for `grp.pgroups.hamming-code.proof-syndrome-homomorphism`. -/
theorem syndrome_homomorphism :
    (∀ r : ℕ, 2 ≤ r →
    -- part 1
    ((∀ u v, syndrome r (u + v) = syndrome r u + syndrome r v) ∧
      Function.Surjective (syndrome r) ∧
      (∀ v, v ∈ H r ↔ syndrome r v = 0) ∧ (H r : Set (Word (2 ^ r - 1))).Nontrivial ∧
      Nat.card (H r) = 2 ^ (2 ^ r - 1 - r) ∧ 2 ^ r - 1 - r = 2 ^ r - r - 1) ∧
    -- part 2
    (IsLeast (distances (H r : Set (Word (2 ^ r - 1)))) 3 ∧
      minDist (H r : Set (Word (2 ^ r - 1))) = 3) ∧
    -- part 3
    (∀ c ∈ H r, ∀ (v : Word (2 ^ r - 1)) (i : Fin (2 ^ r - 1)), (∀ j, v j ≠ c j ↔ j = i) →
      syndrome r v = binary r (i + 1) ∧
      ∀ k : Fin (2 ^ r - 1), syndrome r v = binary r (k + 1) → flip v k = c) ∧
    -- the remarks after the theorem
    (∀ v, ∃! c, c ∈ H r ∧ hammingDist v c ≤ 1)) ∧
    ((2 ^ 2 - 1 = 3 ∧ Nat.card (H 2) = 2) ∧ (2 ^ 3 - 1 = 7 ∧ Nat.card (H 3) = 16) ∧
      (2 ^ 4 - 1 = 15 ∧ Nat.card (H 4) = 2048) ∧ (2 ^ 5 - 1 = 31 ∧ Nat.card (H 5) = 2 ^ 26)) ∧
    ∀ v, v ∈ H 2 ↔ v = 0 ∨ v = 1 := by
  refine ⟨fun r hr => ?_, small_parameters, H_two⟩
  have md := minDist_H hr
  refine ⟨⟨syndrome_add r, syndrome_surjective r, fun _ => mem_H, two_codewords hr, card_H r,
    Nat.sub_right_comm _ _ _⟩, ⟨md ▸ (translate_by_a_codeword (H r) (two_codewords hr)).1, md⟩,
    fun c hc v i h => ?_, perfect⟩
  have e := eq_add_eps h
  have s : syndrome r v = binary r (i + 1) := by
    rw [e, syndrome_add, mem_H.1 hc, zero_add, syndrome_eps]
  refine ⟨s, fun k hk => ?_⟩
  rw [← column_injective (s.symm.trans hk), flip_eq, e, add_assoc, add_self, add_zero]

end Arche.Lessons.PGroups.HammingCodes
