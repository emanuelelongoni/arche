import Mathlib

namespace Arche.Lessons.Reciprocity.MinusOne
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

private lemma criterion (p : ℕ) [Fact p.Prime] :
    legendreSym p (-1) = 1 ↔ IsSquare (-1 : ZMod p) := by
  simpa using (legendreSym.eq_one_iff p (a := -1) (by simp))

/-- nt.reciprocity.minus-one.proof-by-eulers-criterion -/
theorem byEuler (ho : Odd p) :
    legendreSym p (-1) = (-1) ^ ((p - 1) / 2) ∧
    (IsSquare (-1 : ZMod p) ↔ p % 4 = 1) := by
  have he := Nat.odd_iff.mp ho
  have hp2 := hp.out.two_le
  have : Fact (2 < p) := ⟨by omega⟩
  have h := legendreSym.eq_pow p (-1)
  rw [Int.cast_neg, Int.cast_one, show p / 2 = (p - 1) / 2 by omega] at h
  -- Step 1. Lift equality of the signs.
  have formula : legendreSym p (-1) = (-1) ^ ((p - 1) / 2) := by
    rcases legendreSym.eq_one_or_neg_one p (a := -1) (by simp) with e | e <;>
      rw [e] at h ⊢
    · exact ((neg_one_pow_eq_one_iff_even ZMod.neg_one_ne_one).mp
        (by simpa using h.symm : (-1 : ZMod p) ^ ((p - 1) / 2) = 1)).neg_one_pow.symm
    · refine (Nat.not_even_iff_odd.mp ?_).neg_one_pow.symm
      intro ev
      rw [ev.neg_one_pow] at h
      exact ZMod.neg_one_ne_one (by simpa using h : (-1 : ZMod p) = 1)
  -- Step 2.
  refine ⟨formula, ?_⟩
  rw [← criterion, formula, neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1),
    Nat.even_iff]
  omega

/-- nt.reciprocity.minus-one.proof-an-involution-on-pairs -/
theorem byPairs (ho : Odd p) :
    (IsSquare (-1 : ZMod p) ↔ p % 4 = 1) ∧
    legendreSym p (-1) = (-1) ^ ((p - 1) / 2) := by
  classical
  have he := Nat.odd_iff.mp ho
  have hp2 := hp.out.two_le
  have : Fact (2 < p) := ⟨by omega⟩
  let U := (univ : Finset (ZMod p)).erase 0
  let S := U.image (fun x => x ^ 2)
  have mem (x : ZMod p) : x ∈ U ↔ x ≠ 0 := by simp [U]
  have label (y : ZMod p) : y ∈ S ↔ y ≠ 0 ∧ IsSquare y := by
    simp only [S, mem_image, mem, isSquare_iff_exists_sq]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨pow_ne_zero _ hx, x, rfl⟩
    · rintro ⟨ne,x,rfl⟩
      exact ⟨x, by intro e; simp [e] at ne, rfl⟩
  -- A label has exactly the two representatives x and -x.
  have size : S.card = (p - 1) / 2 := by
    have cnt := card_eq_sum_card_fiberwise (s := U) (t := S) (f := fun x => x ^ 2)
      (fun x hx => mem_image_of_mem _ hx)
    have fiber : ∀ y ∈ S, #{x ∈ U | x ^ 2 = y} = 2 := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have nz := (mem x).mp hx
      have eq : {b ∈ U | b ^ 2 = x ^ 2} = {x,-x} := by
        ext b
        simp only [mem_filter, mem, sq_eq_sq_iff_eq_or_eq_neg, mem_insert, mem_singleton]
        exact and_iff_right_of_imp (by rintro (rfl|rfl) <;> simp [nz])
      rw [eq, card_pair (ZMod.ne_neg_self ho nz)]
    rw [sum_congr rfl fiber, sum_const, smul_eq_mul] at cnt
    have cu : U.card = p - 1 := by simp [U, ZMod.card]
    omega
  have invS (y : ZMod p) (hy : y ∈ S) : y⁻¹ ∈ S := by
    obtain ⟨ne,sq⟩ := (label y).mp hy
    exact (label _).mpr ⟨inv_ne_zero ne, sq.inv⟩
  -- Step 1. Fixed labels are 1 and, when represented, -1.
  let F := S.filter fun y => y⁻¹ = y
  have fixed (y : ZMod p) : y ∈ F ↔ y = 1 ∨ y = -1 ∧ IsSquare (-1 : ZMod p) := by
    simp only [F, mem_filter, label]
    constructor
    · rintro ⟨⟨ne,sq⟩,e⟩
      have h : y ^ 2 = 1 ^ 2 := by simpa only [e, pow_two, one_mul] using inv_mul_cancel₀ ne
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h,h ▸ sq⟩
    · rintro (rfl|⟨rfl,s⟩) <;> simp [*]
  have num : F.card = if IsSquare (-1 : ZMod p) then 2 else 1 := by
    split_ifs with h
    · have eq : F = {1,-1} := by ext; simp [fixed, h]
      rw [eq, card_pair (Ne.symm ZMod.neg_one_ne_one)]
    · have eq : F = {1} := by ext; simp [fixed, h]
      rw [eq, card_singleton]
  -- Step 2. On nonfixed labels each exchanged pair contributes two signs.
  have even : Even (S.filter fun y => ¬ y⁻¹ = y).card := by
    rw [← neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1), ← prod_const]
    refine prod_involution (fun y _ => y⁻¹) ?_ ?_ ?_ ?_
    · simp
    · exact fun _ h _ => (mem_filter.mp h).2
    · intro y h
      obtain ⟨hy,ne⟩ := mem_filter.mp h
      rw [mem_filter, inv_inv]
      exact ⟨invS _ hy, Ne.symm ne⟩
    · simp
  have total := card_filter_add_card_filter_not (s := S) (fun y => y⁻¹ = y)
  rw [← show F = S.filter (fun y => y⁻¹ = y) from rfl, num, size] at total
  rw [Nat.even_iff] at even
  have parity : IsSquare (-1 : ZMod p) ↔ Even ((p - 1) / 2) := by
    rw [Nat.even_iff]
    split_ifs at total <;> grind
  -- Step 3.
  refine ⟨by rw [parity, Nat.even_iff]; omega, ?_⟩
  by_cases h : IsSquare (-1 : ZMod p)
  · rw [(criterion p).mpr h, (parity.mp h).neg_one_pow]
  · rw [(Nat.not_even_iff_odd.mp (mt parity.mpr h)).neg_one_pow]
    exact (legendreSym.eq_neg_one_iff p).mpr (by simpa)

end Arche.Lessons.Reciprocity.MinusOne
