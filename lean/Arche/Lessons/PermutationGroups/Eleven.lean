import Arche.Lessons.PermutationGroups.BurnsideDegree
import Mathlib.Data.Fintype.CardEmbedding

/-! Transitive groups on eleven points. -/

namespace Arche.Lessons.PermutationGroups.Eleven

open MulAction Equiv

section TwoTransitive

/-- Step 1. The order of a 2-transitive group is `n (n - 1)` times the order of the subgroup `S`
that fixes two given different points, so it is divisible by `n (n - 1)`. -/
lemma card_eq {G X : Type*} [Group G] [MulAction G X] [Finite X]
    [two : IsMultiplyPretransitive G X 2] {x y : X} (hxy : x ≠ y) :
    ∃ S : Subgroup G, (∀ g, g ∈ S ↔ g • x = x ∧ g • y = y) ∧
      Nat.card G = Nat.card S * (Nat.card X * (Nat.card X - 1)) := by
  have := Fintype.ofFinite X
  let f : Fin 2 ↪ X := ⟨![x, y], by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hxy, hxy.symm]⟩
  refine ⟨stabilizer G f, fun g => ?_, ?_⟩
  · rw [mem_stabilizer_iff]
    constructor
    · exact fun h => ⟨DFunLike.congr_fun h 0, DFunLike.congr_fun h 1⟩
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i
      · exact h0
      · exact h1
  · rw [← Subgroup.card_mul_index (stabilizer G f), index_stabilizer_of_transitive,
      Nat.card_eq_fintype_card (α := Fin 2 ↪ X), Fintype.card_embedding_eq, Fintype.card_fin,
      Nat.card_eq_fintype_card (α := X), Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm
        (Fintype.card X - 1)]

end TwoTransitive

section Affine
variable {p : ℕ} [hp : Fact p.Prime]

/-- The group of all maps `x ↦ a x + b` with `a ∈ D`. -/
def affineGroup (D : Subgroup (ZMod p)ˣ) : Subgroup (Perm (ZMod p)) where
  carrier := {π | ∃ a ∈ D, ∃ b : ZMod p, ∀ x, π x = a * x + b}
  one_mem' := ⟨1, D.one_mem, 0, fun x => by simp⟩
  mul_mem' := by
    rintro π ρ ⟨a, ha, b, h⟩ ⟨c, hc, d, k⟩
    exact ⟨a * c, D.mul_mem ha hc, a * d + b, fun x => by
      rw [Perm.mul_apply, h, k]; push_cast; ring⟩
  inv_mem' := by
    rintro π ⟨a, ha, b, h⟩
    refine ⟨a⁻¹, D.inv_mem ha, -((a⁻¹ : (ZMod p)ˣ) * b), fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq, h, mul_add, mul_neg, ← mul_assoc, ← mul_assoc, a.mul_inv]
    ring

lemma affine_transitive (D : Subgroup (ZMod p)ˣ) :
    IsPretransitive (affineGroup D) (ZMod p) :=
  ⟨fun x y => ⟨⟨Equiv.addRight (y - x), 1, D.one_mem, y - x, fun z => by simp⟩, by
    change x + (y - x) = y; ring⟩⟩

lemma affine_card (D : Subgroup (ZMod p)ˣ) :
    Nat.card (affineGroup D) = p * Nat.card D := by
  let f : ZMod p × D → affineGroup D := fun q =>
    ⟨(Units.mulLeft (q.2 : (ZMod p)ˣ)).trans (Equiv.addRight q.1), q.2, q.2.2, q.1, fun _ => rfl⟩
  have hf : ∀ q x, (f q : Perm (ZMod p)) x = (q.2 : (ZMod p)ˣ) * x + q.1 := fun _ _ => rfl
  have bij : Function.Bijective f := by
    constructor
    · intro q r h
      have h' : ∀ x, (f q : Perm (ZMod p)) x = (f r : Perm (ZMod p)) x := fun x => by rw [h]
      have h0 := h' 0
      have h1 := h' 1
      simp only [hf, mul_zero, zero_add, mul_one] at h0 h1
      rw [h0] at h1
      exact Prod.ext h0 (Subtype.ext (Units.ext (add_right_cancel h1)))
    · rintro ⟨π, a, ha, b, h⟩
      exact ⟨(b, ⟨a, ha⟩), Subtype.ext (Equiv.ext fun x => (h x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_zmod]

/-- The cyclic group of units has a subgroup of every order that divides `p - 1`. -/
lemma exists_subgroup {d : ℕ} (hd : d ∣ p - 1) :
    ∃ D : Subgroup (ZMod p)ˣ, Nat.card D = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  obtain ⟨c, hc⟩ := hd
  have hpos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  refine ⟨Subgroup.zpowers (g ^ c), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd hc0.ne' (by rw [hg, hc]; exact dvd_mul_left _ _), hg,
    hc, Nat.mul_div_cancel _ hc0]

end Affine

/-- x.grp.permutation-groups.eleven.solution. Let `G` be a transitive group of permutations of a
set with 11 elements. (a) If some element of `G` other than `1` fixes two points, then `110`
divides `|G|` and `|G| ≥ 220`. (b) If `|G| < 110`, then `|G|` is `11`, `22` or `55`, and each of
these orders occurs. -/
theorem eleven :
    (∀ (X : Type*) (G : Subgroup (Perm X)), Nat.card X = 11 → IsPretransitive G X →
      ((∃ σ ∈ G, σ ≠ 1 ∧ ∃ x y, x ≠ y ∧ σ x = x ∧ σ y = y) →
        110 ∣ Nat.card G ∧ 220 ≤ Nat.card G) ∧
      (Nat.card G < 110 → Nat.card G = 11 ∨ Nat.card G = 22 ∨ Nat.card G = 55)) ∧
    ∀ n, n = 11 ∨ n = 22 ∨ n = 55 →
      ∃ G : Subgroup (Perm (ZMod 11)), IsPretransitive G (ZMod 11) ∧ Nat.card G = n := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  constructor
  · intro X G hX _
    have : Finite X := Nat.finite_of_card_ne_zero (by rw [hX]; norm_num)
    constructor
    · rintro ⟨σ, hσ, hne, x, y, hxy, hx, hy⟩
      -- Step 2. Otherwise `σ` would fix at most one point
      have two : IsMultiplyPretransitive G X 2 := by
        by_contra h2
        obtain ⟨e, D, -, -, -, -, -, fixes, -⟩ := BurnsideDegree.burnside_degree hX G h2
        exact hxy (fixes σ hσ hne x y hx hy)
      obtain ⟨S, hS, hc⟩ := card_eq (G := G) hxy
      rw [hX] at hc
      refine ⟨⟨_, by rw [hc, mul_comm]⟩, ?_⟩
      -- if `|G| = 110`, only `1` fixes `x` and `y`
      have h1 : Nat.card S ≠ 1 := by
        intro h1
        have hm : (⟨σ, hσ⟩ : G) ∈ S := (hS _).2 ⟨hx, hy⟩
        rw [Subgroup.card_eq_one.1 h1, Subgroup.mem_bot] at hm
        exact hne (congrArg Subtype.val hm)
      have h0 : 0 < Nat.card S := Nat.card_pos
      omega
    · -- Step 3
      intro hlt
      have h2 : ¬ IsMultiplyPretransitive G X 2 := by
        intro two
        have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by rw [hX]; norm_num)
        obtain ⟨x, y, hxy⟩ := exists_pair_ne X
        obtain ⟨S, -, hc⟩ := card_eq (G := G) hxy
        rw [hX] at hc
        have h0 : 0 < Nat.card S := Nat.card_pos
        omega
      obtain ⟨e, D, -, -, hc, hd, hl, -⟩ := BurnsideDegree.burnside_degree hX G h2
      have : ∀ d < 10, d ∣ 10 → d = 1 ∨ d = 2 ∨ d = 5 := by decide
      rcases this _ hl hd with h | h | h <;> rw [hc, h] <;> norm_num
  · have occurs : ∀ d, d ∣ 11 - 1 → ∃ G : Subgroup (Perm (ZMod 11)),
        IsPretransitive G (ZMod 11) ∧ Nat.card G = 11 * d := fun d hd => by
      obtain ⟨D, hD⟩ := exists_subgroup hd
      exact ⟨affineGroup D, affine_transitive D, by rw [affine_card, hD]⟩
    rintro n (rfl | rfl | rfl)
    · exact occurs 1 (by norm_num)
    · exact occurs 2 (by norm_num)
    · exact occurs 5 (by norm_num)

end Arche.Lessons.PermutationGroups.Eleven
