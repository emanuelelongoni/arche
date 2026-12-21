import Mathlib

set_option autoImplicit false

open scoped Pointwise

namespace Arche.Developments.ProductFormulaWithoutFiniteness.Check01

/-!
Certificate for the check `dev.grp.cosets.product-formula.without-finiteness.check-01`.

Everything is in `ℤ` under addition, with `H6 = 6ℤ`, `H3 = 3ℤ`, `K = 10ℤ` as
`AddSubgroup ℤ` (`AddSubgroup.zmultiples`). The cosets of `K` are the elements of `ℤ ⧸ K`.
"The cosets of `K` inside `H + K`" is formalised as the elements `q` of `ℤ ⧸ K` that have a
representative `a ∈ H ⊔ K` (the coset `a + K` lies inside the subgroup `H ⊔ K` iff `a` does,
because `K ≤ H ⊔ K`); the count is `Nat.card` of that subtype. The set `H + K` equals the
subgroup `H ⊔ K`, stated separately as sets in `sum_set_eq_sup`.
-/

/-- For subgroups `K`, `L`, the cosets of `K` having a representative in `L` are counted by `K.relIndex L`. -/
theorem card_cosets_inside {G : Type} [AddGroup G] (K L : AddSubgroup G) :
    Nat.card {q : G ⧸ K // ∃ a : G, (a : G ⧸ K) = q ∧ a ∈ L} = K.relIndex L := by
  classical
  let f : L ⧸ K.addSubgroupOf L → G ⧸ K :=
    Quotient.lift (fun a : L => ((a : G) : G ⧸ K)) (by
      intro a b hab
      have := (QuotientAddGroup.leftRel_apply (s := K.addSubgroupOf L)).1 hab
      exact (QuotientAddGroup.eq).2 (by simpa [AddSubgroup.mem_addSubgroupOf] using this))
  have finj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y (fun a b hab => ?_)
    refine Quotient.sound ((QuotientAddGroup.leftRel_apply (s := K.addSubgroupOf L)).2 ?_)
    have := (QuotientAddGroup.eq).1 hab
    simpa [AddSubgroup.mem_addSubgroupOf] using this
  have hrange : Set.range f = {q : G ⧸ K | ∃ a : G, (a : G ⧸ K) = q ∧ a ∈ L} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn with
      | _ a => exact ⟨(a : G), rfl, a.2⟩
    · rintro ⟨a, rfl, ha⟩
      exact ⟨((⟨a, ha⟩ : L) : L ⧸ K.addSubgroupOf L), rfl⟩
  have h1 : Nat.card (Set.range f) = Nat.card (L ⧸ K.addSubgroupOf L) :=
    Nat.card_range_of_injective finj
  rw [hrange] at h1
  exact h1

/-- Relative index in `ℤ` of `n ℤ ⊓ m ℤ` when it is `l ℤ`: `[nℤ : lℤ] = l / n`. -/
theorem relIndex_zmultiples (n l : ℕ) (hnl : n ∣ l) :
    (AddSubgroup.zmultiples (l : ℤ)).relIndex (AddSubgroup.zmultiples (n : ℤ)) * n = l := by
  have hle : AddSubgroup.zmultiples (l : ℤ) ≤ AddSubgroup.zmultiples (n : ℤ) := by
    rw [AddSubgroup.zmultiples_le]
    obtain ⟨c, hc⟩ := hnl
    rw [Int.mem_zmultiples_iff]
    exact ⟨c, by rw [hc]; push_cast; ring⟩
  have h := AddSubgroup.relIndex_mul_index hle
  rw [Int.index_zmultiples, Int.index_zmultiples] at h
  simpa using h

/-- The product set `H + K` of two subgroups is the subgroup `H ⊔ K` (as sets). -/
theorem sum_set_eq_sup (H K : AddSubgroup ℤ) :
    (H : Set ℤ) + (K : Set ℤ) = ((H ⊔ K : AddSubgroup ℤ) : Set ℤ) := by
  ext x
  simp only [Set.mem_add, SetLike.mem_coe, AddSubgroup.mem_sup]

open AddSubgroup in
theorem row1 :
    (zmultiples (6 : ℤ) ⊓ zmultiples (10 : ℤ) = zmultiples (30 : ℤ)) ∧
    ((zmultiples (6 : ℤ) ⊓ zmultiples (10 : ℤ)).relIndex (zmultiples (6 : ℤ)) = 5) ∧
    (zmultiples (6 : ℤ) ⊔ zmultiples (10 : ℤ) = zmultiples (2 : ℤ)) ∧
    ((zmultiples (6 : ℤ) : Set ℤ) + (zmultiples (10 : ℤ) : Set ℤ) = (zmultiples (2 : ℤ) : Set ℤ)) ∧
    (Nat.card {q : ℤ ⧸ zmultiples (10 : ℤ) //
      ∃ a : ℤ, (a : ℤ ⧸ zmultiples (10 : ℤ)) = q ∧
        a ∈ zmultiples (6 : ℤ) ⊔ zmultiples (10 : ℤ)} = 5) ∧
    ((zmultiples (10 : ℤ)).index = 10) := by
  have hinf : zmultiples (6 : ℤ) ⊓ zmultiples (10 : ℤ) = zmultiples (30 : ℤ) := by
    ext x
    simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨x / 30, by omega⟩
    · rintro ⟨c, rfl⟩
      exact ⟨⟨5 * c, by ring⟩, ⟨3 * c, by ring⟩⟩
  have hsup : zmultiples (6 : ℤ) ⊔ zmultiples (10 : ℤ) = zmultiples (2 : ℤ) := by
    ext x
    rw [AddSubgroup.mem_sup]
    simp only [Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, ⟨a, rfl⟩, z, ⟨b, rfl⟩, rfl⟩
      exact ⟨3 * a + 5 * b, by ring⟩
    · rintro ⟨c, rfl⟩
      exact ⟨6 * (2 * c), ⟨2 * c, rfl⟩, 10 * (-c), ⟨-c, rfl⟩, by ring⟩
  refine ⟨hinf, ?_, hsup, ?_, ?_, ?_⟩
  · have h := relIndex_zmultiples 6 30 (by norm_num)
    rw [hinf]
    push_cast at h
    omega
  · rw [sum_set_eq_sup, hsup]
  · rw [card_cosets_inside _ _, hsup]
    have h := relIndex_zmultiples 2 10 (by norm_num)
    push_cast at h
    omega
  · rw [Int.index_zmultiples]; rfl

open AddSubgroup in
theorem row2 :
    (zmultiples (3 : ℤ) ⊓ zmultiples (10 : ℤ) = zmultiples (30 : ℤ)) ∧
    ((zmultiples (3 : ℤ) ⊓ zmultiples (10 : ℤ)).relIndex (zmultiples (3 : ℤ)) = 10) ∧
    (zmultiples (3 : ℤ) ⊔ zmultiples (10 : ℤ) = ⊤) ∧
    ((zmultiples (3 : ℤ) : Set ℤ) + (zmultiples (10 : ℤ) : Set ℤ) = (Set.univ : Set ℤ)) ∧
    (Nat.card {q : ℤ ⧸ zmultiples (10 : ℤ) //
      ∃ a : ℤ, (a : ℤ ⧸ zmultiples (10 : ℤ)) = q ∧
        a ∈ zmultiples (3 : ℤ) ⊔ zmultiples (10 : ℤ)} = 10) ∧
    ((zmultiples (10 : ℤ)).index = 10) := by
  have hinf : zmultiples (3 : ℤ) ⊓ zmultiples (10 : ℤ) = zmultiples (30 : ℤ) := by
    ext x
    simp only [AddSubgroup.mem_inf, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨x / 30, by omega⟩
    · rintro ⟨c, rfl⟩
      exact ⟨⟨10 * c, by ring⟩, ⟨3 * c, by ring⟩⟩
  have hsup : zmultiples (3 : ℤ) ⊔ zmultiples (10 : ℤ) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [AddSubgroup.mem_sup]
    exact ⟨3 * (-3 * x), ⟨-3 * x, by simp [mul_comm]⟩, 10 * x, ⟨x, by simp [mul_comm]⟩, by ring⟩
  refine ⟨hinf, ?_, hsup, ?_, ?_, ?_⟩
  · have h := relIndex_zmultiples 3 30 (by norm_num)
    rw [hinf]
    push_cast at h
    omega
  · rw [sum_set_eq_sup, hsup]; rfl
  · rw [card_cosets_inside _ _, hsup]
    rw [AddSubgroup.relIndex_top_right, Int.index_zmultiples]; rfl
  · rw [Int.index_zmultiples]; rfl

/-- All claims of the check: in `ℤ` with `H6 = 6ℤ`, `H3 = 3ℤ`, `K = 10ℤ`. Per row, in order:
`H ⊓ K`, `[H : H ⊓ K]` (`relIndex`), `H ⊔ K`, the product set `H + K` as a set, the number of
cosets of `K` (elements of `ℤ ⧸ K`) with a representative in `H ⊔ K`, and `[ℤ : K]`. -/
theorem certificate :
    ((AddSubgroup.zmultiples (6 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ) =
        AddSubgroup.zmultiples (30 : ℤ)) ∧
      ((AddSubgroup.zmultiples (6 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).relIndex
        (AddSubgroup.zmultiples (6 : ℤ)) = 5) ∧
      (AddSubgroup.zmultiples (6 : ℤ) ⊔ AddSubgroup.zmultiples (10 : ℤ) =
        AddSubgroup.zmultiples (2 : ℤ)) ∧
      ((AddSubgroup.zmultiples (6 : ℤ) : Set ℤ) + (AddSubgroup.zmultiples (10 : ℤ) : Set ℤ) =
        (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ)) ∧
      (Nat.card {q : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ) //
        ∃ a : ℤ, (a : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ)) = q ∧
          a ∈ AddSubgroup.zmultiples (6 : ℤ) ⊔ AddSubgroup.zmultiples (10 : ℤ)} = 5) ∧
      ((AddSubgroup.zmultiples (10 : ℤ)).index = 10)) ∧
    ((AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ) =
        AddSubgroup.zmultiples (30 : ℤ)) ∧
      ((AddSubgroup.zmultiples (3 : ℤ) ⊓ AddSubgroup.zmultiples (10 : ℤ)).relIndex
        (AddSubgroup.zmultiples (3 : ℤ)) = 10) ∧
      (AddSubgroup.zmultiples (3 : ℤ) ⊔ AddSubgroup.zmultiples (10 : ℤ) = ⊤) ∧
      ((AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) + (AddSubgroup.zmultiples (10 : ℤ) : Set ℤ) =
        (Set.univ : Set ℤ)) ∧
      (Nat.card {q : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ) //
        ∃ a : ℤ, (a : ℤ ⧸ AddSubgroup.zmultiples (10 : ℤ)) = q ∧
          a ∈ AddSubgroup.zmultiples (3 : ℤ) ⊔ AddSubgroup.zmultiples (10 : ℤ)} = 10) ∧
      ((AddSubgroup.zmultiples (10 : ℤ)).index = 10)) :=
  ⟨row1, row2⟩

end Arche.Developments.ProductFormulaWithoutFiniteness.Check01
