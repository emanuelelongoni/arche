import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check05

/-- `R = I ⊕ K`: every element is a sum `x + k` with `x ∈ I`, `k ∈ K`, and `I` and `K`
have only `0` in common. -/
def Complement {R : Type} [AddGroup R] (I : Set R) (K : AddSubgroup R) : Prop :=
  (∀ r : R, ∃ x ∈ I, ∃ k ∈ K, r = x + k) ∧ (∀ z ∈ I, z ∈ K → z = 0)

/-- `K` is an ideal of the (commutative) ring `R`. -/
def IsIdeal {R : Type} [Ring R] (K : AddSubgroup R) : Prop :=
  ∀ r : R, ∀ k ∈ K, r * k ∈ K

/-- The subgroups `K` with `R = I ⊕ K`. -/
def complements {R : Type} [Ring R] (I : Set R) : Set (AddSubgroup R) :=
  {K | Complement I K}

/-- Those of them that are ideals. -/
def idealComplements {R : Type} [Ring R] (I : Set R) : Set (AddSubgroup R) :=
  {K | Complement I K ∧ IsIdeal K}

/-! ### `ℤ/n × ℤ/n` and the first factor -/

/-- The pairs `(c*b, b)`. -/
def line (n : ℕ) (c : ZMod n) : AddSubgroup (ZMod n × ZMod n) where
  carrier := {x | x.1 = c * x.2}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *
    rw [ha, hb, mul_add]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at *
    rw [ha, mul_neg]

theorem mem_line (n : ℕ) (c : ZMod n) (x : ZMod n × ZMod n) :
    x ∈ line n c ↔ x.1 = c * x.2 := Iff.rfl

theorem complements_prod (n : ℕ) [NeZero n] :
    complements {x : ZMod n × ZMod n | x.2 = 0} = Set.range (line n) := by
  ext K
  constructor
  · rintro ⟨hspan, hdisj⟩
    obtain ⟨x, hx, k, hk, h⟩ := hspan (0, 1)
    have hk2 : k.2 = 1 := by
      have := congrArg Prod.snd h
      simp only [Prod.snd_add] at this
      rw [show x.2 = 0 from hx, zero_add] at this
      exact this.symm
    have val (a : ZMod n) : (a.val • k).2 = a := by
      rw [Prod.smul_snd, hk2, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have fst (a : ZMod n) : (a.val • k).1 = k.1 * a := by
      rw [Prod.smul_fst, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    have eq : ∀ y ∈ K, y = y.2.val • k := by
      intro y hy
      have h0 : y - y.2.val • k = 0 := by
        refine hdisj _ ?_ (K.sub_mem hy (K.nsmul_mem hk _))
        change (y - y.2.val • k).2 = 0
        rw [Prod.snd_sub, val, sub_self]
      exact sub_eq_zero.mp h0
    refine ⟨k.1, ?_⟩
    ext y
    rw [mem_line]
    constructor
    · intro hy
      have : y = y.2.val • k := Prod.ext (by rw [fst]; exact hy) (val _).symm
      rw [this]
      exact K.nsmul_mem hk _
    · intro hy
      conv_lhs => rw [eq y hy]
      exact fst _
  · rintro ⟨c, rfl⟩
    constructor
    · intro r
      refine ⟨(r.1 - c * r.2, 0), rfl, (c * r.2, r.2), rfl, ?_⟩
      ext <;> simp
    · intro z hz hzK
      rw [mem_line, show z.2 = 0 from hz, mul_zero] at hzK
      exact Prod.ext hzK hz

theorem line_injective (n : ℕ) : Function.Injective (line n) := by
  intro c d h
  have : ((c, 1) : ZMod n × ZMod n) ∈ line n d := by
    rw [← h, mem_line]; simp
  simpa [mem_line] using this

theorem isIdeal_line (n : ℕ) (c : ZMod n) : IsIdeal (line n c) ↔ c = 0 := by
  constructor
  · intro h
    have h1 : ((c, 1) : ZMod n × ZMod n) ∈ line n c := by rw [mem_line]; simp
    have h2 := h (1, 0) _ h1
    simpa [mem_line] using h2
  · rintro rfl r k hk
    rw [mem_line, zero_mul] at hk ⊢
    rw [Prod.fst_mul, hk, mul_zero]

theorem count_prod (n : ℕ) [NeZero n] :
    (complements {x : ZMod n × ZMod n | x.2 = 0}).ncard = n ∧
    (idealComplements {x : ZMod n × ZMod n | x.2 = 0}).ncard = 1 := by
  constructor
  · rw [complements_prod, Set.ncard_range_of_injective (line_injective n), Nat.card_zmod]
  · have : idealComplements {x : ZMod n × ZMod n | x.2 = 0} = {line n 0} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨?_, (isIdeal_line n 0).mpr rfl⟩, ?_⟩
      · change line n 0 ∈ complements _
        rw [complements_prod]
        exact ⟨0, rfl⟩
      · rintro K ⟨hK, hI⟩
        change K ∈ complements _ at hK
        rw [complements_prod] at hK
        obtain ⟨c, rfl⟩ := hK
        rw [(isIdeal_line n c).mp hI]
    rw [this, Set.ncard_singleton]

/-! ### `ℤ/6` and `{0, 3}` -/

/-- The classes `0, 2, 4` in `ℤ/6`. -/
def evens : AddSubgroup (ZMod 6) where
  carrier := {x | 3 * x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_add, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_neg, ha, neg_zero]

theorem mem_evens (x : ZMod 6) : x ∈ evens ↔ 3 * x = 0 := Iff.rfl

theorem evens_complement : Complement ({0, 3} : Set (ZMod 6)) evens := by
  constructor
  · intro r
    have key : ∀ r : ZMod 6, 3 * (r - 0) = 0 ∨ 3 * (r - 3) = 0 := by decide
    rcases key r with h | h
    · exact ⟨0, Or.inl rfl, r - 0, h, (add_sub_cancel 0 r).symm⟩
    · exact ⟨3, Or.inr rfl, r - 3, h, (add_sub_cancel 3 r).symm⟩
  · rintro z (rfl | rfl) h
    · rfl
    · rw [mem_evens] at h
      exact absurd h (by decide)

theorem complement_six (K : AddSubgroup (ZMod 6))
    (hK : Complement ({0, 3} : Set (ZMod 6)) K) : K = evens := by
  obtain ⟨hspan, hdisj⟩ := hK
  have h3 : (3 : ZMod 6) ∉ K := fun h => absurd (hdisj 3 (Or.inr rfl) h) (by decide)
  have sub : ∀ k ∈ K, 3 * k = 0 := by
    intro k hk
    have hm : 3 * k ∈ K := by
      have := K.nsmul_mem hk 3
      rwa [nsmul_eq_mul] at this
    have key : ∀ k : ZMod 6, 3 * k = 0 ∨ 3 * k = 3 := by decide
    rcases key k with h | h
    · exact h
    · exact absurd (h ▸ hm) h3
  have h4 : (4 : ZMod 6) ∈ K := by
    obtain ⟨x, hx, k, hk, h⟩ := hspan 1
    rcases hx with rfl | rfl
    · rw [zero_add] at h
      have := sub k hk
      rw [← h] at this
      exact absurd this (by decide)
    · have : k = 4 := by
        rw [show k = 1 - 3 by rw [h, add_sub_cancel_left]]
        decide
      exact this ▸ hk
  refine le_antisymm (fun k hk => sub k hk) fun x hx => ?_
  rw [mem_evens] at hx
  have key : ∀ x : ZMod 6, 3 * x = 0 → x = 0 ∨ x = 4 ∨ x = 4 + 4 := by decide
  rcases key x hx with rfl | rfl | rfl
  · exact K.zero_mem
  · exact h4
  · exact K.add_mem h4 h4

theorem count_six :
    (complements ({0, 3} : Set (ZMod 6))).ncard = 1 ∧
    (idealComplements ({0, 3} : Set (ZMod 6))).ncard = 1 := by
  have h1 : complements ({0, 3} : Set (ZMod 6)) = {evens} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨evens_complement, complement_six⟩
  have hi : IsIdeal evens := by
    intro r k hk
    rw [mem_evens] at hk ⊢
    rw [mul_left_comm, hk, mul_zero]
  have h2 : idealComplements ({0, 3} : Set (ZMod 6)) = {evens} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨evens_complement, hi⟩, fun K hK => complement_six K hK.1⟩
  rw [h1, h2]
  simp

/-! ### `ℤ/12` and `{0, 6}` -/

theorem no_complement_twelve (K : AddSubgroup (ZMod 12)) :
    ¬ Complement ({0, 6} : Set (ZMod 12)) K := by
  rintro ⟨hspan, hdisj⟩
  obtain ⟨x, hx, k, hk, h⟩ := hspan 1
  have h6 : (6 : ZMod 12) ∈ K := by
    have hm := K.nsmul_mem hk 6
    have : (6 : ℕ) • k = 6 := by
      have hk' : k = 1 - x := by rw [h, add_sub_cancel_left]
      rcases hx with rfl | rfl <;> rw [hk'] <;> decide
    rwa [this] at hm
  exact absurd (hdisj 6 (Or.inr rfl) h6) (by decide)

theorem count_twelve :
    (complements ({0, 6} : Set (ZMod 12))).ncard = 0 ∧
    (idealComplements ({0, 6} : Set (ZMod 12))).ncard = 0 := by
  have h1 : complements ({0, 6} : Set (ZMod 12)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun K hK => no_complement_twelve K hK
  have h2 : idealComplements ({0, 6} : Set (ZMod 12)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun K hK => no_complement_twelve K hK.1
  rw [h1, h2]
  simp

/-- The four rows of the table: the number of subgroups `K` with `R = I ⊕ K`, then the
number of those that are ideals. -/
theorem certificate :
    ((complements ({(0, 0), (1, 0)} : Set (ZMod 2 × ZMod 2))).ncard = 2 ∧
      (idealComplements ({(0, 0), (1, 0)} : Set (ZMod 2 × ZMod 2))).ncard = 1) ∧
    ((complements ({(0, 0), (1, 0), (2, 0)} : Set (ZMod 3 × ZMod 3))).ncard = 3 ∧
      (idealComplements ({(0, 0), (1, 0), (2, 0)} : Set (ZMod 3 × ZMod 3))).ncard = 1) ∧
    ((complements ({0, 3} : Set (ZMod 6))).ncard = 1 ∧
      (idealComplements ({0, 3} : Set (ZMod 6))).ncard = 1) ∧
    ((complements ({0, 6} : Set (ZMod 12))).ncard = 0 ∧
      (idealComplements ({0, 6} : Set (ZMod 12))).ncard = 0) := by
  have two : ({(0, 0), (1, 0)} : Set (ZMod 2 × ZMod 2)) = {x | x.2 = 0} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    revert x
    decide
  have three : ({(0, 0), (1, 0), (2, 0)} : Set (ZMod 3 × ZMod 3)) = {x | x.2 = 0} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    revert x
    decide
  rw [two, three]
  exact ⟨count_prod 2, count_prod 3, count_six, count_twelve⟩

end Arche.Developments.RingSplittingIdempotentOneElement.Check05
