import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-!
# Five clocks

`zigzag` certifies `x.cat.match.zigzag.solution`.
-/

namespace Arche.Lessons.Next.N6Match.Zigzag

/-- The lists `(a, b, c, d, e)` with one entry from each group. -/
abbrev Lists : Type := ZMod 4 × ZMod 2 × ZMod 6 × ZMod 3 × ZMod 9

/-- The product of the targets of the four arrows, from left to right. -/
abbrev Targets : Type := ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3

/-- The four arrows. Each sends the class of `1` to the class of `1`. -/
def r₁ : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
@[inherit_doc r₁]
def r₂ : ZMod 6 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)).toAddMonoidHom
@[inherit_doc r₁]
def r₃ : ZMod 6 →+ ZMod 3 := (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)).toAddMonoidHom
@[inherit_doc r₁]
def r₄ : ZMod 9 →+ ZMod 3 := (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)).toAddMonoidHom

/-- `v` reads the entry at the end of each arrow. -/
def v : Lists →+ Targets where
  toFun x := (x.2.1, x.2.1, x.2.2.2.1, x.2.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `w` calculates it from the entry at the beginning. -/
def w : Lists →+ Targets where
  toFun x := (r₁ x.1, r₂ x.2.2.1, r₃ x.2.2.1, r₄ x.2.2.2.2)
  map_zero' := by simp
  map_add' _ _ := by simp

/-- The limit: the group of the lists with `v = w`. -/
def Lim : AddSubgroup Lists := v.eqLocus w

theorem mem_Lim (a : ZMod 4) (b : ZMod 2) (c : ZMod 6) (d : ZMod 3) (e : ZMod 9) :
    (a, b, c, d, e) ∈ Lim ↔ r₁ a = b ∧ r₂ c = b ∧ r₃ c = d ∧ r₄ e = d := by
  change (b, b, d, d) = (r₁ a, r₂ c, r₃ c, r₄ e) ↔ _
  simp only [Prod.mk.injEq]
  tauto

/-! ## Step 1 -/

theorem card_lists : Nat.card Lists = 1296 := by
  simp only [Nat.card_prod, Nat.card_zmod]

/-! ## Step 2: the count -/

/-- The choices of `a`, `c`, `e` with `a ≡ c` modulo `2` and `e ≡ c` modulo `3`. -/
abbrev Choices : Type := Σ c : ZMod 6, {a : ZMod 4 // r₁ a = r₂ c} × {e : ZMod 9 // r₄ e = r₃ c}

/-- For each of the `6` values of `c` there are `2` values of `a` and `3` values of `e`. -/
theorem card_choices : Nat.card Choices = 36 := by
  have ha : ∀ c, Nat.card {a : ZMod 4 // r₁ a = r₂ c} = 2 := by
    intro c; rw [Nat.card_eq_fintype_card]; revert c; decide
  have he : ∀ c, Nat.card {e : ZMod 9 // r₄ e = r₃ c} = 3 := by
    intro c; rw [Nat.card_eq_fintype_card]; revert c; decide
  rw [Nat.card_sigma]
  simp only [Nat.card_prod, ha, he, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

/-- The entries `b` and `d` are determined by `c`. -/
def limEquiv : Lim ≃ Choices where
  toFun x := ⟨x.1.2.2.1,
    ⟨x.1.1, by have := (mem_Lim ..).mp x.2; exact this.1.trans this.2.1.symm⟩,
    ⟨x.1.2.2.2.2, by have := (mem_Lim ..).mp x.2; exact this.2.2.2.trans this.2.2.1.symm⟩⟩
  invFun q := ⟨(q.2.1.1, r₂ q.1, q.1, r₃ q.1, q.2.2.1),
    (mem_Lim ..).mpr ⟨q.2.1.2, rfl, rfl, q.2.2.2⟩⟩
  left_inv := by
    rintro ⟨⟨a, b, c, d, e⟩, h⟩
    obtain ⟨_, h2, h3, _⟩ := (mem_Lim ..).mp h
    subst h2 h3
    rfl
  right_inv _ := rfl

theorem card_lim : Nat.card Lim = 36 := (Nat.card_congr limEquiv).trans card_choices

/-! ## Step 2: the remainders of a number -/

/-- The homomorphism from `ℤ` that sends `n` to its five remainders. -/
def remainders : ℤ →+ Lim where
  toFun n := ⟨((n : ZMod 4), (n : ZMod 2), (n : ZMod 6), (n : ZMod 3), (n : ZMod 9)),
    (mem_Lim ..).mpr ⟨map_intCast (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) n,
      map_intCast (ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2)) n,
      map_intCast (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)) n,
      map_intCast (ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)) n⟩⟩
  map_zero' := by ext <;> simp
  map_add' m n := by ext <;> simp

theorem ker_remainders : remainders.ker = AddSubgroup.zmultiples (36 : ℤ) := by
  ext n
  rw [AddMonoidHom.mem_ker, Int.mem_zmultiples_iff]
  have : remainders n = 0 ↔ ((n : ZMod 4) = 0 ∧ (n : ZMod 2) = 0 ∧ (n : ZMod 6) = 0 ∧
      (n : ZMod 3) = 0 ∧ (n : ZMod 9) = 0) := by
    rw [← Subtype.coe_inj]
    simp [remainders, Prod.ext_iff]
  rw [this]
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨h4, _, _, _, h9⟩
    -- divisible by `4` and by `9`
    have : IsCoprime (4 : ℤ) 9 := by norm_num
    simpa using this.mul_dvd h4 h9
  · intro h
    push_cast
    exact ⟨dvd_trans (by norm_num) h, dvd_trans (by norm_num) h, dvd_trans (by norm_num) h,
      dvd_trans (by norm_num) h, dvd_trans (by norm_num) h⟩

/-- The integers modulo the kernel are the image, so the image has `36` elements. -/
noncomputable def rangeEquiv : ZMod 36 ≃+ remainders.range :=
  (Int.quotientZMultiplesNatEquivZMod 36).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq ker_remainders.symm).trans
      (QuotientAddGroup.quotientKerEquivRange remainders))

theorem range_remainders : remainders.range = ⊤ := by
  have : Finite Lim := Nat.finite_of_card_ne_zero (by rw [card_lim]; norm_num)
  apply AddSubgroup.eq_top_of_card_eq
  rw [card_lim, ← Nat.card_congr rangeEquiv.toEquiv, Nat.card_zmod]

theorem lim_iso : Nonempty (Lim ≃+ ZMod 36) :=
  ⟨(rangeEquiv.trans ((AddEquiv.addSubgroupCongr range_remainders).trans
    AddSubgroup.topEquiv)).symm⟩

/-! ## Step 3 -/

/-- The lists where the two conditions at `ℤ/2` are replaced by the one that `a` and `c` have the same
class modulo `2`. -/
abbrev Fewer : Type :=
  {x : Lists // r₁ x.1 = r₂ x.2.2.1 ∧ r₃ x.2.2.1 = x.2.2.2.1 ∧ r₄ x.2.2.2.2 = x.2.2.2.1}

/-- `a`, `c`, `d`, `e` are chosen as before, and `b` is free. -/
def fewerEquiv : Fewer ≃ Choices × ZMod 2 where
  toFun x := (⟨x.1.2.2.1, ⟨x.1.1, x.2.1⟩, ⟨x.1.2.2.2.2, x.2.2.2.trans x.2.2.1.symm⟩⟩, x.1.2.1)
  invFun q := ⟨(q.1.2.1.1, q.2, q.1.1, r₃ q.1.1, q.1.2.2.1), q.1.2.1.2, rfl, q.1.2.2.2⟩
  left_inv := by
    rintro ⟨⟨a, b, c, d, e⟩, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    subst h2
    rfl
  right_inv _ := rfl

theorem card_fewer : Nat.card Fewer = 72 := by
  rw [Nat.card_congr fewerEquiv, Nat.card_prod, card_choices, Nat.card_zmod]

/-- `x.cat.match.zigzag.solution`: (a) there are `1296` lists, with the maps `v` and `w` written down;
(b) the lists with `v = w` are those that satisfy the four conditions, there are `36` of them,
and the group is isomorphic to `ℤ/36`, the image of `ℤ` under the five remainders; (c) with the one
condition in place of two there are `72`. -/
theorem zigzag :
    (r₁ 1 = 1 ∧ r₂ 1 = 1 ∧ r₃ 1 = 1 ∧ r₄ 1 = 1) ∧
    (Nat.card Lists = 1296 ∧ ∀ a b c d e,
      v (a, b, c, d, e) = (b, b, d, d) ∧ w (a, b, c, d, e) = (r₁ a, r₂ c, r₃ c, r₄ e)) ∧
    ((∀ x, x ∈ Lim ↔ v x = w x) ∧
      (∀ a b c d e, (a, b, c, d, e) ∈ Lim ↔ r₁ a = b ∧ r₂ c = b ∧ r₃ c = d ∧ r₄ e = d) ∧
      Nat.card Lim = 36 ∧ Nonempty (Lim ≃+ ZMod 36) ∧
      Function.Surjective remainders ∧ remainders.ker = AddSubgroup.zmultiples (36 : ℤ)) ∧
    Nat.card Fewer = 72 :=
  ⟨by decide,
    ⟨card_lists, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩,
    ⟨fun _ => Iff.rfl, mem_Lim, card_lim, lim_iso,
      AddMonoidHom.range_eq_top.mp range_remainders, ker_remainders⟩, card_fewer⟩

end Arche.Lessons.Next.N6Match.Zigzag
