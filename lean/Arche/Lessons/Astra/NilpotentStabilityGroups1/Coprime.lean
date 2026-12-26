import Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared

namespace Arche.Lessons.Astra.NilpotentStabilityGroups1.Coprime

open Arche.Lessons.Astra.NilpotentStabilityGroups1.Shared Subgroup

variable {G : Type*} [Group G] {n : ℕ} (C : Chain G n)

/-- Ascend the chain from its last term. -/
lemma ascend (a : MulAut G) (step : ∀ i, i < n →
    (∀ y ∈ C.term (i+1), a y = y) → ∀ x ∈ C.term i, a x = x) : a = 1 := by
  have each (i : ℕ) (hi : i ≤ n) : ∀ x ∈ C.term i, a x = x := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [C.stop n le_rfl]
      intro x hx
      rw [mem_bot.mp hx,map_one]
    | of_succ i h ih => exact step i h ih
  exact MulEquiv.ext fun x => each 0 (Nat.zero_le _) x (by rw [C.start]; exact mem_top _)

/-- The progression works for any annihilating power. -/
lemma progression (a : MulAut G) (ha : a ∈ C.stab) (m : ℕ) (e : a^m = 1)
    (free : ∀ x : G, orderOf x ∣ m → x = 1) : a = 1 := by
  apply ascend C
  intro i _ fixed x hx
  let z := x⁻¹ * a x
  have hz : a z = z := fixed z (ha i x hx)
  have ax : a x = x*z := (mul_inv_cancel_left _ _).symm
  have powers (k : ℕ) : (a^k) x = x*z^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change a ((a^k) x) = _
      rw [ih,map_mul,map_pow,hz,ax,mul_assoc,pow_succ']
  have hm := powers m
  rw [e] at hm
  have one : z^m = 1 := mul_left_cancel (show x*z^m = x*1 by rw [mul_one]; exact hm.symm)
  rw [ax,free z (orderOf_dvd_of_pow_eq_one one),mul_one]

def FiniteClaim : Prop :=
  (∀ a ∈ C.stab, ∀ q : ℕ, q.Prime → q ∣ orderOf a → q ∣ Nat.card G) ∧
  (∀ q : ℕ, q.Prime → q ∣ Nat.card C.stab → q ∣ Nat.card G) ∧
  ∀ a ∈ C.stab, (orderOf a).Coprime (Nat.card G) → a = 1

lemma byPrime [Finite G] (prime : ∀ q : ℕ, q.Prime → ¬ q ∣ Nat.card G →
    ∀ a ∈ C.stab, orderOf a = q → a = 1) : FiniteClaim C := by
  have dvd (a : MulAut G) (ha : a ∈ C.stab) (q : ℕ) (hq : q.Prime)
      (hd : q ∣ orderOf a) : q ∣ Nat.card G := by
    by_contra h
    have o := orderOf_pow_orderOf_div (orderOf_pos a).ne' hd
    rw [prime q hq h _ (C.stab.pow_mem ha _) o,orderOf_one] at o
    exact hq.one_lt.ne o
  refine ⟨dvd,?_,?_⟩
  · intro q hq h
    have := Fact.mk hq
    obtain ⟨a,oa⟩ := exists_prime_orderOf_dvd_card' q h
    exact dvd a a.property q hq (by rw [orderOf_coe,oa])
  · intro a ha co
    by_contra h
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd fun e => h (orderOf_eq_one_iff.mp e)
    exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes co hd (dvd a ha q hq hd))

theorem inductOnTheLengthAndTakePowers :
    (∀ a ∈ C.stab, IsOfFinOrder a → (∀ x : G, orderOf x ∣ orderOf a → x = 1) → a = 1) ∧
    (∀ a ∈ C.stab, IsOfFinOrder a → (∀ x : G, IsOfFinOrder x → x = 1) → a = 1) ∧
    (Finite G → FiniteClaim C) := by
  refine ⟨fun a ha _ => progression C a ha _ (pow_orderOf_eq_one _),?_,?_⟩
  · intro a ha h free
    exact progression C a ha _ (pow_orderOf_eq_one _) fun x hx =>
      free x (orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hx (orderOf_pos_iff.mpr h)))
  · intro fin
    apply byPrime C
    intro q hq nd a ha e
    apply progression C a ha _ (pow_orderOf_eq_one _)
    intro x h
    rw [e] at h
    rcases (Nat.dvd_prime hq).mp h with o|o
    · exact orderOf_eq_one_iff.mp o
    · exact (nd (o ▸ orderOf_dvd_natCard x)).elim

theorem fixedPointsInEachCoset [Finite G] : FiniteClaim C := by
  apply byPrime C
  intro q hq nd a ha e
  have := Fact.mk hq
  apply ascend C
  intro i _ fixed x hx
  let H := C.term (i+1)
  let X := {y : G // x⁻¹ * y ∈ H}
  have stable (b : zpowers a) (y : X) : x⁻¹ * b.val y.val ∈ H := by
    have hb : b.val ∈ C.stab := zpowers_le.mpr ha b.property
    have hy : y.val ∈ C.term i := by
      simpa using (C.term i).mul_mem hx (C.desc (Nat.le_succ i) y.property)
    simpa [mul_assoc] using H.mul_mem y.property (hb i y.val hy)
  let _ : MulAction (zpowers a) X :=
    { smul := fun b y => ⟨b.val y.val,stable b y⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let equiv : X ≃ H :=
    { toFun := fun y => ⟨x⁻¹ * y.val,y.property⟩
      invFun := fun h => ⟨x * h.val,by simp⟩
      left_inv := fun y => Subtype.ext (mul_inv_cancel_left _ _)
      right_inv := fun h => Subtype.ext (inv_mul_cancel_left _ _) }
  have cong := (IsPGroup.of_card (p := q) (n := 1)
    (by rw [Nat.card_zpowers,e,pow_one])).card_modEq_card_fixedPoints (G := zpowers a) X
  have ne : Nat.card (MulAction.fixedPoints (zpowers a) X) ≠ 0 := by
    intro h
    rw [h,Nat.card_congr equiv] at cong
    exact nd ((Nat.modEq_zero_iff_dvd.mp cong).trans H.card_subgroup_dvd_card)
  obtain ⟨⟨y,hy⟩⟩ := (Nat.card_ne_zero.mp ne).1
  have ay : a y.val = y.val := congrArg Subtype.val (hy ⟨a,mem_zpowers a⟩)
  have h := fixed _ y.property
  rw [map_mul,map_inv,ay] at h
  exact inv_injective (mul_right_cancel h)

end Arche.Lessons.Astra.NilpotentStabilityGroups1.Coprime
