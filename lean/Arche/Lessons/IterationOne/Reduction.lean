import Mathlib
namespace Arche.Lessons.IterationOne.Reduction
noncomputable section
variable (m n : ℕ)
def theta : ZMod (m*n) →+ ZMod m × ZMod n :=
  (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toAddMonoidHom.prod
    (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toAddMonoidHom

lemma reduce (k : ℤ) : theta m n k = (↑k,↑k) := by
  simp [theta]

lemma image : Nat.card (theta m n).range = m.lcm n := by
  let p := (theta m n).comp (Int.castRingHom (ZMod (m*n))).toAddMonoidHom
  have K : p.ker = AddSubgroup.zmultiples (↑(m.lcm n) : ℤ) := by
    ext k
    change theta m n k = 0 ↔ _
    rw [reduce, Int.mem_zmultiples_iff]
    simp [Prod.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd,
      Nat.lcm_dvd_iff]
  have R : p.range = (theta m n).range := by
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨(k : ZMod (m*n)),rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨k,rfl⟩ := ZMod.intCast_surjective x
      exact ⟨k,rfl⟩
  rw [← R, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange p).toEquiv, K,
    Nat.card_congr (Int.quotientZMultiplesNatEquivZMod _).toEquiv, Nat.card_zmod]

/-- grp.products.crt.proof-kernel-and-counting -/
theorem criterion [NeZero m] [NeZero n] :
    (∀ k : ℤ, theta m n k = (↑k,↑k)) ∧ Nat.card (theta m n).range = m.lcm n ∧
    (Function.Bijective (theta m n) ↔ m.gcd n = 1) := by
  refine ⟨reduce m n, image m n, ?_⟩
  rw [Nat.bijective_iff_surjective_and_card, Nat.card_prod, Nat.card_zmod,
    Nat.card_zmod, Nat.card_zmod, eq_self, and_true]
  have L := image m n
  have P := Nat.gcd_mul_lcm m n
  constructor
  · intro h
    rw [AddMonoidHom.range_eq_top.mpr h, AddSubgroup.card_top, Nat.card_prod,
      Nat.card_zmod, Nat.card_zmod] at L
    exact Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (NeZero.pos m) (NeZero.pos n))
      (by rw [P, one_mul, L])
  · intro h
    rw [h, one_mul] at P
    apply AddMonoidHom.range_eq_top.mp
    apply AddSubgroup.eq_top_of_card_eq
    rw [L, P, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
end
end Arche.Lessons.IterationOne.Reduction
