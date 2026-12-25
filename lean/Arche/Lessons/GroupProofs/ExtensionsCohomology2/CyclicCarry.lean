import Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicQuotient

set_option autoImplicit false

/-! `H²` of a finite cyclic group, Proof B: change the section to the powers of one lift, and
decide by an explicit cochain when a carry cocycle is a coboundary. -/

namespace Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicCarry

open Arche.Sections Arche.Lessons.LowDegree.BaerSum Shared CyclicQuotient

noncomputable section

universe u v w u' v'

variable {Q : Type u} {A : Type v} [Group Q] [AddCommGroup A] [DistribMulAction Q A] [Finite Q]
  {t : Q}

/-- The section `t^i ↦ u^i` for `0 ≤ i < n`. -/
def powerSection {G : Type*} [Group G] (S : GroupExtension (Multiplicative A) G Q)
    (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (g : G) (hg : S.rightHom g = t) : S.Section where
  toFun x := g ^ expo ht x
  rightInverse_rightHom x := by rw [map_pow, hg, pow_expo]

/-- The factor set of the section of powers is the carry cocycle of the `n`-th power. -/
theorem factor_powerSection {G : Type*} [Group G] (S : GroupExtension (Multiplicative A) G Q)
    (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (g : G) (hg : S.rightHom g = t) (a : fixed A t)
    (ha : g ^ Nat.card Q = inc S a.1) (x y : Q) :
    factor (powerSection S ht g hg) x y = (carryCocycle ht a).1 x y := by
  apply inj (S := S)
  apply mul_right_cancel (b := powerSection S ht g hg (x * y))
  rw [← pair]
  change g ^ expo ht x * g ^ expo ht y = inc S (carry ht x y • a.1) * g ^ expo ht (x * y)
  have pow (k : ℕ) : inc S (k • a.1) = inc S a.1 ^ k := map_pow S.inl (Multiplicative.ofAdd a.1) k
  rw [← pow_add, expo_mul, pow, ← ha, ← pow_mul, ← pow_add, add_comm]

/-- Every cocycle is cohomologous to the carry cocycle of `Φ(f)`. -/
theorem cohomologous_carry (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (f : Z2 Q A) :
    (f : H2 Q A) = carryCocycle ht (phi t f) := by
  have power : (Twist.sect f t) ^ Nat.card Q = inc (Twist.ext' f) (phi t f).1 := by
    rw [section_card _ _ rfl]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => Twist.factor_eq f _ _)
  let s := powerSection (Twist.ext' f) ht (Twist.sect f t) rfl
  have hs : s 1 = 1 := by
    change Twist.sect f t ^ expo ht 1 = 1
    rw [expo_one, pow_zero]
  rw [← class_twist f, anySection s hs]
  exact congrArg _ (Subtype.ext (funext fun x => funext fun y =>
    factor_powerSection _ ht _ rfl _ power x y))

/-- If `a = N(b)`, the cochain `c(t^i) = b + t b + ⋯ + t^(i-1) b` has `dc = f_a`. -/
theorem carry_coboundary (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (a : fixed A t) (b : A)
    (hb : norm t b = a.1) (x y : Q) :
    (carryCocycle ht a).1 x y =
      partialNorm t (expo ht x) b + x • partialNorm t (expo ht y) b
        - partialNorm t (expo ht (x * y)) b := by
  have h : partialNorm t (expo ht x) b + x • partialNorm t (expo ht y) b =
      partialNorm t (expo ht x + expo ht y) b := by rw [partialNorm_add, pow_expo]
  rw [h, expo_mul, partialNorm_add, add_sub_cancel_left]
  change carry ht x y • a.1 = _
  unfold carry
  split_ifs
  · rw [one_smul, mul_one]
    change _ = _ • norm t b
    rw [hb, (fixed_iff ht a.1).1 a.2]
  · rw [zero_smul, mul_zero, partialNorm_zero, smul_zero]

/-- grp.extensions.h2-of-cyclic.proof-reduce-to-the-carry-cocycle. The three items are the fields
of `Statement`; the second clause is the remark on infinite cyclic groups `P`. -/
theorem h2_of_cyclic (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) :
    Statement.{u, v, w} (A := A) ht ∧
    ∀ (P : Type u') (B : Type v') [Group P] [AddCommGroup B] [DistribMulAction P B] [Infinite P]
      (p : P), (∀ q, q ∈ Subgroup.zpowers p) → ∀ h : H2 P B, h = 0 := by
  refine ⟨?_, fun P B _ _ _ _ p hp => infinite_cyclic p hp⟩
  let Ψ := (QuotientAddGroup.mk' (B2 Q A)).comp (carryCocycle ht)
  have surj : Function.Surjective Ψ := by
    intro x
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨phi t f, (cohomologous_carry ht f).symm⟩
  have ker : Ψ.ker = normRange A t := by
    ext a
    have : a ∈ Ψ.ker ↔ carryCocycle ht a ∈ B2 Q A := QuotientAddGroup.eq_zero_iff _
    rw [this]
    constructor
    · intro h
      have h1 := sub_mem (phi_of_coboundary h) (phi_carry_sub ht a)
      rwa [sub_sub_cancel] at h1
    · rintro ⟨b, hb⟩
      exact ⟨fun x => partialNorm t (expo ht x) b,
        by dsimp only; rw [expo_one, partialNorm_zero], carry_coboundary ht a b hb⟩
  let e := (QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Ψ surj)
  refine assemble ht e.symm fun f => ?_
  rw [AddEquiv.symm_apply_eq]
  exact cohomologous_carry ht f

end

end Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicCarry
