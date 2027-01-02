import Arche.Lessons.Products.SemidirectFamilies

namespace Arche.Lessons.Astra.ProductsSemidirectFamilies1.Regular

open Arche.Lessons.Products.SemidirectFamilies
open Arche.Lessons.Products.InternalSemidirectProducts
open MulAction Equiv Subgroup

/-- Counting the product first and then using cancellation at the chosen point
makes evaluation a bijection. The transposition of the images of ab and d
would then induce an automorphism fixing a and b and moving ab. -/
theorem transposition {X : Type*} [Finite X] (x : X) (size : 5 ≤ Nat.card X) :
    ¬ ∃ K : Subgroup (Perm X), K.Normal ∧ K.IsComplement' (stabilizer (Perm X) x) := by
  classical
  let _ := Fintype.ofFinite X
  let H := stabilizer (Perm X) x
  rintro ⟨K,normal,comp⟩
  have meet : K ⊓ H = ⊥ := comp.disjoint.eq_bot
  have cards : Nat.card K * Nat.card H = (Nat.card X).factorial :=
    comp.card_mul_card.trans (Nat.card_perm (α := X))
  have stab : Nat.card X * Nat.card H = (Nat.card X).factorial := by
    have q := H.index_mul_card
    rw [Nat.card_perm] at q
    rwa [show H.index = Nat.card X from index_stabilizer_of_transitive (Perm X) x] at q
  have n := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H)) (cards.trans stab.symm)
  have inj : Function.Injective (fun k : K => k.val • x) :=
    familyPointEvaluationInjective x K meet
  have bij := inj.bijective_of_nat_card_le n.ge
  have full := ((exercise20RegularIffFactorises x K).mp bij).1
  exact familyNoLargeNormalPointComplementByTransposition x K size full meet

/-- For any transitive action and any base point, regularity in the form
of the bijective orbit map identifies conjugation with the stabilizer action.
In finite degree, transitivity on the remaining points forces a common prime
order by Cauchy's theorem and then commutativity by the characteristic center. -/
theorem action {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]
    (K : Subgroup G) [K.Normal] (x : X)
    (regular : Function.Bijective (fun k : K => k.val • x)) :
    (∃ β : K ≃ X, (∀ k, β k = k.val • x) ∧
      ∀ (h : stabilizer G x) (k : K),
        β (internalConjugationAction K (stabilizer G x) h k) = h.val • β k) ∧
    (Finite X → 2 ≤ Nat.card X →
      (∀ a b : X, a ≠ x → b ≠ x → ∃ h : stabilizer G x, h.val • a = b) →
      ∃ p d : ℕ, p.Prime ∧ 0 < d ∧ Nat.card K = p ^ d ∧ IsMulCommutative K ∧
        (∀ k : K, k ≠ 1 → orderOf k = p) ∧ ∀ k : K, k ^ p = 1) := by
  let β := Equiv.ofBijective _ regular
  refine ⟨⟨β, fun _ => rfl, exercise21ConjugatesCorrespondToStabilizer x K⟩, ?_⟩
  intro finite size double
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp size
  obtain ⟨full,meet⟩ := (exercise20RegularIffFactorises x K).mp regular
  obtain ⟨p,hp,common,comm,d,hd⟩ := exercise21RegularComplementElementary x K full meet double
  have pos : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at hd; omega
  refine ⟨p,d,hp,pos,(Nat.card_congr β).trans hd,comm,common,fun k => ?_⟩
  by_cases hk : k = 1
  · rw [hk, one_pow]
  · rw [← common k hk, pow_orderOf_eq_one]

end Arche.Lessons.Astra.ProductsSemidirectFamilies1.Regular
