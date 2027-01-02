import Arche.Lessons.GroupSeries.Tools

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
namespace Arche.Lessons.Astra.SolvableDerivedSeries1.Abelian
universe u

private lemma single (G : Type u) [Group G] (h : (Nat.card G).Prime) :
    (oneStep G).FactorsHave (fun Q _ => (Nat.card Q).Prime) := by
  intro i
  change Fin 1 at i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change FactorHas (fun Q _ => (Nat.card Q).Prime) (⊤ : Subgroup G) ⊥
  obtain ⟨hn,⟨e⟩⟩ := factor_bot_equiv (⊤ : Subgroup G)
  refine ⟨hn,?_⟩
  dsimp only
  rw [Nat.card_congr e.toEquiv,Subgroup.card_top]
  exact h

theorem refine_abelian (G : Type u) [Group G] [Finite G] (h : ∀ x y : G, x*y=y*x) :
    ∃ S : Series G, S.FactorsHave (fun Q _ => (Nat.card Q).Prime) := by
  generalize hk : Nat.card G = k
  induction k using Nat.strong_induction_on generalizing G with
  | ind k ih =>
    rcases subsingleton_or_nontrivial G with hs|ht
    · refine ⟨trivialSeries G,fun i => ?_⟩
      exact Fin.elim0 i
    obtain ⟨a,ha⟩ := exists_ne (1 : G)
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd ((not_congr orderOf_eq_one_iff).mpr ha)
    let c := a ^ (orderOf a / q)
    let C := Subgroup.zpowers c
    have hc : Nat.card C = q :=
      (Nat.card_zpowers c).trans (orderOf_pow_orderOf_div (orderOf_pos a).ne' hd)
    have hn : C.Normal := by
      constructor
      intro x hx y
      rw [h y x,mul_assoc,mul_inv_cancel,mul_one]
      exact hx
    have hlt : Nat.card (G ⧸ C) < k := by
      rw [← hk,C.card_eq_card_quotient_mul_card_subgroup,hc]
      exact lt_mul_of_one_lt_right Nat.card_pos hq.one_lt
    have comm (x y : G ⧸ C) : x*y = y*x := by
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective C x
      obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective C y
      rw [← map_mul,← map_mul,h]
    obtain ⟨S,hS⟩ := ih _ hlt (G ⧸ C) comm rfl
    refine ⟨splice S (oneStep C),splice_factorsHave ?_ hS (single C (hc.symm ▸ hq))⟩
    rintro Q R _ _ ⟨e⟩ hp
    exact (Nat.card_congr e.toEquiv) ▸ hp

end Arche.Lessons.Astra.SolvableDerivedSeries1.Abelian
