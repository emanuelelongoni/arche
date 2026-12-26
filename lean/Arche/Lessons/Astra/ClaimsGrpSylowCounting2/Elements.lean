import Mathlib.GroupTheory.Sylow

namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Elements
open Subgroup

variable {G : Type*} [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime]

theorem size (h : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G) (S : Sylow p G) :
    Nat.card S = p := by
  obtain ⟨k,hk⟩ := S.isPGroup.exists_card_eq
  have hd := S.dvd_card_of_dvd_card h
  have hu := S.toSubgroup.card_subgroup_dvd_card
  change Nat.card S ∣ Nat.card G at hu
  rw [hk] at hd hu ⊢
  match k with
  | 0 => exact (hp.out.not_dvd_one (by simpa using hd)).elim
  | 1 => simp
  | k+2 => exact (h2 ((pow_dvd_pow p (by omega : 2 ≤ k+2)).trans hu)).elim

theorem elements (h : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G) :
    Nat.card {g : G // orderOf g = p} = Nat.card (Sylow p G) * (p - 1) := by
  classical
  let := Fintype.ofFinite (Sylow p G)
  have hc := size p h h2
  have ho (S : Sylow p G) (x : S) (hx : x ≠ 1) : orderOf (x : G) = p := by
    have d := S.toSubgroup.orderOf_dvd_natCard x.property
    change orderOf (x : G) ∣ Nat.card S at d
    rw [hc S] at d
    exact (Nat.dvd_prime hp.out).mp d |>.resolve_left fun e =>
      hx (Subtype.ext (orderOf_eq_one_iff.mp e))
  let f : (Σ S : Sylow p G, {x : S // x ≠ 1}) → {g : G // orderOf g = p} :=
    fun a => ⟨a.2.val.val, ho a.1 _ a.2.property⟩
  have gen (S : Sylow p G) (x : {x : S // x ≠ 1}) : zpowers (x.val.val) = S.toSubgroup := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le_of_mem x.val.property)
    rw [Nat.card_zpowers, ho S _ x.property]
    exact (hc S).le
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨S,x⟩ ⟨T,y⟩ e
      have ex : x.val.val = y.val.val := congrArg Subtype.val e
      have st : S = T := Sylow.ext ((gen S x).symm.trans ((congrArg zpowers ex).trans (gen T y)))
      subst T
      exact congrArg (Sigma.mk S) (Subtype.ext (Subtype.ext ex))
    · rintro ⟨g,hg⟩
      have hg' : Nat.card (zpowers g) = p ^ (Nat.card G).factorization p := by
        let S : Sylow p G := Classical.arbitrary _
        rw [Nat.card_zpowers, hg, ← S.card_eq_multiplicity, hc]
      refine ⟨⟨Sylow.ofCard _ hg', ⟨⟨g, mem_zpowers g⟩, ?_⟩⟩, rfl⟩
      intro e
      have eg : g = 1 := congrArg Subtype.val e
      exact hp.out.ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr eg))
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma]
  have count (S : Sylow p G) : Nat.card {x : S // x ≠ 1} = p - 1 := by
    let := Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : S => x = 1),
      Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (hc S)
  simp_rw [count]
  simp [Nat.card_eq_fintype_card]

end Arche.Lessons.Astra.ClaimsGrpSylowCounting2.Elements
