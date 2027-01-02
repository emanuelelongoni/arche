import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevGrpSylowOrderPqHowManyGroups2.Affine
open Subgroup MulAction
variable {q : ℕ} [Fact q.Prime] (c : (ZMod q)ˣ)

def maps : Subgroup (Equiv.Perm (ZMod q)) where
  carrier := {g | ∃ u ∈ zpowers c, ∃ d : ZMod q, ∀ x, g x = u.val * x + d}
  one_mem' := ⟨1, one_mem _, 0, by simp⟩
  mul_mem' := by
    rintro g h ⟨u, hu, d, hd⟩ ⟨v, hv, e, he⟩
    refine ⟨u*v, mul_mem hu hv, u.val*e+d, fun x => ?_⟩
    change g (h x) = _
    rw [hd,he,Units.val_mul]
    ring
  inv_mem' := by
    rintro g ⟨u, hu, d, hd⟩
    refine ⟨u⁻¹, inv_mem hu, -((u⁻¹).val*d), fun x => ?_⟩
    apply g.injective
    change g (g.symm x) = _
    rw [Equiv.apply_symm_apply,hd,mul_add,mul_neg,← mul_assoc,← mul_assoc]
    rw [Units.mul_inv,one_mul,one_mul]; abel

def entry (u : zpowers c) (d : ZMod q) : maps c :=
  ⟨{ toFun := fun x => u.val.val*x+d
     invFun := fun y => (u.val⁻¹).val*(y-d)
     left_inv := by intro x; dsimp only; rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
     right_inv := by intro y; dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel] },
   u.val,u.property,d,fun _ => rfl⟩

lemma count : Nat.card (maps c) = orderOf c * q := by
  let F : zpowers c × ZMod q → maps c := fun z => entry c z.1 z.2
  have h : Function.Bijective F := by
    constructor
    · rintro ⟨u,d⟩ ⟨v,e⟩ he
      have H (x : ZMod q) : u.val.val*x+d = v.val.val*x+e :=
        congrArg (fun g : maps c => g.val x) he
      have hd : d = e := by simpa using H 0
      subst e
      have hu : u = v := Subtype.ext (Units.ext (by simpa using H 1))
      rw [hu]
    · rintro ⟨g,u,hu,d,hd⟩
      exact ⟨(⟨u,hu⟩,d), Subtype.ext (Equiv.ext fun x => (hd x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective F h),Nat.card_prod,Nat.card_zpowers,
    Nat.card_eq_fintype_card,ZMod.card]


lemma stab_count (t : ZMod q) : Nat.card (stabilizer (maps c) t) = orderOf c := by
  let F : zpowers c → stabilizer (maps c) t := fun u =>
    ⟨entry c u (t-u.val.val*t), mem_stabilizer_iff.mpr (show u.val.val*t+(t-u.val.val*t)=t by abel)⟩
  have h : Function.Bijective F := by
    constructor
    · intro u v huv
      have H := congrArg (fun g : stabilizer (maps c) t => g.val.val (t+1)) huv
      change u.val.val*(t+1)+(t-u.val.val*t) = v.val.val*(t+1)+(t-v.val.val*t) at H
      apply Subtype.ext
      apply Units.ext
      linear_combination H
    · rintro ⟨⟨g,u,hu,d,hd⟩,hg⟩
      change g t = t at hg
      rw [hd] at hg
      refine ⟨⟨u,hu⟩, Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
      change u.val*x+(t-u.val*t) = g x
      rw [hd]
      linear_combination -hg
  rw [← Nat.card_congr (Equiv.ofBijective F h), Nat.card_zpowers]

theorem certificate :
    (∀ g : Equiv.Perm (ZMod q), g ∈ maps c ↔
      ∃ (i : ℕ) (d : ZMod q), ∀ x, g x = c.val^i*x+d) ∧
    Nat.card (maps c) = orderOf c * q ∧
    ∀ p : ℕ, p.Prime → p < q → orderOf c = p →
      Set.BijOn (fun t : ZMod q => stabilizer (maps c) t) Set.univ {H : Subgroup (maps c) | Nat.card H = p} := by
  refine ⟨fun g => ?_, count c, ?_⟩
  · constructor
    · rintro ⟨u,hu,d,hd⟩
      obtain ⟨i,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hu
      exact ⟨i,d,by simpa only [Units.val_pow_eq_pow_val] using hd⟩
    · rintro ⟨i,d,hd⟩
      exact ⟨c^i,pow_mem (mem_zpowers c) _,d,by simpa only [Units.val_pow_eq_pow_val] using hd⟩
  intro p hp hpq hc
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun t _ => (stab_count c t).trans hc, ?_, ?_⟩
  · intro t _ s _ h
    let g := entry c ⟨c,mem_zpowers c⟩ (t-c.val*t)
    have hg : g ∈ stabilizer (maps c) t :=
      mem_stabilizer_iff.mpr (show c.val*t+(t-c.val*t)=t by abel)
    dsimp only at h
    rw [h] at hg
    change c.val*s+(t-c.val*t) = s at hg
    have hn : c.val - 1 ≠ 0 := sub_ne_zero.mpr fun e =>
      hp.ne_one (hc.symm.trans (orderOf_eq_one_iff.mpr (Units.ext e)))
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (c.val-1)*(t-s)=0 by linear_combination -hg)).resolve_left hn)
  · intro H hH
    change Nat.card H = p at hH
    have hP : IsPGroup p H := IsPGroup.of_card (n := 1) (by simpa using hH)
    have nd : ¬ p ∣ Nat.card (ZMod q) := by
      rw [Nat.card_eq_fintype_card,ZMod.card]
      exact fun h => hpq.ne ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : q.Prime)).mp h)
    obtain ⟨t,ht⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (ZMod q) nd
    have le : H ≤ stabilizer (maps c) t :=
      fun g hg => mem_stabilizer_iff.mpr (mem_fixedPoints.mp ht ⟨g,hg⟩)
    exact ⟨t,Set.mem_univ _,(Subgroup.eq_of_le_of_card_ge le (by rw [stab_count,hc,hH])).symm⟩

end Arche.Lessons.Astra.ClaimsDevGrpSylowOrderPqHowManyGroups2.Affine
