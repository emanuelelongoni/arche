import Arche.Lessons.Astra.ClassificationOrder1.Shared
import Arche.Lessons.Astra.ClassificationOrder1.Forms


namespace Arche.Lessons.Astra.ClassificationOrder1.Branch

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
variable {G : Type*} [Group G]
open Shared

lemma conclude (n : Nat.card G = 8) (core : Core G) : Nonabelian G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨core.1,?_⟩
  intro a ha
  have hi := index_half (n := 4) (by decide) n ha
  have eq : a^3 = a⁻¹ := by
    rw [eq_inv_iff_mul_eq_one,← pow_succ,show 3+1 = 4 by decide,← ha,pow_orderOf_eq_one]
  refine ⟨normal_of_index_eq_two hi,hi,?_,eq,fun b hb => (core.2 a ha b hb).1.trans eq.symm,?_⟩
  · change ((zpowers a : Set G)ᶜ).ncard = 4
    rw [Set.ncard_compl,n,show (zpowers a : Set G).ncard = 4 from (Nat.card_zpowers a).trans ha]
  obtain ⟨b,hb⟩ := exists_outside (n := 4) (by decide) n ha
  obtain ⟨i,s,k⟩ := core.2 a ha b hb
  obtain ⟨d,q⟩ := Forms.certificate n a b ha hb i
  rcases s with s|s
  · refine .inl ⟨d s,fun c hc => ⟨(k c hc).trans s,orderOf_eq_prime ((k c hc).trans s) ?_⟩⟩
    exact fun e => hc (e ▸ one_mem _)
  · refine .inr ⟨q s,fun c hc => ⟨(k c hc).trans s,?_⟩⟩
    have e := (k c hc).trans s
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · intro l
      have u := orderOf_dvd_of_pow_eq_one (e.symm.trans l)
      rw [ha] at u
      exact absurd u (by decide)
    · change c^(2*2) = 1
      rw [pow_mul,e,← pow_mul,show 2*2 = 4 by decide,← ha,pow_orderOf_eq_one]

theorem certificate (n : Nat.card G = 8) (nc : ¬ Comm G) : Nonabelian G :=
  conclude n (treeCore n nc)

end Arche.Lessons.Astra.ClassificationOrder1.Branch
