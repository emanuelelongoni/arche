import Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Filters
import Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.OneTwenty
import Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.OneEighty
import Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Examples
import Arche.Lessons.Catalogue.Sylow.IntersectionNormaliser


namespace Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Sieve

open Arche.Lessons.Catalogue.Sylow
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

-- For each rejected order, one prime suffices unless the order is twice odd.
def key : List ℕ := [0,61,31,7,2,5,11,67,17,3,5,71,3,73,37,5,19,7,13,79,2,3,41,83,7,5,43,3,11,89,0,7,23,31,47,5,2,97,7,3,5,101,17,103,13,0,53,107,3,109,11,37,2,113,19,5,29,13,59,7,0,11,61,3,31,5,7,127,2,43,13,131,0,7,67,3,17,137,23,139,5,3,71,11,0,5,73,7,37,149,5,151,19,3,11,31,13,157,79,3,2,7,3,163,41,11,83,167,0,13,5,19,43,173,29,5,11,3,89,179,0,181,7,61,23,5,31,11,47,3,5,191,2,193,97,5,7,197,11,199,5]

abbrev ok (n p d : ℕ) := 1 < d ∧ d % p = 1 ∧ (10 < d ∨ n ∣ d.factorial / 2)
abbrev candidates (n p : ℕ) := n.divisors.filter (ok n p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem table : ∀ i : Fin 141, let n := i.val+60
                                let p := key[i.val]?.getD 0
                                n ∈ [60,105,120,132,144,168,180] ∨ n%4=2 ∨
                                  (p.Prime ∧ p ∣ n ∧ candidates n p = ∅) := by
  decide +kernel

theorem passes (na : ∃ a b : G, a*b ≠ b*a) (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card G) :
    Nat.card (Sylow p G) ∈ candidates (Nat.card G) p := by
  have := Fact.mk hp
  obtain ⟨_,_,gt,_,dv⟩ := Filters.certificate na
  obtain ⟨d,r⟩ := allowed (G := G) (p := p)
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨d,Nat.card_pos.ne'⟩,
    gt p hp hd,r,Or.inr (dv p hp hd)⟩

theorem force (na : ∃ a b : G, a*b ≠ b*a) {n : ℕ} (h : Nat.card G = n)
    (p d : ℕ) (hp : p.Prime) (hd : p ∣ n) (only : candidates n p = {d}) :
    Nat.card (Sylow p G) = d := by
  have mem := passes na p hp (h.symm ▸ hd)
  rw [h,only,Finset.mem_singleton] at mem
  exact mem

theorem sieve (na : ∃ a b : G, a*b ≠ b*a) (hi : Nat.card G ≤ 200) :
    Nat.card G ∈ [60,105,120,132,144,168,180] := by
  have lo : 60 ≤ Nat.card G := by
    by_contra! h
    obtain ⟨x,y,e⟩ := na
    exact e ((NoSimpleGroupBelowSixty.order_by_order h).2.2 x y)
  have t := table ⟨Nat.card G - 60,by omega⟩
  dsimp only at t
  rw [show Nat.card G - 60 + 60 = Nat.card G by omega] at t
  rcases t with ok | odd | ⟨hp,hd,e⟩
  · exact ok
  · exact ((Filters.certificate na).2.1 (Nat.card G/2) ⟨Nat.card G/4,by omega⟩ (by omega)).elim
  · have mem := passes na _ hp hd
    rw [e] at mem
    contradiction

theorem count (na : ∃ a b : G, a*b ≠ b*a) {n : ℕ} (h : Nat.card G = n)
    (p d m : ℕ) [Fact p.Prime] (fac : n = p^1*m) (hm : ¬ p ∣ m)
    (only : candidates n p = {d}) : {g : G | orderOf g = p}.ncard = d*(p-1) := by
  have hc (P : Sylow p G) : Nat.card P = p := by
    simpa using sylowCard (p := p) (h.trans fac) hm P
  rw [elementsOfOrder hc,force na h p d Fact.out (by rw [fac,pow_one]; exact dvd_mul_right _ _) only]

omit [IsSimpleGroup G] in
theorem bound (G : Type*) [Group G] [Finite G] (p q : ℕ) (ne : p ≠ q) :
    {g : G | orderOf g = p}.ncard + {g : G | orderOf g = q}.ncard ≤ Nat.card G := by
  rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hp hq => ne (Eq.trans (Eq.symm hp) hq))]
  exact Set.ncard_le_card _

theorem reject144 (na : ∃ a b : G, a*b ≠ b*a) (h : Nat.card G = 144) : False := by
  have c := force na h 3 16 (by decide) (by decide) (by decide)
  have main := IntersectionNormaliser.sylow_intersection_normaliser (p:=3) (a:=2) (m:=16)
    (by decide) (show Nat.card G = 3^2*16 from h) (by decide)
  obtain ⟨P,Q,ne,rel⟩ := main.2 (by rw [c]; decide)
  let M := Subgroup.normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)
  obtain ⟨nt,_,le⟩ := (main.1 P Q _ M ne rfl rel rfl).2.2.2 inferInstance (by decide)
  have gt := Subgroup.one_lt_index_of_ne_top nt
  have dv := Filters.divides (by omega) M gt
  rw [h] at dv
  exact (by decide : ∀ i : Fin 5, 1 < i.val → ¬ 144 ∣ i.val.factorial / 2)
    ⟨M.index, Nat.lt_succ_of_le le⟩ gt dv

universe u

theorem certificate : (∀ (G : Type u) [Group G] [Finite G] [IsSimpleGroup G],
    (∃ a b : G, a*b ≠ b*a) → Nat.card G ≤ 200 → Nat.card G = 60 ∨ Nat.card G = 168) ∧
    Examples.Claim.{u} := by
  refine ⟨?_,Examples.examples⟩
  intro G _ _ simple na hi
  have mem := sieve na hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h
  · exact Or.inl h
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have b := bound G 7 5 (by decide)
    rw [count na h 7 15 15 rfl (by decide) (by decide),
      count na h 5 21 21 rfl (by decide) (by decide),h] at b
    omega
  · exact (OneTwenty.index_three h simple).elim
  · have : Fact (Nat.Prime 11) := ⟨by decide⟩
    have b := bound G 11 3 (by decide)
    rw [count na h 11 12 12 rfl (by decide) (by decide),
      count na h 3 22 44 rfl (by decide) (by decide),h] at b
    omega
  · exact (reject144 na h).elim
  · exact Or.inr h
  · exact (OneEighty.certificate h simple).elim

end Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Sieve
