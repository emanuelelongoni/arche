import Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.Filters
import Arche.Drills.Items.ProductSize

namespace Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.OneEighty

open Subgroup Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Arche.Drills.Items.ProductSize
open scoped Pointwise IsMulCommutative

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- At index two, the image would be a proper nontrivial normal subgroup of A₆. -/
private theorem impossible (h : Nat.card G = 180) (f : G →* alternatingGroup (Fin 6))
    (inj : Function.Injective f) : False := by
  have simple : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have size : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]; rfl
  have count : Nat.card f.range = 180 :=
    (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm.trans h
  have idx : f.range.index = 2 := by
    have e := f.range.index_mul_card
    rw [count,size] at e
    omega
  rcases (normal_of_index_eq_two idx).eq_bot_or_eq_top with bot|top
  · rw [bot,card_bot] at count
    contradiction
  · rw [top,index_top] at idx
    contradiction

private theorem overlap (h : Nat.card G = 180) (n5 : Nat.card (Sylow 5 G) = 36)
    (n3 : Nat.card (Sylow 3 G) = 10) (c3 : ∀ P : Sylow 3 G, Nat.card P = 9) :
    ∃ P Q : Sylow 3 G, P ≠ Q ∧ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 3 := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let five := {x : G | orderOf x = 5}
  have c5 : five.ncard = 144 := by
    have sz (P : Sylow 5 G) : Nat.card P = 5 :=
      sylowCard (p := 5) (n := 1) (m := 36) h (by decide) P
    exact (elementsOfOrder sz).trans (by rw [n5])
  let pieces (P : Sylow 3 G) := (P : Set G) \ {1}
  have each (P : Sylow 3 G) : (pieces P).ncard = 8 := by
    unfold pieces
    rw [Set.ncard_sdiff_singleton_of_mem
      (show (1 : G) ∈ (P : Set G) from P.toSubgroup.one_mem),← Nat.card_coe_set_eq]
    exact congrArg (· - 1) (c3 P)
  have pair : ∃ P Q : Sylow 3 G, P ≠ Q ∧ ¬ Disjoint (pieces P) (pieces Q) := by
    by_contra! no
    let := Fintype.ofFinite (Sylow 3 G)
    have count : (⋃ P, pieces P).ncard = 80 := by
      rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (fun P Q => no P Q),
        finsum_eq_sum_of_fintype]
      simp only [each,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,n3]
    have dis : Disjoint five (⋃ P, pieces P) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx hm
      obtain ⟨P,hP⟩ := Set.mem_iUnion.mp hm
      have dv := P.toSubgroup.orderOf_dvd_natCard hP.1
      rw [show orderOf x = 5 from hx,c3] at dv
      exact (by decide : ¬ 5 ∣ 9) dv
    have off : (1 : G) ∉ five ∪ ⋃ P, pieces P := by simp [five,pieces]
    have bound := Set.ncard_le_card (insert (1 : G) (five ∪ ⋃ P, pieces P))
    rw [Set.ncard_insert_of_notMem off,Set.ncard_union_eq dis,c5,count,h] at bound
    omega
  obtain ⟨P,Q,ne,meet⟩ := pair
  obtain ⟨x,hp,hq⟩ := Set.not_disjoint_iff.mp meet
  let D := P.toSubgroup ⊓ Q.toSubgroup
  have small : Nat.card D < 9 := by
    by_contra! large
    exact ne (Sylow.ext ((eq_of_le_of_card_ge (show D ≤ P.toSubgroup from inf_le_left)
      ((c3 P).trans_le large)).symm.trans (eq_of_le_of_card_ge inf_le_right ((c3 Q).trans_le large))))
  have big : 1 < Nat.card D := D.one_lt_card_iff_ne_bot.mpr fun bot =>
    hp.2 (show x = 1 from (mem_bot.mp (bot ▸ (show x ∈ D from ⟨hp.1,hq.1⟩))))
  have dvd : Nat.card D ∣ 9 := (card_dvd_of_le (show D ≤ P.toSubgroup from inf_le_left)).trans
    (dvd_of_eq (c3 P))
  refine ⟨P,Q,ne,?_⟩
  change Nat.card D = 3
  have div := Nat.mem_divisors.mpr ⟨dvd,by decide⟩
  rw [show Nat.divisors 9 = {1,3,9} by decide] at div
  simp only [Finset.mem_insert,Finset.mem_singleton] at div
  exact ((div.resolve_left big.ne').resolve_right small.ne)


private theorem normalizer_bound (P Q : Subgroup G) (hp : Nat.card P = 9)
    (hq : Nat.card Q = 9) (hd : Nat.card (P ⊓ Q : Subgroup G) = 3) :
    27 ≤ Nat.card (normalizer ((P ⊓ Q : Subgroup G) : Set G)) ∧
    9 ∣ Nat.card (normalizer ((P ⊓ Q : Subgroup G) : Set G)) := by
  let D := P ⊓ Q
  let N := normalizer (D : Set G)
  have incl (B : Subgroup G) (size : Nat.card B = 9) (le : D ≤ B) : B ≤ N := by
    have comm : IsMulCommutative B := IsPGroup.isMulCommutative_of_card_eq_prime_sq
      (p := 3) size
    exact (le_centralizer B).trans ((centralizer_le le).trans (centralizer_le_normalizer _))
  have p := incl P hp inf_le_left
  have q := incl Q hq inf_le_right
  have sub : (P : Set G) * (Q : Set G) ⊆ (N : Set G) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact N.mul_mem (p hx) (q hy)
  have slabs3 := ncard_slabs P Q
  rw [hp,hd] at slabs3
  have lower := Set.ncard_le_ncard sub
  rw [ncard_product,hq,← Nat.card_coe_set_eq] at lower
  exact ⟨(show 27 ≤ (slabs P Q).ncard * 9 by omega).trans lower,hp ▸ card_dvd_of_le p⟩


theorem certificate (h : Nat.card G = 180) : ¬ IsSimpleGroup G := by
  intro simple
  have large : 2 < Nat.card G := by omega
  have np : ¬ (Nat.card G).Prime := by rw [h]; norm_num
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have c5 (P : Sylow 5 G) : Nat.card P = 5 :=
    sylowCard (p := 5) (n := 1) (m := 36) h (by decide) P
  have c3 (P : Sylow 3 G) : Nat.card P = 9 :=
    sylowCard (p := 3) (n := 2) (m := 20) h (by decide) P
  obtain ⟨P₅⟩ := Sylow.nonempty (p := 5) (G := G)
  have cases5 : Nat.card (Sylow 5 G) = 6 ∨ Nat.card (Sylow 5 G) = 36 := by
    have gt := (Filters.sylow large np 5 (by rw [h]; decide)).1
    have dv := P₅.card_dvd_index
    rw [index_eq_card_div,c5,h] at dv
    have mem : Nat.card (Sylow 5 G) ∈ (Nat.divisors 36).filter
        (fun k => 1 < k ∧ k % 5 = 1) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,by decide⟩,gt,card_sylow_modEq_one 5 G⟩
    rw [show (Nat.divisors 36).filter (fun k => 1 < k ∧ k % 5 = 1) = {6,36} by decide] at mem
    simpa only [Finset.mem_insert,Finset.mem_singleton] using mem
  rcases cases5 with six|many
  · rw [P₅.card_eq_index_normalizer] at six
    obtain ⟨f,inj⟩ := Filters.embed large _ 6 six (by decide)
    exact impossible h f inj
  have ten : Nat.card (Sylow 3 G) = 10 := by
    obtain ⟨gt,test⟩ := Filters.sylow large np 3 (by rw [h]; decide)
    obtain ⟨P₃⟩ := Sylow.nonempty (p := 3) (G := G)
    have dv := P₃.card_dvd_index
    rw [index_eq_card_div,c3,h] at dv
    have mem : Nat.card (Sylow 3 G) ∈ (Nat.divisors 20).filter
        (fun k => 1 < k ∧ k % 3 = 1) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,by decide⟩,gt,card_sylow_modEq_one 3 G⟩
    rw [show (Nat.divisors 20).filter (fun k => 1 < k ∧ k % 3 = 1) = {4,10} by decide,
      Finset.mem_insert,Finset.mem_singleton] at mem
    exact mem.resolve_left (fun four => by rw [h,four] at test; revert test; decide)
  obtain ⟨P,Q,_,d⟩ := overlap h many ten c3
  let D := P.toSubgroup ⊓ Q.toSubgroup
  let N := normalizer (D : Set G)
  obtain ⟨bound,dvd⟩ : 27 ≤ Nat.card N ∧ 9 ∣ Nat.card N :=
    normalizer_bound _ _ (c3 P) (c3 Q) d
  have proper : N ≠ ⊤ := by
    intro top
    have norm : D.Normal := normalizer_eq_top_iff.mp top
    change Nat.card D = 3 at d
    rcases norm.eq_bot_or_eq_top with e|e
    · rw [e,card_bot] at d
      contradiction
    · rw [e,card_top,h] at d
      contradiction
  have gt := one_lt_index_of_ne_top proper
  have test := Filters.divides large N gt
  rw [h] at test
  obtain ⟨k,hk⟩ := dvd
  have fact := N.index_mul_card
  rw [h,hk] at fact
  have eq : N.index * k = 20 := by
    rw [mul_left_comm] at fact
    omega
  have upper : N.index ≤ 6 := by nlinarith
  have mem : N.index ∈ (Nat.divisors 20).filter (fun i => 1 < i ∧ i ≤ 6) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨k,eq.symm⟩,by decide⟩,gt,upper⟩
  rw [show (Nat.divisors 20).filter (fun i => 1 < i ∧ i ≤ 6) = {2,4,5} by decide,
    Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with e|e|e <;> rw [e] at test <;> revert test <;> decide

end Arche.Lessons.Astra.ClassificationSimpleGroupsUpTo1.OneEighty
