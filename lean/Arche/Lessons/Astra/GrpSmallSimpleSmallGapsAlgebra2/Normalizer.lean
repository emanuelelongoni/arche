import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared
import Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Burnside

/-! Step 3. The normal complement theorem and the image in the automorphism group. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Normalizer

open Set Function Subgroup
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


variable {G : Type*} [Group G] [Finite G] {t : G}

theorem six [k : IsKleinFour G] : Nat.card (MulAut G) = 6 := by
  classical
  let f (a : MulAut G) : Equiv.Perm {x : G // x ≠ 1} :=
    a.toEquiv.subtypeEquiv (fun _ => by simp)
  have inj : Injective f := by
    intro a b e
    ext x
    by_cases h : x = 1
    · simp [h]
    · exact congrArg Subtype.val (Equiv.congr_fun e ⟨x,h⟩)
  have sur : Surjective f := by
    intro u
    let a : MulAut G := IsKleinFour.mulEquiv (Equiv.Perm.ofSubtype u)
      (Equiv.Perm.ofSubtype_apply_of_not_mem u (not_not.mpr rfl))
    exact ⟨a,Equiv.ext fun x => Subtype.ext (Equiv.Perm.ofSubtype_apply_coe u x)⟩
  have n : Nat.card {x : G // x ≠ 1} = 3 :=
    (Nat.card_coe_set_eq {x : G | x ≠ 1}).trans (nonidentity k.card_four)
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_perm,n]
  decide

omit [Finite G] in
theorem self_c (sz : Nat.card (C t) = 4) : Subgroup.centralizer (C t : Set G) = C t := by
  have : IsMulCommutative (C t) := PgroupsOrderPSquared1.Abelian.quotient (p := 2) sz
  exact le_antisymm (fun _ h => mem_centralizer_singleton_iff.mpr (h t (memC t)).symm)
    (le_centralizer_iff_isMulCommutative.mpr this)

theorem no_complement [IsSimpleGroup G] (na : ¬ IsMulCommutative G) (T : Sylow 2 G)
    (sz : Nat.card T.toSubgroup = 4) :
    ¬ normalizer (T : Set G) ≤ Subgroup.centralizer (T : Set G) := by
  intro h
  let V := MonoidHom.transferSylow T h
  have kr : Nat.card V.ker = T.toSubgroup.index :=
    (ExtensionsBurnsideNormalComplement1.Burnside.direct T h).2.2.2.1
  have eq := T.toSubgroup.index_mul_card
  rw [sz] at eq
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal V.ker with bot|top
  · rw [bot,card_bot] at kr
    have d : Nat.card G = 2^2 := by omega
    exact na (PgroupsOrderPSquared1.Abelian.quotient (p := 2) d)
  · rw [top,card_top] at kr
    have := Nat.card_pos (α := G)
    omega

abbrev imageAut (S : Subgroup G) := S.normalizerMonoidHom.range

omit [Finite G] in
theorem automorphisms {S : Subgroup G} (e : Subgroup.centralizer (S : Set G) = S) :
    Nat.card (imageAut S) = S.relIndex (normalizer (S : Set G)) := by
  unfold imageAut
  rw [← index_ker, normalizerMonoidHom_ker,e]; rfl

theorem action [IsSimpleGroup G] (na : ¬ IsMulCommutative G) (sz : Nat.card (C t) = 4)
    (syl : ∃ T : Sylow 2 G, T.toSubgroup = C t) :
    IsKleinFour (C t) ∧ Nonempty (C t ≃* Klein) ∧ Nat.card (imageAut (C t)) = 3 ∧
    Nat.card (normalizer (C t : Set G)) = 12 := by
  obtain ⟨T,eq⟩ := syl
  have nd : ¬2 ∣ (C t).index := by rw [← eq]; exact T.not_dvd_index
  have bad : ¬ normalizer (C t : Set G) ≤ Subgroup.centralizer (C t : Set G) := by
    rw [← eq]
    exact no_complement na T (eq.symm ▸ sz)
  rw [self_c sz] at bad
  let S := C t
  let H := imageAut S
  have ci : Nat.card H = S.relIndex (normalizer (S : Set G)) := automorphisms (self_c sz)
  have gt : Nat.card H ≠ 1 := fun e => bad (relIndex_eq_one.mp (ci.symm.trans e))
  have odd : ¬ 2 ∣ Nat.card H := by
    rw [ci]
    exact fun d => nd (d.trans (relIndex_dvd_index_of_le le_normalizer))
  have dvd := H.card_subgroup_dvd_card
  have no : ¬ IsCyclic S := by
    intro h
    rw [IsCyclic.card_mulAut,show Nat.card S = 4 from sz,
      show Nat.totient 4 = 2 by decide] at dvd
    exact odd (dvd_of_eq ((Nat.dvd_prime Nat.prime_two).mp dvd |>.resolve_left gt).symm)
  obtain ⟨k,iso⟩ := klein (G := S) sz (fun x hx => by
    have d := orderOf_dvd_natCard x
    rw [show Nat.card S = 4 from sz] at d
    rcases PgroupsOrderPSquared1.Abelian.sizes (p := 2) d with e|e|e
    · exact (hx (orderOf_eq_one_iff.mp e)).elim
    · exact e
    · exact (no (isCyclic_of_orderOf_eq_card x (e.trans sz.symm))).elim)
  rw [six] at dvd
  have three : Nat.card H = 3 := by
    have l := Nat.le_of_dvd (show 0 < 6 by decide) dvd
    have pos := Nat.card_pos (α := H)
    have num : ∀ n : ℕ, n ≠ 1 → (¬2 ∣ n) → n ∣ 6 → 0 < n → n ≤ 6 → n = 3 := by
      intro n a b c d e
      interval_cases n <;> first | rfl | exact (a rfl).elim | exact (b (by decide)).elim | exact ((by decide : ¬5 ∣ 6) c).elim
    exact num _ gt odd dvd pos l
  refine ⟨k,iso,three,?_⟩
  have c := (S.subgroupOf (normalizer (S : Set G))).index_mul_card
  have sub : S ≤ normalizer (S : Set G) := le_normalizer
  rw [Nat.card_congr (subgroupOfEquivOfLe sub).toEquiv,show Nat.card S = 4 from sz,
    show (S.subgroupOf (normalizer (S : Set G))).index = 3 from ci.symm.trans three] at c
  exact c.symm

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Normalizer
