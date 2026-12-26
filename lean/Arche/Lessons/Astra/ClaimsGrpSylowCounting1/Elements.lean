import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check04
import Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! The two drills on counting elements in `grp.sylow.counting`. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Elements

open Subgroup Arche.Developments.SylowSimpleOrdersWhatANumberForbids
open Shared

variable {G : Type*} [Group G]

/-- When p occurs just once, all nonidentity elements in each Sylow subgroup
have order p and each element of order p generates its unique Sylow subgroup. -/
theorem count_once [Finite G] {p m : ℕ} [Fact p.Prime] (hG : Nat.card G = p*m) (hm : ¬ p ∣ m) :
    (∀ P : Sylow p G, Nat.card P = p ∧ {x : G | x ∈ P ∧ orderOf x = p}.ncard = p-1) ∧
    (∀ P Q : Sylow p G, P ≠ Q → ∀ x : G, x ∈ P → x ∈ Q → x = 1) ∧
    (∀ x : G, orderOf x = p → ∃! P : Sylow p G, x ∈ P) ∧
    {x : G | orderOf x = p}.ncard = Nat.card (Sylow p G) * (p-1) := by
  have hp : p.Prime := Fact.out
  have size (P : Sylow p G) : Nat.card P = p := by
    simpa using sylowCard (p := p) (n := 1) (m := m) (by simpa using hG) hm P
  have ord (P : Sylow p G) (x : G) (hx : x ∈ P) (ne : x ≠ 1) : orderOf x = p := by
    have d := orderOf_dvd_natCard (⟨x,hx⟩ : P.toSubgroup)
    rw [size] at d
    have e : orderOf x ∣ p := by rw [← Subgroup.orderOf_coe (⟨x,hx⟩ : P.toSubgroup)] at d; exact d
    exact (hp.eq_one_or_self_of_dvd _ e).resolve_left (mt orderOf_eq_one_iff.mp ne)
  have gen (P : Sylow p G) (x : G) (hx : x ∈ P) (ho : orderOf x = p) :
      zpowers x = P.toSubgroup := by
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hx)
    rw [Nat.card_zpowers,ho,size]
  have unique (x : G) (ho : orderOf x = p) : ∃! P : Sylow p G, x ∈ P := by
    obtain ⟨P,hP⟩ := memSome (p := p) (k := 1) (by simpa using ho)
    exact ⟨P,hP,fun Q hQ => Sylow.ext ((gen Q x hQ ho).symm.trans (gen P x hP ho))⟩
  refine ⟨fun P => ⟨size P,?_⟩,?_,unique,elementsOfOrder size⟩
  · have eq : {x : G | x ∈ P ∧ orderOf x = p} = (P : Set G) \ {1} := by
      ext x
      exact ⟨fun h => ⟨h.1,fun e => hp.ne_one (h.2.symm.trans (orderOf_eq_one_iff.mpr e))⟩,
        fun h => ⟨h.1,ord P x h.1 h.2⟩⟩
    rw [eq,Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ (P : Set G) from P.toSubgroup.one_mem),← Nat.card_coe_set_eq]
    exact congrArg (· - 1) (size P)
  · intro P Q ne x hP hQ
    by_contra hn
    exact ne ((unique x (ord P x hP hn)).unique hP hQ)

/-- `from-elements-to-subgroups`. The two elements per subgroup and uniqueness
hold for every group of order 168, before assuming the number of elements. -/
theorem from_elements_to_subgroups (hG : Nat.card G = 168) :
    (3 ∣ 168 ∧ ¬ 3^2 ∣ 168) ∧
    (∀ P : Sylow 3 G, Nat.card P = 3 ∧ {x : G | x ∈ P ∧ orderOf x = 3}.ncard = 2) ∧
    (∀ x : G, orderOf x = 3 → ∃! P : Sylow 3 G, x ∈ P) ∧
    {x : G | orderOf x = 3}.ncard = Nat.card (Sylow 3 G) * 2 ∧
    ({x : G | orderOf x = 3}.ncard = 56 → Nat.card (Sylow 3 G) = 28) ∧
    56 / 2 = 28 ∧ 28 ∣ 56 ∧ 28 % 3 = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a,_,b,c⟩ := count_once (p := 3) (m := 56) hG (by decide)
  exact ⟨by decide,a,b,c,by omega,by decide⟩

/-- If six Sylow 5-subgroups existed, counting first forces a normal subgroup
of order 3. In the quotient of order 10 all Sylow 5-subgroups have the same
image. Its preimage of order 15 cannot contain 24 elements of order 5. -/
private theorem impossible (hG : Nat.card G = 30) : Nat.card (Sylow 5 G) ≠ 6 := by
  intro six
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have th := Check04.thirty hG
  have three := th.2.2.1.resolve_left (by omega)
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  let N := P.toSubgroup
  have : N.Normal := normalOfOne three P
  have size : Nat.card N = 3 := ((count_once (p := 3) (m := 10) hG (by decide)).1 P).1
  have qsize : Nat.card (G ⧸ N) = 10 := by
    have e := card_eq_card_quotient_mul_card_subgroup N
    rw [size,hG] at e
    omega
  have one : Nat.card (Sylow 5 (G ⧸ N)) = 1 := by
    simpa using Check04.cases (p := 5) (S := [1]) qsize (by decide) (by decide)
  have : Subsingleton (Sylow 5 (G ⧸ N)) := (Nat.card_eq_one_iff_unique.mp one).1
  obtain ⟨Q⟩ := Sylow.nonempty (p := 5) (G := G ⧸ N)
  have cq : Nat.card Q.toSubgroup = 5 :=
    ((count_once (p := 5) (m := 2) qsize (by decide)).1 Q).1
  let H := Q.toSubgroup.comap (QuotientGroup.mk' N)
  have ih : H.index = 2 := by
    have e := Q.toSubgroup.card_mul_index
    rw [cq,qsize] at e
    rw [show H.index = Q.toSubgroup.index from
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
    omega
  have contain : {x : G | orderOf x = 5} ⊆ (H : Set G) := by
    intro x hx
    obtain ⟨S,hS,_⟩ := (count_once (p := 5) (m := 6) hG (by decide)).2.2.1 x hx
    change QuotientGroup.mk' N x ∈ Q.toSubgroup
    rw [Subsingleton.elim Q (S.mapSurjective (QuotientGroup.mk'_surjective N)),
      Sylow.coe_mapSurjective]
    exact mem_map_of_mem _ hS
  have bound := Set.ncard_le_ncard contain (Set.toFinite _)
  rw [th.1 (by omega),← Nat.card_coe_set_eq] at bound
  change 24 ≤ Nat.card H at bound
  have e := H.card_mul_index
  rw [ih,hG] at e
  omega

/-- `six-times-four`. The count is genuine in A₅. In order 30 it is a
conditional answer only, since six Sylow 5-subgroups are impossible. -/
theorem six_times_four (hG : Nat.card G = 30) :
    (∀ P : Sylow 5 G, Nat.card P = 5 ∧ {x : G | x ∈ P ∧ orderOf x = 5}.ncard = 4) ∧
    (∀ P Q : Sylow 5 G, P ≠ Q → ∀ x : G, x ∈ P → x ∈ Q → x = 1) ∧
    (∀ x : G, orderOf x = 5 → ∃! P : Sylow 5 G, x ∈ P) ∧
    {x : G | orderOf x = 5}.ncard = Nat.card (Sylow 5 G) * 4 ∧
    (Nat.card (Sylow 5 G) = 6 →
      {x : G | orderOf x = 5}.ncard = 24 ∧ Nat.card (Sylow 3 G) ≠ 10) ∧
    Nat.card (Sylow 5 G) ≠ 6 ∧
    Nat.card (Sylow 5 (alternatingGroup (Fin 5))) = 6 ∧
    {x : alternatingGroup (Fin 5) | orderOf x = 5}.ncard = 24 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a,b,c,d⟩ := count_once (p := 5) (m := 6) hG (by decide)
  refine ⟨a,b,c,d,fun h => ⟨by rw [d,h],?_⟩, impossible hG,?_⟩
  · have := (Check04.thirty hG).2.2.1
    omega
  · have size : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [nat_card_alternatingGroup,Nat.card_fin]
      rfl
    have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
    have six := Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared.six size
    refine ⟨six,?_⟩
    rw [(count_once (p := 5) (m := 12) size (by decide)).2.2.2,six]

end Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Elements
