import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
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

/-- Six Sylow 5-subgroups in order 60, as realized by A₅. -/
theorem six_times_four (hG : Nat.card G = 60) (h6 : Nat.card (Sylow 5 G) = 6) :
    (∀ P : Sylow 5 G, Nat.card P = 5 ∧ {x : G | x ∈ P ∧ orderOf x = 5}.ncard = 4) ∧
    (∀ P Q : Sylow 5 G, P ≠ Q → ∀ x : G, x ∈ P → x ∈ Q → x = 1) ∧
    (∀ x : G, orderOf x = 5 → ∃! P : Sylow 5 G, x ∈ P) ∧
    {x : G | orderOf x = 5}.ncard = Nat.card (Sylow 5 G) * 4 ∧
    {x : G | orderOf x = 5}.ncard = 24 ∧
    Nat.card (alternatingGroup (Fin 5)) = 60 ∧
    Nat.card (Sylow 5 (alternatingGroup (Fin 5))) = 6 ∧
    {x : alternatingGroup (Fin 5) | orderOf x = 5}.ncard = 24 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a,b,c,d⟩ := count_once (p := 5) (m := 12) hG (by decide)
  refine ⟨a,b,c,d,by rw [d,h6],?_⟩
  have size : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]
    rfl
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have six := Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared.six size
  refine ⟨size,six,?_⟩
  rw [(count_once (p := 5) (m := 12) size (by decide)).2.2.2,six]

end Arche.Lessons.Astra.ClaimsGrpSylowCounting1.Elements
