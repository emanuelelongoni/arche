import Arche.Lessons.Astra.SeriesJordanHolder1.Length
import Arche.Lessons.Astra.SeriesCompositionSeries1.Abelian
import Arche.Lessons.GroupSeries.OrderFromFactors

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.AbelianPieces
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries Arche.Lessons.GroupSeries.JordanHolder
open Arche.Lessons.GroupSeries.RefineToComposition
open Finset

universe u
variable {G : Type u} [Group G]
def ab (A : Type u) [Group A] := ∀ x y : A, x*y = y*x
def Result (G : Type u) [Group G] (n : ℕ) :=
  ∀ S : Series G, S.IsComposition → ∀ (X : Type u) [Group X],
    multiplicity S X = n.factorization (Nat.card X)

lemma pass (A B : Type u) [Group A] [Group B] (e : Nonempty (A ≃* B)) (h : ab A) : ab B := by
  obtain ⟨e⟩ := e
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [← map_mul,h, map_mul]


/-- The multiplicity test for an individual prime-order factor. -/
lemma match_prime {H K : Subgroup G} [hn : (K.subgroupOf H).Normal]
    (hp : (Nat.card (Factor H K)).Prime) (X : Type u) [Group X] :
    FactorHas (fun R _ => Nonempty (R ≃* X)) H K ↔ Nat.card (Factor H K) = Nat.card X := by
  constructor
  · rintro ⟨_,⟨e⟩⟩
    exact Nat.card_congr e.toEquiv
  · intro eq
    let : Fact (Nat.card (Factor H K)).Prime := ⟨hp⟩
    let : IsCyclic (Factor H K) := isCyclic_of_prime_card (p := Nat.card (Factor H K)) rfl
    let : IsCyclic X := isCyclic_of_prime_card (p := Nat.card (Factor H K)) eq.symm
    exact ⟨hn,⟨mulEquivOfCyclicCardEq eq⟩⟩

lemma count_primes [Finite G] {S : Series G} (hS : S.IsComposition)
    (prime : ∀ i : Fin S.length, haveI := (isSubnormal_of_factorsHave hS) i
      (Nat.card (Factor (S.term i.castSucc) (S.term i.succ))).Prime) :
    ∀ (X : Type u) [Group X], multiplicity S X = (Nat.card G).factorization (Nat.card X) := by
  classical
  intro X _
  have hs := isSubnormal_of_factorsHave hS
  let q := fun i : Fin S.length => (S.term i.succ).relIndex (S.term i.castSucc)
  have hp : ∀ i, (q i).Prime := prime
  have hprod : Nat.card G = ∏ i, q i :=
    ((GroupSeries.OrderFromFactors.order_from_factors.2 S hs).2.2 inferInstance).1
  rw [hprod,Nat.factorization_prod (fun i _ => (hp i).ne_zero)]
  have te : (∑ i, (q i).factorization) (Nat.card X) =
      ∑ i, (q i).factorization (Nat.card X) :=
    map_sum (FunLike.evalAddMonoidHom (ℕ →₀ ℕ) (Nat.card X)) _ _
  rw [te,GroupSeries.JordanHolder.multiplicity,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  refine sum_congr rfl fun i _ => ?_
  let := hs i
  simp only [match_prime (prime i), (hp i).factorization, Finsupp.single_apply]
  change (if q i = Nat.card X then 1 else 0) = _
  simp [eq_comm]

lemma step_abelian (hG : ab G) : (oneStep G).FactorsHave ab := by
  apply factorsHave_iff.mpr
  intro i hi
  have : i < 1 := hi
  obtain rfl : i = 0 := by omega
  rw [tm_zero, show tm (oneStep G) (0+1) = ⊥ from tm_length _]
  obtain ⟨hn,⟨e⟩⟩ := factor_bot_equiv (⊤ : Subgroup G)
  exact ⟨hn,pass _ _ ⟨(e.trans Subgroup.topEquiv).symm⟩ hG⟩

lemma inside {A B H K : Subgroup G} (ha : FactorHas ab A B)
    (hH : H ≤ A) (hK : B ≤ K) (nk : (K.subgroupOf H).Normal) :
    FactorHas ab H K := by
  obtain ⟨hn,h⟩ := ha
  let : (B.subgroupOf H).Normal := normal_mono hn hH
  have hsmall : ab (Factor H B) := by
    intro x y
    obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective y
    let f := Subgroup.inclusion hH
    have eq : (QuotientGroup.mk (f s * f t) : Factor A B) = QuotientGroup.mk (f t * f s) :=
      h (QuotientGroup.mk (f s)) (QuotientGroup.mk (f t))
    exact (QuotientGroup.eq (s := B.subgroupOf H) (a := s*t) (b := t*s)).mpr
      ((QuotientGroup.eq (s := B.subgroupOf A) (a := f s * f t) (b := f t * f s)).mp eq)
  let e := QuotientGroup.quotientQuotientEquivQuotient (B.subgroupOf H)
    (K.subgroupOf H) (show B.subgroupOf H ≤ K.subgroupOf H from Subgroup.comap_mono hK)
  refine ⟨nk,pass _ _ ⟨e⟩ ?_⟩
  intro x y
  obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective y
  exact congrArg QuotientGroup.mk (hsmall s t)

lemma refine_count [Finite G] (S : Series G) (h : S.FactorsHave ab) :
    Result G (Nat.card G) := by
  intro T hT X _
  have red := reduced_factorsHave h
  obtain ⟨R,hr,rr⟩ := ((refine_against_composition_series G T hT).1 (reduced S)
    (isSubnormal_of_factorsHave red) (reduced_strict _)).2
  have all_ab : R.FactorsHave ab := by
    apply factorsHave_iff.mpr
    intro i hi
    obtain ⟨j,hj,p,q,le,lt,_,hp,hq⟩ := exists_interval rr hi
    apply inside (factorsHave_iff.mp red j hj) _ _ (isSubnormal_iff.mp
      (isSubnormal_of_factorsHave hr) i hi)
    · rw [← hp]; exact tm_antitone R le
    · rw [← hq]; exact tm_antitone R lt
  rw [(by_refinements T R hT hr).multiplicity_eq X]
  apply count_primes hr _ X
  intro i
  obtain ⟨hn,ha⟩ := all_ab i
  let : IsMulCommutative (Factor (R.term i.castSucc) (R.term i.succ)) := ⟨⟨ha⟩⟩
  exact Group.is_simple_iff_prime_card.mp (hr i).choose_spec

/-- Part one as input to the additivity argument. -/
lemma ab_count [Finite G] (h : ab G) : Result G (Nat.card G) := by
  unfold ab at h
  let : CommGroup G := { ‹Group G› with mul_comm := h }
  intro S hs X _
  exact count_primes hs (fun i => by
    have hp := ((SeriesCompositionSeries1.Abelian.abelian G).2 S hs).1 i i.isLt
    change ((S.term i.succ).relIndex (S.term i.castSucc)).Prime
    rw [term_castSucc,term_succ]
    exact hp.1) X

/-- Peel off a quotient, using additivity of simple group multiplicities and
the order product for that step. Repeated terms give trivial quotients. -/
lemma sum_count (k : ℕ) : ∀ (A : Type u) [Group A] [Finite A] (S : Series A),
    S.length = k → S.FactorsHave ab → Result A (Nat.card A) := by
  induction k with
  | zero =>
    intro A _ _ S e _
    have := subsingleton_of_length e
    exact ab_count (fun _ _ => Subsingleton.elim _ _)
  | succ k ih =>
    intro A _ _ S e h T ht X _
    obtain ⟨hn,hq⟩ := show FactorHas ab (⊤ : Subgroup A) (tm S 1) from by
      simpa only [tm_zero] using factorsHave_iff.mp h 0 (by omega)
    let : (tm S 1).Normal := ⟨fun x hx g => normalIn_iff.mp hn g trivial x hx trivial⟩
    have q := ab_count (pass _ _ (factor_top_equiv (tm S 1)) hq)
    have low : (tail S).FactorsHave ab := by
      apply factorsHave_iff.mpr
      intro i hi
      have hh : i + 1 < S.length := by change i < S.length - 1 at hi; omega
      exact factorHas_of_iso pass (factorIso_symm (tail_factor (isSubnormal_of_factorsHave h) hh))
        (factorsHave_iff.mp h _ hh)
    have t := ih (tm S 1) (tail S) (by change S.length - 1 = k; omega) low
    obtain ⟨R,U,hr,hu,_,add⟩ := SeriesJordanHolder1.Length.normal T ht (tm S 1)
    have eq := (tm S 1).card_mul_index
    rw [Subgroup.index_eq_card] at eq
    rw [add X,t R hr X,q U hu X,← eq,Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne']
    rfl

lemma two_steps (N : Subgroup G) [N.Normal] (a : ab N) (b : ab (G ⧸ N)) :
    ∃ S : Series G, S.FactorsHave ab := by
  refine ⟨addTop (oneStep N),factorsHave_iff.mpr ?_⟩
  intro i hi
  match i with
  | 0 =>
    obtain ⟨hn,⟨e⟩⟩ := factor_bot_equiv (⊤ : Subgroup (G ⧸ N))
    exact factorHas_of_iso pass (factorIso_symm (addTop_factor_zero (oneStep N)))
      ⟨hn,pass _ _ ⟨(e.trans Subgroup.topEquiv).symm⟩ b⟩
  | i+1 =>
    have h : i < (oneStep N).length := Nat.lt_of_succ_lt_succ hi
    have s := step_abelian a
    exact factorHas_of_iso pass (factorIso_symm (addTop_factor_succ
      (isSubnormal_of_factorsHave s) h)) (factorsHave_iff.mp s _ h)

abbrev C (a : ℕ) := Multiplicative (ZMod a)

lemma dihedral (n : ℕ) [NeZero n] :
    Nat.card (DihedralGroup n) = 2*n ∧ ∃ S : Series (DihedralGroup n), S.FactorsHave ab := by
  have size : Nat.card (DihedralGroup n) = 2*n :=
    Nat.card_eq_fintype_card.trans DihedralGroup.card
  let R := Subgroup.zpowers (DihedralGroup.r (1 : ZMod n))
  have rc : Nat.card R = n := (Nat.card_zpowers _).trans DihedralGroup.orderOf_r_one
  have ix : R.index = 2 := by
    have h := R.card_mul_index
    rw [rc,size,mul_comm] at h
    exact mul_right_cancel₀ (NeZero.ne n) h
  let := Subgroup.normal_of_index_eq_two ix
  have cq : Nat.card (DihedralGroup n ⧸ R) = 2 := ix
  let : IsCyclic (DihedralGroup n ⧸ R) := isCyclic_of_prime_card (p := 2) cq
  let : CommGroup R := IsCyclic.commGroup
  let : CommGroup (DihedralGroup n ⧸ R) := IsCyclic.commGroup
  exact ⟨size,two_steps R (fun x y => mul_comm x y) (fun x y => mul_comm x y)⟩

open SemidirectProduct in
lemma semidirect (a b : ℕ) [NeZero a] [NeZero b] (φ : C b →* MulAut (C a)) :
    Nat.card (C a ⋊[φ] C b) = a*b ∧ ∃ S : Series (C a ⋊[φ] C b), S.FactorsHave ab := by
  let f : (C a ⋊[φ] C b) →* C b := rightHom
  have e := QuotientGroup.quotientKerEquivOfSurjective f rightHom_surjective
  have h : ab f.ker := by
    change ab (rightHom (φ := φ)).ker
    rw [← range_inl_eq_ker_rightHom]
    exact pass _ _ ⟨MonoidHom.ofInjective inl_injective⟩ (fun x y => mul_comm x y)
  refine ⟨?_,two_steps _ h (pass _ _ ⟨e.symm⟩ (fun x y => mul_comm x y))⟩
  rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_prod]
  exact congrArg₂ Nat.mul (Nat.card_zmod a) (Nat.card_zmod b)

/-- Multiplicities for all isomorphism types, and an explicit identification
of each factor with a prime cyclic group. -/
def Factors (G : Type u) [Group G] (n : ℕ) :=
  Result G n ∧ ∀ S : Series G, S.IsComposition → ∀ i : Fin S.length,
    FactorHas (fun X _ => ∃ p : ℕ, p.Prime ∧ Nonempty (X ≃* C p))
      (S.term i.castSucc) (S.term i.succ)

lemma factors {n : ℕ} (h : Result G n) : Factors G n := by
  refine ⟨h,fun S hs i => ?_⟩
  let hn := isSubnormal_of_factorsHave hs i
  let X := Factor (S.term i.castSucc) (S.term i.succ)
  have positive : 0 < multiplicity S X := by
    unfold GroupSeries.JordanHolder.multiplicity
    have : Nonempty {j : Fin S.length //
        FactorHas (fun R _ => Nonempty (R ≃* X)) (S.term j.castSucc) (S.term j.succ)} :=
      ⟨⟨i,hn,⟨MulEquiv.refl X⟩⟩⟩
    exact Nat.card_pos
  rw [h S hs X] at positive
  have hp : (Nat.card X).Prime := by
    by_contra np
    rw [Nat.factorization_eq_zero_of_not_prime n np] at positive
    omega
  let : Fact (Nat.card X).Prime := ⟨hp⟩
  let : IsCyclic X := isCyclic_of_prime_card (p := Nat.card X) rfl
  exact ⟨hn,Nat.card X,hp,⟨mulEquivOfCyclicCardEq (Nat.card_zmod (Nat.card X)).symm⟩⟩

def Claim : Prop :=
  (∀ (G : Type u) [Group G] [Finite G], ab G → Factors G (Nat.card G)) ∧
  (∀ (G : Type u) [Group G] [Finite G] (S : Series G), S.FactorsHave ab → Factors G (Nat.card G)) ∧
  (∀ n : ℕ, ∀ [NeZero n], Factors (DihedralGroup n) (2*n)) ∧
  (∀ a b : ℕ, ∀ [NeZero a] [NeZero b] (φ : C b →* MulAut (C a)), Factors (C a ⋊[φ] C b) (a*b))

private theorem conclude
    (general : ∀ (G : Type u) [Group G] [Finite G] (S : Series G),
      S.FactorsHave ab → Result G (Nat.card G))
    (small : ∀ (G : Type) [Group G] [Finite G] (S : Series G),
      S.FactorsHave ab → Result G (Nat.card G)) : Claim.{u} := by
  refine ⟨fun G _ _ ha => factors (general G _ (step_abelian ha)),
    fun G _ _ S h => factors (general G S h),?_,?_⟩
  · intro n _
    obtain ⟨e,S,h⟩ := dihedral n
    rw [← e]
    exact factors (small _ S h)
  · intro a b _ _ φ
    obtain ⟨e,S,h⟩ := semidirect a b φ
    rw [← e]
    let : Finite (C a ⋊[φ] C b) := Nat.finite_of_card_ne_zero (by rw [e]; exact mul_ne_zero (NeZero.ne a) (NeZero.ne b))
    exact factors (small _ S h)

theorem byRefinement : Claim.{u} :=
  conclude (fun _ _ _ => refine_count) (fun _ _ _ => refine_count)

theorem byAdditivity : Claim.{u} :=
  conclude (fun G _ _ S => sum_count S.length G S rfl)
    (fun G _ _ S => sum_count S.length G S rfl)

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.AbelianPieces
