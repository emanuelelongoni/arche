import Arche.Lessons.GroupSeries.ChiefJordanHolder
import Arche.Lessons.Astra.SeriesGroupsWithOperators1.Operators
import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Characteristic

namespace Arche.Lessons.Astra.SeriesMixedSheet1.Characteristic

open Arche.Lessons.GroupSeries
open Defs Tools ChiefByFactors ChiefSeriesExist OperatorIsomorphisms OperatorJordanHolder
open Arche.Lessons.Astra.SeriesGroupsWithOperators1.Operators (automorphism)
open Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Characteristic
  (CharSimple External characteristically_simple)

universe u
variable {G : Type u} [Group G] {S T : Series G}

def AllChar (S : Series G) : Prop := ∀ i, (S.term i).Characteristic

/-- A strict series of characteristic subgroups with no characteristic term to insert. -/
def CharSeries (S : Series G) : Prop :=
  AllChar S ∧ S.Strict ∧ ∀ i : Fin S.length, ∀ X : Subgroup G, X.Characteristic →
    ¬ (S.term i.succ < X ∧ X < S.term i.castSucc)

private lemma admissible (X : Subgroup G) : Admissible automorphism X ↔ X.Characteristic :=
  (Arche.Lessons.Astra.SeriesGroupsWithOperators1.Operators.certificate G).2.2.2.1 X

private lemma normal {X : Subgroup G} (h : X.Characteristic) : X.Normal :=
  (Arche.Lessons.Astra.SeriesGroupsWithOperators1.Operators.certificate G).2.2.2.2 X |>.2.2 h

private lemma operators (S : Series G) : AllChar S ↔ IsOpSeries automorphism S :=
  ⟨fun h => ⟨isSubnormal_of_isNormal (fun i => normal (h i)),
    fun i => (admissible _).mpr (h i)⟩, fun h i => (admissible _).mp (h.2 i)⟩

theorem characterization (S : Series G) : CharSeries S ↔ IsOpComposition automorphism S := by
  constructor
  · rintro ⟨h,hs,hm⟩
    refine ⟨(operators S).mp h, fun i =>
      ⟨normal_of_normal (normal (h _)), lt_of_le_of_ne (S.step i) (hs i), ?_⟩⟩
    intro X lo hi _ a
    by_contra! hne
    exact hm i X ((admissible X).mp a)
      ⟨lt_of_le_of_ne lo hne.1.symm, lt_of_le_of_ne hi hne.2⟩
  · intro h
    refine ⟨(operators S).mpr h.1, strict_of_composition h, ?_⟩
    rintro i X c ⟨lo,hi⟩
    exact ((h.2 i).2.2 X lo.le hi.le (normal_of_normal (normal c))
      ((admissible X).mpr c)).elim lo.ne' hi.ne

/-- A refinement no longer than its original cannot add a term. -/
private lemma allTerms (hr : T.Refines S) (hl : T.length ≤ S.length) (j : Fin (T.length+1)) :
    ∃ i, T.term j = S.term i := by
  have eq := le_antisymm hl (length_le_of_refines hr)
  obtain ⟨f,mono,_,_,terms⟩ := hr
  have onto := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨mono.injective, by simp [eq]⟩).2
  obtain ⟨i,rfl⟩ := onto j
  exact ⟨i, (terms i).symm⟩

variable [Finite G]

/-- Maximize the length of strict refinements using the product of successive indices. -/
theorem refineCharacteristic (h : AllChar S) (hs : S.Strict) :
    ∃ T : Series G, CharSeries T ∧ T.Refines S := by
  classical
  have bound' {R : Series G} (hr : R.Strict) : R.length ≤ Nat.card G :=
    Nat.lt_two_pow_self.le.trans (two_pow_length_le hr)
  let P (k : ℕ) := ∃ T : Series G, IsOpSeries automorphism T ∧ T.Strict ∧ T.Refines S ∧ T.length = k
  obtain ⟨T,ht,st,rt,et⟩ := Nat.findGreatest_spec (P := P) (bound' hs)
    ⟨S, (operators S).mp h, hs, refines_refl S, rfl⟩
  refine ⟨T, (characterization T).mpr ((unrefinable T ht st).mpr ?_), rt⟩
  rintro ⟨U,hu,ru,j,hj⟩
  have rr := reduced_refines st ru
  have len : (reduced U).length ≤ T.length := by
    rw [et]
    exact Nat.le_findGreatest (bound' (reduced_strict U))
      ⟨_, reduced_isOpSeries hu, reduced_strict _, refines_trans rt rr, rfl⟩
  obtain ⟨k,hk,ek⟩ := exists_tm_of_refines (refines_refl (reduced U)) j
  obtain ⟨i,ei⟩ := allTerms rr len ⟨k, Nat.lt_succ_of_le hk⟩
  apply hj i
  rw [← ei, ← tm_val, ← tm_val]
  exact ek.symm

private theorem existsSeries (G : Type u) [Group G] [Finite G] :
    ∃ T : Series G, CharSeries T := by
  have h : AllChar (oneStep G) := by
    intro i
    change (ite ((i : ℕ) = 0) (⊤ : Subgroup G) ⊥).Characteristic
    split_ifs <;> infer_instance
  exact (refineCharacteristic ((operators _).mpr (reduced_isOpSeries ((operators _).mp h)))
    (reduced_strict _)).imp fun _ h => h.1

/-- On H/K the map induced by α⁻¹ inverts the one induced by α. Thus a characteristic
subgroup of this factor is invariant under every operator coming from G. -/
private theorem factor {H K : Subgroup G} (ah : Admissible automorphism H)
    (ak : Admissible automorphism K) (s : OpSimpleFactor automorphism H K) :
    FactorHas (fun Q _ => CharSimple Q ∧ External Q) H K := by
  let : (K.subgroupOf H).Normal := s.1
  have ak' : Admissible (subOp automorphism H ah) (K.subgroupOf H) :=
    fun f x hx => ak f x hx
  let q := quotOp (subOp automorphism H ah) (K.subgroupOf H) ak'
  have simple : IsOpSimple q := (opSimpleFactor_iff s.2.1.le ah ak').mp s
  have inv (f : MulAut G) (z : Factor H K) : q f.symm (q f z) = z := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    apply congrArg (QuotientGroup.mk (s := K.subgroupOf H))
    exact Subtype.ext (f.symm_apply_apply (x : G))
  have cs : CharSimple (Factor H K) := by
    refine ⟨simple.1, fun X hx ne => (simple.2 X (normal hx) ?_).resolve_left ne⟩
    intro f z hz
    let a : MulAut (Factor H K) :=
      { (q f) with
        invFun := q f.symm
        left_inv := inv f
        right_inv := inv f.symm }
    exact Subgroup.characteristic_iff_le_comap.mp hx a hz
  exact ⟨s.1, cs, ((characteristically_simple (Factor H K)).1.out 1 3).mp cs⟩

omit [Finite G] in
private theorem matching (hS : CharSeries S) (hT : CharSeries T) :
    S.length = T.length ∧ OpEquivalent automorphism automorphism S T :=
  ((by_butterflies automorphism).jordan_holder S T
    ((characterization _).mp hS) ((characterization _).mp hT)).symm

omit [Finite G] in
/-- Compare with a chief refinement. Equality means that its terms were already present. -/
private theorem compareChief (hS : CharSeries S) (hT : T.IsChief) :
    S.length ≤ T.length ∧
    (S.length = T.length ↔ ∃ U : Series G, U.IsChief ∧ AllChar U) := by
  have n : S.IsNormal := fun i => normal (hS.1 i)
  have chief := ChiefJordanHolder.by_operators G ⟨T, hT⟩
  refine ⟨chief.2.1 T hT S n hS.2.1, ?_⟩
  constructor
  · intro eq
    obtain ⟨U,hu,r⟩ := chief.2.2.1 S n hS.2.1
    have le := (chief.1 U T hu hT).1.le.trans eq.ge
    refine ⟨U,hu,fun j => ?_⟩
    obtain ⟨i,e⟩ := allTerms r le j
    rw [e]
    exact hS.1 i
  · rintro ⟨U,hu,cu⟩
    have hs : CharSeries U := ⟨cu, hu.2.1,
      fun i X hx => no_between_of_isChief hu i X (normal hx)⟩
    exact (matching hS hs).1.trans (chief.1 U T hu hT).1

/-- grp.series.characteristic-series.proof-operators-are-all-automorphisms.
The length comparison is quantified over any representatives of both series. -/
theorem certificate (G : Type u) [Group G] [Finite G] :
    (∀ S : Series G, CharSeries S ↔ IsOpComposition automorphism S) ∧
    (∃ S : Series G, CharSeries S) ∧
    (∀ S : Series G, AllChar S → S.Strict → ∃ T : Series G, CharSeries T ∧ T.Refines S) ∧
    (∀ S T : Series G, CharSeries S → CharSeries T →
      S.length = T.length ∧ OpEquivalent automorphism automorphism S T) ∧
    (∀ S : Series G, CharSeries S → S.FactorsHave (fun Q _ => CharSimple Q ∧ External Q)) ∧
    (∃ T : Series G, T.IsChief) ∧
    (∀ S T : Series G, CharSeries S → T.IsChief → S.length ≤ T.length ∧
      (S.length = T.length ↔ ∃ U : Series G, U.IsChief ∧ AllChar U)) := by
  refine ⟨characterization, existsSeries G, fun _ => refineCharacteristic, fun _ _ => matching,
    ?_, (by_length_bound G).2.2.1, fun _ _ => compareChief⟩
  intro S hs i
  have ho := (characterization S).mp hs
  exact factor (ho.1.2 _) (ho.1.2 _) (ho.2 i)

end Arche.Lessons.Astra.SeriesMixedSheet1.Characteristic
