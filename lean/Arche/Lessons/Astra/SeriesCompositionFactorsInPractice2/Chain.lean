import Arche.Lessons.Astra.SeriesCompositionSeries1.Insertion

/-! A composition series is unique exactly when the subnormal subgroups form a chain. -/

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice2.Chain

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries
open Arche.Lessons.Astra.SeriesCompositionSeries1

variable {G : Type*} [Group G]

def Ordered (G : Type*) [Group G] : Prop :=
  ∀ X Y : Subgroup G, X.IsSubnormal → Y.IsSubnormal → X ≤ Y ∨ Y ≤ X

/-- In the simple factor, peel off one normal step at a time. -/
lemma simple [IsSimpleGroup G] {Y : Subgroup G} (h : Y.IsSubnormal) :
    Y = ⊥ ∨ Y = ⊤ := by
  induction h with
  | top => exact Or.inr rfl
  | step H K le _ hn ih =>
    rcases ih with rfl | rfl
    · exact Or.inl (le_bot_iff.mp le)
    · have hH : H.Normal := Subgroup.normalizer_eq_top_iff.mp
        (top_le_iff.mp ((Subgroup.normal_subgroupOf_iff_le_normalizer le).mp hn))
      exact hH.eq_bot_or_eq_top

/-- A subnormal subgroup strictly above the lower term maps onto the
simple quotient. Its full inverse image is itself. -/
lemma gap {X H K : Subgroup G} (hX : X.IsSubnormal) (lo : K < X) (hi : X ≤ H)
    (factor : FactorHas (fun Q _ => IsSimpleGroup Q) H K) :
    (K.subgroupOf X).Normal ∧ X = H := by
  obtain ⟨hn,hs⟩ := factor
  constructor
  · exact (Subgroup.normal_subgroupOf_iff_le_normalizer lo.le).mpr
      (hi.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer (lo.le.trans hi)).mp hn))
  let π := QuotientGroup.mk' (K.subgroupOf H)
  have restricted : (X.subgroupOf H).IsSubnormal := hX.subgroupOf
  have projected : ((X.subgroupOf H).map π).IsSubnormal := restricted.quotient
  have onto : (X.subgroupOf H).map π = ⊤ := by
    refine (simple projected).resolve_left ?_
    intro bot
    apply lo.not_ge
    intro x hx
    let y : H := ⟨x,hi hx⟩
    have mem : π y ∈ (X.subgroupOf H).map π := ⟨y,hx,rfl⟩
    rw [bot, Subgroup.mem_bot] at mem
    exact (QuotientGroup.eq_one_iff y).mp mem
  have full := congrArg (Subgroup.comap π) onto
  have ker : π.ker ≤ X.subgroupOf H := by
    dsimp [π]
    rw [QuotientGroup.ker_mk']
    exact fun _ hx => lo.le hx
  rw [Subgroup.comap_map_eq, sup_eq_left.mpr ker, Subgroup.comap_top] at full
  exact le_antisymm hi (Subgroup.subgroupOf_eq_top.mp full)

lemma term_subnormal {S : Series G} (hS : S.IsComposition) (i : ℕ) (hi : i ≤ S.length) :
    (tm S i).IsSubnormal := by
  induction i with
  | zero => simp
  | succ i ih =>
    exact .step _ _ (tm_antitone S i.le_succ) (ih (by omega))
      (isSubnormal_iff.mp (isSubnormal_of_factorsHave hS) i hi)

/-- Take the largest i for which X lies in the ith term. -/
lemma terms (chain : Ordered G) {S : Series G} (hS : S.IsComposition) (X : Subgroup G) :
    X.IsSubnormal ↔ ∃ i, S.term i = X := by
  classical
  constructor
  · intro hX
    let P (i : ℕ) := X ≤ tm S i
    let i := Nat.findGreatest P S.length
    have bound : i ≤ S.length := Nat.findGreatest_le _
    have hi : X ≤ tm S i := Nat.findGreatest_spec (P := P) (Nat.zero_le _) (by simp [P])
    refine ⟨⟨i, by omega⟩, ?_⟩
    rw [← tm_val]
    change tm S i = X
    rcases bound.eq_or_lt with he | lt
    · exact le_antisymm (by rw [he,tm_length]; exact bot_le) hi
    · have miss : ¬ X ≤ tm S (i+1) :=
        Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self i) lt
      have lower := (chain X _ hX (term_subnormal hS (i+1) lt)).resolve_left miss
      exact (gap hX (lt_of_le_not_ge lower miss) hi (factorsHave_iff.mp hS i lt)).2.symm
  · rintro ⟨i,rfl⟩
    rw [← tm_val]
    exact term_subnormal hS _ (Nat.le_of_lt_succ i.isLt)

/-- A refinement can only move each term to the right. -/
lemma refinement_bounds {S T : Series G} (h : T.Refines S) :
    S.length ≤ T.length ∧ ∀ i ≤ S.length, tm S i ≤ tm T i := by
  obtain ⟨j,_,last,step,same⟩ := refines_iff.mp h
  have right (i : ℕ) (hi : i ≤ S.length) : i ≤ j i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (step i hi))
  refine ⟨last ▸ right _ le_rfl,fun i hi => ?_⟩
  rw [same i hi]
  exact tm_antitone T (right i hi)

lemma determined (chain : Ordered G) {S T : Series G}
    (hS : S.IsComposition) (hT : T.IsComposition) : S = T := by
  have compare {A B : Series G} (ha : A.IsComposition) (hb : B.IsComposition) :
      A.length ≤ B.length ∧ ∀ i ≤ A.length, tm A i ≤ tm B i := by
    apply refinement_bounds
    apply refines_of_strict (strict_of_isComposition ha) (strict_of_isComposition hb)
    intro i
    have sn := (terms chain ha (A.term i)).mpr ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := (terms chain hb _).mp sn
    exact ⟨j,hj.symm⟩
  obtain ⟨a,sa⟩ := compare hS hT
  obtain ⟨b,sb⟩ := compare hT hS
  exact series_ext (le_antisymm a b) fun i hi => le_antisymm (sa i hi) (sb i (hi.trans a))

/-- grp.series.unique-composition-series.proof-subnormal-subgroups-form-a-chain.
Uniqueness is equality of series, including length and all indexed terms. -/
theorem certificate (G : Type*) [Group G] [Finite G] :
    ((∃! S : Series G, S.IsComposition) ↔ Ordered G) ∧
    (Ordered G → ∀ S : Series G, S.IsComposition →
      ∀ X : Subgroup G, X.IsSubnormal ↔ ∃ i, S.term i = X) := by
  refine ⟨⟨?_,?_⟩,fun h _ hS => terms h hS⟩
  · rintro ⟨S,_,unique⟩ X Y hX hY
    have through := (Insertion.certificate G).2.1
    obtain ⟨A,hA,i,hi⟩ := through X hX
    obtain ⟨B,hB,j,hj⟩ := through Y hY
    obtain rfl := unique A hA
    obtain rfl := unique B hB
    rw [← hi,← hj]
    rcases le_total i j with hij | hji
    · exact Or.inr (term_antitone B hij)
    · exact Or.inl (term_antitone B hji)
  · intro chain
    obtain ⟨S,hS⟩ := exists_composition_by_descent G
    exact ⟨S,hS,fun _ hT => determined chain hT hS⟩

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice2.Chain
