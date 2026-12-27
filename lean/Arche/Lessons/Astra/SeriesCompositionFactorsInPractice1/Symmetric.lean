import Arche.Lessons.CertFour.PermSmall.NormalS4
import Arche.Lessons.GroupSeries.UnrefinableSeries

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Symmetric
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries
open Arche.Lessons.CertFour.PermSmall
open Equiv Subgroup

abbrev S (n : ℕ) := Perm (Fin n)
abbrev A (n : ℕ) := alternatingGroup (Fin n)
abbrev C (n : ℕ) := Multiplicative (ZMod n)

variable {G : Type} [Group G]

lemma first {T : Series G} [Nontrivial G] (c : T.IsComposition) :
    MaximalNormal (tm T 1) ∧ addTop (tail T) = T := by
  have pos : 0 < T.length := by
    by_contra! h
    exact top_ne_bot ((tm_zero T).symm.trans (tm_of_le T h))
  have f := (factorsHave_iff.mp c) 0 pos
  rw [tm_zero] at f
  obtain ⟨h,l,m⟩ := (factorHas_isSimpleGroup_iff le_top).mp f
  refine ⟨⟨⟨fun x hx g => normalIn_iff.mp h g trivial x hx trivial⟩,l.ne,
    fun N n e => m N e le_top (normal_of_normal n)⟩,?_⟩
  apply series_ext
  · change T.length - 1 + 1 = T.length
    omega
  rintro (_|i) _
  · simp
  rw [tm_addTop_succ,tm_tail,subgroupOf_map_subtype]
  exact inf_eq_left.mpr (tm_antitone T (by omega))

lemma prepend {M : Subgroup G} (h : MaximalNormal M) {T : Series M}
    (c : T.IsComposition) : (addTop T).IsComposition := by
  have := h.1
  apply addTop_isComposition _ c
  refine (factorHas_isSimpleGroup_iff le_top).mpr
    ⟨normal_of_normal h.1,lt_top_iff_ne_top.mpr h.2.1,fun N e _ n => ?_⟩
  exact h.2.2 N ⟨fun x hx g => normalIn_iff.mp n g trivial x hx trivial⟩ e

lemma split {T : Series G} [Nontrivial G] (c : T.IsComposition)
    {M : Subgroup G} (e : tm T 1 = M) :
    ∃ U : Series M, U.IsComposition ∧ addTop U = T := by
  subst M
  exact ⟨tail T,tail_isComposition c,(first c).2⟩

lemma single (G : Type) [Group G] [IsSimpleGroup G] (T : Series G) :
    T.IsComposition ↔ T = oneStep G := by
  have uniq {U : Series G} (c : U.IsComposition) : U = oneStep G := by
    obtain ⟨n,l,_⟩ := (first c).1
    have e := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (tm U 1)).resolve_right l
    have len : U.length = 1 := by
      by_cases h : U.length < 1
      · exact (top_ne_bot ((tm_zero U).symm.trans (tm_of_le U (by omega)))).elim
      by_contra bad
      apply strict_iff.mp (strict_of_isComposition c) 1 (by omega)
      exact le_antisymm (tm_antitone U (by decide)) (e ▸ bot_le)
    apply series_ext len
    intro i hi
    rw [len] at hi
    interval_cases i <;> simp [e]
  refine ⟨uniq,?_⟩
  rintro rfl
  refine factorsHave_iff.mpr ?_
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  rw [tm_zero,tm_oneStep_one]
  refine (factorHas_isSimpleGroup_iff bot_le).mpr ⟨inferInstance,bot_lt_top,?_⟩
  intro N _ _ no
  have : N.Normal := ⟨fun x hx g => normalIn_iff.mp no g trivial x hx trivial⟩
  exact IsSimpleGroup.eq_bot_or_eq_top_of_normal N

lemma maxIndex {N : Subgroup G} [N.Normal] (h : N.index.Prime) : MaximalNormal N := by
  have co := isCoatom_of_index_prime h
  refine ⟨inferInstance,co.1,fun M _ hm => ?_⟩
  exact hm.eq_or_lt.elim (fun e => Or.inl e.symm) (fun l => Or.inr (co.2 M l))

lemma card_except (G : Type) [Group G] [Finite G] :
    Nat.card {x : G // x ≠ 1} = Nat.card G - 1 := by
  classical
  let := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma only_other [Finite G] (c : Nat.card G ≤ 2) {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) :
    x = y := by
  have : Subsingleton {x : G // x ≠ 1} :=
    not_nontrivial_iff_subsingleton.mp fun h => by
      have := Finite.one_lt_card_iff_nontrivial.mpr h
      rw [card_except] at this
      omega
  exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : {x : G // x ≠ 1}) ⟨y,hy⟩)

/-- The disjoint case embeds into the quotient of order two. Normality
then forces all conjugates of its nonidentity element to coincide. -/
lemma byCentre {n : ℕ} (hn : 3 ≤ n) [IsSimpleGroup (A n)] (M : Subgroup (S n))
    (hM : MaximalNormal M) : M = A n := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have idx : (A n).index = 2 := alternatingGroup.index_eq_two
  have maxA := maxIndex (show (A n).index.Prime by rw [idx]; decide)
  have nm := hM.1
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (M.subgroupOf (A n)) with e|e
  · have dis := subgroupOf_eq_bot.mp e
    let f := (QuotientGroup.mk' (A n)).comp M.subtype
    have inj : Function.Injective f := by
      apply (injective_iff_map_eq_one f).mpr
      intro x hx
      apply Subtype.ext
      exact Subgroup.disjoint_def.mp dis x.property (QuotientGroup.eq_one_iff _ |>.mp hx)
    have small : Nat.card M ≤ 2 := (Nat.card_le_card_of_injective f inj).trans_eq
      ((A n).index_eq_card.symm.trans idx)
    have ne : M ≠ ⊥ := by
      intro bot
      have nA := (A n).nontrivial_iff_ne_bot.mp inferInstance
      exact nA (((hM.2.2 (A n) inferInstance (bot ▸ bot_le)).resolve_right maxA.2.1).trans bot)
    obtain ⟨⟨x,hx⟩,neq⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
    have hne : x ≠ 1 := fun e => neq (Subtype.ext e)
    have central : x ∈ center (S n) := by
      apply mem_center_iff.mpr
      intro g
      have ny : g*x*g⁻¹ ≠ 1 := by simpa using hne
      have eq : (⟨g*x*g⁻¹,nm.conj_mem x hx g⟩ : M) = ⟨x,hx⟩ :=
        only_other small (fun h => ny (congrArg Subtype.val h)) (fun h => hne (congrArg Subtype.val h))
      exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val eq)
    rw [Arche.Lessons.Permutations.Conjugacy.conjCentreFinByRedirecting n hn] at central
    exact (hne central).elim
  · exact (maxA.2.2 M nm (subgroupOf_eq_top.mp e)).resolve_right hM.2.1

def Large (n : ℕ) : Prop :=
  IsSimpleGroup (A n) ∧ Nonempty ((S n ⧸ A n) ≃* C 2) ∧
  (∀ T : Series (S n), T.IsComposition ↔ T = addTop (oneStep (A n))) ∧
  (∀ U : Series (A n), U.IsComposition ↔ U = oneStep (A n))

lemma classify {n : ℕ} (hn : 3 ≤ n) [IsSimpleGroup (A n)]
    (only : ∀ M : Subgroup (S n), MaximalNormal M → M = A n) : Large n := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have idx : (A n).index = 2 := alternatingGroup.index_eq_two
  have maxA := maxIndex (show (A n).index.Prime by rw [idx]; decide)
  refine ⟨inferInstance,⟨mulEquivOfPrimeCardEq ((A n).index_eq_card.symm.trans idx)
    (by simp [C])⟩,fun T => ?_,single (A n)⟩
  constructor
  · intro c
    obtain ⟨U,hU,rfl⟩ := split c (only _ (first c).1)
    rw [(single _ _).mp hU]
  · rintro rfl
    exact prepend maxA ((single _ _).mpr rfl)

/-- Index two, simplicity and the trivial centre, without the normal subgroup list. -/
theorem centre (n : ℕ) (hn : 5 ≤ n) : Large n := by
  have : IsSimpleGroup (A n) := alternatingGroup.isSimpleGroup (by simpa using hn)
  exact classify (by omega) (byCentre (by omega))

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Symmetric
