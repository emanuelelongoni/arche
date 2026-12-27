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

/-- Here the list of normal subgroups excludes all nontrivial candidates except Aₙ. -/
theorem byList (n : ℕ) (hn : 5 ≤ n) : Large n := by
  have : IsSimpleGroup (A n) := alternatingGroup.isSimpleGroup (by simpa using hn)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply classify (by omega)
  intro M h
  have nm := h.1
  have maxA := maxIndex (show (A n).index.Prime by rw [alternatingGroup.index_eq_two]; decide)
  have ne : M ≠ ⊥ := by
    intro bot
    have nA := (A n).nontrivial_iff_ne_bot.mp inferInstance
    exact nA (((h.2.2 (A n) inferInstance (bot ▸ bot_le)).resolve_right maxA.2.1).trans bot)
  have sub := Perm.alternatingGroup_le_of_normal (by simpa using hn)
    (M.nontrivial_iff_ne_bot.mpr ne)
  exact (maxA.2.2 M nm sub).resolve_right h.2.1

lemma addTop_inj (M : Subgroup G) : Function.Injective (addTop (N := M)) := by
  intro T U h
  have len := congrArg Series.length h
  apply series_ext (Nat.succ.inj len)
  intro i _
  have e := congrArg (fun D => tm D (i+1)) h
  simp only [tm_addTop_succ] at e
  exact Subgroup.map_injective M.subtype_injective e

abbrev V := Shared.VA
abbrev I := {x : V // x ≠ 1}
def K (x : I) : Subgroup V := zpowers x.val

lemma kcard (x : I) : Nat.card (K x) = 2 := by
  rw [K,Nat.card_zpowers]
  have sq : x.val ^ 2 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change x.val.val.val ^ 2 = 1
    rcases Shared.mem_V.mp (Shared.mem_VA.mp x.val.property) with e|e|e|e <;> rw [e] <;> decide
  exact orderOf_eq_prime sq x.property

lemma kindex (x : I) : (K x).index = 2 := by
  rw [index_eq_card_div,kcard,Shared.card_VA]

instance kNormal (x : I) : (K x).Normal := normal_of_index_eq_two (kindex x)

lemma kmax (x : I) : MaximalNormal (K x) :=
  maxIndex (by rw [kindex]; decide)

lemma kinj : Function.Injective K := by
  intro x y e
  have sub : y.val ∈ K x := e.symm ▸ mem_zpowers y.val
  have eq : (⟨x.val,mem_zpowers x.val⟩ : K x) = ⟨y.val,sub⟩ :=
    only_other (kcard x).le (fun h => x.property (congrArg Subtype.val h))
      (fun h => y.property (congrArg Subtype.val h))
  exact Subtype.ext (congrArg (fun t : K x => t.val) eq)

lemma kcover (M : Subgroup V) (hm : MaximalNormal M) : ∃ x, M = K x := by
  have ne : M ≠ ⊥ := by
    intro e
    have exist : Nonempty I := Nat.card_pos_iff.mp (by rw [I,card_except,Shared.card_VA]; decide) |>.1
    obtain ⟨x⟩ := exist
    have ee := ((hm.2.2 (K x) inferInstance (e ▸ bot_le)).resolve_right (kmax x).2.1).trans e
    have h := kcard x
    rw [ee,card_bot] at h
    contradiction
  obtain ⟨⟨x,hx⟩,neq⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ne
  let i : I := ⟨x,fun e => neq (Subtype.ext e)⟩
  exact ⟨i, ((kmax i).2.2 M hm.1 (zpowers_le.mpr hx)).resolve_right hm.2.1⟩

def vSeries (x : I) : Series V := addTop (oneStep (K x))
def aSeries (x : I) : Series (A 4) := addTop (vSeries x)
def sSeries (x : I) : Series (S 4) := addTop (aSeries x)

lemma first_addTop {M : Subgroup G} (T : Series M) : tm (addTop T) 1 = M := by
  rw [tm_addTop_succ,tm_zero,Subgroup.map_top,range_subtype]

/-- Indexing all series by the three possibilities for the last nontrivial term. -/
def Three (s : I → Series G) (l : ℕ) : Prop :=
  Function.Injective s ∧ (∀ x, (s x).length = l) ∧
  (∀ T : Series G, T.IsComposition ↔ ∃ x, s x = T) ∧
  Nat.card {T : Series G // T.IsComposition} = 3

lemma enumerate {s : I → Series G} {l : ℕ} (inj : Function.Injective s)
    (len : ∀ x, (s x).length = l)
    (all : ∀ T : Series G, T.IsComposition ↔ ∃ x, s x = T) : Three s l := by
  let f : I → {T : Series G // T.IsComposition} := fun x => ⟨s x,(all _).mpr ⟨x,rfl⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨fun x y eq => inj (congrArg Subtype.val eq),?_⟩
    rintro ⟨T,c⟩
    obtain ⟨x,e⟩ := (all T).mp c
    exact ⟨x,Subtype.ext e⟩
  refine ⟨inj,len,all,(Nat.card_congr (Equiv.ofBijective f bij).symm).trans ?_⟩
  rw [I,card_except,Shared.card_VA]

lemma vThree : Three vSeries 2 := by
  apply enumerate (s := vSeries) (l := 2) _ (fun _ => rfl)
  · intro T
    have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by rw [Shared.card_VA]; decide)
    constructor
    · intro c
      obtain ⟨x,e⟩ := kcover _ (first c).1
      obtain ⟨U,hU,rfl⟩ := split c e
      have : IsSimpleGroup (K x) := isSimpleGroup_of_prime_card (kcard x)
      exact ⟨x, congrArg addTop ((single _ _).mp hU).symm⟩
    · rintro ⟨x,rfl⟩
      have : IsSimpleGroup (K x) := isSimpleGroup_of_prime_card (kcard x)
      exact prepend (kmax x) ((single _ _).mpr rfl)
  · intro x y e
    have eq := congrArg (fun T => tm T 1) e
    simp only [vSeries,first_addTop] at eq
    exact kinj eq

lemma extendThree [Nontrivial G] {M : Subgroup G} (m : MaximalNormal M)
    (unique : ∀ N : Subgroup G, MaximalNormal N → N = M)
    {s : I → Series M} {l : ℕ} (all : Three s l) :
    Three (fun x => addTop (s x)) (l + 1) := by
  apply enumerate ((addTop_inj M).comp all.1) (fun x => congrArg Nat.succ (all.2.1 x))
  intro T
  constructor
  · intro c
    obtain ⟨U,hU,rfl⟩ := split c (unique _ (first c).1)
    obtain ⟨x,rfl⟩ := (all.2.2.1 U).mp hU
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact prepend m ((all.2.2.1 _).mpr ⟨x,rfl⟩)

instance vnormal : V.Normal := NormalS4.byClassSizes.2.1 _ |>.mpr (Or.inr (Or.inl rfl))

lemma vindex : V.index = 3 := by
  rw [index_eq_card_div,Shared.card_A4,Shared.card_VA]

lemma aThree : Three aSeries 3 := by
  have : Nontrivial (A 4) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Shared.card_A4]; decide)
  apply extendThree (maxIndex (show V.index.Prime by rw [vindex]; decide)) _ vThree
  intro M m
  rcases NormalS4.sumsA M m.1 with h|h|h
  · exact ((m.2.2 V inferInstance (h ▸ bot_le)).resolve_right NormalS4.chainA.2.ne).symm
  · exact h
  · exact (m.2.1 h).elim

lemma sThree : Three sSeries 4 := by
  apply extendThree (maxIndex (show (A 4).index.Prime by rw [alternatingGroup.index_eq_two]; decide))
    _ aThree
  intro M m
  have le : M ≤ A 4 := by
    rcases NormalS4.sumsS M m.1 with h|h|h|h
    · exact h ▸ bot_le
    · exact h ▸ NormalS4.chainS.2.1.le
    · exact h.le
    · exact (m.2.1 h).elim
  exact ((m.2.2 (A 4) inferInstance le).resolve_right NormalS4.chainS.2.2.ne).symm

def Small : Prop :=
  Nat.card (S 1) = 1 ∧ (∀ T : Series (S 1), T.IsComposition ↔ T = trivialSeries (S 1)) ∧
  A 1 = ⊥ ∧ A 2 = ⊥ ∧
  Nonempty (S 2 ≃* C 2) ∧ (∀ T : Series (S 2), T.IsComposition ↔ T = oneStep (S 2)) ∧
  Nonempty (A 3 ≃* C 3) ∧ Large 3 ∧
  Three sSeries 4 ∧ Three aSeries 3 ∧
  Nonempty ((S 4 ⧸ A 4) ≃* C 2) ∧ Nonempty ((A 4 ⧸ V) ≃* C 3) ∧
  (∀ x : I, Nonempty ((V ⧸ K x) ≃* C 2) ∧ Nonempty (K x ≃* C 2))

lemma small : Small := by
  have two : Nat.card (S 2) = 2 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide
  have three : Nat.card (A 3) = 3 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]
    decide
  have : IsSimpleGroup (S 2) := isSimpleGroup_of_prime_card two
  have : IsSimpleGroup (A 3) := isSimpleGroup_of_prime_card three
  refine ⟨?_,?_,alternatingGroup.eq_bot_of_card_le_two (by simp),
    alternatingGroup.eq_bot_of_card_le_two (by simp), ⟨mulEquivOfPrimeCardEq two (by simp [C])⟩,
    single _,⟨mulEquivOfPrimeCardEq three (by simp [C])⟩,
    classify le_rfl (byCentre le_rfl),sThree,aThree,?_,
    ⟨mulEquivOfPrimeCardEq (V.index_eq_card.symm.trans vindex) (by simp [C])⟩,fun x =>
      ⟨⟨mulEquivOfPrimeCardEq ((K x).index_eq_card.symm.trans (kindex x)) (by simp [C])⟩,
        ⟨mulEquivOfPrimeCardEq (kcard x) (by simp [C])⟩⟩⟩
  · simp [S]
  · intro T
    constructor
    · intro c
      have len : T.length = 0 := by
        by_contra! h
        exact strict_iff.mp (strict_of_isComposition c) 0 (by omega) (Subsingleton.elim _ _)
      exact series_ext len (fun _ _ => Subsingleton.elim _ _)
    · rintro rfl
      exact fun i => i.elim0
  · exact ⟨mulEquivOfPrimeCardEq ((A 4).index_eq_card.symm.trans alternatingGroup.index_eq_two)
      (by simp [C])⟩

theorem normal_subgroups : Small ∧ ∀ n, 5 ≤ n → Large n := ⟨small,byList⟩

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Symmetric
