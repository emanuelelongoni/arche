import Mathlib
import Arche.Lessons.GroupSeries.JordanHolder

namespace Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Recursion
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.UnrefinableSeries Arche.Lessons.GroupSeries.JordanHolder
open Subgroup
open scoped Classical
universe u

abbrev CS (G : Type*) [Group G] := {S : Series G // S.IsComposition}
abbrev MN (G : Type*) [Group G] := {M : Subgroup G // MaximalNormal M}

variable {G : Type u} [Group G]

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

lemma addTop_inj (M : Subgroup G) : Function.Injective (addTop (N := M)) := by
  intro T U h
  have len := congrArg Series.length h
  apply series_ext (Nat.succ.inj len)
  intro i _
  have e := congrArg (fun D => tm D (i+1)) h
  simp only [tm_addTop_succ] at e
  exact Subgroup.map_injective M.subtype_injective e

def join (x : Σ M : MN G, CS M.val) : CS G :=
  ⟨addTop x.2.val,prepend x.1.property x.2.property⟩

lemma join_injective : Function.Injective (join (G := G)) := by
  rintro ⟨M,T⟩ ⟨N,U⟩ eq
  have h : addTop T.val = addTop U.val := congrArg Subtype.val eq
  have e : M = N := Subtype.ext (by
    simpa only [tm_addTop_one] using congrArg (fun S => tm S 1) h)
  subst N
  obtain rfl : T = U := Subtype.ext (addTop_inj _ h)
  rfl

/-- The two inverse operations are removal and insertion of the top term. -/
noncomputable def split (G : Type*) [Group G] [Nontrivial G] : CS G ≃ Σ M : MN G, CS M.val where
  toFun s := ⟨⟨tm s.val 1,(first s.property).1⟩,⟨tail s.val,tail_isComposition s.property⟩⟩
  invFun := join
  left_inv s := Subtype.ext (first s.property).2
  right_inv t := join_injective (Subtype.ext (first (join t).property).2)

noncomputable def chosen (G : Type*) [Group G] [Finite G] : CS G :=
  ⟨Classical.choose (exists_composition_by_descent G),
   Classical.choose_spec (exists_composition_by_descent G)⟩

noncomputable def len (G : Type*) [Group G] [Finite G] : ℕ := (chosen G).val.length

lemma length [Finite G] (s : CS G) : s.val.length = len G :=
  (by_refinements _ _ s.property (chosen G).property).length_eq

lemma step [Finite G] (M : MN G) : len G = len M.val + 1 :=
  (length (join (G := G) ⟨M, chosen M.val⟩)).symm

instance [Finite G] : Finite (CS G) := by
  let f (s : CS G) (i : Fin (len G + 1)) := tm s.val i.val
  apply Finite.of_injective f
  intro s t e
  apply Subtype.ext
  apply series_ext ((length s).trans (length t).symm)
  intro i hi
  exact congrFun e ⟨i, Nat.lt_succ_of_le ((length s) ▸ hi)⟩

noncomputable instance mnFintype [Finite G] : Fintype (MN G) := Fintype.ofFinite _

theorem sum (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    Nat.card (CS G) = ∑ M : MN G, Nat.card (CS M.val) :=
  (Nat.card_congr (split G)).trans Nat.card_sigma

theorem smaller [Finite G] (M : MN G) : Nat.card M.val < Nat.card G :=
  lt_of_le_of_ne (Subgroup.card_le_card_group M.val) fun h =>
    M.property.2.1 (Subgroup.eq_top_of_card_eq M.val h)

theorem trivial (G : Type*) [Group G] [Subsingleton G] : Nat.card (CS G) = 1 := by
  have : Unique (CS G) := {
    default := ⟨trivialSeries G,fun i => i.elim0⟩
    uniq := fun s => Subtype.ext (series_ext (length_eq_zero s.property)
      fun _ _ => Subsingleton.elim _ _) }
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end Arche.Lessons.Astra.SeriesCompositionFactorsInPractice1.Recursion
