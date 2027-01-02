import Arche.Lessons.GroupSeries.Tools
import Arche.Lessons.Astra.SeriesSeriesAndRefinements1.Steps
import Arche.Lessons.Astra.SeriesSeriesAndRefinements1.Example

namespace Arche.Lessons.Astra.SeriesSeriesAndRefinements1.Splice
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open QuotientGroup

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

lemma normal (Q : Series (G ⧸ N)) (T : Series N) :
    (splice Q T).IsNormal ↔ Q.IsNormal ∧ ∀ j, ((tm T j).map N.subtype).Normal := by
  rw [isNormal_iff,isNormal_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_,fun j => tm_splice_right Q T j ▸ h (Q.length+j)⟩
    by_cases hi : i ≤ Q.length
    · have a := h i
      rw [tm_splice_left Q T hi] at a
      have b := a.map _ (mk'_surjective N)
      rwa [Subgroup.map_comap_eq_self_of_surjective (mk'_surjective N)] at b
    rw [tm_of_le Q (by omega)]
    infer_instance
  rintro ⟨h,t⟩ i
  rcases le_or_gt i Q.length with hi|hi
  · rw [tm_splice_left Q T hi]
    exact (h i).comap _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [tm_splice_right]
  exact t j

def Cut (N : Subgroup G) [N.Normal] (S : Series G) (m : ℕ) :=
  ∃ Q : Series (G ⧸ N), ∃ T : Series N,
    Q.IsSubnormal ∧ T.IsSubnormal ∧ Q.length = m ∧ T.length = S.length - m ∧
    (∀ i ≤ m, tm Q i = (tm S i).map (mk' N)) ∧
    (∀ j, tm T j = (tm S (m+j)).subgroupOf N) ∧
    splice Q T = S ∧
    ∀ Q' : Series (G ⧸ N), ∀ T' : Series N, Q'.length = m → splice Q' T' = S →
      Q' = Q ∧ T' = T

lemma recover (S : Series G) (hS : S.IsSubnormal) (m : ℕ) (hm : m ≤ S.length)
    (he : tm S m = N) : Cut N S m := by
  let Q : Series (G ⧸ N) := mkSeries m (fun i => (tm S i).map (mk' N))
    (by rw [tm_zero,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr (mk'_surjective N)])
    (by rw [he,eq_bot_iff,Subgroup.map_le_iff_le_comap,MonoidHom.comap_bot,ker_mk'])
    (fun i _ => Subgroup.map_mono (tm_antitone S i.le_succ))
  let T : Series N := mkSeries (S.length-m) (fun j => (tm S (m+j)).subgroupOf N)
    (by simp [he]) (by simp [Nat.add_sub_of_le hm])
    (fun j _ => Subgroup.comap_mono (tm_antitone S (by omega)))
  have q (i) (hi : i ≤ m) : tm Q i = (tm S i).map (mk' N) := tm_mkSeries hi
  have t (j) : tm T j = (tm S (m+j)).subgroupOf N := by
    rcases le_or_gt j (S.length-m) with hj|hj
    · exact tm_mkSeries hj
    rw [tm_of_le T hj.le,tm_of_le S (show S.length ≤ m+j by omega)]
    simp
  refine ⟨Q,T,isSubnormal_iff.mpr ?_,isSubnormal_iff.mpr ?_,rfl,rfl,q,t,?_,?_⟩
  · intro i hi
    change i < m at hi
    rw [q _ hi,q _ hi.le]
    exact Steps.push _ (tm_antitone S i.le_succ) (isSubnormal_iff.mp hS i (by omega))
  · intro j hj
    change j < S.length-m at hj
    rw [t,t,← add_assoc]
    exact normalIn_iff.mpr fun g hg x hx hx' =>
      normalIn_iff.mp (isSubnormal_iff.mp hS (m+j) (by omega)) g hg x hx hx'
  · apply series_ext
    · exact Nat.add_sub_of_le hm
    intro i _
    rcases le_or_gt i m with hi|hi
    · rw [tm_splice_left Q T hi,q i hi,Subgroup.comap_map_eq,ker_mk',sup_eq_left]
      exact he ▸ tm_antitone S hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    change tm (splice Q T) (Q.length+j) = tm S (m+j)
    rw [tm_splice_right,t]
    exact Subgroup.map_subgroupOf_eq_of_le (he ▸ tm_antitone S (Nat.le_add_right m j))
  · intro Q' T' h e
    have l : Q'.length + T'.length = S.length := congrArg Series.length e
    constructor
    · apply series_ext h
      intro i hi
      rw [q i (by omega),← e,tm_splice_left Q' T' hi,
        Subgroup.map_comap_eq_self_of_surjective (mk'_surjective N)]
    · apply series_ext (show T'.length = S.length-m by omega)
      intro j _
      rw [t,← e,← h,tm_splice_right]
      exact (Subgroup.comap_map_eq_self_of_injective N.subtype_injective _).symm

def Forward (Q : Series (G ⧸ N)) (T : Series N) :=
  (splice Q T).IsSubnormal ∧ (splice Q T).length = Q.length + T.length ∧
  tm (splice Q T) Q.length = N ∧
  (∀ i ≤ Q.length, tm (splice Q T) i = (tm Q i).comap (mk' N)) ∧
  (∀ j, tm (splice Q T) (Q.length+j) = (tm T j).map N.subtype) ∧
  (∀ i < Q.length, FactorIso (tm (splice Q T) i) (tm (splice Q T) (i+1))
    (tm Q i) (tm Q (i+1))) ∧
  (∀ j < T.length, FactorIso (tm (splice Q T) (Q.length+j)) (tm (splice Q T) (Q.length+j+1))
    (tm T j) (tm T (j+1))) ∧
  ((splice Q T).IsNormal ↔ Q.IsNormal ∧ ∀ j, ((tm T j).map N.subtype).Normal)

lemma forward (Q : Series (G ⧸ N)) (T : Series N) (hQ : Q.IsSubnormal)
    (hT : T.IsSubnormal) : Forward Q T := by
  have left (i) (hi : i < Q.length) : FactorIso (tm (splice Q T) i) (tm (splice Q T) (i+1))
      (tm Q i) (tm Q (i+1)) := by
    rw [tm_splice_left Q T hi.le,tm_splice_left Q T hi]
    have b := isSubnormal_iff.mp hQ i hi
    obtain ⟨a,e⟩ := Steps.lift _ (mk'_surjective N) b
    exact ⟨a,b,e⟩
  refine ⟨isSubnormal_iff.mpr (splice_forall (fun i hi => (left i hi).1)
    (fun j hj => (splice_factor_right Q hT hj).1)),rfl,?_,fun _ => tm_splice_left Q T,
    tm_splice_right Q T,left,fun _ => splice_factor_right Q hT,normal Q T⟩
  rw [tm_splice_left Q T le_rfl,tm_length,MonoidHom.comap_bot,ker_mk']

open Example in
def Repeated : Prop :=
  Nat.card Example.N = 2 ∧ ∃ S : Series (Multiplicative (ZMod 4)), S.length = 3 ∧
    S.IsSubnormal ∧ (∀ i, tm S i = U i) ∧ tm S 1 = Example.N ∧ tm S 2 = Example.N ∧
    Cut Example.N S 1 ∧ Cut Example.N S 2

theorem certificate (N : Subgroup G) [N.Normal] :
    (∀ (Q : Series (G ⧸ N)) (T : Series N), Q.IsSubnormal → T.IsSubnormal → Forward Q T) ∧
    (∀ S : Series G, S.IsSubnormal → ∀ m ≤ S.length, tm S m = N → Cut N S m) ∧ Repeated := by
  refine ⟨forward,recover,?_⟩
  obtain ⟨a,b,c,d,e,f,g⟩ := Example.exampleChain
  let S := mkSeries 3 Example.U a (d 3 le_rfl) (fun i _ => e i)
  have t (i) : tm S i = Example.U i := by
    rcases le_or_gt i 3 with hi|hi
    · exact tm_mkSeries hi
    exact (tm_of_le S hi.le).trans (d i hi.le).symm
  have sn : S.IsSubnormal := isSubnormal_iff.mpr fun i _ => by rw [t,t]; exact f i
  have u := (t 1).trans b
  have v := (t 2).trans c
  exact ⟨g,S,rfl,sn,t,u,v,recover S sn 1 (by change 1 ≤ 3; decide) u,
    recover S sn 2 (by change 2 ≤ 3; decide) v⟩

end Arche.Lessons.Astra.SeriesSeriesAndRefinements1.Splice

