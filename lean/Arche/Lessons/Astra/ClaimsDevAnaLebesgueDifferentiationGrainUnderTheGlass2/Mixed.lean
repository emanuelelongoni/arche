import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Mixed
open MeasureTheory Set

structure Pair where
  a : Set ℝ
  b : Set ℝ
  ca : IsClosed a
  cb : IsClosed b
  da : ∀ q : ℚ, (q : ℝ) ∉ a
  db : ∀ q : ℚ, (q : ℝ) ∉ b
  sep : Disjoint a b

abbrev Index := {p : ℚ × ℚ // p.1 < p.2}
def window (p : Index) := Ioo (p.val.1 : ℝ) (p.val.2 : ℝ)

lemma add (P : Pair) (p : Index) :
    ∃ Q : Pair, P.a ⊆ Q.a ∧ P.b = Q.b ∧ 0 < volume (window p ∩ Q.a) := by
  let U := window p \ (P.a ∪ P.b)
  have op : IsOpen U := isOpen_Ioo.sdiff (P.ca.union P.cb)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (p.val.1 : ℝ) < p.val.2 by exact_mod_cast p.property)
  have hu : U.Nonempty := ⟨q, ⟨hq,hq'⟩, fun h => h.elim (P.da q) (P.db q)⟩
  let R := range ((↑) : ℚ → ℝ)
  have cr : R.Countable := countable_range _
  have hp : 0 < volume (U \ R) := by rw [measure_sdiff_null (cr.measure_zero _)]; exact op.measure_pos volume hu
  obtain ⟨K,hK,ck,hk⟩ := (op.measurableSet.diff cr.measurableSet).exists_lt_isCompact hp
  have sep : Disjoint K P.b := disjoint_left.mpr fun _ h hb => (hK h).1.2 (.inr hb)
  refine ⟨⟨P.a ∪ K, P.b, P.ca.union ck.isClosed, P.cb, ?_, P.db, disjoint_union_left.mpr ⟨P.sep,sep⟩⟩,
    subset_union_left, rfl, hk.trans_le (measure_mono ?_)⟩
  · exact fun r h => h.elim (P.da r) (fun hr => (hK hr).2 ⟨r,rfl⟩)
  · exact fun _ h => ⟨(hK h).1.1, .inr h⟩

def swap (P : Pair) : Pair := ⟨P.b,P.a,P.cb,P.ca,P.db,P.da,P.sep.symm⟩

lemma step (P : Pair) (p : Index) :
    ∃ Q : Pair, P.a ⊆ Q.a ∧ P.b ⊆ Q.b ∧ 0 < volume (window p ∩ Q.a) ∧
      0 < volume (window p ∩ Q.b) := by
  obtain ⟨S,ha,hb,h⟩ := add P p
  obtain ⟨T,ht,he,ht'⟩ := add (swap S) p
  change S.a = T.b at he
  change S.b ⊆ T.a at ht
  exact ⟨swap T, ha.trans he.subset, hb.subset.trans ht, by change 0 < volume (window p ∩ T.b); rw [← he]; exact h, ht'⟩

theorem mixed :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Icc 0 1 ∧
      ∀ a b : ℝ, a < b → Ioo a b ⊆ Icc 0 1 →
        0 < volume (Ioo a b ∩ A) ∧ 0 < volume (Ioo a b \ A) := by
  classical
  have : Nonempty Index := ⟨⟨(0,1),zero_lt_one⟩⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat Index
  choose grow hg using step
  let start : Pair := ⟨∅,∅,isClosed_empty,isClosed_empty,by simp,by simp,by simp⟩
  let F : ℕ → Pair := Nat.rec start fun n P => grow P (e n)
  have ma : Monotone (fun n => (F n).a) :=
    monotone_nat_of_le_succ fun n => (hg (F n) (e n)).1
  have mb : Monotone (fun n => (F n).b) :=
    monotone_nat_of_le_succ fun n => (hg (F n) (e n)).2.1
  refine ⟨(⋃ n, (F n).a) ∩ Icc 0 1,
    (MeasurableSet.iUnion fun n => (F n).ca.measurableSet).inter measurableSet_Icc,
    inter_subset_right, ?_⟩
  intro a b hab sub
  obtain ⟨q,hq,hb⟩ := exists_rat_btwn hab
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hb
  obtain ⟨n,hn⟩ := onto ⟨(q,r),by exact_mod_cast hr⟩
  have inc : window (e n) ⊆ Ioo a b := by rw [hn]; exact Ioo_subset_Ioo hq.le hr'.le
  have pos : 0 < volume (window (e n) ∩ (F (n+1)).a) ∧
      0 < volume (window (e n) ∩ (F (n+1)).b) := (hg (F n) (e n)).2.2
  refine ⟨pos.1.trans_le (measure_mono ?_),pos.2.trans_le (measure_mono ?_)⟩
  · exact fun x hx => ⟨inc hx.1,mem_iUnion.mpr ⟨n+1,hx.2⟩,sub (inc hx.1)⟩
  · intro x hx
    refine ⟨inc hx.1, fun h => ?_⟩
    obtain ⟨m,hm⟩ := mem_iUnion.mp h.1
    exact disjoint_left.mp (F (max m (n+1))).sep (ma (le_max_left _ _) hm) (mb (le_max_right _ _) hx.2)

theorem all_intervals :
    ∃ A : Set ℝ, MeasurableSet A ∧ A ⊆ Icc 0 1 ∧
      ∀ I : Set ℝ, I.OrdConnected → I ⊆ Icc 0 1 → 0 < volume I →
        0 < volume (I ∩ A) ∧ 0 < volume (I \ A) := by
  obtain ⟨A,hm,hi,h⟩ := mixed
  refine ⟨A,hm,hi,fun I ho hs hp => ?_⟩
  have nt : I.Nontrivial := by
    by_contra hn
    exact hp.ne' ((Set.not_nontrivial_iff.mp hn).countable.measure_zero volume)
  obtain ⟨x,hx,y,hy,hxy⟩ := nt.exists_lt
  have sub : Ioo x y ⊆ I := Ioo_subset_Icc_self.trans (ho.out hx hy)
  have hi' := h x y hxy (sub.trans hs)
  exact ⟨hi'.1.trans_le (measure_mono (fun _ h => ⟨sub h.1,h.2⟩)),
    hi'.2.trans_le (measure_mono (fun _ h => ⟨sub h.1,h.2⟩))⟩

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass2.Mixed
