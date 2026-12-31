import Mathlib
open Set MeasureTheory
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass1.Mixed

def Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
def Box := {p : ℚ × ℚ // (p.1:ℝ) < p.2}
def window (p : Box) : Set ℝ := Ioo p.val.1 p.val.2

lemma dust (p : Box) {S : Set ℝ} (hc : IsClosed S) (hs : Disjoint S Q) :
    ∃ K : Set ℝ, K ⊆ window p ∧ IsClosed K ∧ Disjoint K Q ∧ Disjoint K S ∧ 0 < volume K := by
  have hq : Q.Countable := countable_range _
  have ho : IsOpen (window p \ S) := isOpen_Ioo.sdiff hc
  obtain ⟨r,hr⟩ := exists_rat_btwn p.property
  have hne : (window p \ S).Nonempty :=
    ⟨r,hr,fun h => disjoint_left.mp hs h ⟨r,rfl⟩⟩
  have hp : 0 < volume ((window p \ S) \ Q) := by
    rw [measure_sdiff_null (hq.measure_zero _)]
    exact ho.measure_pos _ hne
  obtain ⟨K,hK,hcK,hpK⟩ := (ho.measurableSet.inter hq.measurableSet.compl).exists_lt_isCompact hp
  exact ⟨K,fun _ h => (hK h).1.1,hcK.isClosed,disjoint_left.mpr fun _ h => (hK h).2,
    disjoint_left.mpr fun _ h => (hK h).1.2,hpK⟩

structure Stage where
  A : Set ℝ
  B : Set ℝ
  ca : IsClosed A
  cb : IsClosed B
  da : Disjoint A Q
  db : Disjoint B Q
  d : Disjoint A B

lemma extend (s : Stage) (p : Box) :
    ∃ t : Stage, s.A ⊆ t.A ∧ s.B ⊆ t.B ∧
      0 < volume (window p ∩ t.A) ∧ 0 < volume (window p ∩ t.B) := by
  obtain ⟨K,ks,kc,kq,kd,kp⟩ := dust p (s.ca.union s.cb) (disjoint_union_left.mpr ⟨s.da,s.db⟩)
  obtain ⟨L,ls,lc,lq,ld,lp⟩ := dust p ((s.ca.union kc).union s.cb)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨s.da,kq⟩,s.db⟩)
  have d : Disjoint (s.A ∪ K) (s.B ∪ L) :=
    disjoint_union_right.mpr ⟨disjoint_union_left.mpr ⟨s.d,(disjoint_union_right.mp kd).2⟩,
      (disjoint_union_right.mp ld).1.symm⟩
  exact ⟨⟨_,_,s.ca.union kc,s.cb.union lc,disjoint_union_left.mpr ⟨s.da,kq⟩,
    disjoint_union_left.mpr ⟨s.db,lq⟩,d⟩,subset_union_left,subset_union_left,
    kp.trans_le (measure_mono (subset_inter ks subset_union_right)),
    lp.trans_le (measure_mono (subset_inter ls subset_union_right))⟩

theorem certificate :
    ∃ A : Set ℝ, A ⊆ Icc 0 1 ∧ MeasurableSet A ∧
      ∀ I : Set ℝ, I.OrdConnected → I ⊆ Icc 0 1 → 0 < volume I →
        0 < volume (I ∩ A) ∧ 0 < volume (I ∩ Aᶜ) := by
  classical
  have : Nonempty Box := ⟨⟨(0,1),by norm_num⟩⟩
  have : Countable Box := by unfold Box; infer_instance
  obtain ⟨p,hp⟩ := exists_surjective_nat Box
  choose next hn using extend
  let init : Stage := ⟨∅,∅,isClosed_empty,isClosed_empty,by simp,by simp,by simp⟩
  let s : ℕ → Stage := Nat.rec init (fun n t => next t (p n))
  have ma : Monotone (fun n => (s n).A) := monotone_nat_of_le_succ fun n => (hn (s n) (p n)).1
  have mb : Monotone (fun n => (s n).B) := monotone_nat_of_le_succ fun n => (hn (s n) (p n)).2.1
  let A := Icc (0:ℝ) 1 ∩ ⋃ n, (s n).A
  refine ⟨A,inter_subset_left,measurableSet_Icc.inter (MeasurableSet.iUnion fun n =>
    (s n).ca.measurableSet),?_⟩
  intro I hi sub pos
  have non : I.Nontrivial := by
    by_contra! h
    exact pos.ne' (h.measure_zero _)
  obtain ⟨x,hx,y,hy,lt⟩ := non.exists_lt
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn lt
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
  obtain ⟨n,he⟩ := hp ⟨(a,b),hb⟩
  have incl : window (p n) ⊆ I := by
    rw [he]
    exact fun _ h => hi.out hx hy ⟨(ha.trans h.1).le,(h.2.trans hb').le⟩
  have left : 0 < volume (window (p n) ∩ (s (n+1)).A) := (hn (s n) (p n)).2.2.1
  have right : 0 < volume (window (p n) ∩ (s (n+1)).B) := (hn (s n) (p n)).2.2.2
  refine ⟨left.trans_le (measure_mono ?_),right.trans_le (measure_mono ?_)⟩
  · exact fun _ h => ⟨incl h.1,sub (incl h.1),mem_iUnion.mpr ⟨n+1,h.2⟩⟩
  · intro z hz
    refine ⟨incl hz.1,fun h => ?_⟩
    obtain ⟨m,hm⟩ := mem_iUnion.mp h.2
    exact disjoint_left.mp (s (max m (n+1))).d (ma (le_max_left ..) hm) (mb (le_max_right ..) hz.2)

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass1.Mixed
