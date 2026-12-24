import Mathlib

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.RisingSun

def shadow (g : ℝ → ℝ) (a b : ℝ) :=
  {x ∈ Ioo a b | ∃ y ∈ Ioc x b, g x < g y}

variable {a b : ℝ} {g : ℝ → ℝ}

private lemma opened (hg : ContinuousOn g (Icc a b)) : IsOpen (shadow g a b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, y, hy, h⟩
  have hc := hg.continuousAt (Icc_mem_nhds hx.1 hx.2)
  filter_upwards [isOpen_Ioo.mem_nhds hx, gt_mem_nhds hy.1,
    hc.preimage_mem_nhds (gt_mem_nhds h)] with z hz hzy hgz
  exact ⟨hz, y, ⟨hzy, hy.2⟩, hgz⟩

private lemma shape {E : Set ℝ} (ho : IsOpen E) (he : E ⊆ Ioo a b)
    {t : ℝ} (ht : t ∈ E) :
    let S := connectedComponentIn E t
    S = Ioo (sInf S) (sSup S) ∧ a ≤ sInf S ∧ sSup S ≤ b ∧
      sInf S < sSup S ∧ sInf S ∉ E ∧ sSup S ∉ E := by
  let S := connectedComponentIn E t
  have op : IsOpen S := ho.connectedComponentIn
  have ne : S.Nonempty := ⟨t, mem_connectedComponentIn ht⟩
  have sub : S ⊆ Ioo a b := (connectedComponentIn_subset E t).trans he
  have lo : a ∈ lowerBounds S := fun _ h => (sub h).1.le
  have hi : b ∈ upperBounds S := fun _ h => (sub h).2.le
  have strict : S ⊆ Ioo (sInf S) (sSup S) := by
    intro x hx
    obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hx)
    obtain ⟨u,hu,hux⟩ := exists_between hl
    obtain ⟨v,hxv,hv⟩ := exists_between hr
    exact ⟨lt_of_le_of_lt (csInf_le ⟨a,lo⟩ (hs ⟨hu,hux.trans hr⟩)) hux,
      lt_of_lt_of_le hxv (le_csSup ⟨b,hi⟩ (hs ⟨hl.trans hxv,hv⟩))⟩
  have edge : ∀ x ∈ closure S, x ∈ E → x ∈ S := by
    intro x hx hxe
    obtain ⟨y,hy,hys⟩ := mem_closure_iff.mp hx _ ho.connectedComponentIn
      (mem_connectedComponentIn hxe)
    rw [show S = connectedComponentIn E x from
      (connectedComponentIn_eq hys).trans (connectedComponentIn_eq hy).symm]
    exact mem_connectedComponentIn hxe
  have hc : IsConnected S := ⟨ne, isPreconnected_connectedComponentIn⟩
  have h := strict (mem_connectedComponentIn ht)
  exact ⟨Subset.antisymm strict (hc.Ioo_csInf_csSup_subset ⟨a,lo⟩ ⟨b,hi⟩),
    le_csInf ne lo, csSup_le ne hi, h.1.trans h.2,
    fun e => (lt_irrefl _ (strict (edge _ (csInf_mem_closure ne ⟨a,lo⟩) e)).1),
    fun e => (lt_irrefl _ (strict (edge _ (csSup_mem_closure ne ⟨b,hi⟩) e)).2)⟩

private lemma heights (hg : ContinuousOn g (Icc a b)) {l r : ℝ}
    (hl : a ≤ l) (hr : r ≤ b) (hlt : l < r)
    (hs : Ioo l r ⊆ shadow g a b) (he : r ∉ shadow g a b) : g l ≤ g r := by
  have bound : ∀ x ∈ Ioo l r, g x ≤ g r := by
    rintro x ⟨hlx,hxr⟩
    have hc := hg.mono (Icc_subset_Icc (hl.trans hlx.le) hr)
    obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxr.le) hc
    have closed := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := g m))
    obtain ⟨y,⟨hy,hey⟩,_⟩ := (isCompact_Icc.of_isClosed_subset closed inter_subset_left).exists_isGreatest
      ⟨m,hm,rfl⟩
    change g y = g m at hey
    have last : y = r := by
      by_contra hn
      obtain ⟨z,hz,hgz⟩ := (hs ⟨hlx.trans_le hy.1, lt_of_le_of_ne hy.2 hn⟩).2
      have hrz : r < z := by
        by_contra! h
        exact hgz.not_ge (hey.symm ▸ (show g z ≤ g m from hmax ⟨hy.1.trans hz.1.le,h⟩))
      exact he ⟨⟨hl.trans_lt hlt,hrz.trans_le hz.2⟩,z,⟨hrz,hz.2⟩,
        lt_of_le_of_lt (show g r ≤ g m from hmax (right_mem_Icc.mpr hxr.le)) (hey ▸ hgz)⟩
    rw [← last,hey]
    exact hmax (left_mem_Icc.mpr hxr.le)
  have hc := (hg l ⟨hl,hlt.le.trans hr⟩).mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc hl hr))
  have sub : g '' Ioo l r ⊆ Iic (g r) := image_subset_iff.mpr fun x hx => bound x hx
  exact closure_minimal sub isClosed_Iic
    (hc.mem_closure_image (by rw [closure_Ioo hlt.ne]; exact left_mem_Icc.mpr hlt.le))

/-- ana.lebesgue.rising-sun.proof. Index the intervals by the components themselves. -/
theorem risingSun (hg : ContinuousOn g (Icc a b)) :
    ∃ C : Set (Set ℝ), C.Countable ∧ C.PairwiseDisjoint id ∧ ⋃₀ C = shadow g a b ∧
      ∀ S ∈ C, ∃ l r, S = Ioo l r ∧ a ≤ l ∧ r ≤ b ∧ l < r ∧ g l ≤ g r := by
  let E := shadow g a b
  let C := connectedComponentIn E '' E
  have dis : C.PairwiseDisjoint id := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ hn
    exact disjoint_left.mpr fun _ hx hy =>
      hn ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  have rational (S) (hS : S ∈ C) : ∃ q : ℚ, (q : ℝ) ∈ S := by
    obtain ⟨t,ht,rfl⟩ := hS
    obtain ⟨eq,_,_,lt,_,_⟩ := shape (opened hg) (fun _ h => h.1) ht
    obtain ⟨q,hq⟩ := exists_rat_btwn lt
    exact ⟨q,eq.symm ▸ hq⟩
  choose q hq using fun S : C => rational S S.property
  have inj : Function.Injective q := by
    intro S T eq
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (dis S.property T.property hn) (hq S)
      (show (q S : ℝ) ∈ T.val by rw [eq]; exact hq T)
  have count : Countable C := Function.Injective.countable inj
  refine ⟨C,countable_coe_iff.mp count,dis,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨_,⟨t,_,rfl⟩,hx⟩
      exact connectedComponentIn_subset E t hx
    · exact fun h => ⟨_,⟨x,h,rfl⟩,mem_connectedComponentIn h⟩
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨eq,hl,hr,lt,_,he⟩ := shape (opened hg) (fun _ h => h.1) ht
    exact ⟨_,_,eq,hl,hr,lt,heights hg hl hr lt (eq ▸ connectedComponentIn_subset E t) he⟩

end Arche.Lessons.LebesgueMeasure.RisingSun
