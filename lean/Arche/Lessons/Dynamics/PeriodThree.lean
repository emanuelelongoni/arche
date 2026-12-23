import Mathlib
namespace Arche.Lessons.Dynamics.PeriodThree
open Set Function
def Seg (S : Set ℝ) := ∃ a b, a ≤ b ∧ S = Icc a b

lemma cut {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (c : ContinuousOn f (Icc a b)) :
    ∃ S, Seg S ∧ S ⊆ Icc a b ∧ f '' S = uIcc (f a) (f b) := by
  let U := Icc a b ∩ f ⁻¹' {f a}
  have cu : IsCompact U := isCompact_Icc.of_isClosed_subset (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s,⟨⟨sa,sb⟩,hs⟩,last⟩ := cu.exists_isMaxOn
    ⟨a,left_mem_Icc.mpr ab,rfl⟩ continuous_id.continuousOn
  change f s = f a at hs
  have sub := Icc_subset_Icc sa (le_refl b)
  let V := Icc s b ∩ f ⁻¹' {f b}
  have cv : IsCompact V := isCompact_Icc.of_isClosed_subset ((c.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t,⟨⟨st,tb⟩,ht⟩,first⟩ := cv.exists_isMinOn
    ⟨b,right_mem_Icc.mpr sb,rfl⟩ continuous_id.continuousOn
  change f t = f b at ht
  have sub' := Icc_subset_Icc sa tb
  refine ⟨Icc s t,⟨s,t,st,rfl⟩,sub',Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,⟨sx,xt⟩,rfl⟩
    by_contra out
    have mid : f a ∈ uIcc (f x) (f t) ∨ f b ∈ uIcc (f s) (f x) := by
      rw [hs,ht]
      simp only [mem_uIcc] at out ⊢
      grind
    rcases mid with l|r
    · obtain ⟨y,hy,fy⟩ := intermediate_value_uIcc (c.mono (by
        rw [uIcc_of_le xt]; exact Icc_subset_Icc (sa.trans sx) tb)) l
      rw [uIcc_of_le xt] at hy
      have ys : y ≤ s := last ⟨⟨sa.trans (sx.trans hy.1),hy.2.trans tb⟩,fy⟩
      have : x = s := by linarith [hy.1]
      exact out (by rw [this,hs]; exact left_mem_uIcc)
    · obtain ⟨y,hy,fy⟩ := intermediate_value_uIcc (c.mono (by
        rw [uIcc_of_le sx]; exact Icc_subset_Icc sa (xt.trans tb))) r
      rw [uIcc_of_le sx] at hy
      have ty : t ≤ y := first ⟨⟨hy.1,hy.2.trans (xt.trans tb)⟩,fy⟩
      have : x = t := by linarith [hy.2]
      exact out (by rw [this,ht]; exact right_mem_uIcc)
  · rw [← hs,← ht,← uIcc_of_le st]
    exact intermediate_value_uIcc (c.mono (by rwa [uIcc_of_le st]))

lemma pull {f : ℝ → ℝ} {A B : Set ℝ} (a : Seg A) (b : Seg B)
    (c : ContinuousOn f A) (cover : B ⊆ f '' A) :
    ∃ S, Seg S ∧ S ⊆ A ∧ f '' S = B := by
  obtain ⟨i,j,_,rfl⟩ := a
  obtain ⟨u,v,uv,rfl⟩ := b
  obtain ⟨x,hx,rfl⟩ := cover (left_mem_Icc.mpr uv)
  obtain ⟨y,hy,rfl⟩ := cover (right_mem_Icc.mpr uv)
  rcases le_total x y with h|h
  · have sub := Icc_subset_Icc hx.1 hy.2
    obtain ⟨S,s,t,e⟩ := cut h (c.mono sub)
    exact ⟨S,s,t.trans sub,e.trans (uIcc_of_le uv)⟩
  · have sub := Icc_subset_Icc hy.1 hx.2
    obtain ⟨S,s,t,e⟩ := cut h (c.mono sub)
    exact ⟨S,s,t.trans sub,e.trans (uIcc_of_ge uv)⟩

lemma fixed {f : ℝ → ℝ} {A : Set ℝ} (a : Seg A) (c : ContinuousOn f A)
    (cover : A ⊆ f '' A) : ∃ x ∈ A, f x = x := by
  obtain ⟨i,j,ij,rfl⟩ := a
  obtain ⟨x,hx,fx⟩ := cover (left_mem_Icc.mpr ij)
  obtain ⟨y,hy,fy⟩ := cover (right_mem_Icc.mpr ij)
  obtain ⟨z,hz,h⟩ := isPreconnected_Icc.intermediate_value hx hy (c.sub continuousOn_id)
    (show (0:ℝ) ∈ Icc (f x-x) (f y-y) by constructor <;> linarith [hx.1,hy.2])
  exact ⟨z,hz,sub_eq_zero.mp h⟩

variable {f : ℝ → ℝ} {J : Set ℝ}
lemma middle (m : MapsTo f J J) (p : ∃ x ∈ J, minimalPeriod f x = 3) :
    ∃ b ∈ J, f (f (f b)) = b ∧
      (f (f b) < b ∧ b < f b ∨ f b < b ∧ b < f (f b)) := by
  obtain ⟨x,hx,h⟩ := p
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨e,ne⟩ := minimalPeriod_eq_prime_iff.mp h
  change f (f (f x)) = x at e
  change f x ≠ x at ne
  have a : f (f x) ≠ x := fun t => ne ((congrArg f t).symm.trans e)
  have b : f (f x) ≠ f x := fun t => ne (t.symm.trans ((congrArg f t).symm.trans e))
  have dis : (f (f x) < x ∧ x < f x ∨ f x < x ∧ x < f (f x)) ∨
      (x < f x ∧ f x < f (f x) ∨ f (f x) < f x ∧ f x < x) ∨
      (f x < f (f x) ∧ f (f x) < x ∨ x < f (f x) ∧ f (f x) < f x) := by grind
  rcases dis with d|d|d
  · exact ⟨x,hx,e,d⟩
  · exact ⟨f x,m hx,congrArg f e,by rwa [e]⟩
  · exact ⟨f (f x),m (m hx),congrArg f (congrArg f e),by rwa [e]⟩

lemma pair (j : OrdConnected J) (c : ContinuousOn f J) (m : MapsTo f J J)
    (p : ∃ x ∈ J, minimalPeriod f x = 3) :
    ∃ A B : Set ℝ, ∃ b : ℝ, Seg A ∧ Seg B ∧ A ⊆ J ∧ B ⊆ J ∧ B ⊆ f '' A ∧
      A ∪ B ⊆ f '' B ∧ (∀ x ∈ A, x ∈ B → x = b) ∧ f (f b) ∉ B ∧ f b ≠ b := by
  obtain ⟨b,hb,e,o⟩ := middle m p
  have sa := j.uIcc_subset hb (m (m hb))
  have sb := j.uIcc_subset hb (m hb)
  have a := intermediate_value_uIcc (c.mono sa)
  rw [e,uIcc_comm (f b)] at a
  have g := intermediate_value_uIcc (c.mono sb)
  refine ⟨uIcc b (f (f b)),uIcc b (f b),b,⟨_,_,min_le_max ,rfl⟩,⟨_,_,min_le_max,rfl⟩,sa,sb,a,
    Subset.trans ?_ g,?_,?_,?_⟩
  · intro x hx
    simp only [mem_union,mem_uIcc] at hx ⊢
    grind
  · intro x h k
    simp only [mem_uIcc] at h k
    grind
  · simp only [mem_uIcc]; grind
  · grind

lemma route {A B : Set ℝ} (a : Seg A) (b : Seg B) (ca : ContinuousOn f A)
    (cb : ContinuousOn f B) (ab : B ⊆ f '' A) (ba : A ∪ B ⊆ f '' B) (k : ℕ) :
    ∃ S, Seg S ∧ S ⊆ B ∧ f^[k+2] '' S = B ∧
      ∀ x ∈ S, (∀ i ≤ k, f^[i] x ∈ B) ∧ f^[k+1] x ∈ A := by
  induction k with
  | zero =>
    obtain ⟨D,d,da,ed⟩ := pull a b ca ab
    obtain ⟨S,s,sb,es⟩ := pull b d cb (da.trans (subset_union_left.trans ba))
    refine ⟨S,s,sb,?_,fun x hx => ⟨?_,da (es.subset (mem_image_of_mem f hx))⟩⟩
    · change (f ∘ f) '' S = B
      rw [image_comp,es,ed]
    · intro i hi
      have : i = 0 := by omega
      simpa [this] using sb hx
  | succ k ih =>
    obtain ⟨D,d,db,ed,h⟩ := ih
    obtain ⟨S,s,sb,es⟩ := pull b d cb (db.trans (subset_union_right.trans ba))
    refine ⟨S,s,sb,?_,?_⟩
    · rw [show k.succ+2 = (k+2).succ by omega,iterate_succ,image_comp,es,ed]
    intro x hx
    obtain ⟨l,r⟩ := h (f x) (es.subset (mem_image_of_mem f hx))
    refine ⟨?_,r⟩
    rintro (_|i) hi
    · exact sb hx
    · exact l i (by omega)

/-- top.dynamics.period-three.proof, for a self-map continuous on any real interval. -/
theorem periods (j : OrdConnected J) (c : ContinuousOn f J) (m : MapsTo f J J)
    (p : ∃ x ∈ J, minimalPeriod f x = 3) (n : ℕ) (hn : 0 < n) :
    ∃ x ∈ J, minimalPeriod f x = n := by
  obtain ⟨A,B,b,a,s,aj,bj,ab,ba,meet,out,ne⟩ := pair j c m p
  match n with
  | 0 => omega
  | 1 =>
    obtain ⟨x,hx,h⟩ := fixed s (c.mono bj) (subset_union_right.trans ba)
    exact ⟨x,bj hx,minimalPeriod_eq_one_iff_isFixedPt.mpr h⟩
  | k+2 =>
    obtain ⟨S,u,sb,e,r⟩ := route a s (c.mono aj) (c.mono bj) ab ba k
    obtain ⟨x,hx,ret⟩ := fixed u ((c.iterate m (k+2)).mono (sb.trans bj)) (sb.trans e.ge)
    obtain ⟨l,t⟩ := r x hx
    have per : IsPeriodicPt f (k+2) x := ret
    refine ⟨x,bj (sb hx),le_antisymm (per.minimalPeriod_le hn) ?_⟩
    by_contra! less
    let d := minimalPeriod f x
    have pos : 0 < d := per.minimalPeriod_pos hn
    change d < k+2 at less
    have h : f^[d] x = x := isPeriodicPt_minimalPeriod f x
    have last : f^[k+1] x = b := by
      apply meet _ t
      have eq : f^[k+1] x = f^[k+1-d] x := by
        calc
          _ = f^[k+1-d+d] x := by rw [Nat.sub_add_cancel (by omega)]
          _ = _ := by rw [iterate_add_apply,h]
      rw [eq]
      exact l _ (by omega)
    rw [iterate_succ_apply',last] at ret
    cases k with
    | zero =>
      have : d = 1 := by omega
      rw [this,iterate_one] at h
      rw [iterate_one,h] at last
      exact ne (ret.trans last)
    | succ k =>
      apply out
      rw [ret]
      exact l 1 (by omega)
