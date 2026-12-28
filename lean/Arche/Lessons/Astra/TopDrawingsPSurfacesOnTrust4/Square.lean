import Arche.Lessons.SurfaceWords.Words

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Square
noncomputable section

open Set Arche.Lessons.SurfaceWords.Discs

def box : Set ℂ :=
  ({z | 0 ≤ z.re} ∩ {z | z.re ≤ 1}) ∩ ({z | 0 ≤ z.im} ∩ {z | z.im ≤ 1})

lemma inside : interior box =
    ({z : ℂ | 0 < z.re} ∩ {z | z.re < 1}) ∩ ({z | 0 < z.im} ∩ {z | z.im < 1}) := by
  rw [box, interior_inter, interior_inter, interior_inter,
    Complex.interior_setOfPred_le_re, Complex.interior_setOfPred_le_im,
    Complex.interior_setOfPred_re_le, Complex.interior_setOfPred_im_le]

lemma convex : Convex ℝ box :=
  ((convex_halfSpace_re_ge 0).inter (convex_halfSpace_re_le 1)).inter
    ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le 1))

lemma compact : IsCompact box := by
  have he : box = Complex.equivRealProdCLM ⁻¹' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := rfl
  rw [he]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

lemma border {z : ℂ} : z ∈ frontier box ↔
    (0 ≤ z.re ∧ z.re ≤ 1) ∧ (0 ≤ z.im ∧ z.im ≤ 1) ∧
      (z.re = 0 ∨ z.im = 0 ∨ z.re = 1 ∨ z.im = 1) := by
  rw [compact.isClosed.frontier_eq,mem_sdiff,inside]
  simp only [box,mem_inter_iff,mem_ofPred_eq]
  grind

/-- Go up the left edge, right along the top, down, then left. -/
def path (x : ℝ) : ℂ :=
  ⟨max 0 (min 1 (min (x-1) (4-x))),max 0 (min 1 (min x (3-x)))⟩

lemma cont : Continuous path := by
  have h : path = fun x =>
      ((max 0 (min 1 (min (x-1) (4-x))) : ℝ) : ℂ) +
      ((max 0 (min 1 (min x (3-x))) : ℝ) : ℂ) * Complex.I := by
    funext x
    exact Complex.mk_eq_add_mul_I _ _
  rw [h]
  fun_prop

lemma first {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : path x = ⟨0,x⟩ := by
  obtain ⟨l,r⟩ := h
  unfold path
  rw [min_eq_left (show x-1 ≤ 4-x by linarith),min_eq_right (by linarith : x-1 ≤ 1),
    max_eq_left (by linarith : x-1 ≤ 0),min_eq_left (by linarith : x ≤ 3-x),
    min_eq_right r,max_eq_right l]

lemma second {x : ℝ} (h : x ∈ Icc (1:ℝ) 2) : path x = ⟨x-1,1⟩ := by
  obtain ⟨l,r⟩ := h
  unfold path
  rw [min_eq_left (show x-1 ≤ 4-x by linarith),min_eq_right (by linarith : x-1 ≤ 1),
    max_eq_right (by linarith : 0 ≤ x-1),min_eq_left (le_min l (by linarith : 1 ≤ 3-x)),
    max_eq_right zero_le_one]

lemma third {x : ℝ} (h : x ∈ Icc (2:ℝ) 3) : path x = ⟨1,3-x⟩ := by
  obtain ⟨l,r⟩ := h
  unfold path
  rw [min_eq_left (le_min (by linarith : 1 ≤ x-1) (by linarith : 1 ≤ 4-x)),
    max_eq_right zero_le_one,min_eq_right (by linarith : 3-x ≤ x),
    min_eq_right (by linarith : 3-x ≤ 1),max_eq_right (by linarith : 0 ≤ 3-x)]

lemma fourth {x : ℝ} (h : x ∈ Icc (3:ℝ) 4) : path x = ⟨4-x,0⟩ := by
  obtain ⟨l,r⟩ := h
  unfold path
  rw [min_eq_right (by linarith : 4-x ≤ x-1),min_eq_right (by linarith : 4-x ≤ 1),
    max_eq_right (by linarith : 0 ≤ 4-x),min_eq_right (by linarith : 3-x ≤ x),
    min_eq_right (by linarith : 3-x ≤ 1),max_eq_left (by linarith : 3-x ≤ 0)]

lemma sides {x : ℝ} (h : x ∈ Icc (0:ℝ) 4) :
    (x ∈ Icc (0:ℝ) 1 ∧ path x = ⟨0,x⟩) ∨ (x ∈ Icc (1:ℝ) 2 ∧ path x = ⟨x-1,1⟩) ∨
    (x ∈ Icc (2:ℝ) 3 ∧ path x = ⟨1,3-x⟩) ∨ (x ∈ Icc (3:ℝ) 4 ∧ path x = ⟨4-x,0⟩) := by
  rcases le_total x 1 with a|a
  · exact .inl ⟨⟨h.1,a⟩,first ⟨h.1,a⟩⟩
  rcases le_total x 2 with b|b
  · exact .inr (.inl ⟨⟨a,b⟩,second ⟨a,b⟩⟩)
  rcases le_total x 3 with c|c
  · exact .inr (.inr (.inl ⟨⟨b,c⟩,third ⟨b,c⟩⟩))
  exact .inr (.inr (.inr ⟨⟨c,h.2⟩,fourth ⟨c,h.2⟩⟩))

theorem parametrise :
    ∃ e : Disc ≃ₜ box, ∀ x ∈ Icc (0:ℝ) 4, (e (circ 4 x) : ℂ) = path x := by
  have hh := exists_homeo convex compact (c := ⟨1/2,1/2⟩) (by rw [inside]; norm_num)
    (k := 4) (by norm_num) cont ?_ ?_ ?_ ?_
  · simpa using hh
  · intro x hx
    rw [border]
    rcases sides (by simpa using hx : x ∈ Icc (0:ℝ) 4) with
      ⟨h,e⟩|⟨h,e⟩|⟨h,e⟩|⟨h,e⟩ <;> rw [e] <;> simp only [mem_Icc] at * <;> grind
  · rintro ⟨u,v⟩ hb
    rw [border] at hb
    change (0 ≤ u ∧ u ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) ∧ (u = 0 ∨ v = 0 ∨ u = 1 ∨ v = 1) at hb
    rcases hb with ⟨⟨a,b⟩,⟨c,d⟩,rfl|rfl|rfl|rfl⟩
    · exact ⟨v,⟨c,by push_cast; linarith⟩,first ⟨c,d⟩⟩
    · exact ⟨4-u,⟨by linarith,by push_cast; linarith⟩,
        by rw [fourth ⟨by linarith,by linarith⟩,sub_sub_cancel]⟩
    · exact ⟨3-v,⟨by linarith,by push_cast; linarith⟩,
        by rw [third ⟨by linarith,by linarith⟩,sub_sub_cancel]⟩
    · exact ⟨u+1,⟨by linarith,by push_cast; linarith⟩,
        by rw [second ⟨by linarith,by linarith⟩,add_sub_cancel_right]⟩
  · intro x hx y hy e
    norm_num only [Nat.cast_ofNat,mem_Ico] at hx hy
    rcases sides ⟨hx.1,hx.2.le⟩ with ⟨h,i⟩|⟨h,i⟩|⟨h,i⟩|⟨h,i⟩ <;>
      rcases sides ⟨hy.1,hy.2.le⟩ with ⟨k,j⟩|⟨k,j⟩|⟨k,j⟩|⟨k,j⟩ <;>
      have a := congrArg Complex.re (i.symm.trans (e.trans j)) <;>
      have b := congrArg Complex.im (i.symm.trans (e.trans j)) <;>
      dsimp only at a b <;> linarith [h.1,h.2,k.1,k.2,hx.2,hy.2]
  · norm_num [path]

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Square
