import Mathlib

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Strips
open Set Metric Topology
noncomputable section

abbrev Plane := ℝ × ℝ

def strip (a b : ℝ) (g h : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g p.1) (h p.1)}

def face (a b : ℝ) (g h : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo (g p.1) (h p.1)}

structure Gap (a b : ℝ) (g h : ℝ → ℝ) : Prop where
  lt : a < b
  lo : ContinuousOn g (Icc a b)
  hi : ContinuousOn h (Icc a b)
  strict : ∀ x ∈ Ioo a b, g x < h x

variable {a b : ℝ} {g h : ℝ → ℝ}

private lemma Gap.le (H : Gap a b g h) (x : ℝ) (hx : x ∈ Icc a b) : g x ≤ h x := by
  have he := closure_Ioo H.lt.ne
  exact ContinuousWithinAt.closure_le (s := Ioo a b) (by rwa [he])
    ((H.lo x hx).mono Ioo_subset_Icc_self) ((H.hi x hx).mono Ioo_subset_Icc_self)
    (fun y hy => (H.strict y hy).le)

private abbrev rect (a b : ℝ) := Icc a b ×ˢ Icc (0:ℝ) 1

private def blend (g h : ℝ → ℝ) (p : Plane) : Plane :=
  (p.1,g p.1 + p.2 * (h p.1 - g p.1))

private lemma Gap.maps (H : Gap a b g h) : MapsTo (blend g h) (rect a b) (strip a b g h) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  change x ∈ Icc a b at hx
  change t ∈ Icc (0:ℝ) 1 at ht
  have he := H.le x hx
  exact ⟨hx, by simp only [blend,mem_Icc]; constructor <;> nlinarith [ht.1, ht.2]⟩

private lemma Gap.interior (H : Gap a b g h) {p : Plane} :
    blend g h p ∈ face a b g h ↔ p ∈ Ioo a b ×ˢ Ioo (0:ℝ) 1 := by
  refine and_congr_right fun hx => ?_
  have he := H.strict p.1 hx
  simp only [blend,mem_Ioo]
  constructor
  · intro hh
    constructor
    · by_contra! h0
      nlinarith [hh.1]
    · by_contra! h0
      nlinarith [hh.2]
  · intro ht
    constructor <;> nlinarith [ht.1,ht.2]

private lemma Gap.cont (H : Gap a b g h) : ContinuousOn (blend g h) (rect a b) := by
  have l := H.lo.comp (continuous_fst.continuousOn (s := rect a b)) (fun _ hp => hp.1)
  have u := H.hi.comp (continuous_fst.continuousOn (s := rect a b)) (fun _ hp => hp.1)
  exact continuous_fst.continuousOn.prodMk (l.add (continuous_snd.continuousOn.mul (u.sub l)))

private lemma Gap.image (H : Gap a b g h) :
    blend g h '' rect a b = strip a b g h := by
  refine H.maps.image_subset.antisymm ?_
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change y ∈ Icc (g x) (h x) at hy
  rcases (H.le x hx).eq_or_lt with eq|lt
  · refine ⟨(x,0),⟨hx,left_mem_Icc.mpr zero_le_one⟩,?_⟩
    simp [blend,show y = g x by linarith [hy.1,hy.2]]
  · have hp := sub_pos.mpr lt
    refine ⟨(x,(y-g x)/(h x-g x)),⟨hx,div_nonneg (sub_nonneg.mpr hy.1) hp.le,
      (div_le_one hp).mpr (by linarith [hy.2])⟩,?_⟩
    simp [blend,div_mul_cancel₀ _ hp.ne']

theorem closed_face (H : Gap a b g h) : closure (face a b g h) = strip a b g h := by
  have cl : closure (Ioo a b ×ˢ Ioo (0:ℝ) 1) = rect a b := by
    rw [closure_prod_eq, closure_Ioo H.lt.ne, closure_Ioo zero_ne_one]
  have hc := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn H.cont
  rw [H.image] at hc
  refine (closure_minimal (s := face a b g h) (t := strip a b g h) (fun _ hp => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩)
    hc.isClosed).antisymm ?_
  have hm : MapsTo (blend g h) (Ioo a b ×ˢ Ioo (0:ℝ) 1) (face a b g h) :=
    fun _ hp => H.interior.mpr hp
  rw [← H.image, ← cl]
  exact (hm.closure_of_continuousOn (by rw [cl]; exact H.cont)).image_subset

private def Gap.map (H : Gap a b g h) : rect a b → strip a b g h :=
  fun p => ⟨blend g h p, H.maps p.property⟩

private lemma Gap.quot (H : Gap a b g h) : IsQuotientMap H.map := by
  have : CompactSpace (rect a b) := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  refine IsQuotientMap.of_surjective_continuous ?_
    ((continuousOn_iff_continuous_domRestrict.mp H.cont).subtype_mk _)
  intro p
  obtain ⟨x,hx,e⟩ := (show p.val ∈ blend g h '' rect a b by rw [H.image]; exact p.property)
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

private lemma Gap.factor {u v : ℝ → ℝ} (H : Gap a b g h) (K : Gap a b u v)
    (hk : ∀ x ∈ Icc a b, g x = h x → u x = v x)
    (p q : rect a b) (e : H.map p = H.map q) : K.map p = K.map q := by
  rcases p with ⟨⟨x,s⟩,hp⟩
  rcases q with ⟨⟨y,t⟩,hq⟩
  simp only [Subtype.ext_iff,Gap.map,blend,Prod.mk.injEq] at e ⊢
  obtain ⟨rfl,e⟩ := e
  refine ⟨rfl,?_⟩
  by_cases he : g x = h x
  · simp [hk x hp.1 he]
  · have hh : h x - g x ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    rw [mul_right_cancel₀ hh (add_left_cancel e)]

private lemma sameShape {u v : ℝ → ℝ} (H : Gap a b g h) (K : Gap a b u v)
    (hk : ∀ x ∈ Icc a b, g x = h x ↔ u x = v x) :
    ∃ e : strip a b g h ≃ₜ strip a b u v,
      ∀ p, p.val ∈ face a b g h ↔ (e p).val ∈ face a b u v := by
  let f := K.map ∘ Function.surjInv H.quot.surjective
  let l := H.map ∘ Function.surjInv K.quot.surjective
  have hf (p) : f (H.map p) = K.map p :=
    H.factor K (fun x hx => (hk x hx).mp) _ _ (Function.surjInv_eq _ _)
  have hl (p) : l (K.map p) = H.map p :=
    K.factor H (fun x hx => (hk x hx).mpr) _ _ (Function.surjInv_eq _ _)
  have cf : Continuous f := H.quot.continuous_iff.mpr (by rw [show f ∘ H.map = K.map from funext hf]; exact K.quot.continuous)
  have cl : Continuous l := K.quot.continuous_iff.mpr (by rw [show l ∘ K.map = H.map from funext hl]; exact H.quot.continuous)
  refine ⟨⟨⟨f,l,?_,?_⟩,cf,cl⟩,?_⟩
  · intro p
    obtain ⟨q,rfl⟩ := H.quot.surjective p
    rw [hf,hl]
  · intro p
    obtain ⟨q,rfl⟩ := K.quot.surjective p
    rw [hl,hf]
  · intro p
    obtain ⟨q,rfl⟩ := H.quot.surjective p
    change _ ↔ (f (H.map q)).val ∈ _
    rw [hf]
    exact H.interior.trans K.interior.symm

/-- On each side impose a sloping roof if the graphs agree there,
and a horizontal roof otherwise. -/
private def roof (a b : ℝ) (g h : ℝ → ℝ) (x : ℝ) : ℝ :=
  min (if g a = h a then x-a else b-a) (if g b = h b then b-x else b-a)

private lemma roofGap (H : Gap a b g h) :
    Gap a b (fun _ => 0) (roof a b g h) := by
  refine ⟨H.lt,continuousOn_const,?_,?_⟩
  · unfold roof
    split_ifs <;> fun_prop
  · intro x hx
    unfold roof
    rw [lt_min_iff]
    split_ifs <;> constructor <;> linarith [hx.1,hx.2]

private lemma roofEq (H : Gap a b g h) (x : ℝ) (hx : x ∈ Icc a b) :
    g x = h x ↔ 0 = roof a b g h x := by
  rcases hx.1.eq_or_lt with e|l
  · subst x
    unfold roof
    split_ifs <;> simp_all <;> linarith [H.lt]
  rcases hx.2.eq_or_lt with e|u
  · subst x
    unfold roof
    split_ifs <;> simp_all [H.lt] <;> linarith [H.lt]
  exact iff_of_false (H.strict _ ⟨l,u⟩).ne ((roofGap H).strict _ ⟨l,u⟩).ne

private lemma roofConvex :
    Convex ℝ (face a b (fun _ => 0) (roof a b g h)) := by
  intro p hp q hq s t hs ht st
  have hx := convex_Ioo a b hp.1 hq.1 hs ht st
  refine ⟨hx,?_⟩
  have comb {u v w : ℝ} (hu : p.2 < u) (hv : q.2 < v) (hw : w = s*u + t*v) :
      s*p.2 + t*q.2 < w := by
    rw [hw]
    rcases hs.eq_or_lt with e|e
    · subst s
      simp at st
      simpa [st] using hv
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu e) (mul_le_mul_of_nonneg_left hv.le ht)
  have l := (lt_min_iff.mp hp.2.2)
  have r := (lt_min_iff.mp hq.2.2)
  simp only [Prod.snd_add,Prod.smul_snd,Prod.fst_add,Prod.smul_fst, smul_eq_mul,mem_Ioo,roof,lt_min_iff]
  refine ⟨?_, ?_, ?_⟩
  · rcases hs.eq_or_lt with e|e
    · subst s; simp at st; simpa [st] using hq.2.1
    exact add_pos_of_pos_of_nonneg (mul_pos e hp.2.1) (mul_nonneg ht hq.2.1.le)
  · apply comb l.1 r.1
    split_ifs <;> nlinarith [congrArg (fun z => z*a) st, congrArg (fun z => z*b) st]
  · apply comb l.2 r.2
    split_ifs <;> nlinarith [congrArg (fun z => z*a) st, congrArg (fun z => z*b) st]


private theorem polyDisc (H : Gap a b g h) :
    ∃ e : Plane ≃ₜ ℂ,
      e '' face a b (fun _ => 0) (roof a b g h) = ball 0 1 ∧
      e '' strip a b (fun _ => 0) (roof a b g h) = closedBall 0 1 := by
  let t := face a b (fun _ => 0) (roof a b g h)
  let l := Complex.equivRealProdCLM.symm
  let L := l.toHomeomorph
  have ho : IsOpen t := by
    have hr : Continuous (roof a b g h) := by unfold roof; split_ifs <;> fun_prop
    change IsOpen ((Prod.fst : Plane → ℝ) ⁻¹' Ioo a b ∩ ({p : Plane | (0:ℝ) < p.2} ∩
      {p : Plane | p.2 < roof a b g h p.1}))
    exact (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd (hr.comp continuous_fst)))
  have hn : t.Nonempty := by
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr H.lt
    obtain ⟨y,hy⟩ := nonempty_Ioo.mpr ((roofGap H).strict x hx)
    exact ⟨(x,y),hx,hy⟩
  have hc : Convex ℝ (L '' t) := roofConvex.linear_image l.toLinearMap
  have hi : interior (L '' t) = L '' t := (L.isOpenMap _ ho).interior_eq
  have hb : Bornology.IsBounded (L '' t) := by
    have hcl : IsCompact (closure t) := by
      rw [show closure t = _ from closed_face (roofGap H), ← (roofGap H).image]
      exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (roofGap H).cont
    exact (hcl.image L.continuous).isBounded.subset (image_mono subset_closure)
  obtain ⟨e,he,hcl,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc (hi.symm ▸ hn.image L) hb
  rw [hi,image_image] at he
  rw [← L.image_closure, show closure t = _ from closed_face (roofGap H),image_image] at hcl
  exact ⟨L.trans e,he,hcl⟩

/-- Step 5. This includes all four possibilities for collapsed vertical sides.
The closed strip is the closure of the strict strip and the latter corresponds
exactly to the open Euclidean disc. -/
theorem disc (H : Gap a b g h) :
    closure (face a b g h) = strip a b g h ∧
    ∃ e : closedBall (0:ℂ) 1 ≃ₜ strip a b g h,
      ∀ z, (e z).val ∈ face a b g h ↔ ‖z.val‖ < 1 := by
  obtain ⟨e,he⟩ := sameShape H (roofGap H) (roofEq H)
  obtain ⟨l,hf,hc⟩ := polyDisc H
  let F := (e.trans (l.image _)).trans (Homeomorph.setCongr hc)
  refine ⟨closed_face H,F.symm,?_⟩
  intro z
  obtain ⟨q,rfl⟩ := F.surjective z
  rw [F.symm_apply_apply, he]
  change _ ↔ ‖l (e q).val‖ < 1
  rw [← mem_ball_zero_iff, ← hf]
  exact (l.injective.mem_set_image).symm


theorem connected (H : Gap a b g h) : IsPreconnected (face a b g h) := by
  have h : blend g h '' (Ioo a b ×ˢ Ioo (0:ℝ) 1) = face a b g h := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ hp => H.interior.mpr hp) ?_
    intro p hp
    have hp' : p ∈ strip a b g h := ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    rw [← H.image] at hp'
    obtain ⟨q,_,rfl⟩ := hp'
    exact ⟨q,H.interior.mp hp,rfl⟩
  rw [← h]
  exact ((convex_Ioo a b).prod (convex_Ioo (0:ℝ) 1)).isPreconnected.image _
    (H.cont.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

section Selection

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

def Kept (D : ℕ → Set X) (idx : ι → ℕ) (T : ι → Set X) (i : ι) :=
  ∀ k < idx i, T i ⊆ (D k)ᶜ

/-- Step 6. The first closed chart disc containing a point already supplies
a kept strip, even for points on the drawing. -/
theorem selection (D : ℕ → Set X) (idx : ι → ℕ) (T : ι → Set X)
    (closed : ∀ k, IsClosed (D k)) (cover : ∀ x, ∃ k, x ∈ D k)
    (strips : ∀ k x, x ∈ D k → ∃ i, idx i = k ∧ x ∈ closure (T i))
    (inside : ∀ i, T i ⊆ D (idx i))
    (avoid : ∀ i k, Disjoint (T i) (frontier (D k)))
    (conn : ∀ i, IsPreconnected (T i))
    (apart : ∀ i j, idx i = idx j → i ≠ j → Disjoint (T i) (T j)) :
    (∀ x, ∃ i, Kept D idx T i ∧ x ∈ closure (T i)) ∧
    (∀ i j, Kept D idx T i → Kept D idx T j → i ≠ j → Disjoint (T i) (closure (T j))
      ∨ idx i = idx j ∧ Disjoint (T i) (T j)) := by
  classical
  have dich (i k) : T i ⊆ (D k)ᶜ ∪ interior (D k) := by
    intro x hx
    by_cases hm : x ∈ D k
    · right
      by_contra he
      exact disjoint_left.mp (avoid i k) hx ⟨subset_closure hm,he⟩
    exact Or.inl hm
  have disj (k) : Disjoint (D k)ᶜ (interior (D k)) :=
    disjoint_left.mpr fun _ h₁ h₂ => h₁ (interior_subset h₂)
  constructor
  · intro x
    let k := Nat.find (cover x)
    obtain ⟨i,hi,hx⟩ := strips k x (Nat.find_spec (cover x))
    refine ⟨i,?_,hx⟩
    intro j hj
    rw [hi] at hj
    have ne : x ∈ (D j)ᶜ := Nat.find_min (cover x) hj
    have hit := mem_closure_iff.mp hx _ (closed j).isOpen_compl ne
    exact (conn i).subset_left_of_subset_union (closed j).isOpen_compl isOpen_interior
      (disj j) (dich i j) (by rwa [inter_comm])
  · intro i j ki kj ne
    rcases lt_trichotomy (idx i) (idx j) with lt|eq|gt
    · left
      have sub : T i ⊆ interior (D (idx i)) := by
        intro x hx
        exact ((dich i (idx i)) hx).resolve_left (fun no => no (inside i hx))
      exact disjoint_left.mpr fun x hx hy =>
        (closure_minimal (show T j ⊆ (interior (D (idx i)))ᶜ from
          fun y h hy => kj _ lt h (interior_subset hy)) isOpen_interior.isClosed_compl hy) (sub hx)
    · exact Or.inr ⟨eq,apart i j eq ne⟩
    · exact Or.inl (disjoint_left.mpr fun x hx hy =>
        ki _ gt hx (closure_minimal (inside j) (closed _) hy))

end Selection

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Strips
