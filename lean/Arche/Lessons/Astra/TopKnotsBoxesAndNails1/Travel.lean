import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Moves

noncomputable section
open Set Topology Filter
open scoped unitInterval
namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Travel

open Power Metric Moves
abbrev Home := E ≃ₜ E
def Small (e : Home) := ∃ (m : I → Home) (L : ℝ),
    Motion m ∧ (∀ t x, L ≤ ‖x‖ → m t x = x) ∧ m 1 = e

lemma refl : Small (Homeomorph.refl E) :=
  ⟨fun _ => Homeomorph.refl E,0,⟨fun _ => rfl,continuous_snd⟩,fun _ _ _ => rfl,rfl⟩
lemma comp {e g : Home} (he : Small e) (hg : Small g) : Small (e.trans g) := by
  obtain ⟨m,L,⟨m0,cm⟩,s,rfl⟩ := he
  obtain ⟨n,K,⟨n0,cn⟩,t,rfl⟩ := hg
  refine ⟨fun u => (m u).trans (n u),max L K,⟨fun x => ?_,
    cn.comp (continuous_fst.prodMk cm)⟩,fun u x hx => ?_,rfl⟩
  · simp [m0,n0]
  · simp [s u x (le_of_max_le_left hx),t u x (le_of_max_le_right hx)]

lemma rev {e : Home} (he : Small e) : Small e.symm := by
  obtain ⟨m,L,⟨m0,cm⟩,s,rfl⟩ := he
  refine ⟨fun u => (m 1).symm.trans (m (unitInterval.symm u)),L,⟨fun x => ?_,
    cm.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((m 1).symm.continuous.comp continuous_snd))⟩,fun u x hx => ?_,?_⟩
  · simp
  · have h : (m 1).symm x = x := (m 1).symm_apply_eq.mpr (s 1 x hx).symm
    simp [h,s _ x hx]
  · ext x; simp [m0]

variable {ι : Type}
def Carries (A B : ι → Set E) : Prop := ∃ e, Small e ∧ ∀ i, e '' A i = B i
lemma same (A : ι → Set E) : Carries A A :=
  ⟨_,refl, fun _ => by simp⟩
lemma back {A B : ι → Set E} (h : Carries A B) : Carries B A := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨_,rev he, fun i => by rw [← h i]; simp [image_image]⟩
lemma thenGo {A B C : ι → Set E} (h : Carries A B) (k : Carries B C) : Carries A C := by
  obtain ⟨e,he,h⟩ := h
  obtain ⟨g,hg,k⟩ := k
  exact ⟨_,comp he hg,fun i => by rw [← k i, ← h i, image_image]; rfl⟩

lemma travel {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (A : X → ι → Set E) (h : ∀ t, ∀ᶠ u in 𝓝 t, Carries (A t) (A u))
    (s t : X) : Carries (A s) (A t) := by
  let U := {u | Carries (A s) (A u)}
  have hu : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      filter_upwards [h x] with y hy
      exact fun he => hx (thenGo he (back hy))
    · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      filter_upwards [h x] with y hy
      exact thenGo hx hy
  exact (show t ∈ U by rw [hu.eq_univ ⟨s,same _⟩]; trivial)


lemma compactRing (A : Power.Circle) : IsCompact A.ring := by
  have hc : IsClosed A.plane := isClosed_eq
    (A.f.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)) continuous_const
  exact (isCompact_closedBall A.c A.r).of_isClosed_subset
    (hc.inter (isClosed_eq (by fun_prop : Continuous fun x => ‖x-A.c‖) continuous_const))
    (fun x hx => by rw [mem_closedBall,dist_eq_norm]; exact hx.2.le)

lemma gap {S T : Set E} (h : IsCompact S) (k : IsCompact T) (hd : Disjoint S T) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y ∈ T, r ≤ dist x y := by
  by_cases he : (S ×ˢ T).Nonempty
  · obtain ⟨p,hp,m⟩ := (h.prod k).exists_isMinOn he
      (continuous_fst.dist continuous_snd).continuousOn
    refine ⟨_, dist_pos.mpr (show p.1 ≠ p.2 from fun e =>
      disjoint_left.mp hd hp.1 (e.symm ▸ hp.2)), fun x hx y hy => m (a := (x,y)) ⟨hx,hy⟩⟩
  exact ⟨1,one_pos,fun x hx y hy => (he ⟨(x,y),hx,hy⟩).elim⟩


abbrev Cc := Power.Circle
def sized (A : Cc) (r : ℝ) (h : 0 < r) : Cc := {A with r := r, pos := h}

lemma radial (A : Cc) (r : ℝ) (h : 0 < r) {x : E} (hx : x ∈ (sized A r h).ring)
    (s : ℝ) (hs : 0 ≤ s) :
    ∃ y ∈ A.plane, ‖y-A.c‖ = s ∧ dist x y = |r-s| := by
  have hr : ‖x-A.c‖ = r := hx.2
  refine ⟨A.c + (s/r) • (x-A.c),?_,?_,?_⟩
  · unfold Power.Circle.plane
    simp only [mem_ofPred_eq,add_sub_cancel_left]
    exact A.f.ker.smul_mem _ hx.1
  · rw [add_sub_cancel_left,norm_smul,hr,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hs h.le),
      div_mul_cancel₀ _ h.ne']
  · have e : x - (A.c + (s/r) • (x-A.c)) = (1 - s/r) • (x-A.c) := by rw [sub_smul,one_smul,sub_add_eq_sub_sub]
    rw [dist_eq_norm,e,norm_smul,hr,Real.norm_eq_abs,show |1-s/r| * r = |(1-s/r)*r| by rw [abs_mul,abs_of_pos h],sub_mul,one_mul,div_mul_cancel₀ _ h.ne'] 

lemma fix_img {e : Home} {S : Set E} (h : ∀ x ∈ S, e x = x) : e '' S = S := by
  rw [image_congr (show EqOn e id S from h),image_id]

lemma shrinkOne (A : Cc) (δ r : ℝ) (hd : 0 < δ) (hle : δ ≤ A.r/2)
    (hr : 0 < r) (h : |r-A.r| ≤ δ/4) :
    ∃ e, Small e ∧ e '' A.ring = (sized A r hr).ring ∧
      ∀ x, (∀ y ∈ A.ring, δ ≤ dist x y) → e x = x := by
  obtain ⟨m,hm,hf,he⟩ := resize A δ r hd hle hr h
  refine ⟨m 1,⟨m,δ+A.r+‖A.c‖,hm,?_,rfl⟩,he,hf 1⟩
  intro t x hx
  apply hf
  intro y hy
  have h1 := dist_triangle x y A.c
  have h2 := dist_triangle x A.c 0
  rw [dist_eq_norm y,hy.2] at h1
  rw [dist_zero_right,dist_zero_right] at h2
  linarith

variable [Finite ι]

lemma sweep {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (A : ι → Cc)
    (r : ι → X → ℝ) (hr : ∀ i t, 0 < r i t) (cr : ∀ i, Continuous (r i))
    (hd : ∀ t i j, i ≠ j → Disjoint (sized (A i) (r i t) (hr i t)).ring
      (sized (A j) (r j t) (hr j t)).ring) (s t : X) :
    Carries (fun i => (sized (A i) (r i s) (hr i s)).ring)
      (fun i => (sized (A i) (r i t) (hr i t)).ring) := by
  classical
  let D := fun x i => (sized (A i) (r i x) (hr i x)).ring
  apply travel D _ s t
  intro x
  have step (i : ι) : ∀ᶠ y in 𝓝 x, ∃ e, Small e ∧ e '' D x i = D y i ∧
      ∀ j, j ≠ i → e '' D x j = D x j ∧ e '' D y j = D y j := by
    let B := sized (A i) (r i x) (hr i x)
    let T := ⋃ j : {j // j ≠ i}, D x j
    have ct : IsCompact T := isCompact_iUnion fun j => compactRing _
    have dt : Disjoint B.ring T :=
      disjoint_iUnion_right.mpr fun j => hd x i _ (Ne.symm j.property)
    obtain ⟨d,hp,sep⟩ := gap (compactRing B) ct dt
    let δ := min (d/2) (B.r/2)
    have pd : 0 < δ := lt_min (half_pos hp) (half_pos B.pos)
    have close : ∀ᶠ y in 𝓝 x, ∀ j, |r j y - r j x| < δ/4 := by
      apply eventually_all.mpr
      intro j
      simpa [Real.dist_eq] using (cr j).continuousAt.eventually
        (Metric.ball_mem_nhds (r j x) (show 0 < δ/4 by positivity))
    filter_upwards [close] with y hy
    obtain ⟨e,he,eq,fix⟩ := shrinkOne B δ (r i y) pd (min_le_right _ _) (hr i y) (hy i).le
    refine ⟨_,he,eq,fun j hj => ⟨fix_img ?_,fix_img ?_⟩⟩
    · intro p hp'
      apply fix
      intro q hq
      have l := sep q hq p (mem_iUnion.mpr ⟨⟨j,hj⟩,hp'⟩)
      rw [dist_comm] at l
      exact le_trans (min_le_left _ _) (by linarith)
    · intro p hp'
      apply fix
      intro q hq
      obtain ⟨z,hz,ez,dz⟩ := radial (A j) _ (hr j y) hp' _ (hr j x).le
      have l := sep q hq z (mem_iUnion.mpr ⟨⟨j,hj⟩,hz,ez⟩)
      have ht := dist_triangle q p z
      rw [dist_comm q p,dz] at ht
      have ll : δ ≤ d/2 := min_le_left _ _
      linarith [hy j]
  filter_upwards [eventually_all.mpr step] with y hy
  suffices ∀ S : Finset ι, ∃ e, Small e ∧ ∀ i, e '' D x i = if i ∈ S then D y i else D x i by
    let inst := Fintype.ofFinite ι
    simpa [Carries] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_,refl,fun i => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g,hg,eg⟩ := ih
    obtain ⟨e,he,eq,hfix⟩ := hy i
    refine ⟨_,comp hg he,fun j => ?_⟩
    change (e ∘ g) '' D x j = _
    rw [show (e ∘ g) '' D x j = e '' (g '' D x j) from (image_image e g _).symm,eg]
    by_cases h : j = i
    · subst j; simp [hi,eq]
    · by_cases hj : j ∈ S <;> simp [h,hj,(hfix j h).1,(hfix j h).2]


def Free (A : ι → Cc) := ∀ i j, i ≠ j → ∀ s, 0 ≤ s → s ≤ (A i).r^2 →
    s ≤ (A j).r^2 → Disjoint ((A i).shrink s) ((A j).shrink s)
def rings (A : ι → Cc) := fun i => (A i).ring
lemma zero (A : Cc) : A.shrink 0 = A.ring := by
  simp [Power.Circle.shrink,Power.Circle.ring,Real.sqrt_sq A.pos.le]
omit [Finite ι] in
lemma apart {A : ι → Cc} (h : Free A) (i j : ι) (hij : i ≠ j) :
    Disjoint (A i).ring (A j).ring := by
  simpa only [zero] using h i j hij 0 le_rfl (sq_nonneg _) (sq_nonneg _)

lemma down (A : ι → Cc) (h : Free A) (T : ℝ) (hp : 0 ≤ T) (ht : ∀ i, T < (A i).r^2) :
    ∃ B : ι → Cc, Carries (rings A) (rings B) ∧ Free B ∧
      ∀ i, (B i).c = (A i).c ∧ (B i).r = Real.sqrt ((A i).r^2-T) ∧
        (B i).ring = (A i).shrink T := by
  let r := fun i (s : Icc 0 T) => Real.sqrt ((A i).r^2-s.val)
  have pos (i s) : 0 < r i s := Real.sqrt_pos.mpr (sub_pos.mpr (s.2.2.trans_lt (ht i)))
  let u : Icc 0 T := ⟨0,le_rfl,hp⟩
  let v : Icc 0 T := ⟨T,hp,le_rfl⟩
  let B := fun i => sized (A i) (r i v) (pos i v)
  have eq (i) : (B i).r^2 = (A i).r^2-T := Real.sq_sqrt (sub_nonneg.mpr (ht i).le)
  have add (i s) : (B i).shrink s = (A i).shrink (T+s) := by
    unfold Power.Circle.shrink
    rw [eq,sub_sub]
    rfl
  refine ⟨B,?_,?_,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · have a0 : rings A = fun i => (sized (A i) (r i u) (pos i u)).ring :=
      funext fun i => (zero (A i)).symm
    rw [a0]
    let inst : PreconnectedSpace (Icc 0 T) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact sweep A r pos (fun i => by unfold r; fun_prop)
      (fun s i j hij => h i j hij s.val s.2.1 (s.2.2.trans (ht i).le)
        (s.2.2.trans (ht j).le)) u v
  · intro i j hij s hs hi hj
    rw [add,add]
    apply h i j hij _ (add_nonneg hp hs) <;> linarith [eq i,eq j]


lemma isolate (A : ι → Cc) (h : Free A) (i : ι) (hi : ∀ j, (A i).r ≤ (A j).r) :
    ∃ B : ι → Cc, Carries (rings A) (rings B) ∧ Free B ∧
      ∀ j, j ≠ i → ∀ x ∈ (B j).ring, 2 * (B i).r < dist x (B i).c := by
  let s := (A i).r^2
  have ps : 0 < s := pow_pos (A i).pos 2
  have le (j) : s ≤ (A j).r^2 := pow_le_pow_left₀ (A i).pos.le (hi j) 2
  let r := fun j t => Real.sqrt ((A j).r^2-t)
  have cr (j) : Continuous (r j) := by unfold r; fun_prop
  have ri : r i s = 0 := by simp [r,s]
  have hold (j) : ∀ᶠ t in 𝓝 s, t < s → j ≠ i → ∀ x ∈ (A j).shrink t,
      2 * r i t < dist x (A i).c := by
    by_cases e : j = i
    · exact Eventually.of_forall fun _ _ hn => (hn e).elim
    have hc : (A i).c ∈ (A i).shrink s :=
      ⟨by simp [Power.Circle.plane],by simp [s]⟩
    have hn := disjoint_left.mp (h i j (Ne.symm e) s ps.le le_rfl (le j)) hc
    have compact : IsCompact ((A j).shrink s) := by
      have hc' : IsClosed (A j).plane := isClosed_eq
        ((A j).f.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)) continuous_const
      exact (isCompact_closedBall (A j).c (r j s)).of_isClosed_subset
        (hc'.inter (isClosed_eq (by fun_prop : Continuous fun x => ‖x-(A j).c‖) continuous_const))
        (fun x hx => by rw [mem_closedBall,dist_eq_norm]; exact hx.2.le)
    obtain ⟨δ,pδ,hδ⟩ := gap (isCompact_singleton (x := (A i).c)) compact
      (disjoint_singleton_left.mpr hn)
    have close : ∀ᶠ t in 𝓝 s, 2 * r i t + |r j t - r j s| < δ :=
      (show Continuous fun t => 2 * r i t + |r j t - r j s| by
        have := cr i; have cj := cr j; fun_prop).continuousAt.eventually
          (gt_mem_nhds (by simpa [ri] using pδ : 2 * r i s + |r j s - r j s| < δ))
    filter_upwards [close] with t ht ts _ x hx
    have px : 0 < r j t := Real.sqrt_pos.mpr (sub_pos.mpr (ts.trans_le (le j)))
    obtain ⟨y,hy,ey,dy⟩ := radial (A j) _ px hx (r j s) (Real.sqrt_nonneg _)
    have l := hδ _ rfl y ⟨hy,ey⟩
    have tt := dist_triangle (A i).c x y
    rw [dist_comm (A i).c x,dy] at tt
    linarith


  obtain ⟨t,ht,pt,ts⟩ := ((eventually_all.mpr hold).filter_mono
    (nhdsWithin_le_nhds (s := Iio s)) |>.and
      ((eventually_gt_nhds ps).filter_mono nhdsWithin_le_nhds |>.and
        (show ∀ᶠ t in 𝓝[<] s, t < s from self_mem_nhdsWithin))).exists
  obtain ⟨B,go,fr,eq⟩ := down A h t pt.le (fun j => ts.trans_le (le j))
  refine ⟨B,go,fr,fun j hj x hx => ?_⟩
  rw [(eq i).1,(eq i).2.1]
  rw [(eq j).2.2] at hx
  exact ht j ts hj x hx
end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Travel

