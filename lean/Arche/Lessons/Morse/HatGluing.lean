import Arche.Lessons.Morse.CutDisc
import Arche.Lessons.Morse.AttachDisc

/-! The space of the dunce hat arises from the circle through the vertices 1, 2, 3 by attaching a disc
(a step of top.morse.false-collapsible.witness). -/
noncomputable section
namespace Arche.Lessons.Morse.HatGluing
open Finset Space CutDisc Set.Notation
open Arche.Lessons.Simplicial.Chains (Complex IsMap)
open DunceHat (hat triangles)

/-- The circle `C`: the simplices of `K` with vertices among 1, 2, 3 (here 0, 1, 2). These are the
edges `12`, `23`, `13`, since `123` is not a triangle of `K`. -/
def circle : Complex (Fin 8) where
  faces := {s | s ∈ hat.faces ∧ s ⊆ {0,1,2}}
  empty := ⟨hat.empty,empty_subset _⟩
  down := fun ⟨a,b⟩ sub => ⟨hat.down a sub,sub.trans b⟩

instance : DecidablePred (· ∈ circle.faces) := fun s =>
  inferInstanceAs (Decidable (s ∈ hat.faces ∧ s ⊆ {0,1,2}))

lemma labelMap : IsMap disc hat label := by
  rintro s ⟨t,ht,sub⟩
  have : ∀ t ∈ tri, (corners t).image label ∈ hat.faces := allTri (by decide +kernel)
  exact hat.down (this t ht) (image_subset_image sub)

/-- The four sides of the square. -/
def sides : List (ℤ × ℤ × ℤ) := [(1,0,2),(-1,0,2),(0,1,2),(0,-1,2)]

lemma sideNonneg {u : Fin 14 → ℝ} (hu : u ∈ space disc) {l} (hl : l ∈ sides) (v : Fin 14) :
    0 ≤ u v * value l v := by
  have : ∀ l ∈ sides, ∀ v, 0 ≤ value l v := by decide +kernel
  exact mul_nonneg (hu.1 v) (Int.cast_nonneg (this l hl v))

lemma drawBound {u : Fin 14 → ℝ} (hu : u ∈ space disc) {l} (hl : l ∈ sides) :
    0 ≤ (l.1 * (draw u).1 + l.2.1 * (draw u).2 + l.2.2 : ℝ) := by
  rw [← drawValue hu]
  exact sum_nonneg fun v _ => sideNonneg hu hl v

lemma drawNorm {u : Fin 14 → ℝ} (hu : u ∈ space disc) : ‖draw u‖ ≤ 2 := by
  have a := drawBound hu (l := (1,0,2)) (by simp [sides])
  have b := drawBound hu (l := (-1,0,2)) (by simp [sides])
  have c := drawBound hu (l := (0,1,2)) (by simp [sides])
  have d := drawBound hu (l := (0,-1,2)) (by simp [sides])
  push_cast at a b c d
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- The points on the border of the disc: only the vertices `0, …, 8` have a positive weight. -/
def Border (u : Fin 14 → ℝ) : Prop := ∀ v : Fin 14, 9 ≤ v → u v = 0

lemma normBorder {u : Fin 14 → ℝ} (hu : u ∈ space disc) : ‖draw u‖ = 2 ↔ Border u := by
  constructor
  · intro h
    have onSide : ∃ l ∈ sides, (l.1 * (draw u).1 + l.2.1 * (draw u).2 + l.2.2 : ℝ) = 0 := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at h
      rcases max_choice |(draw u).1| |(draw u).2| with e | e <;> rw [e] at h <;>
        rcases (abs_eq zero_le_two).mp h with g | g
      · exact ⟨(-1,0,2),by simp [sides],by push_cast; linarith⟩
      · exact ⟨(1,0,2),by simp [sides],by push_cast; linarith⟩
      · exact ⟨(0,-1,2),by simp [sides],by push_cast; linarith⟩
      · exact ⟨(0,1,2),by simp [sides],by push_cast; linarith⟩
    obtain ⟨l,hl,z⟩ := onSide
    rw [← drawValue hu] at z
    intro v hv
    have := (sum_eq_zero_iff_of_nonneg fun v _ => sideNonneg hu hl v).mp z v (mem_univ v)
    have inner : ∀ l ∈ sides, ∀ v : Fin 14, 9 ≤ v → value l v ≠ 0 := by decide +kernel
    exact (mul_eq_zero.mp this).resolve_right (Int.cast_ne_zero.mpr (inner l hl v hv))
  · intro h
    obtain ⟨t,ht,out⟩ := support hu
    have side : ∀ t ∈ tri, ∃ l ∈ sides, ∀ v ∈ corners t, v < 9 → value l v = 0 :=
      allTri (by decide +kernel)
    obtain ⟨l,hl,z⟩ := side t ht
    have zero : (l.1 * (draw u).1 + l.2.1 * (draw u).2 + l.2.2 : ℝ) = 0 := by
      rw [← drawValue hu]
      refine sum_eq_zero fun v _ => ?_
      by_cases a : v ∈ corners t
      · by_cases b : v < 9
        · rw [z v a b,Int.cast_zero,mul_zero]
        · rw [h v (not_lt.mp b),zero_mul]
      · rw [out v a,zero_mul]
    refine le_antisymm (drawNorm hu) ?_
    have one := (le_abs_self _).trans (norm_fst_le (draw u))
    have one' := (neg_le_abs _).trans (norm_fst_le (draw u))
    have two := (le_abs_self _).trans (norm_snd_le (draw u))
    have two' := (neg_le_abs _).trans (norm_snd_le (draw u))
    simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> push_cast at zero <;> linarith

/-- The drawing is a homeomorphism of the disc `|D|` with the square. -/
def board : space disc ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 2 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun u : space disc => (⟨draw u.val,mem_closedBall_zero_iff.mpr (drawNorm u.prop)⟩ :
      Metric.closedBall (0 : ℝ × ℝ) 2))
    ⟨fun u u' h => Subtype.ext (drawInjective u.prop u'.prop (congrArg Subtype.val h)),fun d => by
      have h := mem_closedBall_zero_iff.mp d.prop
      obtain ⟨u,hu,e⟩ := cover (X := d.val.1) (Y := d.val.2) ((norm_fst_le _).trans h)
        ((norm_snd_le _).trans h)
      exact ⟨⟨u,hu⟩,Subtype.ext e⟩⟩)
    ((drawContinuous.comp continuous_subtypeVal).subtype_mk _)

lemma boardVal (u : space disc) : (board u).val = draw u.val := rfl

/-! ### The identifications -/

lemma pushLe {u : Fin 14 → ℝ} (pos : ∀ v, 0 ≤ u v) (v : Fin 14) : u v ≤ push label u (label v) := by
  have := single_le_sum (f := fun w => if label w = label v then u w else 0)
    (fun w _ => by split; exacts [pos w,le_rfl]) (mem_univ v)
  rwa [ite_eq_left rfl] at this

lemma pushVal {u : Fin 14 → ℝ} {t} (ht : t ∈ tri) (h : ∀ v, v ∉ corners t → u v = 0) {w}
    (hw : w ∈ corners t) : push label u (label w) = u w := by
  have inj : ∀ t ∈ tri, ∀ v ∈ corners t, ∀ w ∈ corners t, label v = label w → v = w :=
    allTri (by decide +kernel)
  refine (sum_eq_single w (fun v _ ne => ?_) (by simp)).trans (ite_eq_left rfl)
  split
  · next e => exact h v fun g => ne (inj t ht v g w hw e)
  · rfl

lemma pushPos {u : Fin 14 → ℝ} {k : Fin 8} (h : 0 < push label u k) : ∃ v, label v = k ∧ 0 < u v := by
  obtain ⟨v,_,hv⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : Fin 14 => (0 : ℝ))
    (g := fun v => if label v = k then u v else 0) (by rw [sum_const_zero]; exact h)
  split at hv
  · next e => exact ⟨v,e,hv⟩
  · exact absurd hv (lt_irrefl _)

/-- A point is sent to the circle exactly if it lies on the border. -/
lemma pushCircle {u : Fin 14 → ℝ} (hu : u ∈ space disc) : push label u ∈ space circle ↔ Border u := by
  constructor
  · intro h v hv
    obtain ⟨_,_,s,hs,out⟩ := memSpace.mp h
    have far : ∀ v : Fin 14, 9 ≤ v → label v ∉ ({0,1,2} : Finset (Fin 8)) := by decide +kernel
    exact le_antisymm ((pushLe hu.1 v).trans_eq (out _ fun g => far v hv (hs.2 g))) (hu.1 v)
  · intro h
    obtain ⟨t,ht,out⟩ := support hu
    obtain ⟨a,b,_⟩ := pushMem labelMap hu
    have small : ∀ t ∈ tri, ((corners t).filter (· < 9)).image label ∈ circle.faces :=
      allTri (by decide +kernel)
    refine memSpace.mpr ⟨a,b,_,small t ht,fun k hk => ?_⟩
    refine sum_eq_zero fun v _ => ?_
    split
    · next e =>
      by_contra ne
      refine hk (e ▸ mem_image_of_mem _ (mem_filter.mpr ⟨?_,?_⟩))
      · by_contra g; exact ne (out v g)
      · by_contra g; exact ne (h v (not_lt.mp g))
    · rfl

lemma half {u u' : Fin 14 → ℝ} (hu : u ∈ space disc) (hu' : u' ∈ space disc)
    (e : push label u = push label u') {v : Fin 14} (hv : 9 ≤ v) (pos : 0 < u v) :
    0 < u' v ∧ ∀ w, 0 < u w → u' w = u w := by
  obtain ⟨t,ht,out⟩ := support hu
  obtain ⟨t',ht',out'⟩ := support hu'
  have same : ∀ v v' : Fin 14, 9 ≤ v → label v' = label v → v' = v := by decide +kernel
  have p' : 0 < u' v := by
    obtain ⟨v',l,p⟩ := pushPos (u := u') (k := label v) (e ▸ pos.trans_le (pushLe hu.1 v))
    exact same v v' hv l ▸ p
  refine ⟨p',fun w hw => ?_⟩
  have star : ∀ t ∈ tri, ∀ t' ∈ tri, ∀ v ∈ corners t, v ∈ corners t' → 9 ≤ v →
      ∀ w ∈ corners t, ∀ w' ∈ corners t', label w' = label w → w' = w := by
    have h : (tri.all fun t => tri.all fun t' => decide (∀ v ∈ corners t, v ∈ corners t' → 9 ≤ v →
      ∀ w ∈ corners t, ∀ w' ∈ corners t', label w' = label w → w' = w)) = true := by decide +kernel
    exact fun t ht t' ht' => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h t ht) t' ht')
  have val : push label u' (label w) = u w := by rw [← e]; exact pushVal ht out (inCorner out hw)
  obtain ⟨w',l,p⟩ := pushPos (u := u') (k := label w) (val ▸ hw)
  obtain rfl := star t ht t' ht' v (inCorner out pos) (inCorner out' p') hv w (inCorner out hw) w'
    (inCorner out' p) l
  rw [← val,pushVal ht' out' (inCorner out' p)]

/-- Points of the disc are identified in `|K|` only if they lie on the border. -/
lemma identified {u u' : Fin 14 → ℝ} (hu : u ∈ space disc) (hu' : u' ∈ space disc)
    (e : push label u = push label u') : u = u' ∨ (Border u ∧ Border u') := by
  by_cases h : Border u ∧ Border u'
  · exact .inr h
  · left
    have : ∃ v : Fin 14, 9 ≤ v ∧ (0 < u v ∨ 0 < u' v) := by
      by_contra g
      push Not at g
      exact h ⟨fun v hv => le_antisymm (g v hv).1 (hu.1 v),fun v hv => le_antisymm (g v hv).2 (hu'.1 v)⟩
    obtain ⟨v,hv,p⟩ := this
    have both : 0 < u v ∧ 0 < u' v := by
      rcases p with p | p
      · exact ⟨p,(half hu hu' e hv p).1⟩
      · exact ⟨(half hu' hu e.symm hv p).1,p⟩
    funext w
    rcases (hu.1 w).eq_or_lt with a | a
    · rcases (hu'.1 w).eq_or_lt with b | b
      · rw [← a,← b]
      · exact (half hu' hu e.symm hv both.2).2 w b
    · exact ((half hu hu' e hv both.1).2 w a).symm

/-- Each point of `|K|` comes from the disc. -/
lemma onto {z : Fin 8 → ℝ} (hz : z ∈ space hat) : ∃ u ∈ space disc, push label u = z := by
  obtain ⟨a,b,s,⟨T,hT,sub⟩,out⟩ := memSpace.mp hz
  have ex : ∀ T ∈ triangles, ∃ t ∈ tri, (corners t).image label = T := by decide +kernel
  have inj : ∀ t ∈ tri, ∀ v ∈ corners t, ∀ w ∈ corners t, label v = label w → v = w :=
    allTri (by decide +kernel)
  obtain ⟨t,ht,rfl⟩ := ex T hT
  let u : Fin 14 → ℝ := fun v => if v ∈ corners t then z (label v) else 0
  have hu : ∀ v, v ∉ corners t → u v = 0 := fun v hv => ite_eq_right hv
  refine ⟨u,memSpace.mpr ⟨fun v => ?_,?_,_,⟨t,ht,Subset.refl _⟩,hu⟩,funext fun k => ?_⟩
  · simp only [u]; split; exacts [a _,le_rfl]
  · rw [← b,← sum_subset (subset_univ ((corners t).image label)) fun k _ g => out k fun h => g (sub h),
      sum_image (inj t ht)]
    simp only [u,sum_ite_mem,univ_inter]
  · by_cases h : k ∈ (corners t).image label
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      rw [pushVal ht hu hw]
      exact ite_eq_left hw
    · rw [out k fun g => h (sub g)]
      refine sum_eq_zero fun v _ => ?_
      split
      · next e => exact hu v fun g => h (e ▸ mem_image_of_mem _ g)
      · rfl

/-- The map of the square onto `|K|`. -/
def Φ : C(Metric.closedBall (0 : ℝ × ℝ) 2,space hat) :=
  (along labelMap).comp ⟨board.symm,board.symm.continuous⟩

lemma ΦVal (d) : (Φ d).val = push label (board.symm d).val := rfl

lemma ballNorm (d : Metric.closedBall (0 : ℝ × ℝ) 2) : ‖d.val‖ = 2 ↔ Border (board.symm d).val := by
  rw [← normBorder (board.symm d).prop,← boardVal,board.apply_symm_apply]

/-- The inclusion of the circle. -/
def j : C(space circle,space hat) where
  toFun y := ⟨y.val,y.prop.1,y.prop.2.1,y.prop.2.2.imp fun _ h => ⟨h.1.1,h.2⟩⟩
  continuous_toFun := continuous_subtypeVal.subtype_mk _

/-- The attaching map: the border of the square goes to the circle. -/
def f : C(Metric.sphere (0 : ℝ × ℝ) 2,space circle) where
  toFun x := ⟨(Φ ⟨x.val,Metric.sphere_subset_closedBall x.prop⟩).val,by
    rw [ΦVal,pushCircle (board.symm _).prop,← ballNorm]
    exact mem_sphere_zero_iff_norm.mp x.prop⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtypeVal.comp (Φ.continuous.comp ?_)) _
    exact continuous_subtypeVal.subtype_mk _

instance : Nonempty (Metric.sphere (0 : ℝ × ℝ) 2) :=
  ⟨⟨(2,0),mem_sphere_zero_iff_norm.mpr (by simp [Prod.norm_def])⟩⟩

/-- `|K|` is the circle with a disc attached along `f`. -/
theorem attached :
    ∃ p : C(Metric.sphere (0 : ℝ × ℝ) 2 × unitInterval,space hat), AttachDisc.Attached f p j := by
  refine AttachDisc.ofBall two_pos f Φ j (fun x => Subtype.ext rfl) (fun z => .inl ?_)
    (fun d d' h => ?_) (fun d y h => ?_) fun y y' h => Subtype.ext (congrArg (fun z => z.val) h)
  · obtain ⟨u,hu,e⟩ := onto z.prop
    refine ⟨board ⟨u,hu⟩,Subtype.ext ?_⟩
    rw [ΦVal,board.symm_apply_apply]
    exact e
  · have h : push label (board.symm d).val = push label (board.symm d').val := congrArg Subtype.val h
    rw [ballNorm,ballNorm]
    exact (identified (board.symm d).prop (board.symm d').prop h).imp_left fun e =>
      board.symm.injective (Subtype.ext e)
  · have h : push label (board.symm d).val = y.val := congrArg Subtype.val h
    rw [ballNorm,← pushCircle (board.symm d).prop,h]
    exact y.prop

end Arche.Lessons.Morse.HatGluing
