import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic

/-! Attaching a disc along homotopic maps gives homotopy equivalent spaces (a step of
top.morse.false-collapsible.witness). A point of the disc is written `r x` with `|x| = 1` and
`0 ≤ r ≤ 1`. -/
noncomputable section
namespace Arche.Lessons.Morse.AttachDisc
open unitInterval Set

variable {X Y Z Z' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace Z']

/-- `Z` arises from `Y` by attaching a disc along `f`. The points of the disc are `r x` with `x` on the
circle `X` and `r ∈ [0,1]`; `p (x, r)` is the image of `r x` in `Z`, and `j` is the map `Y → Z`. In `Z`
the point `1 x` agrees with `f x`. The last condition says that `Z` has no other identifications and
the topology of a quotient: a continuous map on `Z` is given by continuous maps on the disc and on `Y`
that agree at the points `1 x` and `f x`. -/
structure Attached (f : C(X,Y)) (p : C(X × I,Z)) (j : C(Y,Z)) : Prop where
  center : ∀ x x', p (x,0) = p (x',0)
  rim : ∀ x, p (x,1) = j (f x)
  all : ∀ z, (∃ q, p q = z) ∨ ∃ y, j y = z
  lift : ∀ (W : Type) [TopologicalSpace W] (a : C(X × I,W)) (b : C(Y,W)),
    (∀ x x', a (x,0) = a (x',0)) → (∀ x, a (x,1) = b (f x)) →
      ∃ g : C(Z,W), (∀ q, g (p q) = a q) ∧ ∀ y, g (j y) = b y

/-- The number `t`, moved into `[0,1]`. -/
def cl (t : ℝ) : I := projIcc 0 1 zero_le_one t

lemma clContinuous : Continuous cl := continuous_projIcc (h := zero_le_one)
lemma clVal {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : cl t = ⟨t,h⟩ := projIcc_of_mem _ h
lemma clZero : cl 0 = 0 := projIcc_left _
lemma clOne {t : ℝ} (h : 1 ≤ t) : cl t = 1 := projIcc_of_right_le _ h
lemma clSelf (t : I) : cl t = t := projIcc_val _ t

variable {f g : C(X,Y)} {p : C(X × I,Z)} {j : C(Y,Z)} {p' : C(X × I,Z')} {j' : C(Y,Z')}

/-- Two maps on `Z` are homotopic if there are homotopies on the disc and on `Y` that agree at the
points `1 x` and `f x` at each time. -/
lemma homotopy (h : Attached f p j) (a b : C(Z,Z')) (A : C((X × I) × I,Z')) (B : C(Y × I,Z'))
    (center : ∀ x x' t, A ((x,0),t) = A ((x',0),t)) (rim : ∀ x t, A ((x,1),t) = B (f x,t))
    (a0 : ∀ q, a (p q) = A (q,0)) (a1 : ∀ y, a (j y) = B (y,0))
    (b0 : ∀ q, b (p q) = A (q,1)) (b1 : ∀ y, b (j y) = B (y,1)) : a.Homotopic b := by
  obtain ⟨G,hp,hj⟩ := h.lift C(I,Z') A.curry B.curry (fun x x' => ContinuousMap.ext (center x x'))
    fun x => ContinuousMap.ext (rim x)
  have e (z : Z) : G z 0 = a z ∧ G z 1 = b z := by
    rcases h.all z with ⟨q,rfl⟩ | ⟨y,rfl⟩
    · rw [hp,a0,b0]; exact ⟨rfl,rfl⟩
    · rw [hj,a1,b1]; exact ⟨rfl,rfl⟩
  exact ⟨{ toFun := fun q => G q.2 q.1
           continuous_toFun := by fun_prop
           map_zero_left := fun z => (e z).1
           map_one_left := fun z => (e z).2 }⟩

/-- The map of the text on the disc: `r x ↦ 2 r x` for `r ≤ 1/2` and `r x ↦ H_{2r-1}(x)` for
`r ≥ 1/2`, where `H_0 = g` and `H_1 = f`. -/
def stretch (h' : Attached g p' j') (H : g.Homotopy f) : C(X × I,Z') where
  toFun q := if (q.2 : ℝ) ≤ 1/2 then p' (q.1,cl (2 * q.2)) else j' (H (cl (2 * q.2 - 1),q.1))
  continuous_toFun := by
    have := clContinuous
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun q hq => ?_
    rw [hq,clOne (by norm_num),show (2 * (1/2) - 1 : ℝ) = 0 by norm_num,clZero,h'.rim,H.apply_zero]

/-- The map of the first space to the second one: the identity on `Y`, and `stretch` on the disc. -/
lemma mapOf (h : Attached f p j) (h' : Attached g p' j') (H : g.Homotopy f) :
    ∃ F : C(Z,Z'), (∀ q, F (p q) = stretch h' H q) ∧ ∀ y, F (j y) = j' y := by
  refine h.lift Z' (stretch h' H) j' (fun x x' => ?_) fun x => ?_
  · simp only [stretch,ContinuousMap.coe_mk,Icc.coe_zero]
    rw [ite_eq_left (by norm_num),ite_eq_left (by norm_num),mul_zero,clZero]
    exact h'.center x x'
  · simp only [stretch,ContinuousMap.coe_mk,Icc.coe_one]
    rw [ite_eq_right (by norm_num),clOne (by norm_num),H.apply_one]

/-- The composition maps the disc to the disc with a quarter of the radius, followed by the reversed
homotopy and the homotopy. Cancelling the homotopies gives a deformation to the map that stretches
the small disc, and this one is deformed to the identity. -/
lemma composition (h : Attached f p j) (h' : Attached g p' j') (H : g.Homotopy f)
    (F : C(Z,Z')) (hF : ∀ q, F (p q) = stretch h' H q) (hFj : ∀ y, F (j y) = j' y)
    (G : C(Z',Z)) (hG : ∀ q, G (p' q) = stretch h H.symm q) (hGj : ∀ y, G (j' y) = j y) :
    (G.comp F).Homotopic (ContinuousMap.id Z) := by
  have cc := clContinuous
  -- the smaller disc is stretched, and everything outside is moved to the border
  obtain ⟨M,hM,hMj⟩ : ∃ M : C(Z,Z), (∀ q, M (p q) = p (q.1,cl (4 * q.2))) ∧ ∀ y, M (j y) = j y := by
    refine h.lift Z ⟨fun q => p (q.1,cl (4 * q.2)),by fun_prop⟩ j (fun x x' => ?_) fun x => ?_
    · simp only [ContinuousMap.coe_mk,Icc.coe_zero,mul_zero,clZero]
      exact h.center x x'
    · simp only [ContinuousMap.coe_mk,Icc.coe_one]
      rw [clOne (by norm_num)]
      exact h.rim x
  -- the time at which the homotopy stands at the radius `r`, if it goes back only to the time `t`
  let time (r t : ℝ) : ℝ := max t (max (2 - 4 * r) (2 * r - 1))
  let A : C((X × I) × I,Z) :=
    { toFun := fun q => if (q.1.2 : ℝ) ≤ 1/4 then p (q.1.1,cl (4 * q.1.2)) else
        j (H (cl (time q.1.2 q.2),q.1.1))
      continuous_toFun := by
        refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun q hq => ?_
        have : (1 : ℝ) ≤ time q.1.2 q.2 := by
          rw [hq]; exact le_max_of_le_right (le_max_of_le_left (by norm_num))
        rw [clOne this,hq,clOne (by norm_num),h.rim,H.apply_one] }
  have first : (G.comp F).Homotopic M := by
    refine homotopy h _ _ A ⟨fun q => j q.1,by fun_prop⟩ (fun x x' t => ?_) (fun x t => ?_)
      (fun q => ?_) (fun y => ?_) (fun q => ?_) hMj
    · simp only [A,ContinuousMap.coe_mk,Icc.coe_zero]
      rw [ite_eq_left (by norm_num),ite_eq_left (by norm_num),mul_zero,clZero]
      exact h.center x x'
    · simp only [A,ContinuousMap.coe_mk,Icc.coe_one]
      rw [ite_eq_right (by norm_num),clOne (le_max_of_le_right (le_max_of_le_right (by norm_num))),
        H.apply_one]
    · obtain ⟨x,r⟩ := q
      have r0 := r.prop.1
      have r1 := r.prop.2
      rw [ContinuousMap.comp_apply,hF]
      simp only [A,stretch,ContinuousMap.coe_mk,Icc.coe_zero]
      by_cases c : (r : ℝ) ≤ 1/2
      · rw [ite_eq_left c,hG]
        simp only [stretch,ContinuousMap.coe_mk]
        have e : cl (2 * r) = ⟨2 * r,by constructor <;> linarith⟩ := clVal _
        rw [e]
        by_cases c' : (r : ℝ) ≤ 1/4
        · rw [ite_eq_left (by linarith : 2 * (r : ℝ) ≤ 1/2),ite_eq_left c']
          congr 3
          ring
        · rw [ite_eq_right (by linarith : ¬ 2 * (r : ℝ) ≤ 1/2),ite_eq_right c',
            ContinuousMap.Homotopy.symm_apply]
          congr 3
          have k : time r 0 = 2 - 4 * r := by
            simp only [time]
            rw [max_eq_left (by linarith : 2 * (r : ℝ) - 1 ≤ 2 - 4 * r),max_eq_right (by linarith)]
          rw [k,clVal (t := 2 - 4 * r) (by constructor <;> linarith),
            clVal (t := 2 * (2 * r) - 1) (by constructor <;> linarith)]
          refine Subtype.ext ?_
          rw [coe_symm_eq]
          ring
      · rw [ite_eq_right c,hGj,ite_eq_right (by linarith)]
        congr 3
        have k : time r 0 = 2 * r - 1 := by
          simp only [time]
          rw [max_eq_right (by linarith : 2 - 4 * (r : ℝ) ≤ 2 * r - 1),max_eq_right (by linarith)]
        rw [k]
    · rw [ContinuousMap.comp_apply,hFj,hGj]
      rfl
    · obtain ⟨x,r⟩ := q
      rw [hM]
      simp only [A,ContinuousMap.coe_mk,Icc.coe_one]
      split
      · rfl
      · next c => rw [clOne (le_max_left _ _),H.apply_one,clOne (by linarith),h.rim]
  have second : M.Homotopic (ContinuousMap.id Z) := by
    refine homotopy h _ _ ⟨fun q => p (q.1.1,cl ((4 - 3 * q.2) * q.1.2)),by fun_prop⟩
      ⟨fun q => j q.1,by fun_prop⟩ (fun x x' t => ?_) (fun x t => ?_)
      (fun q => ?_) hMj (fun q => ?_) fun y => rfl
    · simp only [ContinuousMap.coe_mk,Icc.coe_zero,mul_zero,clZero]
      exact h.center x x'
    · simp only [ContinuousMap.coe_mk,Icc.coe_one]
      rw [clOne (by have := t.prop.2; linarith)]
      exact h.rim x
    · rw [hM]
      simp
    · simp only [ContinuousMap.coe_mk,Icc.coe_one]
      rw [show (4 - 3 * 1 : ℝ) * q.2 = q.2 by ring,clSelf]
      rfl
  exact first.trans second

/-- If `f, g : X → Y` are homotopic, the spaces that arise from `Y` by attaching a disc along `f` and
along `g` are homotopy equivalent. -/
theorem equivalence (h : Attached f p j) (h' : Attached g p' j') (H : g.Homotopy f) :
    Nonempty (ContinuousMap.HomotopyEquiv Z Z') := by
  obtain ⟨F,hF,hFj⟩ := mapOf h h' H
  obtain ⟨G,hG,hGj⟩ := mapOf h' h H.symm
  refine ⟨⟨F,G,composition h h' H F hF hFj G hG hGj,?_⟩⟩
  refine composition h' h H.symm G hG hGj F (fun q => ?_) hFj
  rw [hF,ContinuousMap.Homotopy.symm_symm]

/-- A way to see that a Hausdorff space `Z` arises by attaching the ball `D` of radius `ρ` in a normed
space: `Z` is covered by the images of `D` and `Y`, and points are identified only on the border of
`D`, by `f`. -/
theorem ofBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {ρ : ℝ} (hρ : 0 < ρ)
    [Nonempty (Metric.sphere (0 : E) ρ)] [CompactSpace Y] [T2Space Z]
    (f : C(Metric.sphere (0 : E) ρ,Y)) (Φ : C(Metric.closedBall (0 : E) ρ,Z)) (j : C(Y,Z))
    (rim : ∀ x : Metric.sphere (0 : E) ρ, Φ ⟨x.val,Metric.sphere_subset_closedBall x.prop⟩ = j (f x))
    (all : ∀ z, (∃ d, Φ d = z) ∨ ∃ y, j y = z)
    (inj : ∀ d d', Φ d = Φ d' → d = d' ∨ (‖d.val‖ = ρ ∧ ‖d'.val‖ = ρ))
    (inner : ∀ d y, Φ d = j y → ‖d.val‖ = ρ) (jInj : Function.Injective j) :
    ∃ p : C(Metric.sphere (0 : E) ρ × I,Z), Attached f p j := by
  have ns (x : Metric.sphere (0 : E) ρ) : ‖x.val‖ = ρ := mem_sphere_zero_iff_norm.mp x.prop
  have nr (q : Metric.sphere (0 : E) ρ × I) : ‖(q.2 : ℝ) • q.1.val‖ = q.2 * ρ := by
    rw [norm_smul,ns,Real.norm_of_nonneg q.2.prop.1]
  let π : C(Metric.sphere (0 : E) ρ × I,Metric.closedBall (0 : E) ρ) :=
    ⟨fun q => ⟨(q.2 : ℝ) • q.1.val,mem_closedBall_zero_iff.mpr (by
      rw [nr]; exact mul_le_of_le_one_left hρ.le q.2.prop.2)⟩,by fun_prop⟩
  have πOne (x) : π (x,1) = ⟨x.val,Metric.sphere_subset_closedBall x.prop⟩ :=
    Subtype.ext (one_smul _ _)
  have πZero (x) : (π (x,0)).val = 0 := zero_smul _ _
  have πAll (d) : ∃ q, π q = d := by
    by_cases h : d.val = 0
    · obtain ⟨x⟩ := ‹Nonempty (Metric.sphere (0 : E) ρ)›
      exact ⟨(x,0),Subtype.ext ((πZero x).trans h.symm)⟩
    · have pos : 0 < ‖d.val‖ := norm_pos_iff.mpr h
      have le : ‖d.val‖ ≤ ρ := mem_closedBall_zero_iff.mp d.prop
      refine ⟨(⟨(ρ / ‖d.val‖) • d.val,mem_sphere_zero_iff_norm.mpr ?_⟩,⟨‖d.val‖ / ρ,by positivity,
        (div_le_one hρ).mpr le⟩),Subtype.ext ?_⟩
      · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
        field_simp
      · change (‖d.val‖ / ρ) • (ρ / ‖d.val‖) • d.val = d.val
        rw [smul_smul]
        have : ‖d.val‖ / ρ * (ρ / ‖d.val‖) = 1 := by field_simp
        rw [this,one_smul]
  have πOuter (q) (h : ‖(π q).val‖ = ρ) : q.2 = 1 := by
    rw [show (π q).val = (q.2 : ℝ) • q.1.val from rfl,nr] at h
    exact Subtype.ext (mul_right_cancel₀ hρ.ne' (h.trans (one_mul _).symm))
  have πInj (q q') (h : π q = π q') : q = q' ∨ (q.2 = 0 ∧ q'.2 = 0) := by
    have e : (q.2 : ℝ) • q.1.val = (q'.2 : ℝ) • q'.1.val := congrArg Subtype.val h
    have r : (q.2 : ℝ) = q'.2 := by
      have := congrArg norm e
      rw [nr,nr] at this
      exact mul_right_cancel₀ hρ.ne' this
    by_cases z : (q.2 : ℝ) = 0
    · exact .inr ⟨Subtype.ext z,Subtype.ext (r ▸ z)⟩
    · rw [← r] at e
      exact .inl (Prod.ext (Subtype.ext (smul_right_injective _ z e)) (Subtype.ext r))
  have one (x) : Φ (π (x,1)) = j (f x) := by rw [πOne]; exact rim x
  refine ⟨Φ.comp π,fun x x' => ?_,one,fun z => ?_,fun W _ a b center ab => ?_⟩
  · change Φ (π _) = Φ (π _)
    rw [show π (x,0) = π (x',0) from Subtype.ext ((πZero x).trans (πZero x').symm)]
  · refine (all z).imp_left ?_
    rintro ⟨d,rfl⟩
    obtain ⟨q,rfl⟩ := πAll d
    exact ⟨q,rfl⟩
  · -- the disc and `Y` together are compact, so `Z` has the topology of a quotient
    let s : C((Metric.sphere (0 : E) ρ × I) ⊕ Y,Z) := ⟨Sum.elim (Φ.comp π) j,by fun_prop⟩
    have onto : Function.Surjective s := by
      intro z
      rcases all z with ⟨d,rfl⟩ | ⟨y,rfl⟩
      · obtain ⟨q,rfl⟩ := πAll d
        exact ⟨.inl q,rfl⟩
      · exact ⟨.inr y,rfl⟩
    have quot : Topology.IsQuotientMap s := s.continuous.isClosedMap.isQuotientMap s.continuous onto
    let u : C((Metric.sphere (0 : E) ρ × I) ⊕ Y,W) := ⟨Sum.elim a b,by fun_prop⟩
    have border (q) (h : ‖(π q).val‖ = ρ) : a q = b (f q.1) ∧ Φ (π q) = j (f q.1) := by
      obtain ⟨x,r⟩ := q
      obtain rfl : r = 1 := πOuter _ h
      exact ⟨ab x,one x⟩
    have fibre : ∀ v w, s v = s w → u v = u w := by
      have mixed (q y) (h : Φ (π q) = j y) : a q = b y := by
        obtain ⟨e,e'⟩ := border q (inner _ _ h)
        rw [e,jInj (e'.symm.trans h)]
      rintro (q | y) (q' | y') h
      · have h : Φ (π q) = Φ (π q') := h
        change a q = a q'
        rcases inj _ _ h with e | ⟨e,e'⟩
        · rcases πInj q q' e with rfl | ⟨z,z'⟩
          · rfl
          · obtain ⟨x,r⟩ := q
            obtain ⟨x',r'⟩ := q'
            obtain rfl : r = 0 := z
            obtain rfl : r' = 0 := z'
            exact center x x'
        · obtain ⟨m,n⟩ := border q e
          obtain ⟨m',n'⟩ := border q' e'
          rw [m,m',jInj (n.symm.trans (h.trans n'))]
      · exact mixed q y' h
      · exact (mixed q' y h.symm).symm
      · exact congrArg b (jInj h)
    refine ⟨quot.lift u fibre,fun q => ?_,fun y => ?_⟩
    · exact DFunLike.congr_fun (quot.lift_comp u fibre) (.inl q)
    · exact DFunLike.congr_fun (quot.lift_comp u fibre) (.inr y)

end Arche.Lessons.Morse.AttachDisc
