import Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Sphere
import Arche.Lessons.Singular.Sums
open Arche.Lessons.Singular Topology
open Chains Excision
open Set Real
open scoped ContinuousMap
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Matrices

/-- Matrices in column coordinates, with their usual product topology. -/
abbrev V := Eu 2
abbrev M := V × V
def det (p : M) := p.1 0 * p.2 1 - p.1 1 * p.2 0
def dot (a b : V) := a 0*b 0+a 1*b 1
abbrev G := {p : M // det p ≠ 0}
abbrev O := {p : G // ‖p.val.1‖ = 1 ∧ ‖p.val.2‖ = 1 ∧ dot p.val.1 p.val.2 = 0}
abbrev Two := Fin 2 × ↥(Sph 2)

private lemma norm2 (a : V) : ‖a‖^2 = a 0 ^ 2 + a 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

private lemma gram (a b : V) : det (a,b)^2 + dot a b ^2 = ‖a‖^2 * ‖b‖^2 := by
  rw [norm2,norm2]
  unfold det dot
  dsimp
  ring

def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def rot (i : Fin 2) (a : V) : V := WithLp.toLp 2 ![-sign i * a 1, sign i * a 0]

private lemma orient (i : Fin 2) (a : Sph 2) :
    det (a.val,rot i a.val) = sign i ∧ dot a.val (rot i a.val) = 0 := by
  have h := norm2 a.val
  rw [mem_sphere_zero_iff_norm.mp a.property,one_pow] at h
  simp [det,dot,rot]
  constructor
  · linear_combination -sign i * h
  · ring

def frame (x : Two) : O :=
  ⟨⟨(x.2.val,rot x.1 x.2.val),by
    rw [(orient _ _).1]
    unfold sign
    split <;> norm_num⟩,mem_sphere_zero_iff_norm.mp x.2.property,by
      have h := gram x.2.val (rot x.1 x.2.val)
      rw [(orient _ _).1,(orient _ _).2,mem_sphere_zero_iff_norm.mp x.2.property] at h
      have e : sign x.1 ^ 2 = 1 := by unfold sign; split <;> norm_num
      change ‖rot x.1 x.2.val‖ = 1
      nlinarith [norm_nonneg (rot x.1 x.2.val)],
    (orient _ _).2⟩

private theorem circles : Nonempty (O ≃ₜ Two) := by
  have inj : Function.Injective frame := by
    intro x y e
    apply Prod.ext
    · have v := congrArg (fun z : O => det z.val.val) e
      change det (x.2.val,rot x.1 x.2.val) = det (y.2.val,rot y.1 y.2.val) at v
      rw [(orient _ _).1,(orient _ _).1] at v
      have h : Function.Injective sign := by
        intro i j
        fin_cases i <;> fin_cases j <;> norm_num [sign]
      exact h v
    · exact Subtype.ext (congrArg (fun z : O => z.val.val.1) e)
  have sur : Function.Surjective frame := by
    rintro ⟨⟨⟨a,b⟩,ne⟩,ha,hb,h⟩
    change ‖a‖ = 1 at ha
    change ‖b‖ = 1 at hb
    change dot a b = 0 at h
    have d := gram a b
    rw [h,ha,hb] at d
    obtain ⟨i,hi⟩ : ∃ i, sign i = det (a,b) := by
      have e : det (a,b) = 1 ∨ det (a,b) = -1 := by
        apply (sq_eq_one_iff).mp
        linarith
      rcases e with p|p
      · exact ⟨0,p.symm⟩
      · exact ⟨1,p.symm⟩
    refine ⟨(i,⟨a,mem_sphere_zero_iff_norm.mpr ha⟩),Subtype.ext (Subtype.ext ?_)⟩
    apply Prod.ext
    · rfl
    change rot i a = b
    have aa := norm2 a
    rw [ha,one_pow] at aa
    unfold dot at h
    ext j
    fin_cases j <;> simp [rot,hi,det]
    · linear_combination -a 0 * h - b 0 * aa
    · linear_combination -a 1 * h - b 1 * aa
  have cs : Continuous sign := continuous_of_discreteTopology
  have cf : Continuous frame := by
    unfold frame rot
    fun_prop
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective frame ⟨inj,sur⟩) cf).symm⟩

private lemma pos (p : G) : 0 < ‖p.val.1‖ ∧ 0 < ‖p.val.2‖ := by
  constructor
  · apply norm_pos_iff.mpr
    exact fun h => p.property (by simp [det,h])
  · apply norm_pos_iff.mpr
    exact fun h => p.property (by simp [det,h])

def shear (t : ℝ) (p : G) : G :=
  ⟨(p.val.1,p.val.2 - (t*dot p.val.1 p.val.2 / ‖p.val.1‖^2) • p.val.1),by
    convert p.property using 1
    simp [det]
    ring⟩

def factor (t : ℝ) (a : V) := 1-t + t / ‖a‖

private lemma factor_pos (t : unitInterval) {a : V} (h : 0 < ‖a‖) : 0 < factor t a := by
  unfold factor
  rcases t.property.1.eq_or_lt with e|e
  · rw [← e]; norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (div_pos e h)

def stretch (t : unitInterval) (p : G) : G :=
  ⟨(factor t p.val.1 • p.val.1, factor t p.val.2 • p.val.2),by
    convert mul_ne_zero (mul_ne_zero (factor_pos t (pos p).1).ne'
      (factor_pos t (pos p).2).ne') p.property using 2
    simp [det]
    ring⟩

private lemma shear_cont : Continuous (fun z : ℝ × G => shear z.1 z.2) := by
  unfold shear dot
  fun_prop (disch := intro z; exact pow_ne_zero 2 (pos z.2).1.ne')

private lemma stretch_cont : Continuous (fun z : unitInterval × G => stretch z.1 z.2) := by
  unfold stretch factor
  fun_prop (disch := intro z; first | exact (pos z.2).1.ne' | exact (pos z.2).2.ne')

def orth (p : G) : O :=
  ⟨stretch 1 (shear 1 p),by
    have unit (a : V) (h : 0 < ‖a‖) : ‖factor 1 a • a‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < factor 1 a from factor_pos 1 h)]
      simp [factor,h.ne']
    have perp : dot (shear 1 p).val.1 (shear 1 p).val.2 = 0 := by
      have h := (pos p).1
      simp [shear,dot]
      field_simp
      rw [norm2]
      ring
    refine ⟨unit _ (pos (shear 1 p)).1,unit _ (pos (shear 1 p)).2,?_⟩
    have scale (a b : V) (r s : ℝ) : dot (r • a) (s • b) = r*s*dot a b := by
      simp [dot]
      ring
    exact (scale _ _ _ _).trans (by rw [perp,mul_zero])⟩

private lemma fixed (t : unitInterval) (s : ℝ) (p : O) :
    stretch t (shear s p.val) = p.val := by
  have h : shear s p.val = p.val := by
    apply Subtype.ext
    simp [shear,p.property.2.2]
  rw [h]
  apply Subtype.ext
  simp [stretch,factor,p.property.1,p.property.2.1]

def second (t : unitInterval) : unitInterval :=
  ⟨max 0 (2*(t:ℝ)-1),le_max_left _ _,max_le zero_le_one (by linarith [t.property.2])⟩

def deformation (z : unitInterval × G) :=
  stretch (second z.1) (shear (min 1 (2*(z.1:ℝ))) z.2)

private lemma deformation_cont : Continuous deformation := by
  apply stretch_cont.comp (f := fun z : unitInterval × G =>
    (second z.1,shear (min 1 (2*(z.1:ℝ))) z.2))
  exact (show Continuous (fun z : unitInterval × G => second z.1) from by unfold second; fun_prop).prodMk
    (shear_cont.comp (f := fun z : unitInterval × G => (min 1 (2*(z.1:ℝ)),z.2)) (by fun_prop))

private lemma start (p : G) : deformation (0,p) = p := by
  apply Subtype.ext
  norm_num [deformation,second,stretch,shear,factor]

private lemma finish (p : G) : deformation (1,p) = (orth p).val := by
  have e : second 1 = 1 := by apply Subtype.ext; norm_num [second]
  simp only [deformation,e]
  norm_num [orth]

def retract : G ≃ₕ O where
  toFun := ⟨orth,by
    apply Continuous.subtype_mk
    exact (show Continuous (fun p : G => deformation (1,p)) from
      deformation_cont.comp (continuous_const.prodMk continuous_id)).congr fun p => finish p⟩
  invFun := ⟨Subtype.val,continuous_subtypeVal⟩
  left_inv := ContinuousMap.Homotopic.symm ⟨{
    toFun := deformation
    continuous_toFun := deformation_cont
    map_zero_left := start
    map_one_left := finish }⟩
  right_inv := by
    convert ContinuousMap.Homotopic.refl _
    ext p : 1
    exact Subtype.ext (fixed 1 1 p).symm

private def split (k : ℕ) : HAbs ℤ Two k ≃ₗ[ℤ] (Fin 2 → HAbs ℤ (Sph 2) k) := by
  let j (i : Fin 2) : C(↥(Sph 2),Two) := ⟨fun x => (i,x),by fun_prop⟩
  have emb (i) : IsOpenEmbedding (j i) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (j i).continuous
      (fun _ _ e => congrArg Prod.snd e) ?_
    intro s hs
    have eq : j i '' s = {i} ×ˢ s := by
      ext ⟨a,b⟩
      simp [j,eq_comm]
      exact and_comm
    rw [eq]
    exact (isOpen_discrete _).prod hs
  have h := Sums.sum_bij (R := ℤ) j emb (fun z => ⟨z.1,z.2,rfl⟩)
    (fun _ _ _ _ e => congrArg Prod.fst e) (N := ∅) (M := ∅) (fun _ _ => Iff.rfl) k
  exact (LinearEquiv.ofBijective _ h).symm.trans (Finsupp.linearEquivFunOnFinite _ _ _)

theorem certificate :
    Nonempty (G ≃ₕ O) ∧ Nonempty (O ≃ₜ Two) ∧
    Continuous deformation ∧ (∀ p, deformation (0,p) = p) ∧
    (∀ p, deformation (1,p) = (orth p).val) ∧
    (∀ t, ∀ p : O, deformation (t,p.val) = p.val) ∧
    Nonempty (HAbs ℤ G 0 ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
    Nonempty (HAbs ℤ G 1 ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
    ∀ k, 2 ≤ k → Subsingleton (HAbs ℤ G k) := by
  let e := retract.trans circles.some.toHomotopyEquiv
  let iso (k : ℕ) : HAbs ℤ G k ≃ₗ[ℤ] (Fin 2 → HAbs ℤ (Sph 2) k) :=
    (LinearEquiv.ofBijective _ (Homotopy.partB (R := ℤ) e k)).trans (split k)
  obtain ⟨zero,first,more⟩ := Sphere.ordinary 1 le_rfl
  refine ⟨⟨retract⟩,circles,deformation_cont,start,finish,fun _ p => fixed _ _ p,
    ⟨(iso 0).trans (LinearEquiv.piCongrRight fun _ => zero.some)⟩,
    ⟨(iso 1).trans (LinearEquiv.piCongrRight fun _ => first.some)⟩,?_⟩
  intro k hk
  have : Subsingleton (HAbs ℤ (Sph 2) k) := more k (by omega) (by omega)
  exact (iso k).injective.subsingleton

end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners1.Matrices
