import Mathlib
noncomputable section
open Real MeasureTheory Set
open scoped ContDiff
namespace Arche.Lessons.Forms.VectorFields
abbrev V := Fin 3 → ℝ
abbrev P := ℝ × ℝ
def e (i : Fin 3) : V := Pi.single i 1
def dot (x y : V) := x 0*y 0 + x 1*y 1 + x 2*y 2
def cross (x y : V) : V := ![x 1*y 2-x 2*y 1,x 2*y 0-x 0*y 2,x 0*y 1-x 1*y 0]
def curl (A : V → V) (x : V) : V :=
  let L := fderiv ℝ A x
  ![L (e 1) 2-L (e 2) 1,L (e 2) 0-L (e 0) 2,L (e 0) 1-L (e 1) 0]
def div (A : V → V) (x : V) := ∑ i, fderiv ℝ A x (e i) i


lemma coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → V}
    {x : E} (ha : DifferentiableAt ℝ a x) (i : Fin 3) :
    HasFDerivAt (fun y => a y i) ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).comp
      (fderiv ℝ a x)) x :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp x ha.hasFDerivAt

lemma dotD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → V}
    {x : E} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (u : E) :
    fderiv ℝ (fun y => dot (a y) (b y)) x u =
    dot (fderiv ℝ a x u) (b x) + dot (a x) (fderiv ℝ b x u) := by
  have H (i : Fin 3) := ((coord ha i).mul
    (coord hb i))
  have h := (((H 0).add (H 1)).add (H 2)).fderiv
  simp only [Pi.add_def, Pi.mul_def] at h
  unfold dot
  rw [h]
  simp
  ring


lemma exterior (A : V → V) (x y z : V) :
    dot (fderiv ℝ A x y) z - dot (fderiv ℝ A x z) y = dot (curl A x) (cross y z) := by
  have H (w : V) : fderiv ℝ A x w = w 0 • fderiv ℝ A x (e 0) +
      w 1 • fderiv ℝ A x (e 1) + w 2 • fderiv ℝ A x (e 2) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [e]
  rw [H y,H z]
  simp [dot,curl,cross]
  ring


abbrev J := Icc (0:ℝ) 1
def grad (f : V → ℝ) (x : V) : V := fun i => fderiv ℝ f x (e i)
def dOne (A : V → V) (x y z : V) :=
  dot (fderiv ℝ A x y) z - dot (fderiv ℝ A x z) y
def dTwo (A : V → V) (x y z w : V) :=
  dot (fderiv ℝ A x y) (cross z w) - dot (fderiv ℝ A x z) (cross y w)
    + dot (fderiv ℝ A x w) (cross y z)

lemma expand {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : V →L[ℝ] E) (w : V) :
    L w = w 0 • L (e 0) + w 1 • L (e 1) + w 2 • L (e 2) := by
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp [e]

lemma three (A : V → V) (x y z w : V) :
    dTwo A x y z w = div A x * dot y (cross z w) := by
  unfold dTwo
  rw [expand _ y,expand _ z,expand _ w]
  simp [dot,cross,div,Fin.sum_univ_succ]
  ring

variable {U : Set V} {F : V → V} {x : V}

def integrand (F : V → V) (B : V →L[ℝ] V) (k : ℕ) (x : V) (t : ℝ) :=
  t^k * dot (F (t • x)) (B x)
def K (F : V → V) (B : V →L[ℝ] V) (k : ℕ) (x : V) :=
  ∫ t in J, integrand F B k x t

lemma smoothIntegrand (hs : ∀ y ∈ U, ∀ t ∈ J, t • y ∈ U)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ F y) (B : V →L[ℝ] V) (k : ℕ) :
    ContDiffOn ℝ 1 (integrand F B k).uncurry (U ×ˢ J) := by
    intro p hp
    have Hf : ContDiffAt ℝ 1 (fun z : V × ℝ => F (z.2 • z.1)) p :=
      ((hf _ (hs _ hp.1 _ hp.2)).comp p (f := fun z : V × ℝ => z.2 • z.1)
        (by fun_prop)).of_le (by simp)
    have D := contDiffAt_pi.mp Hf
    apply ContDiffAt.contDiffWithinAt
    unfold Function.uncurry integrand dot
    have G := contDiffAt_pi.mp (show ContDiffAt ℝ 1 (fun z : V × ℝ => B z.1) p by fun_prop)
    exact (contDiffAt_snd.pow k).mul ((((D 0).mul (G 0)).add ((D 1).mul (G 1))).add
      ((D 2).mul (G 2)))

lemma parameter {g : V → ℝ → ℝ} (ho : IsOpen U) (hx : x ∈ U)
    (H : ContDiffOn ℝ 1 g.uncurry (U ×ˢ J)) :
    HasFDerivAt (fun y => ∫ t in J, g y t) (∫ t in J, fderiv ℝ (fun y => g y t) x) x ∧
    IntegrableOn (fun t => fderiv ℝ (fun y => g y t) x) J := by
  have I := hasFDerivAt_integral_of_contDiffOn (f := g)
    (ho.mem_nhds hx) isCompact_Icc (measure_Icc_lt_top (μ := volume) (a := (0:ℝ)) (b := 1)).ne
      (Subset.refl J) H
  have hi := ((H.fderiv_left ho (n := 0)).continuousOn)
  have hc : ContinuousOn (fun t => fderiv ℝ (fun y => g y t) x) J :=
    hi.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx,ht⟩)

  exact ⟨I,hc.integrableOn_compact isCompact_Icc⟩

lemma radial (ho : IsOpen U) (hs : ∀ y ∈ U, ∀ t ∈ J, t • y ∈ U)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ F y) (hx : x ∈ U)
    (B : V →L[ℝ] V) (k : ℕ) (w : V) :
    fderiv ℝ (K F B k) x w = (∫ t in J, fderiv ℝ (fun y => integrand F B k y t) x w) ∧
    ∀ t ∈ J, fderiv ℝ (fun y => integrand F B k y t) x w = t^k *
      (dot (fderiv ℝ F (t • x) (t • w)) (B x) + dot (F (t • x)) (B w)) := by
  obtain ⟨I,hc⟩ := parameter (g := integrand F B k) ho hx (smoothIntegrand hs hf B k)
  constructor
  · unfold K
    rw [I.fderiv, ContinuousLinearMap.integral_apply hc w]
  intro t ht
  have h := (hf _ (hs _ hx t ht)).differentiableAt (by simp)
  have a : HasFDerivAt (fun y : V => t • y) (t • ContinuousLinearMap.id ℝ V) x := (t • ContinuousLinearMap.id ℝ V).hasFDerivAt
  have d := h.comp x a.differentiableAt
  have D := dotD d B.differentiableAt w
  rw [fderiv_comp x h a.differentiableAt, a.fderiv, B.hasFDerivAt.fderiv] at D
  have hd : DifferentiableAt ℝ (fun y => dot (F (t • y)) (B y)) x := by
    have hh : DifferentiableAt ℝ (fun y => F (t • y)) x := d
    have D := differentiableAt_pi.mp hh
    have G := differentiableAt_pi.mp (B.differentiableAt (x := x))
    exact (((D 0).mul (G 0)).add ((D 1).mul (G 1))).add ((D 2).mul (G 2))
  dsimp only [integrand]
  rw [(hd.hasFDerivAt.const_mul (t^k)).fderiv]
  simpa using! congrArg (fun z => t^k*z) D

lemma ray (h : ∀ t ∈ J, ContDiffAt ℝ ∞ F (t • x)) (i : Fin 3) (k : ℕ) :
    (∫ t in J, ((k+1:ℕ) : ℝ) * t^k * F (t • x) i +
      t^(k+1) * fderiv ℝ F (t • x) x i) = F x i := by
  have H (t : ℝ) (ht : t ∈ J) := (coord ((h t ht).differentiableAt (by simp)) i).comp_hasDerivAt t
    (show HasDerivAt (fun r : ℝ => r • x) x t by simpa using (hasDerivAt_id' t).smul_const x)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have endpts : F x i = (1:ℝ)^(k+1)*F ((1:ℝ) • x) i - (0:ℝ)^(k+1)*F ((0:ℝ) • x) i := by simp
  rw [endpts]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => t^(k+1)*F (t • x) i)
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    simpa [Function.comp_def] using! (((hasDerivAt_id' t).pow (k+1)).mul (H t ht))
  · apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    have hc : ContinuousAt (fun r : ℝ => r • x) t := by fun_prop
    have a := (continuousAt_pi.mp ((h t ht).continuousAt.comp (f := fun r : ℝ => r • x) hc)) i
    have b := continuousAt_pi.mp ((((h t ht).fderiv_right (m := 1) (by simp)).continuousAt.comp (f := fun r : ℝ => r • x)
      hc).clm_apply (continuousAt_const (y := x))) i
    exact (((continuousAt_const.mul (continuousAt_id.pow k)).mul a).add
      ((continuousAt_id.pow (k+1)).mul b)).continuousWithinAt

def turn (i : Fin 3) : V →L[ℝ] V := LinearMap.toContinuousLinearMap
  { toFun := fun y => cross y (e i)
    map_add' := by intros; ext j; fin_cases j <;> simp [cross] <;> ring
    map_smul' := by intros; ext j; fin_cases j <;> simp [cross] <;> ring }

def potential (F : V → V) (x : V) : V := fun i => K F (turn i) 1 x

lemma triple (a b : V) (i : Fin 3) : dot a (turn i b) = cross a b i := by
  change dot a (cross b (e i)) = _
  fin_cases i <;> simp [dot,cross,e] <;> ring

lemma scalar (ho : IsOpen U) (hs : ∀ y ∈ U, ∀ t ∈ J, t • y ∈ U)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ F y) (hx : x ∈ U)
    (h : ∀ y ∈ U, curl F y = 0) : grad (K F (.id ℝ V) 0) x = F x := by
  ext i
  have H := radial ho hs hf hx (.id ℝ V) 0 (e i)
  unfold grad
  rw [H.1, ← ray (fun t ht => hf _ (hs _ hx t ht)) i 0]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have E := exterior F (t • x) (e i) x
  rw [h _ (hs _ hx t ht)] at E
  dsimp only
  rw [H.2 t ht]
  simp [dot,e] at E ⊢
  fin_cases i <;> simp at E ⊢ <;> linear_combination t * E

lemma cyclic (A : V → V) (i : Fin 3) :
    curl A x i = fderiv ℝ A x (e (i+1)) (i+2) - fderiv ℝ A x (e (i+2)) (i+1) := by
  fin_cases i <;> rfl

lemma vector (ho : IsOpen U) (hs : ∀ y ∈ U, ∀ t ∈ J, t • y ∈ U)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ F y) (hx : x ∈ U)
    (h : ∀ y ∈ U, div F y = 0) : curl (potential F) x = F x := by
  have P (i : Fin 3) := parameter (g := integrand F (turn i) 1) ho hx (smoothIntegrand hs hf _ _)
  have D : DifferentiableAt ℝ (potential F) x :=
    differentiableAt_pi.mpr fun i => (P i).1.differentiableAt
  have R (i j : Fin 3) := radial ho hs hf hx (turn i) 1 (e j)
  have L (i j : Fin 3) : fderiv ℝ (potential F) x (e j) i = fderiv ℝ (K F (turn i) 1) x (e j) :=
    (DFunLike.congr_fun (coord D i).fderiv (e j)).symm
  have I (i j : Fin 3) : IntegrableOn
      (fun t => fderiv ℝ (fun y => integrand F (turn i) 1 y t) x (e j)) J :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).integrable_comp (P i).2
  ext i
  rw [cyclic,L,L,(R _ _).1,(R _ _).1, ← integral_sub (I _ _) (I _ _),
    ← ray (fun t ht => hf _ (hs _ hx t ht)) i 1]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [(R _ _).2 t ht,(R _ _).2 t ht]
  have E := three F (t • x) x (e (i+1)) (e (i+2))
  rw [h _ (hs _ hx t ht)] at E
  simp only [triple, map_smul]
  fin_cases i <;> norm_num [dTwo,dot,cross,e,Fin.add_def] at E ⊢ <;>
    linear_combination -t^2 * E

lemma dd0 {f : V → ℝ} (hf : ContDiffAt ℝ ∞ f x) : curl (grad f) x = 0 := by
  have H (i : Fin 3) := (hf.fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp) |>.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) x (𝕜 := ℝ))
  have D : DifferentiableAt ℝ (grad f) x := differentiableAt_pi.mpr fun i =>
    (H i).differentiableAt
  have L (i j : Fin 3) : fderiv ℝ (grad f) x (e j) i = fderiv ℝ (fderiv ℝ f) x (e j) (e i) := by
    have d := (DFunLike.congr_fun (coord D i).fderiv (e j)).symm
    refine d.trans ?_
    simpa using! DFunLike.congr_fun (H i).fderiv (e j)
  ext i
  rw [cyclic,L,L,hf.isSymmSndFDerivAt (by simp) (e (i+1)) (e (i+2)),sub_self]
  rfl

lemma dd1 (hf : ContDiffAt ℝ ∞ F x) : div (curl F) x = 0 := by
  have H (i : Fin 3) := (hf.fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp) |>.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) x (𝕜 := ℝ))
  have G (i j : Fin 3) := (ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x (H i)
  have C (i : Fin 3) := (G (i+1) (i+2)).sub (G (i+2) (i+1))
  have D : DifferentiableAt ℝ (curl F) x := by
    apply differentiableAt_pi.mpr
    intro i
    simp_rw [cyclic]
    exact (C i).differentiableAt
  let L := fderiv ℝ (fderiv ℝ F) x
  have d (i : Fin 3) : fderiv ℝ (curl F) x (e i) i =
      L (e i) (e (i+1)) (i+2) - L (e i) (e (i+2)) (i+1) := by
    refine (DFunLike.congr_fun (coord D i).fderiv (e i)).symm.trans ?_
    simp_rw [cyclic]
    simpa [L,Function.comp_def,Pi.sub_def] using! DFunLike.congr_fun (C i).fderiv (e i)
  have S (i j : Fin 3) : L (e i) (e j) = L (e j) (e i) :=
    hf.isSymmSndFDerivAt (by simp) _ _
  simp only [div, Fin.sum_univ_succ,d]
  change L (e 0) (e 1) 2 - L (e 0) (e 2) 1 +
    (L (e 1) (e 2) 0 - L (e 1) (e 0) 2 + (L (e 2) (e 0) 1 - L (e 2) (e 1) 0 + 0)) = 0
  rw [S 1 0,S 2 0,S 2 1]
  ring

/-- ana.forms.vector-fields.proof. Exterior derivatives in coordinates, and both
radial Poincaré operators on a star-shaped domain, integrated componentwise. -/
theorem vectorFields (ho : IsOpen U) (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ F y) (hx : x ∈ U) :
    (∀ f : V → ℝ, ContDiffAt ℝ ∞ f x →
      (∀ w, fderiv ℝ f x w = dot (grad f x) w) ∧ curl (grad f) x = 0) ∧
    (∀ y z, dOne F x y z = dot (curl F x) (cross y z)) ∧
    (∀ y z w, dTwo F x y z w = div F x * dot y (cross z w)) ∧ div (curl F) x = 0 ∧
    ((∀ y ∈ U, ∀ t ∈ J, t • y ∈ U) →
      ((∀ y ∈ U, curl F y = 0) → grad (K F (.id ℝ V) 0) x = F x) ∧
      (∀ i, potential F x i = ∫ t in J, t * cross (F (t • x)) x i) ∧
      ((∀ y ∈ U, div F y = 0) → curl (potential F) x = F x)) := by
  refine ⟨?_,exterior F x,three F x,dd1 (hf x hx),?_⟩
  · intro f h
    refine ⟨fun w => ?_,dd0 h⟩
    rw [expand _ w]
    simp [grad,dot,mul_comm]
  · intro hs
    refine ⟨scalar ho hs hf hx,?_,vector ho hs hf hx⟩
    intro i
    simp [potential,K,integrand,triple]

end Arche.Lessons.Forms.VectorFields
