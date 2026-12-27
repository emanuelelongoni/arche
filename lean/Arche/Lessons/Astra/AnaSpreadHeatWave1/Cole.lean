import Mathlib

open Real Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Cole

abbrev P := ℝ × ℝ
abbrev Field := P → ℝ
def X : P := (1,0)
def T : P := (0,1)
def D (v : P) (f : Field) (p : P) := fderiv ℝ f p v

def heat (ε : ℝ) (φ : Field) (p : P) := D T φ p = ε * D X (D X φ) p
def viscous (ε : ℝ) (u : Field) (p : P) :=
  D T u p + u p * D X u p = ε * D X (D X u) p

def potential (ε : ℝ) (φ : Field) : Field := fun p => -2*ε * log (φ p)
def velocity (ε : ℝ) (φ : Field) : Field := fun p => -2*ε * D X φ p / φ p

variable {p : P} {f φ : Field} {U : Set P} {ε : ℝ}

private lemma d2 (v : P) (h : ContDiffAt ℝ 3 f p) : ContDiffAt ℝ 2 (D v f) p :=
  (h.fderiv_right (m := 2) (by decide)).clm_apply contDiffAt_const

private lemma commute (h : ContDiffAt ℝ 3 f p) :
    D X (D T f) p = D T (D X f) p := by
  have a := (h.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  unfold D
  rw [fderiv_clm_apply a (differentiableAt_const T),fderiv_clm_apply a (differentiableAt_const X)]
  simpa using (h.isSymmSndFDerivAt (by simp; decide)).eq X T

private lemma logD (v : P) (h : ContDiffAt ℝ 3 φ p) (hp : 0 < φ p) :
    D v (potential ε φ) p = -2*ε * D v φ p / φ p := by
  have d := (((h.differentiableAt (by decide)).hasFDerivAt.log hp.ne').const_mul (-2*ε))
  unfold D potential
  rw [d.fderiv]
  change -2*ε * ((φ p)⁻¹ * fderiv ℝ φ p v) = _
  ring

private lemma smooth (h : ContDiffAt ℝ 3 φ p) (hp : 0 < φ p) :
    ContDiffAt ℝ 3 (potential ε φ) p :=
  contDiffAt_const.mul (h.log hp.ne')

private lemma step (op : IsOpen U) (c : ContDiffOn ℝ 3 φ U) (pos : ∀ z ∈ U, 0 < φ z)
    (e : ∀ z ∈ U, heat ε φ z) (hp : p ∈ U) :
    D T (potential ε φ) p + (1/2) * (D X (potential ε φ) p)^2 =
      ε * D X (D X (potential ε φ)) p := by
  let ψ := potential ε φ
  have cp := c.contDiffAt (op.mem_nhds hp)
  have pp := pos p hp
  have l : ContDiffAt ℝ 3 ψ p := smooth cp pp
  -- Differentiate φ ψ_x = -2 ε φ_x to compute ψ_xx.
  have eq : φ * D X ψ =ᶠ[𝓝 p] fun z => -2*ε * D X φ z := by
    filter_upwards [op.mem_nhds hp] with z hz
    have hz' := pos z hz
    simp only [Pi.mul_apply,ψ,logD X (c.contDiffAt (op.mem_nhds hz)) hz']
    field_simp
  have d := ((cp.differentiableAt (by decide)).hasFDerivAt.mul
    ((d2 X l).differentiableAt (by decide)).hasFDerivAt).unique
      ((((d2 X cp).differentiableAt (by decide)).hasFDerivAt.const_mul (-2*ε)).congr_of_eventuallyEq eq)
  have atX := DFunLike.congr_fun d X
  change φ p * D X (D X ψ) p + D X ψ p * D X φ p = -2*ε * D X (D X φ) p at atX
  have s : D X ψ p = -2*ε * D X φ p / φ p := logD X cp pp
  rw [s] at atX
  have ee : D T φ p = ε * D X (D X φ) p := e p hp
  change D T (potential ε φ) p + 1/2 * (D X ψ p)^2 = ε * D X (D X ψ) p
  rw [logD T cp pp,ee,s]
  field_simp at atX ⊢
  linear_combination -ε * atX

private lemma transform (op : IsOpen U) (c : ContDiffOn ℝ 3 φ U) (pos : ∀ z ∈ U, 0 < φ z)
    (e : ∀ z ∈ U, heat ε φ z) (hp : p ∈ U) : viscous ε (velocity ε φ) p := by
  let ψ := potential ε φ
  have l : ContDiffAt ℝ 3 ψ p := smooth (c.contDiffAt (op.mem_nhds hp)) (pos p hp)
  have eq : D T ψ + (fun z => (1/2) * (D X ψ z)^2) =ᶠ[𝓝 p]
      fun z => ε * D X (D X ψ) z := by
    filter_upwards [op.mem_nhds hp] with z hz using step op c pos e hz
  have a := ((d2 T l).differentiableAt (by decide)).hasFDerivAt
  have b := ((d2 X l).differentiableAt (by decide)).hasFDerivAt
  have hxx : ContDiffAt ℝ 1 (D X (D X ψ)) p :=
    ((d2 X l).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  have d := (a.add ((b.pow 2).const_mul (1/2))).unique
    (((hxx.differentiableAt one_ne_zero).hasFDerivAt.const_mul ε).congr_of_eventuallyEq eq)
  have atX := DFunLike.congr_fun d X
  change D X (D T ψ) p + (1/2) * ((2 • (D X ψ p)^(2-1:ℕ)) * D X (D X ψ) p) = ε * D X (D X (D X ψ)) p at atX
  have v : velocity ε φ =ᶠ[𝓝 p] D X ψ := by
    filter_upwards [op.mem_nhds hp] with z hz
    exact (logD X (c.contDiffAt (op.mem_nhds hz)) (pos z hz)).symm
  have vx : D X (velocity ε φ) =ᶠ[𝓝 p] D X (D X ψ) :=
    (v.fderiv (𝕜 := ℝ)).mono fun _ h => DFunLike.congr_fun h X
  have vt : D T (velocity ε φ) p = D T (D X ψ) p := DFunLike.congr_fun v.fderiv_eq T
  have vxx : D X (D X (velocity ε φ)) p = D X (D X (D X ψ)) p :=
    DFunLike.congr_fun vx.fderiv_eq X
  rw [viscous,vt,vxx,v.self_of_nhds,vx.self_of_nhds,← commute l]
  norm_num at atX
  linarith

def bell (ε : ℝ) (q : P) := exp (-(q.1-q.2/2)/(2*ε))
def temp (ε : ℝ) (q : P) := bell ε q + 1
def wave (ε y : ℝ) := 1/(1+exp (y/(2*ε)))

private lemma exampleHeat (h : 0 < ε) (q : P) :
    heat ε (temp ε) q ∧ velocity ε (temp ε) q = wave ε (q.1-q.2/2) := by
  let l : P →L[ℝ] ℝ := (-1/(2*ε)) •
    (ContinuousLinearMap.fst ℝ ℝ ℝ - (1/2:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ed (p : P) : HasFDerivAt (bell ε) (bell ε p • l) p := by
    have eq : bell ε = fun z => exp (l z) := by
      funext z
      simp [bell,l]
      ring
    rw [eq]
    exact l.hasFDerivAt.exp
  have dt (p : P) : HasFDerivAt (temp ε) (bell ε p • l) p := (ed p).add_const 1
  have dx : D X (temp ε) = fun z => (-1/(2*ε))*bell ε z := by
    funext z
    rw [D,(dt z).fderiv]
    simp [X,l]
    ring
  constructor
  · rw [heat,dx,D,D,(dt q).fderiv,((ed q).const_mul (-1/(2*ε))).fderiv]
    simp [X,T,l]
    field_simp
    <;> ring
  · rw [velocity,dx]
    unfold temp wave bell
    dsimp only
    rw [show -(q.1-q.2/2)/(2*ε) = -((q.1-q.2/2)/(2*ε)) by ring,exp_neg]
    field_simp
    <;> ring

theorem certificate (h : 0 < ε) :
    (∀ U : Set P, IsOpen U → ∀ φ : Field, ContDiffOn ℝ 3 φ U → (∀ z ∈ U, 0 < φ z) →
      (∀ z ∈ U, heat ε φ z) → ∀ z ∈ U, viscous ε (velocity ε φ) z) ∧
    (∀ q : P, 0 < temp ε q ∧ heat ε (temp ε) q ∧
      velocity ε (temp ε) q = wave ε (q.1-q.2/2) ∧ viscous ε (velocity ε (temp ε)) q) ∧
    StrictAnti (wave ε) ∧ Tendsto (wave ε) atBot (𝓝 1) ∧ Tendsto (wave ε) atTop (𝓝 0) := by
  have pos (z : P) : 0 < temp ε z := by unfold temp bell; positivity
  have hp : 0 < 2*ε := by positivity
  refine ⟨fun _ op _ c p e _ hz => transform op c p e hz,?_,?_,?_,?_⟩
  · intro q
    exact ⟨pos q,(exampleHeat h q).1,(exampleHeat h q).2,transform isOpen_univ
      (by unfold temp bell; fun_prop) (fun z _ => pos z) (fun z _ => (exampleHeat h z).1)
      (mem_univ q)⟩
  · intro x y xy
    exact one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_right (exp_lt_exp.mpr (div_lt_div_of_pos_right xy hp)) 1)
  · have s : Tendsto (fun y : ℝ => exp (y/(2*ε))) atBot (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_div_const_atBot_of_pos hp).mpr tendsto_id)
    unfold wave
    simpa only [add_zero,div_one] using! (tendsto_const_nhds (x := (1:ℝ))).div (s.const_add 1) (by norm_num)
  · have s : Tendsto (fun y : ℝ => exp (y/(2*ε))) atTop atTop :=
      tendsto_exp_atTop.comp ((tendsto_div_const_atTop_of_pos hp).mpr tendsto_id)
    have s1 : Tendsto (fun y : ℝ => 1+exp (y/(2*ε))) atTop atTop :=
      tendsto_atTop_mono (fun y => by linarith) s
    unfold wave
    simpa only [one_div] using! (tendsto_inv_atTop_zero.comp s1)

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Cole
