import Mathlib

noncomputable section

open scoped ContDiff

namespace Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable1.Torus

abbrev E := ℝ × ℝ
abbrev Dual := E →L[ℝ] ℝ
abbrev Form := E → Dual

def e₁ : E := (1,0)
def e₂ : E := (0,1)

/-- Functions and form coefficients on the torus are represented by smooth
lifts invariant under the generators of the deck transformations. -/
def Invariant {A : Type} (f : E → A) :=
  Function.Periodic f e₁ ∧ Function.Periodic f e₂

lemma lattice {A : Type} {f : E → A} (h : Invariant f) (i j : ℤ) (z : E) :
    f (z + ((i:ℝ),(j:ℝ))) = f z := by
  have e : i • e₁ + j • e₂ = ((i:ℝ),(j:ℝ)) := by
    ext <;> simp [e₁,e₂,zsmul_eq_mul]
  rw [← e]
  exact ((h.1.zsmul i).add_period (h.2.zsmul j)) z

def Closed (W : Form) :=
  ContDiff ℝ ∞ W ∧ Invariant W ∧
    ∀ z x y : E, fderiv ℝ W z x y = fderiv ℝ W z y x

def Exact (W : Form) :=
  ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ Invariant f ∧ ∀ z, HasFDerivAt f (W z) z

def dx : Form := fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ
def dy : Form := fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ

def linear (a b : ℝ) : Dual := a • dx 0 + b • dy 0

/-- The lift of a straight loop based at zero with integer velocity v. -/
def period (W : Form) (v : E) := ∫ t : ℝ in 0..1, W (t • v) v

lemma ft {W : Form} {F : E → ℝ} (hc : Continuous W)
    (h : ∀ z, HasFDerivAt F (W z) z) (v : E) :
    period W v = F v - F 0 := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => F (s • v)) (W (t • v) v) t := by
    simpa [Function.comp_def] using! (h (t • v)).comp_hasDerivAt t ((hasDerivAt_id' t).smul_const v)
  have c : Continuous (fun t : ℝ => W (t • v) v) := (hc.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  simpa [period] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d t) (c.intervalIntegrable 0 1)

lemma jump {W : Form} {F : E → ℝ} (hc : Continuous W) (h : ∀ z, HasFDerivAt F (W z) z)
    {v : E} (hp : Function.Periodic W v) (z : E) : F (z+v) - F z = period W v := by
  have d (x : E) : HasFDerivAt (fun y => F (y+v) - F y) (0 : Dual) x := by
    have e := ((h (x+v)).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const v)).sub (h x)
    simpa [Function.comp_def,hp x] using! e
  rw [ft hc h]
  simpa using is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun y => F (y+v) - F y)
    (fun x => (d x).differentiableAt) (fun x => (d x).fderiv) z 0

lemma exists_decomp {W : Form} (h : Closed W) :
    Exact (fun z => W z - linear (period W e₁) (period W e₂)) := by
  obtain ⟨F,hF⟩ := (convex_univ (𝕜 := ℝ) (E := E)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (h.1.differentiable (by simp)).differentiableOn (fun z _ => h.2.2 z)
  have d (z : E) := hF z (Set.mem_univ z)
  have sm : ContDiff ℝ ∞ F := by
    have e : fderiv ℝ F = W := funext fun z => (d z).fderiv
    exact contDiff_infty_iff_fderiv.mpr ⟨fun z => (d z).differentiableAt, e.symm ▸ h.1⟩
  let L := linear (period W e₁) (period W e₂)
  refine ⟨fun z => F z - L z, sm.sub L.contDiff, ⟨?_,?_⟩,fun z => (d z).sub L.hasFDerivAt⟩
  · intro z
    have e : L e₁ = period W e₁ := by simp [L,linear,dx,dy,e₁]
    dsimp only
    rw [map_add,e,← jump h.1.continuous d h.2.1.1 z]
    ring
  · intro z
    have e : L e₂ = period W e₂ := by simp [L,linear,dx,dy,e₂]
    dsimp only
    rw [map_add,e,← jump h.1.continuous d h.2.1.2 z]
    ring

lemma periods {W : Form} {a b : ℝ} (hc : Continuous W)
    (he : Exact (fun z => W z - linear a b)) :
    a = period W e₁ ∧ b = period W e₂ := by
  obtain ⟨f,_,hp,hd⟩ := he
  have d (z : E) : HasFDerivAt (fun x => f x + linear a b x) (W z) z := by
    simpa using! (hd z).add (linear a b).hasFDerivAt
  have h₁ : f e₁ = f 0 := by simpa using hp.1 0
  have h₂ : f e₂ = f 0 := by simpa using hp.2 0
  rw [ft hc d,ft hc d,h₁,h₂]
  simp [linear,dx,dy,e₁,e₂]

lemma basic : Closed dx ∧ period dx e₁ = 1 ∧ ¬ Exact dx := by
  have h : Closed dx := by
    refine ⟨contDiff_const, ⟨fun _ => rfl, fun _ => rfl⟩,?_⟩
    intro z x y
    unfold dx
    rw [fderiv_const_apply]
    rfl
  have hp : period dx e₁ = 1 := by simp [period,dx,e₁]
  refine ⟨h,hp,?_⟩
  rintro ⟨f,_,hf,d⟩
  have e : f e₁ = f 0 := by simpa using hf.1 0
  rw [ft h.1.continuous d,e] at hp
  norm_num at hp

theorem certificate :
    (∀ {A : Type} {f : E → A}, Invariant f → ∀ i j : ℤ, ∀ z : E,
      f (z + ((i:ℝ),(j:ℝ))) = f z) ∧
    (Closed dx ∧ period dx e₁ = 1 ∧ ¬ Exact dx) ∧
    ∀ W : Form, Closed W → ∀ a b : ℝ,
      Exact (fun z => W z - linear a b) ↔ a = period W e₁ ∧ b = period W e₂ := by
  refine ⟨fun h => lattice h, basic, fun W h a b => ⟨periods h.1.continuous,?_⟩⟩
  rintro ⟨rfl,rfl⟩
  exact exists_decomp h

end Arche.Lessons.Astra.ClaimsDevAnaFormsWindingTongsAroundACable1.Torus
