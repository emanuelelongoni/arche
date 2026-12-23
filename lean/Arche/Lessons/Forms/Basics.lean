import Mathlib

noncomputable section
namespace Arche.Lessons.Forms.Basics
open Module LinearMap
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (b : LinearMap.BilinForm K V)

def perp (U : Submodule K V) : Submodule K V where
  carrier := {x | ∀ y ∈ U, b x y = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy z hz; simp [hx z hz, hy z hz]
  smul_mem' := by intro c x hx z hz; simp [hx z hz]

def regular (U : Submodule K V) := ∀ x ∈ U, (∀ y ∈ U, b x y = 0) → x = 0

/-- lin.forms.orthogonal-split.proof, using the left complement throughout. -/
theorem splitSpace (U : Submodule K V) [FiniteDimensional K U] (h : regular b U) :
    IsCompl U (perp b U) ∧ (regular b ⊤ → regular b (perp b U)) := by
  have dis : Disjoint U (perp b U) := Submodule.disjoint_def.mpr h
  have inj : Function.Injective (b.restrict U) := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro x hx
    exact Subtype.ext (h x x.property fun y hy => DFunLike.congr_fun hx ⟨y,hy⟩)
  have onto := (injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := U)).symm).mp inj
  have fill : U ⊔ perp b U = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨u,hu⟩ := onto ((b x).domRestrict U)
    refine Submodule.mem_sup.mpr ⟨u,u.property,x-u,?_,by abel⟩
    intro y hy
    have e : b u y = b x y := DFunLike.congr_fun hu ⟨y,hy⟩
    simp [e]
  refine ⟨⟨dis,codisjoint_iff.mpr fill⟩, ?_⟩
  intro nd x hx hh
  apply nd x (by simp)
  intro y _
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show y ∈ U ⊔ perp b U by simp [fill])
  simp [hx u hu, hh v hv]

private lemma formula (two : (2 : K) ≠ 0) {E : Type*} [AddCommGroup E] [Module K E] (c : LinearMap.BilinForm K E)
      (sc : ∀ x y, c x y = c y x) (x y : E) :
      c x y = (c (x+y) (x+y) - c x x - c y y)/2 := by
    apply (eq_div_iff two).mpr
    simp only [map_add, LinearMap.add_apply, sc y x]
    ring

/-- lin.forms.polarisation.proof, including uniqueness and transport. -/
theorem polarFormula (two : (2 : K) ≠ 0) (s : ∀ x y, b x y = b y x)
    (q : V → K) (h : ∀ x, b x x = q x) :
    (∀ x y, b x y = (q (x+y) - q x - q y)/2) ∧
    (∀ c : LinearMap.BilinForm K V, (∀ x y, c x y = c y x) → (∀ x, c x x = q x) → c = b) ∧
    (∀ c : LinearMap.BilinForm K W, (∀ x y, c x y = c y x) →
      ∀ T : V ≃ₗ[K] W, (∀ x, c (T x) (T x) = q x) → ∀ x y, c (T x) (T y) = b x y) := by
  have f (x y : V) := formula two b s x y
  simp only [h] at f
  refine ⟨f, ?_, ?_⟩
  · intro c sc hc
    ext x y
    rw [formula two c sc, f, hc, hc, hc]
  · intro c sc T ht x y
    rw [formula two c sc, ← map_add, ht, ht, ht, f]

/-- lin.forms.false-characteristic-two.witness. -/
theorem binary : ¬ ∃ c : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2),
    (∀ x y, c x y = c y x) ∧ ∀ x, c x x = x.1 * x.2 := by
  rintro ⟨c,s,h⟩
  let e : ZMod 2 × ZMod 2 := (1,0)
  let f : ZMod 2 × ZMod 2 := (0,1)
  have a : c e e = 0 := by simp [h,e]
  have d : c f f = 0 := by simp [h,f]
  have cancel : ∀ t : ZMod 2, t+t = 0 := by decide
  have allZero (v : ZMod 2 × ZMod 2) : c v v = 0 := by
    have expand : v = v.1 • e + v.2 • f := by ext <;> simp [e,f]
    conv_lhs => rw [expand]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      a,d,s f e,mul_zero,zero_add,add_zero]
    rw [mul_left_comm v.2 v.1,cancel]
  have z := allZero (1,1)
  rw [h] at z
  simp at z

/-- lin.forms.false-characteristic-two.witness, the mixed coefficient outside characteristic two. -/
theorem halfMixed (two : (2 : K) ≠ 0) (a c d x y : K) :
    a*x*x + (c/2)*(x*y+y*x) + d*y*y = a*x^2+c*x*y+d*y^2 := by
  field_simp
  ring

/-- x.lin.forms.isotropic.solution. -/
theorem isotropic (two : (2 : K) ≠ 0) (s : ∀ x y, b x y = b y x)
    (nd : regular b ⊤) (v : V) (hv : v ≠ 0) (z : b v v = 0) (c : K) :
    ∃ w, b v w = 1 ∧ let x := w + ((c - b w w)/2) • v; b x x = c := by
  obtain ⟨u,hu⟩ : ∃ u, b v u ≠ 0 := by
    by_contra! h
    exact hv (nd v (by simp) fun y _ => h y)
  let w := (b v u)⁻¹ • u
  have hw : b v w = 1 := by simp [w,hu]
  refine ⟨w,hw,?_⟩
  dsimp only
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,s w v,hw,z]
  field_simp
  ring

/-- lin.forms.eg-completing-the-square. -/
theorem squares :
    (∀ x y : ℝ, (x+y)/2 + (x-y)/2 = x ∧ (x+y)/2 - (x-y)/2 = y) ∧
    (∀ u v z : ℝ, (u+v+(u-v))/2 = u ∧ (u+v-(u-v))/2 = v ∧
      (u+v)*(u-v)+(u-v)*z+z*(u+v) = u^2-v^2+2*u*z ∧
      u^2-v^2+2*u*z = (u+z)^2-v^2-z^2) ∧
    ((1:ℝ)+1)/2 = 1 ∧ ((1:ℝ)-1)/2 = 0 ∧ ((1:ℝ)+1)/2+1 = 2 ∧
    (2:ℝ)^2-0^2-1^2 = 3 ∧ (1:ℝ)*1+1*1+1*1 = 3 := by
  refine ⟨?_,?_,by norm_num⟩ <;> intros <;> repeat' first | constructor | ring

