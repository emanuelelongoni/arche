import Arche.Lessons.CharacteristicClasses.Cup
import Arche.Lessons.VectorBundles.Homotopy
import Arche.Lessons.Loops.Lifting

/-! Tools for top.bundles.line-classes.proof: the turning of a path in `ℂ ∖ 0`, coordinates of a
line bundle along a simplex, and the border of a triangle. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
local notation "I" => unitInterval
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Turning
open Function Arche.Lessons.Singular.Chains Arche.Lessons.VectorBundles.Shared
open Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.Loops.Lifting (e ce e0 e1 eadd esub integral constant smallSteps sectionE ell convexLift)
universe u v w

/-! ### The turning of a path in `ℂ ∖ 0` -/
/-- The direction `z / |z|`. -/
def dir (z : ℂ) (h : z ≠ 0) : Circle := ⟨(‖z‖ : ℂ)⁻¹ * z,by
  change _ ∈ Metric.sphere (0:ℂ) 1
  rw [mem_sphere_zero_iff_norm,norm_mul,norm_inv,Complex.norm_real,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
/-- `a` is an angle of `z`. -/
def Ang (z : ℂ) (a : ℝ) : Prop := z = (‖z‖ : ℂ) * (e a : ℂ)
lemma ang_dir {z : ℂ} (h : z ≠ 0) {a : ℝ} (g : e a = dir z h) : Ang z a := by
  have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [Ang,g]
  change z = _ * ((‖z‖ : ℂ)⁻¹ * z)
  rw [mul_inv_cancel_left₀ this]
lemma ang_mul {z w : ℂ} {a b : ℝ} (h : Ang z a) (g : Ang w b) : Ang (z*w) (a+b) := by
  unfold Ang at *
  rw [norm_mul,eadd,Circle.coe_mul]
  push_cast
  calc z * w = (‖z‖ * e a) * (‖w‖ * e b) := by rw [← h,← g]
    _ = _ := by ring
lemma ang_unique {z : ℂ} (h : z ≠ 0) {a b : ℝ} (ha : Ang z a) (hb : Ang z b) : e (a - b) = 1 := by
  have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [esub,div_eq_one]
  exact Subtype.ext (mul_left_cancel₀ this (ha.symm.trans hb))
lemma ang_exists {z : ℂ} (h : z ≠ 0) : ∃ a, Ang z a := ⟨_,ang_dir h (sectionE _)⟩

/-- `x` is the change of a continuous angle, in full turns, along the path `γ` in `ℂ ∖ 0`. If `γ`
is closed, this is the winding number of `γ` around `0`. -/
def Turn (γ : I → ℂ) (x : ℝ) : Prop :=
  ∃ a : I → ℝ, Continuous a ∧ (∀ s, Ang (γ s) (a s)) ∧ a 1 - a 0 = x

lemma turn_exists {γ : I → ℂ} (hc : Continuous γ) (h : ∀ s, γ s ≠ 0) : ∃ x, Turn γ x := by
  let f : C(I,Circle) := ⟨fun s => dir (γ s) (h s),Continuous.subtype_mk
    ((Continuous.inv₀ (by fun_prop) fun s => by exact_mod_cast norm_ne_zero_iff.mpr (h s)).mul hc) _⟩
  obtain ⟨g,⟨_,hg⟩,_⟩ := smallSteps f _ (sectionE (f 0))
  exact ⟨_,g,g.continuous,fun s => ang_dir (h s) (hg s),rfl⟩
lemma turn_unique {γ : I → ℂ} (h : ∀ s, γ s ≠ 0) {x y : ℝ} (hx : Turn γ x) (hy : Turn γ y) : x = y := by
  obtain ⟨a,ha,ha',rfl⟩ := hx
  obtain ⟨b,hb,hb',rfl⟩ := hy
  have := constant (ha.sub hb) (fun s => ang_unique (h s) (ha' s) (hb' s)) 1 0
  simp only [Pi.sub_apply] at this
  linarith
lemma turn_mul {γ γ' : I → ℂ} {x y : ℝ} (hx : Turn γ x) (hy : Turn γ' y) :
    Turn (fun s => γ s * γ' s) (x + y) := by
  obtain ⟨a,ha,ha',rfl⟩ := hx
  obtain ⟨b,hb,hb',rfl⟩ := hy
  exact ⟨_,ha.add hb,fun s => ang_mul (ha' s) (hb' s),by simp only [Pi.add_apply]; ring⟩
/-- The change of the angle of `γ' = c γ`. -/
lemma turn_ends {γ : I → ℂ} (h : ∀ s, γ s ≠ 0) {x a b : ℝ} (hx : Turn γ x) (ha : Ang (γ 0) a)
    (hb : Ang (γ 1) b) : ∃ n : ℤ, x - b + a = n := by
  obtain ⟨c,hc,hc',rfl⟩ := hx
  obtain ⟨n,hn⟩ := integral.mp (ang_unique (h 1) (hc' 1) hb)
  obtain ⟨m,hm⟩ := integral.mp (ang_unique (h 0) (hc' 0) ha)
  exact ⟨n - m,by push_cast; linarith⟩
/-- If the function extends to a compact convex set, a closed path does not turn. -/
lemma turn_convex {k : ℕ} [Nonempty (Δ k)] {G : Δ k → ℂ} (hG : Continuous G) (h : ∀ z, G z ≠ 0) :
    ∃ A : Δ k → ℝ, Continuous A ∧ ∀ z, Ang (G z) (A z) := by
  let f : C(Δ k,Circle) := ⟨fun s => dir (G s) (h s),Continuous.subtype_mk
    ((Continuous.inv₀ (by fun_prop) fun s => by exact_mod_cast norm_ne_zero_iff.mpr (h s)).mul hG) _⟩
  let p : Δ k := Classical.arbitrary _
  obtain ⟨g,⟨_,hg⟩,_⟩ := convexLift (isCompact_iff_compactSpace.mpr inferInstance) (convex_splx k) f p _
    (sectionE (f p))
  exact ⟨g,g.continuous,fun s => ang_dir (h s) (hg s)⟩

section paths
variable {X : Type*} [TopologicalSpace X] {x y z : X} {B : X → ℂ}
lemma turn_trans {p : Path x y} {q : Path y z} {a b : ℝ} (hb : B y ≠ 0) (hp : Turn (B ∘ p) a)
    (hq : Turn (B ∘ q) b) : Turn (B ∘ p.trans q) (a + b) := by
  obtain ⟨f,hf,hf',rfl⟩ := hp
  obtain ⟨g,hg,hg',rfl⟩ := hq
  have h₁ := hf' 1; have h₂ := hg' 0
  simp only [comp_apply,p.target,q.source] at h₁ h₂
  have k := ang_unique hb h₁ h₂
  let P : Path (f 0) (f 1) := ⟨⟨f,hf⟩,rfl,rfl⟩
  let Q : Path (f 1) (f 1 - g 0 + g 1) := ⟨⟨fun s => f 1 - g 0 + g s,by fun_prop⟩,by simp,rfl⟩
  refine ⟨P.trans Q,(P.trans Q).continuous,fun s => ?_,by rw [Path.target,Path.source]; ring⟩
  simp only [comp_apply,Path.trans_apply]
  split_ifs with h
  · exact hf' _
  · change Ang _ (f 1 - g 0 + g _)
    have := hg' ⟨2 * (s:ℝ) - 1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le,s.2.2⟩⟩
    unfold Ang at *
    rw [eadd,k,one_mul]
    exact this
lemma turn_symm {p : Path x y} {a : ℝ} (hp : Turn (B ∘ p) a) : Turn (B ∘ p.symm) (-a) := by
  obtain ⟨f,hf,hf',rfl⟩ := hp
  exact ⟨fun s => f (unitInterval.symm s),hf.comp unitInterval.continuous_symm,
    fun s => hf' (unitInterval.symm s),by simp⟩
end paths

/-! ### Edges and the border of a triangle -/
/-- The point `(1-t,t)` of `Δ^1`. -/
def ed : C(I,Δ 2) := ⟨fun t => ⟨![1-t,t],fun i => by fin_cases i <;> simp [t.2.1,t.2.2],by simp⟩,by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · change Continuous fun t : I => 1 - (t:ℝ); fun_prop
  · change Continuous fun t : I => (t:ℝ); fun_prop⟩
lemma ed0 : ed 0 = corner 0 := by ext i; fin_cases i <;> simp [ed,corner]
lemma ed1 : ed 1 = corner 1 := by ext i; fin_cases i <;> simp [ed,corner]
lemma ed_surj (t : Δ 2) : ∃ s, ed s = t := by
  have h := t.2.2
  rw [Fin.sum_univ_two] at h
  refine ⟨⟨t.1 1,t.2.1 1,le_one t 1⟩,Subtype.ext (funext fun i => ?_)⟩
  fin_cases i
  · change 1 - t.1 1 = t.1 0; linarith
  · rfl
/-- The edge from `e_i` to `e_j`. -/
def edge (i j : Fin 3) : Path (corner i : Δ 3) (corner j) where
  toContinuousMap := (Cup.vert ![i,j]).comp ed
  source' := by
    change Cup.vert ![i,j] (ed 0) = _
    rw [ed0]; exact aff_corner _ _ _
  target' := by
    change Cup.vert ![i,j] (ed 1) = _
    rw [ed1]; exact aff_corner _ _ _
/-- The closed path `e_0 → e_1 → e_2 → e_0`. -/
def bord : Path (corner 0 : Δ 3) (corner 0) := ((edge 0 1).trans (edge 1 2)).trans (edge 0 2).symm
/-- The border of the triangle. -/
def border : Set (Δ 3) := {z | ∃ i, z.1 i = 0}
lemma face_edge (s : I) : face 0 (ed s) = edge 1 2 s ∧ face 1 (ed s) = edge 0 2 s ∧
    face 2 (ed s) = edge 0 1 s := by
  refine ⟨?_,?_,?_⟩ <;> exact congrArg (fun a => Cup.vert a (ed s)) (by funext j; fin_cases j <;> rfl)

lemma face_corner {k : ℕ} (i : Fin (k+1)) (j : Fin k) : face i (corner j) = corner (i.succAbove j) :=
  aff_corner _ _ _
lemma face_apply {k : ℕ} (i : Fin (k+1)) (t : Δ k) (j : Fin (k+1)) :
    (face i t).1 j = ∑ m, t.1 m * (Pi.single (i.succAbove m) (1:ℝ) : Fin (k+1) → ℝ) j := by
  simp [face,aff,corner]
lemma face_self {k : ℕ} (i : Fin (k+1)) (t : Δ k) : (face i t).1 i = 0 := by
  rw [face_apply]
  exact Finset.sum_eq_zero fun m _ => by rw [Pi.single_eq_of_ne (Fin.succAbove_ne i m).symm,mul_zero]
lemma face_other {k : ℕ} (i : Fin (k+1)) (t : Δ k) (m : Fin k) :
    (face i t).1 (i.succAbove m) = t.1 m := by
  rw [face_apply,Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne (fun h => hb (Fin.succAbove_right_injective h).symm),mul_zero]
  · simp
lemma face_inj {k : ℕ} (i : Fin (k+1)) : Injective (face i) := fun s t h =>
  Subtype.ext (funext fun m => by rw [← face_other i s m,← face_other i t m,h])
lemma face_border (i : Fin 3) (t : Δ 2) : face i t ∈ border := ⟨i,face_self i t⟩
lemma border_face {z : Δ 3} (h : z ∈ border) : ∃ i t, face i t = z := by
  obtain ⟨i,hi⟩ := h
  have h := z.2.2
  rw [Fin.sum_univ_succAbove _ i,hi,zero_add] at h
  refine ⟨i,⟨fun m => z.1 (i.succAbove m),fun m => z.2.1 _,h⟩,Subtype.ext (funext fun j => ?_)⟩
  refine Fin.succAboveCases i ?_ (fun m => ?_) j
  · rw [face_self,hi]
  · rw [face_other]
/-- Two edges meet in corners only. -/
lemma face_meet {i j : Fin 3} (hij : i ≠ j) {t t' : Δ 2} (h : face i t = face j t') :
    ∃ a, t = corner a := by
  obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  have h₀ : t.1 m = 0 := by rw [← face_other i t m,h,face_self]
  have h := t.2.2
  rw [Fin.sum_univ_two] at h
  fin_cases m
  · refine ⟨1,Subtype.ext (funext fun a => ?_)⟩
    have h₀ : t.1 0 = 0 := h₀
    fin_cases a
    · simpa [corner] using h₀
    · simp [corner]; linarith
  · refine ⟨0,Subtype.ext (funext fun a => ?_)⟩
    have h₀ : t.1 1 = 0 := h₀
    fin_cases a
    · simp [corner]; linarith
    · simpa [corner] using h₀

/-! ### Coordinates of a line bundle along a map -/
section chart
variable {K : Type*} [RCLike K] {Y : Type u} [TopologicalSpace Y] (L : VBundle.{u,v} K Y)

/-- `s` is a section of `g^*L` without zeros. -/
def IsSec {Z : Type} [TopologicalSpace Z] (g : C(Z,Y)) (s : ∀ z, L.Fib (g z)) : Prop :=
  Continuous (fun z => (⟨z,s z⟩ : (L.pull g).Total)) ∧ ∀ z, s z ≠ 0
variable {L}
lemma isSec_iff {Z : Type} [TopologicalSpace Z] {g : C(Z,Y)} {s : ∀ z, L.Fib (g z)} :
    IsSec L g s ↔ Continuous (fun z => (⟨g z,s z⟩ : L.Total)) ∧ ∀ z, s z ≠ 0 := by
  rw [IsSec,pull_continuous_iff]
  exact and_congr_left fun _ => and_iff_right continuous_id

variable (L) in
/-- Coordinates on `g^*L`. -/
structure Chart {Z : Type} [TopologicalSpace Z] (g : C(Z,Y)) where
  lin : ∀ z, L.Fib (g z) ≃ₗ[K] K
  cont : ∀ {W : Type} [TopologicalSpace W] (h : C(W,Z)) (s : ∀ w, L.Fib (g (h w))),
    Continuous (fun w => (⟨g (h w),s w⟩ : L.Total)) → Continuous fun w => lin (h w) (s w)
  inv : ∀ {W : Type} [TopologicalSpace W] (h : C(W,Z)) (f : W → K),
    Continuous f → Continuous fun w => (⟨g (h w),(lin (h w)).symm (f w)⟩ : L.Total)

variable {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {g : C(Z,Y)}
/-- The coordinates along `g ∘ f`. -/
def Chart.comp (c : Chart L g) (f : C(Z',Z)) : Chart L (g.comp f) where
  lin z := c.lin (f z)
  cont h s hs := c.cont (f.comp h) s hs
  inv h s hs := c.inv (f.comp h) s hs

/-- A line bundle that is trivial along `g` has coordinates. -/
lemma chart_of_trivial (hL : L.HasRank 1) (z₀ : Z) (h : (L.pull g).IsTrivial) : Nonempty (Chart L g) := by
  obtain ⟨k,⟨f⟩⟩ := h
  obtain rfl : k = 1 := (Module.finrank_fin_fun K).symm.trans
    ((f.lin z₀).finrank_eq.symm.trans (hL (g z₀)))
  exact ⟨{
    lin := fun z => (f.lin z).trans (LinearEquiv.funUnique (Fin 1) K K)
    cont := fun {W} _ h s hs => by
      have := f.cont.comp (pull_continuous_iff.2 ⟨h.continuous,hs⟩ :
        Continuous fun w => (⟨h w,s w⟩ : (L.pull g).Total))
      exact (continuous_apply 0).comp (trivial_continuous_iff.1 this).2
    inv := fun {W} _ h a ha => by
      have : Continuous fun w : W => (⟨h w,fun _ => a w⟩ : (trivial K Z 1).Total) :=
        trivial_continuous_iff.2 ⟨h.continuous,continuous_pi fun _ => ha⟩
      exact (pull_continuous_iff.1 (f.cont_symm.comp this)).2 }⟩

/-- Over a simplex every line bundle is trivial, by top.bundles.homotopy (c). -/
lemma chart_simplex (hL : L.HasRank 1) {k : ℕ} (σ : C(Δ (k+1),Y)) : Nonempty (Chart L σ) :=
  chart_of_trivial hL (corner 0) (Arche.Lessons.VectorBundles.Homotopy.isTrivial_of_contraction
    (Arche.Lessons.Singular.Homotopy.convex_contract (convex_splx (k+1)) (corner 0)) _)

/-- A function without zeros gives a section without zeros. -/
lemma Chart.smul (c : Chart L g) {f : Z → K} (hf : Continuous f) (h : ∀ z, f z ≠ 0) :
    IsSec L g fun z => (c.lin z).symm (f z) :=
  isSec_iff.mpr ⟨c.inv (.id Z) f hf,fun z k => h z ((LinearEquiv.map_eq_zero_iff _).mp k)⟩
lemma Chart.isSec (c : Chart L g) : IsSec L g fun z => (c.lin z).symm 1 :=
  c.smul continuous_const fun _ => one_ne_zero
/-- In coordinates a section without zeros is a continuous function without zeros. -/
lemma Chart.fn (c : Chart L g) (f : C(Z',Z)) {s : ∀ z, L.Fib (g (f z))} (h : IsSec L (g.comp f) s) :
    Continuous (fun z => c.lin (f z) (s z)) ∧ ∀ z, c.lin (f z) (s z) ≠ 0 :=
  ⟨c.cont f s (isSec_iff.mp h).1,fun z g => (isSec_iff.mp h).2 z ((LinearEquiv.map_eq_zero_iff _).mp g)⟩
end chart
end Arche.Lessons.CharacteristicClasses.Turning
