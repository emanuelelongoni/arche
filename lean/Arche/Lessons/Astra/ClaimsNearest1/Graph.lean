import Mathlib
namespace Arche.Lessons.Astra.ClaimsNearest1.Graph
open scoped InnerProductSpace RealInnerProductSpace
open Finset
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (a b : E → V)

abbrev Flow (I : Type*) := EuclideanSpace ℝ I

def grad : (V → ℝ) →ₗ[ℝ] Flow E where
  toFun h := WithLp.toLp 2 fun e => h (a e) - h (b e)
  map_add' h g := by
    ext e
    change h (a e) + g (a e) - (h (b e) + g (b e)) = h (a e) - h (b e) + (g (a e) - g (b e))
    ring
  map_smul' c h := by
    ext e
    exact (mul_sub c (h (a e)) (h (b e))).symm

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp] lemma grad_apply (h : V → ℝ) (e : E) : grad a b h e = h (a e) - h (b e) := rfl

def total (f : Flow E) (v : V) := ∑ e with a e = v, f e

def div (f : Flow E) : V → ℝ := fun v => total a f v - total b f v

def energy (f : Flow E) := ∑ e, f e ^ 2

lemma energy_eq (f : Flow E) : energy f = ‖f‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, energy]

lemma gather (h : V → ℝ) (f : Flow E) :
    (∑ e, f e * h (a e)) = ∑ v, total a f v * h v := by
  rw [← sum_fiberwise univ a]
  refine sum_congr rfl fun v _ => ?_
  rw [total, sum_mul]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

lemma inner_grad (h : V → ℝ) (f : Flow E) :
    ⟪grad a b h, f⟫ = ∑ v, div a b f v * h v := by
  simp only [PiLp.inner_apply, Real.inner_apply, grad_apply, sum_sub_distrib, div, sub_mul]
  simp only [mul_comm _ (f _)]
  rw [gather a, gather b]

abbrev slopes := LinearMap.range (grad a b)

lemma balanced (f : Flow E) : f ∈ (slopes a b)ᗮ ↔ ∀ v, total a f v = total b f v := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hf v
    let h : V → ℝ := fun u => if u = v then 1 else 0
    have z := hf (grad a b h) ⟨h,rfl⟩
    simpa [inner_grad, h, div, sub_eq_zero] using z
  · rintro hf _ ⟨h,rfl⟩
    simp [inner_grad, div, hf]

theorem both (x : Flow E) :
    ∃! p : Flow E × Flow E, x = p.1 + p.2 ∧
      (∃ h : V → ℝ, ∀ e, p.1 e = h (b e) - h (a e)) ∧
      ∀ v, total a p.2 v = total b p.2 v := by
  let K := slopes b a
  let z := K.starProjection x
  have hz : z ∈ K := K.starProjection_apply_mem x
  have hw : x - z ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  refine ⟨(z,x-z), ⟨by simp, ?_, fun v => (balanced b a _ |>.mp hw v).symm⟩, ?_⟩
  · obtain ⟨h,hh⟩ := hz
    exact ⟨h, fun e => congrArg (fun u : Flow E => u e) hh.symm⟩
  · rintro ⟨y,w⟩ ⟨hs,⟨h,hh⟩,hw'⟩
    change x = y + w at hs
    have hy : y ∈ K := ⟨h, by ext e; exact (hh e).symm⟩
    have hxy : x - y = w := by rw [hs,add_sub_cancel_left]
    have hyz : z = y := Submodule.eq_starProjection_of_mem_orthogonal hy
      (by rw [hxy]; exact (balanced b a w).mpr fun v => (hw' v).symm)
    rw [hyz,hxy]

lemma pyth {x y : Flow E} (h : ⟪x,y⟫ = 0) :
    energy (x+y) = energy x + energy y := by
  simpa only [energy_eq, sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h

lemma closest (K : Submodule ℝ (Flow E)) (x y : Flow E) (hy : y ∈ K) :
    energy (x - K.starProjection x) ≤ energy (x - y) ∧
    (energy (x - y) ≤ energy (x - K.starProjection x) → y = K.starProjection x) := by
  let p := K.starProjection x
  have ho := (K.mem_orthogonal (x-p)).mp (K.sub_starProjection_mem_orthogonal x)
    (p-y) (K.sub_mem (K.starProjection_apply_mem x) hy)
  have h := pyth ho
  rw [show p-y+(x-p) = x-y by abel, energy_eq (p-y)] at h
  change energy (x-p) ≤ energy (x-y) ∧ (energy (x-y) ≤ energy (x-p) → y = p)
  constructor
  · linarith [sq_nonneg ‖p-y‖]
  · intro hle
    have : ‖p-y‖ = 0 := by nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm

def residual (m : Flow E) (h : V → ℝ) := m - grad b a h

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma residual_apply (m : Flow E) (h : V → ℝ) (e : E) :
    residual a b m h e = m e - h (b e) + h (a e) := by
  change m e - (h (b e) - h (a e)) = _
  ring

theorem balance (m : Flow E) (h : V → ℝ) :
    (∀ g : V → ℝ, energy (residual a b m h) ≤ energy (residual a b m g)) ↔
    ∀ v, total b (residual a b m h) v = total a (residual a b m h) v := by
  rw [← balanced]
  let K := slopes b a
  have hh : grad b a h ∈ K := ⟨h,rfl⟩
  unfold residual
  constructor
  · intro hmin
    obtain ⟨g,hg⟩ := K.starProjection_apply_mem m
    have he := (closest K m _ hh).2 (by rw [← hg]; exact hmin g)
    rw [he]
    exact K.sub_starProjection_mem_orthogonal m
  · intro ho g
    rw [← Submodule.eq_starProjection_of_mem_orthogonal hh ho]
    exact (closest K m _ ⟨g,rfl⟩).1
