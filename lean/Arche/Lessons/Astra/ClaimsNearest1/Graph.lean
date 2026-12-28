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

lemma same (x y : Flow E) :
    x - y ∈ (slopes a b)ᗮ ↔ div a b x = div a b y := by
  rw [balanced, funext_iff]
  apply forall_congr'
  intro v
  simp only [div, total, PiLp.sub_apply, sum_sub_distrib]
  constructor <;> intro h <;> linarith

def Least (d : V → ℝ) (x : Flow E) :=
  div a b x = d ∧ ∀ y, div a b y = d → energy x ≤ energy y

def Voltage (x : Flow E) := ∃ h : V → ℝ, ∀ e, x e = h (a e) - h (b e)

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma voltage_iff (x : Flow E) : Voltage a b x ↔ x ∈ slopes a b := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h, by ext e; exact (hh e).symm⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h,fun _ => rfl⟩

theorem lazy (d : V → ℝ) (feasible : ∃ x, div a b x = d) :
    (∃! f, Least a b d f) ∧
    (∀ f, Least a b d f ↔ div a b f = d ∧ Voltage a b f) ∧
    (∃! f, div a b f = d ∧ Voltage a b f) := by
  obtain ⟨x,hx⟩ := feasible
  let K := slopes a b
  let p := K.starProjection x
  have hp : p ∈ K := K.starProjection_apply_mem x
  have hd : div a b p = d := ((same a b x p).mp
    (K.sub_starProjection_mem_orthogonal x)).symm.trans hx
  have uniqueV (f : Flow E) (hf : div a b f = d ∧ Voltage a b f) : f = p :=
    (Submodule.eq_starProjection_of_mem_orthogonal ((voltage_iff a b f).mp hf.2)
      ((same a b x f).mpr (hx.trans hf.1.symm))).symm
  have vp : div a b p = d ∧ Voltage a b p := ⟨hd,(voltage_iff a b p).mpr hp⟩
  have compare (y : Flow E) (hy : div a b y = d) :
      energy y = energy p + ‖y-p‖^2 := by
    have ho := (K.mem_orthogonal _).mp ((same a b y p).mpr (hy.trans hd.symm)) p hp
    simpa only [show p + (y - p) = y by abel, energy_eq] using pyth ho
  have lp : Least a b d p := by
    refine ⟨hd,fun y hy => ?_⟩
    rw [compare y hy]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have uniqueL (f : Flow E) (hf : Least a b d f) : f = p := by
    have hl := hf.2 p hd
    rw [compare f hf.1] at hl
    have : ‖f-p‖ = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  exact ⟨⟨p,lp,uniqueL⟩, fun f => ⟨fun hf => (uniqueL f hf).symm ▸ vp,
    fun hf => (uniqueV f hf).symm ▸ lp⟩, ⟨p,vp,uniqueV⟩⟩

def extend (f : Flow E) : Flow (Option E) := WithLp.toLp 2 (Option.elim · 0 f)

omit [Fintype V] in
lemma total_extend (s : V) (f : Flow E) (v : V) :
    total (fun e => Option.elim e s a) (extend f) v = total a f v := by
  by_cases h : s = v <;> simp [total, sum_filter, Fintype.sum_option, extend, h] <;> rfl

omit [Fintype V] in
lemma div_extend (s t : V) (f : Flow E) :
    div (fun e => Option.elim e s a) (fun e => Option.elim e t b) (extend f) = div a b f := by
  funext v
  rw [div, div, total_extend, total_extend]

theorem wire (s t : V) (d : V → ℝ) (feasible : ∃ x, div a b x = d) :
    ∃ f g, Least a b d f ∧
      Least (fun e => Option.elim e s a) (fun e => Option.elim e t b) d g ∧
      energy g ≤ energy f := by
  obtain ⟨f,hf⟩ := (lazy a b d feasible).1.exists
  have hd := (div_extend a b s t f).trans hf.1
  obtain ⟨g,hg⟩ := (lazy (fun e => Option.elim e s a) (fun e => Option.elim e t b) d
    ⟨extend f,hd⟩).1.exists
  refine ⟨f,g,hf,hg,?_⟩
  simpa [energy, Fintype.sum_option, extend] using hg.2 (extend f) hd

end
end Arche.Lessons.Astra.ClaimsNearest1.Graph
