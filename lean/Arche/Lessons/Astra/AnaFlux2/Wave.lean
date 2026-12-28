import Mathlib

noncomputable section
open Matrix Set Filter
open scoped Topology
namespace Arche.Lessons.Astra.AnaFlux2.Wave

/-- Events in the order t, x, y, z. Fields are ambient representatives on an open set. -/
abbrev W := Fin 4 → ℝ
abbrev Field3 := Fin 3 → W → ℝ
def e (i : Fin 4) : W := Pi.single i 1
def part (i : Fin 4) (f : W → ℝ) (x : W) : ℝ := fderiv ℝ f x (e i)

def divergence (F : Field3) : W → ℝ :=
  part 1 (F 0) + part 2 (F 1) + part 3 (F 2)

def curl (F : Field3) : Field3 :=
  ![part 2 (F 2) - part 3 (F 1), part 3 (F 0) - part 1 (F 2), part 1 (F 1) - part 2 (F 0)]

def lap (f : W → ℝ) : W → ℝ :=
  part 1 (part 1 f) + part 2 (part 2 f) + part 3 (part 3 f)

def Maxwell (U : Set W) (c : ℝ) (E B : Field3) : Prop :=
  (∀ x ∈ U, divergence E x = 0) ∧ (∀ x ∈ U, divergence B x = 0) ∧
  (∀ i x, x ∈ U → curl E i x = -1 * part 0 (B i) x) ∧
  (∀ i x, x ∈ U → curl B i x = (1 / c ^ 2) * part 0 (E i) x)

def Solves (U : Set W) (c : ℝ) (F : Field3) : Prop :=
  ∀ i x, x ∈ U → part 0 (part 0 (F i)) x = c ^ 2 * lap (F i) x

variable {x : W} {f g : W → ℝ} {F G : Field3} {U : Set W} {c : ℝ}

lemma dpart (h : ContDiffAt ℝ 2 f x) (i : Fin 4) : DifferentiableAt ℝ (part i f) x :=
  ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    |>.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) x (𝕜 := ℝ))).differentiableAt

lemma swap (h : ContDiffAt ℝ 2 f x) (i j : Fin 4) :
    part i (part j f) x = part j (part i f) x := by
  have H (k : Fin 4) := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp) |>.hasFDerivAt.clm_apply (hasFDerivAt_const (e k) x (𝕜 := ℝ))
  have L (a b : Fin 4) : part a (part b f) x = fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    simpa [part] using! DFunLike.congr_fun (H b).fderiv (e a)
  rw [L, L, h.isSymmSndFDerivAt (by simp) (e i) (e j)]

lemma psub (i : Fin 4) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    part i (f - g) x = part i f x - part i g x := by
  simp [part, fderiv_sub hf hg]

lemma padd (i : Fin 4) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    part i (f + g) x = part i f x + part i g x := by
  simp [part, fderiv_add hf hg]

lemma pscale (i : Fin 4) (a : ℝ) (hg : DifferentiableAt ℝ g x)
    (he : f =ᶠ[𝓝 x] fun y => a * g y) :
    part i f x = a * part i g x := by
  unfold part
  rw [he.fderiv_eq, fderiv_const_mul hg]
  rfl

/-- Step 1. Cancel the mixed derivatives in each coordinate. -/
lemma curl_curl (hf : ∀ k, ContDiffAt ℝ 2 (F k) x) (i : Fin 3) :
    curl (curl F) i x = part i.succ (divergence F) x - lap (F i) x := by
  have hd (k : Fin 3) (j : Fin 4) := dpart (hf k) j
  have hs := (hd 0 1).add (hd 1 2)
  fin_cases i <;> simp [curl, divergence, lap, psub, padd, hd, hs]
  · rw [swap (hf 1) 2 1, swap (hf 2) 3 1]
    ring
  · rw [swap (hf 0) 1 2, swap (hf 2) 3 2]
    ring
  · rw [swap (hf 0) 1 3, swap (hf 1) 2 3]
    ring

/-- Step 2. Differentiate the first curl law locally, commuting space and time. -/
lemma curl_time (hu : IsOpen U) (hx : x ∈ U) (hg : ∀ k, ContDiffAt ℝ 2 (G k) x)
    (a : ℝ) (rel : ∀ k y, y ∈ U → curl F k y = a * part 0 (G k) y) (i : Fin 3) :
    curl (curl F) i x = a * part 0 (curl G i) x := by
  have hd (k : Fin 3) (j : Fin 4) := dpart (hg k) j
  have link (j : Fin 4) (k : Fin 3) :
      part j (curl F k) x = a * part 0 (part j (G k)) x := by
    rw [pscale j a (hd k 0) (eventuallyEq_of_mem (hu.mem_nhds hx) (rel k)),
      swap (hg k) j 0]
  conv_lhs => rw [curl]
  conv_rhs => rw [curl]
  fin_cases i <;> simp [link, psub, hd, mul_sub]

lemma wave_one (hu : IsOpen U) (hc : 0 < c)
    (hf : ∀ k, ContDiffOn ℝ 2 (F k) U) (hg : ∀ k, ContDiffOn ℝ 2 (G k) U)
    (hdiv : ∀ y ∈ U, divergence F y = 0)
    (a b : ℝ) (hab : a * b = -(1 / c ^ 2))
    (hfg : ∀ k y, y ∈ U → curl F k y = a * part 0 (G k) y)
    (hgf : ∀ k y, y ∈ U → curl G k y = b * part 0 (F k) y) : Solves U c F := by
  intro i x hx
  have hF (k) := (hf k).contDiffAt (hu.mem_nhds hx)
  have hG (k) := (hg k).contDiffAt (hu.mem_nhds hx)
  have hz : divergence F =ᶠ[𝓝 x] fun _ => 0 := eventuallyEq_of_mem (hu.mem_nhds hx) hdiv
  have dz : part i.succ (divergence F) x = 0 := by simp [part, hz.fderiv_eq]
  have h := curl_time hu hx hG a hfg i
  rw [curl_curl hF, dz, pscale 0 b (dpart (hF i) 0)
    (eventuallyEq_of_mem (hu.mem_nhds hx) (hgf i)), ← mul_assoc, hab] at h
  field_simp at h
  linarith

def phase (c : ℝ) : W →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 1 - c • ContinuousLinearMap.proj 0

def electric (c : ℝ) (h : ℝ → ℝ) : Field3 := ![0, h ∘ phase c, 0]
def magnetic (c : ℝ) (h : ℝ → ℝ) : Field3 :=
  ![0, 0, fun y => (1 / c) * h (phase c y)]

/-- Step 3. The only nonzero spatial derivative is along x. -/
lemma traveling (hc : 0 < c) (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) :
    Maxwell univ c (electric c h) (magnetic c h) := by
  have dh (x : W) := ((hh.differentiable (by simp) (phase c x)).hasDerivAt).comp_hasFDerivAt
    x (phase c).hasFDerivAt
  have dp (i : Fin 4) (x : W) :
      part i (h ∘ phase c) x = deriv h (phase c x) * (e i 1 - c * e i 0) := by
    rw [part, (dh x).fderiv]
    simp [phase]
  have db (i : Fin 4) (x : W) :
      part i (fun y => (1 / c) * h (phase c y)) x = (1 / c) * part i (h ∘ phase c) x :=
    pscale i (1 / c) (dh x).differentiableAt EventuallyEq.rfl
  have dz (i : Fin 4) (x : W) : part i 0 x = 0 := by simp [part]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    simp [divergence, electric, dz, dp, e]
  · intro x _
    simp [divergence, magnetic, dz, -one_div, db, dp, e]
  · intro i x _
    fin_cases i <;> simp [curl, electric, magnetic, dz, -one_div, db, dp, e]
    field_simp
  · intro i x _
    fin_cases i <;> simp [curl, electric, magnetic, dz, -one_div, db, dp, e]
    field_simp

theorem certificate (ε₀ μ₀ : ℝ) (he : 0 < ε₀) (hm : 0 < μ₀) :
    let c := 1 / Real.sqrt (ε₀ * μ₀)
    (∀ (U : Set W) (E B : Field3), IsOpen U →
      (∀ i, ContDiffOn ℝ 2 (E i) U) → (∀ i, ContDiffOn ℝ 2 (B i) U) →
      Maxwell U c E B → Solves U c E ∧ Solves U c B) ∧
    (∀ h : ℝ → ℝ, ContDiff ℝ 2 h → Maxwell univ c (electric c h) (magnetic c h)) := by
  intro c
  have hc : 0 < c := by unfold c; positivity
  refine ⟨?_, traveling hc⟩
  rintro U E B hu hE hB ⟨dE, dB, rE, rB⟩
  exact ⟨wave_one hu hc hE hB dE _ _ (by ring) rE rB,
    wave_one hu hc hB hE dB _ _ (by ring) rB rE⟩

end Arche.Lessons.Astra.AnaFlux2.Wave
