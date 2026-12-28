import Arche.Lessons.RiemannSurfaces.Shared

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Atlas
open Arche.Lessons.RiemannSurfaces.Shared OnePoint Set
noncomputable section

abbrev P := ℂ × ℂ
abbrev Z := ℂ × (ℕ → OnePoint ℂ)

/-- Chart k has the book's index k+1. Include λ₀ = 1/B and λₙ = A. -/
def patch (k : ℕ) (p : P) : Z :=
  (p.1*p.2, fun i => if i ≤ k then flip ((p.2 * (p.1*p.2)^(k-i) : ℂ) : OnePoint ℂ)
     else ((p.1 * (p.1*p.2)^(i-k-1) : ℂ) : OnePoint ℂ))

def Y (n : ℕ) := {z : Z | ∃ k < n, ∃ p, patch k p = z}

def coords (k : ℕ) (z : Z) := (finChart (z.2 (k+1)), infChart (z.2 k))
def domain (k : ℕ) := {z : Z | z.2 (k+1) ≠ ∞ ∧ z.2 k ≠ ((0 : ℂ) : OnePoint ℂ)}

lemma continuous_patch (k : ℕ) : Continuous (patch k) := by
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)
  split
  · exact continuous_flip.comp (continuous_coe.comp (by fun_prop))
  · exact continuous_coe.comp (by fun_prop)

lemma open_domain (k : ℕ) : IsOpen (domain k) :=
  (isOpen_ne_fun ((continuous_apply _).comp continuous_snd) continuous_const).inter
    (isOpen_ne_fun ((continuous_apply _).comp continuous_snd) continuous_const)

lemma continuous_coords (k : ℕ) : ContinuousOn (coords k) (domain k) := by
  refine ContinuousOn.prodMk (finChart.continuousOn.comp
    ((continuous_apply _).comp continuous_snd).continuousOn ?_)
    (infChart.continuousOn.comp ((continuous_apply _).comp continuous_snd).continuousOn ?_)
  · intro z hz; simpa using hz.1
  · intro z hz; simpa using hz.2

@[simp] lemma rightcoord (k : ℕ) (p : P) : (patch k p).2 (k+1) = (p.1 : OnePoint ℂ) := by
  simp [patch]

@[simp] lemma leftcoord (k : ℕ) (p : P) : (patch k p).2 k = flip (p.2 : OnePoint ℂ) := by
  simp [patch]

@[simp] lemma recover (k : ℕ) (p : P) : coords k (patch k p) = p := by
  simp [coords, infChart_apply, Arche.Lessons.RiemannSurfaces.Shared.flip_flip]

lemma inside (k : ℕ) (p : P) : patch k p ∈ domain k := by
  simp only [domain, mem_ofPred_eq, rightcoord, leftcoord]
  refine ⟨coe_ne_infty _,fun h => ?_⟩
  have := congrArg Arche.Lessons.RiemannSurfaces.Shared.flip h
  rw [Arche.Lessons.RiemannSurfaces.Shared.flip_flip, flip_zero] at this
  exact coe_ne_infty _ this

lemma step (k : ℕ) (a b : ℂ) (ha : a ≠ 0) :
    patch k (a,b) = patch (k+1) (a^2*b,a⁻¹) := by
  have e : a^2*b*a⁻¹ = a*b := by field_simp
  apply Prod.ext e.symm
  funext i
  simp only [patch,e]
  by_cases h : i ≤ k
  · rw [ite_eq_left h, ite_eq_left (by omega : i ≤ k+1), show k+1-i = k-i+1 by omega, pow_succ]
    congr 2
    field_simp
  by_cases h' : i = k+1
  · subst i
    simp [flip_coe (inv_ne_zero ha)]
  rw [ite_eq_right h, ite_eq_right (by omega : ¬ i ≤ k+1), show i-k-1 = i-(k+1)-1+1 by omega, pow_succ]
  congr 1
  ring

lemma inverse {n : ℕ} (i : ℕ) {z : Z} (hz : z ∈ Y n) (h : z ∈ domain i) :
    patch i (coords i z) = z := by
  obtain ⟨k,hk,⟨a,b⟩,rfl⟩ := hz
  clear hk n
  induction dist : (i-k)+(k-i) using Nat.strong_induction_on generalizing k a b with
  | ind d ih =>
    rcases lt_trichotomy k i with lt|rfl|gt
    · have ha : a ≠ 0 := by
        intro e
        apply h.2
        simp [patch, not_le.mpr lt,e]
      rw [step k a b ha] at h ⊢
      exact ih _ (by omega : i-(k+1)+(k+1-i) < d) _ _ _ h rfl
    · rw [recover]
    · have hb : b ≠ 0 := by
        intro e
        apply h.1
        simp [patch, show i+1 ≤ k by omega,e]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      have back : patch (j+1) (a,b) = patch j (b⁻¹,a*b^2) := by
        rw [step j _ _ (inv_ne_zero hb), inv_inv, show (b⁻¹)^2*(a*b^2) = a by field_simp]
      rw [back] at h ⊢
      exact ih _ (by omega : i-j+(j-i) < d) _ _ _ h rfl

