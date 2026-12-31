import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Local
import Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Cosine

/-! The three equations in the final problem. For the last one pull a
putative formula back along t = −3125/s⁴, and rescale its value by −s/5.
The chain rule is needed for an integral in the formula. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Disguise

open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Local (Here pad restrict)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Formula (impossible)
open Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Cosine (roots)
open Set Filter Topology Metric

noncomputable section

variable {D S : Set ℂ} {n : ℕ} {f φ d : ℂ → ℂ}

lemma substitute (p : Line S 0 φ) (q : Line S 0 d) (a : AnalyticOnNhd ℂ φ S)
    (h : ∀ s ∈ S, HasDerivAt φ (d s) s) (maps : MapsTo φ S D) (u : Line D n f) :
    Line S n (f ∘ φ) := by
  induction u with
  | num => exact .num _
  | var => exact pad p (Nat.zero_le _)
  | add _ _ u v => exact .add u v
  | sub _ _ u v => exact .sub u v
  | mul _ _ u v => exact .mul u v
  | div _ _ e u v => exact .div u v fun s hs => e _ (maps hs)
  | @entire _ _ ψ _ e u => exact Line.entire (φ := ψ) u e
  | root m hm _ b e u =>
    exact .root m hm u (fun s hs => (b _ (maps hs)).comp (a s hs)) (fun s hs => e _ (maps hs))
  | log _ b e u =>
    exact .log u (fun s hs => (b _ (maps hs)).comp (a s hs)) (fun s hs => e _ (maps hs))
  | integral _ e u =>
    exact .integral (u.mul (pad q (Nat.zero_le _)))
      fun s hs => (e _ (maps hs)).comp s (h s hs)
  | eq _ e u => exact .eq u fun _ hs => e (maps hs)
  | up _ u => exact .up u

lemma squareImpossible (hd : IsOpen D) (cv : Convex ℝ D) (ne : D.Nonempty) (hf : Line D n f) :
    ¬ ∀ t ∈ D, f t ^ 10 - 5 * f t ^ 2 + t = 0 := by
  intro h
  refine impossible hd cv ne (hf.mul hf) fun t ht => ?_
  simpa only [← sq, ← pow_mul] using h t ht

def change (s : ℂ) : ℂ := -3125 / s^4
def slope (s : ℂ) : ℂ := 12500 / s^5

lemma diff {s : ℂ} (hs : s ≠ 0) : HasDerivAt change (slope s) s := by
  have hd := (hasDerivAt_const s (-3125:ℂ)).div (hasDerivAt_pow 4 s) (pow_ne_zero _ hs)
  convert hd using 1
  · rfl
  unfold slope
  norm_num
  field_simp
  ring

lemma coordinates (hd : IsOpen D) (ne : D.Nonempty) :
    ∃ S : Set ℂ, IsOpen S ∧ Convex ℝ S ∧ S.Nonempty ∧
      (∀ s ∈ S, s ≠ 0) ∧ MapsTo change S D := by
  obtain ⟨t, ht, nt⟩ := ((countable_singleton (0:ℂ)).dense_compl ℝ).inter_open_nonempty D hd ne
  change t ≠ 0 at nt
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((-3125:ℂ)/t) (by decide : 0 < 4)
  have ns : s ≠ 0 := by
    rintro rfl
    exact div_ne_zero (show (-3125:ℂ) ≠ 0 by norm_num) nt (hs.symm.trans (by norm_num))
  have e : change s = t := by rw [change, hs, div_div_cancel₀ (by norm_num : (-3125:ℂ) ≠ 0)]
  have h : ∀ᶠ z in 𝓝 s, z ≠ 0 ∧ change z ∈ D :=
    (continuousAt_id.eventually_ne ns).and ((diff ns).continuousAt.eventually
      (hd.mem_nhds (e.symm ▸ ht)))
  obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff_ball.mp h
  exact ⟨_, isOpen_ball, convex_ball _ _, ⟨s, mem_ball_self hr⟩, fun z hz => (hp z hz).1,
    fun z hz => (hp z hz).2⟩

lemma lastImpossible (hd : IsOpen D) (ne : D.Nonempty) (hf : Line D n f) :
    ¬ ∀ t ∈ D, f t ^ 5 + t * f t + t = 0 := by
  intro h
  obtain ⟨S, ho, cv, hn, nz, maps⟩ := coordinates hd ne
  have pow (m : ℕ) : Line S 0 (fun s => s^m) :=
    Line.entire Line.var (differentiable_id.fun_pow m)
  have p : Line S 0 change :=
    .div (.num _) (pow 4) (fun s hs => pow_ne_zero _ (nz s hs))
  have q : Line S 0 slope :=
    .div (.num _) (pow 5) (fun s hs => pow_ne_zero _ (nz s hs))
  have a := (Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Lines.good ho cv hn p).1
  have u := substitute p q a (fun s hs => diff (nz s hs)) maps hf
  have v : Line S n (fun s => (-1/5:ℂ)*s*f (change s)) :=
    .mul (.mul (.num _) .var) u
  refine impossible ho cv hn v fun s hs => ?_
  have eq := h _ (maps hs)
  have ns := nz s hs
  generalize f (change s) = z at eq ⊢
  unfold change at eq
  field_simp at eq
  linear_combination -s * eq / 3125


/-- Use the quadratic in y⁵ from m1, then y + 1/y, then the outer
square root. The centre 1 avoids both a double root and a zero output. -/
lemma positive : ∃ r > 0, ∃ n f, Line (ball 1 r) n f ∧
    ∀ t ∈ ball (1:ℂ) r, f t ^ 10 - 5 * f t ^ 6 + 5 * f t ^ 2 + t = 0 := by
  have v : Here 1 id := Here.var
  have d : Here 1 (fun t => t*t - 4) := (v.mul v).sub (.num _)
  obtain ⟨g, hg, eg⟩ := d.root (by decide : 0 < 2) (by norm_num)
  let a := fun t => (g t - t) / 2
  have ha : Here 1 a := (hg.sub v).div (.num _) (by norm_num)
  have ea : ∀ᶠ t in 𝓝 (1:ℂ), a t ^ 2 + t * a t + 1 = 0 := by
    filter_upwards [eg] with t h
    unfold a
    linear_combination h / 4
  have na : a 1 ≠ 0 := by
    intro h
    have := ea.self_of_nhds
    rw [h] at this
    norm_num at this
  obtain ⟨y, hy, ey⟩ := ha.root (by decide : 0 < 5) na
  have ny : y 1 ≠ 0 := by
    intro h
    apply na
    rw [← ey.self_of_nhds, h]
    norm_num
  let z := fun t => y t + 1/y t
  have hz : Here 1 z := hy.add ((Here.num 1).div hy ny)
  have ez : ∀ᶠ t in 𝓝 (1:ℂ), z t ^ 5 - 5*z t ^ 3 + 5*z t + t = 0 := by
    filter_upwards [ea, ey, hy.an.continuousAt.eventually_ne ny] with t h e n
    apply (roots n).mpr
    rw [show y t ^ 10 = (y t ^ 5) ^ 2 by ring, e]
    exact h
  have nz : z 1 ≠ 0 := by
    intro h
    have := ez.self_of_nhds
    rw [h] at this
    norm_num at this
  obtain ⟨f, hf, ef⟩ := hz.root (by decide : 0 < 2) nz
  obtain ⟨D, hd, n, u⟩ := hf
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem hd (ef.and ez))
  refine ⟨r, hr, n, f, restrict u (h.trans inter_subset_left), fun t ht => ?_⟩
  have eq : f t ^ 2 = z t := (h ht).2.1
  have e : z t ^ 5 - 5*z t ^ 3 + 5*z t + t = 0 := (h ht).2.2
  rw [← eq, ← pow_mul, ← pow_mul] at e
  exact e

theorem three :
    (∀ (D : Set ℂ), IsOpen D → Convex ℝ D → D.Nonempty →
      ∀ n f, Line D n f → ¬ ∀ t ∈ D, f t ^ 10 - 5 * f t ^ 2 + t = 0) ∧
    (∃ r > 0, ∃ n f, Line (ball 1 r) n f ∧
      ∀ t ∈ ball (1:ℂ) r, f t ^ 10 - 5 * f t ^ 6 + 5 * f t ^ 2 + t = 0) ∧
    (∀ (D : Set ℂ), IsOpen D → D.Nonempty →
      ∀ n f, Line D n f → ¬ ∀ t ∈ D, f t ^ 5 + t * f t + t = 0) :=
  ⟨fun _ h c e _ _ => squareImpossible h c e, positive,
    fun _ h e _ _ => lastImpossible h e⟩

end
end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Disguise
