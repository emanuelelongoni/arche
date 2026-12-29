import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved3.Mod
import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved3.Constant
import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Jumps

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved3.Panels
open Arche.Lessons.FourierPointwise.Shared
open Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Jumps
open Cuts Filter Topology Set
open scoped Real
noncomputable section

def grid : Cuts where
  N := 11
  t i := i / (12:ℝ)
  start := by norm_num
  stop := by norm_num
  inc := by
    intro i _ j _ h
    exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

def panelFn (A B : ℕ → ℂ) : Pieces := fun i x => A i + B i * x
def slope (B : ℕ → ℂ) : Pieces := fun i _ => B i

lemma basic (A B : ℕ → ℂ) :
    grid.Regular (panelFn A B) ∧ grid.Regular (slope B) ∧
    grid.Diff (panelFn A B) (slope B) := by
  refine ⟨fun i _ => ?_, fun _ _ => continuousOn_const, ?_⟩
  · unfold panelFn
    fun_prop
  · intro i _ x _
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using!
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (B i)).const_add (A i)

def agrees (f : ℝ → ℂ) (A B : ℕ → ℂ) :=
  ∀ i : ℕ, i < 12 → ∀ x : ℝ, (i:ℝ)/12 ≤ x → x < ((i:ℝ)+1)/12 → f x = A i + B i * x

def joins (A B : ℕ → ℂ) :=
  ∀ i : ℕ, i < 11 → A (i+1) + B (i+1) * (((i:ℝ)+1)/12 : ℝ) =
    A i + B i * (((i:ℝ)+1)/12 : ℝ)

def seam (A B : ℕ → ℂ) := A 0 - (A 11 + B 11)

lemma boundary_eq (A B : ℕ → ℂ) (h : joins A B) (n : ℤ) :
    grid.boundary (panelFn A B) n = seam A B := by
  unfold boundary
  rw [Finset.sum_eq_single_of_mem 0 (by simp [indices,grid])]
  · simp [jump,grid,panelFn,seam,wave_at]
  · rintro (_|i) hi ne
    · contradiction
    have lt : i < 11 := by simp [indices,grid] at hi; omega
    have eq := h i lt
    simp [jump,grid,panelFn] 
    simp at eq
    simp [eq]

lemma first (f : ℝ → ℂ) (A B : ℕ → ℂ) (rep : agrees f A B) (h : joins A B) (n : ℤ) :
    k * n * coeff f n = grid.total (slope B) n + seam A B := by
  obtain ⟨c,d,e⟩ := basic A B
  have r : grid.Represents f (panelFn A B) := by
    intro i hi x hx
    apply rep i (Finset.mem_range.mp hi) x hx.1.le
    simpa [grid] using hx.2
  rw [← grid.combine r c, grid.main c d e, boundary_eq A B h]

lemma second (B : ℕ → ℂ) (n : ℤ) :
    k * n * grid.total (slope B) n = grid.boundary (slope B) n := by
  have dz : grid.Diff (slope B) (fun _ _ => 0) := fun i _ x _ => hasDerivAt_const x (B i)
  rw [grid.main (basic B B).2.1 (fun _ _ => continuousOn_const) dz]
  simp [total]

lemma nk : ‖k‖ = 2 * π := by simp [k]

lemma limit (f : ℝ → ℂ) (A B : ℕ → ℂ) (rep : agrees f A B) (h : joins A B) :
    Tendsto (fun n : ℤ => ‖(n:ℂ) * coeff f n‖) atTop (𝓝 (‖seam A B‖ / (2 * π))) := by
  have l := ((grid.decays (slope B)).add_const (seam A B)).norm.div_const (2 * π)
  rw [zero_add] at l
  apply l.congr
  intro n
  rw [← first f A B rep h, mul_assoc, norm_mul, nk, mul_div_cancel_left₀ _ (by positivity)]

lemma scaled (f : ℝ → ℂ) (A B : ℕ → ℂ) (rep : agrees f A B) (h : joins A B)
    (j : seam A B = 0) (n : ℤ) :
    grid.boundary (slope B) n = k^2 * (n:ℂ)^2 * coeff f n := by
  have e := first f A B rep h n
  rw [j, add_zero] at e
  rw [← second, ← e]
  ring

def size (f : ℝ → ℂ) (n : ℕ) := (n : ℝ)^2 * ‖coeff f n‖

lemma residues (f : ℝ → ℂ) (A B : ℕ → ℂ) (rep : agrees f A B) (h : joins A B)
    (j : seam A B = 0) (n m : ℕ) (e : n % 12 = m % 12) : size f n = size f m := by
  have per : grid.boundary (slope B) n = grid.boundary (slope B) m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (grid.jump (slope B) i * ·) (Mod.same n m i e)
  rw [scaled f A B rep h j, scaled f A B rep h j] at per
  have kn : k ≠ 0 := norm_ne_zero_iff.mp (by rw [nk]; positivity)
  rw [mul_assoc, mul_assoc (k^2) (((m:ℤ):ℂ)^2)] at per
  have eq := congrArg norm (mul_left_cancel₀ (pow_ne_zero 2 kn) per)
  simpa [size] using eq

lemma noJumps (f : ℝ → ℂ) (A B : ℕ → ℂ) (rep : agrees f A B) (h : joins A B)
    (j : seam A B = 0) (van : ∀ n : ℕ, 1 ≤ n → size f n = 0) :
    ∀ i : ℕ, i < 11 → B (i+1) = B i := by
  have lim : Tendsto (grid.boundary (slope B)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℤ)] with n hn
    obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    have z := van m (by omega)
    have pos : 0 < (m:ℝ)^2 := by
      have : 0 < m := by omega
      positivity
    unfold size at z
    have zero := norm_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pos.ne')
    rw [scaled f A B rep h j, zero, mul_zero]
  intro i hi
  by_contra ne
  exact grid.nonzero ⟨i+1, Finset.mem_range.mpr (show i + 1 < 12 by omega),
    by simpa [jump,slope,sub_eq_zero] using ne⟩ lim

/-- The twelve affine pieces specify the half-open values. Continuity at the
eleven internal knots is equality of the adjacent affine extensions there.
The jump at zero is the first value minus the last extension at one. -/
theorem certificate (f : ℝ → ℂ) (A B : ℕ → ℂ) (per : Function.Periodic f 1)
    (rep : agrees f A B) (h : joins A B) :
    Tendsto (fun n : ℤ => ‖(n:ℂ) * coeff f n‖) atTop (𝓝 (‖seam A B‖ / (2 * π))) ∧
    (seam A B = 0 →
      (∀ n m : ℕ, n % 12 = m % 12 → size f n = size f m) ∧
      ((∀ n : ℕ, 1 ≤ n → size f n = 0) → ∀ x, f x = f 0)) := by
  refine ⟨limit f A B rep h, fun j => ⟨residues f A B rep h j, fun van => ?_⟩⟩
  exact Constant.constant f A B per rep h (sub_eq_zero.mp j) (noJumps f A B rep h j van)

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved3.Panels
