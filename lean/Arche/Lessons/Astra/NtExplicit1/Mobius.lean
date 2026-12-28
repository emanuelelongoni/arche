import Arche.Lessons.Astra.NtExplicit1.Back
import Arche.Lessons.Astra.NtExplicit1.Shift
import Arche.Lessons.Astra.NtExplicit1.MobPerron
import Arche.Lessons.Astra.NtExplicit1.Interp
import Arche.Lessons.Astra.NtExplicit1.Recip

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Mobius
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology Real
open Arche.Lessons.ExplicitFormula Zeros
open Symmetry hiding M
local notation "ζ" => riemannZeta
local notation "μ₀" => ArithmeticFunction.moebius
set_option maxHeartbeats 800000

open Arche.Lessons.Astra.NtExplicit1.Shared
open FormulaSum (ab abBounds)

def RH := ∀ ρ ∈ strip, ρ.re = 1/2
def Bound := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |M x| ≤ C * x ^ (1/2+ε)
def OnIntegers := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |M n| ≤ C * (n:ℝ) ^ (1/2+ε)

lemma half (rh : RH) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/4) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, ∀ N : ℕ, 3 ≤ x → x = N + 1/2 →
      |M x| ≤ B * x^(1/2+3*ε) := by
  obtain ⟨C,hC,gr⟩ := Recip.growth rh (Interp.interp rh) he he'
  obtain ⟨A,hA,hp⟩ := MobPerron.half
  refine ⟨A/ε + (36*C+54*C/ε),by positivity,fun x N hx hn => ?_⟩
  have x0 : 0 < x := by linarith
  have x2 : 2 ≤ x := by linarith
  have hb := (abBounds x2).1
  have eq : MobPerron.line x (ab x) (x+1) = Shift.side Recip.invZ x (ab x) (x+1) := by
    have ne (t : ℝ) : (ab x + t * I : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    simp [MobPerron.line,Shift.side,Shift.kernel,Recip.invZ,ne]
  have h := hp x N x2 hn
  rw [eq] at h
  have b := Shift.estimate hC he he' (F := Recip.invZ) gr (fun _ hs => Recip.diff rh hs) hx
  have l : A * Real.log x ≤ A/ε * x^(1/2+3*ε) := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div x0.le he) hA.le).trans ?_
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    gcongr <;> linarith
  rw [add_mul,← Real.norm_eq_abs,← Complex.norm_real]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.trans l) b)


theorem forward (rh : RH) : OnIntegers := by
  intro δ hd
  let ε := min (δ/3) (1/4)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/4 := min_le_right _ _
  have ele : ε ≤ δ/3 := min_le_left _ _
  obtain ⟨B,hB,h⟩ := half rh he he'
  let a := 1/2+3*ε
  refine ⟨max 3 (B*2^a),fun n hn => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hn' : 3 ≤ n
  · have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn'
    have hM : M n = M ((n:ℝ)+1/2) := by
      have eq : ⌊(n:ℝ)+1/2⌋₊ = n := (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
      simp only [M,eq,Nat.floor_natCast]
    rw [hM]
    have ha : 0 < a := by unfold a; positivity
    calc
      _ ≤ B * ((n:ℝ)+1/2)^a := h _ n (by linarith) rfl
      _ ≤ B * (2*(n:ℝ))^a := by gcongr; linarith
      _ = B*2^a*(n:ℝ)^a := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le n1 (by unfold a; linarith))
          (by positivity) (by positivity)
  · have h3 : (n:ℝ) ≤ 3 := by exact_mod_cast (not_le.mp hn').le
    have sz : |M n| ≤ (n:ℝ) := by
      rw [← Real.norm_eq_abs,← Complex.norm_real,Back.coeM,Nat.floor_natCast]
      exact (norm_sum_le _ _).trans (Back.size n)
    exact (sz.trans (h3.trans (le_max_left _ _))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow n1 (by positivity)))

lemma extend (h : OnIntegers) : Bound := by
  intro ε he
  obtain ⟨C,hC⟩ := h ε he
  refine ⟨max C 0,fun x hx => ?_⟩
  have eq : M x = M ⌊x⌋₊ := by simp only [M,Nat.floor_natCast]
  rw [eq]
  refine (hC ⌊x⌋₊ (Nat.le_floor (by simpa))).trans ?_
  exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity)
    (Nat.floor_le (by linarith)) (by positivity)) (by positivity) (by positivity)

theorem certificate : (RH ↔ Bound) ∧ (RH ↔ OnIntegers) := by
  have back : Bound → RH := by
    intro h
    apply Back.powersToZeros
    intro a ha
    simpa only [show 1/2+(a-1/2) = a by ring] using h (a-1/2) (by linarith)
  exact ⟨⟨fun h => extend (forward h),back⟩,⟨forward,fun h => back (extend h)⟩⟩


end
end Arche.Lessons.Astra.NtExplicit1.Mobius
