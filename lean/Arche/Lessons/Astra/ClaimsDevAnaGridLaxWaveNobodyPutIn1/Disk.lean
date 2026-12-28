import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Disk

def Near (u : ℂ) (a b r : ℝ) := ‖u - (⟨a,b⟩ : ℂ)‖ ≤ r

private lemma bound {u : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : u.re^2 + u.im^2 ≤ r^2) :
    ‖u‖ ≤ r := by
  apply (sq_le_sq₀ (norm_nonneg _) hr).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simpa only [sq] using h

lemma prod {u v : ℂ} {a b r c d s : ℝ} (x y t : ℝ)
    (hu : Near u a b r) (hv : Near v c d s)
    (ha : a^2 + b^2 ≤ 1.09^2) (hc : c^2 + d^2 ≤ 1.09^2)
    (hs : s ≤ 0.01)
    (he : (a*c-b*d-x)^2 + (a*d+b*c-y)^2 ≤ 0.000000001^2)
    (ht : r*1.1+1.09*s+0.000000001 ≤ t) : Near (u*v) x y t := by
  let A : ℂ := ⟨a,b⟩
  let B : ℂ := ⟨c,d⟩
  let C : ℂ := ⟨x,y⟩
  have hA : ‖A‖ ≤ 1.09 := bound (by norm_num) ha
  have hB : ‖B‖ ≤ 1.09 := bound (by norm_num) hc
  have hE : ‖A*B-C‖ ≤ 0.000000001 := bound (by norm_num) he
  have hU : ‖u-A‖ ≤ r := hu
  have hV : ‖v-B‖ ≤ s := hv
  have h : ‖v‖ ≤ 1.1 := by
    have := norm_add_le (v-B) B
    rw [sub_add_cancel] at this
    linarith
  have hr := (norm_nonneg _).trans hU
  change ‖u*v-C‖ ≤ t
  rw [show u*v-C = (u-A)*v + A*(v-B) + (A*B-C) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hE).trans ?_)
  rw [norm_mul, norm_mul]
  exact (add_le_add (add_le_add (mul_le_mul hU h (norm_nonneg _) hr)
    (mul_le_mul hA hV (norm_nonneg _) (by norm_num))) le_rfl).trans ht

end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Disk
