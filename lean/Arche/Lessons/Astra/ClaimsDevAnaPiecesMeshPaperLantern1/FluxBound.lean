import Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.Moments

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.FluxBound
open Arche.Lessons.Astra.AnaPiecesComputation3.Shared Moments
noncomputable section

/- Start with the flux (-X/4,-Y/4), where X=2x-1, Y=2y-1. Add the curl of
∑ c (X^i Y^j - X^j Y^i) / (2·10^7). The coefficients were fitted by least
squares against the initial flux. Only the resulting rational trial and
its integral enter the proof. -/
private def coeffs : Terms :=
  [(-860203, 3, 1), (-295265, 5, 1), (789968, 5, 3), (575161, 7, 1),
   (-2127881, 7, 3), (1607203, 7, 5), (-379123, 9, 1), (1302160, 9, 3),
   (-933291, 9, 5), (84585, 11, 1), (-141274, 11, 3), (-1154, 13, 1)]

private def a : Terms :=
  (-2500000,1,0) :: coeffs.flatMap fun (c,i,j) =>
    [(c*j,i,j-1), (-c*i,j,i-1)]

private def b : Terms :=
  (-2500000,0,1) :: coeffs.flatMap fun (c,i,j) =>
    [(-c*i,i-1,j), (c*j,j-1,i)]

private def opposite (p : Terms) : Terms := p.map fun (c,i,j) => (-c,i,j)

private lemma cancel (p : Terms) (x y : ℝ) :
    eval (opposite p) x y = -eval p x y := by
  induction p with
  | nil => simp [opposite, eval]
  | cons t p ih =>
    obtain ⟨c,i,j⟩ := t
    change eval ((-c,i,j) :: opposite p) x y = _
    simp only [eval, ih]
    push_cast
    ring

private lemma valid : Flux (eval a) (eval b) := by
  refine ⟨cont a, cont b, eval (dx a), eval (dy b), cont _, cont _, partialX a, partialY b, ?_⟩
  intro x _ y _
  have hx : dx a = (-5000000,0,0) :: (dx a).tail := by decide +kernel
  have hy : dy b = (-5000000,0,0) :: opposite (dx a).tail := by decide +kernel
  rw [hx, hy, eval, eval]
  dsimp only
  rw [cancel]
  norm_num
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma value : energyQ a + energyQ b =
    (6543468455303142981217 / 186188580703125000000000 : ℚ) := by
  decide +kernel

theorem upper : ∃ a b : F, Flux a b ∧ avg (fun x y => (a x y)^2 + (b x y)^2) < 0.03514432 := by
  refine ⟨eval a, eval b, valid, ?_⟩
  rw [energy, value]
  norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesMeshPaperLantern1.FluxBound
