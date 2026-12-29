import Arche.Lessons.Astra.AnaPiecesComputation3.Shared

namespace Arche.Lessons.Astra.AnaPiecesComputation3.Upper
open Shared
noncomputable section

private def Z (x : ℝ) := 2*x-1

/-- Components of the improved flux are P(X,Y) and P(Y,X) in centred coordinates. -/
private def P (X Y : ℝ) :=
  (-2860*X^7 + (21021 - 171171*Y^2)*X^5 + (285285*Y^4 - 146685)*X^3 +
    (20020*Y^6 - 105105*Y^4 + 440055*Y^2 - 372848)*X) / 1491392

private def D (X Y : ℝ) :=
  (-40040*X^6 - 1711710*X^4*Y^2 + 210210*X^4 + 1711710*X^2*Y^4 - 880110*X^2 +
    40040*Y^6 - 210210*Y^4 + 880110*Y^2 - 745696) / 1491392

private lemma derivP (x Y : ℝ) : HasDerivAt (fun t => P (Z t) Y) (D (Z x) Y) x := by
  have h : HasDerivAt Z 2 x := by
    simpa only [mul_one] using! (((hasDerivAt_id' x).const_mul (2:ℝ)).sub_const 1)
  have h1 := (h.pow 7).const_mul (-2860)
  have h2 := (h.pow 5).const_mul (21021 - 171171*Y^2)
  have h3 := (h.pow 3).const_mul (285285*Y^4 - 146685)
  have h4 := h.const_mul (20020*Y^6 - 105105*Y^4 + 440055*Y^2 - 372848)
  convert (((h1.add h2).add h3).add h4).div_const 1491392 using 1
  · rfl
  unfold D
  norm_num
  ring

set_option maxHeartbeats 800000 in
private lemma flux : Flux (fun x y => P (Z x) (Z y)) (fun x y => P (Z y) (Z x)) := by
  refine ⟨?_, ?_, fun x y => D (Z x) (Z y), fun x y => D (Z y) (Z x), ?_, ?_,
    fun x _ y _ => (derivP x (Z y)).hasDerivWithinAt,
    fun x _ y _ => (derivP y (Z x)).hasDerivWithinAt, ?_⟩
  · unfold OnSq; apply Continuous.continuousOn; unfold Function.uncurry P Z; fun_prop
  · unfold OnSq; apply Continuous.continuousOn; unfold Function.uncurry P Z; fun_prop
  · unfold OnSq; apply Continuous.continuousOn; unfold Function.uncurry D Z; fun_prop
  · unfold OnSq; apply Continuous.continuousOn; unfold Function.uncurry D Z; fun_prop
  · intro x _ y _
    unfold D
    ring

private def evenPoly (a b c d e f g h t : ℝ) :=
  a + b*t^2 + c*t^4 + d*t^6 + e*t^8 + f*t^10 + g*t^12 + h*t^14

private lemma moment (a b c d e f g h : ℝ) :
    (∫ x in (0:ℝ)..1, evenPoly a b c d e f g h (Z x)) =
      a + b/3 + c/5 + d/7 + e/9 + f/11 + g/13 + h/15 := by
  unfold Z
  rw [intervalIntegral.integral_comp_mul_sub (evenPoly a b c d e f g h) two_ne_zero 1]
  unfold evenPoly
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow,
     intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

private def row (X : ℝ) :=
  evenPoly
    ((8179600*X^14 - 120240120*X^12 + 1280920641*X^10 - 4034240210*X^8 + 5841213609*X^6 + 109382417760*X^4 + 139015631104*X^2) / 1491392^2)
    ((1379898520*X^12 - 11404775382*X^10 + 76366184895*X^8 + 38709526856*X^6 + 142925845755*X^4 - 656294506560*X^2 + 139015631104) / 1491392^2)
    ((39090492441*X^10 - 47374607280*X^8 + 6446720280*X^6 - 363802459020*X^4 + 142925845755*X^2 + 109382417760) / 1491392^2)
    ((-23245707485*X^8 + 73647073500*X^6 + 6446720280*X^4 + 38709526856*X^2 + 5841213609) / 1491392^2)
    ((-23245707485*X^6 - 47374607280*X^4 + 76366184895*X^2 - 4034240210) / 1491392^2)
    ((39090492441*X^4 - 11404775382*X^2 + 1280920641) / 1491392^2)
    ((1379898520*X^2 - 120240120) / 1491392^2)
    ((8179600) / 1491392^2)

private def afterY :=
  evenPoly
    (77297603429/2502281359872)
    (-1359986533/79437503488)
    (2235928673/59578127616)
    (4495481903/357468765696)
    (1078177243/278031262208)
    (945969167/397187517440)
    (9099805/59578127616)
    (511225/139015631104)

set_option maxHeartbeats 800000 in
private lemma expansion (X Y : ℝ) :
    P X Y ^ 2 + P Y X ^ 2 = row X Y := by
  unfold P row evenPoly
  ring

set_option maxHeartbeats 800000 in
private lemma inner (X : ℝ) : (∫ y in (0:ℝ)..1, row X (Z y)) = afterY X := by
  unfold row
  rw [moment]
  unfold afterY evenPoly
  ring

private lemma energy : avg (fun x y => P (Z x) (Z y) ^ 2 + P (Z y) (Z x) ^ 2) =
    147421 / 4194540 := by
  unfold avg
  simp_rw [expansion, inner]
  unfold afterY
  rw [moment]
  norm_num

theorem bound : ∃ a b : F, Flux a b ∧ avg (fun x y => (a x y)^2 + (b x y)^2) < 0.03515 :=
  ⟨_, _, flux, energy.trans_lt (by norm_num)⟩

end
end Arche.Lessons.Astra.AnaPiecesComputation3.Upper
