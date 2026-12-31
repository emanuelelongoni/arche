import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Bound

def F (t : ℝ) : ℝ :=
  (546975*t^9 - 1158300*t^7 + 810810*t^5 + 117040*t^4 - 149660*t^3 -
    29664*t^2 + 3039*t - 80) / 128

/- Each piece below has an exact Bernstein certificate. With endpoints A/B and C/D,
put x = Bt - A and y = C - Dt. Expand the desired difference, multiplied by
128 and decreased by 1, in the basis xⁱ y⁹⁻ⁱ. Clearing denominators leaves
positive integers, and adding the 1 back makes the bound strict at both ends. -/

private lemma piece00 (t : ℝ) (h : -29/41 ≤ t) (u : t ≤ -83/200) :
    F t < 0 := by
  let x := 41*t + 29
  let y := -83 - 200*t
  have hx : 0 ≤ x := by dsimp [x]; linarith only [h]
  have hy : 0 ≤ y := by dsimp [y]; linarith only [u]
  have cert : 334366127930971961824807600373376 * ((0) - F t) =
      2612235374460718451756309377917 +
      1449094173317399 * y^9 +
      17562844074857115768 * x * y^8 +
      462932077860160671936 * x^2 * y^7 +
      4896438462434636040000 * x^3 * y^6 +
      26860552310189252393760 * x^4 * y^5 +
      81190086814056026723280 * x^5 * y^4 +
      129317306493003702229800 * x^6 * y^3 +
      87338617129854759285600 * x^7 * y^2 +
      6293924674496347964475 * x^8 * y +
      2848190846092747930925 * x^9 := by
    dsimp [x, y, F]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 334366127930971961824807600373376)
  rw [cert]
  positivity

private lemma piece01 (t : ℝ) (h : -83/200 ≤ t) (u : t ≤ 1/25) :
    F t < 0 := by
  let x := 200*t + 83
  let y := 1 - 25*t
  have hx : 0 ≤ x := by dsimp [x]; linarith only [h]
  have hy : 0 ≤ y := by dsimp [y]; linarith only [u]
  have cert : 8358003908784929902343750000000 * ((0) - F t) =
      65296905537382264862060546875 +
      113927633843709917237 * y^9 +
      88723388543749897649 * x * y^8 +
      2954952333594965636288 * x^2 * y^7 +
      2246346703811704573016 * x^3 * y^6 +
      617684987684669949072 * x^4 * y^5 +
      76747626614620401216 * x^5 * y^4 +
      4417619223616170432 * x^6 * y^3 +
      97488927012097984 * x^7 * y^2 +
      148121903090488 * x^8 * y +
      2151211591871 * x^9 := by
    dsimp [x, y, F]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 8358003908784929902343750000000)
  rw [cert]
  positivity

private lemma piece02 (t : ℝ) (h : 1/25 ≤ t) (u : t ≤ 1/2) :
    F t < 0 := by
  let x := 25*t - 1
  let y := 1 - 2*t
  have hx : 0 ≤ x := by dsimp [x]; linarith only [h]
  have hy : 0 ≤ y := by dsimp [y]; linarith only [u]
  have cert : 10023806115968 * ((0) - F t) =
      78310985281 +
      2338273469425 * y^9 +
      1757901200450 * x * y^8 +
      10914573045200 * x^2 * y^7 +
      6873584172000 * x^3 * y^6 +
      1786597387680 * x^4 * y^5 +
      237646941840 * x^5 * y^4 +
      16846632040 * x^6 * y^3 +
      598803184 * x^7 * y^2 +
      8420575 * x^8 * y +
      247 * x^9 := by
    dsimp [x, y, F]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 10023806115968)
  rw [cert]
  positivity

private lemma piece10 (t : ℝ) (h : 12/17 ≤ t) (u : t ≤ 19/20) :
    F (-t) < 270 := by
  let x := 17*t - 12
  let y := 19 - 20*t
  have hx : 0 ≤ x := by dsimp [x]; linarith only [h]
  have hy : 0 ≤ y := by dsimp [y]; linarith only [u]
  have cert : 23928352674245171584 * ((270) - F (-t)) =
      186940255267540403 +
      4105218893566259 * y^9 +
      42222640332822873 * x * y^8 +
      189622928609635152 * x^2 * y^7 +
      484494947115193420 * x^3 * y^6 +
      768125755013808520 * x^4 * y^5 +
      771733079574094190 * x^5 * y^4 +
      479821462199310000 * x^6 * y^3 +
      171298554411196300 * x^7 * y^2 +
      30050616671069300 * x^8 * y +
      1991249281588525 * x^9 := by
    dsimp [x, y, F]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 23928352674245171584)
  rw [cert]
  positivity

private lemma piece11 (t : ℝ) (h : 19/20 ≤ t) (u : t ≤ 1) :
    F (-t) < 270 := by
  let x := 20*t - 19
  let y := 1 - t
  have hx : 0 ≤ x := by dsimp [x]; linarith only [h]
  have hy : 0 ≤ y := by dsimp [y]; linarith only [u]
  have cert : 128 * ((270) - F (-t)) =
      1 +
      1991249281588525 * y^9 +
      717537361450775 * x * y^8 +
      110523768471200 * x^2 * y^7 +
      9423638049000 * x^3 * y^6 +
      479692370640 * x^4 * y^5 +
      14562747360 * x^5 * y^4 +
      245654080 * x^6 * y^3 +
      1949824 * x^7 * y^2 +
      8908 * x^8 * y +
      127 * x^9 := by
    dsimp [x, y, F]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 128)
  rw [cert]
  positivity

private lemma piece20 (t : ℝ) (h : 12/17 ≤ t) (u : t ≤ 459/500) :
    F (-t) < 1950*t^2 - 2225*t + 599 := by
  let x := 17*t - 12
  let y := 459 - 500*t
  have hx : 0 ≤ x := by dsimp [x]; linarith only [h]
  have hy : 0 ≤ y := by dsimp [y]; linarith only [u]
  have cert : 25773387902137845117484798449024 * ((1950*t^2 - 2225*t + 599) - F (-t)) =
      201354592985451914980349987883 +
      7399638681523 * y^9 +
      24922943962836033 * x * y^8 +
      5268313085885838672 * x^2 * y^7 +
      473144465371713113580 * x^3 * y^6 +
      22705033630338993219720 * x^4 * y^5 +
      612470270178960208436190 * x^5 * y^4 +
      8812606651188960475220400 * x^6 * y^3 +
      53229837822521534647344300 * x^7 * y^2 +
      8812968168235985633469300 * x^8 * y +
      19197398695097103728569525 * x^9 := by
    dsimp [x, y, F]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 25773387902137845117484798449024)
  rw [cert]
  positivity

private lemma piece21 (t : ℝ) (h : 459/500 ≤ t) (u : t ≤ 1) :
    F (-t) < 1950*t^2 - 2225*t + 599 := by
  let x := 500*t - 459
  let y := 1 - t
  have hx : 0 ≤ x := by dsimp [x]; linarith only [h]
  have hy : 0 ≤ y := by dsimp [y]; linarith only [u]
  have cert : 41904887602427008 * ((1950*t^2 - 2225*t + 599) - F (-t)) =
      327381934393961 +
      19197398695097103728569525 * y^9 +
      278730585902215339330775 * x * y^8 +
      28394085413612142903200 * x^2 * y^7 +
      421934195237375389800 * x^3 * y^6 +
      2788540142657762640 * x^4 * y^5 +
      10291698536148960 * x^5 * y^4 +
      22798113862720 * x^6 * y^3 +
      30276820864 * x^7 * y^2 +
      22313068 * x^8 * y +
      7039 * x^9 := by
    dsimp [x, y, F]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 41904887602427008)
  rw [cert]
  positivity

private lemma piece30 (t : ℝ) (h : 12/17 ≤ t) (u : t ≤ 23/25) :
    F (-t) < 1400*t^2 - 1325*t + 238 := by
  let x := 17*t - 12
  let y := 23 - 25*t
  have hx : 0 ≤ x := by dsimp [x]; linarith only [h]
  have hy : 0 ≤ y := by dsimp [y]; linarith only [u]
  have cert : 54775014416612916608 * ((1400*t^2 - 1325*t + 238) - F (-t)) =
      427929800129788411 +
      11128796541747 * y^9 +
      1896754116559576 * x * y^8 +
      19689586916673348 * x^2 * y^7 +
      87763599658645540 * x^3 * y^6 +
      212086714336871570 * x^4 * y^5 +
      294942359318713330 * x^5 * y^4 +
      229906871405773100 * x^6 * y^3 +
      88229727948075900 * x^7 * y^2 +
      11606620874059175 * x^8 * y +
      766467204443175 * x^9 := by
    dsimp [x, y, F]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 54775014416612916608)
  rw [cert]
  positivity

private lemma piece31 (t : ℝ) (h : 23/25 ≤ t) (u : t ≤ 1) :
    F (-t) < 1400*t^2 - 1325*t + 238 := by
  let x := 25*t - 23
  let y := 1 - t
  have hx : 0 ≤ x := by dsimp [x]; linarith only [h]
  have hy : 0 ≤ y := by dsimp [y]; linarith only [u]
  have cert : 65536 * ((1400*t^2 - 1325*t + 238) - F (-t)) =
      512 +
      766467204443175 * y^9 +
      123931675294775 * x * y^8 +
      13791779479100 * x^2 * y^7 +
      3067452654700 * x^3 * y^6 +
      476711279730 * x^4 * y^5 +
      40335571010 * x^5 * y^4 +
      1963982860 * x^6 * y^3 +
      55726876 * x^7 * y^2 +
      861471 * x^8 * y +
      5631 * x^9 := by
    dsimp [x, y, F]
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by norm_num : (0 : ℝ) ≤ 65536)
  rw [cert]
  positivity

theorem low_strict (t : ℝ) (h : -70711/100000 ≤ t) (u : t ≤ 1/2) : F t < 0 := by
  rcases le_total t (-83/200) with ht | ht
  · exact piece00 t (by linarith) ht
  rcases le_total t (1/25) with ht' | ht'
  · exact piece01 t ht ht'
  exact piece02 t ht' u

theorem low (t : ℝ) (h : -70711/100000 ≤ t) (u : t ≤ 1/2) : F t ≤ 0 :=
  (low_strict t h u).le

theorem high_wide (a : ℝ) (h : 707/1000 ≤ a) (u : a ≤ 1) :
    F (-a) < 270 ∧ F (-a) < 1950*a^2 - 2225*a + 599 ∧ F (-a) < 1400*a^2 - 1325*a + 238 := by
  have ha : 12/17 ≤ a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (le_total a (19/20)).elim (piece10 a ha) (fun h' => piece11 a h' u)
  · exact (le_total a (459/500)).elim (piece20 a ha) (fun h' => piece21 a h' u)
  · exact (le_total a (23/25)).elim (piece30 a ha) (fun h' => piece31 a h' u)

theorem high (a : ℝ) (h : 70711/100000 ≤ a) (u : a ≤ 1) :
    F (-a) < 270 ∧ F (-a) < 1950*a^2 - 2225*a + 599 ∧ F (-a) < 1400*a^2 - 1325*a + 238 :=
  high_wide a (by linarith) u

end Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Bound
