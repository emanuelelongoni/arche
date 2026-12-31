import Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Shared

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Space

open Arche.Lessons.Approximation.Legendre
open Polynomial
noncomputable section

def F (t : ℝ) : ℝ :=
  105 + 186 * (P 1).eval t + 368 * (P 2).eval t + 182 * (P 3).eval t +
  209 * (P 4).eval t + 45 * (P 9).eval t

def q₂ (a : ℝ) : ℝ := 1950*a^2 - 2225*a + 599
def q₃ (a : ℝ) : ℝ := 1400*a^2 - 1325*a + 238

theorem F_one : F 1 = 1095 := by
  norm_num [F, endpoint]

open Shared

theorem F_formula (t : ℝ) :
    F t = (546975*t^9 - 1158300*t^7 + 810810*t^5 + 117040*t^4 -
      149660*t^3 - 29664*t^2 + 3039*t - 80) / 128 := by
  have p2 : (P 2).eval t = (3*t^2 - 1)/2 := by
    have h := step 1 (by decide) t
    norm_num [p0, p1] at h
    linarith only [h]
  have p3 : (P 3).eval t = (5*t^3 - 3*t)/2 := by
    have h := step 2 (by decide) t
    norm_num [p1, p2] at h
    linarith only [h]
  have p4 : (P 4).eval t = (35*t^4 - 30*t^2 + 3)/8 := by
    have h := step 3 (by decide) t
    norm_num [p2, p3] at h
    linarith only [h]
  have p5 : (P 5).eval t = (63*t^5 - 70*t^3 + 15*t)/8 := by
    have h := step 4 (by decide) t
    norm_num [p3, p4] at h
    linarith only [h]
  have p6 : (P 6).eval t = (231*t^6 - 315*t^4 + 105*t^2 - 5)/16 := by
    have h := step 5 (by decide) t
    norm_num [p4, p5] at h
    linarith only [h]
  have p7 : (P 7).eval t = (429*t^7 - 693*t^5 + 315*t^3 - 35*t)/16 := by
    have h := step 6 (by decide) t
    norm_num [p5, p6] at h
    linarith only [h]
  have p8 : (P 8).eval t = (6435*t^8 - 12012*t^6 + 6930*t^4 - 1260*t^2 + 35)/128 := by
    have h := step 7 (by decide) t
    norm_num [p6, p7] at h
    linarith only [h]
  have p9 : (P 9).eval t =
      (12155*t^9 - 25740*t^7 + 18018*t^5 - 4620*t^3 + 315*t)/128 := by
    have h := step 8 (by decide) t
    norm_num [p7, p8] at h
    linarith only [h]
  rw [F, p1, p2, p3, p4, p9]
  ring

/- Bernstein form in two separately scaled distances to the endpoints.
The positive scale factors and binomial coefficients are absorbed in c₀,…,c₉.
The identities below are checked by ring over integers, without rounding. -/
private def bern (x y c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) : ℝ :=
  c₀*y^9 + c₁*x*y^8 + c₂*x^2*y^7 + c₃*x^3*y^6 + c₄*x^4*y^5 +
  c₅*x^5*y^4 + c₆*x^6*y^3 + c₇*x^7*y^2 + c₈*x^8*y + c₉*x^9

private theorem bern_pos {x y c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x + y)
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) (h₄ : 0 < c₄)
    (h₅ : 0 < c₅) (h₆ : 0 < c₆) (h₇ : 0 < c₇) (h₈ : 0 < c₈) (h₉ : 0 < c₉) :
    0 < bern x y c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ := by
  unfold bern
  rcases hx.eq_or_lt with he | hp
  · have : 0 < y := by linarith only [he, hs]
    positivity
  · positivity

set_option maxHeartbeats 1500000 in
private theorem neg1 (t : ℝ) (hl : -29 / 41 ≤ t) (hr : t ≤ -5 / 12) :
    F t < 0 := by
  have h : 0 < bern (41*t + 29) (-5 - 12*t)
        161497827973760 95331511950484352 151145735362943808 96332772127330368 31913637163583840
        5847745755662160 569667765845304 24299573809536 182033684721 3162743505 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (41*t + 29) (-5 - 12*t)
        161497827973760 95331511950484352 151145735362943808 96332772127330368 31913637163583840
        5847745755662160 569667765845304 24299573809536 182033684721 3162743505 =
      290965583252669646464 * (-F t) := by
    rw [bern, F_formula]
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem neg2 (t : ℝ) (hl : -5 / 12 ≤ t) (hr : t ≤ -1 / 8) :
    F t < 0 := by
  have h : 0 < bern (12*t + 5) (-1 - 8*t)
        34790178555 26139454839 8292855486060 36151679317068 63123948799338
        57532268014690 29688288987196 8694844058940 1340134402547 84113150367 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (12*t + 5) (-1 - 8*t)
        34790178555 26139454839 8292855486060 36151679317068 63123948799338
        57532268014690 29688288987196 8694844058940 1340134402547 84113150367 =
      1354042362036224 * (-F t) := by
    rw [bern, F_formula]
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem neg3 (t : ℝ) (hl : -1 / 8 ≤ t) (hr : t ≤ 1 / 20) :
    F t < 0 := by
  have h : 0 < bern (8*t + 1) (1 - 20*t)
        84113150367 1687939010665 14259717788828 65579428695060 176593015635330
        276189365902590 227764033585900 71797116352100 2115780978775 10205965173025 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (8*t + 1) (1 - 20*t)
        84113150367 1687939010665 14259717788828 65579428695060 176593015635330
        276189365902590 227764033585900 71797116352100 2115780978775 10205965173025 =
      1354042362036224 * (-F t) := by
    rw [bern, F_formula]
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem neg4 (t : ℝ) (hl : 1 / 20 ≤ t) (hr : t ≤ 1 / 2) :
    F t < 0 := by
  have h : 0 < bern (20*t - 1) (1 - 2*t)
        10205965173025 31444743141225 72649254734100 47863723952100 14433489789390
        2301757106670 198806879460 8700767892 151627545 6193 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (20*t - 1) (1 - 2*t)
        10205965173025 31444743141225 72649254734100 47863723952100 14433489789390
        2301757106670 198806879460 8700767892 151627545 6193 =
      25389989167104 * (-F t) := by
    rw [bern, F_formula]
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem cap1 (t : ℝ) (hl : 12 / 17 ≤ t) (hr : t ≤ 9 / 10) :
    F (-t) < 270 := by
  have h : 0 < bern (17*t - 12) (9 - 10*t)
        4105337481442756 21239384823038583 48302526392017632 63159219160718100 52099351614981720
        27957196908813690 9688239968887200 2071412969037300 245337720531300 12184075600775 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (17*t - 12) (9 - 10*t)
        4105337481442756 21239384823038583 48302526392017632 63159219160718100 52099351614981720
        27957196908813690 9688239968887200 2071412969037300 245337720531300 12184075600775 =
      5940670003449984 * (270 - F (-t)) := by
    rw [bern, F_formula]
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem cap2 (t : ℝ) (hl : 9 / 10 ≤ t) (hr : t ≤ 12 / 13) :
    F (-t) < 270 := by
  have h : 0 < bern (10*t - 9) (12 - 13*t)
        12184075600775 137197196907300 685591946097300 1995365153493600 3727181216923290
        4633406715089880 3833070373516020 2034645486595488 628768805561559 86181868132100 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (10*t - 9) (12 - 13*t)
        12184075600775 137197196907300 685591946097300 1995365153493600 3727181216923290
        4633406715089880 3833070373516020 2034645486595488 628768805561559 86181868132100 =
      2519424 * (270 - F (-t)) := by
    rw [bern, F_formula]
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem cap3 (t : ℝ) (hl : 12 / 13 ≤ t) (hr : t ≤ 1) :
    F (-t) < 270 := by
  have h : 0 < bern (13*t - 12) (1 - 1*t)
        86181868132100 48956002542447 11893588317624 1599940741672 128419329584
        6122559520 158859904 1681088 1024 128 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (13*t - 12) (1 - 1*t)
        86181868132100 48956002542447 11893588317624 1599940741672 128419329584
        6122559520 158859904 1681088 1024 128 =
      128 * (270 - F (-t)) := by
    rw [bern, F_formula]
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem pair1 (t : ℝ) (hl : 12 / 17 ≤ t) (hr : t ≤ 9 / 10) :
    F (-t) < q₂ t := by
  have h : 0 < bern (17*t - 12) (9 - 10*t)
        2506075519340 153370829037821 649717448925344 1183868144452700 1171381977047240
        670426666671230 217993610962400 36199629679100 2323240177100 50691866925 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (17*t - 12) (9 - 10*t)
        2506075519340 153370829037821 649717448925344 1183868144452700 1171381977047240
        670426666671230 217993610962400 36199629679100 2323240177100 50691866925 =
      1980223334483328 * (q₂ t - F (-t)) := by
    rw [bern, F_formula]; unfold q₂
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem pair2 (t : ℝ) (hl : 9 / 10 ≤ t) (hr : t ≤ 12 / 13) :
    F (-t) < q₂ t := by
  have h : 0 < bern (10*t - 9) (12 - 13*t)
        50691866925 452398969100 1702488699100 3474549831200 4101265374430
        2759834309960 1036273305340 361274921696 240469616413 83177019692 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (10*t - 9) (12 - 13*t)
        50691866925 452398969100 1702488699100 3474549831200 4101265374430
        2759834309960 1036273305340 361274921696 240469616413 83177019692 =
      839808 * (q₂ t - F (-t)) := by
    rw [bern, F_formula]; unfold q₂
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem pair3 (t : ℝ) (hl : 12 / 13 ≤ t) (hr : t ≤ 1) :
    F (-t) < q₂ t := by
  have h : 0 < bern (13*t - 12) (1 - 1*t)
        249531059076 508123560815 477296899768 194041282344 42332362800
        5504446752 442628480 21685696 595328 7040 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (13*t - 12) (1 - 1*t)
        249531059076 508123560815 477296899768 194041282344 42332362800
        5504446752 442628480 21685696 595328 7040 =
      128 * (q₂ t - F (-t)) := by
    rw [bern, F_formula]; unfold q₂
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem triple1 (t : ℝ) (hl : 12 / 17 ≤ t) (hr : t ≤ 9 / 10) :
    F (-t) < q₃ t := by
  have h : 0 < bern (17*t - 12) (9 - 10*t)
        11247384418244 693964979607543 2894327298078432 5241561665678100 5219917520901720
        3063382419213690 1055260256887200 199244009037300 17625720531300 600075600775 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (17*t - 12) (9 - 10*t)
        11247384418244 693964979607543 2894327298078432 5241561665678100 5219917520901720
        3063382419213690 1055260256887200 199244009037300 17625720531300 600075600775 =
      5940670003449984 * (q₃ t - F (-t)) := by
    rw [bern, F_formula]; unfold q₃
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem triple2 (t : ℝ) (hl : 9 / 10 ≤ t) (hr : t ≤ 12 / 13) :
    F (-t) < q₃ t := by
  have h : 0 < bern (10*t - 9) (12 - 13*t)
        600075600775 6253196907300 28706186097300 76170785493600 128756423323290
        143900137169880 106559046796020 50636291510688 14122175212119 1783606802692 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (10*t - 9) (12 - 13*t)
        600075600775 6253196907300 28706186097300 76170785493600 128756423323290
        143900137169880 106559046796020 50636291510688 14122175212119 1783606802692 =
      2519424 * (q₃ t - F (-t)) := by
    rw [bern, F_formula]; unfold q₃
    ring
  rw [eq] at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
private theorem triple3 (t : ℝ) (hl : 12 / 13 ≤ t) (hr : t ≤ 1) :
    F (-t) < q₃ t := by
  have h : 0 < bern (13*t - 12) (1 - 1*t)
        1783606802692 643428670703 207637190072 85076269096 22229918256
        3337266464 297517696 15711424 456192 5632 := by
    apply bern_pos
    · linarith
    · linarith
    · linarith
    all_goals norm_num
  have eq : bern (13*t - 12) (1 - 1*t)
        1783606802692 643428670703 207637190072 85076269096 22229918256
        3337266464 297517696 15711424 456192 5632 =
      128 * (q₃ t - F (-t)) := by
    rw [bern, F_formula]; unfold q₃
    ring
  rw [eq] at h
  linarith only [h]

private theorem halfRoot : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  apply (div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).2
  linarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem F_neg {t : ℝ} (hl : -(1 / Real.sqrt 2) ≤ t) (hr : t ≤ 1 / 2) : F t < 0 := by
  have h : Real.sqrt 2 < 58 / 41 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [halfRoot] at hl
  rcases le_total t (-5 / 12) with h₁ | h₁
  · exact neg1 t (by linarith) h₁
  rcases le_total t (-1 / 8) with h₂ | h₂
  · exact neg2 t h₁ h₂
  rcases le_total t (1 / 20) with h₃ | h₃
  · exact neg3 t h₂ h₃
  exact neg4 t h₃ hr

theorem F_left {a : ℝ} (hl : 1 / Real.sqrt 2 ≤ a) (hr : a ≤ 1) :
    F (-a) < 270 ∧ F (-a) < q₂ a ∧ F (-a) < q₃ a := by
  have h : 24 / 17 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [halfRoot] at hl
  have lo : 12 / 17 ≤ a := by linarith
  rcases le_total a (9 / 10) with h₁ | h₁
  · exact ⟨cap1 a lo h₁, pair1 a lo h₁, triple1 a lo h₁⟩
  rcases le_total a (12 / 13) with h₂ | h₂
  · exact ⟨cap2 a h₁ h₂, pair2 a h₁ h₂, triple2 a h₁ h₂⟩
  exact ⟨cap3 a h₂ hr, pair3 a h₂ hr, triple3 a h₂ hr⟩

private theorem root2_lower : 1.4142 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
private theorem root6_lower : 2.4494 < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)

theorem pairs :
    q₂ (1 / Real.sqrt 2) + q₂ (1 / Real.sqrt 2) < 270 ∧
    q₂ ((Real.sqrt 6 + Real.sqrt 2) / 4) + q₂ (1 / Real.sqrt 2) < 270 ∧
    q₂ (Real.sqrt 3 / 2) + q₂ (Real.sqrt 3 / 2) < 270 := by
  have l : 1.732 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u : Real.sqrt 3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h₆ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have cross : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (6 : ℝ)*2 = 2^2*3 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [halfRoot]
  unfold q₂
  refine ⟨?_, ?_, ?_⟩
  · refine lt_trans (b := 2) ?_ (by norm_num)
    linarith only [h₂, root2_lower]
  · linarith only [h₂, h₆, cross, root2_lower, root6_lower, u]
  · linarith only [h₃, l]

theorem triples :
    q₃ (1 / Real.sqrt 2) + q₃ (1 / Real.sqrt 2) + q₃ (1 / Real.sqrt 2) < 270 ∧
    q₃ (2 * Real.sqrt 2 / 3) + q₃ (1 / Real.sqrt 2) + q₃ (1 / Real.sqrt 2) < 270 ∧
    q₃ (Real.sqrt (2 / 3)) + q₃ (Real.sqrt (2 / 3)) + q₃ (Real.sqrt (2 / 3)) < 270 := by
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₆ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  have h : Real.sqrt (2 / 3) = Real.sqrt 6 / 3 := by
    rw [show (2 : ℝ)/3 = 6 / 3^2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [halfRoot, h]
  unfold q₃
  refine ⟨?_, ?_, ?_⟩
  · refine lt_trans (b := 4) ?_ (by norm_num)
    linarith only [h₂, root2_lower]
  · refine lt_trans (b := 236) ?_ (by norm_num)
    linarith only [h₂, root2_lower]
  · refine lt_trans (b := 269) ?_ (by norm_num)
    linarith only [h₆, root6_lower]

/-- geo.packing.space-polynomial.proof, all three parts. -/
theorem certificate :
    F 1 = 1095 ∧
    (∀ t : ℝ, F t = (546975*t^9 - 1158300*t^7 + 810810*t^5 + 117040*t^4 -
      149660*t^3 - 29664*t^2 + 3039*t - 80) / 128) ∧
    (∀ t : ℝ, -(1 / Real.sqrt 2) ≤ t → t ≤ 1 / 2 → F t < 0) ∧
    (∀ a : ℝ, 1 / Real.sqrt 2 ≤ a → a ≤ 1 →
      F (-a) < 270 ∧ F (-a) < q₂ a ∧ F (-a) < q₃ a) ∧
    (q₂ (1 / Real.sqrt 2) + q₂ (1 / Real.sqrt 2) < 270 ∧
      q₂ ((Real.sqrt 6 + Real.sqrt 2) / 4) + q₂ (1 / Real.sqrt 2) < 270 ∧
      q₂ (Real.sqrt 3 / 2) + q₂ (Real.sqrt 3 / 2) < 270) ∧
    (q₃ (1 / Real.sqrt 2) + q₃ (1 / Real.sqrt 2) + q₃ (1 / Real.sqrt 2) < 270 ∧
      q₃ (2 * Real.sqrt 2 / 3) + q₃ (1 / Real.sqrt 2) + q₃ (1 / Real.sqrt 2) < 270 ∧
      q₃ (Real.sqrt (2 / 3)) + q₃ (Real.sqrt (2 / 3)) + q₃ (Real.sqrt (2 / 3)) < 270) :=
  ⟨F_one, F_formula, fun _ => F_neg, fun _ => F_left, pairs, triples⟩

end
end Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Space
