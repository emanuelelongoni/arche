import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Share
open Set Real
noncomputable section
set_option maxHeartbeats 1500000

-- By Sturm's nodal theorem (ana.ends.tones b), the first tone has a
-- real shape with no interior zeros. v is its flux.
structure First (l : ℝ) (u v : ℝ → ℝ) : Prop where
  left : u 0 = 0
  right : u 1 = 0
  nz : ∀ x ∈ Ioo (0:ℝ) 1, u x ≠ 0
  cu : ContinuousOn u (Icc 0 1)
  cv : ContinuousOn v (Icc 0 1)
  du : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt u (v x / (1/7+x)) x
  dv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v (-l*u x) x

def D (x : ℝ) := 1+3*x

-- Compare with P/D³, whose flux is H/(7D⁴). Rolle applied to
-- the weighted Wronskian gives an exact interior equality.
lemma compareAt {l : ℝ} {u v : ℝ → ℝ} (e : First l u v)
    (P Q H K : ℝ → ℝ) (p0 : P 0 = 0) (p1 : P 1 = 0)
    (dp : ∀ x, HasDerivAt P (Q x) x) (dh : ∀ x, HasDerivAt H (K x) x)
    (flux : ∀ x, H x = (1+7*x)*(Q x*D x-9*P x)) :
    ∃ x ∈ Ioo (0:ℝ) 1, 12*H x - K x*D x = 7*l*P x*(D x)^2 := by
  let W := fun x => (u x * H x - 7 * v x * P x * D x) / (D x)^4
  have cd : Continuous D := by unfold D; fun_prop
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun x => (dp x).continuousAt
  have ch : Continuous H := continuous_iff_continuousAt.mpr fun x => (dh x).continuousAt
  have cw : ContinuousOn W (Icc 0 1) := by
    refine ((e.cu.mul ch.continuousOn).sub (((e.cv.const_smul (7:ℝ)).mul
      cp.continuousOn).mul cd.continuousOn)).div (cd.pow 4).continuousOn ?_
    intro x hx
    have := hx.1
    unfold D
    positivity
  have ends : W 0 = W 1 := by simp [W,e.left,e.right,p0,p1]
  obtain ⟨x,hx,zero⟩ := exists_deriv_eq_zero zero_lt_one cw ends
  have xp := hx.1
  have d : HasDerivAt D 3 x := by
    unfold D
    simpa using (((hasDerivAt_id' x).const_mul 3).const_add 1)
  have dpos : 0 < D x := by unfold D; positivity
  have h := ((((e.du x hx).mul (dh x)).sub ((((e.dv x hx).const_mul 7).mul (dp x)).mul d)).div
    (d.pow 4) (pow_ne_zero 4 dpos.ne')).deriv
  change deriv W x = _ at h
  rw [zero] at h
  have hp : 0 < (1:ℝ)/7+x := by positivity
  have hu := e.nz x hx
  refine ⟨x,hx,?_⟩
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply] at h
  norm_num at h
  rw [flux] at h ⊢
  unfold D at *
  field_simp at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show u x * (12*((1+7*x)*(Q x*(1+3*x)-9*P x)) - K x*(1+3*x) -
    7*l*P x*(1+3*x)^2) = 0 by
      linarith only [h])).resolve_left hu

namespace lower
def P (x : ℝ) := ((0) + x*((200788) + x*((1054337) + x*((1162414) + x*((-3099681) + x*((-543107) + x*((1995161) + x*((-918148) + x*(148236)))))))))
def Q (x : ℝ) := ((200788) + x*((2108674) + x*((3487242) + x*((-12398724) + x*((-2715535) + x*((11970966) + x*((-6427036) + x*(1185888))))))))
def H (x : ℝ) := ((200788) + x*((2309462) + x*((6651853) + x*((-10129107) + x*((-98805646) + x*((-75389722) + x*((72515681) + x*((70874003) + x*((-66599676) + x*(15564780))))))))))
def K (x : ℝ) := ((2309462) + x*((13303706) + x*((-30387321) + x*((-395222584) + x*((-376948610) + x*((435094086) + x*((496118021) + x*((-532797408) + x*(140083020)))))))))

lemma dP (x : ℝ) : HasDerivAt P (Q x) x := by
  unfold P Q
  convert! ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul (hasDerivAt_const x (148236:ℝ)) |>.const_add (-918148:ℝ)) |>.const_add (1995161:ℝ)) |>.const_add (-543107:ℝ)) |>.const_add (-3099681:ℝ)) |>.const_add (1162414:ℝ)) |>.const_add (1054337:ℝ)) |>.const_add (200788:ℝ)) |>.const_add (0:ℝ)) using 1
  simp only [Pi.mul_apply]
  ring

lemma dH (x : ℝ) : HasDerivAt H (K x) x := by
  unfold H K
  convert! ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul (hasDerivAt_const x (15564780:ℝ)) |>.const_add (-66599676:ℝ)) |>.const_add (70874003:ℝ)) |>.const_add (72515681:ℝ)) |>.const_add (-75389722:ℝ)) |>.const_add (-98805646:ℝ)) |>.const_add (-10129107:ℝ)) |>.const_add (6651853:ℝ)) |>.const_add (2309462:ℝ)) |>.const_add (200788:ℝ)) using 1
  simp only [Pi.mul_apply]
  ring
lemma bound {l : ℝ} {u v : ℝ → ℝ} (e : First l u v) : 499/100 < l := by
  obtain ⟨x,hx,eq⟩ := compareAt e P Q H K (by norm_num [P]) (by norm_num [P]) dP dH
    (by intro x; unfold H Q P D; ring)
  have xp := hx.1
  have xp' : 0 < 1-x := sub_pos.mpr hx.2
  have pp : 0 < P x := by
    rw [show P x = 200788*x^1*(1-x)^7 +
        2459853*x^2*(1-x)^6 +
        11704984*x^3*(1-x)^5 +
        25555024*x^4*(1-x)^4 +
        26796629*x^5*(1-x)^3 +
        13423497*x^6*(1-x)^2 +
        2587737*x^7*(1-x)^1 by unfold P; ring]
    positivity
  have dd : 0 < D x := by unfold D; positivity
  have pos : 0 < (1:ℝ)*(100*(12*H x-K x*D x) - 7*499*P x*(D x)^2) := by
    rw [show (1:ℝ)*(100*(12*H x-K x*D x) - 7*499*P x*(D x)^2) =
        9999400*x^0*(1-x)^10 +
        146786716*x^1*(1-x)^9 +
        10037299*x^2*(1-x)^8 +
        10151612*x^3*(1-x)^7 +
        1035208908*x^4*(1-x)^6 +
        9767155*x^5*(1-x)^5 +
        9305449891*x^6*(1-x)^4 +
        14864231939*x^7*(1-x)^3 +
        10212936*x^8*(1-x)^2 +
        10016544*x^9*(1-x)^1 +
        9950400*x^10*(1-x)^0 by unfold P H K D; ring]
    positivity
  rw [eq] at pos
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ P x*(D x)^2 by positivity)
  linarith only [pos]
end lower

namespace upper
def P (x : ℝ) := ((0) + x*((541471) + x*((3028096) + x*((3030742) + x*((-8105125) + x*((-2529844) + x*((6660059) + x*((-3186209) + x*(560810)))))))))
def Q (x : ℝ) := ((541471) + x*((6056192) + x*((9092226) + x*((-32420500) + x*((-12649220) + x*((39960354) + x*((-22303463) + x*(4486480))))))))
def H (x : ℝ) := ((541471) + x*((6597663) + x*((19659500) + x*((-32364934) + x*((-263908095) + x*((-233970875) + x*((211106098) + x*((229711448) + x*((-227824046) + x*(58885050))))))))))
def K (x : ℝ) := ((6597663) + x*((39319000) + x*((-97094802) + x*((-1055632380) + x*((-1169854375) + x*((1266636588) + x*((1607980136) + x*((-1822592368) + x*(529965450)))))))))

lemma dP (x : ℝ) : HasDerivAt P (Q x) x := by
  unfold P Q
  convert! ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul (hasDerivAt_const x (560810:ℝ)) |>.const_add (-3186209:ℝ)) |>.const_add (6660059:ℝ)) |>.const_add (-2529844:ℝ)) |>.const_add (-8105125:ℝ)) |>.const_add (3030742:ℝ)) |>.const_add (3028096:ℝ)) |>.const_add (541471:ℝ)) |>.const_add (0:ℝ)) using 1
  simp only [Pi.mul_apply]
  ring

lemma dH (x : ℝ) : HasDerivAt H (K x) x := by
  unfold H K
  convert! ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).mul (hasDerivAt_const x (58885050:ℝ)) |>.const_add (-227824046:ℝ)) |>.const_add (229711448:ℝ)) |>.const_add (211106098:ℝ)) |>.const_add (-233970875:ℝ)) |>.const_add (-263908095:ℝ)) |>.const_add (-32364934:ℝ)) |>.const_add (19659500:ℝ)) |>.const_add (6597663:ℝ)) |>.const_add (541471:ℝ)) using 1
  simp only [Pi.mul_apply]
  ring
lemma bound {l : ℝ} {u v : ℝ → ℝ} (e : First l u v) : l < 1011/200 := by
  obtain ⟨x,hx,eq⟩ := compareAt e P Q H K (by norm_num [P]) (by norm_num [P]) dP dH
    (by intro x; unfold H Q P D; ring)
  have xp := hx.1
  have xp' : 0 < 1-x := sub_pos.mpr hx.2
  have pp : 0 < P x := by
    rw [show P x = 541471*x^1*(1-x)^7 +
        6818393*x^2*(1-x)^6 +
        32570209*x^3*(1-x)^5 +
        71421510*x^4*(1-x)^4 +
        74870481*x^5*(1-x)^3 +
        37539528*x^6*(1-x)^2 +
        7236460*x^7*(1-x)^1 by unfold P; ring]
    positivity
  have dd : 0 < D x := by unfold D; positivity
  have pos : 0 < (-1:ℝ)*(200*(12*H x-K x*D x) - 7*1011*P x*(D x)^2) := by
    rw [show (-1:ℝ)*(200*(12*H x-K x*D x) - 7*1011*P x*(D x)^2) =
        20002200*x^0*(1-x)^10 +
        20018867*x^1*(1-x)^9 +
        691487397*x^2*(1-x)^8 +
        19454253*x^3*(1-x)^7 +
        8484696190*x^4*(1-x)^6 +
        35659428285*x^5*(1-x)^5 +
        20014672*x^6*(1-x)^4 +
        20177260*x^7*(1-x)^3 +
        62222319456*x^8*(1-x)^2 +
        19827520*x^9*(1-x)^1 +
        20057600*x^10*(1-x)^0 by unfold P H K D; ring]
    positivity
  rw [eq] at pos
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ P x*(D x)^2 by positivity)
  linarith only [pos]
end upper

theorem certificate {l : ℝ} {u v : ℝ → ℝ} (e : First l u v) :
    0.61 < (1/l)/(9/7 - 2/log 8) ∧ (1/l)/(9/7 - 2/log 8) < 0.62 := by
  have hl := lower.bound e
  have hu := upper.bound e
  have ht : log 8 = 3 * log 2 := by rw [show (8:ℝ) = 2^3 by norm_num,log_pow]; norm_num
  have hlog : 0 < log 8 := log_pos (by norm_num)
  have ha : 0.3239 < 9/7 - 2/log 8 ∧ 9/7 - 2/log 8 < 0.3240 := by
    constructor <;> field_simp <;> linarith [log_two_gt_d9,log_two_lt_d9]
  have pos : 0 < l := by linarith
  have apos : 0 < 9/7 - 2/log 8 := by linarith [ha.1]
  rw [lt_div_iff₀ apos,div_lt_iff₀ apos,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor
  · linarith [mul_lt_mul_of_pos_right ha.2 pos]
  · linarith [mul_lt_mul_of_pos_right ha.1 pos]
end
end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Share
