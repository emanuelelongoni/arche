import Mathlib

open Real Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Meeting

def t₀ := sqrt (7/3)
def c₀ := 7*t₀ - t₀^3
def gap (u : ℝ) := 3*t₀*u^2+u^3

private lemma pos : 0 < t₀ := by unfold t₀; positivity
private lemma sq0 : t₀^2 = 7/3 := sq_sqrt (by norm_num)

private lemma shift (u : ℝ) : c₀ - (7*(t₀+u) - (t₀+u)^3) = gap u := by
  unfold c₀ gap
  linear_combination 3*u*sq0

private lemma one (c : ℝ) (hc : c₀ < c) : ∃! t : ℝ, t^3-7*t+c = 0 := by
  have h := pos
  have factor (x : ℝ) : x^3 - 7*x + c = (x-t₀)^2*(x+2*t₀) + (c-c₀) := by
    unfold c₀
    linear_combination 3*(x-t₀)*sq0
  have left (x : ℝ) (hx : x^3 - 7*x + c = 0) : x < -2*t₀ := by
    rw [factor] at hx
    by_contra! he
    linarith [mul_nonneg (sq_nonneg (x-t₀)) (show 0 ≤ x+2*t₀ by linarith)]
  let L := -2*t₀ - (c-c₀) - 1
  have L0 : L ≤ t₀ := by unfold L; linarith
  have lo : L^3 - 7*L + c ≤ 0 := by
    rw [factor]
    have le : 1 ≤ (L-t₀)^2 := by
      have : L-t₀ ≤ -1 := by unfold L; linarith
      nlinarith
    have e : L+2*t₀ = -(c-c₀+1) := by unfold L; ring
    rw [e]
    nlinarith
  have hi : 0 ≤ t₀^3 - 7*t₀ + c := by rw [factor]; simp; linarith
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc L0
    (show ContinuousOn (fun x : ℝ => x^3-7*x+c) _ by fun_prop) (show (0:ℝ) ∈ _ from ⟨lo,hi⟩)
  refine ⟨x,hx,?_⟩
  intro y hy
  have lx := left x hx
  have ly := left y hy
  have p : 0 < y^2 + y*x + x^2 - 7 := by
    nlinarith [sq0, mul_neg_of_neg_of_pos (show x + 2*t₀ < 0 by linarith) h,
      mul_pos_of_neg_of_neg (show y < 0 by linarith) (show x < 0 by linarith),
      sq_nonneg (x + 2*t₀), sq_nonneg y]
  change x^3-7*x+c = 0 at hx
  have e : (y-x)*(y^2+y*x+x^2-7) = 0 := by linear_combination hy - hx
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right p.ne')

private lemma positiveSol (e : ℝ) (he : 0 < e) : ∃! u, 0 < u ∧ gap u = e := by
  have h := pos
  have hi : e ≤ gap (e+1) := by
    unfold gap
    nlinarith [mul_nonneg h.le (sq_nonneg (e+1)), sq_nonneg e, pow_pos he 3]
  have c : Continuous gap := by unfold gap; fun_prop
  obtain ⟨x,hx,hg⟩ := intermediate_value_Icc (show 0 ≤ e+1 by linarith)
    c.continuousOn (show e ∈ Icc (gap 0) (gap (e+1)) from ⟨by simpa [gap] using he.le,hi⟩)
  have xp : 0 < x := lt_of_le_of_ne hx.1 (by intro h; rw [← h] at hg; simp [gap] at hg; linarith)
  refine ⟨x,⟨xp,hg⟩,?_⟩
  rintro y ⟨yp,yg⟩
  have eq := yg.trans hg.symm
  unfold gap at eq
  have z : (y-x)*(3*t₀*(y+x)+y^2+y*x+x^2) = 0 := by linear_combination eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by positivity))

theorem certificate :
    c₀ = (14/3)*t₀ ∧ (∀ u, c₀ - (7*(t₀+u) - (t₀+u)^3) = gap u) ∧
    (∀ c > c₀, ∃! t : ℝ, t^3-7*t+c = 0) ∧
    (∀ e > 0, ∃! u, 0 < u ∧ gap u = e) ∧
    ∀ u : ℝ → ℝ, (∀ᶠ e in 𝓝[>] 0, 0 < u e ∧ gap (u e) = e) →
      Tendsto u (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun e => u e / sqrt (e/(3*t₀))) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨?_,shift,one,positiveSol,?_⟩
  · unfold c₀
    linear_combination -t₀*sq0
  intro u hu
  have p := pos
  have lim : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have top : Tendsto (fun e : ℝ => sqrt (e/(3*t₀))) (𝓝[>] 0) (𝓝 0) := by
      have id0 : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (id0.div_const (3*t₀)).sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
      (hu.mono fun _ h => h.1.le) ?_
    filter_upwards [hu] with e he
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    have e0 := he.2
    unfold gap at e0
    nlinarith [pow_pos he.1 3]
  refine ⟨lim,?_⟩
  have q : Tendsto (fun e => sqrt (3*t₀/(3*t₀+u e))) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_self (show 3*t₀ ≠ 0 by positivity)] using
      ((tendsto_const_nhds (x := 3*t₀)).div (lim.const_add (3*t₀)) (by positivity)).sqrt
  refine q.congr' ?_
  filter_upwards [hu] with e he
  obtain ⟨up,eq⟩ := he
  have ef : e = (u e)^2 * (3*t₀+u e) := by unfold gap at eq; linarith
  have ep : 0 < e := by linarith [show 0 < (u e)^2 * (3*t₀+u e) by positivity]
  refine (pow_left_inj₀ ?_ ?_ (by decide : (2:ℕ) ≠ 0)).mp ?_ <;> try positivity
  rw [sq_sqrt (by positivity), div_pow, sq_sqrt (by positivity)]
  field_simp
  nlinarith

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Meeting
