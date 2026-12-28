import Mathlib.Analysis.InnerProductSpace.Spectrum

open Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Rooms

abbrev V := Fin 3 → ℝ
def a : V := ![1,1,1]
def b : V := ![1,0,-1]
def c : V := ![1,-2,1]
def start : V := ![12,0,0]
def M (x : V) : V := ![(3*x 0+x 1)/4,(x 0+2*x 1+x 2)/4,(x 1+3*x 2)/4]
def fan (x : V) : V := ![(3*x 0+x 2)/4,(3*x 1+x 0)/4,(3*x 2+x 1)/4]

lemma formula (n : ℕ) : M^[n] start =
    (4:ℝ) • a + (6*(3/4:ℝ)^n) • b + (2*(1/4:ℝ)^n) • c := by
  induction n with
  | zero => ext i; fin_cases i <;> norm_num [start,a,b,c]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    ext i
    fin_cases i <;> norm_num [M,a,b,c,pow_succ] <;> ring

lemma limit : Tendsto (fun n => M^[n] start) atTop (𝓝 (![4,4,4] : V)) := by
  have x := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/4:ℝ)) (by norm_num)
    (by norm_num)).const_mul 6
  have y := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4:ℝ)) (by norm_num)
    (by norm_num)).const_mul 2
  have z := ((tendsto_const_nhds (x := (4:ℝ) • a)).add
    (x.smul (tendsto_const_nhds (x := b)))).add (y.smul (tendsto_const_nhds (x := c)))
  simp only [formula]
  rw [show (![4,4,4] : V) = (4:ℝ) • a by ext i; fin_cases i <;> norm_num [a]]
  simpa only [mul_zero,zero_smul,add_zero] using z

lemma fan_eigen (x : V) (hx : x ≠ 0) (r : ℝ) : fan x = r • x ↔ r = 1 ∧ ∃ t : ℝ, x = t • a := by
  constructor
  · intro h
    let u := 4*r-3
    have e1 : x 0 = u*x 1 := by
      have e := congrFun h 1
      norm_num [fan] at e
      unfold u
      linarith
    have e2 : x 1 = u*x 2 := by
      have e := congrFun h 2
      norm_num [fan] at e
      unfold u
      linarith
    have e0 : x 2 = u*x 0 := by
      have e := congrFun h 0
      norm_num [fan] at e
      unfold u
      linarith
    have nz : x 0 ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at e0
      rw [e0,mul_zero] at e2
      apply hx
      ext i; fin_cases i
      · exact hz
      · exact e2
      · exact e0
    have eq : (u-1)*(u^2+u+1)*x 0 = 0 := by
      linear_combination -e1 - u * e2 - u^2 * e0
    have pos : 0 < u^2+u+1 := by nlinarith [sq_nonneg (u + 1/2)]
    have eu := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right nz)).resolve_right pos.ne')
    rw [eu,one_mul] at e1 e2
    refine ⟨by unfold u at eu; linarith, x 2, ?_⟩
    ext i; fin_cases i <;> simp [a,e1,e2]
  · rintro ⟨rfl,t,rfl⟩
    ext i; fin_cases i <;> norm_num [fan,a] <;> ring

theorem rooms :
    M start = ![9,3,0] ∧ M ![9,3,0] = ![7.5,3.75,0.75] ∧
    M a = a ∧ M b = (3/4:ℝ) • b ∧ M c = (1/4:ℝ) • c ∧
    a ⬝ᵥ b = 0 ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0 ∧
    (∀ n : ℕ, M^[n] start = (4:ℝ) • a + (6*(3/4:ℝ)^n) • b + (2*(1/4:ℝ)^n) • c) ∧
    Tendsto (fun n => M^[n] start) atTop (𝓝 (![4,4,4] : V)) ∧
    (∀ n : ℕ, M^[n] start 0 - M^[n] start 2 = 12*(3/4:ℝ)^n ∧ 0 < 12*(3/4:ℝ)^n) ∧
    12*(3/4:ℝ)^17 < 1/10 ∧
    (∀ x : V, x ≠ 0 → ∀ r : ℝ, fan x = r • x ↔ r = 1 ∧ ∃ t : ℝ, x = t • a) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,formula,limit,?_,by norm_num,fan_eigen⟩
  · ext i; fin_cases i <;> norm_num [M,start]
  · ext i; fin_cases i <;> norm_num [M]
  · ext i; fin_cases i <;> norm_num [M,a]
  · ext i; fin_cases i <;> norm_num [M,b]
  · ext i; fin_cases i <;> norm_num [M,c]
  · norm_num [dotProduct,Fin.sum_univ_succ,a,b]
  · norm_num [dotProduct,Fin.sum_univ_succ,a,c]
  · norm_num [dotProduct,Fin.sum_univ_succ,b,c]
  · intro n
    refine ⟨?_,by positivity⟩
    rw [formula]
    norm_num [a,b,c]
    ring

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Rooms
