import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Fences

abbrev P := ℝ × ℝ
def f (p : P) := p.1^2 + p.2^2
def g (p : P) := 4 - p.1 - p.2
def h (b : ℝ) (p : P) := p.1 - b

def feasible (b : ℝ) (p : P) := g p ≤ 0 ∧ h b p ≤ 0

def prices (b : ℝ) (p : P) (l r : ℝ) :=
  feasible b p ∧ 0 ≤ l ∧ 0 ≤ r ∧ l * g p = 0 ∧ r * h b p = 0 ∧
    fderiv ℝ f p + l • fderiv ℝ g p + r • fderiv ℝ (h b) p = 0

lemma equations (b : ℝ) (p : P) (l r : ℝ) :
    prices b p l r ↔ feasible b p ∧ 0 ≤ l ∧ 0 ≤ r ∧ l*g p = 0 ∧ r*h b p = 0 ∧
      2*p.1 - l + r = 0 ∧ 2*p.2 - l = 0 := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have df : fderiv ℝ f p = (2*p.1) • X + (2*p.2) • Y := by
    simpa [X,Y,two_smul,two_mul] using!
      (((X.hasFDerivAt (x := p)).pow 2).add (Y.hasFDerivAt.pow 2)).fderiv
  have dg : fderiv ℝ g p = -X - Y :=
    (((X.hasFDerivAt (x := p)).const_sub 4).sub Y.hasFDerivAt).fderiv
  have dh : fderiv ℝ (h b) p = X := ((X.hasFDerivAt (x := p)).sub_const b).fderiv
  rw [prices,df,dg,dh]
  simp only [and_congr_right_iff]
  intro _ _ _ _ _
  constructor
  · intro e
    have a := DFunLike.congr_fun e (1,0)
    have c := DFunLike.congr_fun e (0,1)
    simp [X,Y] at a c
    constructor <;> linarith
  · rintro ⟨a,c⟩
    apply ContinuousLinearMap.ext; intro v
    simp [X,Y]
    linear_combination v.1 * a + v.2 * c

lemma least {b l r : ℝ} {p : P} (hp : prices b p l r) :
    ∀ q, feasible b q → f p ≤ f q ∧ (f p = f q → p = q) := by
  obtain ⟨_,hl,hr,lg,rh,a,c⟩ := (equations b p l r).mp hp
  intro q hq
  have gl := mul_nonpos_of_nonneg_of_nonpos hl hq.1
  have hh := mul_nonpos_of_nonneg_of_nonpos hr hq.2
  have eq : f q - f p + l*g q + r*h b q = (p.1-q.1)^2 + (p.2-q.2)^2 := by
    unfold f g h at *
    linear_combination (q.1-p.1)*a + (q.2-p.2)*c + lg + rh
  have x := sq_nonneg (p.1-q.1)
  have y := sq_nonneg (p.2-q.2)
  refine ⟨by linarith,fun e => Prod.ext ?_ ?_⟩ <;> nlinarith

def answer (b : ℝ) (p : P) (u v : ℝ) :=
  feasible b p ∧ (∀ q, feasible b q → f p ≤ f q ∧ (f p = f q → p = q)) ∧
  ∀ l r, prices b p l r ↔ l = u ∧ r = v

theorem certificate : answer 3 (2,2) 4 0 ∧ ¬ feasible 1 (2,2) ∧ answer 1 (1,3) 6 4 := by
  have first : prices 3 (2,2) 4 0 := by norm_num [equations,feasible,g,h]
  have second : prices 1 (1,3) 6 4 := by norm_num [equations,feasible,g,h]
  refine ⟨⟨first.1,least first,fun l r => ⟨?_,by rintro ⟨rfl,rfl⟩; exact first⟩⟩,
    by norm_num [feasible,h], ⟨second.1,least second,fun l r => ⟨?_,by rintro ⟨rfl,rfl⟩; exact second⟩⟩⟩
  all_goals
    intro hp
    obtain ⟨_,_,_,_,_,a,c⟩ := (equations _ _ _ _).mp hp
    dsimp at a c
    constructor <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Fences
