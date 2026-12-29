import Arche.Lessons.FourierSeries.Bessel

open Arche.Lessons.FourierSeries.Bessel Complex
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays2.Distances

def first : Finset ℤ := {-1,0,1}
def second : Finset ℤ := insert (-2) (insert 2 first)

def S₁ (f : F) := poly first (a f)
def S₂ (f : F) := poly second (a f)

lemma least (f : F) (s : Finset ℤ) :
    IsLeast (Set.range (fun c => ‖L (f - poly s c)‖ ^ 2))
      (‖L f‖ ^ 2 - ∑ i ∈ s, ‖a f i‖ ^ 2) := by
  constructor
  · refine ⟨a f,?_⟩
    dsimp only
    rw [squares]
    simp
  · rintro _ ⟨c,rfl⟩
    dsimp only
    rw [squares]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem distance_from_f (f : F) (h : ‖L f‖ ^ 2 = 10) (h0 : a f 0 = 1)
    (h1 : a f 1 = 2*I) (hm : a f (-1) = -2*I) :
    IsLeast (Set.range (fun c => ‖L (f - poly {0} c)‖ ^ 2)) 9 ∧
    IsLeast (Set.range (fun c => ‖L (f - poly {1} c)‖ ^ 2)) 6 ∧
    IsLeast (Set.range (fun c => ‖L (f - poly first c)‖ ^ 2)) 1 := by
  have p := least f {0}
  have q := least f {1}
  have r := least f first
  norm_num [first,h,h0,h1,hm,norm_mul] at p q r
  exact ⟨p,q,r⟩

lemma share (s : Finset ℤ) (c : ℤ → ℂ) {i : ℤ} (hi : i ∈ s) :
    a (poly s c) i = c i := by
  rw [← coord]
  simp only [poly,map_sum,map_smul,inner_sum,inner_smul_right,orth]
  simp [hi]

lemma improve (f : F) : ‖L (f - S₂ f)‖ ≤ ‖L (f - S₁ f)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [S₂,S₁,squares,squares]
  simp [second,first]
  nlinarith [sq_nonneg ‖a f (-2)‖,sq_nonneg ‖a f 2‖]

def exampleF : F := (1/2:ℂ) • (e 2 + e (-2) + e 3 + e (-3))

lemma half (k : ℤ) : e k ((1/2:ℝ) : T) = (-1:ℂ)^k := by
  rw [e,AddCircle.fourier_coe_apply]
  push_cast
  rw [show 2*(Real.pi:ℂ)*I*k*(1/2)/1 = k*(Real.pi*I) by ring,
    Complex.exp_intCast_mul,Complex.exp_pi_mul_I]

lemma worse : ∃ f : F, ∃ t : T, ‖f t - S₁ f t‖ < ‖f t - S₂ f t‖ := by
  have coeff (k : ℤ) : a exampleF k = (1/2:ℂ) *
      (((if k = 2 then 1 else 0) + (if k = -2 then 1 else 0)) +
      (if k = 3 then 1 else 0) + (if k = -3 then 1 else 0)) := by
    rw [← coord]
    simp only [exampleF,map_smul,map_add,inner_smul_right,inner_add_right,orth]
  refine ⟨exampleF,((1/2:ℝ) : T),?_⟩
  have value : exampleF ((1/2:ℝ) : T) = 0 := by
    simp only [exampleF,add_apply,smul_apply,smul_eq_mul,half]
    norm_num
  have p : S₁ exampleF = 0 := by norm_num [S₁,poly,first,coeff]; ext; simp
  have q : S₂ exampleF = (1/2:ℂ) • e (-2) + (1/2:ℂ) • e 2 := by
    norm_num [S₂,poly,second,first,coeff]; ext; simp
  rw [p,q,value]
  simp only [add_apply,smul_apply,smul_eq_mul,half]
  norm_num

theorem one_more_wave :
    (∀ f : F, a (S₁ f) 1 = a f 1 ∧ a (S₂ f) 1 = a f 1) ∧
    (∀ f : F, ‖L (f - S₂ f)‖ ≤ ‖L (f - S₁ f)‖) ∧
    (∃ f : F, ‖L (f - S₂ f)‖ = ‖L (f - S₁ f)‖) ∧
    (∃ f : F, ∃ t : T, ‖f t - S₁ f t‖ < ‖f t - S₂ f t‖) := by
  refine ⟨fun f => ⟨share first _ (by decide),share second _ (by decide)⟩,
    improve,⟨0,?_⟩,worse⟩
  have h (k : ℤ) : a 0 k = 0 := by rw [← coord]; simp
  simp [S₁,S₂,poly,h]

end Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays2.Distances
