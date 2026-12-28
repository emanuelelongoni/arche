import Arche.Lessons.VectorFields.Rotation

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Product
open Arche.Lessons.VectorFields.Rotation Complex Set
open scoped Real ComplexConjugate
noncomputable section

def e (t : ℝ) := exp (t * I)
lemma positive : 0 ≤ 2 * π := by positivity
lemma monoRot (f g : ℝ → ℂ) (cf : Continuous f) (cg : Continuous g)
    (hf : f 0 = f (2*π)) (hg : g 0 = g (2*π))
    (lt : ∀ t, ‖g t‖ < ‖f t‖) :
    rot (fun t => f t + g t) 0 (2*π) = rot f 0 (2*π) := by
  let H (p : ℝ × ℝ) := f p.2 + p.1 * g p.2
  have nz : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc 0 (2*π), H p ≠ 0 := by
    rintro ⟨u,t⟩ ⟨⟨h,k⟩,_⟩ he
    have he' : f t = -(u * g t) := eq_neg_of_add_eq_zero_left he
    have l := lt t
    rw [he',norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h] at l
    exact l.not_ge (mul_le_of_le_one_left (norm_nonneg _) k)
  have he := rot_homotopy positive (H := H) (by unfold H; fun_prop) nz
    (fun u _ => by dsimp only [H]; rw [hf,hg])
  simpa [H] using he.symm

lemma factor {a b : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : dist b a ≠ r) :
    circ (fun z => z-b) a r = if dist b a ≤ r then 1 else 0 := by
  let f (t : ℝ) := (r:ℂ)*e t
  have cf : Continuous f := by unfold f e; fun_prop
  have cl : f 0 = f (2*π) := by unfold f e; rw [exp_closed]
  have n (t) : ‖f t‖ = r := by simp [f,e,abs_of_nonneg hr]
  have m : ‖a-b‖ = dist b a := by rw [dist_comm,dist_eq_norm]
  split_ifs with k
  · have u := lt_of_le_of_ne k h
    have rp := lt_of_le_of_lt dist_nonneg u
    unfold circ
    rw [show (fun t : ℝ => a + r*exp (t*I) - b) = fun t => f t + (a-b) by
          funext t; unfold f e; ring,
        monoRot f _ cf continuous_const cl rfl (by intro t; rw [m,n]; exact u)]
    unfold f e
    rw [rot_const_mul positive (by exact_mod_cast rp.ne' : (r:ℂ) ≠ 0) (by fun_prop)
      (fun _ _ => exp_ne_zero _)]
    simpa [Real.pi_ne_zero] using rot_exp positive 1
  · unfold circ
    rw [show (fun t : ℝ => a + r*exp (t*I) - b) = fun t => (a-b) + f t by
          funext t; unfold f e; ring,
        monoRot _ f continuous_const cf rfl cl (by intro t; rw [m,n]; exact lt_of_not_ge k)]
    exact rot_const positive (norm_pos_iff.mp (m.symm ▸ (hr.trans_lt (lt_of_not_ge k))))

open Classical in
lemma prodRot {ι : Type} (s : Finset ι) (b : ι → ℂ) {a : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, dist (b i) a ≠ r) :
    let f := fun t : ℝ => ∏ i ∈ s, (a + r * exp (t * I) - b i)
    Continuous f ∧ (∀ t, f t ≠ 0) ∧
    rot f 0 (2*π) = ↑(s.filter (fun i => dist (b i) a ≤ r)).card := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty,Nat.cast_zero]
    exact ⟨continuous_const, fun _ => one_ne_zero,rot_const positive one_ne_zero⟩
  | @insert i s hi ih =>
    obtain ⟨cf,nf,rf⟩ := ih
    have nz (t : ℝ) : a + r * exp (t * I) - b i ≠ 0 := by
      intro eq
      apply h i
      rw [← sub_eq_zero.mp eq,dist_eq_norm,add_sub_cancel_left]
      simp [abs_of_nonneg hr]
    simp only [Finset.prod_insert hi]
    refine ⟨(by fun_prop),fun t => mul_ne_zero (nz t) (nf t),?_⟩
    rw [rot_mul positive (by fun_prop) (fun t _ => nz t) cf.continuousOn (fun t _ => nf t),
      rf, show rot (fun t : ℝ => a + r * exp (t * I) - b i) 0 (2*π) = _ from factor hr (h i),
      Finset.filter_insert]
    split <;> simp [hi,add_comm]

open Classical in
theorem certificate {k l : ℕ} (a : Fin k → ℂ) (b : Fin l → ℂ) (z : ℂ) {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ i, dist (a i) z ≠ r) (hb : ∀ j, dist (b j) z ≠ r) :
    circ (fun w => (∏ i, (w-a i)) * conj (∏ j, (w-b j))) z r =
      ((Finset.univ.filter (fun i => dist (a i) z ≤ r)).card : ℝ) -
      (Finset.univ.filter (fun j => dist (b j) z ≤ r)).card := by
  obtain ⟨ca,na,ra⟩ := prodRot Finset.univ a hr ha
  obtain ⟨cb,nb,rb⟩ := prodRot Finset.univ b hr hb
  unfold circ
  rw [rot_mul (d := fun t : ℝ => conj (∏ i, (z + r * exp (t * I) - b i))) positive ca.continuousOn (fun t _ => na t)
      (Complex.continuous_conj.comp cb).continuousOn (fun t _ => (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (nb t)),
    rot_conj positive cb.continuousOn (fun t _ => nb t),ra,rb,sub_eq_add_neg]

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Product
