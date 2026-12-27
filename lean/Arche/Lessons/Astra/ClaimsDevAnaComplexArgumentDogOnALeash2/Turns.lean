import Mathlib

open Complex
open scoped Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash2.Turns

local instance : ContractibleSpace unitInterval :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩

local instance : LocallyPathConnectedSpace unitInterval :=
  (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace ℝ

def HasTurns (f : unitInterval → ℂ) (n : ℤ) : Prop :=
  ∃ g : unitInterval → ℂ, Continuous g ∧ (∀ t, exp (g t) = f t) ∧
    g 1 - g 0 = n * (2 * π * I)

variable {f d w : unitInterval → ℂ} {n m : ℤ}

lemma exists_turns (hc : Continuous f) (he : f 1 = f 0) (hz : ∀ t, f t ≠ 0) :
    ∃ n, HasTurns f n := by
  let F : C(unitInterval,ℂ) := ⟨f,hc⟩
  obtain ⟨g,⟨_,hg⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (exp_log (hz 0)) (fun p => hz p)
  have e (t) : exp (g t) = f t := congrFun hg t
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp (show exp (g 1) = exp (g 0) by rw [e,e,he])
  exact ⟨n,g,g.continuous,e,by rw [hn]; ring⟩

lemma unique (a : HasTurns f n) (b : HasTurns f m) : n = m := by
  obtain ⟨g,cg,eg,dg⟩ := a
  obtain ⟨h,ch,eh,dh⟩ := b
  let F : C(unitInterval,ℂ) := ⟨fun _ => 1,continuous_const⟩
  let K : C(unitInterval,ℂ) := ⟨fun t => g t - h t,cg.sub ch⟩
  have eq (t) : exp (K t) = F t := by
    change exp (g t - h t) = 1
    rw [exp_sub,← show exp (h t) = exp (g t) by rw [eh,eg],div_self (exp_ne_zero _)]
  let L : C(unitInterval,ℂ) := ⟨fun _ => K 0,continuous_const⟩
  have iden : K = L := (Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (eq 0) (fun _ => one_ne_zero)).unique ⟨rfl,funext eq⟩ ⟨rfl,funext fun _ => eq 0⟩
  have d : g 1 - h 1 = g 0 - h 0 := DFunLike.congr_fun iden 1
  have eq' : (n:ℂ) * (2 * π * I) = m * (2 * π * I) := by rw [← dg,← dh]; linear_combination d
  exact_mod_cast mul_right_cancel₀ (by simp [Real.pi_ne_zero] : (2 * π * I : ℂ) ≠ 0) eq'

lemma close (d w : unitInterval → ℂ) (cd : Continuous d) (cw : Continuous w)
    (ed : d 1 = d 0) (ew : w 1 = w 0) (h : ∀ t, ‖w t - d t‖ < ‖d t‖)
    (hd : HasTurns d n) : HasTurns w n := by
  have nz t := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) (h t))
  let r (t) := w t / d t
  have cr : Continuous r := cw.div cd nz
  have sr (t) : r t ∈ slitPlane := by
    have a : ‖(w t - d t) / d t‖ < 1 := by
      rw [norm_div,div_lt_one (norm_pos_iff.mpr (nz t))]
      exact h t
    have e := mem_slitPlane_of_norm_lt_one a
    rwa [sub_div,div_self (nz t),add_sub_cancel] at e
  obtain ⟨g,cg,eg,dg⟩ := hd
  refine ⟨fun t => g t + log (r t),cg.add (cr.clog sr),?_,?_⟩
  · intro t
    rw [exp_add,eg,exp_log (slitPlane_ne_zero (sr t))]
    exact mul_div_cancel₀ _ (nz t)
  · have e : r 1 = r 0 := by unfold r; rw [ew,ed]
    dsimp only; rw [e,← dg]; ring

theorem leash_and_dog (w d : unitInterval → ℂ) (cw : Continuous w) (cd : Continuous d)
    (ew : w 1 = w 0) (ed : d 1 = d 0) (h : ∀ t, ‖w t - d t‖ < ‖d t‖) :
    ∃! n, HasTurns d n ∧ HasTurns w n := by
  obtain ⟨n,hd⟩ := exists_turns cd ed (fun t => norm_pos_iff.mp
    (lt_of_le_of_lt (norm_nonneg _) (h t)))
  exact ⟨n,⟨hd,close d w cd cw ed ew h hd⟩,fun _ b => unique b.1 hd⟩

lemma product (a : HasTurns f n) (b : HasTurns d m) :
    HasTurns (fun t => f t * d t) (n+m) := by
  obtain ⟨g,cg,eg,dg⟩ := a
  obtain ⟨h,ch,eh,dh⟩ := b
  refine ⟨fun t => g t + h t,cg.add ch,fun t => by rw [exp_add,eg,eh],?_⟩
  dsimp only
  rw [Int.cast_add,add_mul,← dg,← dh]
  ring

lemma constant (c : ℂ) (hc : c ≠ 0) : HasTurns (fun _ => c) 0 :=
  ⟨fun _ => log c,continuous_const,fun _ => exp_log hc,by simp⟩

def z (t : unitInterval) := exp ((t:ℝ) * (2*π*I))

lemma ca : Continuous (fun t : unitInterval => (t:ℝ) * (2*π*I)) :=
  (Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const

@[fun_prop] lemma cz : Continuous z := Complex.continuous_exp.comp ca

lemma ez : z 1 = z 0 := by simp [z,exp_two_pi_mul_I]
lemma nz (t : unitInterval) : ‖z t‖ = 1 := by simp [z,norm_exp]

lemma orbit (k : ℕ) : HasTurns (fun t => z t ^ k) k := by
  refine ⟨fun t => k * ((t:ℝ) * (2*π*I)), continuous_const.mul ca,fun t => exp_natCast_mul k _,?_⟩
  simp

lemma reverse : HasTurns (fun t => (conj (z t))^2) (-2) := by
  refine ⟨fun t => (2:ℂ) * conj ((t:ℝ) * (2*π*I)),continuous_const.mul (continuous_star.comp ca),?_,?_⟩
  · intro t
    dsimp only [z]
    rw [← exp_conj,← exp_natCast_mul]; norm_num
  · norm_num [map_ofNat]; ring

theorem how_often_round :
    HasTurns (fun t => z t ^ 3 * (z t - 2)) 3 ∧
    HasTurns (fun t => (2*z t - 1) * (z t + 3)) 1 ∧
    HasTurns (fun t => (conj (z t))^2) (-2) := by
  have a : HasTurns (fun t => z t - 2) 0 := by
    refine close (fun _ => -2) _ continuous_const (by fun_prop) rfl
      (by rw [ez]) (fun t => ?_) (constant _ (by norm_num))
    simp [nz]
  have b : HasTurns (fun t => 2*z t - 1) 1 := by
    have br : HasTurns (fun t => 2*z t) 1 := by
      simpa using product (constant 2 (by norm_num)) (orbit 1)
    refine close (fun t => 2*z t) _ (by fun_prop) (by fun_prop)
      (by rw [ez]) (by rw [ez]) (fun t => ?_) br
    rw [show 2*z t - 1 - 2*z t = -1 by ring,norm_mul,nz]
    norm_num
  have c : HasTurns (fun t => z t + 3) 0 := by
    refine close (fun _ => 3) _ continuous_const (by fun_prop) rfl
      (by rw [ez]) (fun t => ?_) (constant _ (by norm_num))
    rw [add_sub_cancel_right,nz]
    norm_num
  exact ⟨product (orbit 3) a,product b c,reverse⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexArgumentDogOnALeash2.Turns
end
