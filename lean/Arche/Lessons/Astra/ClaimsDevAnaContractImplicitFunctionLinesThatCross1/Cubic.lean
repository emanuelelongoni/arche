import Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Shared

open Filter Topology Set

namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Cubic

noncomputable def F (c t : ℝ) := t ^ 3 - 7 * t + c

def Branch (x v : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, g 6 = x ∧ HasDerivAt g v 6 ∧
    ∀ᶠ c in 𝓝 (6 : ℝ), DifferentiableAt ℝ g c ∧ F c (g c) = 0

lemma branch (x v : ℝ) (h : F 6 x = 0) (hp : 3 * x ^ 2 - 7 ≠ 0)
    (hv : (3 * x ^ 2 - 7) * v = -1) : Branch x v := by
  have d : HasDerivAt (F 6) (3 * x ^ 2 - 7) x := by
    unfold F
    convert ((((hasDerivAt_id' x).pow 3).sub ((hasDerivAt_id' x).const_mul 7)).add_const 6) using 1
    norm_num
  obtain ⟨g, hg, near⟩ := Shared.root (fun z => F z.1 z.2) 6 x _ (by unfold F; fun_prop) h d hp
  refine ⟨g, hg, ?_, near⟩
  have dg := near.self_of_nhds.1.hasDerivAt
  have dz := ((dg.pow 3).sub (dg.const_mul 7)).add (hasDerivAt_id' 6)
  have eq : (fun c => g c ^ 3 - 7 * g c + c) =ᶠ[𝓝 6] fun _ => (0 : ℝ) :=
    near.mono fun _ hx => hx.2
  have hz := dz.unique ((hasDerivAt_const (6 : ℝ) (0 : ℝ)).congr_of_eventuallyEq eq)
  norm_num [hg] at hz
  have ev : deriv g 6 = v := mul_left_cancel₀ hp (by linarith)
  rwa [ev] at dg

lemma pair {c x y : ℝ} (hx : F c x = 0) (hy : F c y = 0) (ne : x ≠ y) :
    x ^ 2 + x*y + y ^ 2 - 7 = 0 := by
  apply (mul_eq_zero.mp (show (x-y) * (x ^ 2 + x*y + y ^ 2 - 7) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr ne)
  unfold F at *
  linarith

lemma triple {c x y z : ℝ} (hx : F c x = 0) (hy : F c y = 0) (hz : F c z = 0)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : x + y + z = 0 := by
  have eq : (y - z) * (x + y + z) = 0 := by
    linarith [pair hx hy xy, pair hx hz xz]
  exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr yz)

lemma allRoots {c x y z : ℝ} (hx : F c x = 0) (hy : F c y = 0) (hz : F c z = 0)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (t : ℝ) :
    F c t = 0 ↔ t = x ∨ t = y ∨ t = z := by
  constructor
  · intro ht
    by_cases a : t = x
    · exact .inl a
    by_cases b : t = y
    · exact .inr (.inl b)
    exact .inr (.inr (by linarith [triple hx hy ht xy (Ne.symm a) (Ne.symm b), triple hx hy hz xy xz yz]))
  · rintro (rfl | rfl | rfl) <;> assumption

theorem certificate :
    (∀ t, F 6 t = 0 ↔ t = 1 ∨ t = 2 ∨ t = -3) ∧
    Branch 1 (1/4) ∧ Branch 2 (-1/5) ∧ Branch (-3) (-1/20) ∧
    ∃ x y z : ℝ, (∀ t, F 6.1 t = 0 ↔ t = x ∨ t = y ∨ t = z) ∧
      |x - 1.0255| < 0.0001 ∧ |y - 1.9795| < 0.0001 ∧ |z - (-3.0050)| < 0.0001 := by
  refine ⟨allRoots ?_ ?_ ?_ ?_ ?_ ?_, branch _ _ ?_ ?_ ?_, branch _ _ ?_ ?_ ?_,
    branch _ _ ?_ ?_ ?_, ?_⟩
  all_goals try norm_num [F]; done
  have cont : Continuous (F 6.1) := by unfold F; fun_prop
  obtain ⟨x, ⟨xl, xu⟩, hx⟩ := intermediate_value_Icc' (show (1.02545 : ℝ) ≤ 1.02555 by norm_num)
    cont.continuousOn (show (0 : ℝ) ∈ Icc _ _ by norm_num [F])
  obtain ⟨y, ⟨yl, yu⟩, hy⟩ := intermediate_value_Icc (show (1.97945 : ℝ) ≤ 1.97955 by norm_num)
    cont.continuousOn (show (0 : ℝ) ∈ Icc _ _ by norm_num [F])
  obtain ⟨z, ⟨zl, zu⟩, hz⟩ := intermediate_value_Icc (show (-3.00505 : ℝ) ≤ -3.00495 by norm_num)
    cont.continuousOn (show (0 : ℝ) ∈ Icc _ _ by norm_num [F])
  refine ⟨x, y, z, allRoots hx hy hz (by linarith) (by linarith) (by linarith), ?_, ?_, ?_⟩
  all_goals rw [abs_lt]; constructor <;> linarith

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Cubic
