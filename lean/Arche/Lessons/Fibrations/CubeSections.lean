import Arche.Lessons.Fibrations.CubeLifting

/-! Consequences of top.fibrations.bundles for maps of a cube without a condition on the border:
lifting of homotopies with a given beginning, and lifting of a map of a cube. -/

namespace Arche.Lessons.Fibrations.CubeSections
open Set Topology Shared CubeRetraction
open scoped unitInterval
noncomputable section

variable {N : Type*} [Fintype N]

/-- Stretch the middle half of the cube over the cube, and squeeze the time to `0` at the
border of the cube. -/
def squeeze (z : (N → I) × I) : (N → I) × I :=
  (fun i => projIcc 0 1 zero_le_one (2 * (z.1 i : ℝ) - 1 / 2),
    projIcc 0 1 zero_le_one (min (z.2 : ℝ) (2 * (1 - ‖centred z.1‖))))

/-- The inclusion of the middle half of the cube. -/
def middle (z : (N → I) × I) : (N → I) × I :=
  (fun i => projIcc 0 1 zero_le_one ((z.1 i : ℝ) / 2 + 1 / 4), z.2)

lemma squeeze_continuous : Continuous (squeeze : (N → I) × I → (N → I) × I) := by
  have c : Continuous fun z : (N → I) × I => centred z.1 := by unfold centred; fun_prop
  exact (continuous_pi fun i => continuous_projIcc.comp (by fun_prop)).prodMk
    (continuous_projIcc.comp (by fun_prop))

omit [Fintype N] in
lemma middle_continuous : Continuous (middle : (N → I) × I → (N → I) × I) :=
  (continuous_pi fun i => continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd

/-- On the box the squeezed time is `0`. -/
lemma squeeze_box {z : (N → I) × I} (hz : z ∈ box N) : (squeeze z).2 = 0 := by
  refine projIcc_of_le_left zero_le_one ?_
  rcases hz with h | ⟨i, h⟩
  · rw [h]
    exact min_le_left _ _
  · apply min_le_of_right_le
    have := norm_le_pi_norm (centred z.1) i
    have e : ‖centred z.1 i‖ = 1 := by rcases h with h | h <;> norm_num [centred, h]
    linarith

lemma squeeze_middle (z : (N → I) × I) : squeeze (middle z) = z := by
  have v (i) : ((middle z).1 i : ℝ) = (z.1 i : ℝ) / 2 + 1 / 4 := by
    change (projIcc (0:ℝ) 1 zero_le_one _ : ℝ) = _
    rw [projIcc_of_mem zero_le_one ⟨by linarith [(z.1 i).2.1], by linarith [(z.1 i).2.2]⟩]
  have n : ‖centred (middle z).1‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le, centred, v]
    constructor <;> linarith [(z.1 i).2.1, (z.1 i).2.2]
  refine Prod.ext (funext fun i => ?_) ?_
  · change projIcc (0:ℝ) 1 zero_le_one _ = _
    rw [v, show 2 * ((z.1 i : ℝ) / 2 + 1 / 4) - 1 / 2 = z.1 i by ring, projIcc_val]
  · change projIcc (0:ℝ) 1 zero_le_one (min (z.2 : ℝ) _) = z.2
    rw [min_eq_left (by linarith [z.2.2.2]), projIcc_val]

variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
  {p : E → B}

/-- Homotopies of a cube can be lifted with a given beginning. -/
theorem fromBottom (hp : LiftsCube N p) (H : C((N → I) × I, B)) (g : C(N → I, E))
    (hg : ∀ x, p (g x) = H (x, 0)) :
    ∃ G : C((N → I) × I, E), (∀ z, p (G z) = H z) ∧ ∀ x, G (x, 0) = g x := by
  obtain ⟨G, pG, eG⟩ := hp.on (H.comp ⟨squeeze, squeeze_continuous⟩)
    (g := fun z => g (squeeze z).1)
    (g.continuous.comp (continuous_fst.comp squeeze_continuous)).continuousOn fun z hz => by
      rw [hg, ← squeeze_box hz]; rfl
  refine ⟨G.comp ⟨middle, middle_continuous⟩, fun z => ?_, fun x => ?_⟩
  · exact (pG _).trans (congrArg H (squeeze_middle z))
  · have h : middle (x, (0 : I)) ∈ box N := Or.inl rfl
    exact (eG _ h).trans (congrArg (fun z => g z.1) (squeeze_middle (x, 0)))

/-- Every map `f` of a cube to the base can be lifted if there is a point of `E` over `f(0)`:
lift the homotopy `f(t x)`, which begins with a constant map. -/
theorem liftMap (hp : LiftsCube N p) (f : C(N → I, B)) (e : E) (he : p e = f fun _ => 0) :
    ∃ g : C(N → I, E), ∀ x, p (g x) = f x := by
  obtain ⟨G, pG, -⟩ := fromBottom hp (f.comp ⟨fun z i => z.2 * z.1 i, by fun_prop⟩)
    (.const _ e) fun x => by simp [he]
  refine ⟨G.comp ⟨fun x => (x, 1), by fun_prop⟩, fun x => (pG _).trans ?_⟩
  simp

omit [TopologicalSpace B] in
/-- If the fibre is not empty, there is a point over each point of the base. -/
lemma nonemptyFibre [TopologicalSpace B] [ne : Nonempty F] (hp : LocallyTrivial F p) (b : B) :
    ∃ e, p e = b := by
  obtain ⟨U, _, hb, h, hh⟩ := hp.chart b
  obtain ⟨y⟩ := ne
  refine ⟨h.symm (⟨b, hb⟩, y), ?_⟩
  rw [← hh, h.apply_symm_apply]

end
end Arche.Lessons.Fibrations.CubeSections
