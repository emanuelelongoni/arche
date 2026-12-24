import Arche.Lessons.Fibrations.Sequence

/-! If a map of a cube has the value `x₀` on a plane `t_m = a`, then its class is the product of the
classes of the two parts. -/

namespace Arche.Lessons.Fibrations.Cutting
open Set Topology Shared Boundary Sequence
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {n : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The part of `f` on the lower side of the plane `t_m = a`. -/
def lower (f : Ω^ (Fin n) X x₀) (m : Fin n) (a : I) (h : ∀ t, t m = a → f t = x₀) :
    Ω^ (Fin n) X x₀ :=
  ⟨⟨fun t => f (Function.update t m (a * t m)), f.1.continuous.comp
    (continuous_id.update m (by fun_prop))⟩, by
    rintro t ⟨i, hi⟩
    change f _ = x₀
    by_cases him : i = m
    · subst him
      rcases hi with hi | hi
      · exact GenLoop.boundary f _ ⟨i, .inl (by simp [hi])⟩
      · exact h _ (by simp [hi])
    · exact GenLoop.boundary f _ ⟨i, by simpa [Function.update_of_ne him] using hi⟩⟩

/-- The part of `f` on the upper side of the plane `t_m = a`. -/
def upper (f : Ω^ (Fin n) X x₀) (m : Fin n) (a : I) (h : ∀ t, t m = a → f t = x₀) :
    Ω^ (Fin n) X x₀ :=
  ⟨⟨fun t => f (Function.update t m (σ (σ a * σ (t m)))), f.1.continuous.comp
    (continuous_id.update m (by fun_prop))⟩, by
    rintro t ⟨i, hi⟩
    change f _ = x₀
    by_cases him : i = m
    · subst him
      rcases hi with hi | hi
      · exact h _ (by simp [hi])
      · exact GenLoop.boundary f _ ⟨i, .inr (by simp [hi])⟩
    · exact GenLoop.boundary f _ ⟨i, by simpa [Function.update_of_ne him] using hi⟩⟩

/-- The function that runs through `[0, a]` for `t ≤ 1/2` and through `[a, 1]` afterwards. -/
def run (a : I) (t : I) : ℝ := a * (projIcc 0 1 zero_le_one (2 * t : ℝ) : I) +
  (1 - a) * (projIcc 0 1 zero_le_one (2 * t - 1 : ℝ) : I)

lemma run_mem (a t : I) : run a t ∈ I := by
  have h1 := a.2
  have h2 := (projIcc 0 1 zero_le_one (2 * t : ℝ) : I).2
  have h3 := (projIcc 0 1 zero_le_one (2 * t - 1 : ℝ) : I).2
  constructor
  · exact add_nonneg (mul_nonneg h1.1 h2.1) (mul_nonneg (by linarith [h1.2]) h3.1)
  · unfold run
    nlinarith [h1.1, h1.2, h2.2, h3.2]

theorem cut {n : ℕ} (f : Ω^ (Fin (n + 1)) X x₀) (m : Fin (n + 1)) (a : I)
    (h : ∀ t, t m = a → f t = x₀) : cl f = cl (upper f m a h) * cl (lower f m a h) := by
  rw [cl_mul m]
  have mem (s t : I) : (1 - (s : ℝ)) * t + s * run a t ∈ I :=
    convex_Icc (0 : ℝ) 1 t.2 (run_mem a t) (by linarith [s.2.2]) s.2.1 (by ring)
  let P : I × I → I := fun z => ⟨_, mem z.1 z.2⟩
  have cP : Continuous P := by
    refine Continuous.subtype_mk ?_ _
    unfold run
    have c := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
    have c1 : Continuous fun z : I × I => ((projIcc 0 1 zero_le_one (2 * z.2 : ℝ) : I) : ℝ) :=
      continuous_subtypeVal.comp (c.comp (by fun_prop))
    have c2 : Continuous fun z : I × I => ((projIcc 0 1 zero_le_one (2 * z.2 - 1 : ℝ) : I) : ℝ) :=
      continuous_subtypeVal.comp (c.comp (by fun_prop))
    fun_prop
  refine cl_eq.2 ⟨⟨⟨⟨fun z => f (Function.update z.2 m (P (z.1, z.2 m))),
    f.1.continuous.comp (continuous_snd.update m (cP.comp (by fun_prop)))⟩, fun t => ?_, fun t => ?_⟩,
    fun s t ht => ?_⟩⟩
  · have : P (0, t m) = t m := Subtype.ext (by simp [P])
    change f (Function.update t m (P (0, t m))) = f t
    rw [this, Function.update_eq_self]
  · change f (Function.update t m (P (1, t m))) =
      GenLoop.transAt m (lower f m a h) (upper f m a h) t
    rw [trans_apply]
    split_ifs with h1
    · refine congrArg f ?_
      rw [Function.update_idem, Function.update_self]
      congr 1
      refine Subtype.ext ?_
      have : projIcc 0 1 zero_le_one (2 * t m - 1 : ℝ) = 0 := projIcc_of_le_left _ (by linarith)
      simp [P, run, this]
    · refine congrArg f ?_
      rw [Function.update_idem, Function.update_self]
      congr 1
      refine Subtype.ext ?_
      have : projIcc 0 1 zero_le_one (2 * t m : ℝ) = 1 := projIcc_of_right_le _ (by linarith)
      simp only [P, run, this, Icc.coe_one, unitInterval.coe_symm_eq, Icc.coe_mul]
      ring
  · change f (Function.update t m (P (s, t m))) = f t
    rw [GenLoop.boundary f t ht]
    obtain ⟨i, hi⟩ := ht
    refine GenLoop.boundary f _ ⟨i, ?_⟩
    by_cases him : i = m
    · subst him
      change Function.update t i (P (s, t i)) i = 0 ∨ Function.update t i (P (s, t i)) i = 1
      rw [Function.update_self]
      rcases hi with hi | hi
      · refine .inl (Subtype.ext ?_)
        have : projIcc 0 1 zero_le_one (-1 : ℝ) = 0 := projIcc_of_le_left _ (by norm_num)
        simp [P, run, hi, this]
      · refine .inr (Subtype.ext ?_)
        have h1 : projIcc 0 1 zero_le_one (2 : ℝ) = 1 := projIcc_of_right_le _ (by norm_num)
        have h2 : projIcc 0 1 zero_le_one (2 - 1 : ℝ) = 1 := projIcc_of_right_le _ (by norm_num)
        simp only [P, run, hi, Icc.coe_one, mul_one, h1, h2]
        ring
    · change Function.update t m _ i = 0 ∨ Function.update t m _ i = 1
      rwa [Function.update_of_ne him]

end
end Arche.Lessons.Fibrations.Cutting
