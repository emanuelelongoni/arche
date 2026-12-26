import Arche.Lessons.Next.N1Near.GermGenerators

namespace Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns2.Smooth

open Filter Topology Arche.Lessons.Next.N1Near.GermGenerators

private theorem zero_slope (f : ℝ → ℝ) (hf : Smooth f) (h0 : f 0 = 0)
    (hd : deriv f 0 = 0) :
    X ∉ Ideal.span {germ f hf} ∧
    ∀ g : ℝ → ℝ, Smooth g → deriv (fun x => f x * g x) 0 = 0 := by
  have prod (g : ℝ → ℝ) (hg : Smooth g) : deriv (fun x => f x * g x) 0 = 0 := by
    have df := (hf.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    have dg := (hg.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    change deriv (f * g) 0 = 0
    simpa [hd, h0] using (df.mul dg).deriv
  refine ⟨?_, prod⟩
  rw [Ideal.mem_span_singleton]
  rintro ⟨y, hy⟩
  obtain ⟨g, hg, rfl⟩ := exists_germ y
  have e : id =ᶠ[𝓝 (0 : ℝ)] fun x => f x * g x :=
    Germ.coe_eq.mp (congrArg Subtype.val hy)
  exact one_ne_zero ((hasDerivAt_id (0 : ℝ)).deriv.symm.trans (e.deriv_eq.trans (prod g hg)))

theorem criterion (f : ℝ → ℝ) (hf : Smooth f) :
    Ideal.span {germ f hf} = m ↔ f 0 = 0 ∧ deriv f 0 ≠ 0 := by
  constructor
  · intro eq
    have h0 : f 0 = 0 := (mem_m f hf).mp (eq ▸ Ideal.subset_span (by simp))
    exact ⟨h0, fun h => (zero_slope f hf h0 h).1 (eq.symm ▸ X_mem)⟩
  · rintro ⟨h0, hd⟩
    obtain ⟨g, hg, hg0, he⟩ := integral f hf
    have eq : germ f hf = X * germ g hg := by
      exact Subtype.ext (Germ.coe_eq.mpr (he.mono fun x h => by simpa [h0] using h))
    have unit : IsUnit (germ g hg) := by
      by_contra hu
      exact hd (hg0.symm.trans ((mem_m g hg).mp ((captures _).mpr hu)))
    rw [eq, m_eq]
    ext y
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, unit.mul_right_dvd]

theorem which_generate_the_ideal :
    let s := germ Real.sin (Eventually.of_forall fun _ => by fun_prop)
    let q := germ (fun x => x^2) (Eventually.of_forall fun _ => by fun_prop)
    let e := germ (fun x => Real.exp x - 1) (Eventually.of_forall fun _ => by fun_prop)
    let c := germ (fun x => 1 - Real.cos x) (Eventually.of_forall fun _ => by fun_prop)
    let p := germ (fun x => x + x^2) (Eventually.of_forall fun _ => by fun_prop)
    let u := germ Real.exp (Eventually.of_forall fun _ => by fun_prop)
    Ideal.span {s} = m ∧ Ideal.span {q} ≠ m ∧ Ideal.span {e} = m ∧
    Ideal.span {c} ≠ m ∧ Ideal.span {p} = m ∧ Ideal.span {u} ≠ m ∧
    X ∉ Ideal.span {q} ∧ X ∉ Ideal.span {c} ∧ Ideal.span {u} = ⊤ ∧
    deriv Real.sin 0 = 1 ∧ deriv (fun x : ℝ => x^2) 0 = 0 ∧
    deriv (fun x => Real.exp x - 1) 0 = 1 ∧ deriv (fun x => 1 - Real.cos x) 0 = 0 ∧
    deriv (fun x : ℝ => x + x^2) 0 = 1 ∧ Real.exp 0 ≠ 0 := by
  have ds : deriv Real.sin 0 = 1 := by simp
  have dq : deriv (fun x : ℝ => x^2) 0 = 0 := by simp
  have de : deriv (fun x => Real.exp x - 1) 0 = 1 := by simp
  have dc : deriv (fun x => 1 - Real.cos x) 0 = 0 := by simp
  have dp : deriv (fun x : ℝ => x + x^2) 0 = 1 := by
    simp
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (zero_slope _ _ (by simp) dq).1,
    (zero_slope _ _ (by simp) dc).1, ?_, ds, dq, de, dc, dp, Real.exp_ne_zero _⟩
  · erw [criterion, ds]; simp
  · erw [Ne, criterion, dq]; simp
  · erw [criterion, de]; simp
  · erw [Ne, criterion, dc]; simp
  · erw [criterion, dp]; simp
  · erw [Ne, criterion]; simp
  · rw [Ideal.span_singleton_eq_top]
    by_contra h
    exact Real.exp_ne_zero 0 ((mem_m _ _).mp ((captures _).mpr h))

end Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns2.Smooth
