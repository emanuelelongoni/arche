import Arche.Lessons.Fibrations.CubeSections
import Arche.Lessons.Fibrations.Spheres
import Arche.Lessons.Coverings.CircleMaps
import Arche.Lessons.Degree.Essential

/-! Part (b) of top.fibrations.hopf: the Hopf map is not homotopic to a constant map. -/

namespace Arche.Lessons.Fibrations.HopfHomotopy
open Set Topology Shared CubeSections HopfSections Spheres Quaternion Metric
open scoped unitInterval
noncomputable section

/-- The identity of `S³` is not homotopic to a constant map: this follows from
top.degree.essential, as the identity is an odd map and a constant map extends to the ball. -/
theorem identity (b : S3) : ¬ (ContinuousMap.id S3).Homotopic (.const S3 b) := by
  classical
  rintro ⟨H⟩
  obtain ⟨move, odd⟩ := Degree.Essential.essential ℍ one_pos
  let K : ℝ × ℍ → ℍ := fun z =>
    if h : z.2 ∈ sphere (0 : ℍ) 1 then H (projIcc 0 1 zero_le_one z.1, ⟨z.2, h⟩) else 0
  have K_on (t : ℝ) {x : ℍ} (h : x ∈ sphere (0 : ℍ) 1) :
      K (t, x) = H (projIcc 0 1 zero_le_one t, ⟨x, h⟩) := dite_eq_left h
  have cK : ContinuousOn K (Icc 0 1 ×ˢ sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have c : Continuous fun z : ↥(Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℍ) 1) =>
        ((H (projIcc 0 1 zero_le_one z.1.1, ⟨z.1.2, z.2.2⟩) : S3) : ℍ) := by
      refine continuous_subtypeVal.comp (H.continuous.comp (Continuous.prodMk ?_ ?_))
      · exact continuous_projIcc.comp (continuous_fst.comp continuous_subtypeVal)
      · exact (continuous_snd.comp continuous_subtypeVal).subtype_mk _
    exact c.congr fun z => (K_on _ z.2.2).symm
  have K0 {x : ℍ} (h : x ∈ sphere (0 : ℍ) 1) : K (0, x) = x := by
    rw [K_on 0 h, projIcc_left]
    exact congrArg Subtype.val (H.apply_zero _)
  have neg {x : ℍ} (h : x ∈ sphere (0 : ℍ) 1) : -x ∈ sphere (0 : ℍ) 1 := by simpa using h
  have start := odd (fun x => K (0, x))
    (cK.comp (by fun_prop) fun x hx => ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
    (fun x hx => by
      rw [K0 hx]
      exact ne_zero_of_mem_unit_sphere (⟨x, hx⟩ : S3))
    fun x hx => by rw [K0 hx, K0 (neg hx)]
  obtain ⟨x, -, hx⟩ := move 0 K cK (fun t _ x hx => by
    rw [K_on t hx]
    exact ne_zero_of_mem_unit_sphere _) start (fun _ => (b : ℍ)) continuousOn_const fun x hx => by
      change _ = K (1, x)
      rw [K_on 1 hx, projIcc_right]
      exact (congrArg Subtype.val (H.apply_one _)).symm
  exact ne_zero_of_mem_unit_sphere b hx

/-- Each homotopy of the Hopf map can be lifted, beginning with the identity: `S³` is the cube
with its border pinched to a point. Lift the homotopy first over this point, then over the cube,
where the lift on the border is given by the path over the point. -/
theorem liftHomotopy (H : C(S3 × I, S2)) (h0 : ∀ q, H (q, 0) = hopf q) :
    ∃ G : C(S3 × I, S3), (∀ z, hopf (G z) = H z) ∧ ∀ q, G (q, 0) = q := by
  let a : S3 := std3.symm ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨l₀, pl, l0⟩ := fromBottom (CubeLifting.lift (N := Fin 0) locallyTrivial)
    (H.comp ⟨fun z => (a, z.2), by fun_prop⟩) (.const _ a) fun _ => (h0 a).symm
  let l : C(I, S3) := l₀.comp ⟨fun t => (fun _ => 0, t), by fun_prop⟩
  have pl (t) : hopf (l t) = H (a, t) := pl _
  have l0 : l 0 = a := l0 _
  obtain ⟨c, -, surj, hb, inj⟩ := pinch std3 a
  let g : (Fin 3 → I) × I → S3 := fun z => if z.2 = 0 then c z.1 else l z.2
  have ga : EqOn g (fun z => c z.1) {z | z.2 = 0} := fun z hz => ite_eq_left hz
  have gb : EqOn g (fun z => l z.2) {z | z.1 ∈ Cube.boundary (Fin 3)} := by
    intro z hz
    by_cases h : z.2 = 0
    · exact (ga h).trans (((hb _).2 hz).trans (show a = l z.2 by rw [h, l0]))
    · exact ite_eq_right h
  have cg : ContinuousOn g (box (Fin 3)) :=
    glue (isClosed_eq continuous_snd continuous_const)
      ((isClosed_boundary _).preimage continuous_fst)
      (c.continuous.comp continuous_fst).continuousOn
      (l.continuous.comp continuous_snd).continuousOn ga gb
  obtain ⟨L, pL, eL⟩ := (CubeLifting.lift (N := Fin 3) locallyTrivial).on
    (H.comp ⟨fun z => (c z.1, z.2), by fun_prop⟩) cg fun z hz => by
      change _ = H (c z.1, z.2)
      rcases hz with hz | hz
      · rw [ga hz, show z.2 = 0 from hz, h0]
      · rw [gb hz, pl, (hb _).2 hz]
  let q : C((Fin 3 → I) × I, S3 × I) := ⟨fun z => (c z.1, z.2), by fun_prop⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous fun z => by
    obtain ⟨x, hx⟩ := surj z.1
    exact ⟨(x, z.2), Prod.ext hx rfl⟩
  have fac : Function.FactorsThrough L q := by
    rintro ⟨x, t⟩ ⟨y, u⟩ e
    obtain rfl : t = u := congrArg Prod.snd e
    rcases inj x y (congrArg Prod.fst e) with rfl | ⟨hx, hy⟩
    · rfl
    · have hx := (hb _).1 hx
      have hy := (hb _).1 hy
      rw [eL (x, t) (Or.inr hx), eL (y, t) (Or.inr hy), gb hx, gb hy]
  have val (z) : hq.lift L fac (q z) = L z := DFunLike.congr_fun (hq.lift_comp (g := L) (h := fac)) z
  refine ⟨hq.lift L fac, fun z => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := hq.surjective z
    rw [val, pL]
    rfl
  · obtain ⟨x, rfl⟩ := surj x
    exact (val (x, 0)).trans ((eL _ (Or.inl rfl)).trans (ga rfl))

/-- A map from `S³` to a circle can be contracted (x.top.coverings.circle-maps). -/
lemma contractCircle (w : C(S3, S1)) : ∃ z, w.Homotopic (.const S3 z) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace (Std 3) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : LocallyPathConnectedSpace S3 := std3.symm.locallyPathConnectedSpace
  let v : C(S3, Fin 1 → Circle) := ⟨fun q _ => circleHomeo.symm (w q),
    continuous_pi fun _ => circleHomeo.symm.continuous.comp w.continuous⟩
  let back : C(Fin 1 → Circle, S1) := ⟨fun z => circleHomeo (z 0),
    circleHomeo.continuous.comp (continuous_apply 0)⟩
  have e : w = back.comp v := ContinuousMap.ext fun q => (circleHomeo.apply_symm_apply _).symm
  refine ⟨back 1, ?_⟩
  rw [e]
  exact (ContinuousMap.Homotopic.refl back).comp (Coverings.CircleMaps.torus v)

lemma turned_right (a : S3) : Continuous fun z : S1 => turned a z :=
  turned_continuous.comp ((continuous_const (y := a)).prodMk continuous_id)

/-- A map from `S³` into one fibre can be contracted, since the fibre is a circle. -/
theorem contractInFibre (f : C(S3, S3)) (b : S2) (hf : ∀ q, hopf (f q) = b) :
    ∃ a, f.Homotopic (.const S3 a) := by
  obtain ⟨o⟩ : Nonempty S3 := ⟨std3.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have fib (q) : hopf (f q) = hopf (f o) := (hf q).trans (hf o).symm
  obtain ⟨w, hw⟩ : ∃ w : C(S3, S1), ∀ q, turned (f o) (w q) = f q :=
    ⟨⟨fun q => quot (f o) (f q) (fib q), quot_continuous f.continuous fib⟩,
      fun q => turned_quot (f o) (f q) (fib q)⟩
  obtain ⟨back, hback⟩ : ∃ back : C(S1, S3), ∀ z, back z = turned (f o) z :=
    ⟨⟨_, turned_right (f o)⟩, fun _ => rfl⟩
  obtain ⟨z, hz⟩ := contractCircle w
  have e : f = back.comp w := ContinuousMap.ext fun q => ((hback _).trans (hw q)).symm
  refine ⟨back z, ?_⟩
  rw [e]
  exact (ContinuousMap.Homotopic.refl back).comp hz

/-- Step 2: the Hopf map is not homotopic to a constant map. -/
theorem essential : ¬ hopf.Nullhomotopic := by
  rintro ⟨b, ⟨H⟩⟩
  obtain ⟨G, pG, G0⟩ := liftHomotopy ⟨fun z => H (z.2, z.1), by fun_prop⟩ fun q => H.apply_zero q
  obtain ⟨a, ha⟩ := contractInFibre ⟨fun q => G (q, 1), by fun_prop⟩ b fun q =>
    (pG _).trans (H.apply_one q)
  refine identity a (ContinuousMap.Homotopic.trans ⟨⟨⟨fun z => G (z.2, z.1), by fun_prop⟩, G0,
    fun q => rfl⟩⟩ ha)

end
end Arche.Lessons.Fibrations.HopfHomotopy
