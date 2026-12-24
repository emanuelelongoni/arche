import Arche.Lessons.CompactSpaces.CountableProduct
import Arche.Lessons.Metrisation.HahnMazurkiewicz
import Arche.Lessons.SineCurve

/-! A cube of infinite dimension, and the sine curve with its wall. -/

namespace Arche.Lessons.Metrisation.Images
open Set Filter Topology

/-- The space of all sequences in `[0,1]`, with the product topology. -/
abbrev Q := ℕ → unitInterval

/-- The set of all sequences with `x_n ∈ J_n`, where the `J_n` are open intervals and only finitely
many of them are different from `[0,1]`. -/
structure Box (J : ℕ → Set unitInterval) : Prop where
  isOpen : ∀ n, IsOpen (J n)
  interval : ∀ n, (J n).OrdConnected
  finite : {n | J n ≠ univ}.Finite

/-- Every neighbourhood of a point contains a box around it. -/
theorem box_in_nhd {x : Q} {U : Set Q} (hU : U ∈ 𝓝 x) :
    ∃ J, Box J ∧ x ∈ univ.pi J ∧ univ.pi J ⊆ U := by
  classical
  obtain ⟨O, hOU, hO, hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨I, u, hu, sub⟩ := isOpen_pi_iff.mp hO x hx
  choose! p hp hpu using fun n (hn : n ∈ I) =>
    HahnMazurkiewicz.exists_piece (hu n hn).1 (hu n hn).2
  refine ⟨fun n => if n ∈ I then HahnMazurkiewicz.piece (p n) else univ,
    ⟨fun n => ?_, fun n => ?_, I.finite_toSet.subset fun n hn => ?_⟩, fun n _ => ?_, fun y hy => ?_⟩
  · split_ifs
    · exact HahnMazurkiewicz.isOpen_piece _
    · exact isOpen_univ
  · split_ifs
    · exact ⟨fun a ha b hb c hc => ⟨ha.1.trans_le hc.1, lt_of_le_of_lt hc.2 hb.2⟩⟩
    · exact ordConnected_univ
  · by_contra h
    exact hn (ite_eq_right h)
  · dsimp only; split_ifs with h
    · exact hp n h
    · trivial
  · refine hOU (sub fun n hn => hpu n hn ?_)
    have : y n ∈ if n ∈ I then HahnMazurkiewicz.piece (p n) else univ := hy n (mem_univ n)
    rwa [ite_eq_left (Finset.mem_coe.mp hn)] at this

/-- The point `(1-t)x + ty`. -/
def seg (x y : Q) (t : unitInterval) : Q := fun n =>
  ⟨(1 - (t:ℝ)) * x n + t * y n, by
    have h1 := (x n).2; have h2 := (y n).2; have h3 := t.2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
      mul_nonneg h3.1 h2.1, mul_nonneg (sub_nonneg.mpr h3.2) h1.1,
      mul_le_mul_of_nonneg_left h2.2 h3.1, mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr h3.2)]⟩

/-- Two points of a box are joined in it by the path `t ↦ (1-t)x + ty`. -/
theorem seg_path {J : ℕ → Set unitInterval} (hJ : Box J) {x y : Q} (hx : x ∈ univ.pi J)
    (hy : y ∈ univ.pi J) : Continuous (seg x y) ∧ seg x y 0 = x ∧ seg x y 1 = y ∧
      ∀ t, seg x y t ∈ univ.pi J := by
  refine ⟨continuous_pi fun n => Continuous.subtype_mk (by fun_prop) _, ?_, ?_, fun t n _ => ?_⟩
  · funext n; exact Subtype.ext (by simp [seg])
  · funext n; exact Subtype.ext (by simp [seg])
  have h3 := t.2
  have e : ((seg x y t n : unitInterval) : ℝ) = (1 - (t:ℝ)) * x n + t * y n := rfl
  rcases le_total (x n) (y n) with h | h
  · have h' : (x n : ℝ) ≤ y n := h
    refine (hJ.interval n).out (hx n trivial) (hy n trivial) ⟨?_, ?_⟩ <;>
      refine Subtype.coe_le_coe.mp ?_ <;> rw [e] <;> nlinarith [h3.1, h3.2]
  · have h' : (y n : ℝ) ≤ x n := h
    refine (hJ.interval n).out (hy n trivial) (hx n trivial) ⟨?_, ?_⟩ <;>
      refine Subtype.coe_le_coe.mp ?_ <;> rw [e] <;> nlinarith [h3.1, h3.2]

theorem box_connected {J : ℕ → Set unitInterval} (hJ : Box J) {x : Q} (hx : x ∈ univ.pi J) :
    IsConnected (univ.pi J) := by
  refine IsPathConnected.isConnected ⟨x, hx, fun {y} hy => ?_⟩
  obtain ⟨c, s0, s1, h⟩ := seg_path hJ hx hy
  exact ⟨⟨⟨seg x y, c⟩, s0, s1⟩, h⟩

/-- The cube is a compact metric space. -/
theorem cube_metric : CompactSpace Q ∧
    ∃ m : MetricSpace Q, m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace := by
  obtain ⟨⟨m, -, hm⟩, -, hc⟩ := CompactSpaces.CountableProduct.countable
    (X := fun _ : ℕ => unitInterval) (fun _ x y => by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2])
  exact ⟨hc fun _ => inferInstance, m, hm⟩

theorem cube_connected : ConnectedSpace Q := by
  have h : Box fun _ => univ := ⟨fun _ => isOpen_univ, fun _ => ordConnected_univ, by simp⟩
  have := box_connected h (x := fun _ => 0) (by simp)
  rw [pi_univ] at this
  exact connectedSpace_iff_univ.mpr this

theorem cube_locallyConnected : LocallyConnectedSpace Q := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x U hU => ?_
  obtain ⟨J, hJ, hx, sub⟩ := box_in_nhd hU
  refine ⟨univ.pi J, sub, ?_, hx, box_connected hJ hx⟩
  have e : univ.pi J = ({n | J n ≠ univ}).pi J := by
    ext y
    refine ⟨fun h n _ => h n trivial, fun h n _ => ?_⟩
    by_cases hn : J n = univ
    · rw [hn]; trivial
    · exact h n hn
  rw [e]
  exact isOpen_set_pi hJ.finite fun n _ => hJ.isOpen n

/-- The interval can be mapped onto the cube. -/
theorem cube_image : ∃ f : unitInterval → Q, Continuous f ∧ Function.Surjective f :=
  (HahnMazurkiewicz.hahnMazurkiewicz Q).mpr
    ⟨cube_metric.1, cube_connected, cube_locallyConnected, cube_metric.2⟩

/-! ### The sine curve -/

/-- The points `(x, sin (1/x))` with `0 < x ≤ 1` and the points `(0,y)` with `-1 ≤ y ≤ 1`. -/
noncomputable abbrev K : Set (ℝ × ℝ) := SineCurve.curve

/-- The point `(0,0)` of `K`. -/
def origin : K := ⟨(0, 0), SineCurve.endpoints.1⟩

/-- The points of `K` whose distance from `(0,0)` is less than `1/2`. -/
def U : Set K := {p | Real.sqrt (p.1.1^2 + p.1.2^2) < 1/2}

lemma U_nhd : U ∈ 𝓝 origin := by
  refine IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) ?_
  simp [U, origin]

/-- No connected neighbourhood of `(0,0)` lies in `U`. -/
theorem no_connected_nhd {W : Set K} (hW : W ∈ 𝓝 origin) (hWU : W ⊆ U) : ¬ IsPreconnected W := by
  have pos (k : ℕ) : 0 < 1/(((k:ℝ)+1)*Real.pi) := by positivity
  have mem (k : ℕ) : (1/(((k:ℝ)+1)*Real.pi), (0:ℝ)) ∈ K := by
    refine .inl ⟨_, ⟨pos k, ?_⟩, Prod.ext rfl ?_⟩
    · rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    · have := Real.sin_nat_mul_pi (k+1)
      push_cast at this
      simpa only [one_div, inv_inv] using this
  -- the points `(1/(kπ), 0)` converge to `(0,0)`
  have lim : Tendsto (fun k : ℕ => (⟨_, mem k⟩ : K)) atTop (𝓝 origin) := by
    refine tendsto_subtype_rng.mpr (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1/Real.pi)
    rw [zero_mul] at h
    exact h.congr fun k => by rw [one_div_mul_one_div]
  obtain ⟨k, hk⟩ := (lim.eventually hW).exists
  obtain ⟨x₁, ⟨h0, h1⟩, hs⟩ := SineCurve.nearWall (y := 1) (by simp) (pos k)
  -- no point of `U` has the first coordinate `x₁`
  have none : ∀ p ∈ U, p.1.1 ≠ x₁ := by
    rintro ⟨p, hp⟩ hpU rfl
    have h2 : p.2 = 1 := by
      rcases hp with ⟨x, _, rfl⟩ | ⟨hp, _⟩
      · exact hs
      · exact absurd (show p.1 = 0 from hp) h0.ne'
    have h3 : Real.sqrt (p.1^2 + p.2^2) < 1/2 := hpU
    rw [h2, Real.sqrt_lt' (by norm_num)] at h3
    nlinarith [sq_nonneg p.1]
  intro hc
  have c1 : Continuous fun p : K => p.1.1 := by fun_prop
  obtain ⟨p, _, h2, h3⟩ := hc {p | p.1.1 < x₁} {p | x₁ < p.1.1}
    (isOpen_lt c1 continuous_const) (isOpen_lt continuous_const c1)
    (fun p hp => lt_or_gt_of_ne (none p (hWU hp)))
    ⟨origin, mem_of_mem_nhds hW, h0⟩ ⟨_, hk, h1⟩
  exact lt_asymm (show p.1.1 < x₁ from h2) h3

theorem sine_not_locallyConnected : ¬ LocallyConnectedSpace K := fun h => by
  obtain ⟨W, hW, hc, sub⟩ := locallyConnectedSpace_iff_connected_subsets.mp h origin U U_nhd
  exact no_connected_nhd hW sub hc

theorem sine_no_image : ¬ ∃ f : unitInterval → K, Continuous f ∧ Function.Surjective f := by
  have : Nonempty K := ⟨origin⟩
  exact fun h => sine_not_locallyConnected ((HahnMazurkiewicz.hahnMazurkiewicz K).mp h).2.2.1

/-- top.metrisation.eg-images. The cube and the sine curve. -/
theorem images :
    (CompactSpace Q ∧
      (∃ m : MetricSpace Q, m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace) ∧
      (∀ (x : Q), ∀ U ∈ 𝓝 x, ∃ J, Box J ∧ x ∈ univ.pi J ∧ univ.pi J ⊆ U ∧
        ∀ y ∈ univ.pi J, ∀ z ∈ univ.pi J, Continuous (seg y z) ∧ seg y z 0 = y ∧ seg y z 1 = z ∧
          ∀ t, seg y z t ∈ univ.pi J) ∧
      ConnectedSpace Q ∧ LocallyConnectedSpace Q ∧
      ∃ f : unitInterval → Q, Continuous f ∧ Function.Surjective f) ∧
    (IsCompact K ∧ IsConnected K ∧ ¬ LocallyConnectedSpace K ∧
      (U ∈ 𝓝 origin ∧ ∀ W ∈ 𝓝 origin, W ⊆ U → ¬ IsConnected W) ∧
      ¬ ∃ f : unitInterval → K, Continuous f ∧ Function.Surjective f) :=
  ⟨⟨cube_metric.1, cube_metric.2, fun _ _ hU => by
      obtain ⟨J, hJ, hx, sub⟩ := box_in_nhd hU
      exact ⟨J, hJ, hx, sub, fun _ hy _ hz => seg_path hJ hy hz⟩,
      cube_connected, cube_locallyConnected, cube_image⟩,
    SineCurve.curveCompact, SineCurve.curveConnected, sine_not_locallyConnected,
      ⟨U_nhd, fun _ hW h hc => no_connected_nhd hW h hc.isPreconnected⟩, sine_no_image⟩

end Arche.Lessons.Metrisation.Images
