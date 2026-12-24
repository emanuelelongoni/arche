import Arche.Lessons.EntirePaths.Shared
import Arche.Lessons.Loops.GroupLaws
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Analytic.Uniqueness

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace Arche.Lessons.EntirePaths.Monodromy
open Shared

variable {f : ℂ → ℂ} {F G : I → ℂ → ℂ} {r s : I → ℝ}

/-- The identity theorem on a convex open set: an agreement near one point is an agreement. -/
lemma germ {u v : ℂ → ℂ} {D : Set ℂ} (o : IsOpen D) (c : Convex ℝ D)
    (hu : DifferentiableOn ℂ u D) (hv : DifferentiableOn ℂ v D) {p : ℂ} (hp : p ∈ D) :
    u =ᶠ[𝓝 p] v ↔ EqOn u v D :=
  ⟨fun e => (hu.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (hv.analyticOnNhd o)
    c.isPreconnected hp e, fun e => eventuallyEq_of_mem (o.mem_nhds hp) e⟩

/-- A set and its complement are open in `[0,1]` if near each `t` all points or none belong to it. -/
lemma spread {P : I → Prop} (h : ∀ t, ∀ᶠ s in 𝓝 t, (P s ↔ P t)) {a : I} (ha : P a) (t : I) :
    P t := by
  have c : IsClopen {t | P t} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t ht => ?_⟩, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    · exact (h t).mono fun s e hs => ht (e.1 hs)
    · exact (h t).mono fun s e => e.2 ht
  have := mem_univ t
  rwa [← c.eq_univ ⟨a, ha⟩] at this

/-- Step 1, part (a): one path, one result. -/
lemma onePath {γ : I → ℂ} (hF : Continuation f γ F r) (hG : Continuation f γ G s) :
    F 1 =ᶠ[𝓝 (γ 1)] G 1 := by
  refine spread (P := fun t => F t =ᶠ[𝓝 (γ t)] G t) (fun t => ?_) (hF.start.trans hG.start.symm) 1
  let D := ball (γ t) (r t) ∩ ball (γ t) (s t)
  have o : IsOpen D := isOpen_ball.inter isOpen_ball
  have c : Convex ℝ D := (convex_ball _ _).inter (convex_ball _ _)
  have g {p} (hp : p ∈ D) := germ o c ((hF.hol t).mono inter_subset_left)
    ((hG.hol t).mono inter_subset_right) hp
  filter_upwards [hF.near t, hG.near t] with x h k
  calc F x =ᶠ[𝓝 (γ x)] G x ↔ F t =ᶠ[𝓝 (γ x)] G t :=
        ⟨fun e => (h.2.symm.trans e).trans k.2, fun e => (h.2.trans e).trans k.2.symm⟩
    _ ↔ EqOn (F t) (G t) D := g ⟨h.1, k.1⟩
    _ ↔ F t =ᶠ[𝓝 (γ t)] G t :=
        (g ⟨mem_ball_self (hF.pos t), mem_ball_self (hG.pos t)⟩).symm

/-- Finitely many closed intervals make up `[0,1]`, and each of them lies in one of the given
open sets. -/
lemma division {c : I → Set I} (o : ∀ t, IsOpen (c t)) (m : ∀ t, t ∈ c t) :
    ∃ (n : ℕ) (t : ℕ → I) (τ : ℕ → I), (∀ j, Icc (t j) (t (j+1)) ⊆ c (τ j)) ∧
      ∀ x, ∃ j ≤ n, x ∈ Icc (t j) (t (j+1)) := by
  obtain ⟨t, t0, mt, ⟨n, hn⟩, h⟩ := exists_monotone_Icc_subset_open_cover_unitInterval o
    fun x _ => mem_iUnion.2 ⟨x, m x⟩
  choose τ hτ using h
  refine ⟨n, t, τ, hτ, fun x => ?_⟩
  classical
  have ex : ∃ j, x ≤ t j := ⟨n, by rw [hn n le_rfl]; exact unitInterval.le_one'⟩
  have le : Nat.find ex ≤ n := Nat.find_min' ex (by rw [hn n le_rfl]; exact unitInterval.le_one')
  have up := Nat.find_spec ex
  rcases hj : Nat.find ex with _ | j
  · rw [hj, t0] at up
    exact ⟨0, n.zero_le, by rw [t0]; exact unitInterval.nonneg', up.trans (t0 ▸ mt (Nat.zero_le 1))⟩
  · rw [hj] at up le
    exact ⟨j, by omega, (not_le.1 (Nat.find_min ex (by omega))).le, up⟩

/-- Step 2: neighbouring paths run through the same discs. -/
lemma neighbours (γ : C(I, ℂ)) (hF : Continuation f γ F r) :
    ∃ ε > 0, ∀ β : C(I, ℂ), β 0 = γ 0 → β 1 = γ 1 → (∀ t, dist (β t) (γ t) < ε) →
      (∃ G s, Continuation f β G s) ∧
      ∀ G s, Continuation f β G s → G 1 =ᶠ[𝓝 (γ 1)] F 1 := by
  obtain ⟨n, t, τ, sub, cov⟩ := division
    (c := fun t => interior {x | γ x ∈ ball (γ t) (r t) ∧ F x =ᶠ[𝓝 (γ x)] F t})
    (fun _ => isOpen_interior) fun t => mem_interior_iff_mem_nhds.2 (hF.near t)
  -- the discs `Δ j` and the functions `φ j`
  let J := fun j => Icc (t j) (t (j+1))
  let Δ := fun j => ball (γ (τ j)) (r (τ j))
  let φ := fun j => F (τ j)
  have inΔ {j x} (hx : x ∈ J j) : γ x ∈ Δ j ∧ F x =ᶠ[𝓝 (γ x)] φ j :=
    interior_subset (sub j hx)
  -- one distance for all the compact sets `γ (J j)`
  have room j : ∃ δ > 0, thickening δ (γ '' J j) ⊆ Δ j :=
    (isCompact_Icc.image γ.continuous).exists_thickening_subset_open isOpen_ball
      (image_subset_iff.2 fun x hx => (inΔ hx).1)
  choose δ hδ hsub using room
  obtain ⟨ε, he, hε⟩ : ∃ ε > 0, ∀ j ∈ Finset.range (n+1), ε ≤ δ j := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.range (n+1), ε ≤ δ j :=
      (Finset.eventually_all _).2 fun j _ =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hδ j))
    obtain ⟨ε, h, k⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, k, h⟩
  refine ⟨ε/2, half_pos he, fun β b0 b1 hβ => ?_⟩
  have disc {j x} (hj : j ≤ n) (hx : x ∈ J j) : ball (β x) (ε/2) ⊆ Δ j := fun z hz => by
    refine hsub j (mem_thickening_iff.2 ⟨γ x, mem_image_of_mem γ hx, ?_⟩)
    have := dist_triangle z (β x) (γ x)
    have := mem_ball.1 hz
    linarith [hβ x, hε j (Finset.mem_range.2 (by omega))]
  -- two functions `φ i`, `φ j` whose intervals have a point in common agree on `Δ i ∩ Δ j`
  have match' {i j x} (hi : x ∈ J i) (hj : x ∈ J j) : EqOn (φ i) (φ j) (Δ i ∩ Δ j) :=
    (germ (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _))
      ((hF.hol _).mono inter_subset_left) ((hF.hol _).mono inter_subset_right)
      ⟨(inΔ hi).1, (inΔ hj).1⟩).1 ((inΔ hi).2.symm.trans (inΔ hj).2)
  choose k kn kJ using cov
  have C : Continuation f β (fun x => φ (k x)) fun _ => ε/2 := by
    refine ⟨fun _ => half_pos he, fun x => (hF.hol _).mono (disc (kn x) (kJ x)), ?_, fun x => ?_⟩
    · rw [b0]; exact (inΔ (kJ 0)).2.symm.trans hF.start
    -- for `y` near `x`, each interval that contains `y` contains `x`
    have close : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range (n+1), y ∈ J j → x ∈ J j := by
      refine (Finset.eventually_all _).2 fun j _ => ?_
      by_cases h : x ∈ J j
      · exact .of_forall fun _ _ => h
      · exact mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds h) fun y hy hj => absurd hj hy
    filter_upwards [close, β.continuous.continuousAt.eventually (ball_mem_nhds _ (half_pos he))]
      with y hy hb
    refine ⟨hb, ?_⟩
    have hx := hy _ (Finset.mem_range.2 (Nat.lt_succ_iff.2 (kn y))) (kJ y)
    exact eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds
      ⟨disc (kn y) (kJ y) (mem_ball_self (half_pos he)), disc (kn x) (kJ x) hb⟩)
      (match' hx (kJ x))
  refine ⟨⟨_, _, C⟩, fun G s hG => ?_⟩
  have := onePath hG C
  rw [b1] at this
  exact this.trans (inΔ (kJ 1)).2.symm

section Region
variable {U : Set ℂ} {a b c : U}

/-- `f` has a continuation along every path in `U` that begins at `a`. -/
def Everywhere (f : ℂ → ℂ) (a : U) : Prop :=
  ∀ (z : U) (p : Path a z), ∃ F r, Continuation f (fun t => (p t : ℂ)) F r

/-- Step 3, part (b): homotopic paths. -/
lemma homotopic (all : Everywhere f a) {p q : Path a b} (h : p.Homotopic q)
    (hF : Continuation f (fun t => (p t : ℂ)) F r) (hG : Continuation f (fun t => (q t : ℂ)) G s) :
    F 1 =ᶠ[𝓝 (b : ℂ)] G 1 := by
  obtain ⟨H⟩ := h
  -- the path `γ_u` and a continuation along it
  choose R ρ hR using fun u => all b (H.eval u)
  let γ : I → C(I, ℂ) := fun u => ⟨fun t => (H.eval u t : ℂ), by fun_prop⟩
  have e0 u : γ u 0 = a := congrArg Subtype.val (H.eval u).source
  have e1 u : γ u 1 = b := congrArg Subtype.val (H.eval u).target
  have cH : Continuous fun x : I × I => (H x : ℂ) := by fun_prop
  have P : ∀ u, R u 1 =ᶠ[𝓝 (b : ℂ)] R 0 1 := by
    refine spread (a := 0) (fun u => ?_) (EventuallyEq.refl _ _)
    obtain ⟨ε, he, hε⟩ := neighbours (γ u) (hR u)
    obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous cH) ε he
    filter_upwards [ball_mem_nhds u hd] with v hv
    have same : R v 1 =ᶠ[𝓝 (b : ℂ)] R u 1 := by
      have := (hε (γ v) ((e0 v).trans (e0 u).symm) ((e1 v).trans (e1 u).symm) fun t =>
        hδ (a := (v, t)) (b := (u, t)) (by
          rw [Prod.dist_eq, dist_self]; exact max_lt hv hd)).2 _ _ (hR v)
      rwa [e1 u] at this
    exact ⟨fun h => same.symm.trans h, fun h => same.trans h⟩
  have A := onePath hF (by have := hR 0; rwa [H.eval_zero] at this)
  have B := onePath hG (by have := hR 1; rwa [H.eval_one] at this)
  rw [p.target] at A
  rw [q.target] at B
  exact (A.trans (P 1).symm).trans B.symm

/-- Any two paths with the same ends are homotopic if every loop at `a` is. -/
lemma sameEnds (simple : ∀ l : Path a a, l.Homotopic (Path.refl a)) (p q : Path a b) :
    p.Homotopic q := by
  have L {x y z w : U} := Loops.GroupLaws.laws (a := x) (b := y) (c := z) (d := w)
  have h1 : p.Homotopic (p.trans (q.symm.trans q)) :=
    ((L p p (.refl b) (.refl b) (.refl b)).2.2.2.1).trans (Loops.GroupLaws.join (.refl p)
      (by simpa using ((L q.symm q.symm q q q.symm).2.2.2.2).symm))
  have h2 : (p.trans (q.symm.trans q)).Homotopic ((p.trans q.symm).trans q) :=
    ((L p p q.symm q.symm q).2.1).symm
  exact ((h1.trans h2).trans (Loops.GroupLaws.join (simple _) (.refl q))).trans
    (L q q q.symm q.symm q).2.2.1

/-- Step 4: follow first `p` and then a path inside the last disc. The result does not change. -/
lemma prolong {p : Path a b} (hF : Continuation f (fun t => (p t : ℂ)) F r) (q : Path b c)
    (hq : ∀ t, (q t : ℂ) ∈ ball (b : ℂ) (r 1)) :
    ∃ s, Continuation f (fun t => (p.trans q t : ℂ))
      (fun t => if t.1 ≤ 1/2 then F (projIcc 0 1 zero_le_one (2*t.1)) else F 1) s := by
  let φ : I → I := fun t => projIcc 0 1 zero_le_one (2*t.1)
  let w : I → ℂ := fun t => (p.trans q t : ℂ)
  have cφ : Continuous φ := by unfold φ; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have low {t : I} (h : t.1 ≤ 1/2) : w t = p (φ t) := by
    simp only [w, Path.trans, Path.coe_mk_mk, Function.comp_apply]
    rw [ite_eq_left (by exact h)]; rfl
  have high {t : I} (h : ¬ t.1 ≤ 1/2) : w t ∈ ball (b : ℂ) (r 1) := by
    simp only [w, Path.trans, Path.coe_mk_mk, Function.comp_apply]
    rw [ite_eq_right (by exact h)]; exact hq _
  have mid {t : I} (h : t.1 = 1/2) : φ t = 1 := by
    ext; simp [φ, h]
  have p1 : (p 1 : ℂ) = b := congrArg Subtype.val p.target
  refine ⟨fun t => if t.1 ≤ 1/2 then r (φ t) else r 1 - dist (w t) b,
    ⟨fun t => ?_, fun t => ?_, ?_, fun t => ?_⟩⟩
  · by_cases h : t.1 ≤ 1/2
    · simp only [h, ite_true]; exact hF.pos _
    · simp only [h, ite_false]; exact sub_pos.2 (high h)
  · change DifferentiableOn ℂ _ (ball (w t) _)
    by_cases h : t.1 ≤ 1/2
    · simp only [h, ite_true, low h]; exact hF.hol _
    · simp only [h, ite_false]
      have := hF.hol 1
      simp only [p1] at this
      exact this.mono (ball_subset_ball' (by linarith))
  · change _ =ᶠ[𝓝 (w 0)] _
    have h : ((0:I):ℝ) ≤ 1/2 := by simp
    have z : φ 0 = 0 := by ext; simp [φ]
    simp only [h, ite_true, low h]
    change F (φ 0) =ᶠ[_] _
    rw [z]; exact hF.start
  · change ∀ᶠ x in 𝓝 t, w x ∈ ball (w t) _ ∧ _ =ᶠ[𝓝 (w x)] _
    rcases lt_trichotomy t.1 (1/2) with h | h | h
    · -- the first half
      have e : ∀ᶠ x : I in 𝓝 t, x.1 < 1/2 :=
        (isOpen_lt continuous_subtypeVal continuous_const).mem_nhds h
      filter_upwards [e, cφ.continuousAt.eventually (hF.near (φ t))] with x hx k
      simp only [h.le, hx.le, ite_true, low]
      exact k
    · -- the middle, where the first path ends
      have k := cφ.continuousAt.eventually (hF.near (φ t))
      filter_upwards [k] with x hx
      by_cases l : x.1 ≤ 1/2
      · simp only [h.le, l, ite_true, low]; exact hx
      · simp only [h.le, l, ite_true, ite_false, low h.le]
        change w x ∈ ball (p (φ t) : ℂ) (r (φ t)) ∧ F 1 =ᶠ[_] F (φ t)
        rw [mid h, p1]; exact ⟨high l, .refl _ _⟩
    · -- the second half
      have h' := not_le.2 h
      have e : ∀ᶠ x : I in 𝓝 t, 1/2 < x.1 :=
        (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds h
      filter_upwards [e, cw.continuousAt.eventually
        (ball_mem_nhds (w t) (sub_pos.2 (high h')))] with x hx k
      simp only [h', not_le.2 hx, ite_false]
      exact ⟨k, .refl _ _⟩

/-- `ana.complex.monodromy.proof`. In (c) the region is simply connected in the sense of the atom:
any two points are joined by a path, and every loop at `a` is homotopic to the constant one. -/
theorem monodromy :
    (∀ (f : ℂ → ℂ) (γ : C(I, ℂ)) (F G : I → ℂ → ℂ) (r s : I → ℝ),
      Continuation f γ F r → Continuation f γ G s → F 1 =ᶠ[𝓝 (γ 1)] G 1) ∧
    ∀ (U : Set ℂ) (a : U) (f : ℂ → ℂ), IsOpen U → AnalyticAt ℂ f a → Everywhere f a →
      (∀ (b : U) (p q : Path a b), p.Homotopic q → ∀ F G r s,
        Continuation f (fun t => (p t : ℂ)) F r → Continuation f (fun t => (q t : ℂ)) G s →
        F 1 =ᶠ[𝓝 (b : ℂ)] G 1) ∧
      (PathConnectedSpace U → (∀ l : Path a a, l.Homotopic (Path.refl a)) →
        ∃ A : ℂ → ℂ, (DifferentiableOn ℂ A U ∧ A =ᶠ[𝓝 (a : ℂ)] f) ∧
          ∀ B : ℂ → ℂ, DifferentiableOn ℂ B U → B =ᶠ[𝓝 (a : ℂ)] f → EqOn B A U) := by
  refine ⟨fun f γ F G r s => onePath, fun U a f o hf all => ⟨fun b p q h F G r s =>
    homotopic all h, fun con simple => ?_⟩⟩
  choose R ρ hR using fun z : U => all z (PathConnectedSpace.somePath a z)
  -- the common value of the results at `z`
  classical
  let A : ℂ → ℂ := fun z => if h : z ∈ U then R ⟨z, h⟩ 1 z else 0
  have near (z : U) (p : Path a z) (F r) (hF : Continuation f (fun t => (p t : ℂ)) F r) :
      A =ᶠ[𝓝 (z : ℂ)] F 1 := by
    obtain ⟨η, hs, sub⟩ := Metric.isOpen_iff.1 (o.inter (isOpen_ball (x := (z:ℂ)) (ε := r 1))) z
      ⟨z.2, mem_ball_self (hF.pos 1)⟩
    filter_upwards [ball_mem_nhds (z:ℂ) hs] with w hw
    -- follow first `p` and then the segment from `z` to `w`
    have inside (t : I) : Path.segment (z:ℂ) w t ∈ ball (z:ℂ) η :=
      (convex_ball _ _).segment_subset (mem_ball_self hs) hw
        (by rw [← Path.range_segment]; exact mem_range_self t)
    let q : Path z ⟨w, (sub hw).1⟩ :=
      { toFun := fun t => ⟨Path.segment (z:ℂ) w t, (sub (inside t)).1⟩
        continuous_toFun := by fun_prop
        source' := by ext; simp
        target' := by ext; simp }
    obtain ⟨s, hs⟩ := prolong hF q fun t => (sub (inside t)).2
    have := homotopic all (sameEnds simple _ (p.trans q)) (hR ⟨w, (sub hw).1⟩) hs
    have h1 : ¬ ((1:I):ℝ) ≤ 1/2 := by norm_num
    simp only [h1, ite_false] at this
    have v := this.eq_of_nhds
    simp only [A, (sub hw).1, dite_true]
    exact v
  have hA : DifferentiableOn ℂ A U := fun z hz => by
    have h := hR ⟨z, hz⟩
    have d := (h.hol 1).differentiableAt (ball_mem_nhds _ (h.pos 1))
    rw [show ((PathConnectedSpace.somePath a ⟨z, hz⟩ 1 : U) : ℂ) = z from
      congrArg Subtype.val (Path.target _)] at d
    exact (d.congr_of_eventuallyEq (near ⟨z, hz⟩ _ _ _ h)).differentiableWithinAt
  have start : A =ᶠ[𝓝 (a : ℂ)] f := by
    -- the constant path
    obtain ⟨η, hs, hd⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
    exact near a (Path.refl a) (fun _ => f) (fun _ => η) ⟨fun _ => hs,
      fun _ z hz => (hd z hz).differentiableAt.differentiableWithinAt, .refl _ _,
      fun _ => .of_forall fun _ => ⟨mem_ball_self hs, .refl _ _⟩⟩
  refine ⟨A, ⟨hA, start⟩, fun B hB eB => ?_⟩
  have conn : IsPreconnected U :=
    (isPathConnected_iff_pathConnectedSpace.2 con).isConnected.isPreconnected
  exact (hB.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq (hA.analyticOnNhd o) conn a.2
    (eB.trans start.symm)

end Region
end Arche.Lessons.EntirePaths.Monodromy
