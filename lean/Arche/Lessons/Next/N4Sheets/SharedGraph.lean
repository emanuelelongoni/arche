import Arche.Lessons.Next.N4Sheets.Closure
import Arche.Lessons.Next.N4Sheets.SharedC
import Arche.Lessons.Coverings.FigureEightSpace
import Arche.Lessons.SurfaceWords.GraphGroup

/-!
Coverings of the figure eight made of graphs. For permutations `α a`, `α b` of a set `V` the graph has
the vertices `V` and from each `v` an edge `a` to `α a v` and an edge `b` to `α b v`. The loops of the
figure eight permute the fibre by `α a` and `α b`. And the group of a graph with a spanning tree is free
on the edges outside the tree.
-/

namespace Arche.Lessons.Next.N4Sheets.SharedGraph
open Set _root_.Topology unitInterval MulOpposite
open Arche.Lessons.Coverings
open FigureEightSpace (X Arcs point loop F e)
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.Points Arche.Lessons.SurfaceWords.SideGraph
open Arche.Lessons.SurfaceWords.SidePaths Arche.Lessons.SurfaceWords.GraphGroup

noncomputable section

/-! ### The graph of two permutations -/

section Graph
variable {V : Type} [TopologicalSpace V] [DiscreteTopology V] (α : Bool → Equiv.Perm V)

/-- One interval for each vertex and each letter. -/
abbrev Bars (V : Type) := (V × Bool) × I
def name (z : Bars V) : V ⊕ Bars V :=
  if z.2 = 0 then .inl z.1.1 else if z.2 = 1 then .inl (α z.1.2 z.1.1) else .inr z

/-- The edge `b` from `v` begins at `v` and ends at `α b v`. -/
abbrev G := Quotient (Setoid.ker (name α))
def bar (z : Bars V) : G α := Quotient.mk _ z
def vtx (v : V) : G α := bar α ((v, false), 0)

omit [TopologicalSpace V] [DiscreteTopology V] in
lemma bar_eq {z w : Bars V} : bar α z = bar α w ↔ name α z = name α w := Quotient.eq
lemma bar_zero (v : V) (b : Bool) : bar α ((v, b), 0) = vtx α v := (bar_eq α).mpr (by simp [name])
lemma bar_one (v : V) (b : Bool) : bar α ((v, b), 1) = vtx α (α b v) :=
  (bar_eq α).mpr (by simp [name])
lemma vtx_inj : Function.Injective (vtx α) := fun v w h => by
  simpa [name] using (bar_eq α).mp h
omit [DiscreteTopology V] in
lemma bar_quot : IsQuotientMap (bar α) := isQuotientMap_quotient_mk'

omit [TopologicalSpace V] [DiscreteTopology V] in
lemma ends {z w : Bars V} (h : name α z = name α w) : z = w ∨ (IsEnd z.2 ∧ IsEnd w.2) := by
  unfold name at h
  by_cases a : z.2 = 0 <;> by_cases b : w.2 = 0 <;> by_cases c : z.2 = 1 <;>
    by_cases d : w.2 = 1 <;> simp_all [IsEnd]

lemma edges : Edges (bar α) where
  quot := bar_quot α
  meet _ _ _ _ h := (ends α ((bar_eq α).mp h)).imp (fun h => Prod.ext_iff.mp h) id

abbrev cd := FigureEightSpace.code
lemma cd_end {z : Arcs} (h : IsEnd z.2) : cd z = none := ite_eq_left h
def arc (z : Bars V) : Arcs := ⟨z.1.2, z.2⟩
abbrev mkX (z : Arcs) : X := Quotient.mk _ z
lemma mkX_eq {z w : Arcs} : mkX z = mkX w ↔ cd z = cd w := Quotient.eq

lemma qX : IsQuotientMap mkX := isQuotientMap_quotient_mk'

/-- Each edge goes to the edge with the same letter. -/
def pr : G α → X := Quotient.lift (fun z => mkX (arc z)) fun z w h => by
  rcases ends α h with rfl | ⟨h, h'⟩
  · rfl
  · refine mkX_eq.mpr ?_
    rw [cd_end (z := arc z) h, cd_end (z := arc w) h']

lemma arc_cont : Continuous (arc : Bars V → Arcs) := by
  refine continuous_prod_of_discrete_left.mpr fun a => ?_
  exact (continuous_sigmaMk : Continuous (@Sigma.mk Bool (fun _ => I) a.2))

lemma pr_cont : Continuous (pr α) :=
  Continuous.quotient_lift (continuous_quotient_mk'.comp arc_cont) _

/-- Copies of an open set `U`: the copy `v` over the point `z` is `s v z`, and `J` finds the copy. -/
lemma copies {U : Set X} (oU : IsOpen U) (s : V → Arcs → Bars V) (J : Bars V → V)
    (cs : ∀ v, ContinuousOn (s v) (mkX ⁻¹' U)) (cJ : ContinuousOn J (mkX ∘ arc ⁻¹' U))
    (rs : ∀ v z w, mkX z ∈ U → cd z = cd w → bar α (s v z) = bar α (s v w))
    (rJ : ∀ z w, mkX (arc z) ∈ U → name α z = name α w → J z = J w)
    (as : ∀ v z, arc (s v z) = z) (sJ : ∀ w, s (J w) (arc w) = w) (Js : ∀ v z, J (s v z) = v) :
    Closure.Sections (pr α) U fun v (y : U) => bar α (s v (Quotient.out y.1)) := by
  have hout (y : X) : mkX (Quotient.out y) = y := Quotient.out_eq y
  have proj (v) (a : U) : pr α (bar α (s v (Quotient.out a.1))) = a := by
    change mkX (arc _) = _
    rw [as, hout]
  have back (w) (h : mkX (arc w) ∈ U) : bar α (s (J w) (Quotient.out (mkX (arc w)))) = bar α w := by
    rw [rs _ _ (arc w) (by rwa [hout]) (mkX_eq.mp (hout _)), sJ]
  refine ⟨fun v => ?_, proj, fun v => ?_, ?_, ?_⟩
  · rw [(qX.restrictPreimage_isOpen oU).continuous_iff]
    refine ((bar_quot α).continuous.comp (continuousOn_iff_continuous_domRestrict.mp (cs v))).congr ?_
    rintro ⟨z, hz⟩
    exact rs v z _ hz (mkX_eq.mp (hout _).symm)
  · rw [← (bar_quot α).isOpen_preimage]
    have : bar α ⁻¹' range (fun y : U => bar α (s v (Quotient.out y.1))) =
        (mkX ∘ arc ⁻¹' U) ∩ J ⁻¹' {v} := by
      ext w
      constructor
      · rintro ⟨y, hy⟩
        have m : mkX (arc w) ∈ U := by
          have := congrArg (pr α) hy
          rw [proj] at this
          exact (this ▸ y.2 : pr α (bar α w) ∈ U)
        exact ⟨m, (rJ _ _ m ((bar_eq α).mp hy.symm)).trans (Js _ _)⟩
      · rintro ⟨m, rfl⟩
        exact ⟨⟨_, m⟩, back w m⟩
    rw [this]
    exact cJ.isOpen_inter_preimage (oU.preimage (qX.continuous.comp arc_cont)) (isOpen_discrete _)
  · rintro ⟨w⟩ h
    exact ⟨J w, ⟨_, h⟩, back w h⟩
  · intro v v' a b h
    have m : mkX (arc (s v (Quotient.out a.1))) ∈ U := by rw [as, hout]; exact a.2
    have := rJ _ _ m ((bar_eq α).mp h)
    rwa [Js, Js] at this

lemma code_end {z w : Arcs} (h : cd z = cd w) : z = w ∨ (IsEnd z.2 ∧ IsEnd w.2) := by
  simp only [cd, FigureEightSpace.code] at h
  split_ifs at h with a b
  · exact Or.inr ⟨a, b⟩
  · exact Or.inl (Option.some.inj h)

lemma end_code {z : Arcs} (h : IsEnd z.2) : mkX z = point :=
  mkX_eq.mpr ((cd_end h).trans (cd_end (z := ⟨false, 0⟩) (Or.inl rfl)).symm)

lemma snd_cont : Continuous fun z : Arcs => z.2 := continuous_sigma fun _ => continuous_id

lemma half_ne {t : I} (h : IsEnd t) : (t : ℝ) ≠ 1 / 2 := by
  rcases h with rfl | rfl <;> norm_num

/-- Over the middle part of the edges there are the copies of the edges, and over a small neighbourhood
of the vertex there is one copy around each `v`. -/
theorem covering : IsCoveringMap (pr α) := by
  refine Closure.covering.{0} (pr_cont α) fun y => ?_
  by_cases hy : y = point
  · -- around the vertex
    let U : Set X := {y | ∀ z : Arcs, mkX z = y → (z.2 : ℝ) ≠ 1 / 2}
    have mem (z : Arcs) : mkX z ∈ U ↔ (z.2 : ℝ) ≠ 1 / 2 := by
      refine ⟨fun h => h z rfl, fun h w hw => ?_⟩
      rcases code_end (mkX_eq.mp hw) with rfl | ⟨h, -⟩
      · exact h
      · exact half_ne h
    have pre : mkX ⁻¹' U = {z : Arcs | (z.2 : ℝ) ≠ 1 / 2} := by ext z; exact mem z
    have oU : IsOpen U := by
      rw [← qX.isOpen_preimage, pre]
      exact isOpen_ne_fun (continuous_subtypeVal.comp snd_cont) continuous_const
    let s (v : V) (z : Arcs) : Bars V :=
      ((if (z.2 : ℝ) < 1 / 2 then v else (α z.1).symm v, z.1), z.2)
    let J (w : Bars V) : V := if (w.2 : ℝ) < 1 / 2 then w.1.1 else α w.1.2 w.1.1
    have fstc : Continuous fun z : Arcs => z.1 := continuous_sigma fun _ => continuous_const
    refine ⟨U, V, _, ?_, oU, copies α oU s J (fun v => ?_) ?_ ?_ ?_ (fun _ _ => rfl) ?_ ?_⟩
    · rw [hy]; exact (mem ⟨false, 0⟩).mpr (by norm_num)
    · rw [pre]
      intro z hz
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.prodMk (ContinuousAt.prodMk ?_ fstc.continuousAt) snd_cont.continuousAt
      have cr : Continuous fun z : Arcs => (z.2 : ℝ) := continuous_subtypeVal.comp snd_cont
      rcases lt_or_gt_of_ne hz with h | h
      · refine (continuousAt_const (y := v)).congr ?_
        filter_upwards [cr.continuousAt.eventually_lt continuousAt_const h] with w hw
        rw [ite_eq_left hw]
      · have c : Continuous fun z : Arcs => (α z.1).symm v :=
          (continuous_of_discreteTopology (f := fun b => (α b).symm v)).comp fstc
        refine c.continuousAt.congr ?_
        filter_upwards [continuousAt_const.eventually_lt cr.continuousAt h] with w hw
        rw [ite_eq_right (not_lt.mpr hw.le)]
    · intro z hz
      have hz : (z.2 : ℝ) ≠ 1 / 2 := (mem _).mp hz
      refine ContinuousAt.continuousWithinAt ?_
      have cr : Continuous fun z : Bars V => (z.2 : ℝ) := by fun_prop
      rcases lt_or_gt_of_ne hz with h | h
      · refine (continuous_fst.comp continuous_fst).continuousAt.congr ?_
        filter_upwards [cr.continuousAt.eventually_lt continuousAt_const h] with w hw
        exact (ite_eq_left hw).symm
      · have c : Continuous fun z : Bars V => α z.1.2 z.1.1 :=
          (continuous_of_discreteTopology (f := fun p : V × Bool => α p.2 p.1)).comp continuous_fst
        refine c.continuousAt.congr ?_
        filter_upwards [continuousAt_const.eventually_lt cr.continuousAt h] with w hw
        exact (ite_eq_right (not_lt.mpr hw.le)).symm
    · have at' (v) (z : Arcs) (h : IsEnd z.2) : bar α (s v z) = vtx α v := by
        obtain ⟨b, t⟩ := z
        rcases h with h | h <;> (dsimp only at h; subst h)
        · simp only [s]
          rw [ite_eq_left (by norm_num), bar_zero]
        · simp only [s]
          rw [ite_eq_right (by norm_num), bar_one, Equiv.apply_symm_apply]
      intro v z w _ h
      rcases code_end h with rfl | ⟨h, h'⟩
      · rfl
      · rw [at' v z h, at' v w h']
    · have at' (z : Bars V) (h : IsEnd z.2) : name α z = .inl (J z) := by
        obtain ⟨b, t⟩ := z
        rcases h with h | h <;> (dsimp only at h; subst h)
        · simp only [J, name, ite_true]
          rw [ite_eq_left (by norm_num)]
        · simp only [J, name, one_ne_zero, ite_false, ite_true]
          rw [ite_eq_right (by norm_num)]
      intro z w _ h
      rcases ends α h with rfl | ⟨a, b⟩
      · rfl
      · rw [at' z a, at' w b] at h
        exact Sum.inl.inj h
    · rintro ⟨⟨v, b⟩, t⟩
      by_cases h : (t : ℝ) < 1 / 2 <;>
        simp only [s, J, arc, h, ite_true, ite_false, Equiv.symm_apply_apply]
    · intro v z
      by_cases h : (z.2 : ℝ) < 1 / 2 <;>
        simp only [s, J, h, ite_true, ite_false, Equiv.apply_symm_apply]
  · -- the middle part of the edges
    let U : Set X := {point}ᶜ
    have mem (z : Arcs) : mkX z ∈ U ↔ ¬ IsEnd z.2 := by
      refine not_congr ⟨fun h => ?_, end_code⟩
      rcases code_end (mkX_eq.mp (h : mkX z = mkX ⟨false, 0⟩)) with rfl | ⟨h, -⟩
      · exact Or.inl rfl
      · exact h
    have oU : IsOpen U := by
      rw [← qX.isOpen_preimage]
      have : mkX ⁻¹' U = (fun z : Arcs => z.2) ⁻¹' {t | IsEnd t}ᶜ := by ext z; exact mem z
      rw [this]
      exact isEnd_closed.isOpen_compl.preimage snd_cont
    have fstc : Continuous fun z : Arcs => z.1 := continuous_sigma fun _ => continuous_const
    refine ⟨U, V, _, hy, oU, copies α oU (fun v z => ((v, z.1), z.2)) (fun w => w.1.1)
      (fun v => ((continuous_const.prodMk fstc).prodMk snd_cont).continuousOn)
      (continuous_fst.comp continuous_fst).continuousOn (fun v z w hz h => ?_) (fun z w hz h => ?_)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)⟩
    · rcases code_end h with rfl | ⟨h, -⟩
      · rfl
      · exact absurd h ((mem z).mp hz)
    · rcases ends α h with rfl | ⟨h, -⟩
      · rfl
      · exact absurd h ((mem _).mp hz)

/-! ### The loops permute the fibre -/

omit [TopologicalSpace V] [DiscreteTopology V] in
lemma pr_vtx (v : V) : pr α (vtx α v) = point := rfl

/-- The fibre over the vertex consists of the vertices. -/
def fibre : V ≃ ↥(pr α ⁻¹' {point}) :=
  Equiv.ofBijective (fun v => ⟨vtx α v, rfl⟩) ⟨fun v w h => vtx_inj α (congrArg Subtype.val h), by
    rintro ⟨⟨⟨⟨v, b⟩, t⟩⟩, h⟩
    have h : mkX ⟨b, t⟩ = mkX ⟨false, 0⟩ := h
    have : IsEnd t := by
      rcases code_end (mkX_eq.mp h) with h | ⟨h, -⟩
      · exact Or.inl (congrArg (fun z : Arcs => z.2) h)
      · exact h
    rcases this with rfl | rfl
    · exact ⟨v, Subtype.ext (bar_zero α v b).symm⟩
    · exact ⟨α b v, Subtype.ext (bar_one α v b).symm⟩⟩

/-- The class of the edge `b` of the figure eight as a loop. -/
abbrev lp (b : Bool) : FundamentalGroup X point := FundamentalGroup.fromPath (.mk (loop b))

/-- The edge `b` of the graph as a path. -/
def step (v : V) (b : Bool) : Path (vtx α v) (vtx α (α b v)) :=
  ⟨⟨fun t => bar α ((v, b), t), (bar_quot α).continuous.comp (by fun_prop)⟩, bar_zero α v b,
    bar_one α v b⟩

/-- The loop `b` takes the sheet `v` to the sheet `α b v`. -/
lemma moves (b : Bool) (v : V) :
    (covering α).monodromyPerm point (lp b) (fibre α v) = fibre α (α b v) :=
  Subtype.ext (((covering α).monodromy_eq_apply_one (γ := loop b) (e := fibre α v)
    (Γ := (step α v b).toContinuousMap) rfl (step α v b).source).trans (step α v b).target)

/-- The permutation of `V` that belongs to a loop. -/
def act : FundamentalGroup X point →* Equiv.Perm V :=
  (FreeGroup.lift α).comp FigureEightSpace.free.choose.toMonoidHom

omit [TopologicalSpace V] [DiscreteTopology V] in
lemma act_lp (b : Bool) : act α (lp b) = α b := by
  change FreeGroup.lift α (FigureEightSpace.free.choose _) = _
  rw [FigureEightSpace.free.choose_spec b, FreeGroup.lift_apply_of]

/-- A homomorphism on the loops is determined by `a` and `b`. -/
lemma loops_ext {H : Type*} [Group H] {f g : FundamentalGroup X point →* H}
    (h : ∀ b, f (lp b) = g (lp b)) : f = g := by
  let ψ := FigureEightSpace.free.choose
  have hψ := FigureEightSpace.free.choose_spec
  have : f.comp ψ.symm.toMonoidHom = g.comp ψ.symm.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun b => ?_
    change f (ψ.symm (e b)) = g (ψ.symm (e b))
    rw [← hψ b, ψ.symm_apply_apply]; exact h b
  ext x
  have := DFunLike.congr_fun this (ψ x)
  simpa using this

lemma monodromy (g : FundamentalGroup X point) (v : V) :
    (covering α).monodromyPerm point g (fibre α v) = fibre α (act α g v) := by
  have : (covering α).monodromyPerm point =
      (fibre α).permCongrHom.toMonoidHom.comp (act α) := loops_ext fun b => by
    refine Equiv.ext fun x => ?_
    obtain ⟨v, rfl⟩ := (fibre α).surjective x
    rw [moves]
    simp [act_lp, Equiv.permCongrHom]
  rw [this]
  simp [Equiv.permCongrHom]

omit [TopologicalSpace V] [DiscreteTopology V] in
/-- The permutations of the loops are those that `α a` and `α b` generate. -/
lemma act_range : (act α).range = Subgroup.closure (range α) := by
  rw [act, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (MulEquiv.surjective _),
    ← MonoidHom.range_eq_map, FreeGroup.range_lift_eq_closure]

/-- If the edges join all vertices, the graph is path connected. -/
lemma conn (v₀ : V) (h : ∀ S : Set V, v₀ ∈ S → (∀ b, ∀ v ∈ S, α b v ∈ S) → S = univ) :
    PathConnectedSpace (G α) := by
  have a (v : V) : Joined (vtx α v₀) (vtx α v) := by
    have := h {v | Joined (vtx α v₀) (vtx α v)} (.refl _) fun b v hv => hv.trans ⟨step α v b⟩
    exact (this ▸ mem_univ v : v ∈ {v | Joined (vtx α v₀) (vtx α v)})
  have b (y : G α) : Joined (vtx α v₀) y := by
    obtain ⟨⟨⟨v, b⟩, t⟩, rfl⟩ := (bar_quot α).surjective y
    refine (a v).trans ⟨⟨⟨fun s => bar α ((v, b), s * t),
      (bar_quot α).continuous.comp (by fun_prop)⟩, ?_, ?_⟩⟩
    · simp [bar_zero]
    · simp
  exact ⟨⟨vtx α v₀⟩, fun y z => (b y).symm.trans (b z)⟩

end Graph

/-! ### A spanning tree gives a free group -/

/-- `top.coverings.graph-free`: `w x` is the way in the tree from `v₀` to `x`, and `Out` are the edges
outside the tree. The loops of these edges, with the ways in the tree, are a free basis. -/
theorem free {L Y V : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [TopologicalSpace L]
    [DiscreteTopology L] {κ : L × I → Y} (h : Edges κ) (c : V → Y) (inj : Function.Injective c)
    (ver : ∀ v, c v ∈ verts κ) (s t : L → V) (E : ∀ a, Path (c (s a)) (c (t a)))
    (hE : ∀ a u, E a u = κ (a, u)) (v₀ : V) (Out : L → Prop) (w : ∀ x, Path (c v₀) (c x))
    (w0 : ∀ {G : Type} [Group G] (W : Val Y G), W.val (w v₀) = 1)
    (tr : ∀ {G : Type} [Group G] (W : Val Y G) (a), ¬ Out a →
      W.val (w (s a)) * W.val (E a) * (W.val (w (t a)))⁻¹ = 1)
    (flat : ∀ {G : Type} [Group G] (W : Val Y G), (∀ a, ¬ Out a → W.val (E a) = 1) →
      ∀ x, W.val (w x) = 1) :
    ∃ ψ : (FundamentalGroup Y (c v₀))ᵐᵒᵖ ≃* FreeGroup {a // Out a},
      ∀ a : {a // Out a}, ψ (op (cls ((w (s a)).trans ((E a).trans (w (t a)).symm)))) = .of a := by
  classical
  have ed {G : Type} [Group G] (W : Val Y G) (a) : W.val (edge h.quot.continuous a) = W.val (E a) :=
    W.congr fun u => (hE a u).symm
  obtain ⟨d, hd⟩ := exists_ways (c v₀)
  let P := (FundamentalGroup Y (c v₀))ᵐᵒᵖ
  let D : Val Y P := loops d
  have hD (p : Path (c v₀) (c v₀)) : D.val p = op (cls p) := loops_loop d hd p
  obtain ⟨Φ, hΦ⟩ := exists_val h fun a : L =>
    if h : Out a then FreeGroup.of (⟨a, h⟩ : {a // Out a}) else 1
  have hΦ (a) : Φ.val (E a) = if h : Out a then FreeGroup.of (⟨a, h⟩ : {a // Out a}) else 1 := by
    rw [← ed, hΦ]
  have fl := flat Φ fun a ha => by rw [hΦ, dite_eq_right ha]
  let γ (a : L) : Path (c v₀) (c v₀) := (w (s a)).trans ((E a).trans (w (t a)).symm)
  have hs (a) (ha : Out a) : homOp Φ (c v₀) (op (cls (γ a))) = .of ⟨a, ha⟩ := by
    rw [homOp_cls, Φ.trans, Φ.trans, Φ.symm, fl, fl, hΦ, dite_eq_left ha]
    simp
  let f : FreeGroup {a // Out a} →* P := FreeGroup.lift fun a => op (cls (γ a))
  -- the values of the edges together with the ways in the tree to their ends
  let g : Y → P := Function.extend c (fun x => D.val (w x)) 1
  have hg (x) : g (c x) = D.val (w x) := inj.extend_apply _ _ _
  let D' : Val Y P :=
    { val := fun {y z} p => g y * D.val p * (g z)⁻¹
      homotopic := fun k => by rw [D.homotopic k]
      trans := fun p r => by rw [D.trans]; group }
  have hD' {x y} (p : Path (c x) (c y)) : D'.val p = D.val (w x) * D.val p * (D.val (w y))⁻¹ := by
    change g _ * _ * (g _)⁻¹ = _
    rw [hg, hg]
  refine ⟨MonoidHom.toMulEquiv (homOp Φ (c v₀)) f ?_ ?_, fun a => hs a.1 a.2⟩
  · refine MonoidHom.ext fun a => ?_
    obtain ⟨p, hp⟩ := cls_surj a.unop
    obtain rfl : a = op (cls p) := by rw [hp]; rfl
    have := val_unique h (Φ := mapVal f Φ) (Ψ := D') (fun a => by
      rw [ed, ed, hD']
      change f (Φ.val _) = _
      rw [hΦ]
      by_cases ha : Out a
      · rw [dite_eq_left ha, FreeGroup.lift_apply_of, ← hD, D.trans, D.trans, D.symm, mul_assoc]
      · rw [dite_eq_right ha, map_one, tr D a ha]) (ver v₀) (ver v₀) p
    rw [hD', w0, one_mul, inv_one, mul_one, hD] at this
    exact this
  · refine FreeGroup.ext_hom _ _ fun a => ?_
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hs a.1 a.2]; rfl

end

end Arche.Lessons.Next.N4Sheets.SharedGraph
