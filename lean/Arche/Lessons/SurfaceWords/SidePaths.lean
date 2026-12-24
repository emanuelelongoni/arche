import Arche.Lessons.SurfaceWords.SideGraph

/-! The paths in a finite graph: a rule for paths is determined by its values on the edges (`val_unique`).
A path near a vertex can be deformed to the vertex, and a path inside an edge to a segment. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.DiscLoop Arche.Lessons.SurfaceWords.Points
open Arche.Lessons.SurfaceWords.SideGraph
namespace Arche.Lessons.SurfaceWords.SidePaths
noncomputable section

variable {L Y G : Type*} [TopologicalSpace Y] [TopologicalSpace L] [DiscreteTopology L] [Group G]
  {κ : L × I → Y} (h : Edges κ)

/-- Change the values at the points. -/
def gauge (Φ : Val Y G) (g : Y → G) : Val Y G where
  val {y z} p := g y * Φ.val p * (g z)⁻¹
  homotopic e := by rw [Φ.homotopic e]
  trans p q := by rw [Φ.trans]; group

/-- A deformation of a path with moving ends. -/
lemma val_deform (Φ : Val Y G) (K : C(I × I, Y)) :
    Φ.val (⟨K.comp ⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩ : Path (K (0, 0)) (K (0, 1))) =
      Φ.val (⟨K.comp ⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩ : Path (K (0, 0)) (K (1, 0))) *
      Φ.val (⟨K.comp ⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩ : Path (K (1, 0)) (K (1, 1))) *
      (Φ.val (⟨K.comp ⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩ : Path (K (0, 1)) (K (1, 1))))⁻¹ := by
  let a : Path ((0, 0) : I × I) (0, 1) := (Path.refl 0).prod Path.id
  let b : Path ((0, 0) : I × I) (1, 0) := Path.id.prod (Path.refl 0)
  let c : Path ((1, 0) : I × I) (1, 1) := (Path.refl 1).prod Path.id
  let d : Path ((0, 1) : I × I) (1, 1) := Path.id.prod (Path.refl 1)
  have key : (a.trans d).Homotopic (b.trans c) := by
    have : ContractibleSpace (I × I) := by
      have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
      infer_instance
    exact SimplyConnectedSpace.paths_homotopic _ _
  have := (Φ.comap K).homotopic key
  rw [(Φ.comap K).trans, (Φ.comap K).trans] at this
  rw [eq_mul_inv_iff_mul_eq]
  exact this

/-- The end to which a point of an edge is pushed. -/
def near (t : I) : I := if (t : ℝ) < 1 / 2 then 0 else 1

lemma isEnd_near (t : I) : IsEnd (near t) := by unfold near IsEnd; split <;> simp

lemma near_end {t : I} (ht : IsEnd t) : near t = t := by
  rcases ht with rfl | rfl <;> norm_num [near]

lemma continuousAt_near {t : I} (ht : (t : ℝ) ≠ 1 / 2) : ContinuousAt near t := by
  rcases lt_or_gt_of_ne ht with l | l
  · have : near =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_subtypeVal continuous_const).mem_nhds l] with u hu
      exact ite_eq_left hu
    exact this.continuousAt
  · have m : {t : I | (1 / 2 : ℝ) < t} ∈ 𝓝 t :=
      (isOpen_lt continuous_const continuous_subtypeVal).mem_nhds l
    have : near =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [m] with u hu
      exact ite_eq_right (not_lt.mpr (le_of_lt hu))
    exact this.continuousAt

/-- The way from `t` to its end. -/
def way (t s : I) : I := ⟨t + s * (near t - t), line_mem (convex_Icc (0 : ℝ) 1) t.2 (near t).2 s⟩

lemma way_end {t : I} (ht : IsEnd t) (s : I) : way t s = t := by
  apply Subtype.ext; simp [way, near_end ht]

include h

/-- The stars can be deformed to the vertices. -/
lemma exists_push : ∃ D : C(stars κ × I, Y), ∀ (a : L) (t : I) (ht : κ (a, t) ∈ stars κ) (s : I),
    D (⟨_, ht⟩, s) = κ (a, way t s) := by
  let q := (stars κ).restrictPreimage κ
  have hq : IsQuotientMap q := h.quot.restrictPreimage_isOpen (open_stars h)
  choose g hg using hq.surjective
  have eq (p : κ ⁻¹' stars κ) (s : I) : κ ((g (q p)).1.1, way (g (q p)).1.2 s) = κ (p.1.1, way p.1.2 s) := by
    have e : κ (g (q p)).1 = κ p.1 := congrArg Subtype.val (hg (q p))
    rcases h.meet _ _ _ _ e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [way_end h1, way_end h2]; exact e
  refine ⟨⟨fun p => κ ((g p.1).1.1, way (g p.1).1.2 p.2), ?_⟩, fun a t ht s => eq ⟨(a, t), ht⟩ s⟩
  refine hq.continuous_lift_prod_left ?_
  simp only [eq]
  refine h.quot.continuous.comp (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have c : ContinuousAt (fun p : (κ ⁻¹' stars κ) × I => ((near p.1.1.2 : I) : ℝ)) p :=
    continuous_subtypeVal.continuousAt.comp (ContinuousAt.comp (g := near)
      (f := fun p : (κ ⁻¹' stars κ) × I => p.1.1.2) (continuousAt_near ((mem_stars h).mp p.1.2)) (by fun_prop))
  fun_prop

/-- A path in a star has the same value as the way to the vertex and back. -/
lemma val_star (Φ : Val Y G) (f : C(I, Y)) (hf : ∀ t, f t ∈ stars κ) {a b : L} {t u : I}
    (h0 : f 0 = κ (a, t)) (h1 : f 1 = κ (b, u)) :
    Φ.val (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)) =
      Φ.val (along (line h.quot.continuous a) t (near t)) *
        (Φ.val (along (line h.quot.continuous b) u (near u)))⁻¹ := by
  classical
  obtain ⟨D, hD⟩ := exists_push h
  have ht : κ (a, t) ∈ stars κ := h0 ▸ hf 0
  have hu : κ (b, u) ∈ stars κ := h1 ▸ hf 1
  let K : C(I × I, Y) := D.comp ⟨fun p => (⟨f p.2, hf _⟩, p.1), by fun_prop⟩
  have side {a : L} {t : I} (ht : κ (a, t) ∈ stars κ) (r : I) (e : f r = κ (a, t)) (s : I) :
      K (s, r) = along (line h.quot.continuous a) t (near t) s := by
    have : (⟨f r, hf r⟩ : stars κ) = ⟨κ (a, t), ht⟩ := Subtype.ext e
    change D (⟨f r, hf r⟩, s) = _
    rw [this, hD]
    exact (line_apply h.quot.continuous a (way t s)).symm
  -- the end of the deformation is constant
  have const (r r' : I) : K (1, r) = K (1, r') := by
    let e : Y → Y := fun y => if m : y ∈ stars κ then D (⟨y, m⟩, 1) else y
    have ee (r) : K (1, r) = e (f r) := by simp only [e, hf r, dite_true]; rfl
    rw [ee, ee]
    refine constant_along e (U := stars κ) (fun c => isOpen_of h fun a => ?_) f hf r r'
    have : {t : I | κ (a, t) ∈ {x | x ∈ stars κ ∧ e x = c}} =
        ({t : I | (t : ℝ) < 1 / 2} ∩ {_t | κ (a, 0) = c}) ∪ ({t : I | (1 / 2 : ℝ) < t} ∩ {_t | κ (a, 1) = c}) := by
      ext t
      have val (m : κ (a, t) ∈ stars κ) : e (κ (a, t)) = κ (a, near t) := by
        simp only [e, m, dite_true]
        rw [hD]; congr 2; apply Subtype.ext; simp [way]
      constructor
      · rintro ⟨m, k⟩
        rw [val m] at k
        rcases lt_or_gt_of_ne ((mem_stars h).mp m) with l | l
        · exact Or.inl ⟨l, by rwa [near, ite_eq_left l] at k⟩
        · exact Or.inr ⟨l, by rwa [near, ite_eq_right l.not_gt] at k⟩
      · rintro (⟨l, k⟩ | ⟨l, k⟩)
        · have m : κ (a, t) ∈ stars κ := (mem_stars h).mpr (ne_of_lt l)
          exact ⟨m, by rw [val m, near, ite_eq_left (show (t : ℝ) < 1 / 2 from l)]; exact k⟩
        · have m : κ (a, t) ∈ stars κ := (mem_stars h).mpr (ne_of_gt l)
          exact ⟨m, by rw [val m, near, ite_eq_right (not_lt.mpr (le_of_lt l))]; exact k⟩
    rw [this]
    exact ((isOpen_lt continuous_subtypeVal continuous_const).inter isOpen_const).union
      ((isOpen_lt continuous_const continuous_subtypeVal).inter isOpen_const)
  have start (r : I) : K (0, r) = f r := by
    obtain ⟨⟨c, x⟩, hx⟩ := h.quot.surjective (f r)
    rw [side (hx ▸ hf r) r hx.symm 0, along_apply]
    simp [line_apply, hx]
  have d := val_deform Φ K
  have e1 : Φ.val (⟨K.comp ⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩ : Path (K (1, 0)) (K (1, 1))) = 1 :=
    Φ.const _ (K (1, 0)) fun r => const r 0
  rw [e1, mul_one] at d
  refine Eq.trans (Φ.congr fun r => (start r).symm) (d.trans (congrArg₂ _ ?_ (congrArg _ ?_)))
  · exact Φ.congr fun s => side ht 0 h0 s
  · exact Φ.congr fun s => side hu 1 h1 s

/-- A path inside the edges stays in one edge and has the same value as the segment. -/
lemma val_inside (Φ : Val Y G) (f : C(I, Y)) (hf : ∀ t, f t ∈ inside κ) {a b : L} {t u : I}
    (h0 : f 0 = κ (a, t)) (h1 : f 1 = κ (b, u)) : a = b ∧
    Φ.val (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)) = Φ.val (along (line h.quot.continuous a) t u) := by
  choose l x hx e using hf
  have hl (r s : I) : l r = l s := by
    let g : Y → Option L := fn κ (fun a _ => some a) none
    have gl (r) : g (f r) = some (l r) := by rw [e r]; exact fn_in h (hx r)
    refine Option.some_injective _ ?_
    rw [← gl, ← gl]
    refine constant_along g (U := inside κ) (fun c => isOpen_of h fun a => ?_) f
      (fun t => ⟨_, _, hx t, e t⟩) r s
    have : {t : I | κ (a, t) ∈ {x | x ∈ inside κ ∧ g x = c}} = {t | IsEnd t}ᶜ ∩ {_t | some a = c} := by
      ext t
      constructor
      · rintro ⟨m, k⟩
        have m := (mem_inside h).mp m
        exact ⟨m, (fn_in h m).symm.trans k⟩
      · rintro ⟨m, k⟩
        exact ⟨(mem_inside h).mpr m, (fn_in h m).trans k⟩
    rw [this]; exact isEnd_closed.isOpen_compl.inter isOpen_const
  have la : l 0 = a ∧ x 0 = t := by
    rcases h.meet _ _ _ _ ((e 0).symm.trans h0) with k | k
    exacts [k, absurd k.1 (hx 0)]
  have lb : l 1 = b ∧ x 1 = u := by
    rcases h.meet _ _ _ _ ((e 1).symm.trans h1) with k | k
    exacts [k, absurd k.1 (hx 1)]
  have ea (r) : f r = κ (a, x r) := by rw [← la.1, hl 0 r]; exact e r
  have cx : Continuous x := by
    refine continuous_def.mpr fun O o => ?_
    convert (open_piece h a (o.inter isEnd_closed.isOpen_compl) fun t ht => ht.2).preimage f.continuous using 1
    ext r
    refine ⟨fun m => ⟨x r, ⟨m, hx r⟩, (ea r).symm⟩, ?_⟩
    rintro ⟨s, ⟨m, -⟩, k⟩
    rcases h.meet _ _ _ _ (k.trans (ea r)) with ⟨-, k⟩ | ⟨-, k⟩
    exacts [show x r ∈ O from k ▸ m, absurd k (hx r)]
  refine ⟨by rw [← la.1, ← lb.1, hl 0 1], ?_⟩
  -- in the unit interval the two paths are homotopic
  let m : C(I, Y) := ⟨fun s => κ (a, s), by have := h.quot.continuous; fun_prop⟩
  let p : Path t u := ⟨⟨x, cx⟩, la.2, lb.2⟩
  let s : Path t u := ⟨⟨fun r => ⟨t + r * (u - t), line_mem (convex_Icc (0 : ℝ) 1) t.2 u.2 r⟩, by fun_prop⟩,
    Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have k : p.Homotopic s := by
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    exact SimplyConnectedSpace.paths_homotopic _ _
  refine Eq.trans (Φ.congr fun r => ea r) (((Φ.comap m).homotopic k).trans ?_)
  exact Φ.congr fun r => (line_apply h.quot.continuous a (s r)).symm

/-- A rule for paths is determined on the paths between vertices by its values on the edges. -/
theorem val_unique {Φ Ψ : Val Y G}
    (e : ∀ a, Φ.val (edge h.quot.continuous a) = Ψ.val (edge h.quot.continuous a))
    {y z : Y} (hy : y ∈ verts κ) (hz : z ∈ verts κ) (p : Path y z) : Φ.val p = Ψ.val p := by
  let g (Φ : Val Y G) : Y → G := fn κ (fun a t => Φ.val (along (line h.quot.continuous a) 0 t)) 1
  have gv (Φ : Val Y G) {y : Y} (hy : y ∈ verts κ) : g Φ y = 1 := by
    obtain ⟨⟨a, b⟩, rfl⟩ := hy; exact fn_end h (isEnd_tip b)
  suffices gauge Φ (g Φ) = gauge Ψ (g Ψ) by
    have := congrArg (fun X : Val Y G => X.val p) this
    simpa [gauge, gv _ hy, gv _ hz] using this
  let S : Bool → Set Y := fun b => if b then inside κ else stars κ
  refine ext_cover (U := S) (by rintro (_ | _); exacts [open_stars h, open_inside h])
    (fun y => (cover h y).elim (fun k => ⟨true, k⟩) fun k => ⟨false, k⟩) ?_
  rintro (_ | _) f hf
  · obtain ⟨⟨a, t⟩, h0⟩ := h.quot.surjective (f 0)
    obtain ⟨⟨b, u⟩, h1⟩ := h.quot.surjective (f 1)
    -- the value of the way over the start of the edge to the vertex
    have E (a : L) (t : I) : g Φ (κ (a, t)) * Φ.val (along (line h.quot.continuous a) t (near t)) =
        g Ψ (κ (a, t)) * Ψ.val (along (line h.quot.continuous a) t (near t)) := by
      by_cases k : IsEnd t
      · rw [show g Φ _ = _ from fn_end h k, show g Ψ _ = _ from fn_end h k, near_end k, along_self, along_self]
      · rw [show g Φ _ = _ from fn_in h k, show g Ψ _ = _ from fn_in h k, along_add, along_add]
        rcases isEnd_near t with n | n <;> rw [n]
        · rw [Icc.coe_zero, along_self, along_self]
        · rw [Icc.coe_one, ← val_edge, ← val_edge, e]
    have key (Φ : Val Y G) : (gauge Φ (g Φ)).val (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)) =
        (g Φ (κ (a, t)) * Φ.val (along (line h.quot.continuous a) t (near t))) *
        (g Φ (κ (b, u)) * Φ.val (along (line h.quot.continuous b) u (near u)))⁻¹ := by
      change g Φ (f 0) * Φ.val _ * (g Φ (f 1))⁻¹ = _
      rw [val_star h Φ f hf h0.symm h1.symm, h0, h1]; group
    rw [key, key, E, E]
  · obtain ⟨a, t, ht, h0⟩ := hf 0
    obtain ⟨b, u, hu, h1⟩ := hf 1
    have key (Φ : Val Y G) : (gauge Φ (g Φ)).val (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)) = 1 := by
      obtain ⟨rfl, k⟩ := val_inside h Φ f hf h0 h1
      change g Φ (f 0) * Φ.val _ * (g Φ (f 1))⁻¹ = _
      rw [k, h0, h1, show g Φ (κ (a, t)) = _ from fn_in h ht, show g Φ (κ (a, u)) = _ from fn_in h hu,
        along_add, mul_inv_cancel]
    rw [key, key]

end
end Arche.Lessons.SurfaceWords.SidePaths
