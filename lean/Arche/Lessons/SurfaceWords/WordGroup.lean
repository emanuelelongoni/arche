import Arche.Lessons.SurfaceWords.GraphGroup

/-! top.surfaces.classification.proof, Step 1: the space `|W|` arises from the graph `Border W` of the
glued sides by gluing a disc along the closed path `W`.

`Letters W` are the letters of `W`, the edges of the graph; `sides` is the edge map; `edges` says that
this is a graph, `attached` that `|W|` arises as said, `val_loop` that a rule for paths gives the path `W`
the product of the values of its letters. `presentation` is part (a) for words with one class of corners. -/

open Set Topology unitInterval MulOpposite
open Arche.Lessons.SurfaceWords.PathValues Arche.Lessons.SurfaceWords.VanKampen
open Arche.Lessons.SurfaceWords.DiscLoop Arche.Lessons.SurfaceWords.DiscAttached
open Arche.Lessons.SurfaceWords.Points Arche.Lessons.SurfaceWords.SideGraph
open Arche.Lessons.SurfaceWords.GraphGroup Arche.Lessons.SurfaceWords.AttachedGroup
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Words.Gluing
namespace Arche.Lessons.SurfaceWords.WordGroup
noncomputable section

variable {α : Type*} (W : Word α)

/-- The letters that occur in `W`. -/
def Letters : Type _ := range fun i : Fin W.length => W[i].1

instance : TopologicalSpace (Letters W) := ⊥
instance : DiscreteTopology (Letters W) := ⟨rfl⟩
instance : Finite (Letters W) := finite_range _
instance : Fintype (Letters W) := Fintype.ofFinite _

/-- The letter of the side `i`. -/
def letter (i : Fin W.length) : Letters W := ⟨W[i].1, i, rfl⟩
/-- A side with the given letter. -/
def side (a : Letters W) : Fin W.length := a.2.choose
lemma side_letter (a : Letters W) : W[side W a].1 = a.1 := a.2.choose_spec
lemma letter_side (a : Letters W) : letter W (side W a) = a := Subtype.ext (side_letter W a)

/-- The point with the number `x` on the border. -/
def corner' (x : ℝ) : Surface W := (poly W).pt (circ W.length x)

lemma continuous_pt : Continuous (poly W).pt := continuous_quot_mk
lemma continuous_corner : Continuous (corner' W) := by unfold corner'; have := continuous_pt W; fun_prop

/-- The graph of the glued sides. -/
abbrev Border : Type _ := range (corner' W)

/-- The point with the number `x` on the border. -/
def bp (x : ℝ) : Border W := ⟨corner' W x, x, rfl⟩
lemma continuous_bp : Continuous (bp W) := (continuous_corner W).subtype_mk _

/-- The edge with the letter `a`. -/
def sides (p : Letters W × I) : Border W := bp W (side W p.1 + dir W[side W p.1].2 p.2)

lemma continuous_dir (b : Bool) : Continuous fun t : I => dir b t := by unfold dir; split <;> fun_prop

lemma continuous_sides : Continuous (sides W) := by
  refine continuous_prod_of_discrete_left.mpr fun a => ?_
  exact (continuous_bp W).comp (g := bp W) (f := fun t : I => side W a + dir W[side W a].2 t)
    (continuous_const.add (continuous_dir W[side W a].2))

/-- Each side with the letter `a` gives the same edge. -/
lemma sides_eq (i : Fin W.length) (t : I) : sides W (letter W i, t) = bp W (i + dir W[i].2 t) :=
  Subtype.ext ((poly W).pt_eq_of (side_letter W (letter W i)) t)

/-- The point `i + x` lies on the side `i`. -/
lemma sides_dir (i : Fin W.length) (x : I) :
    bp W (i + x) = sides W (letter W i, if W[i].2 then x else σ x) := by
  rw [sides_eq]; cases W[i].2 <;> simp [dir]

variable {W}

lemma pos (hW : W ≠ []) : 0 < W.length := List.length_pos_iff.mpr hW

lemma bp_len (hW : W ≠ []) : bp W W.length = bp W 0 :=
  Subtype.ext (congrArg (poly W).pt (circ_zero _ (pos hW)))

lemma surjective_sides (hW : W ≠ []) : Function.Surjective (sides W) := by
  rintro ⟨_, x, rfl⟩
  obtain ⟨y, hy, e⟩ := circ_surj (pos hW) (z := circ W.length x) (norm_circ _ _)
  obtain ⟨y, hy, e⟩ : ∃ y ∈ Ico (0 : ℝ) W.length, bp W y = bp W x := by
    have e : bp W y = bp W x := Subtype.ext (congrArg (poly W).pt (Subtype.ext e))
    rcases hy.2.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, by exact_mod_cast pos hW⟩, by rw [← e, h, bp_len hW]⟩
    · exact ⟨y, ⟨hy.1, h⟩, e⟩
  have f : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy.1
  have g := Nat.lt_floor_add_one y
  have l : ⌊y⌋₊ < W.length := (Nat.floor_lt hy.1).mpr hy.2
  refine ⟨_, (sides_dir W ⟨⌊y⌋₊, l⟩ ⟨y - ⌊y⌋₊, by linarith, by linarith⟩).symm.trans (Eq.trans ?_ e)⟩
  exact congrArg _ (add_sub_cancel _ _)

/-- The glued sides form a graph. -/
theorem edges (hW : W ≠ []) : Edges (sides W) where
  quot := (continuous_sides W).isClosedMap.isQuotientMap (continuous_sides W) (surjective_sides hW)
  meet a b t u h := by
    have r := regular_poly W
    have h : (poly W).pt ((poly W).path (side W a) t) = (poly W).pt ((poly W).path (side W b) u) :=
      congrArg Subtype.val h
    rcases (pt_eq r).mp h with h | ⟨i, j, s, l, h1, h2⟩ | ⟨⟨i, s, hs, h1⟩, ⟨j, s', hs', h2⟩, -⟩
    · rcases r.meet _ _ _ _ h with ⟨h, k⟩ | h
      · exact Or.inl ⟨by rw [← letter_side W a, h, letter_side], k⟩
      · exact Or.inr h
    · rcases r.meet _ _ _ _ h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases r.meet _ _ _ _ h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · refine Or.inl ⟨Subtype.ext ?_, h4.trans h6.symm⟩
        subst h3 h5
        exact (side_letter W a).symm.trans (l.trans (side_letter W b))
      · exact Or.inr ⟨h4 ▸ h6, h5⟩
      · exact Or.inr ⟨h3, h6 ▸ h4⟩
      · exact Or.inr ⟨h3, h5⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rcases r.meet _ _ _ _ h1 with ⟨-, h⟩ | ⟨h, -⟩
        exacts [h ▸ hs, h]
      · rcases r.meet _ _ _ _ h2 with ⟨-, h⟩ | ⟨h, -⟩
        exacts [h ▸ hs', h]

/-- The closed path `W`. -/
def loop (hW : W ≠ []) : Path (bp W 0) (bp W 0) where
  toFun t := bp W (W.length * t)
  continuous_toFun := (continuous_bp W).comp (by fun_prop)
  source' := by simp
  target' := by
    apply Subtype.ext
    change (poly W).pt _ = (poly W).pt _
    rw [Icc.coe_one, mul_one, circ_zero _ (pos hW)]

lemma circ_scale (n : ℕ) (hn : 0 < n) (t : ℝ) : circ n (n * t) = circ 1 t := by
  apply Subtype.ext
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [circ_val]
  push_cast
  field_simp

/-- A point of the border of the disc goes to the graph, and an inner point does not. -/
lemma border_iff (hW : W ≠ []) (z : Disc) : ‖(z : ℂ)‖ = 1 ↔ (poly W).pt z ∈ range (corner' W) := by
  constructor
  · intro h
    obtain ⟨x, -, e⟩ := circ_surj (pos hW) h
    exact ⟨x, congrArg (poly W).pt (Subtype.ext e)⟩
  · rintro ⟨x, h⟩
    rcases (pt_eq (regular_poly W)).mp h with h | ⟨i, j, s, l, h1, h2⟩ | ⟨-, ⟨j, s', hs', h2⟩, -⟩
    · rw [← h]; exact norm_circ _ _
    · rw [h2]; exact norm_circ _ _
    · rw [h2]; exact norm_circ _ _

/-- `|W|` arises from the graph by gluing a disc along the closed path `W`. -/
theorem attached (hW : W ≠ []) : Attached (loop hW) (Subtype.val : Border W → Surface W) (poly W).pt where
  quot := by
    have : CompactSpace (Border W) := (surjective_sides hW).compactSpace (continuous_sides W)
    have c : Continuous (Sum.elim (Subtype.val : Border W → Surface W) (poly W).pt) :=
      continuous_subtypeVal.sumElim (continuous_pt W)
    refine c.isClosedMap.isQuotientMap c ?_
    rintro ⟨z⟩; exact ⟨Sum.inr z, rfl⟩
  border t := by
    change (poly W).pt (circ 1 t) = (poly W).pt (circ _ (W.length * t))
    rw [circ_scale _ (pos hW)]
  inj := Subtype.val_injective
  inside z z' hz h := by
    have nz : ¬ ‖(z : ℂ)‖ = 1 := hz.ne
    rcases (pt_eq (regular_poly W)).mp h with h | ⟨i, j, s, l, h1, h2⟩ | ⟨⟨j, s', hs', h2⟩, -, -⟩
    · exact h
    · exact absurd (by rw [h1]; exact norm_circ _ _) nz
    · exact absurd (by rw [h2]; exact norm_circ _ _) nz
  apart z hz a h := hz.ne ((border_iff hW z).mpr (h ▸ a.2))

instance : PathConnectedSpace (Border W) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range (continuous_corner W))

/-- The value of the path `W` is the product of the values of its letters. -/
lemma val_loop {G : Type*} [Group G] (hW : W ≠ []) (Φ : Val (Border W) G) :
    Φ.val (loop hW) = (List.ofFn fun i : Fin W.length =>
      let g := Φ.val (edge (continuous_sides W) (letter W i)); if W[i].2 then g else g⁻¹).prod := by
  let τ : C(ℝ, Border W) := ⟨bp W, continuous_bp W⟩
  have e : Φ.val (loop hW) = Φ.val (along τ 0 W.length) := Φ.congr fun t => by
    rw [along_apply]; change bp W _ = bp W _; congr 1; ring
  rw [e, along_prod, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  change Φ.val (along τ (i : ℕ) ((i : ℕ) + 1)) = _
  have pt (t : I) : along τ (i : ℕ) ((i : ℕ) + 1) t = sides W (letter W i, if W[i].2 then t else σ t) := by
    rw [← sides_dir, along_apply]; change bp W _ = bp W _; congr 1; ring
  cases h : W[i].2
  · refine Eq.trans ?_ (Φ.symm (edge (continuous_sides W) (letter W i)))
    refine Φ.congr fun t => (pt t).trans ?_
    rw [h]; rfl
  · refine Φ.congr fun t => (pt t).trans ?_
    rw [h]; rfl

end
end Arche.Lessons.SurfaceWords.WordGroup
