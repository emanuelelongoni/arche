import Arche.Lessons.Colourings.Reciprocity
import Arche.Lessons.Graphs.ChromaticPolynomial

/-!
# Regions and orders

* `regions`: the planes `x_u = x_v` for the edges `uv` cut the space into regions, which correspond to
  the acyclic orientations.
* `orders`: for the complete graph these are the orders of the vertices, and the reciprocity theorem
  counts choices with repetition.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N7Colours.Regions

open Finset SimpleGraph Relation Polynomial
open Arche.Lessons.Colourings.Reciprocity (DAG)
open scoped Classical
noncomputable section

variable {V : Type} (G : SimpleGraph V)

/-! ## Acyclic orientations of a graph -/

/-- An orientation gives each edge exactly one of its two directions. -/
def Orients (R : V → V → Prop) : Prop :=
  (∀ x y, G.Adj x y ↔ R x y ∨ R y x) ∧ ∀ x y, R x y → ¬ R y x

/-- The acyclic orientations: there is no directed cycle. -/
abbrev Acyclic := {R : V → V → Prop // Orients G R ∧ DAG R}

instance [Finite V] : Finite (Acyclic G) := Subtype.finite

section Bridge
variable [Fintype V]

/-- The edges in a list, each written in one of its two ways. -/
def edges (i : Fin (Fintype.card G.edgeSet)) : V × V :=
  Quot.out ((Fintype.equivFin G.edgeSet).symm i).1

lemma edges_mk (i) : s((edges G i).1, (edges G i).2) = ((Fintype.equivFin G.edgeSet).symm i).1 :=
  Quot.out_eq _

lemma edges_adj (i) : G.Adj (edges G i).1 (edges G i).2 := by
  have := ((Fintype.equivFin G.edgeSet).symm i).2
  rwa [← edges_mk] at this

lemma edges_all {x y : V} (h : G.Adj x y) : ∃ i, edges G i = (x, y) ∨ edges G i = (y, x) := by
  refine ⟨Fintype.equivFin G.edgeSet ⟨s(x, y), h⟩, ?_⟩
  have := edges_mk G (Fintype.equivFin G.edgeSet ⟨s(x, y), h⟩)
  rw [Equiv.symm_apply_apply, Sym2.eq_iff] at this
  exact this.imp (fun h => Prod.ext h.1 h.2) fun h => Prod.ext h.1 h.2

lemma edges_injective {i j} (h : edges G i = edges G j ∨ edges G i = (edges G j).swap) : i = j := by
  apply (Fintype.equivFin G.edgeSet).symm.injective
  apply Subtype.ext
  rw [← edges_mk, ← edges_mk, Sym2.eq_iff]
  exact h.imp (fun h => by simp [h]) fun h => by simp [h]

open Arche.Lessons.Colourings.Reciprocity (arc pair wt proper reciprocity compareCounts)

lemma arc_orients (d) : Orients G (arc (edges G) d) := by
  refine ⟨fun x y => ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, e | e⟩ := edges_all G h <;> cases hd : d i
    · exact .inr ⟨i, by simp [hd, e]⟩
    · exact .inl ⟨i, by simp [hd, e]⟩
    · exact .inl ⟨i, by simp [hd, e]⟩
    · exact .inr ⟨i, by simp [hd, e]⟩
  · have one {x y : V} : arc (edges G) d x y → G.Adj x y := by
      rintro ⟨i, e⟩
      have a := edges_adj G i
      cases hd : d i <;> simp only [hd, Bool.false_eq_true, ite_true, ite_false] at e
      · have e' : edges G i = (y, x) := by rw [← Prod.swap_swap (edges G i), e]; rfl
        rw [e'] at a; exact a.symm
      · rw [e] at a; exact a
    rintro (h | h)
    · exact one h
    · exact (one h).symm
  · rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    have a := (edges_adj G i).ne
    obtain rfl : i = j := by
      apply edges_injective G
      cases h : d i <;> cases h' : d j <;> simp only [h, h', Bool.false_eq_true, ite_true, ite_false,
        Prod.ext_iff, Prod.fst_swap, Prod.snd_swap] at hi hj ⊢ <;> grind
    have e := hi.symm.trans hj |> Prod.ext_iff.mp
    cases h : d i <;> simp only [h, Bool.false_eq_true, ite_true, ite_false, Prod.ext_iff,
      Prod.fst_swap, Prod.snd_swap] at hi hj <;> grind

lemma arc_injective : Function.Injective (arc (edges G)) := by
  intro d d' h
  funext i
  by_contra ne
  have a := (arc_orients G d).2 (edges G i).1 (edges G i).2
  have b := (arc_orients G d).2 (edges G i).2 (edges G i).1
  cases hd : d i <;> cases hd' : d' i <;> simp only [hd, hd', not_true_eq_false] at ne
  · refine a ?_ ⟨i, by simp [hd, Prod.swap]⟩
    rw [h]; exact ⟨i, by simp [hd']⟩
  · refine b ?_ ⟨i, by simp [hd]⟩
    rw [h]; exact ⟨i, by simp [hd', Prod.swap]⟩

lemma arc_surjective (R : V → V → Prop) (h : Orients G R) : ∃ d, arc (edges G) d = R := by
  refine ⟨fun i => decide (R (edges G i).1 (edges G i).2), ?_⟩
  have sub {x y} (a : arc (edges G) (fun i => decide (R (edges G i).1 (edges G i).2)) x y) :
      R x y := by
    obtain ⟨i, hi⟩ := a
    by_cases r : R (edges G i).1 (edges G i).2
    · simp only [r, decide_true, ite_true] at hi
      rwa [hi] at r
    · have r' := ((h.1 _ _).mp (edges_adj G i)).resolve_left r
      simp only [r, decide_false, Bool.false_eq_true, ite_false, Prod.ext_iff, Prod.fst_swap,
        Prod.snd_swap] at hi
      rwa [hi.1, hi.2] at r'
  funext x y
  refine propext ⟨sub, fun r => ?_⟩
  exact (((arc_orients G _).1 x y).mp ((h.1 x y).mpr (.inl r))).resolve_right
    fun a => h.2 x y r (sub a)

/-- The certified theorem `comb.chromatic.reciprocity`, for the acyclic orientations of a graph. -/
lemma reciprocal (P : ℤ[X])
    (counts : ∀ q : ℕ, P.eval (q : ℤ) = (Graphs.ChromaticPolynomial.P G q : ℤ)) :
    (Nat.card (Acyclic G) : ℤ) = (-1) ^ Fintype.card V * P.eval (-1) ∧
    ∀ q : ℕ, 1 ≤ q →
      (Nat.card {p : Acyclic G × (V → Fin q) // ∀ u v, p.1.1 u v → p.2 v ≤ p.2 u} : ℤ) =
        (-1) ^ Fintype.card V * P.eval (-(q : ℤ)) := by
  have same (q : ℕ) : P.eval (q : ℤ) = Colourings.Reciprocity.C (edges G) q := by
    rw [counts, Colourings.Reciprocity.C, Graphs.ChromaticPolynomial.P,
      Graphs.ChromaticPolynomial.colours, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun f _ => ?_
    have : proper (edges G) f ↔ ∀ x y, G.Adj x y → f x ≠ f y := by
      constructor
      · intro h x y a
        obtain ⟨i, e | e⟩ := edges_all G a
        · simpa [e] using h i
        · simpa [e] using (h i).symm
      · exact fun h i => h _ _ (edges_adj G i)
    by_cases h : proper (edges G) f
    · rw [wt, ite_eq_left h, ite_eq_left (this.mp h), Nat.cast_one]
    · rw [wt, ite_eq_right h, ite_eq_right (fun h' => h (this.mpr h')), Nat.cast_zero]
  obtain ⟨pairs, one⟩ := reciprocity (edges G) P same
  constructor
  · rw [← one]
    have b : Function.Bijective (fun d : {d // DAG (arc (edges G) d)} =>
        (⟨arc (edges G) d.1, arc_orients G d.1, d.2⟩ : Acyclic G)) := by
      constructor
      · exact fun d d' h => Subtype.ext (arc_injective G (congrArg Subtype.val h))
      · rintro ⟨R, h, ac⟩
        obtain ⟨d, rfl⟩ := arc_surjective G R h
        exact ⟨⟨d, ac⟩, rfl⟩
    rw [← Nat.card_eq_of_bijective _ b, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    simp [wt]
  · intro q hq
    rw [← pairs q hq]
    have b : Function.Bijective
        (fun d : {d : (Fin (Fintype.card G.edgeSet) → Bool) × (V → Fin q) //
            pair d.2 (arc (edges G) d.1)} =>
          (⟨(⟨arc (edges G) d.1.1, arc_orients G d.1.1, d.2.1⟩, d.1.2), d.2.2⟩ :
            {p : Acyclic G × (V → Fin q) // ∀ u v, p.1.1 u v → p.2 v ≤ p.2 u})) := by
      constructor
      · rintro ⟨⟨d, f⟩, h⟩ ⟨⟨d', f'⟩, h'⟩ e
        have e' := Prod.ext_iff.mp (congrArg Subtype.val e)
        exact Subtype.ext (Prod.ext (arc_injective G (congrArg Subtype.val e'.1)) e'.2)
      · rintro ⟨⟨⟨R, h, ac⟩, f⟩, mono⟩
        obtain ⟨d, rfl⟩ := arc_surjective G R h
        exact ⟨⟨(d, f), ac, mono⟩, rfl⟩
    rw [← Nat.card_eq_of_bijective _ b, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter,
      Fintype.sum_prod_type, Colourings.Reciprocity.O]
    simp [wt]

/-- The number of colourings is a polynomial. -/
lemma polynomial : ∃ P : ℤ[X], ∀ q : ℕ, P.eval (q : ℤ) = (Graphs.ChromaticPolynomial.P G q : ℤ) := by
  obtain ⟨a, -, -, h⟩ := (Graphs.ChromaticPolynomial.counts G).1
  refine ⟨∑ i ∈ range (Fintype.card V + 1), C ((-1) ^ i * (a i : ℤ)) * X ^ (Fintype.card V - i),
    fun q => ?_⟩
  rw [h, Graphs.ChromaticPolynomial.value, eval_finsetSum]
  exact sum_congr rfl fun i _ => by rw [eval_mul, eval_C, eval_pow, eval_X]

end Bridge

/-! ## Regions -/

/-- The points that remain when all points with `x_u = x_v` for some edge `uv` are removed. -/
def remaining : Set (V → ℝ) := {x | ∀ u v, G.Adj u v → x u ≠ x v}

/-- Along a directed path the values decrease. -/
lemma path_decreases {R : V → V → Prop} {x : V → ℝ} (h : ∀ u v, R u v → x v < x u) {u v : V}
    (p : TransGen R u v) : x v < x u := by
  induction p with
  | single e => exact h _ _ e
  | tail _ e ih => exact (h _ _ e).trans ih

/-- Step 1. The orientation of a point: the edge `uv` is directed from `u` to `v` if `x_u > x_v`. -/
def downhill (x : remaining G) : Acyclic G :=
  ⟨fun u v => G.Adj u v ∧ x.1 v < x.1 u,
    ⟨fun u v => ⟨fun a => (lt_or_gt_of_ne (x.2 u v a)).elim (fun h => .inr ⟨a.symm, h⟩)
        fun h => .inl ⟨a, h⟩, fun h => h.elim And.left fun h => h.1.symm⟩,
      fun _ _ h h' => lt_asymm h.2 h'.2⟩,
    fun _ p => lt_irrefl _ (path_decreases (x := x.1) (fun _ _ h => h.2) p)⟩

/-- The points with `x_u > x_v` for each directed edge `u → v`. -/
def cone (R : V → V → Prop) : Set (V → ℝ) := {x | ∀ u v, R u v → x v < x u}

variable {G}

lemma cone_remaining (R : Acyclic G) {x : V → ℝ} (h : x ∈ cone R.1) : x ∈ remaining G :=
  fun u v a => ((R.2.1.1 u v).mp a).elim (fun r => (h u v r).ne') fun r => (h v u r).ne

/-- The cone of `R` consists of the points that give `R`. -/
lemma downhill_eq (R : Acyclic G) (x : remaining G) : downhill G x = R ↔ x.1 ∈ cone R.1 := by
  constructor
  · rintro rfl u v r
    exact r.2
  · intro h
    apply Subtype.ext
    funext u v
    refine propext ⟨fun r => ?_, fun r => ⟨(R.2.1.1 u v).mpr (.inl r), h u v r⟩⟩
    exact ((R.2.1.1 u v).mp r.1).resolve_right fun r' => lt_asymm r.2 (h v u r')

/-- Step 2. With two points the cone contains the segment between them. -/
lemma cone_convex (R : V → V → Prop) : Convex ℝ (cone R) := by
  intro x hx y hy a b ha hb hab u v r
  have h1 := hx u v r
  have h2 := hy u v r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    linarith
  · have := mul_lt_mul_of_pos_left h1 ha
    have := mul_le_mul_of_nonneg_left h2.le hb
    linarith

/-- A directed path does not meet a vertex twice, because there is no directed cycle. -/
lemma chain_nodup {R : V → V → Prop} (ac : DAG R) {l : List V} (h : l.IsChain R) : l.Nodup := by
  have h' : l.IsChain (TransGen R) := h.imp fun _ _ => .single
  exact (List.isChain_iff_pairwise.mp h').imp fun {a b} r (e : a = b) =>
    ac a (by rw [← e] at r; exact r)

/-- There is a directed path with `k` vertices that begins at `u`. -/
def Begins (R : V → V → Prop) (u : V) (k : ℕ) : Prop := ∃ l, (u :: l).IsChain R ∧ (u :: l).length = k

/-- The largest number of vertices of a directed path that begins at `u`. -/
def height [Fintype V] (R : V → V → Prop) (u : V) : ℕ := Nat.findGreatest (Begins R u) (Fintype.card V)

/-- A longest path from `v` can be continued backwards to `u`. -/
lemma height_lt [Fintype V] {R : V → V → Prop} (ac : DAG R) {u v : V} (r : R u v) :
    height R v < height R u := by
  have pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨l, hl, len⟩ : Begins R v (height R v) :=
    Nat.findGreatest_spec (P := Begins R v) pos ⟨[], by simp, rfl⟩
  have long : (u :: v :: l).IsChain R := List.isChain_cons_cons.mpr ⟨r, hl⟩
  have bound := (chain_nodup ac long).length_le_card
  have : (u :: v :: l).length = height R v + 1 := by rw [List.length_cons, len]
  exact Nat.le_findGreatest (by rw [this] at bound; exact bound) ⟨v :: l, long, this⟩

lemma cone_nonempty [Fintype V] {R : V → V → Prop} (ac : DAG R) : (cone R).Nonempty :=
  ⟨fun u => height R u, fun _ _ r => Nat.cast_lt.mpr (height_lt ac r)⟩

/-- Step 3. A convex set is connected, so points with one orientation lie in one region. -/
lemma same_region (x y : remaining G) (h : downhill G x = downhill G y) :
    (x : ConnectedComponents (remaining G)) = y := by
  let R := downhill G y
  have pre : IsPreconnected ((↑) ⁻¹' cone R.1 : Set (remaining G)) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
    rw [Subtype.image_preimage_coe, Set.inter_eq_self_of_subset_right fun z hz => cone_remaining R hz]
    exact (cone_convex R.1).isPreconnected
  exact ConnectedComponents.coe_eq_coe'.mpr
    (pre.subset_connectedComponent ((downhill_eq R y).mp rfl) ((downhill_eq R x).mp h))

lemma remaining_open [Finite V] : IsOpen (remaining G) := by
  have : remaining G = ⋂ u, ⋂ v, {x | G.Adj u v → x u ≠ x v} := by ext; simp [remaining]
  rw [this]
  refine isOpen_iInter_of_finite fun u => isOpen_iInter_of_finite fun v => ?_
  by_cases a : G.Adj u v
  · simpa [a] using isOpen_ne_fun (continuous_apply (A := fun _ : V => ℝ) u) (continuous_apply v)
  · simp [a]

/-- Step 3. On a continuous way in the rest no difference `x_u - x_v` of an edge becomes `0`, so it
keeps its sign. -/
lemma way_keeps {x y : remaining G} (γ : Path x y) {u v : V} (a : G.Adj u v) (h : x.1 v < x.1 u) :
    y.1 v < y.1 u := by
  by_contra h'
  let f : unitInterval → ℝ := fun t => (γ t).1 u - (γ t).1 v
  have cont : Continuous f :=
    ((continuous_apply u).comp (continuous_subtypeVal.comp γ.continuous)).sub
      ((continuous_apply v).comp (continuous_subtypeVal.comp γ.continuous))
  have zero : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by
    simp only [f, γ.source, γ.target, Set.mem_Icc]
    constructor <;> linarith
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge cont ⟨1, zero.1⟩ ⟨0, zero.2⟩
  exact (γ t).2 u v a (sub_eq_zero.mp ht)

/-- Step 3. Points in one region have one orientation. -/
lemma same_orientation [Finite V] (x y : remaining G)
    (h : (x : ConnectedComponents (remaining G)) = y) : downhill G x = downhill G y := by
  have := Fintype.ofFinite V
  have : LocallyPathConnectedSpace (remaining G) := remaining_open.locallyPathConnectedSpace
  have j : x ∈ pathComponent y := by
    rw [pathComponent_eq_connectedComponent]
    exact ConnectedComponents.coe_eq_coe'.mp h
  obtain ⟨γ⟩ : Joined y x := j
  apply Subtype.ext
  funext u v
  exact propext ⟨fun r => ⟨r.1, way_keeps γ.symm r.1 r.2⟩, fun r => ⟨r.1, way_keeps γ r.1 r.2⟩⟩

variable (G)

/-- The regions correspond to the acyclic orientations. -/
def region [Fintype V] : ConnectedComponents (remaining G) ≃ Acyclic G :=
  Equiv.ofBijective (Quotient.lift (downhill G) fun x y h =>
      same_orientation x y (ConnectedComponents.coe_eq_coe.mpr h)) <| by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact same_region x y
    · intro R
      obtain ⟨x, hx⟩ := cone_nonempty R.2.2
      exact ⟨((⟨x, cone_remaining R hx⟩ : remaining G) : ConnectedComponents (remaining G)),
        (downhill_eq R _).mpr hx⟩

lemma region_mk [Fintype V] (x : remaining G) :
    region G (x : ConnectedComponents (remaining G)) = downhill G x := rfl

/-- `comb.colours.regions.proof`. The first part is the correspondence: the map from the connected
components of the rest to the acyclic orientations that sends the region of a point `x` to the
orientation with `u → v` for `x_u > x_v` is a bijection. The region of an orientation is the set of all
`x` with `x_u > x_v` for each directed edge `u → v`; it is convex and not empty. The last part is the
number of regions, with the polynomial `P` that gives the number of colourings with `q` colours for
all `q`. -/
theorem regions [Fintype V] :
    (∃ e : ConnectedComponents (remaining G) ≃ Acyclic G,
      (∀ (x : remaining G) (u v : V), (e x).1 u v ↔ G.Adj u v ∧ x.1 v < x.1 u) ∧
      ∀ R : Acyclic G, {x | ∃ h : x ∈ remaining G, e (⟨x, h⟩ : remaining G) = R} =
        {x | ∀ u v, R.1 u v → x v < x u}) ∧
    (∀ R : Acyclic G, Convex ℝ {x : V → ℝ | ∀ u v, R.1 u v → x v < x u} ∧
      {x : V → ℝ | ∀ u v, R.1 u v → x v < x u}.Nonempty) ∧
    ∃ P : ℤ[X], (∀ q : ℕ, P.eval (q : ℤ) = (Graphs.ChromaticPolynomial.P G q : ℤ)) ∧
      (Nat.card (ConnectedComponents (remaining G)) : ℤ) =
        (-1) ^ Fintype.card V * P.eval (-1) := by
  refine ⟨⟨region G, fun x u v => Iff.rfl, fun R => ?_⟩,
    fun R => ⟨cone_convex R.1, cone_nonempty R.2.2⟩, ?_⟩
  · ext x
    exact ⟨fun ⟨h, e⟩ => (downhill_eq R ⟨x, h⟩).mp e,
      fun h => ⟨cone_remaining R h, (downhill_eq R ⟨x, cone_remaining R h⟩).mpr h⟩⟩
  · obtain ⟨P, hP⟩ := polynomial G
    exact ⟨P, hP, by rw [Nat.card_congr (region G), (reciprocal G P hP).1]⟩

/-! ## The complete graph -/

section Orders
variable {n : ℕ}

/-- The orientation of an order `σ 0 → σ 1 → ⋯ → σ (n-1)`. -/
def ofOrder (σ : Equiv.Perm (Fin n)) : Acyclic (⊤ : SimpleGraph (Fin n)) :=
  ⟨fun u v => σ.symm u < σ.symm v, ⟨fun u v => by
      rw [top_adj]
      exact ⟨fun h => lt_or_gt_of_ne fun e => h (σ.symm.injective e),
        fun h e => by rw [e] at h; exact h.elim (lt_irrefl _) (lt_irrefl _)⟩,
      fun _ _ h => h.asymm⟩, fun u p => by
    have : ∀ {a b}, TransGen (fun u v => σ.symm u < σ.symm v) a b → σ.symm a < σ.symm b := by
      intro a b p
      induction p with
      | single e => exact e
      | tail _ e ih => exact ih.trans e
    exact lt_irrefl _ (this p)⟩

/-- A directed path through all vertices determines the orientation. -/
lemma path_unique {σ τ : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin n, i.val + 1 = j.val → (ofOrder τ).1 (σ i) (σ j)) : σ = τ := by
  have step : ∀ (k : ℕ) (i j : Fin n), i.val + k + 1 = j.val → τ.symm (σ i) < τ.symm (σ j) := by
    intro k
    induction k with
    | zero => exact fun i j e => h i j e
    | succ k ih =>
      intro i j e
      have hj := j.2
      let l : Fin n := ⟨i.val + k + 1, by omega⟩
      exact (ih i l rfl).trans (h l j e)
  have mono : StrictMono fun i => τ.symm (σ i) := fun i j lt =>
    step (j.val - i.val - 1) i j (by have : i.val < j.val := lt; omega)
  let e : Fin n ≃o Fin n := mono.orderIsoOfSurjective _ (σ.trans τ.symm).surjective
  ext i
  have : τ.symm (σ i) = i := congrArg (fun f : Fin n ≃o Fin n => f i)
    (Subsingleton.elim e (OrderIso.refl _))
  rw [← τ.apply_symm_apply (σ i), this]

/-- The elements of a finite total order in a row. -/
lemma in_a_row {α : Type} [Fintype α] [LinearOrder α] (h : Fintype.card α = n) :
    ∃ e : Fin n ≃ α, ∀ u v, e.symm u < e.symm v ↔ u < v :=
  ⟨(Fintype.orderIsoFinOfCardEq α h).toEquiv, fun _ _ =>
    (Fintype.orderIsoFinOfCardEq α h).symm.lt_iff_lt⟩

/-- An acyclic orientation of the complete graph puts the vertices in an order. -/
lemma has_order (R : Acyclic (⊤ : SimpleGraph (Fin n))) : ∃ σ, ofOrder σ = R := by
  obtain ⟨R, o, ac⟩ := R
  have sto : IsStrictTotalOrder (Fin n) R := {
    trichotomous := fun a b h h' => by
      by_contra ne
      exact ((o.1 a b).mp ne).elim h h'
    irrefl := fun a h => ac a (.single h)
    trans := fun a b c h h' => by
      have ne : a ≠ c := fun e => o.2 a b h (e ▸ h')
      exact ((o.1 a c).mp ne).resolve_right fun r => ac a (.tail (.tail (.single h) h') r) }
  obtain ⟨σ, h⟩ := @in_a_row n (Fin n) _ (linearOrderOfSTO R) (Fintype.card_fin n)
  refine ⟨σ, Subtype.ext ?_⟩
  funext u v
  exact propext (h u v)

/-- The orders of the vertices are the acyclic orientations of the complete graph. -/
def order : Equiv.Perm (Fin n) ≃ Acyclic (⊤ : SimpleGraph (Fin n)) :=
  Equiv.ofBijective ofOrder ⟨fun σ τ h => path_unique fun i j e => by
    rw [← h]
    simp only [ofOrder, Equiv.symm_apply_apply]
    exact Fin.lt_def.mpr (by omega), has_order⟩

/-- The colourings of the complete graph. -/
lemma complete_count (q : ℕ) :
    Graphs.ChromaticPolynomial.P (⊤ : SimpleGraph (Fin n)) q = q.descFactorial n := by
  have : q.descFactorial n = Fintype.card (Fin n ↪ Fin q) := by simp
  rw [this, ← Nat.card_eq_fintype_card, Graphs.ChromaticPolynomial.P,
    ← Nat.subtype_card _ fun f => Graphs.ChromaticPolynomial.proper _]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun f => ?_).trans
    (Equiv.subtypeInjectiveEquivEmbedding _ _))
  exact ⟨fun h x y e => by_contra fun ne => h x y ne e, fun h x y ne e => ne (h e)⟩

/-- A map with `f 0 ≥ f 1 ≥ ⋯` is a choice of `n` numbers in which numbers may be repeated. -/
lemma choices (q : ℕ) (σ : Equiv.Perm (Fin n)) : Function.Bijective
    (fun f : {f : Fin n → Fin q // ∀ i j, i ≤ j → f (σ j) ≤ f (σ i)} =>
      (⟨(univ : Finset (Fin n)).val.map f.1, by simp⟩ : Sym (Fin q) n)) := by
  have list (f : Fin n → Fin q) : univ.val.map f = ↑(List.ofFn (f ∘ σ)) := by
    rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    exact Fin.univ_val_map _
  constructor
  · rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    have h' := congrArg Subtype.val h
    simp only [list] at h'
    have sorted (f : Fin n → Fin q) (hf : ∀ i j, i ≤ j → f (σ j) ≤ f (σ i)) :
        (List.ofFn (f ∘ σ)).Pairwise (· ≥ ·) :=
      List.pairwise_ofFn.mpr fun i j lt => hf i j lt.le
    have e := List.ofFn_injective
      ((Multiset.coe_eq_coe.mp h').eq_of_pairwise' (sorted f hf) (sorted g hg))
    apply Subtype.ext
    funext x
    simpa using congrFun e (σ.symm x)
  · rintro ⟨s, hs⟩
    have len : (s.sort (· ≥ ·)).length = n := by rw [Multiset.length_sort, hs]
    let g : Fin n → Fin q := fun i => (s.sort (· ≥ ·)).get (i.cast len.symm)
    refine ⟨⟨g ∘ σ.symm, fun i j le => ?_⟩, Subtype.ext ?_⟩
    · simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rcases le.eq_or_lt with rfl | lt
      · exact le_rfl
      · exact List.pairwise_iff_get.mp (Multiset.pairwise_sort s (· ≥ ·)) _ _ lt
    · change univ.val.map (g ∘ σ.symm) = s
      rw [list]
      have : (g ∘ σ.symm) ∘ σ = g := by funext; simp
      rw [this]
      have : List.ofFn g = s.sort (· ≥ ·) := by
        apply List.ext_get (by simp [len])
        intro i _ _
        simp [g]
      rw [this, Multiset.sort_eq]

/-- A pair for the complete graph: an order, and a map that does not increase along it. -/
def split (q : ℕ) :
    {p : Acyclic (⊤ : SimpleGraph (Fin n)) × (Fin n → Fin q) // ∀ u v, p.1.1 u v → p.2 v ≤ p.2 u} ≃
      Σ σ : Equiv.Perm (Fin n), {f : Fin n → Fin q // ∀ i j, i ≤ j → f (σ j) ≤ f (σ i)} :=
  (Equiv.ofBijective (fun p : Σ σ : Equiv.Perm (Fin n),
        {f : Fin n → Fin q // ∀ i j, i ≤ j → f (σ j) ≤ f (σ i)} =>
      (⟨(ofOrder p.1, p.2.1), fun u v r => by
        simpa using p.2.2 _ _ (le_of_lt (show p.1.symm u < p.1.symm v from r))⟩ :
        {p : Acyclic (⊤ : SimpleGraph (Fin n)) × (Fin n → Fin q) //
          ∀ u v, p.1.1 u v → p.2 v ≤ p.2 u})) <| by
    constructor
    · rintro ⟨σ, f, hf⟩ ⟨τ, g, hg⟩ h
      have h' := Prod.ext_iff.mp (congrArg Subtype.val h)
      obtain rfl : σ = τ := order.injective h'.1
      obtain rfl : f = g := h'.2
      rfl
    · rintro ⟨⟨R, f⟩, h⟩
      obtain ⟨σ, rfl⟩ := has_order R
      refine ⟨⟨σ, f, fun i j le => ?_⟩, rfl⟩
      rcases le.eq_or_lt with rfl | lt
      · exact le_rfl
      · exact h (σ i) (σ j) (by simpa [ofOrder] using lt)).symm

/-- `comb.colours.eg-orders`. `G` is the complete graph with `n ≥ 1` vertices, and `P` is the
polynomial `q(q-1)⋯(q-n+1)`. In order: the colourings; `(-1)ⁿP(-1) = 1·2⋯n`; an acyclic orientation has
exactly one directed path through all vertices; their number is `n!`; for each `n` the regions are the
orders of the coordinates; for `n = 3` the three planes have the line of the points `(t,t,t)` in common,
which is also the intersection of any two of them, and there are six regions; and for `q ≥ 1` and one
order the maps with `f(v₁) ≥ ⋯ ≥ f(vₙ)` are the choices with repetition, with their number. -/
theorem orders (_hn : 1 ≤ n) :
    (∃ P : ℤ[X], (∀ x : ℤ, P.eval x = ∏ k ∈ range n, (x - k)) ∧
      (∀ q : ℕ, P.eval (q : ℤ) =
          (Graphs.ChromaticPolynomial.P (⊤ : SimpleGraph (Fin n)) q : ℤ) ∧
        Graphs.ChromaticPolynomial.P (⊤ : SimpleGraph (Fin n)) q = n.factorial * q.choose n) ∧
      (-1) ^ n * P.eval (-1) = ∏ k ∈ range n, ((k : ℤ) + 1) ∧
      (Nat.card (Acyclic (⊤ : SimpleGraph (Fin n))) : ℤ) = (-1) ^ n * P.eval (-1)) ∧
    (∀ R : Acyclic (⊤ : SimpleGraph (Fin n)), ∃! σ : Equiv.Perm (Fin n),
      ∀ i j : Fin n, i.val + 1 = j.val → R.1 (σ i) (σ j)) ∧
    Nat.card (Acyclic (⊤ : SimpleGraph (Fin n))) = n.factorial ∧
    (∃ e : ConnectedComponents (remaining (⊤ : SimpleGraph (Fin n))) ≃ Equiv.Perm (Fin n),
      ∀ (x : remaining (⊤ : SimpleGraph (Fin n))) (i j : Fin n), i < j → x.1 (e x j) < x.1 (e x i)) ∧
    (Nat.card (ConnectedComponents (remaining (⊤ : SimpleGraph (Fin 3)))) = 6 ∧
      ∀ x : Fin 3 → ℝ, (x 0 = x 1 ∧ x 0 = x 2 ↔ ∃ t, x = fun _ => t) ∧
        (x 0 = x 1 ∧ x 1 = x 2 ↔ ∃ t, x = fun _ => t) ∧
        (x 0 = x 2 ∧ x 1 = x 2 ↔ ∃ t, x = fun _ => t)) ∧
    ∀ q : ℕ, 1 ≤ q → ∀ σ : Equiv.Perm (Fin n),
      Function.Bijective (fun f : {f : Fin n → Fin q // ∀ i j, i ≤ j → f (σ j) ≤ f (σ i)} =>
        (⟨(univ : Finset (Fin n)).val.map f.1, by simp⟩ : Sym (Fin q) n)) ∧
      (Nat.card {f : Fin n → Fin q // ∀ i j, i ≤ j → f (σ j) ≤ f (σ i)} : ℤ) =
        (-1) ^ n * Ring.choose (-(q : ℤ)) n ∧
      (-1) ^ n * ((Ring.choose (-(q : ℤ)) n : ℤ) : ℚ) = (∏ k ∈ range n, ((q : ℚ) + k)) / n.factorial ∧
      (-1) ^ n * Ring.choose (-(q : ℤ)) n = ((q + n - 1).choose n : ℤ) := by
  have counts (q : ℕ) : (descPochhammer ℤ n).eval (q : ℤ) =
      (Graphs.ChromaticPolynomial.P (⊤ : SimpleGraph (Fin n)) q : ℤ) := by
    rw [descPochhammer_eval_eq_descFactorial, complete_count]
  have recip := reciprocal (⊤ : SimpleGraph (Fin n)) _ counts
  rw [Fintype.card_fin] at recip
  have cardA (n : ℕ) : Nat.card (Acyclic (⊤ : SimpleGraph (Fin n))) = n.factorial := by
    rw [← Nat.card_congr order, Nat.card_perm, Nat.card_fin]
  refine ⟨⟨descPochhammer ℤ n, descPochhammer_eval_eq_prod_range n, fun q => ⟨counts q, ?_⟩, ?_, recip.1⟩,
    fun R => ?_, cardA n, ⟨(region _).trans order.symm, fun x i j lt => ?_⟩,
    ⟨?_, fun x => ⟨?_, ?_, ?_⟩⟩, fun q hq σ => ?_⟩
  · rw [complete_count, Nat.descFactorial_eq_factorial_mul_choose]
  · rw [descPochhammer_eval_eq_prod_range]
    have : ((-1 : ℤ)) ^ n = ∏ _k ∈ range n, (-1) := by simp
    rw [this, ← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by ring
  · obtain ⟨σ, rfl⟩ := has_order R
    refine ⟨σ, fun i j e => ?_, fun τ h => path_unique h⟩
    simp only [ofOrder, Equiv.symm_apply_apply]
    exact Fin.lt_def.mpr (by omega)
  · let σ := order.symm (region _ (x : ConnectedComponents (remaining (⊤ : SimpleGraph (Fin n)))))
    have e : ofOrder σ = downhill _ x := order.apply_symm_apply _
    have r : (ofOrder σ).1 (σ i) (σ j) := by simpa [ofOrder] using lt
    rw [e] at r
    exact r.2
  · rw [Nat.card_congr (region _), cardA]; rfl
  · exact ⟨fun h => ⟨x 0, by funext i; fin_cases i; exacts [rfl, h.1.symm, h.2.symm]⟩,
      by rintro ⟨t, rfl⟩; exact ⟨rfl, rfl⟩⟩
  · exact ⟨fun h => ⟨x 1, by funext i; fin_cases i <;> simp [h.1, h.2]⟩,
      by rintro ⟨t, rfl⟩; exact ⟨rfl, rfl⟩⟩
  · exact ⟨fun h => ⟨x 2, by funext i; fin_cases i <;> simp [h.1, h.2]⟩,
      by rintro ⟨t, rfl⟩; exact ⟨rfl, rfl⟩⟩
  · have fac : (n.factorial : ℤ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    -- all orders have the same number of maps
    have card (τ : Equiv.Perm (Fin n)) :
        Nat.card {f : Fin n → Fin q // ∀ i j, i ≤ j → f (τ j) ≤ f (τ i)} =
          Nat.card {f : Fin n → Fin q // ∀ i j, i ≤ j → f (σ j) ≤ f (σ i)} := by
      refine Nat.card_congr ((Equiv.arrowCongr (σ.symm.trans τ).symm (Equiv.refl _)).subtypeEquiv
        fun f => ?_)
      simp
    -- the pairs of the reciprocity theorem
    have pairs := recip.2 q hq
    rw [Nat.card_congr (split q), Nat.card_sigma, sum_congr rfl fun τ _ => card τ, sum_const,
      card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at pairs
    have binom : (descPochhammer ℤ n).eval (-(q : ℤ)) = n.factorial * Ring.choose (-(q : ℤ)) n := by
      have := Ring.descPochhammer_eq_factorial_smul_choose (-(q : ℤ)) n
      rw [← eval_eq_smeval, nsmul_eq_mul] at this
      exact this
    have num : (-1) ^ n * (descPochhammer ℤ n).eval (-(q : ℤ)) = ∏ k ∈ range n, ((q : ℤ) + k) := by
      rw [descPochhammer_eval_eq_prod_range]
      have : ((-1 : ℤ)) ^ n = ∏ _k ∈ range n, (-1) := by simp
      rw [this, ← prod_mul_distrib]
      exact prod_congr rfl fun k _ => by ring
    refine ⟨choices q σ, ?_, ?_, ?_⟩
    · apply mul_left_cancel₀ fac
      rw [pairs, binom]
      ring
    · rw [eq_div_iff (by exact_mod_cast n.factorial_ne_zero)]
      have : (((-1) ^ n * (descPochhammer ℤ n).eval (-(q : ℤ)) : ℤ) : ℚ) =
        ((∏ k ∈ range n, ((q : ℤ) + k) : ℤ) : ℚ) := congrArg _ num
      rw [binom] at this
      push_cast at this
      rw [← this]
      ring
    · apply mul_left_cancel₀ fac
      have asc : (∏ k ∈ range n, ((q : ℤ) + k)) = (q.ascFactorial n : ℕ) := by
        rw [Nat.ascFactorial_eq_prod_range]
        push_cast
        rfl
      rw [Nat.ascFactorial_eq_factorial_mul_choose', ← num, binom, Nat.cast_mul] at asc
      rw [← asc]
      ring

end Orders

end

end Arche.Lessons.Next.N7Colours.Regions
