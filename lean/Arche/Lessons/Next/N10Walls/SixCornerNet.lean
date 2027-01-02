import Arche.Lessons.Polytopes.Football

/-! x.geo.walls.six-corner-net.solution: the facets of a polytope with the net of a prism. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.SixCornerNet
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections DehnSommerville Shared2

/-- The net of the problem. The corners `a_i` are `inl i`, and the corners `b_i` are `inr i`. -/
def net : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Prop
  | .inl i, .inl j => i ≠ j
  | .inr i, .inr j => i ≠ j
  | .inl i, .inr j => i = j
  | .inr i, .inl j => i = j

instance : DecidableRel net := fun x y => by
  rcases x with i | i <;> rcases y with j | j <;> unfold net <;> infer_instance

/-- The five closed paths. -/
def five : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
  {{.inl 0, .inl 1, .inl 2}, {.inr 0, .inr 1, .inr 2}, {.inl 0, .inl 1, .inr 1, .inr 0},
    {.inl 0, .inl 2, .inr 2, .inr 0}, {.inl 1, .inl 2, .inr 2, .inr 1}}

/-- Step 2. If all three `a_i` are in `S`, no `b_i` is in `S`. -/
lemma three (S : Finset (Fin 3 ⊕ Fin 3)) (two : ∀ x ∈ S, (S.filter (net x)).card = 2)
    {f g : Fin 3 → Fin 3 ⊕ Fin 3} (hf : ∀ i, f i ∈ S) (inj : Function.Injective f)
    (ne : ∀ i j, f i ≠ g j) (ff : ∀ i j, i ≠ j → net (f i) (f j)) (fg : ∀ i, net (f i) (g i))
    (i : Fin 3) : g i ∉ S := by
  intro hi
  have big : (insert (g i) ((Finset.univ.erase i).map ⟨f, inj⟩)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i)]
    · rfl
    · simp [ne]
  have sub : insert (g i) ((Finset.univ.erase i).map ⟨f, inj⟩) ⊆ S.filter (net (f i)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨hi, fg i⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨hf j, ff i j (Finset.ne_of_mem_erase hj).symm⟩
  have := Finset.card_le_card sub
  rw [big, two _ (hf i)] at this
  omega

/-- Step 2. There are only five nonempty sets in which each vertex is joined with exactly two
others. The two cases with three corners of one kind are done as in the text, and the last case is a
check of the remaining sets. -/
lemma only_five (S : Finset (Fin 3 ⊕ Fin 3)) (ne : S.Nonempty)
    (two : ∀ x ∈ S, (S.filter (net x)).card = 2) : S ∈ five := by
  by_cases ha : ∀ i, .inl i ∈ S
  · have hb := three S two (g := .inr) ha Sum.inl_injective (by simp) (fun _ _ h => h) fun _ => rfl
    have : S = {.inl 0, .inl 1, .inl 2} := by
      ext x
      rcases x with i | i
      · fin_cases i <;> simp [ha]
      · fin_cases i <;> simp [hb]
    rw [this]
    decide
  by_cases hb : ∀ i, .inr i ∈ S
  · have ha := three S two (g := .inl) hb Sum.inr_injective (by simp) (fun _ _ h => h) fun _ => rfl
    have : S = {.inr 0, .inr 1, .inr 2} := by
      ext x
      rcases x with i | i
      · fin_cases i <;> simp [ha]
      · fin_cases i <;> simp [hb]
    rw [this]
    decide
  · revert S
    decide +kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

omit [FiniteDimensional ℝ E] in
/-- The vertices of `P` on an edge are its two ends. -/
lemma ends {v w : E} (hv : v ∈ P.extremePoints ℝ) (hw : w ∈ P.extremePoints ℝ) (a : Adj P v w) :
    P.extremePoints ℝ ∩ segment ℝ v w = {v, w} := by
  refine Subset.antisymm ?_ ?_
  · rw [← face_vertices a.2, ← convexHull_pair]
    exact extremePoints_convexHull_subset
  · rintro x (rfl | rfl)
    · exact ⟨hv, left_mem_segment ℝ _ _⟩
    · exact ⟨hw, right_mem_segment ℝ _ _⟩

/-- The nine edges as pairs. -/
def nine : Finset ((Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3)) :=
  {(.inl 0, .inl 1), (.inl 0, .inl 2), (.inl 1, .inl 2), (.inr 0, .inr 1), (.inr 0, .inr 2),
    (.inr 1, .inr 2), (.inl 0, .inr 0), (.inl 1, .inr 1), (.inl 2, .inr 2)}

lemma nine_iff : ∀ x y, net x y ↔ (x, y) ∈ nine ∨ (y, x) ∈ nine := by decide

lemma nine_pairs : ∀ p ∈ nine, ∀ p' ∈ nine,
    ({p.1, p.2} : Finset (Fin 3 ⊕ Fin 3)) = {p'.1, p'.2} → p = p' := by decide +kernel

section Net
variable {v : Fin 3 ⊕ Fin 3 → E} (h : IsPolytope P) (inj : Function.Injective v)
  (vert : P.extremePoints ℝ = range v) (adj : ∀ x y, Adj P (v x) (v y) ↔ net x y)
include h inj vert adj

/-- The list gives nine edges. -/
lemma edge_number : faceNumber P 1 = 9 := by
  have mem (x) : v x ∈ P.extremePoints ℝ := vert ▸ mem_range_self x
  have eq : {F | IsFace P F ∧ dim F = 1} = (fun p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) => segment ℝ (v p.1) (v p.2)) '' nine := by
    ext K
    constructor
    · rintro ⟨hK, one⟩
      obtain ⟨x, hx, -⟩ := highest (face_polytope h hK) hK.1 0
      rw [face_vertices hK] at hx
      obtain ⟨w, hw, ne, rfl⟩ := edge_ends h hx.1 ⟨hK, one, hx.2⟩
      obtain ⟨hx, -⟩ := hx
      rw [vert] at hx hw
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hw
      rcases (nine_iff x y).mp ((adj x y).mp ⟨ne.symm, hK⟩) with m | m
      · exact ⟨_, m, rfl⟩
      · exact ⟨_, m, segment_symm ℝ _ _⟩
    · rintro ⟨p, hp, rfl⟩
      have a := (adj p.1 p.2).mpr ((nine_iff _ _).mpr (.inl hp))
      exact ⟨a.2, dim_segment a.1⟩
  have inj' : InjOn (fun p : (Fin 3 ⊕ Fin 3) × (Fin 3 ⊕ Fin 3) => segment ℝ (v p.1) (v p.2)) nine := by
    intro p hp p' hp' e
    have a := ends (mem _) (mem _) ((adj p.1 p.2).mpr ((nine_iff _ _).mpr (.inl hp)))
    have a' := ends (mem _) (mem _) ((adj p'.1 p'.2).mpr ((nine_iff _ _).mpr (.inl hp')))
    have e : segment ℝ (v p.1) (v p.2) = segment ℝ (v p'.1) (v p'.2) := e
    rw [e, a', ← image_pair, ← image_pair, (image_injective.mpr inj).eq_iff] at a
    refine nine_pairs p hp p' hp' (Finset.coe_injective ?_)
    simpa using a.symm
  rw [faceNumber, eq, inj'.ncard_image, ncard_coe_finset]
  decide

/-- Step 1. Each vertex of a facet is joined with exactly two others in it. -/
lemma facet_five {F : Set E} (hF : IsFace P F) (two : dim F = 2) :
    ∃ S ∈ five, F.extremePoints ℝ = v '' S := by
  classical
  let S : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.filter fun x => v x ∈ F
  have hS (x) : x ∈ S ↔ v x ∈ F := by simp [S]
  have ext : F.extremePoints ℝ = v '' S := by
    rw [face_vertices hF, vert]
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hS x).mpr hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, (hS x).mp hx⟩
  have pF := face_polytope h hF
  refine ⟨S, only_five S ?_ fun x hx => ?_, ext⟩
  · obtain ⟨y, hy, -⟩ := highest pF hF.1 0
    rw [ext] at hy
    obtain ⟨x, hx, -⟩ := hy
    exact ⟨x, hx⟩
  · have hv : v x ∈ P.extremePoints ℝ := vert ▸ mem_range_self x
    have c : (edgesAt F (v x)).ncard = 2 :=
      Football.polygon_vertex pF two (by rw [ext]; exact mem_image_of_mem v hx)
    rw [← card_ends h hv hF ((hS x).mp hx)] at c
    rw [← c, ← ncard_coe_finset, ← ncard_image_of_injective _ inj]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz
      exact ⟨vert ▸ mem_range_self z, (adj x z).mpr h2, (hS z).mp h1⟩
    · rintro ⟨h1, h2, h3⟩
      rw [vert] at h1
      obtain ⟨z, rfl⟩ := h1
      exact ⟨z, Finset.mem_filter.mpr ⟨(hS z).mpr h3, (adj x z).mp h2⟩, rfl⟩

/-- Step 3. There are five facets, and different ones have different vertex sets. -/
lemma facets (d : dim P = 3) : faceNumber P 2 = 5 ∧
    (fun F => F.extremePoints ℝ) '' {F | IsFace P F ∧ dim F = 2} =
      (fun S : Finset (Fin 3 ⊕ Fin 3) => v '' S) '' five := by
  have ne : P.Nonempty := ⟨v (.inl 0), 
    (vert ▸ mem_range_self (Sum.inl 0) : v (.inl 0) ∈ P.extremePoints ℝ).1⟩
  have f0 : faceNumber P 0 = 6 := by
    rw [Football.vertex_number h, vert, ← image_univ, ncard_image_of_injective _ inj, ncard_univ]
    simp
  have f2 : faceNumber P 2 = 5 := by
    have := (EulerSweep.euler h ne).2.2 d
    rw [f0, edge_number h inj vert adj] at this
    push_cast at this
    omega
  have inj' : InjOn (fun F => F.extremePoints ℝ) {F | IsFace P F ∧ dim F = 2} := by
    intro F hF G hG e
    have e : F.extremePoints ℝ = G.extremePoints ℝ := e
    rw [((twoDescriptions F).2 (face_polytope h hF.1)).2, e,
      ← ((twoDescriptions G).2 (face_polytope h hG.1)).2]
  refine ⟨f2, eq_of_subset_of_ncard_le ?_ ?_ (five.finite_toSet.image _)⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨S, hS, e⟩ := facet_five h inj vert adj hF.1 hF.2
    exact ⟨S, hS, e.symm⟩
  · rw [inj'.ncard_image, show {F | IsFace P F ∧ dim F = 2}.ncard = 5 from f2]
    refine (ncard_image_le five.finite_toSet).trans ?_
    rw [ncard_coe_finset]
    decide

end Net

/-- x.geo.walls.six-corner-net.solution. The six vertices are different, there are no others, and
the edges between them are those of the list. Then there are nine edges and five facets, and the
vertex sets of the facets are the two triangles and the three quadrangles. -/
theorem six_corner_net (h : IsPolytope P) (d : dim P = 3) (a b : Fin 3 → E)
    (six : Function.Injective (Sum.elim a b)) (vert : P.extremePoints ℝ = range a ∪ range b)
    (aa : ∀ i j, i ≠ j → Adj P (a i) (a j)) (bb : ∀ i j, i ≠ j → Adj P (b i) (b j))
    (ab : ∀ i j, Adj P (a i) (b j) ↔ i = j) :
    faceNumber P 1 = 9 ∧ faceNumber P 2 = 5 ∧
    {S | ∃ F, IsFace P F ∧ dim F = 2 ∧ F.extremePoints ℝ = S} =
      {{a 0, a 1, a 2}, {b 0, b 1, b 2}, {a 0, a 1, b 1, b 0}, {a 0, a 2, b 2, b 0},
        {a 1, a 2, b 2, b 1}} := by
  have vert' : P.extremePoints ℝ = range (Sum.elim a b) := by rw [vert, Sum.elim_range]
  have adj (x y) : Adj P (Sum.elim a b x) (Sum.elim a b y) ↔ net x y := by
    rcases x with i | i <;> rcases y with j | j
    · exact ⟨fun k e => k.1 (e ▸ rfl), aa i j⟩
    · exact ab i j
    · refine Iff.trans ⟨fun k => ?_, fun k => ?_⟩ ((ab j i).trans eq_comm)
      · exact ⟨k.1.symm, segment_symm ℝ (b i) (a j) ▸ k.2⟩
      · exact ⟨k.1.symm, segment_symm ℝ (a j) (b i) ▸ k.2⟩
    · exact ⟨fun k e => k.1 (e ▸ rfl), bb i j⟩
  obtain ⟨f2, eq⟩ := facets h six vert' adj d
  refine ⟨edge_number h six vert' adj, f2, ?_⟩
  have : {S | ∃ F, IsFace P F ∧ dim F = 2 ∧ F.extremePoints ℝ = S} =
      (fun F => F.extremePoints ℝ) '' {F | IsFace P F ∧ dim F = 2} := by
    ext S
    exact ⟨fun ⟨F, h1, h2, e⟩ => ⟨F, ⟨h1, h2⟩, e⟩, fun ⟨F, ⟨h1, h2⟩, e⟩ => ⟨F, h1, h2, e⟩⟩
  rw [this, eq]
  simp [five, image_insert_eq]

end Arche.Lessons.Next.N10Walls.SixCornerNet
