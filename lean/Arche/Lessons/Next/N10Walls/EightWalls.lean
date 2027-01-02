import Arche.Lessons.Next.N10Walls.UpperBoundReached
import Arche.Lessons.Polytopes.CubeNumbers

/-! x.geo.walls.eight-walls.solution: polytopes of dimension 4 with eight walls, and the facets of a
cyclic polytope of dimension 4 with six vertices. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.EightWalls
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections Shared2 Football
open SharedA SharedB Facets UpperBoundSimple UpperBoundReached

/-- A polytope with `n` facets is the intersection of `n` closed half-spaces. -/
lemma n_walls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (h : IsPolytope P) (full : dim P = finrank ℝ E) (pos : 1 ≤ finrank ℝ E) {n : ℕ}
    (hn : {F | IsFacet P F}.ncard = n) :
    ∃ (a : Fin n → E →ₗ[ℝ] ℝ) (b : Fin n → ℝ), P = poly a b := by
  obtain ⟨m, a, b, rfl, irr⟩ := exists_irredundant ((twoDescriptions P).1.mp h).2
  obtain ⟨e, inj⟩ := (facets _ rfl pos a b h full irr).1
  have : {F | IsFacet (poly a b) F}.ncard = m := by
    rw [e, ← image_univ, ncard_image_of_injective _ inj, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  obtain rfl := this.symm.trans hn
  exact ⟨a, b, rfl⟩

/-- Step 1. The number `20 = M(8, 4)` is reached, by the polar set of a cyclic polytope. -/
lemma twenty : ∃ (a : Fin 8 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (b : Fin 8 → ℝ), IsPolytope (poly a b) ∧
    dim (poly a b) = 4 ∧ ((poly a b).extremePoints ℝ).ncard = 20 := by
  have mono : StrictMono fun i : Fin 8 => ((i : ℕ) : ℝ) := fun i j l => Nat.cast_lt.mpr l
  obtain ⟨⟨p, h0⟩, all⟩ := upper_bound_reached (d := 4) (by norm_num) (by norm_num) mono
  obtain ⟨⟨h, d, -, f⟩, -, v, -⟩ := all p h0
  -- back to the space of the 4-tuples
  let e : ConvexBodies.Polar.V 4 →ₗ[ℝ] (Fin 4 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ) : _ →ₗ[ℝ] _)
  have ie : Function.Injective e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).injective
  let Q := move e 0 '' ConvexBodies.Polar.polar (moved (fun i : Fin 8 => ((i : ℕ) : ℝ)) p)
  have hQ : IsPolytope Q := move_polytope h 0
  have dQ : dim Q = 4 := (move_dim ie 0 _).trans d
  have fac {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E} (dQ : dim Q = 4) :
      {G | IsFacet Q G}.ncard = faceNumber Q 3 := by
    rw [faceNumber]
    congr 1
    ext G
    exact and_congr_right fun _ => by omega
  have fQ : {F | IsFacet Q F}.ncard = 8 := by
    rw [fac dQ, move_faceNumber ie, ← fac d, f]
  have vQ : (Q.extremePoints ℝ).ncard = 20 := by
    rw [← vertex_number hQ, move_faceNumber ie, vertex_number h, v]
    decide
  obtain ⟨a, b, eq⟩ := n_walls hQ (dQ.trans (by simp)) (by simp) fQ
  exact ⟨a, b, eq ▸ ⟨hQ, dQ, vQ⟩⟩

/-- Step 1. The cube `[0, 1]⁴` has eight walls and `16` vertices. -/
lemma cube_walls : (∃ (a : Fin 8 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (b : Fin 8 → ℝ), Cube.cube 4 = poly a b) ∧
    ((Cube.cube 4).extremePoints ℝ).ncard = 16 := by
  constructor
  · let e : Fin 8 ≃ Fin 4 ⊕ Fin 4 := (finSumFinEquiv (m := 4) (n := 4)).symm
    refine ⟨Cube.wa ∘ e, Cube.wb ∘ e, ?_⟩
    rw [Cube.cube_eq]
    ext x
    exact (e.forall_congr_right (q := fun i => Cube.wa i x ≤ Cube.wb i)).symm
  · rw [← vertex_number Cube.cube_polytope, Cube.face_count]
    norm_num

/-- Step 2. Between two left out places `i < j` there are `j - i - 1` others. -/
lemma even_iff (S : Finset (Fin 6)) (card : S.card = 4) :
    (∀ j k, j < k → j ∉ S → k ∉ S → Even (S.filter fun i => j < i ∧ i < k).card) ↔
      ∃ i j : Fin 6, i < j ∧ Odd (j.val - i.val) ∧ S = {i, j}ᶜ := by
  obtain ⟨i, j, ne, eq⟩ := Finset.card_eq_two.mp (by
    rw [Finset.card_compl, card, Fintype.card_fin] : Sᶜ.card = 2)
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm (by rw [eq, Finset.pair_comm]) (lt_of_le_of_ne (not_lt.mp lt) ne.symm)
  have eS : S = {i, j}ᶜ := by rw [← eq, compl_compl]
  have out (k) : k ∉ S ↔ k = i ∨ k = j := by rw [eS]; simp; tauto
  have between : (S.filter fun k => i < k ∧ k < j) = Finset.Ioo i j := by
    ext k
    rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra no
    rcases (out k).mp no with rfl | rfl
    · exact lt_irrefl _ h.1
    · exact lt_irrefl _ h.2
  have number : (S.filter fun k => i < k ∧ k < j).card = j.val - i.val - 1 := by
    rw [between, Fin.card_Ioo]
  have lt' : i.val < j.val := lt
  have parity : Even (j.val - i.val - 1) ↔ Odd (j.val - i.val) := by
    rw [Nat.even_iff, Nat.odd_iff]
    omega
  constructor
  · intro h
    refine ⟨i, j, lt, parity.mp ?_, eS⟩
    rw [← number]
    exact h i j lt ((out i).mpr (.inl rfl)) ((out j).mpr (.inr rfl))
  · rintro ⟨i', j', l, odd, e⟩ k k' kk hk hk'
    have : (i = i' ∧ j = j') := by
      have m : ({i, j} : Finset (Fin 6)) = {i', j'} := by rw [← eq, e, compl_compl]
      have h1 : i ∈ ({i', j'} : Finset (Fin 6)) := m ▸ by simp
      have h2 : j ∈ ({i', j'} : Finset (Fin 6)) := m ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (lt_irrefl _ lt).elim
      · exact ⟨rfl, rfl⟩
      · exact (lt_asymm lt l).elim
      · exact (lt_irrefl _ lt).elim
    obtain ⟨rfl, rfl⟩ := this
    rcases (out k).mp hk with rfl | rfl <;> rcases (out k').mp hk' with rfl | rfl
    · exact (lt_irrefl _ kk).elim
    · rw [number]
      exact parity.mpr odd
    · exact (lt_asymm kk lt).elim
    · exact (lt_irrefl _ kk).elim

/-- The nine sets: two places `i < j` with an odd difference are left out. -/
def nine : Finset (Finset (Fin 6)) :=
  ((Finset.univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1 < p.2 ∧ Odd (p.2.val - p.1.val)).image
    fun p => {p.1, p.2}ᶜ

lemma mem_nine (S : Finset (Fin 6)) :
    S ∈ nine ↔ ∃ i j : Fin 6, i < j ∧ Odd (j.val - i.val) ∧ S = {i, j}ᶜ := by
  simp only [nine, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  exact exists₂_congr fun i j => ⟨fun h => ⟨h.1.1, h.1.2, h.2.symm⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.symm⟩⟩

/-- x.geo.walls.eight-walls.solution. (a) At most `20` vertices, and `20` occurs; the cube has `16`.
(b) For six points on the curve `(t, t², t³, t⁴)`, in the order of the parameters, four of them are
the vertices of a facet exactly if the two others have places with an odd difference. There are nine
such sets and nine facets, and `M(6, 4) = 9`. -/
theorem eight_walls :
    ((∀ (a : Fin 8 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (b : Fin 8 → ℝ), IsPolytope (poly a b) →
        dim (poly a b) = 4 → ((poly a b).extremePoints ℝ).ncard ≤ 20) ∧
      (∃ (a : Fin 8 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (b : Fin 8 → ℝ), IsPolytope (poly a b) ∧
        dim (poly a b) = 4 ∧ ((poly a b).extremePoints ℝ).ncard = 20) ∧
      (∃ (a : Fin 8 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (b : Fin 8 → ℝ), Cube.cube 4 = poly a b) ∧
      ((Cube.cube 4).extremePoints ℝ).ncard = 16) ∧
    ∀ t : Fin 6 → ℝ, StrictMono t →
      (∀ S : Finset (Fin 6), S.card = 4 →
        ((∃ F, IsFacet (Cyclic.cyclic 4 t) F ∧
            F.extremePoints ℝ = (fun i => Cyclic.curve 4 (t i)) '' S) ↔
          ∃ i j : Fin 6, i < j ∧ Odd (j.val - i.val) ∧ S = {i, j}ᶜ)) ∧
      {S : Finset (Fin 6) | ∃ i j : Fin 6, i < j ∧ Odd (j.val - i.val) ∧ S = {i, j}ᶜ}.ncard = 9 ∧
      {F | IsFacet (Cyclic.cyclic 4 t) F}.ncard = 9 ∧ bound 6 4 = 9 := by
  refine ⟨⟨fun a b h d => ?_, twenty, cube_walls⟩, fun t mono => ?_⟩
  · have := (UpperBound.upper_bound (n := 8) (d := 4) (E := Fin 4 → ℝ) (by norm_num)
      (by norm_num)).2.2.1 (by simp) a b h d
    exact this.trans_eq (by decide)
  have dC : dim (Cyclic.cyclic 4 t) = 4 := Cyclic.dim_cyclic mono (by norm_num)
  have key (S : Finset (Fin 6)) (card : S.card = 4) :
      (∃ F, IsFacet (Cyclic.cyclic 4 t) F ∧
        F.extremePoints ℝ = (fun i => Cyclic.curve 4 (t i)) '' S) ↔ S ∈ nine := by
    rw [mem_nine, ← even_iff S card,
      ← (Cyclic.cyclicPolytope (d := 4) (by norm_num) (by norm_num) mono).2.2 S card]
    simp only [IsFacet, dC, and_assoc]
  have c9 : nine.card = 9 := by decide
  have four : ∀ S ∈ nine, S.card = 4 := by decide
  have hull (S : Finset (Fin 6)) (card : S.card = 4) :=
    hull_vertices (d := 4) mono (by norm_num) S (by omega)
  refine ⟨fun S card => (key S card).trans (mem_nine S), ?_, ?_, by decide⟩
  · rw [← c9, ← ncard_coe_finset]
    congr 1
    ext S
    exact (mem_nine S).symm
  · have eq : {F | IsFacet (Cyclic.cyclic 4 t) F} =
        (fun S : Finset (Fin 6) => convexHull ℝ ((fun i => Cyclic.curve 4 (t i)) '' S)) '' nine := by
      have pC : IsPolytope (Cyclic.cyclic 4 t) := polytope_range _
      ext F
      constructor
      · intro hF
        have d := hF.2
        rw [dC] at d
        obtain ⟨S, card, rfl⟩ := face_points mono (by norm_num) hF.1 (by omega)
        have card : S.card = 4 := by omega
        exact ⟨S, (key S card).mp ⟨_, hF, hull S card⟩, rfl⟩
      · rintro ⟨S, hS, rfl⟩
        obtain ⟨F, hF, e⟩ := (key S (four S hS)).mpr hS
        change IsFacet _ (convexHull ℝ _)
        rw [← e, ← ((twoDescriptions F).2 (face_polytope pC hF.1)).2]
        exact hF
    have inj : InjOn (fun S : Finset (Fin 6) =>
        convexHull ℝ ((fun i => Cyclic.curve 4 (t i)) '' S)) nine := by
      intro S hS S' hS' e
      have e := congrArg (fun F : Set (Fin 4 → ℝ) => F.extremePoints ℝ) e
      simp only [hull S (four S hS), hull S' (four S' hS')] at e
      exact Finset.coe_injective ((image_injective.mpr (curve_inj mono (by norm_num))) e)
    rw [eq, inj.ncard_image, ncard_coe_finset, c9]

end Arche.Lessons.Next.N10Walls.EightWalls
