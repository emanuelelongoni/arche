import Arche.Lessons.Next.N10Walls.SharedC

/-! geo.walls.false-direction.witness: a pyramid over a square, with the tip up or down. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.FalseDirection
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections SharedC

/-- The four corners `(-1,-1,0)`, `(1,-1,0)`, `(-1,1,0)`, `(1,1,0)` of the square, and the tip. -/
def q : Fin 5 → Fin 3 → ℤ := ![![-1, -1, 0], ![1, -1, 0], ![-1, 1, 0], ![1, 1, 0], ![0, 0, 1]]

/-- The pyramid. -/
def P : Set (Fin 3 → ℝ) := convexHull ℝ (range fun k => pt (q k))

/-- The walls: the ground and `±x + z ≤ 1`, `±y + z ≤ 1`. -/
def A : Fin 5 → Fin 3 → ℤ := ![![0, 0, -1], ![1, 0, 1], ![-1, 0, 1], ![0, 1, 1], ![0, -1, 1]]

def B : Fin 5 → ℤ := ![0, 1, 1, 1, 1]

abbrev T : Fin 5 → Finset (Fin 5) := table A B q

lemma q_mem (k : Fin 5) : pt (q k) ∈ poly (fun i => form (A i)) fun i => ((B i : ℤ) : ℝ) := by
  intro i
  rw [form_pt, Int.cast_le]
  revert k i
  decide

/-- At the height `z` the section is a square with the half side `1 - z`. Its corners lie on the
edges from the tip. -/
lemma P_poly : P = poly (fun i => form (A i)) fun i => ((B i : ℤ) : ℝ) := by
  refine Subset.antisymm (convexHull_min ?_ convex_poly) fun x hx => ?_
  · rintro _ ⟨k, rfl⟩
    exact q_mem k
  · have h0 : 0 ≤ x 2 := by simpa [form_apply, A, B, Fin.sum_univ_three] using hx 0
    have h1 : x 0 + x 2 ≤ 1 := by simpa [form_apply, A, B, Fin.sum_univ_three] using hx 1
    have h2 : -x 0 + x 2 ≤ 1 := by simpa [form_apply, A, B, Fin.sum_univ_three] using hx 2
    have h3 : x 1 + x 2 ≤ 1 := by simpa [form_apply, A, B, Fin.sum_univ_three] using hx 3
    have h4 : -x 1 + x 2 ≤ 1 := by simpa [form_apply, A, B, Fin.sum_univ_three] using hx 4
    have cv : Convex ℝ P := convex_convexHull ℝ _
    have mem (k) : pt (q k) ∈ P := subset_convexHull ℝ _ (mem_range_self k)
    have up (k) : (1 - x 2) • pt (q k) + x 2 • pt (q 4) ∈ P :=
      cv (mem k) (mem 4) (by linarith) h0 (by ring)
    -- the sides of the section parallel to the first axis
    have low : (x 0 • ![1, 0, 0] + ![0, x 2 - 1, x 2] : Fin 3 → ℝ) ∈ P := by
      rw [add_comm]
      refine between cv (r := 1 - x 2) ?_ ?_ (by linarith) (by linarith)
      · convert up 1 using 1
        ext j; fin_cases j <;> simp [pt, q]
      · convert up 0 using 1
        ext j; fin_cases j <;> simp [pt, q]
    have high : (x 0 • ![1, 0, 0] + ![0, 1 - x 2, x 2] : Fin 3 → ℝ) ∈ P := by
      rw [add_comm]
      refine between cv (r := 1 - x 2) ?_ ?_ (by linarith) (by linarith)
      · convert up 3 using 1
        ext j; fin_cases j <;> simp [pt, q]
      · convert up 2 using 1
        ext j; fin_cases j <;> simp [pt, q]
    have := between cv (z := ![x 0, 0, x 2]) (d := ![0, 1, 0]) (r := 1 - x 2) (y := x 1)
      (by convert high using 1; ext j; fin_cases j <;> simp)
      (by convert low using 1; ext j; fin_cases j <;> simp) (by linarith) (by linarith)
    convert this using 1
    ext j; fin_cases j <;> simp

theorem model : Model P (fun i => form (A i)) (fun i => ((B i : ℤ) : ℝ)) (fun k => pt (q k)) T where
  walls := P_poly
  hull := rfl
  tight := table_tight A B q

lemma one : ∀ k, {k} ∈ sets T := by decide +kernel

lemma all : Finset.univ ∈ sets T := by decide +kernel

/-- The heights `x + 2y + 10z` and `x + 2y - 10z`. -/
def up : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := form ![1, 2, 10]
def down : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := form ![1, 2, -10]

lemma up_pt (k : Fin 5) : up (pt (q k)) = ((![-3, -1, 1, 3, 10] : Fin 5 → ℤ) k : ℝ) := by
  rw [up, form_pt, Int.cast_inj]
  revert k
  decide

lemma down_pt (k : Fin 5) : down (pt (q k)) = ((![-3, -1, 1, 3, -10] : Fin 5 → ℤ) k : ℝ) := by
  rw [down, form_pt, Int.cast_inj]
  revert k
  decide

lemma up_count (k : Fin 5) : (arriving P up (pt (q k))).ncard = (![0, 1, 1, 2, 4] : Fin 5 → ℕ) k := by
  rw [model.arriving_eq one all up_pt]
  revert k
  decide +kernel

lemma down_count (k : Fin 5) :
    (arriving P down (pt (q k))).ncard = (![1, 2, 2, 3, 0] : Fin 5 → ℕ) k := by
  rw [model.arriving_eq one all down_pt]
  revert k
  decide +kernel

lemma inj_of {c : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {t : Fin 5 → ℤ} (ht : ∀ k, c (pt (q k)) = t k)
    (inj : Function.Injective t) : InjOn c (P.extremePoints ℝ) := by
  rw [model.vertices one]
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ e
  change c (pt (q k)) = c (pt (q l)) at e
  rw [ht, ht, Int.cast_inj] at e
  rw [inj e]

/-- geo.walls.false-direction.witness. In this order: the pyramid with its five vertices and the
edges at the tip; the heights with the tip on top; the heights with the tip at the bottom; the
refuted claim; the place where the proof for simple polytopes breaks, with the corners `(-1,-1,0)`
and `(1,1,0)`, and `(1,-1,0)` and `(-1,1,0)`. -/
theorem false_direction :
    (IsPolytope P ∧ P.extremePoints ℝ = range (fun k => pt (q k)) ∧
      ∀ k, k ≠ 4 → Adj P (pt (q 4)) (pt (q k))) ∧
    (InjOn up (P.extremePoints ℝ) ∧ (∀ x, up x = x 0 + 2 * x 1 + 10 * x 2) ∧
      (∀ k, (arriving P up (pt (q k))).ncard = (![0, 1, 1, 2, 4] : Fin 5 → ℕ) k) ∧
      ∀ i : Fin 5, hNumber P up i = (![1, 2, 1, 0, 1] : Fin 5 → ℕ) i) ∧
    (InjOn down (P.extremePoints ℝ) ∧ (∀ x, down x = x 0 + 2 * x 1 - 10 * x 2) ∧
      (∀ k, (arriving P down (pt (q k))).ncard = (![1, 2, 2, 3, 0] : Fin 5 → ℕ) k) ∧
      ∀ i : Fin 5, hNumber P down i = (![1, 1, 2, 1, 0] : Fin 5 → ℕ) i) ∧
    (¬ ∀ (Q : Set (Fin 3 → ℝ)) (c c' : (Fin 3 → ℝ) →ₗ[ℝ] ℝ), IsPolytope Q →
      InjOn c (Q.extremePoints ℝ) → InjOn c' (Q.extremePoints ℝ) →
      ∀ i, hNumber Q c i = hNumber Q c' i) ∧
    (¬ IsSimple P ∧ ∀ k l, (k = 0 ∧ l = 3) ∨ (k = 1 ∧ l = 2) →
      ¬ ∃ F, IsFace P F ∧ dim F = 2 ∧ edgesAt F (pt (q 4)) =
        {segment ℝ (pt (q 4)) (pt (q k)), segment ℝ (pt (q 4)) (pt (q l))}) := by
  have adj (k) (hk : k ≠ 4) : Adj P (pt (q 4)) (pt (q k)) :=
    (model.adj_iff one).mpr ⟨hk.symm, by revert k; decide +kernel⟩
  have hup (i : Fin 5) : hNumber P up i = (![1, 2, 1, 0, 1] : Fin 5 → ℕ) i := by
    rw [model.hNumber_eq one up_count]
    revert i
    decide
  have hdown (i : Fin 5) : hNumber P down i = (![1, 1, 2, 1, 0] : Fin 5 → ℕ) i := by
    rw [model.hNumber_eq one down_count]
    revert i
    decide
  have iup : InjOn up (P.extremePoints ℝ) := inj_of up_pt (by decide)
  have idown : InjOn down (P.extremePoints ℝ) := inj_of down_pt (by decide)
  have opposite (k l) (hkl : (k = 0 ∧ l = 3) ∨ (k = 1 ∧ l = 2)) :
      ¬ ∃ F, IsFace P F ∧ dim F = 2 ∧ edgesAt F (pt (q 4)) =
        {segment ℝ (pt (q 4)) (pt (q k)), segment ℝ (pt (q 4)) (pt (q l))} := by
    rintro ⟨F, hF, -, e⟩
    obtain ⟨S, hS, rfl⟩ := model.face_iff.mp hF
    have ends (n) (hn : segment ℝ (pt (q 4)) (pt (q n)) ∈
        edgesAt (span (fun k => pt (q k)) S) (pt (q 4))) : 4 ∈ S ∧ n ∈ S :=
      ⟨(model.mem_span hS).mp (hn.1.subset (left_mem_segment ℝ _ _)),
        (model.mem_span hS).mp (hn.1.subset (right_mem_segment ℝ _ _))⟩
    obtain ⟨h4, hk⟩ := ends k (e ▸ .inl rfl)
    obtain ⟨-, hl⟩ := ends l (e ▸ .inr rfl)
    -- a face with these three corners contains all corners, and then a third edge
    have t1 : ∀ S ∈ sets T, {4, 0, 3} ⊆ S → 1 ∈ S := by decide +kernel
    have t2 : ∀ S ∈ sets T, {4, 1, 2} ⊆ S → 0 ∈ S := by decide +kernel
    obtain ⟨n, hn, n4, nk, nl⟩ : ∃ n ∈ S, n ≠ 4 ∧ n ≠ k ∧ n ≠ l := by
      rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1, t1 S hS (by simp [Finset.insert_subset_iff, h4, hk, hl]), by decide⟩
      · exact ⟨0, t2 S hS (by simp [Finset.insert_subset_iff, h4, hk, hl]), by decide⟩
    have m : segment ℝ (pt (q 4)) (pt (q n)) ∈ edgesAt (span (fun k => pt (q k)) S) (pt (q 4)) := by
      rw [model.edges_span one hS h4]
      exact ⟨n, ⟨hn, (model.adj_iff one).mp (adj n n4)⟩, rfl⟩
    have vert (n) : pt (q n) ∈ P.extremePoints ℝ := by
      rw [model.vertices one]
      exact mem_range_self n
    have inj := model.injective one
    rw [e] at m
    rcases m with m | m
    · by_cases k4 : k = 4
      · omega
      · exact nk (inj (Shared2.edge_inj (vert n) (adj n n4) (adj k k4) m))
    · by_cases l4 : l = 4
      · omega
      · exact nl (inj (Shared2.edge_inj (vert n) (adj n n4) (adj l l4) m))
  refine ⟨⟨model.polytope, model.vertices one, adj⟩, ⟨iup, fun x => ?_, up_count, hup⟩,
    ⟨idown, fun x => ?_, down_count, hdown⟩, fun claim => ?_, fun s => ?_, opposite⟩
  · simp [up, form_apply, Fin.sum_univ_three]
  · simp [down, form_apply, Fin.sum_univ_three]
    ring
  · have := claim P up down model.polytope iup idown 1
    rw [show (1 : ℕ) = ((1 : Fin 5) : ℕ) from rfl, hup, hdown] at this
    exact absurd this (by decide)
  · have := DehnSommerville.independent model.polytope s iup idown 1
    rw [show (1 : ℕ) = ((1 : Fin 5) : ℕ) from rfl, hup, hdown] at this
    exact absurd this (by decide)

end Arche.Lessons.Next.N10Walls.FalseDirection
