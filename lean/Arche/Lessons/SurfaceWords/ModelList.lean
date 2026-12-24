import Arche.Lessons.SurfaceWords.Models

/-! Five complexes, given by lists of triangles, and their cyclic coverings, for top.surfaces.coverings.

The two complexes `two` and `three` with the characteristics -2 and -1 have a covering with `d` sheets for each
`d ≥ 1` (`cyclic`). So there is a complex as in (b) of top.surfaces.words with each characteristic of a
surface `S_h` with `h ≥ 1` (`exists_orientable`) and of a surface `N_k` (`exists_nonorientable`). -/

open Finset
open Arche.Lessons.SurfaceWords.Complexes Arche.Lessons.SurfaceWords.Plans
open Arche.Lessons.SurfaceWords.CoveringComplex Arche.Lessons.SurfaceWords.Models
namespace Arche.Lessons.SurfaceWords.ModelList
noncomputable section
attribute [local instance] Classical.propDecidable

/-! ### Cyclic coverings -/

/-- `ℤ/d` as the set of the sheets. -/
def Sheet (d : ℕ) : Type := ZMod d
instance (d : ℕ) : CommRing (Sheet d) := inferInstanceAs (CommRing (ZMod d))
instance (d : ℕ) [NeZero d] : Fintype (Sheet d) := inferInstanceAs (Fintype (ZMod d))

section
universe u
variable {V : Type u} [DecidableEq V] {K : Finset (Finset V)}

/-- An integer for each step, with sum 0 around each triangle. -/
structure Steps (K : Finset (Finset V)) (c : V → V → ℤ) : Prop where
  anti : ∀ v w, c w v = -c v w
  tri : ∀ v w x, Tri K v w x → c v w + c w x = c v x

variable {c : V → V → ℤ} (h : Steps K c) (d : ℕ)

/-- A step changes the sheet by the integer. -/
def shift : Transport K fun _ => Sheet d where
  t v w x := x + (c v w : ℤ)
  refl v x := by
    have : c v v = 0 := by have := h.anti v v; omega
    simp [this]
  symm v w _ x := by rw [h.anti v w]; push_cast; ring
  tri v w u t x := by rw [← h.tri v w u t]; push_cast; ring

variable [Fintype V] [NeZero d] (s : IsSurface K)
include h s

/-- If a closed path has the sum 1, the covering is connected. -/
lemma connected {x y z : V} (xy : (graph K).Adj x y) (yz : (graph K).Adj y z) (zx : (graph K).Adj z x)
    (one : c x y + c y z + c z x = 1) : (graph (total (shift h d))).Connected := by
  let R (a b : Σ _ : V, Sheet d) : Prop := (graph (total (shift h d))).Reachable a b
  have edge {v w : V} (k : (graph K).Adj v w) (b : Sheet d) : R ⟨v, b⟩ ⟨w, b + (c v w : ℤ)⟩ :=
    ((adj_iff s).mpr ⟨k, rfl⟩ : (graph (total (shift h d))).Adj ⟨v, b⟩ ⟨w, b + (c v w : ℤ)⟩).reachable
  have next (b : Sheet d) : R ⟨x, b⟩ ⟨x, b + 1⟩ := by
    have := (edge xy b).trans ((edge yz _).trans (edge zx _))
    have e : b + (c x y : ℤ) + (c y z : ℤ) + (c z x : ℤ) = b + 1 := by
      rw [add_assoc, add_assoc, ← Int.cast_add, ← Int.cast_add, ← add_assoc, one, Int.cast_one]
    rwa [e] at this
  have fibre (b : Sheet d) : R ⟨x, 0⟩ ⟨x, b⟩ := by
    have key (n : ℕ) : R ⟨x, 0⟩ ⟨x, (n : Sheet d)⟩ := by
      induction n with
      | zero => rw [Nat.cast_zero]
      | succ n ih => rw [Nat.cast_succ]; exact ih.trans (next _)
    have : ((ZMod.val (n := d) b : ℕ) : Sheet d) = b := ZMod.natCast_zmod_val (n := d) b
    rw [← this]; exact key _
  have path (v : V) : ∃ e : Sheet d, ∀ b, R ⟨v, b⟩ ⟨x, b + e⟩ := by
    obtain ⟨p⟩ := s.conn.preconnected v x
    clear next fibre one xy yz zx
    induction p with
    | nil => exact ⟨0, fun b => by rw [add_zero]⟩
    | @cons v w _ k p ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨(c v w : ℤ) + e, fun b => (edge k b).trans ?_⟩
      rw [← add_assoc]; exact he _
  have all (a : Σ _ : V, Sheet d) : R ⟨x, 0⟩ a := by
    obtain ⟨e, he⟩ := path a.1
    exact (fibre _).trans (he a.2).symm
  exact { preconnected := fun a b => (all a).symm.trans (all b), nonempty := ⟨⟨x, 0⟩⟩ }

/-- A covering with `d` sheets. It is orientable if `K` is, and a twisted band on which all steps are 0 has a
copy in the covering. -/
theorem cyclic {x y z : V} (xy : (graph K).Adj x y) (yz : (graph K).Adj y z) (zx : (graph K).Adj z x)
    (one : c x y + c y z + c z x = 1) :
    ∃ (V' : Type u) (_ : DecidableEq V') (_ : Fintype V') (L : Finset (Finset V')), IsSurface L ∧
      Complexes.chi L = d * Complexes.chi K ∧ (Orientable K → Orientable L) ∧
      ∀ m : Fin 5 → V, (∀ i, Tri K (m i) (m (i + 1)) (m (i + 2))) → (∀ i, m i ≠ m (i + 3)) →
        (∀ i j, c (m i) (m j) = 0) → ¬ Orientable L := by
  refine ⟨Σ _ : V, Sheet d, _, _, total (shift h d), isSurface s (connected h d s xy yz zx one),
    CoveringComplex.chi_eq s fun _ => ZMod.card d, CoveringComplex.orientable s, fun m hm ne hc => ?_⟩
  have zero (i j) : (0 : Sheet d) + (c (m i) (m j) : ℤ) = 0 := by rw [hc, Int.cast_zero, add_zero]
  exact moebius (fun i => ⟨m i, 0⟩) (fun i => (CoveringComplex.tri_iff s).mpr ⟨hm i, zero _ _, zero _ _⟩)
    fun i e => ne i (congrArg Sigma.fst e)

end

/-! ### The lists -/

/-- The torus with 7 vertices. -/
def torusT : List (Tr 7) := [
  (0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2), (0, 3, 2), (1, 4, 3),
  (2, 5, 4), (3, 6, 5), (4, 0, 6), (5, 1, 0), (6, 2, 1)]
def torusL : Fin 7 → List (Fin 7) := ![
  [1, 3, 2, 6, 4, 5], [0, 3, 4, 2, 6, 5], [0, 6, 1, 4, 5, 3], [0, 1, 4, 6, 5, 2], [0, 5, 2, 1, 3, 6],
  [0, 4, 2, 3, 6, 1], [0, 2, 1, 5, 3, 4]]

/-- The projective plane with 6 vertices. -/
def projectiveT : List (Tr 6) := [
  (0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 0), (4, 0, 1), (5, 0, 2), (5, 1, 3), (5, 2, 4), (5, 3, 0),
  (5, 4, 1)]
def projectiveL : Fin 6 → List (Fin 6) := ![
  [1, 2, 5, 3, 4], [0, 2, 3, 5, 4], [0, 1, 3, 4, 5], [0, 4, 2, 1, 5], [0, 3, 2, 5, 1], [0, 2, 4, 1, 3]]

/-- Two tori, joined along a triangle: `S₂`. -/
def twoT : List (Tr 11) := [
  (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2), (0, 3, 2), (1, 4, 3), (2, 5, 4),
  (3, 6, 5), (4, 0, 6), (5, 1, 0), (6, 2, 1), (1, 8, 7), (7, 9, 3), (3, 10, 8), (8, 0, 9), (9, 1, 10),
  (10, 7, 0), (0, 7, 3), (1, 3, 8), (7, 8, 9), (3, 9, 10), (8, 10, 0), (9, 0, 1), (10, 1, 7)]
def twoL : Fin 11 → List (Fin 11) := ![
  [1, 5, 4, 6, 2, 3, 7, 10, 8, 9], [0, 5, 6, 2, 4, 3, 8, 7, 10, 9], [0, 6, 1, 4, 5, 3],
  [0, 2, 5, 6, 4, 1, 8, 10, 9, 7], [0, 5, 2, 1, 3, 6], [0, 4, 2, 3, 6, 1], [0, 2, 1, 5, 3, 4],
  [0, 10, 1, 8, 9, 3], [0, 9, 7, 1, 3, 10], [0, 8, 7, 3, 10, 1], [0, 7, 1, 9, 3, 8]]

/-- Two projective planes, joined along a triangle: `N₂`. -/
def kleinT : List (Tr 9) := [
  (0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 0), (4, 0, 1), (5, 1, 3), (5, 2, 4), (5, 3, 0), (5, 4, 1),
  (0, 6, 2), (6, 2, 7), (2, 7, 8), (7, 8, 0), (8, 0, 6), (5, 6, 7), (5, 2, 8), (5, 7, 0), (5, 8, 6)]
def kleinL : Fin 9 → List (Fin 9) := ![
  [1, 2, 6, 8, 7, 5, 3, 4], [0, 2, 3, 5, 4], [0, 1, 3, 4, 5, 8, 7, 6], [0, 4, 2, 1, 5], [0, 3, 2, 5, 1],
  [0, 3, 1, 4, 2, 8, 6, 7], [0, 2, 7, 5, 8], [0, 8, 2, 6, 5], [0, 7, 2, 5, 6]]

/-- A torus and a projective plane, joined along a triangle: `N₃`. -/
def threeT : List (Tr 10) := [
  (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2), (0, 3, 2), (1, 4, 3), (2, 5, 4),
  (3, 6, 5), (4, 0, 6), (5, 1, 0), (6, 2, 1), (1, 7, 3), (7, 3, 8), (3, 8, 9), (8, 9, 1), (9, 1, 7),
  (0, 7, 8), (0, 3, 9), (0, 8, 1), (0, 9, 7)]
def threeL : Fin 10 → List (Fin 10) := ![
  [1, 5, 4, 6, 2, 3, 9, 7, 8], [0, 5, 6, 2, 4, 3, 7, 9, 8], [0, 6, 1, 4, 5, 3],
  [0, 2, 5, 6, 4, 1, 7, 8, 9], [0, 5, 2, 1, 3, 6], [0, 4, 2, 3, 6, 1], [0, 2, 1, 5, 3, 4], [0, 8, 3, 1, 9],
  [0, 7, 3, 9, 1], [0, 3, 8, 1, 7]]

/-- An integer for each step on the torus: the steps along a closed path add up to the number of times that it
passes around the torus in one direction. It is 0 on the triangle `0 1 3`, where another surface is attached. -/
def table : List (List ℤ) := [
  [0, 0, 1, 0, -1, -1, 0], [0, 0, 0, 0, 1, -1, -1], [-1, 0, 0, -1, 1, 1, -1], [0, 0, 1, 0, 1, 2, 2],
  [1, -1, -1, -1, 0, 0, 1], [1, 1, -1, -2, 0, 0, 0], [0, 1, 1, -2, -1, 0, 0]]
def step {n : ℕ} (a b : Fin n) : ℤ := (table.getD a []).getD b 0

theorem good_torus : Good torusT torusL := by constructor <;> decide +kernel
theorem good_projective : Good projectiveT projectiveL := by constructor <;> decide +kernel
theorem good_klein : Good kleinT kleinL := by constructor <;> decide +kernel
theorem good_two : Good twoT twoL := by constructor <;> decide +kernel
theorem good_three : Good threeT threeL := by constructor <;> decide +kernel

lemma steps {n : ℕ} {T : List (Tr n)} {c : Fin n → Fin n → ℤ} (h1 : ∀ v w, c w v = -c v w)
    (h2 : ∀ t ∈ T, c t.1 t.2.1 + c t.2.1 t.2.2 = c t.1 t.2.2) : Steps (cx T) c :=
  ⟨h1, fun v w x ⟨vw, vx, wx, h⟩ => by
    obtain ⟨t, ht, hv, hw, hx⟩ := Models.tri_iff.mp h
    have e := h2 t ht
    have e1 := h1 t.1 t.2.1
    have e2 := h1 t.2.1 t.2.2
    have e3 := h1 t.1 t.2.2
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
      first | exact absurd rfl vw | exact absurd rfl vx | exact absurd rfl wx | omega⟩

lemma steps_two : Steps (cx twoT) step := steps (by decide +kernel) (by decide +kernel)
lemma steps_three : Steps (cx threeT) step := steps (by decide +kernel) (by decide +kernel)

/-- The twisted band of five triangles in a list. -/
lemma band {n : ℕ} {T : List (Tr n)} (m : Fin 5 → Fin n) (h : ∀ i, (m i ≠ m (i + 1) ∧ m i ≠ m (i + 2) ∧
    m (i + 1) ≠ m (i + 2)) ∧ ∃ t ∈ T, isIn (m i) t ∧ isIn (m (i + 1)) t ∧ isIn (m (i + 2)) t) (i : Fin 5) :
    Tri (cx T) (m i) (m (i + 1)) (m (i + 2)) :=
  ⟨(h i).1.1, (h i).1.2.1, (h i).1.2.2, Models.tri_iff.mpr (h i).2⟩

/-- There are orientable complexes with the characteristics of `S_h` for all `h ≥ 1`. -/
theorem exists_orientable {h : ℕ} (hh : 1 ≤ h) : ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V)
    (K : Finset (Finset V)), IsSurface K ∧ Orientable K ∧ Complexes.chi K = 2 - 2 * h := by
  rcases hh.eq_or_lt with rfl | hh
  · refine ⟨Fin 7, instDecidableEqFin 7, Fin.fintype 7, cx torusT, Models.isSurface good_torus, oriented good_torus (by decide +kernel), ?_⟩
    have := Models.chi_eq good_torus
    rw [show torusT.length = 14 from rfl] at this
    push_cast at this ⊢; omega
  · have : NeZero (h - 1) := ⟨by omega⟩
    have s := Models.isSurface good_two
    obtain ⟨V, i, j, K, hK, chi, o, -⟩ := cyclic steps_two (h - 1) s (x := 0) (y := 6) (z := 5)
      (Models.adj_iff.mpr (by decide +kernel)) (Models.adj_iff.mpr (by decide +kernel))
      (Models.adj_iff.mpr (by decide +kernel)) (by decide +kernel)
    refine ⟨V, i, j, K, hK, o (oriented good_two (by decide +kernel)), ?_⟩
    have := Models.chi_eq good_two
    rw [show twoT.length = 26 from rfl] at this
    have e : Complexes.chi (cx twoT) = -2 := by push_cast at this; omega
    rw [chi, e]; push_cast [Nat.cast_sub hh.le]; ring

/-- There are complexes that are not orientable with the characteristics of `N_k` for all `k ≥ 1`. -/
theorem exists_nonorientable {k : ℕ} (hk : 1 ≤ k) : ∃ (V : Type) (_ : DecidableEq V) (_ : Fintype V)
    (K : Finset (Finset V)), IsSurface K ∧ ¬ Orientable K ∧ Complexes.chi K = 2 - k := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk
  · refine ⟨Fin 6, instDecidableEqFin 6, Fin.fintype 6, cx projectiveT, Models.isSurface good_projective,
      moebius ![0, 1, 2, 3, 4] (band _ (by decide +kernel)) (by decide +kernel), ?_⟩
    have := Models.chi_eq good_projective
    rw [show projectiveT.length = 10 from rfl] at this
    push_cast at this ⊢; omega
  · refine ⟨Fin 9, instDecidableEqFin 9, Fin.fintype 9, cx kleinT, Models.isSurface good_klein,
      moebius ![0, 1, 2, 3, 4] (band _ (by decide +kernel)) (by decide +kernel), ?_⟩
    have := Models.chi_eq good_klein
    rw [show kleinT.length = 18 from rfl] at this
    push_cast at this ⊢; omega
  · have : NeZero (k - 2) := ⟨by omega⟩
    have s := Models.isSurface good_three
    obtain ⟨V, i, j, K, hK, chi, -, o⟩ := cyclic steps_three (k - 2) s (x := 0) (y := 6) (z := 5)
      (Models.adj_iff.mpr (by decide +kernel)) (Models.adj_iff.mpr (by decide +kernel))
      (Models.adj_iff.mpr (by decide +kernel)) (by decide +kernel)
    refine ⟨V, i, j, K, hK, o ![1, 7, 3, 8, 9] (band _ (by decide +kernel)) (by decide +kernel)
      (by decide +kernel), ?_⟩
    have := Models.chi_eq good_three
    rw [show threeT.length = 22 from rfl] at this
    have e : Complexes.chi (cx threeT) = -1 := by push_cast at this; omega
    rw [chi, e]; push_cast [Nat.cast_sub (show 2 ≤ k by omega)]; ring

end
end Arche.Lessons.SurfaceWords.ModelList
