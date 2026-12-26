import Arche.Lessons.Next.N12Walks.FewerStreets

/-!
# The numbers of the edges between two distances

`c G a n` is the number of the edges between the distances `n - 1` and `n` from `a`. It is counted
from the farther ends. `dist_of` recognises the distance in a given graph. `Lattice.count` does the
counting in the plane, for the square grid and for the grid of triangles at once.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Layers
open Set GraphWalk FewerStreets

variable {V : Type*} {G : SimpleGraph V}

/-- The edges that connect a vertex at the distance `n - 1` from `a` with one at the distance `n`. -/
def layer (G : SimpleGraph V) (a : V) (n : ℕ) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ ∃ x y, e = s(x, y) ∧ G.dist a x + 1 = n ∧ G.dist a y = n}

/-- The number of these edges. -/
def c (G : SimpleGraph V) (a : V) (n : ℕ) : ℕ := (layer G a n).ncard

variable [LF G]

lemma sphere_finite (conn : G.Connected) (a : V) (n : ℕ) : {x | G.dist a x = n}.Finite :=
  (near_finite conn a (n + 1)).subset fun x hx => by
    have : G.dist a x = n := hx
    simp [far, this]

/-- Each edge is counted at its farther end. -/
lemma layer_eq (a : V) (n : ℕ) (S : Finset V) (hS : ∀ y, y ∈ S ↔ G.dist a y = n) :
    (layer G a n).Finite ∧
    c G a n = ∑ y ∈ S, ((nb G y).filter fun x => G.dist a x + 1 = n).card := by
  classical
  let T := S.sigma fun y => (nb G y).filter fun x => G.dist a x + 1 = n
  have e : layer G a n = (T.image fun p => s(p.2, p.1) : Finset (Sym2 V)) := by
    ext e
    simp only [layer, mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe, T,
      Finset.mem_sigma, Finset.mem_filter, mem_nb, hS]
    constructor
    · rintro ⟨he, x, y, rfl, hx, hy⟩
      exact ⟨⟨y, x⟩, ⟨hy, SimpleGraph.Adj.symm he, hx⟩, rfl⟩
    · rintro ⟨⟨y, x⟩, ⟨hy, adj, hx⟩, rfl⟩
      exact ⟨adj.symm, x, y, rfl, hx, hy⟩
  refine ⟨e ▸ Finset.finite_toSet _, ?_⟩
  rw [c, e, ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_sigma]
  rintro ⟨y, x⟩ h ⟨y', x'⟩ h' eq
  simp only [T, Finset.coe_sigma, mem_sigma_iff, Finset.mem_coe, Finset.mem_filter, hS] at h h'
  rcases Sym2.eq_iff.1 eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2; rw [h1, h2]
  · simp only at h1 h2
    have := h.2.2; have := h'.1; rw [h1] at *; omega

lemma layer_finite (conn : G.Connected) (a : V) (n : ℕ) : (layer G a n).Finite :=
  (layer_eq a n (sphere_finite conn a n).toFinset (by simp)).1

/-- In an infinite connected graph every distance occurs, and so there are edges on the way. -/
lemma c_pos [Infinite V] (conn : G.Connected) (a : V) (n : ℕ) : 0 < c G a (n + 1) := by
  obtain ⟨z, hz⟩ : ∃ z, z ∈ far G a (n + 1) := by
    by_contra! h
    have : (far G a (n + 1))ᶜ = univ := eq_univ_of_forall h
    exact Set.infinite_univ (this ▸ near_finite conn a (n + 1))
  have down : ∀ k (z : V), G.dist a z = n + 1 + k → ∃ y, G.dist a y = n + 1 := by
    intro k
    induction k with
    | zero => exact fun z hz => ⟨z, hz⟩
    | succ k ih =>
      intro z hz
      obtain ⟨y, _, hy⟩ := closer conn (a := a) (x := z) (by rintro rfl; simp at hz)
      exact ih y (by omega)
  obtain ⟨y, hy⟩ := down (G.dist a z - (n + 1)) z (by have : n + 1 ≤ G.dist a z := hz; omega)
  obtain ⟨x, adj, hx⟩ := closer conn (a := a) (x := y) (by rintro rfl; simp at hy)
  exact (ncard_pos (layer_finite conn a (n + 1))).2 ⟨s(x, y), adj.symm, x, y, rfl, by omega, hy⟩

omit [LF G] in
/-- A function `φ` that is `0` at `a`, changes by at most `1` along an edge, and is smaller by `1` at
some neighbour of each other vertex, is the distance from `a`. -/
lemma dist_of {a : V} (φ : V → ℕ) (zero : φ a = 0) (step : ∀ x y, G.Adj x y → φ y ≤ φ x + 1)
    (near : ∀ x, x ≠ a → ∃ y, G.Adj x y ∧ φ y + 1 = φ x) :
    G.Connected ∧ ∀ x, G.dist a x = φ x := by
  have path : ∀ n x, φ x = n → ∃ p : G.Walk x a, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      by_cases h : x = a
      · subst h; exact ⟨.nil, rfl⟩
      · obtain ⟨y, _, hy⟩ := near x h; omega
    | succ n ih =>
      intro x hx
      obtain ⟨y, adj, hy⟩ := near x (by rintro rfl; omega)
      obtain ⟨p, hp⟩ := ih y (by omega)
      exact ⟨.cons adj p, by simp [hp]⟩
  have low : ∀ {x y : V} (p : G.Walk x y), φ x ≤ φ y + p.length := by
    intro x y p
    induction p with
    | nil => simp
    | cons h p ih =>
      have := step _ _ h.symm
      rw [SimpleGraph.Walk.length_cons]; omega
  have reach (x : V) : G.Reachable x a := let ⟨p, _⟩ := path _ x rfl; ⟨p⟩
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun x y => (reach x).trans (reach y).symm, ⟨a⟩⟩,
    fun x => ?_⟩
  rw [SimpleGraph.dist_comm]
  obtain ⟨p, hp⟩ := path _ x rfl
  obtain ⟨q, hq⟩ := (reach x).exists_walk_length_eq_dist
  refine le_antisymm (hp ▸ SimpleGraph.dist_le p) ?_
  have := low q
  omega

/-! ## Graphs on the points of the plane with whole coordinates -/

/-- The graph on `ℤ²` in which `p` is connected with the points `p + d`, for `d` in `D`. -/
def lattice (D : Finset (ℤ × ℤ)) (sym : ∀ d ∈ D, -d ∈ D) (irr : (0 : ℤ × ℤ) ∉ D) :
    SimpleGraph (ℤ × ℤ) where
  Adj p q := q - p ∈ D
  symm := ⟨fun p q h => by simpa using sym _ h⟩
  loopless := ⟨fun p h => irr (by simpa using h)⟩

namespace Lattice
variable {D : Finset (ℤ × ℤ)} {sym : ∀ d ∈ D, -d ∈ D} {irr : (0 : ℤ × ℤ) ∉ D}

instance : LF (lattice D sym irr) := ⟨fun p => by
  refine (D.image (p + ·)).finite_toSet.subset fun q hq => ?_
  have : q - p ∈ D := hq
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨q - p, this, by abel⟩)⟩

lemma nb_eq (p : ℤ × ℤ) : nb (lattice D sym irr) p = D.image (p + ·) := by
  ext q
  rw [mem_nb, Finset.mem_image]
  exact ⟨fun h => ⟨q - p, h, by simp⟩, by rintro ⟨d, hd, rfl⟩; simpa [lattice] using hd⟩

/-- `φ` is the distance from `0`. The points at the distance `n ≥ 1` lie on `k` sides with `n`
points each, `pt n s i` for `i < n`. The corner `i = 0` of a side has one neighbour at the distance
`n - 1`, and each other point has two. So there are `k (2 n - 1)` edges between these distances. -/
lemma count (φ : ℤ × ℤ → ℕ) (k : ℕ) (pt : ℕ → Fin k → ℕ → ℤ × ℤ) (zero : φ 0 = 0)
    (step : ∀ v, ∀ d ∈ D, φ (v + d) ≤ φ v + 1)
    (near : ∀ v, v ≠ 0 → ∃ d ∈ D, φ (v + d) + 1 = φ v)
    (on : ∀ n s i, i < n → φ (pt n s i) = n)
    (all : ∀ v, 0 < φ v → ∃ s, ∃ i < φ v, pt (φ v) s i = v)
    (inj : ∀ n s i s' i', i < n → i' < n → pt n s i = pt n s' i' → s = s' ∧ i = i')
    (two : ∀ n s i, i < n →
      ∑ d ∈ D, (if φ (pt n s i + d) + 1 = n then 1 else 0) = if i = 0 then 1 else 2)
    (a : ℤ × ℤ) :
    (lattice D sym irr).Connected ∧ (∀ x, (lattice D sym irr).dist a x = φ (x - a)) ∧
      ∀ n, 1 ≤ n → c (lattice D sym irr) a n = k * (2 * n - 1) := by
  classical
  obtain ⟨conn, dist⟩ := dist_of (G := lattice D sym irr) (a := a) (fun x => φ (x - a))
    (by simpa using zero)
    (fun x y h => by
      have := step (x - a) (y - x) h
      rwa [show x - a + (y - x) = y - a by abel] at this)
    (fun x hx => by
      obtain ⟨d, hd, h⟩ := near (x - a) (sub_ne_zero.2 hx)
      refine ⟨x + d, by simpa [lattice] using hd, ?_⟩
      rwa [show x + d - a = x - a + d by abel])
  refine ⟨conn, dist, fun n hn => ?_⟩
  let S : Finset (ℤ × ℤ) :=
    ((Finset.univ : Finset (Fin k)) ×ˢ Finset.range n).image fun p => a + pt n p.1 p.2
  have hS : ∀ y, y ∈ S ↔ (lattice D sym irr).dist a y = n := by
    intro y
    simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Prod.exists, dist]
    constructor
    · rintro ⟨s, i, hi, rfl⟩
      rw [add_sub_cancel_left]; exact on n s i hi
    · rintro rfl
      obtain ⟨s, i, hi, h⟩ := all (y - a) hn
      exact ⟨s, i, hi, by rw [h]; abel⟩
  rw [(layer_eq a n S hS).2, Finset.sum_image, Finset.sum_product]
  · have side (s : Fin k) : ∑ i ∈ Finset.range n, ((nb (lattice D sym irr) (a + pt n s i)).filter
        fun x => (lattice D sym irr).dist a x + 1 = n).card = 2 * n - 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Finset.sum_congr rfl (g := fun i => if i = 0 then 1 else 2), Finset.sum_range_succ']
      · simp; omega
      · intro i hi
        rw [← two (m + 1) s i (Finset.mem_range.1 hi), Finset.card_filter, nb_eq,
          Finset.sum_image fun d _ d' _ h => add_left_cancel h]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [dist, show a + pt (m + 1) s i + d - a = pt (m + 1) s i + d by abel]
    simp only [side, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rintro ⟨s, i⟩ h ⟨s', i'⟩ h' e
    simp only [Finset.coe_product, mem_prod, Finset.mem_coe, Finset.mem_range] at h h'
    obtain ⟨rfl, rfl⟩ := inj n s i s' i' h.2 h'.2 (add_left_cancel e)
    rfl

end Lattice

end Arche.Lessons.Next.N12Walks.Layers
