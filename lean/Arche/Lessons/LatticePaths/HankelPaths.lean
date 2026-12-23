import Arche.Lessons.LatticePaths.SharedB
import Arche.Lessons.TableauxAndPaths.Paths
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Arche.Lessons.LatticePaths.HankelPaths
open Finset SharedB TableauxAndPaths.Paths

/-! ### Step 1: the graph -/

/-- The points `(x, y)` with `0 ≤ x, y ≤ N`. The abscissa `0` of the prose is `M` below. -/
abbrev Point (N : ℕ) := Fin (N+1) × Fin (N+1)

/-- The edges `(x, y) → (x+1, y±1)`. -/
abbrev Edge (N : ℕ) := {e : Point N × Point N // (e.2.1 : ℕ) = e.1.1+1 ∧
  ((e.2.2 : ℕ) = e.1.2+1 ∨ (e.1.2 : ℕ) = e.2.2+1)}

def plane (N : ℕ) : TableauxAndPaths.Paths.Graph (Point N) (Edge N) := ⟨fun e => e.1.1, fun e => e.1.2⟩

variable {N : ℕ}

/-- The directions of the steps. -/
def dirs (es : List (Edge N)) : List Bool := es.map fun e => decide (e.1.1.2 < e.1.2.2)

lemma path_dirs {p q : Point N} {es : List (Edge N)} (h : IsPath (plane N) p q es) :
    (p.1 : ℕ) + es.length = q.1 ∧ Stays p.2 q.2 (dirs es) := by
  induction es generalizing p with
  | nil => obtain rfl : p = q := h; exact ⟨rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨⟨u, v⟩, hx, hy⟩ := e
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := ih h
    simp only [plane] at h1 h2 hx hy ⊢
    refine ⟨by rw [List.length_cons]; omega, ?_⟩
    rcases hy with hy | hy
    · have : u.2 < v.2 := Fin.lt_def.mpr (by omega)
      simp only [dirs, List.map_cons, this, decide_true, Stays]
      rwa [← hy]
    · have : ¬ u.2 < v.2 := fun l => by have := Fin.lt_def.mp l; omega
      simp only [dirs, List.map_cons, this, decide_false, Stays]
      exact ⟨v.2, hy, h2⟩

lemma bounds {p q : Point N} {es : List (Edge N)} (h : IsPath (plane N) p q es) :
    (p.1 : ℕ) + es.length = q.1 ∧ (q.2 : ℕ) ≤ p.2 + es.length ∧ (p.2 : ℕ) ≤ q.2 + es.length ∧
      ((p.2 : ℕ) + q.2 + es.length) % 2 = 0 := by
  obtain ⟨h1, h2⟩ := path_dirs h
  have := stays_height h2
  rw [dirs, List.length_map] at this
  exact ⟨h1, this⟩

lemma acyclic : Acyclic (plane N) := fun v es h => by
  have := (bounds h).1
  exact List.length_eq_zero_iff.mp (by omega)

lemma exists_path {k : ℕ} (x : List Bool) (p q : Point N) (h : Stays p.2 k x)
    (hq : (q.1 : ℕ) = p.1 + x.length) (hk : (q.2 : ℕ) = k) (top : (p.2 : ℕ) + x.length ≤ N) :
    ∃ es, IsPath (plane N) p q es ∧ dirs es = x := by
  induction x generalizing p with
  | nil => exact ⟨[], Prod.ext (Fin.ext hq.symm) (Fin.ext (h.trans hk.symm)), rfl⟩
  | cons s x ih =>
    rw [List.length_cons] at hq top
    have := q.1.2
    cases s
    · obtain ⟨g, e, h⟩ := h
      let v : Point N := (⟨p.1+1, by omega⟩, ⟨g, by omega⟩)
      obtain ⟨es, h1, h2⟩ := ih v h (by simp [v]; omega) (by simp [v]; omega)
      exact ⟨⟨(p, v), rfl, .inr e⟩ :: es, ⟨rfl, h1⟩, by simp [dirs, v, ← h2, Fin.le_def]; omega⟩
    · let v : Point N := (⟨p.1+1, by omega⟩, ⟨p.2+1, by omega⟩)
      obtain ⟨es, h1, h2⟩ := ih v h (by simp [v]; omega) (by simp [v]; omega)
      exact ⟨⟨(p, v), rfl, .inl rfl⟩ :: es, ⟨rfl, h1⟩, by simp [dirs, v, ← h2, ← Fin.val_fin_lt]⟩

lemma path_unique {p q : Point N} {es es' : List (Edge N)} (h : IsPath (plane N) p q es)
    (h' : IsPath (plane N) p q es') (e : dirs es = dirs es') : es = es' := by
  induction es generalizing p es' with
  | nil => exact (List.map_eq_nil_iff.mp e.symm).symm
  | cons a es ih =>
    cases es' with
    | nil => simp [dirs] at e
    | cons a' es' =>
      obtain ⟨s, h⟩ := h
      obtain ⟨s', h'⟩ := h'
      obtain ⟨e₁, e₂⟩ := List.cons.inj e
      obtain ⟨⟨u, v⟩, hx, hy⟩ := a
      obtain ⟨⟨u', v'⟩, hx', hy'⟩ := a'
      obtain rfl : u = p := s
      obtain rfl : u' = u := s'
      simp only [decide_eq_decide, Fin.lt_def] at e₁ hx hy hx' hy'
      obtain rfl : v = v' := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [ih h h' e₂]

/-- The number of paths between two points of the ground. -/
lemma card_paths (p q : Point N) (hp : (p.2 : ℕ) = 0) (hq : (q.2 : ℕ) = 0) {m : ℕ}
    (hm : (p.1 : ℕ) + m = q.1) : #(paths (acyclic (N := N)) p q) = number m 0 0 := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun es => ⟨dirs es.1, ?_, ?_⟩) ⟨?_, ?_⟩
  · have := (bounds ((mem_paths _).mp es.2)).1
    rw [dirs, List.length_map]; omega
  · simpa [hp, hq] using (path_dirs ((mem_paths _).mp es.2)).2
  · exact fun x y e => Subtype.ext (path_unique ((mem_paths _).mp x.2) ((mem_paths _).mp y.2)
      (Subtype.mk.inj e))
  · rintro ⟨x, len, h⟩
    have := q.1.2
    obtain ⟨es, h1, h2⟩ := exists_path x p q (k := 0) (by rwa [hp]) (by omega) hq (by omega)
    exact ⟨⟨es, (mem_paths _).mpr h1⟩, Subtype.ext h2⟩

-- The abscissa which is `0` in the prose.
local notation "M(" e ", " n ")" => 2*n+e

/-- `a_i = (-2i-e, 0)`; the first determinant has `e = 0` and the second one has `e = 1`. -/
def a (e n : ℕ) (i : Fin n) : Point (2 * (M(e, n))) := (⟨(M(e, n)) - (2*i+e), by omega⟩, 0)
/-- `b_j = (2j+e, 0)`. -/
def b (e n : ℕ) (j : Fin n) : Point (2 * (M(e, n))) := (⟨M(e, n) + (2*j+e), by omega⟩, 0)

/-! ### Step 2: only one family -/

/-- Different numbers `h_0, h_1, …` with `h_i ≤ i` are the numbers `0, 1, …`. -/
lemma eq_index {n : ℕ} (h : Fin n → ℕ) (inj : Function.Injective h) (le : ∀ i, h i ≤ i)
    (i : Fin n) : h i = i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_contra ne
    have lt : h i < i := lt_of_le_of_ne (le i) ne
    have := inj (ih ⟨h i, lt.trans i.2⟩ lt)
    exact ne (congrArg Fin.val this)

variable {e n : ℕ}

/-- The path at the abscissa `0`. -/
lemma middle {i j : Fin n} {es : List (Edge (2 * (M(e, n))))}
    (h : IsPath (plane _) (a e n i) (b e n j) es) :
    ∃ x y v, es = x ++ y ∧ IsPath (plane _) (a e n i) v x ∧ IsPath (plane _) v (b e n j) y ∧
      (v.1 : ℕ) = M(e, n) ∧ x.length = 2*i+e ∧ y.length = 2*j+e := by
  have len := (bounds h).1
  simp only [a, b] at len
  rw [← List.take_append_drop (2*i+e) es] at h
  obtain ⟨v, h1, h2⟩ := isPath_append.mp h
  have l : (es.take (2*i+e)).length = 2*i+e := by rw [List.length_take]; omega
  have := (bounds h1).1
  rw [l] at this
  simp only [a] at this
  exact ⟨_, _, v, (List.take_append_drop _ _).symm, h1, h2, by omega, l,
    by rw [List.length_drop]; omega⟩

/-- A path from `a_i` to `b_i` with the height `2i+e` at the abscissa `0` goes up only, and then
down only. So there is one such path. -/
lemma dirs_mountain {i : Fin n} {x y : List (Edge (2 * (M(e, n))))} {v : Point (2 * (M(e, n)))}
    (hx : IsPath (plane _) (a e n i) v x) (hy : IsPath (plane _) v (b e n i) y)
    (hv : (v.2 : ℕ) = 2*i+e) (lx : x.length = 2*i+e) (ly : y.length = 2*i+e) :
    dirs (x ++ y) = List.replicate (2*i+e) true ++ back (List.replicate (2*i+e) true) := by
  have h1 := (path_dirs hx).2
  have h2 := stays_back (path_dirs hy).2
  simp only [a, b, hv, Fin.val_zero] at h1 h2
  rw [← Nat.zero_add (2*(i:ℕ)+e), stays_up (by simp [dirs, lx])] at h1
  rw [← Nat.zero_add (2*(i:ℕ)+e), stays_up (by simp [dirs, back, ly])] at h2
  rw [dirs, List.map_append, ← dirs, ← dirs, h1, ← back_back (dirs y), h2]

/-- The points of this path. -/
lemma verts_mountain {i : Fin n} {x y : List (Edge (2 * (M(e, n))))} {v : Point (2 * (M(e, n)))}
    (hx : IsPath (plane _) (a e n i) v x) (hy : IsPath (plane _) v (b e n i) y)
    (hv : (v.2 : ℕ) = 2*i+e) (hv' : (v.1 : ℕ) = M(e, n))
    {u : Point (2 * (M(e, n)))} (hu : u ∈ verts (plane _) (a e n i) (x ++ y)) :
    (u.2 : ℤ) = 2*i+e - |(u.1 : ℤ) - (M(e, n) : ℕ)| := by
  rcases (mem_verts_append hx).mp hu with hu | hu
  · obtain ⟨x₁, x₂, -, h1, h2⟩ := cut hx hu
    have h1 := bounds h1
    have h2 := bounds h2
    simp only [a, Fin.val_zero] at h1
    rw [abs_of_nonpos (by omega)]
    omega
  · obtain ⟨x₁, x₂, -, h1, h2⟩ := cut hy hu
    have h1 := bounds h1
    have h2 := bounds h2
    simp only [b, Fin.val_zero] at h2
    rw [abs_of_nonneg (by omega)]
    omega

/-- In a family of disjoint paths the path `p_i` has the height `2i+e` at the abscissa `0`, and
the permutation is the identity. -/
lemma family (he : e ≤ 1) {σ : Equiv.Perm (Fin n)} {p : Fin n → List (Edge (2 * (M(e, n))))}
    (hp : ∀ i, IsPath (plane _) (a e n i) (b e n (σ i)) (p i))
    (ap : Apart (plane _) (a e n) p) :
    σ = 1 ∧ ∀ i, dirs (p i) =
      List.replicate (2*i+e) true ++ back (List.replicate (2*i+e) true) := by
  choose x y v split hx hy hv lx ly using fun i => middle (hp i)
  have on : ∀ i, v i ∈ verts (plane _) (a e n i) (p i) := fun i => by
    rw [split, mem_verts_append (hx i)]; exact .inl (end_mem (hx i))
  -- the numbers `h_i`
  have ex : ∀ i, ∃ h : ℕ, ((v i).2 : ℕ) = 2*h+e ∧ h ≤ i ∧ h ≤ σ i := fun i => by
    have h1 := bounds (hx i)
    have h2 := bounds (hy i)
    simp only [a, b, Fin.val_zero, lx, ly] at h1 h2
    exact ⟨((v i).2 - e)/2, by omega, by omega, by omega⟩
  choose h hh hi hσ using ex
  have inj : Function.Injective h := fun i j eq => by
    by_contra ne
    refine ap i j ne (on i) ?_
    have : v i = v j := Prod.ext (Fin.ext ((hv i).trans (hv j).symm))
      (Fin.ext (by rw [hh, hh, eq]))
    rw [this]; exact on j
  have hi := eq_index h inj hi
  have id : σ = 1 := by
    have := eq_index (fun i => (σ⁻¹ i : ℕ)) (fun i j eq => σ⁻¹.injective (Fin.ext eq)) fun i => by
      have := hσ (σ⁻¹ i)
      rw [hi] at this
      simpa using this
    rw [← inv_eq_one]
    ext i
    simpa using this i
  subst id
  refine ⟨rfl, fun i => ?_⟩
  rw [split]
  exact dirs_mountain (hx i) (hy i) (by rw [hh, hi]) (lx i) (ly i)

/-- The mountains exist and are disjoint. -/
lemma mountains (e n : ℕ) : ∃ p : Fin n → List (Edge (2 * (M(e, n)))),
    (∀ i, IsPath (plane _) (a e n i) (b e n i) (p i)) ∧ Apart (plane _) (a e n) p := by
  have ex : ∀ i : Fin n, ∃ x y v, IsPath (plane _) (a e n i) v x ∧
      IsPath (plane _) v (b e n i) y ∧ (v.2 : ℕ) = 2*i+e ∧ (v.1 : ℕ) = M(e, n) := fun i => by
    let v : Point (2 * (M(e, n))) := (⟨M(e, n), by omega⟩, ⟨2*i+e, by omega⟩)
    have up : Stays 0 (2*i+e) (List.replicate (2*i+e) true) := by
      simpa using (stays_up (h := 0) (List.length_replicate (n := 2*i+e) (a := true))).mpr rfl
    obtain ⟨x, hx, -⟩ := exists_path (List.replicate (2*i+e) true) (a e n i) v up
      (by simp [a, v]) rfl (by simp [a]; omega)
    obtain ⟨y, hy, -⟩ := exists_path (back (List.replicate (2*i+e) true)) v (b e n i)
      (stays_back up) (by simp [b, v, back]) rfl (by simp [v, back]; omega)
    exact ⟨x, y, v, hx, hy, rfl, rfl⟩
  choose x y v hx hy h2 h1 using ex
  refine ⟨fun i => x i ++ y i, fun i => isPath_append.mpr ⟨_, hx i, hy i⟩, ?_⟩
  intro i j ne u hu hu'
  have := verts_mountain (hx i) (hy i) (h2 i) (h1 i) hu
  have := verts_mountain (hx j) (hy j) (h2 j) (h1 j) hu'
  exact ne (Fin.ext (by omega))

/-- The signed sum of comb.tableaux.paths has one term, which is `1`. -/
lemma determinant (he : e ≤ 1) (n : ℕ) :
    (Matrix.of fun i j : Fin n => cat (i+j+e)).det = 1 := by
  classical
  have lgv := det_eq_sum_apart (R := ℚ) (fun _ => 1) (a e n) (b e n) (acyclic (N := 2 * M(e, n)))
  have entries : (Matrix.of fun i j : Fin n => cat (i+j+e)) = Matrix.of fun i j =>
      ∑ p ∈ paths (acyclic (N := 2 * M(e, n))) (a e n i) (b e n j), weight (fun _ => (1 : ℚ)) p := by
    ext i j
    simp only [Matrix.of_apply, weight, List.map_const', List.prod_replicate, one_pow, sum_const,
      nsmul_eq_mul, mul_one]
    rw [card_paths _ _ rfl rfl (m := 2*(i+j+e)) (by simp [a, b]; omega), number_catalan]
  obtain ⟨p, hp, ap⟩ := mountains e n
  rw [entries, lgv, sum_eq_single 1]
  · rw [sum_eq_single p]
    · simp [weight]
    · intro q hq ne
      obtain ⟨hq, aq⟩ := mem_filter.mp hq
      have hq := fun i => (mem_paths _).mp (Fintype.mem_piFinset.mp hq i)
      refine (ne (funext fun i => path_unique (hq i) (hp i) ?_)).elim
      rw [(family he hq aq).2, (family (σ := 1) he hp ap).2]
    · intro h
      exact (h (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (mem_paths _).mpr (hp i),
        ap⟩)).elim
  · intro σ _ ne
    rw [sum_eq_zero, mul_zero]
    intro q hq
    obtain ⟨hq, aq⟩ := mem_filter.mp hq
    exact (ne (family he (fun i => (mem_paths _).mp (Fintype.mem_piFinset.mp hq i)) aq).1).elim
  · simp

/-- comb.paths.hankel.proof-by-disjoint-paths. Both determinants, with
`C_n = binom(2n, n)/(n+1)`. -/
theorem hankel (n : ℕ) (_ : 1 ≤ n) :
    (Matrix.of fun i j : Fin n =>
      ((2*((i : ℕ)+j)).choose (i+j) / ((i+j : ℕ)+1) : ℚ)).det = 1 ∧
    (Matrix.of fun i j : Fin n =>
      ((2*((i : ℕ)+j+1)).choose (i+j+1) / ((i+j+1 : ℕ)+1) : ℚ)).det = 1 :=
  ⟨determinant (e := 0) (by omega) n, determinant (e := 1) le_rfl n⟩

end Arche.Lessons.LatticePaths.HankelPaths
