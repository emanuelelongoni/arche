import Arche.Lessons.SurfaceWords.Complexes

/-! top.surfaces.words.proof, Step 2, the combinatorial part: the triangles of `K` are attached one by one.

`Plan K T U ω` describes a stage: `T` are the triangles that are used, `U` are the sides of the polygon, each
with its start and end, and `ω a b c` says that `a → b → c` is the direction in which the border of the
polygon passes the triangle. For each edge either all its copies are still sides of the polygon (`Open`) or
it was used for attaching (`Closed`). `start`, `attach` and `exists_next` are the steps. `ω` is recorded for
top.surfaces.coverings, where a complex is orientable if its triangles can be oriented coherently. -/

open Finset
open Arche.Lessons.SurfaceWords.Complexes
namespace Arche.Lessons.SurfaceWords.Plans

variable {V : Type*} [DecidableEq V] {K T : Finset (Finset V)}

instance (a b c : V) : Decidable (Tri K a b c) := by unfold Tri; infer_instance

lemma Tri.rot {a b c : V} (h : Tri K a b c) : Tri K b c a := h.swap.flip

/-- `ω` orients the triangles of `T`. -/
def Orients (T : Finset (Finset V)) (ω : V → V → V → Bool) : Prop :=
  ∀ a b c, Tri T a b c → ω b c a = ω a b c ∧ ω b a c = !ω a b c

/-- Neighbours induce opposite orientations on their common edge `ab`. -/
def Coherent (K : Finset (Finset V)) (ω : V → V → V → Bool) : Prop :=
  ∀ a b x y, x ≠ y → Tri K a b x → Tri K a b y → ω a b x = !ω a b y

/-- The triangles can be oriented such that neighbours induce opposite orientations on their common edge. -/
def Orientable (K : Finset (Finset V)) : Prop := ∃ ω, Orients K ω ∧ Coherent K ω

variable [Fintype V]

/-- The number of triangles of `T` that pass the edge from `a` to `b`. -/
def deg (T : Finset (Finset V)) (ω : V → V → V → Bool) (a b : V) : ℕ :=
  (univ.filter fun x => Tri T a b x ∧ ω a b x = true).card

/-- All triangles at the edge `ab` are used, and the edge is inside the polygon. -/
def Closed (K T : Finset (Finset V)) (U : List (V × V)) (ω : V → V → V → Bool) (a b : V) : Prop :=
  U.count (a, b) = 0 ∧ U.count (b, a) = 0 ∧
    ∀ x y, x ≠ y → Tri K a b x → Tri K a b y → Tri T a b x ∧ Tri T a b y ∧ ω a b x = !ω a b y

/-- A stage of the construction. -/
structure Plan (K T : Finset (Finset V)) (U : List (V × V)) (ω : V → V → V → Bool) : Prop where
  sub : T ⊆ triangles K
  len : U.length = T.card + 2
  adj : ∀ s ∈ U, (graph K).Adj s.1 s.2
  ori : Orients T ω
  edge : ∀ a b, (graph K).Adj a b → U.count (a, b) = deg T ω a b ∨ Closed K T U ω a b
  uniq : ∀ ω', Orients K ω' → Coherent K ω' →
    (∀ a b c, Tri T a b c → ω' a b c = ω a b c) ∨ ∀ a b c, Tri T a b c → ω' a b c = !ω a b c

/-! ### Triangles -/

omit [Fintype V] in
lemma tri_mem {a b c : V} (h : Tri K a b c) : {a, b, c} ∈ triangles K :=
  mem_filter.mpr ⟨h.2.2.2, card_eq_three.mpr ⟨a, b, c, h.1, h.2.1, h.2.2.1, rfl⟩⟩

omit [Fintype V] in
lemma tri_sub (h : T ⊆ triangles K) {a b c : V} (t : Tri T a b c) : Tri K a b c :=
  ⟨t.1, t.2.1, t.2.2.1, (mem_filter.mp (h t.2.2.2)).1⟩

omit [Fintype V] in
lemma exists_tri {σ : Finset V} (h : σ ∈ triangles K) : ∃ a b c, σ = {a, b, c} ∧ Tri K a b c := by
  obtain ⟨hK, h3⟩ := mem_filter.mp h
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := card_eq_three.mp h3
  exact ⟨a, b, c, rfl, ab, ac, bc, hK⟩

omit [Fintype V] in
/-- The orders of three vertices. -/
lemma orders {a b c u v w : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (e : ({a, b, c} : Finset V) = {u, v, w}) :
    (a = u ∧ b = v ∧ c = w) ∨ (a = v ∧ b = w ∧ c = u) ∨ (a = w ∧ b = u ∧ c = v) ∨
    (a = v ∧ b = u ∧ c = w) ∨ (a = u ∧ b = w ∧ c = v) ∨ (a = w ∧ b = v ∧ c = u) := by
  have h1 : a ∈ ({u, v, w} : Finset V) := e ▸ by simp
  have h2 : b ∈ ({u, v, w} : Finset V) := e ▸ by simp
  have h3 : c ∈ ({u, v, w} : Finset V) := e ▸ by simp
  simp only [mem_insert, mem_singleton] at h1 h2 h3
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;>
    simp_all

/-- The orientation `u → v → w` of a triangle. -/
def pos (u v w a b c : V) : Bool :=
  decide ((a = u ∧ b = v ∧ c = w) ∨ (a = v ∧ b = w ∧ c = u) ∨ (a = w ∧ b = u ∧ c = v))

omit [Fintype V] in
lemma pos_ori {u v w : V} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) {a b c : V} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (e : ({a, b, c} : Finset V) = {u, v, w}) :
    pos u v w b c a = pos u v w a b c ∧ pos u v w b a c = !pos u v w a b c := by
  rcases orders ab ac bc e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp [pos, uv, uw, vw, uv.symm, uw.symm, vw.symm]

omit [Fintype V] in
/-- An orientation of one triangle is this one or the opposite one. -/
lemma pos_unique {ω : V → V → V → Bool} (o : Orients K ω) {u v w : V} (t : Tri K u v w) {a b c : V} (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (e : ({a, b, c} : Finset V) = {u, v, w}) :
    ω a b c = (if ω u v w then pos u v w a b c else !pos u v w a b c) := by
  have h1 := o _ _ _ t
  have h2 := o _ _ _ (Tri.rot t)
  have h3 := o _ _ _ (Tri.rot (Tri.rot t))
  obtain ⟨uv, uw, vw, -⟩ := t
  rcases orders ab ac bc e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  cases h : ω a b c <;> simp_all [pos, uv.symm, uw.symm, vw.symm]

/-- The directions in which one triangle passes its edges. -/
lemma deg_pos {u v w : V} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (a b : V) :
    (univ.filter fun x => Tri {{u, v, w}} a b x ∧ pos u v w a b x = true).card =
      [(u, v), (v, w), (w, u)].count (a, b) := by
  have key (x : V) : (Tri {{u, v, w}} a b x ∧ pos u v w a b x = true) ↔
      (a = u ∧ b = v ∧ x = w) ∨ (a = v ∧ b = w ∧ x = u) ∨ (a = w ∧ b = u ∧ x = v) := by
    unfold pos
    rw [decide_eq_true_iff, and_iff_right_iff_imp]
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨uv, uw, vw, by simp⟩
    · exact Tri.rot ⟨uv, uw, vw, by simp⟩
    · exact Tri.rot (Tri.rot ⟨uv, uw, vw, by simp⟩)
  simp only [key, List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq]
  by_cases h1 : a = u ∧ b = v
  · obtain ⟨rfl, rfl⟩ := h1
    simp [uv, uw, vw, uv.symm, uw.symm, vw.symm, filter_eq']
  · by_cases h2 : a = v ∧ b = w
    · obtain ⟨rfl, rfl⟩ := h2
      simp [uv, uw, vw, uv.symm, uw.symm, vw.symm, filter_eq']
    · by_cases h3 : a = w ∧ b = u
      · obtain ⟨rfl, rfl⟩ := h3
        simp [uv, uw, vw, uv.symm, uw.symm, vw.symm, filter_eq']
      · have e : (univ.filter fun x => (a = u ∧ b = v ∧ x = w) ∨ (a = v ∧ b = w ∧ x = u) ∨
            (a = w ∧ b = u ∧ x = v)) = ∅ := by
          refine filter_eq_empty_iff.mpr fun x _ => ?_
          tauto
        rw [e, card_empty]
        have h1' : ¬ (u = a ∧ v = b) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
        have h2' : ¬ (v = a ∧ w = b) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
        have h3' : ¬ (w = a ∧ u = b) := fun h => h3 ⟨h.1.symm, h.2.symm⟩
        simp [h1', h2', h3']

/-- The first triangle. -/
theorem start (s : IsSurface K) {u v w : V} (t : Tri K u v w) :
    Plan K {{u, v, w}} [(u, v), (v, w), (w, u)] (pos u v w) := by
  obtain ⟨uv, uw, vw, hK⟩ := t
  have t : Tri K u v w := ⟨uv, uw, vw, hK⟩
  refine ⟨singleton_subset_iff.mpr (tri_mem t), rfl, ?_, ?_, fun a b _ => Or.inl (deg_pos uv uw vw a b).symm, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    exacts [t.adj s, (Tri.rot t).adj s, (Tri.rot (Tri.rot t)).adj s]
  · intro a b c h
    exact pos_ori uv uw vw h.1 h.2.1 h.2.2.1 (mem_singleton.mp h.2.2.2)
  · intro ω o _
    cases h : ω u v w
    · refine Or.inr fun a b c k => ?_
      rw [pos_unique o t k.1 k.2.1 k.2.2.1 (mem_singleton.mp k.2.2.2), h]; rfl
    · refine Or.inl fun a b c k => ?_
      rw [pos_unique o t k.1 k.2.1 k.2.2.1 (mem_singleton.mp k.2.2.2), h]; rfl

/-! ### The next triangle -/

/-- The numbers of triangles of `T` at an edge. -/
lemma deg_add {ω : V → V → V → Bool} (o : Orients T ω) (a b : V) :
    deg T ω a b + deg T ω b a = (univ.filter fun x => Tri T a b x).card := by
  rw [← card_filter_add_card_filter_not (s := univ.filter fun x => Tri T a b x) (fun x => ω a b x = true),
    filter_filter, filter_filter]
  congr 1
  unfold deg
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, k⟩
    refine ⟨h.swap, ?_⟩
    have := (o _ _ _ h).2
    rw [this, k]; simp
  · rintro ⟨h, k⟩
    refine ⟨h.swap, ?_⟩
    rw [(o _ _ _ h).2]; simpa using k

/-- If one triangle at the edge `ab` is used and one is not, the edge is a side of the polygon. -/
lemma side_of {U : List (V × V)} {ω : V → V → V → Bool} (s : IsSurface K) (P : Plan K T U ω) {a b x y : V}
    (hx : Tri T a b x) (hy : Tri K a b y) (ny : ¬ Tri T a b y) : (a, b) ∈ U ∨ (b, a) ∈ U := by
  have ne : x ≠ y := fun e => ny (e ▸ hx)
  have ad := hy.adj s
  have pos : 0 < deg T ω a b + deg T ω b a := by
    rw [deg_add P.ori, card_pos]; exact ⟨x, by simp [hx]⟩
  have no {a b x y : V} (ne : x ≠ y) (hx : Tri K a b x) (hy : Tri K a b y) (ny : ¬ Tri T a b y) :
      ¬ Closed K T U ω a b := fun c => ny (c.2.2 x y ne hx hy).2.1
  have hx' := tri_sub P.sub hx
  have h1 := (P.edge a b ad).resolve_right (no ne hx' hy ny)
  have h2 := (P.edge b a ad.symm).resolve_right (no ne hx'.swap hy.swap fun h => ny h.swap)
  rcases Nat.eq_zero_or_pos (deg T ω a b) with h | h
  · exact Or.inr (List.count_pos_iff.mp (by omega))
  · exact Or.inl (List.count_pos_iff.mp (by omega))

/-- As long as triangles are missing, a missing one has a common edge with the polygon. -/
theorem exists_next {U : List (V × V)} {ω : V → V → V → Bool} (s : IsSurface K) (P : Plan K T U ω)
    (hT : T.Nonempty) (ne : T ≠ triangles K) : ∃ p q x, (p, q) ∈ U ∧ Tri K p q x ∧ {p, q, x} ∉ T := by
  by_contra no
  push Not at no
  -- if one triangle at an edge is used, then all are used
  have sat {a b x y : V} (hx : Tri T a b x) (hy : Tri K a b y) : Tri T a b y := by
    by_contra ny
    rcases side_of s P hx hy ny with h | h
    · exact ny ⟨hy.1, hy.2.1, hy.2.2.1, no _ _ _ h hy⟩
    · exact ny (Tri.swap ⟨hy.1.symm, hy.2.2.1, hy.2.1, no _ _ _ h hy.swap⟩)
  -- the same at a vertex
  have atv {v a b x y : V} (hx : Tri T v a x) (hy : Tri K v b y) : Tri T v b y := by
    have : ∀ y, Tri K v b y → Tri T v b y :=
      link_induction s v (fun w => ∀ y, Tri K v w y → Tri T v w y)
        (fun w x t h y hy => sat (h x t).flip hy) ((tri_sub P.sub hx).adj s) (hy.adj s) (fun y hy => sat hx hy)
    exact this y hy
  obtain ⟨σ, hσ⟩ := hT
  obtain ⟨u, a, x, rfl, t0⟩ := exists_tri (P.sub hσ)
  -- and at all vertices
  have all (v : V) : ∀ b y, Tri K v b y → Tri T v b y := by
    obtain ⟨p⟩ := s.conn.preconnected u v
    have base : ∀ b y, Tri K u b y → Tri T u b y := fun b y h => atv ⟨t0.1, t0.2.1, t0.2.2.1, hσ⟩ h
    clear t0 hσ
    induction p with
    | nil => exact base
    | cons e p ih =>
      refine ih fun b y h => ?_
      obtain ⟨c, d, -, hc⟩ := two_triangles s e
      exact atv (base _ _ ((hc c).mpr (Or.inl rfl))).swap h
  apply ne
  refine subset_antisymm P.sub fun τ hτ => ?_
  obtain ⟨a, b, c, rfl, t⟩ := exists_tri hτ
  exact (all a b c t).2.2.2

end Arche.Lessons.SurfaceWords.Plans
