import Arche.Lessons.GeoCauchy.Shared

/-! Two closed polyhedral surfaces with the same faces: a roof on a cube, turned outwards and
inwards. -/

open scoped RealInnerProductSpace
namespace Arche.Lessons.GeoCauchy.Roof
open Shared

/-! ### Closed polyhedral surfaces

A surface is given by the positions of its vertices and by the list of its faces. A face is the list
of its corners in their cyclic order. -/

/-- `a` and `b` are neighbours in the cyclic list `f`. -/
def Side {V : Type*} (f : List V) (a b : V) : Prop :=
  (a, b) ∈ f.zip (f.rotate 1) ∨ (b, a) ∈ f.zip (f.rotate 1)

instance {V : Type*} [DecidableEq V] (f : List V) (a b : V) : Decidable (Side f a b) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The plane region of a face. -/
def region {V : Type*} (pos : V → E) (f : List V) : Set E := convexHull ℝ (pos '' {v | v ∈ f})

/-- A closed surface without self-intersections that is composed of finitely many plane convex
polygons. -/
structure IsSurface {V : Type*} (pos : V → E) (F : List (List V)) : Prop where
  inj : Function.Injective pos
  /-- The corners of a face lie in a plane. -/
  plane : ∀ f ∈ F, 3 ≤ f.length ∧ f.Nodup ∧ ∃ u : E, u ≠ 0 ∧ ∃ c : ℝ, ∀ v ∈ f, ⟪u, pos v⟫ = c
  /-- They are the corners of a convex polygon, in the given cyclic order. -/
  convex : ∀ f ∈ F, ∀ a b, Side f a b → ∃ (u : E) (c : ℝ), ⟪u, pos a⟫ = c ∧ ⟪u, pos b⟫ = c ∧
    ∀ v ∈ f, v ≠ a → v ≠ b → c < ⟪u, pos v⟫
  /-- Two faces meet exactly in the hull of their common corners. -/
  disjoint : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
    region pos f ∩ region pos g = convexHull ℝ (pos '' {v | v ∈ f ∧ v ∈ g})
  /-- Each side of a face belongs to exactly one other face. -/
  closed : ∀ f ∈ F, ∀ a b, Side f a b → ∃! g, g ∈ F ∧ g ≠ f ∧ Side g a b
  /-- The faces at a vertex form one cycle, in which neighbours have a common side. -/
  link : ∀ v, ∃ l : List (List V), l ≠ [] ∧ l.Nodup ∧ (∀ f, f ∈ l ↔ f ∈ F ∧ v ∈ f) ∧
    ∀ p ∈ l.zip (l.rotate 1), ∃ w, Side p.1 v w ∧ Side p.2 v w
  /-- The surface is connected. -/
  connected : ∀ v w, Relation.ReflTransGen (fun a b => ∃ f ∈ F, Side f a b) v w

/-- The set of points of the surface. -/
def points {V : Type*} (pos : V → E) (F : List (List V)) : Set E := {x | ∃ f ∈ F, x ∈ region pos f}

/-! ### The two surfaces, with coordinates doubled -/

/-- The corners of the cube and the apex at the height `h`. -/
def corners (h : ℤ) : Fin 9 → Fin 3 → ℤ :=
  ![![-2, -2, -2], ![2, -2, -2], ![2, 2, -2], ![-2, 2, -2], ![-2, -2, 2], ![2, -2, 2], ![2, 2, 2],
    ![-2, 2, 2], ![0, 0, h]]

/-- Five squares of the cube and four triangles. -/
def faces : List (List (Fin 9)) :=
  [[0, 1, 2, 3], [0, 1, 5, 4], [1, 2, 6, 5], [2, 3, 7, 6], [3, 0, 4, 7], [4, 5, 8], [5, 6, 8],
    [6, 7, 8], [7, 4, 8]]

noncomputable def pos (h : ℤ) (v : Fin 9) : E := !₂[(corners h v 0 : ℝ) / 2, corners h v 1 / 2,
  corners h v 2 / 2]

/-- A linear function with integral coefficients. -/
def val (h : ℤ) (w : ℤ × ℤ × ℤ × ℤ) (v : Fin 9) : ℤ :=
  w.1 * corners h v 0 + w.2.1 * corners h v 1 + w.2.2.1 * corners h v 2

noncomputable def vec (w : ℤ × ℤ × ℤ × ℤ) : E := !₂[(w.1 : ℝ), w.2.1, w.2.2.1]

lemma inner_val (h : ℤ) (w : ℤ × ℤ × ℤ × ℤ) (v : Fin 9) :
    ⟪vec w, pos h v⟫ = (val h w v : ℝ) / 2 := by
  simp [inner_eq, vec, pos, val]; ring

/-- Planes that separate two faces, for the outer and the inner roof. -/
def outer : List (List (ℤ × ℤ × ℤ × ℤ)) :=
  [[(0, 0, 0, 0), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (0, 0, -1, -2), (0, 0, -1, -2), (0, 0, -1, -2), (0, 0, -1, -2)],
    [(0, 0, 1, -2), (0, 0, 0, 0), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (0, 0, -1, -2), (-1, -1, -1, -2), (0, -1, 0, 0), (1, -1, -1, -2)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (0, 0, 0, 0), (0, -1, 0, -2), (1, 0, 0, -2), (0, 1, -2, -6), (0, 0, -1, -2), (0, -1, -2, -6), (1, 0, 0, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, 0, 0, 0), (1, 0, 0, -2), (0, 1, 0, 0), (-1, 0, -2, -6), (0, 0, -1, -2), (1, 0, -2, -6)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (0, 0, 0, 0), (-1, 1, -1, -2), (-1, 0, 0, 0), (-1, -1, -1, -2), (0, 0, -1, -2)],
    [(0, 0, 1, -2), (0, 0, 1, 2), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (0, 0, 0, 0), (-1, -1, 0, 0), (0, -1, 0, 0), (1, -1, 0, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (1, 1, 0, 0), (0, 0, 0, 0), (1, -1, 0, 0), (1, 0, 0, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (0, 1, 0, 0), (-1, 1, 0, 0), (0, 0, 0, 0), (1, 1, 0, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (0, 0, 1, 2), (-1, 1, 0, 0), (-1, 0, 0, 0), (-1, -1, 0, 0), (0, 0, 0, 0)]]

def inner' : List (List (ℤ × ℤ × ℤ × ℤ)) :=
  [[(0, 0, 0, 0), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (0, 0, -1, -1), (0, 0, -1, -1), (0, 0, -1, -1), (0, 0, -1, -1)],
    [(0, 0, 1, -2), (0, 0, 0, 0), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (0, -1, -1, 0), (-1, -2, -1, 0), (0, -1, 0, 0), (1, -2, -1, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (0, 0, 0, 0), (0, -1, 0, -2), (1, 0, 0, -2), (2, 1, -1, 0), (1, 0, -1, 0), (2, -1, -1, 0), (1, 0, 0, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, 0, 0, 0), (1, 0, 0, -2), (0, 1, 0, 0), (-1, 2, -1, 0), (0, 1, -1, 0), (1, 2, -1, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (0, 0, 0, 0), (-2, 1, -1, 0), (-1, 0, 0, 0), (-2, -1, -1, 0), (-1, 0, -1, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (0, 0, 0, 0), (-1, -1, 0, 0), (0, -1, 0, 0), (1, -1, 0, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (1, 1, 0, 0), (0, 0, 0, 0), (1, -1, 0, 0), (1, 0, 0, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (0, 1, 0, 0), (-1, 1, 0, 0), (0, 0, 0, 0), (1, 1, 0, 0)],
    [(0, 0, 1, -2), (0, 1, 0, -2), (-1, 0, 0, -2), (0, -1, 0, -2), (1, 0, 0, -2), (-1, 1, 0, 0), (-1, 0, 0, 0), (-1, -1, 0, 0), (0, 0, 0, 0)]]

/-- If a linear function is at least `c` on the corners, the points of the hull at which it is `c`
belong to the hull of the corners at which it is `c`. -/
lemma lowest {S : Set E} {u : E} {c : ℝ} (h : ∀ x ∈ S, c ≤ ⟪u, x⟫) {z : E}
    (hz : z ∈ convexHull ℝ S) (e : ⟪u, z⟫ = c) : z ∈ convexHull ℝ {x ∈ S | ⟪u, x⟫ = c} := by
  let H := convexHull ℝ {x ∈ S | ⟪u, x⟫ = c}
  have low : ∀ x ∈ H, ⟪u, x⟫ = c := by
    have : Convex ℝ {x : E | ⟪u, x⟫ = c} := convex_hyperplane (innerₛₗ ℝ u).isLinear c
    intro x hx
    have sub : {x ∈ S | ⟪u, x⟫ = c} ⊆ {x : E | ⟪u, x⟫ = c} := by
      intro y hy; exact hy.2
    exact convexHull_min sub this hx
  have conv : Convex ℝ ({x : E | c < ⟪u, x⟫} ∪ H) := by
    intro x hx y hy a b a0 b0 ab
    rcases a0.eq_or_lt with rfl | a0
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    rcases b0.eq_or_lt with rfl | b0
    · obtain rfl : a = 1 := by linarith
      simpa using hx
    have split : a * c + b * c = c := by rw [← add_mul, ab, one_mul]
    have eq : ⟪u, a • x + b • y⟫ = a * ⟪u, x⟫ + b * ⟪u, y⟫ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases hx with hx | hx
    · have hx : c < ⟪u, x⟫ := hx
      have hy : c ≤ ⟪u, y⟫ := by rcases hy with hy | hy; exacts [le_of_lt hy, (low y hy).ge]
      exact Or.inl (show c < ⟪u, a • x + b • y⟫ by
        rw [eq]
        linarith [mul_lt_mul_of_pos_left hx a0, mul_le_mul_of_nonneg_left hy b0.le])
    · rcases hy with hy | hy
      · have hy : c < ⟪u, y⟫ := hy
        exact Or.inl (show c < ⟪u, a • x + b • y⟫ by
          rw [eq, low x hx]
          linarith [mul_lt_mul_of_pos_left hy b0])
      · right; exact convex_convexHull ℝ _ hx hy a0.le b0.le ab
  have : z ∈ {x : E | c < ⟪u, x⟫} ∪ H := convexHull_min (fun x hx => by
    rcases (h x hx).eq_or_lt with e | l
    · right; exact subset_convexHull ℝ _ ⟨hx, e.symm⟩
    · left; exact l) conv hz
  rcases this with h | h
  · exact absurd e (ne_of_gt h)
  · exact h

lemma separate {h : ℤ} {f g : List (Fin 9)} {w : ℤ × ℤ × ℤ × ℤ} (hf : ∀ v ∈ f, w.2.2.2 ≤ val h w v)
    (hg : ∀ v ∈ g, val h w v ≤ w.2.2.2) (hc : ∀ v ∈ f, val h w v = w.2.2.2 → v ∈ g) :
    region (pos h) f ∩ region (pos h) g = convexHull ℝ (pos h '' {v | v ∈ f ∧ v ∈ g}) := by
  apply Set.Subset.antisymm
  · rintro z ⟨zf, zg⟩
    have F' : ∀ x ∈ pos h '' {v | v ∈ f}, (w.2.2.2 : ℝ) / 2 ≤ ⟪vec w, x⟫ := by
      rintro _ ⟨v, hv, rfl⟩
      rw [inner_val]; have : ((w.2.2.2 : ℤ) : ℝ) ≤ val h w v := by exact_mod_cast hf v hv
      linarith
    have ge : (w.2.2.2 : ℝ) / 2 ≤ ⟪vec w, z⟫ :=
      convexHull_min (s := pos h '' {v | v ∈ f}) (t := {x | (w.2.2.2 : ℝ) / 2 ≤ ⟪vec w, x⟫})
        F' (convex_halfSpace_ge (innerₛₗ ℝ (vec w)).isLinear _) zf
    have le : ⟪vec w, z⟫ ≤ (w.2.2.2 : ℝ) / 2 := by
      refine convexHull_min ?_ (convex_halfSpace_le (innerₛₗ ℝ (vec w)).isLinear _) zg
      rintro _ ⟨v, hv, rfl⟩
      change ⟪vec w, _⟫ ≤ _
      rw [inner_val]; have : (val h w v : ℝ) ≤ ((w.2.2.2 : ℤ) : ℝ) := by exact_mod_cast hg v hv
      linarith
    refine convexHull_mono ?_ (lowest F' zf (le_antisymm le ge))
    rintro _ ⟨⟨v, hv, rfl⟩, e⟩
    refine ⟨v, ⟨hv, hc v hv ?_⟩, rfl⟩
    rw [inner_val] at e
    have : (val h w v : ℝ) = ((w.2.2.2 : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  · exact Set.subset_inter (convexHull_mono (Set.image_mono fun v hv => hv.1))
      (convexHull_mono (Set.image_mono fun v hv => hv.2))

/-- Candidates for the planes of the faces and for planes through their sides. -/
def small : List (ℤ × ℤ × ℤ × ℤ) := do
  let x ← [0, 1, -1]; let y ← [0, 1, -1]; let z ← [0, 1, -1, 2, -2]; let c ← [0, 2, -2, 6, -6]
  return (x, y, z, c)

/-- The face `f` lies on one side of the plane of `w` and `g` on the other, and only common corners
of `f` lie on the plane. -/
def Apart (h : ℤ) (w : ℤ × ℤ × ℤ × ℤ) (f g : List (Fin 9)) : Prop :=
  (∀ v ∈ f, w.2.2.2 ≤ val h w v) ∧ (∀ v ∈ g, val h w v ≤ w.2.2.2) ∧
    ∀ v ∈ f, val h w v ≠ w.2.2.2 ∨ v ∈ g

instance (h : ℤ) (w : ℤ × ℤ × ℤ × ℤ) (f g : List (Fin 9)) : Decidable (Apart h w f g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

lemma surface {h : ℤ} (T : List (List (ℤ × ℤ × ℤ × ℤ)))
    (inj : ∀ v w, (∀ i, corners h v i = corners h w i) → v = w)
    (pl : ∀ f ∈ faces, ∃ w ∈ small, (w.1, w.2.1, w.2.2.1) ≠ (0, 0, 0) ∧ ∀ v ∈ f, val h w v = w.2.2.2)
    (co : ∀ f ∈ faces, ∀ a b, Side f a b → ∃ w ∈ small, val h w a = w.2.2.2 ∧ val h w b = w.2.2.2 ∧
      ∀ v ∈ f, v = a ∨ v = b ∨ w.2.2.2 < val h w v)
    (se : ∀ i j : Fin 9, i ≠ j → Apart h ((T.getD i []).getD j (0, 0, 0, 0)) (faces.getD i [])
      (faces.getD j [])) :
    IsSurface (pos h) faces where
  inj := by
    intro v w e
    apply inj
    intro i
    have := congrArg (fun x : E => x i) e
    fin_cases i <;> simp [pos] at this ⊢ <;> exact_mod_cast this
  plane := by
    intro f hf
    refine ⟨by revert f; decide, by revert f; decide, ?_⟩
    obtain ⟨w, -, w0, e⟩ := pl f hf
    refine ⟨vec w, fun z => w0 ?_, (w.2.2.2 : ℝ) / 2, fun v hv => by rw [inner_val, e v hv]⟩
    have z0 := congrArg (fun x : E => x 0) z
    have z1 := congrArg (fun x : E => x 1) z
    have z2 := congrArg (fun x : E => x 2) z
    simp [vec] at z0 z1 z2
    simp [z0, z1, z2]
  convex := by
    intro f hf a b s
    obtain ⟨w, -, ha, hb, l⟩ := co f hf a b s
    refine ⟨vec w, (w.2.2.2 : ℝ) / 2, by rw [inner_val, ha], by rw [inner_val, hb], fun v hv va vb => ?_⟩
    have : ((w.2.2.2 : ℤ) : ℝ) < val h w v := by exact_mod_cast ((l v hv).resolve_left va).resolve_left vb
    rw [inner_val]; linarith
  disjoint := by
    intro f hf g hg ne
    have num : ∀ f ∈ faces, ∃ i : Fin 9, faces.getD i [] = f := by decide
    obtain ⟨i, rfl⟩ := num f hf
    obtain ⟨j, rfl⟩ := num g hg
    obtain ⟨h1, h2, h3⟩ := se i j (by rintro rfl; exact ne rfl)
    exact separate h1 h2 fun v hv e => (h3 v hv).resolve_left (fun n => n e)
  closed := by
    intro f hf a b s
    have : ∀ f ∈ faces, ∀ a b, Side f a b → ∃ g ∈ faces, g ≠ f ∧ Side g a b ∧
      ∀ g' ∈ faces, g' ≠ f → Side g' a b → g' = g := by decide +kernel
    obtain ⟨g, h1, h2, h3, h4⟩ := this f hf a b s
    exact ⟨g, ⟨h1, h2, h3⟩, fun g' h => h4 g' h.1 h.2.1 h.2.2⟩
  link := by
    intro v
    let L : Fin 9 → List (Fin 9) := ![[0, 1, 4], [0, 1, 2], [0, 2, 3], [0, 3, 4], [1, 5, 8, 4],
      [1, 5, 6, 2], [2, 6, 7, 3], [3, 7, 8, 4], [5, 6, 7, 8]]
    refine ⟨(L v).map fun i => faces.getD i [], ?_, ?_, fun f => ⟨?_, ?_⟩, ?_⟩
    · revert v; decide
    · revert v; decide
    · revert v f; decide
    · rintro ⟨hf, hv⟩; revert v f; decide
    · revert v; decide +kernel
  connected := by
    let R := fun a b : Fin 9 => ∃ f ∈ faces, Side f a b
    have step : ∀ a b : Fin 9, (∃ f ∈ faces, Side f a b) → R a b := fun _ _ h => h
    have up : ∀ a : Fin 9, Relation.ReflTransGen R 0 a := by
      have r01 : R 0 1 := by decide
      have r12 : R 1 2 := by decide
      have r23 : R 2 3 := by decide
      have r04 : R 0 4 := by decide
      have r45 : R 4 5 := by decide
      have r56 : R 5 6 := by decide
      have r67 : R 6 7 := by decide
      have r48 : R 4 8 := by decide
      have h0 := Relation.ReflTransGen.refl (r := R) (a := 0)
      have h1 := h0.tail r01; have h2 := h1.tail r12; have h3 := h2.tail r23
      have h4 := h0.tail r04; have h5 := h4.tail r45; have h6 := h5.tail r56; have h7 := h6.tail r67
      have h8 := h4.tail r48
      intro a; fin_cases a <;> assumption
    have : Std.Symm R := ⟨fun a b ⟨f, hf, h⟩ => ⟨f, hf, h.symm⟩⟩
    intro v w
    exact (Std.Symm.symm _ _ (up v)).trans (up w)

lemma surface_outer : IsSurface (pos 3) faces :=
  surface outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma surface_inner : IsSurface (pos 1) faces :=
  surface inner' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Four times the square of a distance. -/
def quad (h : ℤ) (v w : Fin 9) : ℤ := (corners h v 0 - corners h w 0) ^ 2 +
  (corners h v 1 - corners h w 1) ^ 2 + (corners h v 2 - corners h w 2) ^ 2

lemma dist_quad (h : ℤ) (v w : Fin 9) : dist (pos h v) (pos h w) = √((quad h v w : ℝ) / 4) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, quad, pos]
  push_cast
  ring

/-- The bijection preserves all distances within the faces: the apex has the same distances from the
corners of the top face. -/
lemma distances : ∀ f ∈ faces, ∀ v ∈ f, ∀ w ∈ f, dist (pos 3 v) (pos 3 w) = dist (pos 1 v) (pos 1 w) := by
  have : ∀ f ∈ faces, ∀ v ∈ f, ∀ w ∈ f, quad 3 v w = quad 1 v w := by decide +kernel
  intro f hf v hv w hw
  rw [dist_quad, dist_quad, this f hf v hv w hw]

/-- A point is determined by its distances from four corners of the cube. -/
lemma fixes {x y : E} (h : ∀ v : Fin 9, v ≠ 8 → dist x (pos 1 v) = dist y (pos 1 v)) : x = y := by
  have sq (v : Fin 9) (hv : v ≠ 8) := congrArg (· ^ 2) (h v hv)
  have a := sq 0 (by decide); have b := sq 1 (by decide)
  have c := sq 3 (by decide); have d := sq 4 (by decide)
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] at a b c d
  repeat rw [Real.sq_sqrt (by positivity)] at a b c d
  simp [pos, corners] at a b c d
  ext i; fin_cases i <;> simp <;> linarith

/-- geo.cauchy.false-nonconvex.witness. Two closed surfaces without self-intersections, and a
bijection of their vertices that respects sides and faces and preserves all distances within each
face, but does not come from an isometry. -/
theorem refuted : ¬ ∀ (V V' : Type) (_ : Fintype V) (_ : Fintype V') (pos : V → E) (pos' : V' → E)
    (F : List (List V)) (F' : List (List V')) (φ : V ≃ V'),
    IsSurface pos F → IsSurface pos' F' →
    (∀ S : Set V, (∃ f ∈ F, {v | v ∈ f} = S) ↔ ∃ f ∈ F', {v | v ∈ f} = φ '' S) →
    (∀ a b, (∃ f ∈ F, Side f a b) ↔ ∃ f ∈ F', Side f (φ a) (φ b)) →
    (∀ f ∈ F, ∀ v ∈ f, ∀ w ∈ f, dist (pos v) (pos w) = dist (pos' (φ v)) (pos' (φ w))) →
    ∃ g : E ≃ᵢ E, ∀ v, g (pos v) = pos' (φ v) := by
  intro claim
  obtain ⟨g, hg⟩ := claim (Fin 9) (Fin 9) inferInstance inferInstance (pos 3) (pos 1) faces faces
    (Equiv.refl _) surface_outer surface_inner (by simp) (by simp) distances
  -- `g` fixes the corners of the cube
  have same : ∀ v : Fin 9, v ≠ 8 → pos 3 v = pos 1 v := by
    have : ∀ v : Fin 9, v ≠ 8 → ∀ i, corners 3 v i = corners 1 v i := by decide
    intro v hv
    simp [pos, this v hv]
  have fix (v : Fin 9) (hv : v ≠ 8) : g (pos 1 v) = pos 1 v := by
    have := hg v; rwa [same v hv] at this
  -- so it is the identity
  have id (x : E) : g x = x := fixes fun v hv => by
    have := g.dist_eq x (pos 1 v); rwa [fix v hv] at this
  have := hg 8
  rw [id] at this
  have := congrArg (fun x : E => x 2) this
  norm_num [pos, corners] at this
end Arche.Lessons.GeoCauchy.Roof
