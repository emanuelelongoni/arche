import Arche.Lessons.PlaneCurves.Conics
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
geo.projective.pascal.proof-by-cubics: the alternate sides of a hexagon on a conic form two cubics
with nine common points, and the conic with the line through two of the points `X, Y, Z` is a third
cubic through eight of them.
-/

namespace Arche.Lessons.PlaneCurves.PascalCubics
open MvPolynomial Basic Forms Lines Matrix Rules NinePoints Conics
noncomputable section

/-! ### Extension of the field -/

section extension
variable {K L : Type*} [Field K] [Field L] (f : K →+* L)

/-- A point over `K` as a point over `L`. -/
def emb (P : Plane K) : Plane L := Projectivization.mk L (fun i => f (P.rep i)) fun h =>
  P.rep_ne_zero (funext fun i => (map_eq_zero f).1 (congrFun h i))

lemma vanishes_emb {F : Hom K} {m : ℕ} (hF : F.IsHomogeneous m) (P : Plane K) :
    Vanishes (map f F) (emb f P) ↔ Vanishes F P := by
  rw [emb, vanishes_mk (hF.map f), Vanishes, eval_map]
  have : eval₂ f (fun i => f (P.rep i)) F = f (eval P.rep F) := by
    rw [MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left]; rfl
  rw [this, map_eq_zero]

lemma map_lin (a : Fin 3 → K) : map f (lin a) = lin fun i => f (a i) := by
  simp [lin, map_sum]

lemma cross_map (a b : Fin 3 → K) :
    (fun i => f (a i)) ⨯₃ (fun i => f (b i)) = fun i => f ((a ⨯₃ b) i) := by
  ext i; fin_cases i <;> simp [cross_apply]

lemma emb_injective : Function.Injective (emb f) := by
  intro P Q h
  by_contra hPQ
  -- a line through `P` that does not contain `Q`
  have hc := cross_rep_ne_zero hPQ
  obtain ⟨c, hc'⟩ := (Projectivization.mk_eq_mk_iff' L _ _ _ _).1 h
  apply hc
  funext i
  apply (map_eq_zero f).1
  rw [← congrFun (cross_map f P.rep Q.rep) i, ← hc', LinearMap.map_smul₂, cross_self]
  simp

end extension

variable {K : Type*} [Field K]

section hexagon
variable {Q : Hom K} (hQ : Q.IsHomogeneous 2)
  (irr : ¬ ∃ L M : Hom K, L.IsHomogeneous 1 ∧ M.IsHomogeneous 1 ∧ Q = L * M)
  {p : Fin 6 → Plane K} (inj : Function.Injective p) (onQ : ∀ i, Vanishes Q (p i))
include hQ irr inj onQ

omit inj onQ in
lemma no_line {a : Fin 3 → K} : ¬ lin a ∣ Q := fun h => irr (lin_dvd_factor hQ (by
  rintro rfl; exact irr ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by simp⟩) h)

omit hQ irr onQ in
lemma side_ne {i j : Fin 6} (h : i ≠ j) : side (p i) (p j) ≠ 0 := cross_rep_ne_zero (inj.ne h)

/-- A side meets the conic only in its two vertices. -/
lemma on_side {i j : Fin 6} (h : i ≠ j) {W : Plane K} (h1 : Vanishes (lin (side (p i) (p j))) W)
    (h2 : Vanishes Q W) : W = p i ∨ W = p j :=
  two_points hQ (side_ne inj h) (no_line hQ irr) (inj.ne h)
    ⟨(cross_vanishes _ _).1, onQ i⟩ ⟨(cross_vanishes _ _).2, onQ j⟩ h1 h2

/-- Different sides are different lines, since no line contains three of the points. -/
lemma sides_cross {i j l m : Fin 6} (hij : i ≠ j) (hlm : l ≠ m) (h : l ≠ i ∧ l ≠ j) :
    side (p i) (p j) ⨯₃ side (p l) (p m) ≠ 0 := by
  intro hc
  have := same_line (side_ne inj hlm) hc (P := p l) (cross_vanishes _ _).1
  rcases on_side hQ irr inj onQ hij this (onQ l) with h' | h'
  · exact h.1 (inj h')
  · exact h.2 (inj h')

/-- A common point of two sides without a common vertex is not on the conic. -/
lemma not_on_conic {i j l m : Fin 6} (hij : i ≠ j) (hlm : l ≠ m)
    (h : i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m) {W : Plane K}
    (h1 : Vanishes (lin (side (p i) (p j))) W) (h2 : Vanishes (lin (side (p l) (p m))) W) :
    ¬ Vanishes Q W := by
  intro hW
  rcases on_side hQ irr inj onQ hij h1 hW with rfl | rfl <;>
  rcases on_side hQ irr inj onQ hlm h2 hW with e | e
  · exact h.1 (inj e)
  · exact h.2.1 (inj e)
  · exact h.2.2.1 (inj e)
  · exact h.2.2.2 (inj e)

/-- A point of two sides with a common vertex is that vertex. -/
lemma vertex {i j l : Fin 6} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {W : Plane K}
    (h1 : Vanishes (lin (side (p i) (p j))) W) (h2 : Vanishes (lin (side (p j) (p l))) W) :
    W = p j := by
  have hc := sides_cross hQ irr inj onQ hij hjl.symm ⟨hil.symm, hjl.symm⟩
  have h2' : Vanishes (lin (side (p l) (p j))) W := by
    rw [Vanishes, eval_lin, side, ← cross_anticomm, neg_dotProduct] at h2
    rw [Vanishes, eval_lin, side]; simpa using h2
  obtain ⟨X, _, hX⟩ := exists_meet hc
  rw [hX W h1 h2', hX (p j) (cross_vanishes _ _).2 (cross_vanishes _ _).2]

/-- Steps 1 and 2 for given common points `X`, `Y`, `Z`. -/
theorem collinear {X Y Z : Plane K}
    (hX : Vanishes (lin (side (p 0) (p 1))) X ∧ Vanishes (lin (side (p 3) (p 4))) X)
    (hY : Vanishes (lin (side (p 1) (p 2))) Y ∧ Vanishes (lin (side (p 4) (p 5))) Y)
    (hZ : Vanishes (lin (side (p 2) (p 3))) Z ∧ Vanishes (lin (side (p 5) (p 0))) Z) :
    ∃ a : Fin 3 → K, a ≠ 0 ∧ Vanishes (lin a) X ∧ Vanishes (lin a) Y ∧ Vanishes (lin a) Z := by
  -- `X`, `Y`, `Z` are not on the conic, and they are different
  have qX := not_on_conic hQ irr inj onQ (by decide) (by decide) (by decide) hX.1 hX.2
  have qY := not_on_conic hQ irr inj onQ (by decide) (by decide) (by decide) hY.1 hY.2
  have qZ := not_on_conic hQ irr inj onQ (by decide) (by decide) (by decide) hZ.1 hZ.2
  have XY : X ≠ Y := by
    rintro rfl
    exact qX (vertex hQ irr inj onQ (by decide) (by decide) (by decide) hX.1 hY.1 ▸ onQ 1)
  have YZ : Y ≠ Z := by
    rintro rfl
    exact qY (vertex hQ irr inj onQ (by decide) (by decide) (by decide) hY.1 hZ.1 ▸ onQ 2)
  have XZ : X ≠ Z := by
    rintro rfl
    exact qX (vertex hQ irr inj onQ (by decide) (by decide) (by decide) hZ.1 hX.2 ▸ onQ 3)
  let s (i j : Fin 6) : Hom K := lin (side (p i) (p j))
  have hs (i j : Fin 6) : (s i j).IsHomogeneous 1 := lin_homogeneous _
  let F := s 0 1 * s 2 3 * s 4 5
  let G := s 1 2 * s 3 4 * s 5 0
  let H := Q * lin (side X Y)
  have hF : F.IsHomogeneous 3 := ((hs _ _).mul (hs _ _)).mul (hs _ _)
  have hG : G.IsHomogeneous 3 := ((hs _ _).mul (hs _ _)).mul (hs _ _)
  have hH : H.IsHomogeneous 3 := hQ.mul (lin_homogeneous _)
  let f := algebraMap K (AlgebraicClosure K)
  let P : Fin 9 → Plane K := ![p 0, p 1, p 2, p 3, p 4, p 5, X, Y, Z]
  have pq (i : Fin 6) : p i ≠ X ∧ p i ≠ Y ∧ p i ≠ Z :=
    ⟨fun h => qX (h ▸ onQ i), fun h => qY (h ▸ onQ i), fun h => qZ (h ▸ onQ i)⟩
  have Pinj : Function.Injective P := by
    have pp (i j : Fin 6) (h : i ≠ j) : p i ≠ p j := inj.ne h
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij (pp _ _ (by decide))
      | exact absurd hij (pq _).1
      | exact absurd hij (pq _).2.1
      | exact absurd hij (pq _).2.2
      | exact absurd hij.symm (pq _).1
      | exact absurd hij.symm (pq _).2.1
      | exact absurd hij.symm (pq _).2.2
      | exact absurd hij XY
      | exact absurd hij XZ
      | exact absurd hij YZ
      | exact absurd hij.symm XY
      | exact absurd hij.symm XZ
      | exact absurd hij.symm YZ
  have v1 (i j : Fin 6) : Vanishes (s i j) (p i) := (cross_vanishes _ _).1
  have v2 (i j : Fin 6) : Vanishes (s i j) (p j) := (cross_vanishes _ _).2
  have back (i : Fin 9) : Vanishes F (P i) ∧ Vanishes G (P i) := by
    simp only [F, G, vanishes_mul]
    fin_cases i
    · exact ⟨.inl (.inl (v1 0 1)), .inr (v2 5 0)⟩
    · exact ⟨.inl (.inl (v2 0 1)), .inl (.inl (v1 1 2))⟩
    · exact ⟨.inl (.inr (v1 2 3)), .inl (.inl (v2 1 2))⟩
    · exact ⟨.inl (.inr (v2 2 3)), .inl (.inr (v1 3 4))⟩
    · exact ⟨.inr (v1 4 5), .inl (.inr (v2 3 4))⟩
    · exact ⟨.inr (v2 4 5), .inr (v1 5 0)⟩
    · exact ⟨.inl (.inl hX.1), .inl (.inr hX.2)⟩
    · exact ⟨.inr hY.2, .inl (.inl hY.1)⟩
    · exact ⟨.inl (.inr hZ.1), .inr hZ.2⟩
  -- over the algebraic closure each common zero is on a factor of `F` and a factor of `G`
  have pair {i j l m : Fin 6} (hc : side (p i) (p j) ⨯₃ side (p l) (p m) ≠ 0) {T : Plane K}
      (t1 : Vanishes (s i j) T) (t2 : Vanishes (s l m) T) {W : Plane (AlgebraicClosure K)}
      (w1 : Vanishes (map f (s i j)) W) (w2 : Vanishes (map f (s l m)) W) : emb f T = W := by
    obtain ⟨X, _, hX⟩ := exists_meet (a := fun r => f (side (p i) (p j) r))
      (b := fun r => f (side (p l) (p m) r)) (by
        rw [cross_map]
        exact fun h => hc (funext fun r => (map_eq_zero f).1 (congrFun h r)))
    rw [← map_lin, ← map_lin] at hX
    rw [hX W w1 w2]
    exact hX _ ((vanishes_emb f (hs _ _) T).2 t1) ((vanishes_emb f (hs _ _) T).2 t2)
  have sc {i j l m : Fin 6} (hij : i ≠ j) (hlm : l ≠ m) (h : l ≠ i ∧ l ≠ j) :=
    sides_cross hQ irr inj onQ hij hlm h
  have sc' {i j l m : Fin 6} (hij : i ≠ j) (hlm : l ≠ m) (h : i ≠ l ∧ i ≠ m) :
      side (p i) (p j) ⨯₃ side (p l) (p m) ≠ 0 := by
    have := sides_cross hQ irr inj onQ hlm hij h
    rw [← cross_anticomm]; exact neg_ne_zero.2 this
  have common : ∀ W, Vanishes (map f F) W ∧ Vanishes (map f G) W ↔ ∃ i, emb f (P i) = W := by
    intro W
    constructor
    · simp only [F, G, map_mul, vanishes_mul]
      rintro ⟨(h1 | h1) | h1, (h2 | h2) | h2⟩
      · exact ⟨1, pair (sc' (by decide) (by decide) (by decide)) (v2 0 1) (v1 1 2) h1 h2⟩
      · exact ⟨6, pair (sc (by decide) (by decide) (by decide)) hX.1 hX.2 h1 h2⟩
      · exact ⟨0, pair (sc (by decide) (by decide) (by decide)) (v1 0 1) (v2 5 0) h1 h2⟩
      · exact ⟨2, pair (sc (by decide) (by decide) (by decide)) (v1 2 3) (v2 1 2) h1 h2⟩
      · exact ⟨3, pair (sc' (by decide) (by decide) (by decide)) (v2 2 3) (v1 3 4) h1 h2⟩
      · exact ⟨8, pair (sc (by decide) (by decide) (by decide)) hZ.1 hZ.2 h1 h2⟩
      · exact ⟨7, pair (sc (by decide) (by decide) (by decide)) hY.2 hY.1 h1 h2⟩
      · exact ⟨4, pair (sc (by decide) (by decide) (by decide)) (v1 4 5) (v2 3 4) h1 h2⟩
      · exact ⟨5, pair (sc' (by decide) (by decide) (by decide)) (v2 4 5) (v1 5 0) h1 h2⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(vanishes_emb f hF _).2 (back i).1, (vanishes_emb f hG _).2 (back i).2⟩
  -- the third cubic
  have h8 : ∀ i ≠ (8 : Fin 9), Vanishes (map f H) (emb f (P i)) := by
    intro i hi
    rw [vanishes_emb f hH, vanishes_mul]
    fin_cases i
    · exact .inl (onQ 0)
    · exact .inl (onQ 1)
    · exact .inl (onQ 2)
    · exact .inl (onQ 3)
    · exact .inl (onQ 4)
    · exact .inl (onQ 5)
    · exact .inr (cross_vanishes X Y).1
    · exact .inr (cross_vanishes X Y).2
    · exact absurd rfl hi
  have := (eight_points (hF.map f) (hG.map f) (hH.map f) ((emb_injective f).comp Pinj) common 8 h8).2
  have hZ' := (vanishes_mul.1 ((vanishes_emb f hH Z).1 this)).resolve_left qZ
  exact ⟨side X Y, cross_rep_ne_zero XY, (cross_vanishes X Y).1, (cross_vanishes X Y).2, hZ'⟩

end hexagon

/-- geo.projective.pascal.proof-by-cubics. The points are `p 0, …, p 5`; opposite sides have exactly
one common point, and the three common points lie on one line. -/
theorem pascal [Infinite K] {Q : Hom K} (hQ : Q.IsHomogeneous 2)
    (irr : ¬ ∃ L M : Hom K, L.IsHomogeneous 1 ∧ M.IsHomogeneous 1 ∧ Q = L * M)
    {p : Fin 6 → Plane K} (inj : Function.Injective p) (onQ : ∀ i, Vanishes Q (p i))
    (_smooth : ∃ i, eval (p 0).rep (pderiv i Q) ≠ 0) :
    ∃ X Y Z : Plane K,
      (∀ W, Vanishes (lin (side (p 0) (p 1))) W ∧ Vanishes (lin (side (p 3) (p 4))) W ↔ W = X) ∧
      (∀ W, Vanishes (lin (side (p 1) (p 2))) W ∧ Vanishes (lin (side (p 4) (p 5))) W ↔ W = Y) ∧
      (∀ W, Vanishes (lin (side (p 2) (p 3))) W ∧ Vanishes (lin (side (p 5) (p 0))) W ↔ W = Z) ∧
      ∃ a : Fin 3 → K, a ≠ 0 ∧ Vanishes (lin a) X ∧ Vanishes (lin a) Y ∧ Vanishes (lin a) Z := by
  obtain ⟨X, hX, uX⟩ := exists_meet (sides_cross hQ irr inj onQ (i := 0) (j := 1) (l := 3) (m := 4)
    (by decide) (by decide) (by decide))
  obtain ⟨Y, hY, uY⟩ := exists_meet (sides_cross hQ irr inj onQ (i := 1) (j := 2) (l := 4) (m := 5)
    (by decide) (by decide) (by decide))
  obtain ⟨Z, hZ, uZ⟩ := exists_meet (sides_cross hQ irr inj onQ (i := 2) (j := 3) (l := 5) (m := 0)
    (by decide) (by decide) (by decide))
  exact ⟨X, Y, Z, fun W => ⟨fun h => uX W h.1 h.2, fun h => h ▸ hX⟩,
    fun W => ⟨fun h => uY W h.1 h.2, fun h => h ▸ hY⟩,
    fun W => ⟨fun h => uZ W h.1 h.2, fun h => h ▸ hZ⟩, collinear hQ irr inj onQ hX hY hZ⟩

end
end Arche.Lessons.PlaneCurves.PascalCubics
