import Arche.Lessons.SimplicialSets.LoopGroup
import Arche.Lessons.SimplicialSets.Realisation
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic

/-!
# Triangles in a space and deformations of paths

For the simplicial set `Sing T` of a space: `(f, g, h) ∈ T` holds exactly if the path `f` followed by
`g` can be deformed into `h` with fixed ends. This is the first half of step 5 of
`cat.simplicial.fundamental-group.proof`. `Sing` and its Kan condition are taken from
`Realisation.lean`.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial unitInterval

namespace Arche.Lessons.SimplicialSets.LoopsInSpaces

open Horns LoopGroup Realisation

variable {S : Type u} [TopologicalSpace S] {t : S}

/-- A continuous map from the standard simplex as a simplex of `Sing S`. -/
def simplex {n : ℕ} (F : C(Simplex n, S)) : (Sing S) _⦋n⦌ := F

theorem val_δ {n : ℕ} (i : Fin (n + 2)) (τ : (Sing S) _⦋n + 1⦌) (w : Simplex n) :
    val ((Sing S).δ i τ) w = val τ (push (SimplexCategory.δ i) w) := rfl

/-- The point `t` as a corner of `Sing S`. -/
def point (t : S) : (Sing S) _⦋0⦌ := simplex (ContinuousMap.const _ t)

/-- The coordinates of a point depend continuously on it. -/
theorem continuous_coord {n : ℕ} (i : Fin (n + 1)) : Continuous fun w : Simplex n => w.1 i :=
  (continuous_apply i).comp continuous_subtypeVal

theorem δ_app {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (SimplexCategory.δ i).toOrderHom j = i.succAbove j := rfl

/-- The point of the side `ab` of a simplex at time `s`. -/
def side {n : ℕ} (a b : Fin (n + 1)) (s : I) : Simplex n :=
  ⟨fun i => (if i = a then 1 - (s : ℝ) else 0) + if i = b then (s : ℝ) else 0,
    fun i => add_nonneg (by split_ifs; exacts [sub_nonneg.2 s.2.2, le_rfl])
      (by split_ifs; exacts [s.2.1, le_rfl]),
    by simp [Finset.sum_add_distrib]⟩

theorem side_coord {n : ℕ} (a b : Fin (n + 1)) (s : I) (i : Fin (n + 1)) :
    (side a b s).1 i = (if i = a then 1 - (s : ℝ) else 0) + if i = b then (s : ℝ) else 0 := rfl

/-- The time of a point of the interval `|Δ^1|`. -/
def clock : C(Simplex 1, I) where
  toFun w := ⟨w.1 1, w.2.1 1, by
    have h := w.2.2; have h0 := w.2.1 0
    rw [Fin.sum_univ_two] at h; linarith⟩
  continuous_toFun := Continuous.subtype_mk (continuous_coord 1) _

theorem clock_side (s : I) : clock (side 0 1 s) = s := by
  ext; simp [clock, side_coord]

theorem side_clock (w : Simplex 1) : side 0 1 (clock w) = w := by
  have h := w.2.2
  rw [Fin.sum_univ_two] at h
  apply Subtype.ext
  funext i
  rw [side_coord]
  fin_cases i
  · simp [clock]; linarith
  · simp [clock]

/-- The affine map of a face sends a side to a side. -/
theorem push_side (i : Fin 3) (s : I) :
    push (SimplexCategory.δ i) (side 0 1 s) = side (i.succAbove 0) (i.succAbove 1) s := by
  apply Subtype.ext
  funext j
  rw [push_apply, Fin.sum_univ_two, side_coord, side_coord, side_coord, δ_app, δ_app]
  simp [eq_comm]

/-- An edge of `Sing S` as a map from the interval. -/
def run (e : (Sing S) _⦋1⦌) (s : I) : S := val e (side 0 1 s)

theorem run_ext {e e' : (Sing S) _⦋1⦌} (h : ∀ s, run e s = run e' s) : e = e' := by
  refine ContinuousMap.ext (f := val e) (g := val e') fun w => ?_
  rw [← side_clock w]
  exact h _

/-- The edges of a triangle, as maps from the interval. -/
theorem run_δ (i : Fin 3) (τ : (Sing S) _⦋2⦌) (s : I) :
    run ((Sing S).δ i τ) s = val τ (side (i.succAbove 0) (i.succAbove 1) s) := by
  rw [run, val_δ, push_side]

/-- The only point of `|Δ^0|` goes to a corner of the interval. -/
theorem push_point (i : Fin 2) (w : Simplex 0) :
    push (SimplexCategory.δ i) w = side 0 1 (if i = 0 then 1 else 0) := by
  have h := w.2.2
  rw [Fin.sum_univ_one] at h
  apply Subtype.ext
  funext j
  rw [push_apply, side_coord, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> simp [δ_app, h]

/-- The ends of an edge. -/
theorem δ_eq_point (i : Fin 2) (e : (Sing S) _⦋1⦌) :
    (Sing S).δ i e = point t ↔ run e (if i = 0 then 1 else 0) = t := by
  constructor
  · intro h
    have := congrArg (fun y => val y (side 0 0 0)) h
    simp only [val_δ, push_point] at this
    exact this
  · intro h
    refine ContinuousMap.ext (f := val _) (g := val (point t)) fun w => ?_
    rw [val_δ, push_point]
    exact h

/-- The loop of `Sing S` that belongs to a closed path. -/
def loopOf (p : Path t t) : Loop (Sing S) (point t) where
  edge := simplex (p.toContinuousMap.comp clock)
  d0 := (δ_eq_point 0 _).2 (by
    change p (clock (side 0 1 1)) = t
    rw [clock_side, p.target])
  d1 := (δ_eq_point 1 _).2 (by
    change p (clock (side 0 1 0)) = t
    rw [clock_side, p.source])

theorem run_loopOf (p : Path t t) (s : I) : run (loopOf p).edge s = p s := by
  change p (clock (side 0 1 s)) = p s
  rw [clock_side]

/-- Every loop of `Sing S` is a closed path. -/
theorem exists_path (f : Loop (Sing S) (point t)) : ∃ p : Path t t, loopOf p = f := by
  have c : Continuous (side (n := 1) 0 1) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> fun_prop
  refine ⟨⟨(val f.edge).comp ⟨_, c⟩, (δ_eq_point 1 _).1 f.d1, (δ_eq_point 0 _).1 f.d0⟩, ?_⟩
  exact Loop.ext (run_ext fun s => run_loopOf _ s)

/-- The constant path is the loop `1`. -/
theorem loopOf_refl : loopOf (Path.refl t) = Loop.one (point t) :=
  Loop.ext (run_ext fun s => run_loopOf _ s)

/-- A triangle given by a continuous map, with the paths on its three sides. -/
theorem triangle {p q r : Path t t} (F : Simplex 2 → S) (hF : Continuous F)
    (h01 : ∀ s, F (side 0 1 s) = p s) (h12 : ∀ s, F (side 1 2 s) = q s)
    (h02 : ∀ s, F (side 0 2 s) = r s) : T (loopOf p) (loopOf q) (loopOf r) := by
  refine ⟨simplex ⟨F, hF⟩, ?_, ?_, ?_⟩ <;> refine run_ext fun s => ?_ <;>
    rw [run_δ, run_loopOf]
  exacts [h01 s, h12 s, h02 s]

/-- The sum of two weights lies in the unit interval. -/
theorem weights_add_le (w : Simplex 2) : w.1 1 + w.1 2 ≤ 1 := by
  have h := w.2.2
  rw [Fin.sum_univ_three] at h
  linarith [w.2.1 0]

/-- The time `w₁ / 2 + w₂` in the triangle: it runs through `[0, 1/2]` on the side `01`, through
`[1/2, 1]` on the side `12`, and through `[0, 1]` on the side `02`. -/
noncomputable def time (w : Simplex 2) : I :=
  ⟨w.1 1 / 2 + w.1 2, by
    have := weights_add_le w; have := w.2.1 1; have := w.2.1 2
    constructor <;> linarith⟩

/-- `f` followed by `g` is the third side of a triangle with the sides `f` and `g`. -/
theorem T_trans (p q : Path t t) : T (loopOf p) (loopOf q) (loopOf (p.trans q)) := by
  refine triangle (fun w => p.trans q (time w))
    ((p.trans q).continuous.comp (Continuous.subtype_mk
      (((continuous_coord 1).div_const 2).add (continuous_coord 2)) _)) ?_ ?_ ?_
  · intro s
    have : time (side 0 1 s) = ⟨s / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩ := by
      ext; simp [time, side_coord]
    rw [this, Path.trans_apply, dite_eq_left (by linarith [s.2.2] : (s : ℝ) / 2 ≤ 1 / 2)]
    congr 1; ext; simp; ring
  · intro s
    have : time (side 1 2 s) = ⟨(1 + s) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩ := by
      ext; simp [time, side_coord]; ring
    rw [this, Path.trans_apply]
    split_ifs with h
    · have hs : s = 0 := Subtype.ext (le_antisymm (by simp only at h; simp; linarith) s.2.1)
      subst hs
      simp
    · congr 1; ext; simp; ring
  · intro s
    congr 1
    ext; simp [time, side_coord]

/-- A deformation of `p` into `q` with fixed ends is a square. It is cut along its diagonal `k` into
the triangles `(p, 1, k)` and `(1, q, k)`. -/
theorem sim_of_homotopic {p q : Path t t} (H : p.Homotopic q) :
    Sim (loopOf p) (loopOf q) := by
  obtain ⟨H⟩ := H
  let one2 (w : Simplex 2) : I :=
    ⟨w.1 1 + w.1 2, add_nonneg (w.2.1 1) (w.2.1 2),
      weights_add_le w⟩
  let two (w : Simplex 2) : I := ⟨w.1 2, w.2.1 2, by linarith [weights_add_le w, w.2.1 1]⟩
  have c1 : Continuous one2 := Continuous.subtype_mk
    ((continuous_coord 1).add (continuous_coord 2)) _
  have c2 : Continuous two := Continuous.subtype_mk (continuous_coord 2) _
  have a01 (s : I) : one2 (side 0 1 s) = s := by ext; simp [one2, side_coord]
  have a12 (s : I) : one2 (side 1 2 s) = 1 := by ext; simp [one2, side_coord]
  have a02 (s : I) : one2 (side 0 2 s) = s := by ext; simp [one2, side_coord]
  have b01 (s : I) : two (side 0 1 s) = 0 := by ext; simp [two, side_coord]
  have b12 (s : I) : two (side 1 2 s) = s := by ext; simp [two, side_coord]
  have b02 (s : I) : two (side 0 2 s) = s := by ext; simp [two, side_coord]
  let k : Path t t :=
    { toFun := fun s => H (s, s)
      continuous_toFun := by fun_prop
      source' := H.source 0
      target' := H.target 1 }
  have h1 : T (loopOf p) (loopOf (Path.refl t)) (loopOf k) :=
    triangle (fun w => H (two w, one2 w)) (H.continuous.comp (c2.prodMk c1))
      (fun s => by rw [a01, b01]; exact H.apply_zero s) (fun s => by rw [a12, b12]; exact H.target s)
      (fun s => by rw [a02, b02]; rfl)
  have h2 : T (loopOf (Path.refl t)) (loopOf q) (loopOf k) :=
    triangle (fun w => H (one2 w, two w)) (H.continuous.comp (c1.prodMk c2))
      (fun s => by rw [a01, b01]; exact H.source s) (fun s => by rw [a12, b12]; exact H.apply_one s)
      (fun s => by rw [a02, b02]; rfl)
  rw [loopOf_refl] at h1 h2
  exact sim_trans (sing_isKan S) h1 (mul_unique (sing_isKan S) h2 (T_one_left _))

/-- A triangle with the sides `p, 1, q` gives a deformation of `p` into `q`: at the time `u` run from
the corner `0` to the point of the side `12` that belongs to `u`. -/
theorem homotopic_of_sim {p q : Path t t} (h : Sim (loopOf p) (loopOf q)) : p.Homotopic q := by
  obtain ⟨τ, h2, h0, h1⟩ := h
  rw [← loopOf_refl] at h0
  have e01 (s : I) : val τ (side 0 1 s) = p s := by
    rw [← run_loopOf p, ← h2, run_δ]; rfl
  have e12 (s : I) : val τ (side 1 2 s) = t := by
    have := run_loopOf (Path.refl t) s
    rw [← h0, run_δ] at this; exact this
  have e02 (s : I) : val τ (side 0 2 s) = q s := by
    rw [← run_loopOf q, ← h1, run_δ]; rfl
  let P (z : I × I) : Simplex 2 :=
    ⟨![1 - (z.2 : ℝ), z.2 * (1 - z.1), (z.2 : ℝ) * z.1], by
      intro i
      fin_cases i
      exacts [sub_nonneg.2 z.2.2.2, mul_nonneg z.2.2.1 (sub_nonneg.2 z.1.2.2),
        mul_nonneg z.2.2.1 z.1.2.1], by
      rw [Fin.sum_univ_three]; simp; ring⟩
  have hP : Continuous P := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> fun_prop
  refine ⟨{ toFun := fun z => val τ (P z)
            continuous_toFun := (val τ).continuous.comp hP
            map_zero_left := fun s => ?_
            map_one_left := fun s => ?_
            prop' := ?_ }⟩
  · refine Eq.trans (congrArg (val τ) ?_) (e01 s)
    apply Subtype.ext; funext i; fin_cases i <;> simp [P, side_coord]
  · refine Eq.trans (congrArg (val τ) ?_) (e02 s)
    apply Subtype.ext; funext i; fin_cases i <;> simp [P, side_coord]
  · rintro u s (rfl | rfl)
    · change val τ (P (u, 0)) = p 0
      refine Eq.trans (congrArg (val τ) ?_) (e01 0)
      apply Subtype.ext; funext i; fin_cases i <;> simp [P, side_coord]
    · change val τ (P (u, 1)) = p 1
      refine Eq.trans (congrArg (val τ) ?_) ((e12 u).trans p.target.symm)
      apply Subtype.ext; funext i; fin_cases i <;> simp [P, side_coord]

/-- Step 5 for a space: a triangle with the sides `p, q, r` exists exactly if `p` followed by `q` can
be deformed into `r` with fixed ends. -/
theorem T_iff {p q r : Path t t} :
    T (loopOf p) (loopOf q) (loopOf r) ↔ (p.trans q).Homotopic r :=
  ⟨fun h => homotopic_of_sim (mul_unique (sing_isKan S) (T_trans p q) h),
    fun h => mul_of_sim (sing_isKan S) (T_trans p q) (sim_of_homotopic h)⟩

end Arche.Lessons.SimplicialSets.LoopsInSpaces
