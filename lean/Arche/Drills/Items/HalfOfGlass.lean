import Arche.Lessons.First.G1Infinity.Desargues
import Arche.Lessons.PlaneGeometry.Pappus
import Arche.Lessons.ProjectivePlanes.Completion
import Arche.Lessons.ProjectivePlanes.Moulton
import Arche.Lessons.ProjectivePlanes.Order
import Arche.Lessons.ProjectivePlanes.OverField
import Mathlib

set_option autoImplicit false

namespace Arche.Drills.Items.HalfOfGlass

/-!
Certificates for the drills of
`library/drills/dev.geo.projective.moulton.half-of-glass.yaml`.

The glass plane is the one of the lesson on `geo.projective.moulton`: its points are the pairs of real
numbers, the line `(none, c)` is the vertical line `x = c`, and the line `(some m, b)` has the slope `m`
to the left of the axis and the height `b` on the axis. `Moulton.Inc p l` says that `p` lies on `l`, and
`on_iff` below says that these are the lines that the drills describe.
-/

open Arche.Lessons.ProjectivePlanes

/-- The lines of the glass plane, as the drills describe them: the vertical lines, and the lines that
have the slope `m`, except that for `m < 0` the slope is `2m` where `x > 0`. -/
theorem on_iff (p : ℝ × ℝ) :
    (∀ c : ℝ, Moulton.Inc p (none, c) ↔ p.1 = c) ∧
    ∀ m b : ℝ, Moulton.Inc p (some m, b) ↔
      p.2 = b + if m < 0 ∧ 0 < p.1 then 2 * m * p.1 else m * p.1 := by
  refine ⟨fun c => Iff.rfl, fun m b => ?_⟩
  change p.2 = b + Moulton.g m p.1 ↔ _
  unfold Moulton.g Moulton.bend
  split_ifs <;> grind

/-! ### Lines that bend -/

/-- Drill `dev.geo.projective.moulton.half-of-glass/height-at-the-glass`. Exactly one line of the glass
plane goes through `(-2, 5)` and `(3, -3)`. It has the slope `-1` to the left of the axis, its only point
with `x = 0` has the height `3`, and its only point with `x = 1` the height `1`. The last part is the
equation of the explanation. -/
theorem height_at_the_glass :
    (∃! l, Moulton.Inc (-2, 5) l ∧ Moulton.Inc (3, -3) l) ∧
    (∀ l, Moulton.Inc (-2, 5) l → Moulton.Inc (3, -3) l → l = (some (-1), 3) ∧
      ∀ y : ℝ, (Moulton.Inc (0, y) l ↔ y = 3) ∧ (Moulton.Inc (1, y) l ↔ y = 1)) ∧
    ((∀ m : ℝ, 2 * m + 3 * (2 * m) = 8 ↔ m = 1) ∧ (5 - 2 * 1 : ℝ) = 3 ∧ (3 - 2 * 1 : ℝ) = 1 ∧
      (3 - 3 * (2 * 1) : ℝ) = -3) := by
  have ne : ((-2, 5) : ℝ × ℝ) ≠ (3, -3) := by norm_num
  have h : Moulton.Inc (-2, 5) (some (-1), 3) ∧ Moulton.Inc (3, -3) (some (-1), 3) := by
    norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  refine ⟨Moulton.join _ _ ne, fun l h1 h2 => ?_, fun m => ?_, by norm_num⟩
  · obtain rfl := (Moulton.join _ _ ne).unique ⟨h1, h2⟩ h
    refine ⟨rfl, fun y => ?_⟩
    norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  · constructor <;> intro h <;> linarith

/-- Drill `dev.geo.projective.moulton.half-of-glass/which-are-in-line`. The triples 1, 2 and 3 lie on one
line of the glass plane, the triples 0 and 4 do not. The lines are those of the explanation: the slope
`-1` through `(0, 0)`, the slope `1`, and the slope `-1` with the height `4` on the axis. The line with
the slope `2` through `(0, 0)` contains `(-1, -2)` and `(1, 2)`. -/
theorem which_are_in_line :
    ((¬ ∃ l, Moulton.Three l (-1, 1) (0, 0) (1, -1)) ∧
      (∃ l, Moulton.Three l (-1, 1) (0, 0) (1, -2)) ∧
      (∃ l, Moulton.Three l (-1, -1) (0, 0) (1, 1)) ∧
      (∃ l, Moulton.Three l (1, 2) (2, 0) (3, -2)) ∧
      ¬ ∃ l, Moulton.Three l (-1, -2) (0, 0) (1, 4)) ∧
    (Moulton.Three (some (-1), 0) (-1, 1) (0, 0) (1, -2) ∧
      Moulton.Three (some 1, 0) (-1, -1) (0, 0) (1, 1) ∧
      Moulton.Three (some (-1), 4) (1, 2) (2, 0) (3, -2) ∧
      Moulton.Three (some 2, 0) (-1, -2) (0, 0) (1, 2)) := by
  have h1 : Moulton.Three (some (-1), 0) (-1, 1) (0, 0) (1, -2) := by
    norm_num [Moulton.Three, Moulton.Inc, Moulton.g, Moulton.bend]
  have h2 : Moulton.Three (some 1, 0) (-1, -1) (0, 0) (1, 1) := by
    norm_num [Moulton.Three, Moulton.Inc, Moulton.g, Moulton.bend]
  have h3 : Moulton.Three (some (-1), 4) (1, 2) (2, 0) (3, -2) := by
    norm_num [Moulton.Three, Moulton.Inc, Moulton.g, Moulton.bend]
  have h4 : Moulton.Three (some 2, 0) (-1, -2) (0, 0) (1, 2) := by
    norm_num [Moulton.Three, Moulton.Inc, Moulton.g, Moulton.bend]
  refine ⟨⟨?_, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ?_⟩, h1, h2, h3, h4⟩
  · rintro ⟨l, a, b, c⟩
    obtain rfl := (Moulton.join (-1, 1) (0, 0) (by norm_num)).unique ⟨a, b⟩ ⟨h1.1, h1.2.1⟩
    norm_num [Moulton.Inc, Moulton.g, Moulton.bend] at c
  · rintro ⟨l, a, b, c⟩
    obtain rfl := (Moulton.join (-1, -2) (0, 0) (by norm_num)).unique ⟨a, b⟩ ⟨h4.1, h4.2.1⟩
    norm_num [Moulton.Inc, Moulton.g, Moulton.bend] at c

/-- Drill `dev.geo.projective.moulton.half-of-glass/where-they-meet`. The line of the glass plane through
`(0, 0)` and `(-1, -1)` and the one through `(0, 3)` and `(-1, 4)` have exactly the point `(1, 1)` in common.
The first is `y = x` everywhere, the second is `y = 3 - 2x` for `x > 0`. The straight lines `y = x` and
`y = 3 - x` would meet at `x = 3/2`. -/
theorem where_they_meet :
    (∃! l, Moulton.Inc (0, 0) l ∧ Moulton.Inc (-1, -1) l) ∧
    (∃! k, Moulton.Inc (0, 3) k ∧ Moulton.Inc (-1, 4) k) ∧
    (∀ l k, Moulton.Inc (0, 0) l → Moulton.Inc (-1, -1) l → Moulton.Inc (0, 3) k →
      Moulton.Inc (-1, 4) k →
      (∀ p, Moulton.Inc p l ∧ Moulton.Inc p k ↔ p = (1, 1)) ∧
      (∀ p, Moulton.Inc p l ↔ p.2 = p.1) ∧
      ∀ p, 0 < p.1 → (Moulton.Inc p k ↔ p.2 = 3 - 2 * p.1)) ∧
    ∀ x : ℝ, x = 3 - x ↔ x = 3 / 2 := by
  have n1 : ((0, 0) : ℝ × ℝ) ≠ (-1, -1) := by norm_num
  have n2 : ((0, 3) : ℝ × ℝ) ≠ (-1, 4) := by norm_num
  refine ⟨Moulton.join _ _ n1, Moulton.join _ _ n2, fun l k h1 h2 h3 h4 => ?_, fun x => ?_⟩
  · obtain rfl := (Moulton.join _ _ n1).unique (y₂ := (some 1, 0)) ⟨h1, h2⟩
      (by norm_num [Moulton.Inc, Moulton.g, Moulton.bend])
    obtain rfl := (Moulton.join _ _ n2).unique (y₂ := (some (-1), 3)) ⟨h3, h4⟩
      (by norm_num [Moulton.Inc, Moulton.g, Moulton.bend])
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, y⟩
      rw [(on_iff _).2, (on_iff _).2, Prod.mk.injEq]
      constructor
      · rintro ⟨h, h'⟩
        norm_num at h h'
        split_ifs at h' <;> constructor <;> linarith
      · rintro ⟨rfl, rfl⟩
        norm_num
    · intro p; rw [(on_iff _).2]; norm_num
    · intro p hp
      rw [(on_iff _).2, ite_eq_left ⟨by norm_num, hp⟩]
      constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-! ### Figures of Desargues -/

section Figures
variable {X Y : Type*}

/-- A figure of Desargues for points `X` and lines `Y`, where `I p l` says that `p` lies on `l`. The
triangles `ABC` and `A'B'C'` are seen from the point `O`, along the lines `a`, `b`, `c`. Corresponding sides
lie on different lines, and `P`, `Q`, `R` are common points of `AB` and `A'B'`, of `BC` and `B'C'`, and of
`CA` and `C'A'`. It follows that `a`, `b`, `c` are different, see `Figure.lines_ne`. -/
structure Figure (I : X → Y → Prop) where
  (O A B C A' B' C' P Q R : X)
  (a b c ab bc ca ab' bc' ca' : Y)
  onA : I O a ∧ I A a ∧ I A' a
  onB : I O b ∧ I B b ∧ I B' b
  onC : I O c ∧ I C c ∧ I C' c
  onAB : I A ab ∧ I B ab ∧ I P ab
  onAB' : I A' ab' ∧ I B' ab' ∧ I P ab'
  onBC : I B bc ∧ I C bc ∧ I Q bc
  onBC' : I B' bc' ∧ I C' bc' ∧ I Q bc'
  onCA : I C ca ∧ I A ca ∧ I R ca
  onCA' : I C' ca' ∧ I A' ca' ∧ I R ca'
  neAB : ab ≠ ab'
  neBC : bc ≠ bc'
  neCA : ca ≠ ca'
  triangle : ¬ ∃ l, I A l ∧ I B l ∧ I C l
  triangle' : ¬ ∃ l, I A' l ∧ I B' l ∧ I C' l

/-- The corners, `O`, and the three common points. -/
def Figure.points {I : X → Y → Prop} (F : Figure I) : List X :=
  [F.O, F.A, F.B, F.C, F.A', F.B', F.C', F.P, F.Q, F.R]

/-- The figure closes: a line contains `P`, `Q` and `R`. -/
def Figure.Closes {I : X → Y → Prop} (F : Figure I) : Prop := ∃ l, I F.P l ∧ I F.Q l ∧ I F.R l

/-- The same figure, read from the next corner. -/
def Figure.rot {I : X → Y → Prop} (F : Figure I) : Figure I :=
  ⟨F.O, F.B, F.C, F.A, F.B', F.C', F.A', F.Q, F.R, F.P, F.b, F.c, F.a, F.bc, F.ca, F.ab, F.bc', F.ca',
    F.ab', F.onB, F.onC, F.onA, F.onBC, F.onBC', F.onCA, F.onCA', F.onAB, F.onAB', F.neBC, F.neCA,
    F.neAB, fun ⟨l, h1, h2, h3⟩ => F.triangle ⟨l, h3, h1, h2⟩,
    fun ⟨l, h1, h2, h3⟩ => F.triangle' ⟨l, h3, h1, h2⟩⟩

/-- Two points have exactly one line. -/
def Join (I : X → Y → Prop) : Prop := ∀ p q, p ≠ q → ∃! l, I p l ∧ I q l

variable {I : X → Y → Prop}

theorem Figure.closes_of_rot {F : Figure I} (h : F.rot.Closes) : F.Closes := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h3, h1, h2⟩

theorem Join.line (j : Join I) {p q : X} {l m : Y} (h : p ≠ q) (h1 : I p l) (h2 : I q l)
    (h3 : I p m) (h4 : I q m) : l = m := (j p q h).unique ⟨h1, h2⟩ ⟨h3, h4⟩

theorem Join.point (j : Join I) {p q : X} {l m : Y} (h : l ≠ m) (h1 : I p l) (h2 : I p m)
    (h3 : I q l) (h4 : I q m) : p = q := by
  by_contra n
  exact h (j.line n h1 h3 h2 h4)

/-- Any two points lie on a line, if there is a line through the first at all. -/
theorem Join.common (j : Join I) (p q : X) {l : Y} (h : I p l) : ∃ m, I p m ∧ I q m := by
  by_cases e : p = q
  · exact ⟨l, h, e ▸ h⟩
  · exact (j p q e).exists

theorem Figure.corners_ne (F : Figure I) : F.A ≠ F.B ∧ F.A' ≠ F.B' := by
  constructor <;> intro e
  · exact F.triangle ⟨F.ca, F.onCA.2.1, e ▸ F.onCA.2.1, F.onCA.1⟩
  · exact F.triangle' ⟨F.ca', F.onCA'.2.1, e ▸ F.onCA'.2.1, F.onCA'.1⟩

/-- The lines through `O` are different. -/
theorem Figure.lines_ne (j : Join I) (F : Figure I) : F.a ≠ F.b ∧ F.b ≠ F.c ∧ F.c ≠ F.a := by
  have key : ∀ F : Figure I, F.a ≠ F.b := fun F e => F.neAB <| by
    obtain ⟨n, n'⟩ := F.corners_ne
    rw [j.line n F.onAB.1 F.onAB.2.1 F.onA.2.1 (e ▸ F.onB.2.1),
      j.line n' F.onAB'.1 F.onAB'.2.1 F.onA.2.2 (e ▸ F.onB.2.2)]
  exact ⟨key F, key F.rot, key F.rot.rot⟩

/-- A figure in which `A`, `A'` and `O` are not three different points closes in every plane. -/
theorem Figure.closes_of_eq (j : Join I) (F : Figure I) (h : F.O = F.A ∨ F.O = F.A' ∨ F.A = F.A') :
    F.Closes := by
  obtain ⟨n1, n1'⟩ := F.corners_ne
  obtain ⟨n2, n2'⟩ := F.rot.rot.corners_ne
  change F.C ≠ F.A at n2
  change F.C' ≠ F.A' at n2'
  rcases h with h | h | h
  · have e1 : F.ab = F.b := j.line n1 F.onAB.1 F.onAB.2.1 (h ▸ F.onB.1) F.onB.2.1
    have e2 : F.ca = F.c := j.line n2 F.onCA.1 F.onCA.2.1 F.onC.2.1 (h ▸ F.onC.1)
    have p : F.P = F.B' := j.point F.neAB F.onAB.2.2 F.onAB'.2.2 (e1 ▸ F.onB.2.2) F.onAB'.2.1
    have r : F.R = F.C' := j.point F.neCA F.onCA.2.2 F.onCA'.2.2 (e2 ▸ F.onC.2.2) F.onCA'.1
    exact ⟨F.bc', p ▸ F.onBC'.1, F.onBC'.2.2, r ▸ F.onBC'.2.1⟩
  · have e1 : F.ab' = F.b := j.line n1' F.onAB'.1 F.onAB'.2.1 (h ▸ F.onB.1) F.onB.2.2
    have e2 : F.ca' = F.c := j.line n2' F.onCA'.1 F.onCA'.2.1 F.onC.2.2 (h ▸ F.onC.1)
    have p : F.P = F.B := j.point F.neAB F.onAB.2.2 F.onAB'.2.2 F.onAB.2.1 (e1 ▸ F.onB.2.1)
    have r : F.R = F.C := j.point F.neCA F.onCA.2.2 F.onCA'.2.2 F.onCA.1 (e2 ▸ F.onC.2.1)
    exact ⟨F.bc, p ▸ F.onBC.1, F.onBC.2.2, r ▸ F.onBC.2.1⟩
  · have p : F.P = F.A := j.point F.neAB F.onAB.2.2 F.onAB'.2.2 F.onAB.1 (h ▸ F.onAB'.1)
    have r : F.R = F.A := j.point F.neCA F.onCA.2.2 F.onCA'.2.2 F.onCA.2.1 (h ▸ F.onCA'.2.1)
    obtain ⟨l, h1, h2⟩ := j.common F.A F.Q F.onA.2.1
    exact ⟨l, p ▸ h1, h2, r ▸ h1⟩

/-- The points have coordinates `x, y, z` from the field `K`, not all `0`, in which every line has an
equation `ax + by + cz = 0`, where `a, b, c` are not all `0`. -/
def HasCoordinates (K : Type*) [Field K] (I : X → Y → Prop) : Prop :=
  ∃ (v : X → Fin 3 → K) (f : Y → Fin 3 → K), (∀ p, v p ≠ 0) ∧ (∀ l, f l ≠ 0) ∧
    ∀ p l, I p l ↔ f l 0 * v p 0 + f l 1 * v p 1 + f l 2 * v p 2 = 0

open Module Arche.Lessons.First.G1Infinity in
/-- **Desargues.** Let two points have exactly one line, and let there be for any two points a line
through the first that does not contain the second. If the points have coordinates from a field, then
every figure of Desargues closes. -/
theorem Figure.closes_of_coordinates {K : Type*} [Field K] (j : Join I)
    (sep : ∀ p q, p ≠ q → ∃ l, I p l ∧ ¬ I q l) (h : HasCoordinates K I) (F : Figure I) :
    F.Closes := by
  by_cases hA : F.O = F.A ∨ F.O = F.A' ∨ F.A = F.A'
  · exact F.closes_of_eq j hA
  by_cases hB : F.O = F.B ∨ F.O = F.B' ∨ F.B = F.B'
  · exact closes_of_rot (F.rot.closes_of_eq j hB)
  by_cases hC : F.O = F.C ∨ F.O = F.C' ∨ F.C = F.C'
  · exact closes_of_rot (closes_of_rot (F.rot.rot.closes_of_eq j hC))
  simp only [not_or] at hA hB hC
  obtain ⟨v, f, hv, hf, e⟩ := h
  let φ : Y → Module.Dual K (Fin 3 → K) := fun l => ∑ i, f l i • LinearMap.proj i
  have hφ : ∀ l w, φ l w = f l 0 * w 0 + f l 1 * w 1 + f l 2 * w 2 := fun l w => by
    simp [φ, Fin.sum_univ_three]
  let L : Y → Submodule K (Fin 3 → K) := fun l => (φ l).ker
  have hL : ∀ l, finrank K (L l) = 2 := fun l => by
    have h0 : φ l ≠ 0 := fun h0 => hf l <| by
      ext i
      have := hφ l (Pi.single i 1)
      rw [h0] at this
      fin_cases i <;> simpa using this.symm
    have := Module.Dual.finrank_ker_add_one_of_ne_zero h0
    simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    change finrank K (φ l).ker = 2
    omega
  let π : X → Projectivization K (Fin 3 → K) := fun p => Projectivization.mk K (v p) (hv p)
  have hπ : ∀ p l, (π p).submodule ≤ L l ↔ I p l := fun p l => by
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hφ, e]
  have inj : ∀ {p q}, p ≠ q → π p ≠ π q := fun {p q} n h => by
    obtain ⟨l, h1, h2⟩ := sep p q n
    exact h2 ((hπ q l).1 (h ▸ (hπ p l).2 h1))
  have on : ∀ {p l}, I p l → (π p).submodule ≤ L l := fun {p l} => (hπ p l).2
  have injL : ∀ {l m p q}, l ≠ m → p ≠ q → I p l → I q l → I p m → L l ≠ L m :=
    fun {l m p q} n pq h1 h2 h3 h => n (j.line pq h1 h2 h3 ((hπ q m).1 (h ▸ on h2)))
  obtain ⟨l1, l2, l3⟩ := F.lines_ne j
  have d := Desargues.desargues (hL F.a) (hL F.b) (hL F.c)
    (injL l1 hA.1 F.onA.1 F.onA.2.1 F.onB.1) (injL l2 hB.1 F.onB.1 F.onB.2.1 F.onC.1)
    (injL l3 hC.1 F.onC.1 F.onC.2.1 F.onA.1)
    (on F.onA.1) (on F.onB.1) (on F.onC.1) (on F.onA.2.1) (on F.onA.2.2) (on F.onB.2.1)
    (on F.onB.2.2) (on F.onC.2.1) (on F.onC.2.2) (inj hA.1) (inj hA.2.1) (inj hA.2.2) (inj hB.1)
    (inj hB.2.1) (inj hB.2.2) (inj hC.1) (inj hC.2.1) (inj hC.2.2)
  -- the line through two points is spanned by them
  have sp : ∀ {p q r l}, p ≠ q → I p l → I q l → I r l →
      (π r).submodule ≤ (π p).submodule ⊔ (π q).submodule := fun {p q r l} n h1 h2 h3 =>
    CrossRatio.eq_sup (hL l) (on h1) (on h2) (inj n) ▸ on h3
  obtain ⟨M, hM, mP, mQ, mR⟩ := d.2.2.2.2 (π F.Q) (π F.R) (π F.P)
    (sp (F.corners_ne).1 F.onAB.1 F.onAB.2.1 F.onAB.2.2)
    (sp (F.corners_ne).2 F.onAB'.1 F.onAB'.2.1 F.onAB'.2.2)
    (sp (F.rot.corners_ne).1 F.onBC.1 F.onBC.2.1 F.onBC.2.2)
    (sp (F.rot.corners_ne).2 F.onBC'.1 F.onBC'.2.1 F.onBC'.2.2)
    (sp (F.rot.rot.corners_ne).1 F.onCA.1 F.onCA.2.1 F.onCA.2.2)
    (sp (F.rot.rot.corners_ne).2 F.onCA'.1 F.onCA'.2.1 F.onCA'.2.2)
  by_cases n : F.P = F.Q
  · obtain ⟨l, h1, h2⟩ := j.common F.P F.R F.onAB.2.2
    exact ⟨l, h1, n ▸ h1, h2⟩
  · obtain ⟨l, h1, h2⟩ := (j _ _ n).exists
    refine ⟨l, h1, h2, (hπ _ _).1 ?_⟩
    rw [CrossRatio.eq_sup (hL l) (on h1) (on h2) (inj n), ← CrossRatio.eq_sup hM mR mP (inj n)]
    exact mQ

end Figures

/-! ### What a broken figure shows -/

/-- The corners of the figure in the reading `dev.geo.projective.moulton.half-of-glass`, moved to the
right by `t`. For `t = 0` it does not close: `R = (1, 3)` has `x > 0`, and nine points have `x ≤ 0`. For
`t = -2` all points have `x ≤ 0`, and it closes. -/
noncomputable def readingFigure (t : ℝ) (ht : t = 0 ∨ t = -2) : Figure Moulton.Inc where
  O := (-9 + t, 0)
  A := (-1 + t, 0)
  B := (-3 + t, 3)
  C := (-3 + t, -3)
  A' := (-5 + t, 0)
  B' := (-5 + t, 2)
  C' := (-7 + t, -1)
  P := (-5 + t, 6)
  Q := (-3 + t, 5)
  R := (1 + t, 3)
  a := (some 0, 0)
  b := (some (1 / 2), 9 / 2 - t / 2)
  c := (some (-1 / 2), -9 / 2 + t / 2)
  ab := (some (-3 / 2), -3 / 2 + 3 * t / 2)
  bc := (none, -3 + t)
  ca := (some (3 / 2), 3 / 2 - 3 * t / 2)
  ab' := (none, -5 + t)
  bc' := (some (3 / 2), 19 / 2 - 3 * t / 2)
  ca' := (some (1 / 2), 5 / 2 - t / 2)
  onA := by rcases ht with rfl | rfl <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  onB := by rcases ht with rfl | rfl <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  onC := by rcases ht with rfl | rfl <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  onAB := by rcases ht with rfl | rfl <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  onAB' := by rcases ht with rfl | rfl <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  onBC := by rcases ht with rfl | rfl <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  onBC' := by rcases ht with rfl | rfl <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  onCA := by rcases ht with rfl | rfl <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  onCA' := by rcases ht with rfl | rfl <;> norm_num [Moulton.Inc, Moulton.g, Moulton.bend]
  neAB := by simp
  neBC := by simp
  neCA := by norm_num
  triangle := by
    rintro ⟨⟨_ | m, b⟩, h⟩ <;> rcases ht with rfl | rfl <;>
      norm_num [Moulton.Inc, Moulton.g, Moulton.bend] at h <;> grind
  triangle' := by
    rintro ⟨⟨_ | m, b⟩, h⟩ <;> rcases ht with rfl | rfl <;>
      norm_num [Moulton.Inc, Moulton.g, Moulton.bend] at h <;> grind

theorem reading_fails : ¬ (readingFigure 0 (Or.inl rfl)).Closes := by
  rintro ⟨l, h1, h2, h3⟩
  have ne : (readingFigure 0 (Or.inl rfl)).P ≠ (readingFigure 0 (Or.inl rfl)).Q := by
    norm_num [readingFigure]
  obtain rfl := (Moulton.join _ _ ne).unique (y₂ := (some (-1 / 2), 7 / 2)) ⟨h1, h2⟩
    (by norm_num [readingFigure, Moulton.Inc, Moulton.g, Moulton.bend])
  norm_num [readingFigure, Moulton.Inc, Moulton.g, Moulton.bend] at h3

theorem reading_closes : (readingFigure (-2) (Or.inr rfl)).Closes :=
  ⟨(some (-1 / 2), 5 / 2), by norm_num [readingFigure, Moulton.Inc, Moulton.g, Moulton.bend]⟩

/-- The usual line with the same name: `x = c`, or `y = b + mx` everywhere. -/
def Straight (p : ℝ × ℝ) (l : Moulton.Line) : Prop :=
  match l.1 with
  | none => p.1 = l.2
  | some m => p.2 = l.2 + m * p.1

/-- The part of a line with `x ≤ 0` is the same in both planes. -/
theorem inc_iff_straight {p : ℝ × ℝ} (hp : p.1 ≤ 0) (l : Moulton.Line) :
    Moulton.Inc p l ↔ Straight p l := by
  rcases l with ⟨_ | m, b⟩
  · rfl
  · change p.2 = b + Moulton.g m p.1 ↔ p.2 = b + m * p.1
    rw [Moulton.g, ite_eq_left hp]

/-- The points with `x ≤ 0` and the lines of the glass plane. -/
def LeftInc (p : {p : ℝ × ℝ // p.1 ≤ 0}) (l : Moulton.Line) : Prop := Moulton.Inc p.1 l

theorem left_closes (F : Figure LeftInc) : F.Closes := by
  refine F.closes_of_coordinates (K := ℝ)
    (fun p q h => Moulton.join p.1 q.1 fun e => h (Subtype.ext e)) ?_ ?_
  · rintro ⟨⟨x, y⟩, hp⟩ ⟨⟨z, w⟩, hq⟩ h
    by_cases e : x = z
    · refine ⟨(some 0, y), ?_, fun h' => h ?_⟩
      · simp [LeftInc, Moulton.Inc, Moulton.g, Moulton.bend]
      · simp [LeftInc, Moulton.Inc, Moulton.g, Moulton.bend] at h'
        simp [e, h']
    · exact ⟨(none, x), rfl, fun h' => e (Eq.symm h')⟩
  · refine ⟨fun p => ![1, p.1.1, p.1.2], fun l => match l.1 with
      | none => ![-l.2, 1, 0]
      | some m => ![-l.2, -m, 1], fun p h => ?_, ?_, ?_⟩
    · simpa using congrFun h 0
    · rintro ⟨_ | m, b⟩ h
      · simpa using congrFun h 1
      · simpa using congrFun h 2
    · rintro p ⟨_ | m, b⟩
      · rw [LeftInc, inc_iff_straight p.2]
        simp only [Straight, Matrix.cons_val]
        constructor <;> intro h <;> linarith
      · rw [LeftInc, inc_iff_straight p.2]
        simp only [Straight, Matrix.cons_val]
        constructor <;> intro h <;> linarith

/-- Drill `dev.geo.projective.moulton.half-of-glass/all-on-the-left`. Every figure of Desargues in the
glass plane whose ten points have `x ≤ 0` closes: a line of the glass plane contains `P`, `Q` and `R`
(option 0). There is such a figure with ten different points, so "never" and "it depends" are wrong. The
part of a line with `x ≤ 0` is the same part of the usual line with the same slope and height, and for
every usual line there is such a line of the glass plane. The condition is needed: in a figure with nine
points where `x ≤ 0` and one point `(1, 3)` the three points are not on a line. -/
theorem all_on_the_left :
    (∀ F : Figure Moulton.Inc, (∀ p ∈ F.points, p.1 ≤ 0) → F.Closes) ∧
    (∃ F : Figure Moulton.Inc, (∀ p ∈ F.points, p.1 ≤ 0) ∧ F.points.Nodup ∧ F.Closes) ∧
    (∀ p : ℝ × ℝ, p.1 ≤ 0 → ∀ l, Moulton.Inc p l ↔ Straight p l) ∧
    ∃ F : Figure Moulton.Inc, F.points.Nodup ∧ (∀ p ∈ F.points, p ≠ F.R → p.1 ≤ 0) ∧
      F.R = (1, 3) ∧ ¬ F.Closes := by
  refine ⟨fun F h => ?_, ⟨readingFigure (-2) (Or.inr rfl), ?_, ?_, reading_closes⟩,
    fun p hp l => inc_iff_straight hp l, ⟨readingFigure 0 (Or.inl rfl), ?_, ?_, ?_, reading_fails⟩⟩
  · simp only [Figure.points, List.forall_mem_cons] at h
    obtain ⟨hO, hA, hB, hC, hA', hB', hC', hP, hQ, hR, -⟩ := h
    let G : Figure LeftInc :=
      ⟨⟨_, hO⟩, ⟨_, hA⟩, ⟨_, hB⟩, ⟨_, hC⟩, ⟨_, hA'⟩, ⟨_, hB'⟩, ⟨_, hC'⟩, ⟨_, hP⟩, ⟨_, hQ⟩, ⟨_, hR⟩,
        F.a, F.b, F.c, F.ab, F.bc, F.ca, F.ab', F.bc', F.ca', F.onA, F.onB, F.onC, F.onAB, F.onAB',
        F.onBC, F.onBC', F.onCA, F.onCA', F.neAB, F.neBC, F.neCA, F.triangle, F.triangle'⟩
    exact left_closes G
  · norm_num [Figure.points, readingFigure]
  · norm_num [Figure.points, readingFigure]
  · norm_num [Figure.points, readingFigure]
  · norm_num [Figure.points, readingFigure]
  · norm_num [readingFigure]

/-- A projective plane: two points have exactly one line, two lines have exactly one common point, and
there are four points, no three of them on a line. -/
structure IsPlane {X Y : Type*} (I : X → Y → Prop) : Prop where
  join : ∀ p q, p ≠ q → ∃! l, I p l ∧ I q l
  meet : ∀ l m, l ≠ m → ∃! p, I p l ∧ I p m
  four : ∃ a b c d, Lessons.ProjectivePlanes.Order.Frame I a b c d

theorem IsPlane.sep {X Y : Type*} {I : X → Y → Prop} (h : IsPlane I) (p q : X) (n : p ≠ q) :
    ∃ l, I p l ∧ ¬ I q l := by
  by_contra! H
  obtain ⟨l, ⟨hp, hq⟩, u⟩ := h.join p q n
  have all : ∀ x, I x l := fun x => by
    by_cases e : x = p
    · exact e ▸ hp
    · obtain ⟨m, ⟨h1, h2⟩, -⟩ := h.join x p e
      exact u m ⟨h2, H m h2⟩ ▸ h1
  obtain ⟨a, b, c, d, -, -, -, -, -, -, t⟩ := h.four
  exact (t l).1 ⟨all a, all b, all c⟩

/-- In a projective plane whose points have coordinates from a field, every figure closes. -/
theorem IsPlane.closes {X Y : Type*} {I : X → Y → Prop} (h : IsPlane I) {K : Type*} [Field K]
    (hK : HasCoordinates K I) (F : Figure I) : F.Closes :=
  F.closes_of_coordinates h.join h.sep hK

section Completed
variable {P L : Type*} {I : P → L → Prop}

/-- An affine plane with its points at infinity is a projective plane. -/
theorem completed_isPlane (h : Completion.Play I) (j : Completion.Join I) {a b c : P} (ab : a ≠ b)
    (bc : b ≠ c) (ac : a ≠ c) (t : Completion.Tri I a b c) : IsPlane (Completion.inc h) := by
  obtain ⟨-, h1, h2, d, ad, bd, cd, t1, t2, t3, t4⟩ := Completion.certificate h j a b c ab bc ac t
  refine ⟨h1, h2, .inl a, .inl b, .inl c, .inl d, ?_⟩
  refine ⟨by simpa, by simpa, by simpa, by simpa, by simpa, by simpa, fun l => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun x => t1 l x.1 x.2.1 x.2.2
  · exact fun x => t2 l x.1 x.2.1 x.2.2
  · exact fun x => t4 l x.1 x.2.1 x.2.2
  · exact fun x => t3 l x.1 x.2.1 x.2.2

/-- A figure of an affine plane, seen in its projective plane. -/
def Figure.completed (h : Completion.Play I) (F : Figure I) : Figure (Completion.inc h) :=
  ⟨.inl F.O, .inl F.A, .inl F.B, .inl F.C, .inl F.A', .inl F.B', .inl F.C', .inl F.P, .inl F.Q,
    .inl F.R, some F.a, some F.b, some F.c, some F.ab, some F.bc, some F.ca, some F.ab', some F.bc',
    some F.ca', F.onA, F.onB, F.onC, F.onAB, F.onAB', F.onBC, F.onBC', F.onCA, F.onCA',
    by simpa using F.neAB, by simpa using F.neBC, by simpa using F.neCA,
    by rintro ⟨_ | l, h⟩; exacts [h.1, F.triangle ⟨l, h⟩],
    by rintro ⟨_ | l, h⟩; exacts [h.1, F.triangle' ⟨l, h⟩]⟩

/-- It closes there exactly when it closes in the affine plane. -/
theorem Figure.completed_closes (h : Completion.Play I) (F : Figure I) :
    (F.completed h).Closes ↔ F.Closes := by
  constructor
  · rintro ⟨_ | l, h⟩
    exacts [h.1.elim, ⟨l, h⟩]
  · rintro ⟨l, h⟩
    exact ⟨some l, h⟩

end Completed

/-- The glass plane with its points at infinity. -/
def glass : (ℝ × ℝ) ⊕ Completion.D (I := Moulton.Inc) (fun l p => Moulton.parallel p l) →
    Option Moulton.Line → Prop :=
  Completion.inc (I := Moulton.Inc) (fun l p => Moulton.parallel p l)

theorem glass_isPlane : IsPlane glass :=
  completed_isPlane _ Moulton.join (a := (0, 0)) (b := (1, 0)) (c := (0, 1)) (by simp) (by simp)
    (by simp) fun l h1 h2 h3 => Moulton.triangle ⟨l, h1, h2, h3⟩

/-! A finite plane in which a figure does not close. The numbers are the pairs `(a, b)` modulo `3`, read as
`a + bi` with `i² = -1`. They are added as usual. The product of `m` and `x` is the usual one if `m` is a
square, and the usual one of `m` and `a - bi` for `x = a + bi` if `m` is not a square. -/

/-- The nine numbers. -/
abbrev Nine : Type := ZMod 3 × ZMod 3

/-- The changed product. The squares among the nine numbers are those with `a = 0` or `b = 0`. -/
def mul9 (m x : Nine) : Nine :=
  if m.1 * m.2 = 0 then (m.1 * x.1 - m.2 * x.2, m.1 * x.2 + m.2 * x.1)
  else (m.1 * x.1 + m.2 * x.2, m.2 * x.1 - m.1 * x.2)

/-- The plane has the `81` points `(x, y)` with coordinates from the nine numbers, and the lines `x = c`
and `y = mx + b`, with the changed product. -/
def NineInc (p : Nine × Nine) (l : Option Nine × Nine) : Prop :=
  match l.1 with
  | none => p.1 = l.2
  | some m => p.2 = l.2 + mul9 m p.1

instance (p : Nine × Nine) (l : Option Nine × Nine) : Decidable (NineInc p l) := by
  unfold NineInc; split <;> infer_instance

theorem mul9_sub (m x z : Nine) : mul9 m (x - z) = mul9 m x - mul9 m z := by
  unfold mul9
  split_ifs <;> ext <;> simp <;> ring

theorem mul9_solve : ∀ x : Nine, x ≠ 0 → ∀ y, ∃ m, mul9 m x = y ∧ ∀ k, mul9 k x = y → k = m := by
  decide +kernel

theorem mul9_meet : ∀ m k : Nine, m ≠ k → ∀ d, ∃ x, mul9 m x - mul9 k x = d := by
  decide +kernel

theorem nine_join (p q : Nine × Nine) (ne : p ≠ q) : ∃! l, NineInc p l ∧ NineInc q l := by
  obtain ⟨x, y⟩ := p
  obtain ⟨z, w⟩ := q
  by_cases e : x = z
  · subst e
    refine ⟨(none, x), ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨_ | m, b⟩ ⟨h1, h2⟩
    · exact Prod.ext rfl (Eq.symm h1)
    · change y = b + mul9 m x at h1
      change w = b + mul9 m x at h2
      exact (ne (by rw [h1, h2])).elim
  · obtain ⟨m, hm, u⟩ := mul9_solve (x - z) (sub_ne_zero.2 e) (y - w)
    rw [mul9_sub] at hm
    refine ⟨(some m, y - mul9 m x), ⟨(sub_add_cancel _ _).symm, ?_⟩, ?_⟩
    · change w = y - mul9 m x + mul9 m z
      linear_combination (norm := abel) hm
    · rintro ⟨_ | k, b⟩ ⟨h1, h2⟩
      · exact absurd (Eq.trans h1 (Eq.symm h2)) e
      · change y = b + mul9 k x at h1
        change w = b + mul9 k z at h2
        obtain rfl := u k (by rw [mul9_sub, h1, h2]; abel)
        rw [h1, add_sub_cancel_right]

theorem nine_same (l k : Option Nine × Nine) (h : Completion.Dis NineInc l k) : l.1 = k.1 := by
  rcases l with ⟨_ | m, b⟩ <;> rcases k with ⟨_ | t, d⟩
  · rfl
  · exact (h (b, d + mul9 t b) rfl rfl).elim
  · exact (h (d, b + mul9 m d) rfl rfl).elim
  · by_contra n
    obtain ⟨x, hx⟩ := mul9_meet m t (fun e => n (congrArg some e)) (d - b)
    refine h (x, b + mul9 m x) rfl ?_
    change b + mul9 m x = d + mul9 t x
    linear_combination (norm := abel) hx

theorem nine_play : Completion.Play NineInc := by
  rintro ⟨_ | m, b⟩ p off
  · refine ⟨(none, p.1), ⟨rfl, fun x a c => off (Eq.trans (Eq.symm a) c)⟩, ?_⟩
    rintro ⟨d, y⟩ ⟨e, h⟩
    obtain rfl : d = none := nine_same _ _ h
    exact Prod.ext rfl (Eq.symm e)
  · refine ⟨(some m, p.2 - mul9 m p.1), ⟨(sub_add_cancel _ _).symm, fun x a c => off ?_⟩, ?_⟩
    · change x.2 = p.2 - mul9 m p.1 + mul9 m x.1 at a
      change x.2 = b + mul9 m x.1 at c
      change p.2 = b + mul9 m p.1
      linear_combination (norm := abel) c - a
    · rintro ⟨d, y⟩ ⟨e, h⟩
      obtain rfl : d = some m := nine_same _ _ h
      change p.2 = y + mul9 m p.1 at e
      rw [e, add_sub_cancel_right]

/-- A figure of Desargues in this plane. -/
def nineFigure : Figure NineInc where
  O := ((0, 0), (0, 0))
  A := ((0, 1), (2, 2))
  B := ((2, 2), (0, 0))
  C := ((0, 0), (2, 2))
  A' := ((1, 1), (0, 1))
  B' := ((0, 1), (0, 0))
  C' := ((0, 0), (1, 1))
  P := ((1, 0), (1, 1))
  Q := ((2, 0), (0, 2))
  R := ((1, 0), (2, 2))
  a := (some (1, 2), (0, 0))
  b := (some (0, 0), (0, 0))
  c := (none, (0, 0))
  ab := (some (0, 2), (1, 2))
  bc := (some (2, 0), (2, 2))
  ca := (some (0, 0), (2, 2))
  ab' := (some (0, 1), (1, 0))
  bc' := (some (1, 2), (1, 1))
  ca' := (some (1, 1), (1, 1))
  onA := by decide
  onB := by decide
  onC := by decide
  onAB := by decide
  onAB' := by decide
  onBC := by decide
  onBC' := by decide
  onCA := by decide
  onCA' := by decide
  neAB := by decide
  neBC := by decide
  neCA := by decide
  triangle := by decide +kernel
  triangle' := by decide +kernel

theorem nine_fails : ¬ nineFigure.Closes := by unfold Figure.Closes; decide +kernel

theorem nine_isPlane : IsPlane (Completion.inc nine_play) :=
  completed_isPlane _ nine_join (a := ((0, 0), (0, 0))) (b := ((1, 0), (0, 0)))
    (c := ((0, 0), (1, 0))) (by decide) (by decide) (by decide)
    (by unfold Completion.Tri; decide +kernel)

/-- The completed plane has `91` points and `91` lines. -/
theorem nine_card : Nat.card ((Nine × Nine) ⊕ Completion.D nine_play) = 91 ∧
    Nat.card (Option (Option Nine × Nine)) = 91 := by
  have hL : Nat.card (Option (Option Nine × Nine)) = 91 := by
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have : Finite (Completion.D nine_play) := Quotient.finite _
  have ext : Function.Injective fun l => {p | Completion.inc nine_play p l} := by
    have two : ∀ l : Option Nine × Nine, ∃ p q, p ≠ q ∧ NineInc p l ∧ NineInc q l := by
      rintro ⟨_ | m, b⟩
      · exact ⟨(b, 0), (b, 1), by simp, rfl, rfl⟩
      · exact ⟨(0, b + mul9 m 0), (1, b + mul9 m 1), by simp, rfl, rfl⟩
    intro l k h
    have h' : ∀ p, Completion.inc nine_play p l ↔ Completion.inc nine_play p k :=
      fun p => Set.ext_iff.mp h p
    rcases l with _ | l <;> rcases k with _ | k
    · rfl
    · obtain ⟨p, -, -, hp, -⟩ := two k
      exact ((h' (.inl p)).2 hp).elim
    · obtain ⟨p, -, -, hp, -⟩ := two l
      exact ((h' (.inl p)).1 hp).elim
    · obtain ⟨p, q, n, hp, hq⟩ := two l
      exact congrArg some ((nine_join p q n).unique ⟨hp, hq⟩
        ⟨(h' (.inl p)).1 hp, (h' (.inl q)).1 hq⟩)
  obtain ⟨n, -, -, -, h1, h2⟩ := Lessons.ProjectivePlanes.Order.certificate nine_isPlane.join
    nine_isPlane.meet ext nine_isPlane.four
  exact ⟨by rw [h1, ← h2, hL], hL⟩

/-- Drill `dev.geo.projective.moulton.half-of-glass/what-follows`.
Option 2 follows: if a figure of Desargues in a projective plane does not close, then the points have no
coordinates from a field in which every line has an equation `ax + by + cz = 0`.
Option 0 does not follow, and the glass plane with its points at infinity shows it: one figure fails and
another one, with ten different points, closes.
Option 1 is false in every projective plane.
Option 3 does not follow: a projective plane with `91` points has a figure that does not close.
The last part is the reason in the explanation: over a field every figure closes. That no plane with
fewer than `91` points has such a figure is not proved here. -/
theorem what_follows :
    (∀ (X Y : Type*) (I : X → Y → Prop), IsPlane I → (∃ F : Figure I, ¬ F.Closes) →
      ∀ (K : Type*) [Field K], ¬ HasCoordinates K I) ∧
    (IsPlane glass ∧ (∃ F : Figure glass, F.points.Nodup ∧ ¬ F.Closes) ∧
      ∃ F : Figure glass, F.points.Nodup ∧ F.Closes) ∧
    (∀ (X Y : Type*) (I : X → Y → Prop), IsPlane I →
      ¬ ∃ p q l m, p ≠ q ∧ l ≠ m ∧ I p l ∧ I q l ∧ I p m ∧ I q m) ∧
    (∃ (X Y : Type) (I : X → Y → Prop), IsPlane I ∧ Finite X ∧ Nat.card X = 91 ∧ Nat.card Y = 91 ∧
      ∃ F : Figure I, F.points.Nodup ∧ ¬ F.Closes) ∧
    ∀ (K : Type*) [Field K] (X Y : Type*) (I : X → Y → Prop), IsPlane I → HasCoordinates K I →
      ∀ F : Figure I, F.Closes := by
  have nd : ∀ {P L : Type} {I : P → L → Prop} (h : Completion.Play I) (F : Figure I),
      F.points.Nodup → (F.completed h).points.Nodup := fun h F n =>
    n.map (f := Sum.inl) Sum.inl_injective
  refine ⟨fun X Y I h ⟨F, hF⟩ K _ c => hF (h.closes c F), ⟨glass_isPlane,
    ⟨(readingFigure 0 (Or.inl rfl)).completed _, nd _ _ ?_,
      (Figure.completed_closes _ _).not.2 reading_fails⟩,
    ⟨(readingFigure (-2) (Or.inr rfl)).completed _, nd _ _ ?_,
      (Figure.completed_closes _ _).2 reading_closes⟩⟩, ?_,
    ⟨_, _, _, nine_isPlane, Nat.finite_of_card_ne_zero (by rw [nine_card.1]; norm_num), nine_card.1,
      nine_card.2, nineFigure.completed _, nd _ _ (by decide),
      (Figure.completed_closes _ _).not.2 nine_fails⟩,
    fun K _ X Y I h c F => h.closes c F⟩
  · norm_num [Figure.points, readingFigure]
  · norm_num [Figure.points, readingFigure]
  · rintro X Y I h ⟨p, q, l, m, n, n', h1, h2, h3, h4⟩
    exact n' ((h.join p q n).unique ⟨h1, h2⟩ ⟨h3, h4⟩)

/-! ### Numbers that cannot be exchanged -/

open scoped Quaternion Affine

/-- The unit `i` of the quaternions. -/
noncomputable def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
/-- The unit `j` of the quaternions. -/
noncomputable def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
/-- The unit `k` of the quaternions. -/
noncomputable def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- The rules for the units that the drill lists. -/
theorem units_rules : (qi * qi = -1 ∧ qj * qj = -1 ∧ qk * qk = -1) ∧ (qi * qj = qk ∧ qj * qi = -qk) ∧
    (qj * qk = qi ∧ qk * qj = -qi) ∧ (qk * qi = qj ∧ qi * qk = -qj) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ext <;> simp [qi, qj, qk]

theorem units_ne : qi ≠ 0 ∧ qj ≠ 0 ∧ qk ≠ 0 ∧ qk ≠ -qk ∧ qi ≠ -qi := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · simpa [qi] using congrArg QuaternionAlgebra.imI h
  · simpa [qj] using congrArg QuaternionAlgebra.imJ h
  · simpa [qk] using congrArg QuaternionAlgebra.imK h
  · have := congrArg QuaternionAlgebra.imK h; norm_num [qk] at this
  · have := congrArg QuaternionAlgebra.imI h; norm_num [qi] at this

/-- Drill `dev.geo.projective.moulton.half-of-glass/same-direction`. Over the quaternions, with numbers
multiplied from the left, `(1, -k)` is a multiple of `(i, j)`, and `(1, k)`, `(-k, 1)`, `(j, i)` are not. The
number is `-i`, with `-i·i = 1` and `-ij = -k`, while `j·(-i) = k` from the wrong side. The multiple with
`1` in the second place is that by `-j`, namely `(k, 1)`. For option 3: only `λ = k` gives `λi = j`, and
then `λj = -i`. -/
theorem same_direction :
    ((¬ ∃ l : ℍ[ℝ], l • (qi, qj) = (1, qk)) ∧ (∃ l : ℍ[ℝ], l • (qi, qj) = (1, -qk)) ∧
      (¬ ∃ l : ℍ[ℝ], l • (qi, qj) = (-qk, 1)) ∧ ¬ ∃ l : ℍ[ℝ], l • (qi, qj) = (qj, qi)) ∧
    ((∀ l, l * qi = 1 ↔ l = -qi) ∧ -qi • (qi, qj) = (1, -(qi * qj)) ∧ -(qi * qj) = -qk ∧
      qj * -qi = qk) ∧
    ((∀ l, l * qj = 1 ↔ l = -qj) ∧ -qj • (qi, qj) = (-(qj * qi), 1) ∧ -(qj * qi) = qk) ∧
    ((∀ l, l * qi = qj ↔ l = qk) ∧ qk * qj = -qi) := by
  obtain ⟨⟨ii, jj, kk⟩, ⟨ij, ji⟩, ⟨jk, kj⟩, ⟨ki, ik⟩⟩ := units_rules
  obtain ⟨hi, hj, -, hkk, hii⟩ := units_ne
  have e1 : ∀ l, l * qi = 1 ↔ l = -qi := fun l =>
    ⟨fun h => mul_right_cancel₀ hi (by rw [h, neg_mul, ii, neg_neg]),
      fun h => by rw [h, neg_mul, ii, neg_neg]⟩
  have e2 : ∀ l, l * qj = 1 ↔ l = -qj := fun l =>
    ⟨fun h => mul_right_cancel₀ hj (by rw [h, neg_mul, jj, neg_neg]),
      fun h => by rw [h, neg_mul, jj, neg_neg]⟩
  have e3 : ∀ l, l * qi = qj ↔ l = qk := fun l =>
    ⟨fun h => mul_right_cancel₀ hi (by rw [h, ki]), fun h => by rw [h, ki]⟩
  have sm : ∀ l x y : ℍ[ℝ], l • (qi, qj) = (x, y) ↔ l * qi = x ∧ l * qj = y := fun l x y => by
    rw [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, smul_eq_mul]
  simp only [sm, e1, e2, e3]
  refine ⟨⟨?_, ⟨-qi, rfl, by rw [neg_mul, ij]⟩, ?_, ?_⟩, ⟨fun _ => trivial, ⟨trivial, neg_mul _ _⟩,
    by rw [ij], by rw [mul_neg, ji, neg_neg]⟩, ⟨fun _ => trivial, ⟨neg_mul _ _, trivial⟩,
    by rw [ji, neg_neg]⟩, fun _ => trivial, kj⟩
  · rintro ⟨_, rfl, h⟩
    rw [neg_mul, ij] at h
    exact hkk h.symm
  · rintro ⟨_, h, rfl⟩
    rw [neg_mul, ji, neg_neg] at h
    exact hkk h
  · rintro ⟨_, rfl, h⟩
    rw [kj] at h
    exact hii h.symm

/-- For two numbers different from `0`, the options 0 and 3 of the next drill say that they can be
exchanged. -/
theorem laws (D : Type*) [DivisionRing D] (l m : D) (hl : l ≠ 0) (hm : m ≠ 0) :
    (l • (m • (![1, 0] : Fin 2 → D)) = m • (l • (![1, 0] : Fin 2 → D)) ↔ l * m = m * l) ∧
    ((l * m)⁻¹ = l⁻¹ * m⁻¹ ↔ l * m = m * l) ∧
    (l * m)⁻¹ = m⁻¹ * l⁻¹ ∧ l * m * m⁻¹ * l⁻¹ = 1 := by
  refine ⟨?_, ?_, mul_inv_rev l m, by rw [mul_inv_cancel_right₀ hm, mul_inv_cancel₀ hl]⟩
  · constructor
    · intro h; simpa using congrFun h 0
    · intro h; rw [smul_smul, smul_smul, h]
  · rw [← mul_inv_rev, inv_inj]

/-- Drill `dev.geo.projective.moulton.half-of-glass/which-laws-can-fail`. The vectors have coordinates
from a division ring `D`, one for each element of `ι`.
Options 1, 2 and 4 hold for all numbers and vectors over every division ring.
Options 0 and 3 fail for the quaternions `i` and `j`, option 0 with the vector `(1, 0)`.
In general option 0 for `(1, 0)` says `λμ = μλ`, and option 3 says the same. The inverse of `λμ` is always
`μ⁻¹λ⁻¹`. -/
theorem which_laws_can_fail :
    ((∀ (D ι : Type*) [DivisionRing D] (l m : D) (a b : ι → D), l ≠ 0 → m ≠ 0 →
        l • (a + b) = l • a + l • b ∧ (l + m) • a = m • a + l • a ∧ (l • a = 0 → a = 0)) ∧
      ((qi ≠ 0 ∧ qj ≠ 0) ∧
        qi • (qj • (![1, 0] : Fin 2 → ℍ[ℝ])) ≠ qj • (qi • (![1, 0] : Fin 2 → ℍ[ℝ])) ∧
        (qi * qj)⁻¹ ≠ qi⁻¹ * qj⁻¹)) ∧
    ∀ (D : Type*) [DivisionRing D] (l m : D), l ≠ 0 → m ≠ 0 →
      (l • (m • (![1, 0] : Fin 2 → D)) = m • (l • (![1, 0] : Fin 2 → D)) ↔ l * m = m * l) ∧
      ((l * m)⁻¹ = l⁻¹ * m⁻¹ ↔ l * m = m * l) ∧
      (l * m)⁻¹ = m⁻¹ * l⁻¹ ∧ l * m * m⁻¹ * l⁻¹ = 1 := by
  refine ⟨⟨fun D ι _ l m a b hl _ => ⟨smul_add l a b, by rw [add_smul, add_comm],
    fun h => (smul_eq_zero.1 h).resolve_left hl⟩, ⟨units_ne.1, units_ne.2.1⟩, ?_⟩, laws⟩
  have ne : qi * qj ≠ qj * qi := by
    rw [units_rules.2.1.1, units_rules.2.1.2]; exact units_ne.2.2.2.1
  obtain ⟨h1, h2, -⟩ := laws ℍ[ℝ] qi qj units_ne.1 units_ne.2.1
  exact ⟨h1.not.2 ne, h2.not.2 ne⟩

/-- Two lines are parallel if the difference of two points of the one is a multiple of that of the
other. -/
theorem par_iff {p q r s : ℝ × ℝ} :
    line[ℝ, p, q] ∥ line[ℝ, r, s] ↔ ∃ z : ℝˣ, z • (q - p) = s - r := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev ℝ,
    vectorSpan_pair_rev ℝ, vsub_eq_sub, vsub_eq_sub, Submodule.span_singleton_eq_span_singleton]

/-- Drill `dev.geo.projective.moulton.half-of-glass/close-the-figure`. The two pairs of lines are parallel
exactly for `b' = 3` and `a' = 6`, and then `AC'` and `CA'` are parallel, too. The stretching from `0` by `3`
sends `B` to `C` and `C'` to `B'`, that by `2` sends `A` to `B` and `B'` to `A'`; and `A` to `C` and `C'` to
`A'` is a multiplication by `6 = 3 · 2 = 2 · 3`. -/
theorem close_the_figure :
    let A : ℝ × ℝ := (1, 0)
    let B : ℝ × ℝ := (2, 0)
    let C : ℝ × ℝ := (6, 0)
    let C' : ℝ × ℝ := (0, 1)
    (∀ b a : ℝ, (line[ℝ, B, C'] ∥ line[ℝ, C, (0, b)] ∧ line[ℝ, A, (0, b)] ∥ line[ℝ, B, (0, a)]) ↔
      b = 3 ∧ a = 6) ∧
    line[ℝ, A, C'] ∥ line[ℝ, C, (0, 6)] ∧
    ((3 : ℝ) • B = C ∧ (3 : ℝ) • C' = (0, 3)) ∧ ((2 : ℝ) • A = B ∧ (2 : ℝ) • ((0, 3) : ℝ × ℝ) = (0, 6)) ∧
    ((3 * 2 : ℝ) • A = C ∧ (2 * 3 : ℝ) • C' = (0, 6)) := by
  intro A B C C'
  refine ⟨fun b a => ?_, ?_, ?_, ?_, ?_⟩
  · rw [par_iff, par_iff]
    constructor
    · rintro ⟨⟨z, hz⟩, w, hw⟩
      simp [A, B, C, C', Units.smul_def] at hz hw
      have : (z : ℝ) = 3 := by linarith [hz.1]
      have hb : b = 3 := by rw [← hz.2, this]
      rw [hw.1, hb] at hw
      exact ⟨hb, by linarith [hw.2]⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨Units.mk0 3 (by norm_num), ?_⟩, Units.mk0 2 (by norm_num), ?_⟩ <;>
        norm_num [A, B, C, C', Units.smul_def]
  · exact par_iff.2 ⟨Units.mk0 6 (by norm_num), by norm_num [A, C, C', Units.smul_def]⟩
  all_goals norm_num [A, B, C, C']

/-! ### Where one and one is zero -/

section Quadrangle
variable {K : Type*} [DivisionRing K]
open Module

/-- The points of the projective plane over `K`. -/
abbrev PPoint (K : Type*) [DivisionRing K] : Type _ := Projectivization K (Fin 3 → K)

/-- The lines of the projective plane over `K`: the subspaces of `K³` of dimension `2`. -/
abbrev PLine (K : Type*) [DivisionRing K] : Type _ :=
  {L : Submodule K (Fin 3 → K) // finrank K L = 2}

/-- The point `p`, a subspace of dimension `1`, lies on the line `l`. -/
def POn (p : PPoint K) (l : PLine K) : Prop := p.submodule ≤ l.1

/-- `x` is a common point of the line through `a` and `b` and the line through `c` and `d`. -/
def Diagonal {X Y : Type*} (I : X → Y → Prop) (a b c d x : X) : Prop :=
  ∃ l m, (I a l ∧ I b l ∧ I x l) ∧ I c m ∧ I d m ∧ I x m

/-- Four points `a, b, c, d`, no three on a line, and their three diagonal points: `x` for the pairs
`ab` and `cd`, `y` for `ac` and `bd`, and `z` for `ad` and `bc`. -/
def FourPoints {X Y : Type*} (I : X → Y → Prop) (a b c d x y z : X) : Prop :=
  Lessons.ProjectivePlanes.Order.Frame I a b c d ∧ Diagonal I a b c d x ∧ Diagonal I a c b d y ∧
    Diagonal I a d b c z

theorem pOn_rep {p : PPoint K} {l : PLine K} : POn p l ↔ p.rep ∈ l.1 := by
  rw [POn, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]

theorem pOn_mk {v : Fin 3 → K} (hv : v ≠ 0) {l : PLine K} :
    POn (Projectivization.mk K v hv) l ↔ v ∈ l.1 := by
  rw [POn, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

theorem rep_pair {p q : PPoint K} (h : p ≠ q) : LinearIndependent K ![p.rep, q.rep] := by
  rw [LinearIndependent.pair_iff' p.rep_ne_zero]
  intro s hs
  apply h
  rw [← p.mk_rep, ← q.mk_rep]
  exact ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨s, hs⟩).symm

theorem finrank_pair {p q : PPoint K} (h : p ≠ q) :
    finrank K (Submodule.span K {p.rep, q.rep}) = 2 := by
  have := finrank_span_eq_card (rep_pair h)
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at this

/-- The line through two points. -/
noncomputable def joinLine {p q : PPoint K} (h : p ≠ q) : PLine K := ⟨_, finrank_pair h⟩

theorem on_joinLine {p q r : PPoint K} (h : p ≠ q) :
    POn r (joinLine h) ↔ ∃ s t : K, s • p.rep + t • q.rep = r.rep := by
  rw [pOn_rep, joinLine, Submodule.mem_span_pair]

theorem on_line {p q r : PPoint K} (h : p ≠ q) {l : PLine K} (hp : POn p l) (hq : POn q l)
    (hr : POn r l) : ∃ s t : K, s • p.rep + t • q.rep = r.rep := by
  have : Submodule.span K {p.rep, q.rep} = l.1 := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((finrank_pair h).trans l.2.symm)
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    exacts [pOn_rep.1 hp, pOn_rep.1 hq]
  rw [← Submodule.mem_span_pair, this]
  exact pOn_rep.1 hr

/-- Three points that are not on a line have linearly independent vectors. -/
theorem rep_triple {a b c : PPoint K} (h : a ≠ b) (t : ¬ ∃ l : PLine K, POn a l ∧ POn b l ∧ POn c l)
    (r s u : K) (e : r • a.rep + s • b.rep + u • c.rep = 0) : r = 0 ∧ s = 0 ∧ u = 0 := by
  have hu : u = 0 := by
    by_contra hu
    refine t ⟨joinLine h, (on_joinLine h).2 ⟨1, 0, by simp⟩, (on_joinLine h).2 ⟨0, 1, by simp⟩,
      (on_joinLine h).2 ⟨-(u⁻¹ * r), -(u⁻¹ * s), ?_⟩⟩
    have e' : r • a.rep + s • b.rep = -(u • c.rep) := eq_neg_of_add_eq_zero_left e
    rw [neg_smul, neg_smul, ← neg_add, mul_smul, mul_smul, ← smul_add, e', smul_neg, neg_neg,
      smul_smul, inv_mul_cancel₀ hu, one_smul]
  subst hu
  rw [zero_smul, add_zero] at e
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (rep_pair h) r s e
  exact ⟨h1, h2, rfl⟩

/-- If `d = ra + sb + uc`, the common point of `ab` and `cd` belongs to `ra + sb`. -/
theorem diagonal_rep {a b c d x : PPoint K} (hab : a ≠ b) (hcd : c ≠ d)
    (ind : ∀ r s u : K, r • a.rep + s • b.rep + u • c.rep = 0 → r = 0 ∧ s = 0 ∧ u = 0) {r s u : K}
    (hd : d.rep = r • a.rep + s • b.rep + u • c.rep) (hx : Diagonal POn a b c d x) :
    ∃ t : K, t ≠ 0 ∧ x.rep = t • (r • a.rep + s • b.rep) := by
  obtain ⟨l, m, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := hx
  obtain ⟨α, β, e⟩ := on_line hab h1 h2 h3
  obtain ⟨γ, δ, e'⟩ := on_line hcd h4 h5 h6
  have key : (α - δ * r) • a.rep + (β - δ * s) • b.rep + (-(γ + δ * u)) • c.rep = 0 := by
    have : α • a.rep + β • b.rep = γ • c.rep + δ • (r • a.rep + s • b.rep + u • c.rep) := by
      rw [e, ← hd, e']
    simp only [sub_smul, neg_smul, add_smul, mul_smul, smul_add] at this ⊢
    linear_combination (norm := abel) this
  obtain ⟨h7, h8, -⟩ := ind _ _ _ key
  have ex : x.rep = δ • (r • a.rep + s • b.rep) := by
    rw [← e, sub_eq_zero.1 h7, sub_eq_zero.1 h8, smul_add, smul_smul, smul_smul]
  refine ⟨δ, ?_, ex⟩
  rintro rfl
  exact x.rep_ne_zero (by rw [ex, zero_smul])

theorem on_iff_of_rep {x : PPoint K} {t : K} {v : Fin 3 → K} (ht : t ≠ 0) (h : x.rep = t • v)
    (l : PLine K) : POn x l ↔ v ∈ l.1 := by
  rw [pOn_rep, h, Submodule.smul_mem_iff _ ht]

/-- The three diagonal points of four points, no three on a line, in the projective plane over a
division ring lie on one line exactly if `1 + 1 = 0`. -/
theorem diagonals_iff {a b c d x y z : PPoint K} (h : FourPoints POn a b c d x y z) :
    (∃ l, POn x l ∧ POn y l ∧ POn z l) ↔ (1 : K) + 1 = 0 := by
  obtain ⟨⟨ab, ac, ad, bc, bd, cd, t⟩, hx, hy, l, m, hz, hz'⟩ := h
  have ind := rep_triple ab (fun ⟨l, h⟩ => (t l).1 h)
  have li : LinearIndependent K ![a.rep, b.rep, c.rep] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨h0, h1, h2⟩ := ind (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
    intro i; fin_cases i <;> assumption
  have top := li.span_eq_top_of_card_eq_finrank' (by simp)
  have hd : d.rep ∈ Submodule.span K {a.rep, b.rep, c.rep} := by
    have e : Set.range ![a.rep, b.rep, c.rep] = {a.rep, b.rep, c.rep} := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
        Set.union_empty, Set.singleton_union, Set.singleton_union]
    rw [← e, top]; trivial
  obtain ⟨r, s, u, hd⟩ := Submodule.mem_span_triple.1 hd
  have hr : r ≠ 0 := by
    rintro rfl
    refine (t (joinLine bc)).2.2.2 ⟨(on_joinLine bc).2 ⟨1, 0, by simp⟩,
      (on_joinLine bc).2 ⟨0, 1, by simp⟩, (on_joinLine bc).2 ⟨s, u, by simpa using hd⟩⟩
  have hs : s ≠ 0 := by
    rintro rfl
    refine (t (joinLine ac)).2.2.1 ⟨(on_joinLine ac).2 ⟨1, 0, by simp⟩,
      (on_joinLine ac).2 ⟨0, 1, by simp⟩, (on_joinLine ac).2 ⟨r, u, by simpa using hd⟩⟩
  have hu : u ≠ 0 := by
    rintro rfl
    refine (t (joinLine ab)).2.1 ⟨(on_joinLine ab).2 ⟨1, 0, by simp⟩,
      (on_joinLine ab).2 ⟨0, 1, by simp⟩, (on_joinLine ab).2 ⟨r, s, by simpa using hd⟩⟩
  obtain ⟨t1, n1, e1⟩ := diagonal_rep ab cd ind hd.symm hx
  obtain ⟨t2, n2, e2⟩ := diagonal_rep (r := r) (s := u) (u := s) ac bd
    (fun r s u h => by
      obtain ⟨h1, h2, h3⟩ := ind r u s (by rw [← h]; abel)
      exact ⟨h1, h3, h2⟩) (by rw [← hd]; abel) hy
  obtain ⟨t3, n3, e3⟩ := diagonal_rep (r := s) (s := u) (u := r) bc ad
    (fun r s u h => by
      obtain ⟨h1, h2, h3⟩ := ind u r s (by rw [← h]; abel)
      exact ⟨h2, h3, h1⟩) (by rw [← hd]; abel) ⟨m, l, hz', hz⟩
  simp only [on_iff_of_rep n1 e1, on_iff_of_rep n2 e2, on_iff_of_rep n3 e3]
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    by_contra n
    -- twice `sb` lies on the line
    have hb : s • b.rep ∈ l.1 := by
      rw [← Submodule.smul_mem_iff _ n, add_smul, one_smul]
      have := l.1.add_mem (l.1.sub_mem h1 h2) h3
      convert this using 1
      abel
    have ha : r • a.rep ∈ l.1 := (Submodule.add_mem_iff_left _ hb).1 h1
    have hc : u • c.rep ∈ l.1 := (Submodule.add_mem_iff_right _ ha).1 h2
    exact (t l).1 ⟨pOn_rep.2 ((Submodule.smul_mem_iff _ hr).1 ha),
      pOn_rep.2 ((Submodule.smul_mem_iff _ hs).1 hb), pOn_rep.2 ((Submodule.smul_mem_iff _ hu).1 hc)⟩
  · intro two
    have xy : x ≠ y := by
      rintro rfl
      have key : (t1 * r - t2 * r) • a.rep + (t1 * s) • b.rep + (-(t2 * u)) • c.rep = 0 := by
        have := e1.symm.trans e2
        simp only [smul_add, smul_smul] at this
        rw [sub_smul, neg_smul]
        linear_combination (norm := abel) this
      exact mul_ne_zero n1 hs (ind _ _ _ key).2.1
    have h1 := (on_iff_of_rep n1 e1 (joinLine xy)).1 ((on_joinLine xy).2 ⟨1, 0, by simp⟩)
    have h2 := (on_iff_of_rep n2 e2 (joinLine xy)).1 ((on_joinLine xy).2 ⟨0, 1, by simp⟩)
    refine ⟨joinLine xy, h1, h2, ?_⟩
    have h0 : r • a.rep + r • a.rep = 0 := by
      have : ((1 : K) + 1) • (r • a.rep) = 0 := by rw [two, zero_smul]
      rwa [add_smul, one_smul] at this
    have := (joinLine xy).1.add_mem h1 h2
    have e : r • a.rep + s • b.rep + (r • a.rep + u • c.rep) =
        r • a.rep + r • a.rep + (s • b.rep + u • c.rep) := by abel
    rwa [e, h0, zero_add] at this

/-- The line through the points of two independent vectors. -/
def spanLine (u v : Fin 3 → K) (h : LinearIndependent K ![u, v]) : PLine K :=
  ⟨Submodule.span K {u, v}, by
    have := finrank_span_eq_card h
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Fintype.card_fin] at this⟩

variable (K) in
/-- Over every division ring there are four points, no three on a line, with three diagonal points. -/
theorem exists_fourPoints : ∃ a b c d x y z : PPoint K, FourPoints POn a b c d x y z := by
  have n : ∀ v : Fin 3 → K, (∃ i, v i = 1) → v ≠ 0 := by
    rintro v ⟨i, hi⟩ rfl; simp at hi
  have ha := n ![1, 0, 0] ⟨0, rfl⟩
  have hb := n ![0, 1, 0] ⟨1, rfl⟩
  have hc := n ![0, 0, 1] ⟨2, rfl⟩
  have hd := n ![1, 1, 1] ⟨0, rfl⟩
  have hx := n ![1, 1, 0] ⟨0, rfl⟩
  have hy := n ![1, 0, 1] ⟨0, rfl⟩
  have hz := n ![0, 1, 1] ⟨1, rfl⟩
  have ne : ∀ {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0), LinearIndependent K ![u, v] →
      Projectivization.mk K u hu ≠ Projectivization.mk K v hv := fun {u v} hu hv li h => by
    obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 h
    have := LinearIndependent.pair_iff.1 li 1 (-s) (by rw [← hs]; simp)
    exact one_ne_zero this.1
  have iab : LinearIndependent K ![![(1 : K), 0, 0], ![0, 1, 0]] :=
    LinearIndependent.pair_iff.2 fun s t e => by simpa using e
  have iac : LinearIndependent K ![![(1 : K), 0, 0], ![0, 0, 1]] :=
    LinearIndependent.pair_iff.2 fun s t e => by simpa using e
  have ibc : LinearIndependent K ![![(0 : K), 1, 0], ![0, 0, 1]] :=
    LinearIndependent.pair_iff.2 fun s t e => by simpa using e
  have iad : LinearIndependent K ![![(1 : K), 0, 0], ![1, 1, 1]] :=
    LinearIndependent.pair_iff.2 fun s t e => by simp at e; grind
  have ibd : LinearIndependent K ![![(0 : K), 1, 0], ![1, 1, 1]] :=
    LinearIndependent.pair_iff.2 fun s t e => by simp at e; grind
  have icd : LinearIndependent K ![![(0 : K), 0, 1], ![1, 1, 1]] :=
    LinearIndependent.pair_iff.2 fun s t e => by simp at e; grind
  -- a subspace with the three unit vectors is not a line
  have full : ∀ l : PLine K, ![1, 0, 0] ∈ l.1 → ![0, 1, 0] ∈ l.1 → ![0, 0, 1] ∈ l.1 → False := by
    intro l h1 h2 h3
    have : l.1 = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have := l.1.add_mem (l.1.add_mem (l.1.smul_mem (v 0) h1) (l.1.smul_mem (v 1) h2))
        (l.1.smul_mem (v 2) h3)
      convert this using 1
      ext i; fin_cases i <;> simp
    have h := l.2
    rw [this, finrank_top] at h
    simp at h
  have mem : ∀ {u v w : Fin 3 → K} (h : LinearIndependent K ![u, v]) (s t : K),
      s • u + t • v = w → w ∈ (spanLine u v h).1 := fun h s t e =>
    Submodule.mem_span_pair.2 ⟨s, t, e⟩
  refine ⟨.mk K _ ha, .mk K _ hb, .mk K _ hc, .mk K _ hd, .mk K _ hx, .mk K _ hy, .mk K _ hz,
    ⟨ne ha hb iab, ne ha hc iac, ne ha hd iad, ne hb hc ibc, ne hb hd ibd, ne hc hd icd, fun l => ?_⟩,
    ⟨spanLine _ _ iab, spanLine _ _ icd, ?_⟩, ⟨spanLine _ _ iac, spanLine _ _ ibd, ?_⟩,
    ⟨spanLine _ _ iad, spanLine _ _ ibc, ?_⟩⟩
  · simp only [pOn_mk]
    refine ⟨fun h => full l h.1 h.2.1 h.2.2, fun h => full l h.1 h.2.1 ?_,
      fun h => full l h.1 ?_ h.2.1, fun h => full l ?_ h.1 h.2.1⟩
    · convert l.1.sub_mem (l.1.sub_mem h.2.2 h.1) h.2.1 using 1
      ext i; fin_cases i <;> simp
    · convert l.1.sub_mem (l.1.sub_mem h.2.2 h.1) h.2.1 using 1
      ext i; fin_cases i <;> simp
    · convert l.1.sub_mem (l.1.sub_mem h.2.2 h.1) h.2.1 using 1
      ext i; fin_cases i <;> simp
  all_goals
    simp only [pOn_mk]
    refine ⟨⟨mem _ 1 0 (by simp), mem _ 0 1 (by simp), ?_⟩, mem _ 1 0 (by simp), mem _ 0 1 (by simp),
      ?_⟩
  · exact mem _ 1 1 (by simp)
  · exact mem _ (-1) 1 (by simp)
  · exact mem _ 1 1 (by simp)
  · exact mem _ (-1) 1 (by simp)
  · exact mem _ (-1) 1 (by simp)
  · exact mem _ 1 1 (by simp)

end Quadrangle

/-- In a field with `pⁿ` elements, `p` prime, adding `1` to itself `p` times gives `0`. -/
theorem cast_prime {K : Type*} [Field K] {p n : ℕ} (h : Nat.card K = p ^ n) (hp : p.Prime) :
    (p : K) = 0 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ hp.ne_zero)
  have := Fintype.ofFinite K
  have e : ((Fintype.card K : ℕ) : K) = 0 := Nat.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, h, Nat.cast_pow] at e
  exact eq_zero_of_pow_eq_zero e

/-- In a field with `pⁿ` elements `1 + 1 = 0` exactly if `p = 2`. -/
theorem two_iff {K : Type*} [Field K] {p n : ℕ} (h : Nat.card K = p ^ n) (hp : p.Prime) :
    (1 : K) + 1 = 0 ↔ p = 2 := by
  have h0 := cast_prime h hp
  constructor
  · intro two
    by_contra ne
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two ne
    push_cast at h0
    exact one_ne_zero (α := K) (by linear_combination h0 - (k : K) * two)
  · rintro rfl
    rw [one_add_one_eq_two]; exact_mod_cast h0

/-- `1 + 1 = 0` in the fields with `2`, `4` and `8` elements. -/
theorem two_eq {K : Type*} [Field K] (h : Nat.card K = 2 ∨ Nat.card K = 4 ∨ Nat.card K = 8) :
    (1 : K) + 1 = 0 := by
  rcases h with h | h | h
  · exact (two_iff (p := 2) (n := 1) h Nat.prime_two).2 rfl
  · exact (two_iff (p := 2) (n := 2) h Nat.prime_two).2 rfl
  · exact (two_iff (p := 2) (n := 3) h Nat.prime_two).2 rfl

/-- `1 + 1 + 1 = 0` in the fields with `3` and `9` elements. -/
theorem three_eq {K : Type*} [Field K] (h : Nat.card K = 3 ∨ Nat.card K = 9) :
    (1 : K) + 1 + 1 = 0 := by
  have : ((3 : ℕ) : K) = 0 := by
    rcases h with h | h
    · exact cast_prime (n := 1) h Nat.prime_three
    · exact cast_prime (n := 2) h Nat.prime_three
  push_cast at this
  linear_combination this

/-- There is a field with `pⁿ` elements. -/
theorem exists_field (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    ∃ (K : Type) (_ : Field K), Nat.card K = p ^ n := by
  have := Fact.mk hp
  exact ⟨GaloisField p n, inferInstance, GaloisField.card p n hn⟩

/-- Drill `dev.geo.projective.moulton.half-of-glass/which-fields`. For four points of the projective plane
over a field, no three on a line, the three diagonal points lie on a line exactly if `1 + 1 = 0`. For the
fields with `2`, `4` and `8` elements this is so for all such points, for those with `3` and `9` elements
and for the rational numbers for none. Over every field there are such points, and there are fields with
these numbers of elements. In a field with `pⁿ` elements `1 + 1 = 0` exactly if `p = 2`, and with `3` or
`9` elements `1 + 1 + 1 = 0` and `1 + 1 = -1 ≠ 0`. -/
theorem which_fields :
    (∀ (K : Type*) [Field K] (a b c d x y z : PPoint K), FourPoints POn a b c d x y z →
      ((∃ l, POn x l ∧ POn y l ∧ POn z l) ↔ (1 : K) + 1 = 0) ∧
      (Nat.card K = 2 ∨ Nat.card K = 4 ∨ Nat.card K = 8 → ∃ l, POn x l ∧ POn y l ∧ POn z l) ∧
      (Nat.card K = 3 ∨ Nat.card K = 9 → ¬ ∃ l, POn x l ∧ POn y l ∧ POn z l)) ∧
    (∀ a b c d x y z : PPoint ℚ, FourPoints POn a b c d x y z →
      ¬ ∃ l, POn x l ∧ POn y l ∧ POn z l) ∧
    (∀ (K : Type*) [Field K], ∃ a b c d x y z : PPoint K, FourPoints POn a b c d x y z) ∧
    (∀ q ∈ [2, 3, 4, 8, 9], ∃ (K : Type) (_ : Field K), Nat.card K = q) ∧
    (∀ (K : Type*) [Field K] (p n : ℕ), p.Prime → Nat.card K = p ^ n → ((1 : K) + 1 = 0 ↔ p = 2)) ∧
    (1 : ℚ) + 1 ≠ 0 ∧
    ∀ (K : Type*) [Field K], Nat.card K = 3 ∨ Nat.card K = 9 →
      (1 : K) + 1 + 1 = 0 ∧ (1 : K) + 1 = -1 ∧ (-1 : K) ≠ 0 := by
  have nq : (1 : ℚ) + 1 ≠ 0 := by norm_num
  refine ⟨fun K _ a b c d x y z h => ⟨diagonals_iff h, fun q => (diagonals_iff h).2 (two_eq q),
      fun q e => ?_⟩, fun a b c d x y z h => (diagonals_iff h).not.2 nq,
    fun K _ => exists_fourPoints K, ?_, fun K _ p n hp h => two_iff h hp, nq, fun K _ h => ?_⟩
  · have two := (diagonals_iff h).1 e
    exact one_ne_zero (α := K) (by linear_combination three_eq q - two)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact exists_field 2 1 Nat.prime_two (by norm_num)
    · exact exists_field 3 1 Nat.prime_three (by norm_num)
    · exact exists_field 2 2 Nat.prime_two (by norm_num)
    · exact exists_field 2 3 Nat.prime_two (by norm_num)
    · exact exists_field 3 2 Nat.prime_three (by norm_num)
  · exact ⟨three_eq h, by linear_combination three_eq h, neg_ne_zero.2 one_ne_zero⟩

section Diagonals
variable {K : Type*} [Field K] {p q : K × K}

theorem mem_first {x : K × K} : x ∈ line[K, 0, p + q] ↔ ∃ t : K, t • (p + q) = x := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp [AffineMap.lineMap_apply]

theorem mem_second {x : K × K} : x ∈ line[K, p, q] ↔ ∃ s : K, s • (q - p) + p = x := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp [AffineMap.lineMap_apply]

theorem common_eq (li : LinearIndependent K ![p, q]) {s t : K}
    (e : t • (p + q) = s • (q - p) + p) : t = s ∧ s + s = 1 := by
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 li (t + s - 1) (t - s)
    (by linear_combination (norm := module) e)
  exact ⟨sub_eq_zero.1 h2, by linear_combination h1 - h2⟩

end Diagonals

/-- Drill `dev.geo.projective.moulton.half-of-glass/two-diagonals`. Let `1 + 1 = 0` in the field `K`, and
let `p`, `q` be linearly independent. The line through `0` and `p + q` and the line through `p` and `q` are
parallel and have no common point (option 1), so they do not meet in a point (option 0) and are not the
same line (option 2). The directions `p + q` and `q - p` are equal, and `p` is not a multiple of `p + q`.
There is such a field with four elements. Where `1 + 1 ≠ 0` the diagonals have exactly one common point,
`(p + q)/(1 + 1)`. -/
theorem two_diagonals :
    (∀ (K : Type*) [Field K] (p q : K × K), LinearIndependent K ![p, q] → (1 : K) + 1 = 0 →
      (line[K, 0, p + q] ∥ line[K, p, q] ∧ ¬ ∃ x, x ∈ line[K, 0, p + q] ∧ x ∈ line[K, p, q]) ∧
      line[K, 0, p + q] ≠ line[K, p, q] ∧
      (0 ≠ p + q ∧ p ≠ q) ∧ (-p = p ∧ q - p = p + q) ∧ ¬ ∃ t : K, t • (p + q) = p) ∧
    (∃ (K : Type) (_ : Field K), Nat.card K = 4 ∧ (1 : K) + 1 = 0) ∧
    ∀ (K : Type*) [Field K] (p q : K × K), LinearIndependent K ![p, q] → (1 : K) + 1 ≠ 0 →
      ∀ x, x ∈ line[K, 0, p + q] ∧ x ∈ line[K, p, q] ↔ x = ((1 : K) + 1)⁻¹ • (p + q) := by
  refine ⟨fun K _ p q li two => ?_, ?_, fun K _ p q li two x => ?_⟩
  · have pp : p + p = 0 := by
      have : ((1 : K) + 1) • p = 0 := by rw [two, zero_smul]
      rwa [add_smul, one_smul] at this
    have np : -p = p := neg_eq_of_add_eq_zero_left pp
    have dir : q - p = p + q := by rw [sub_eq_add_neg, np, add_comm]
    have no : ¬ ∃ x, x ∈ line[K, 0, p + q] ∧ x ∈ line[K, p, q] := by
      rintro ⟨x, h1, h2⟩
      obtain ⟨t, rfl⟩ := mem_first.1 h1
      obtain ⟨s, h⟩ := mem_second.1 h2
      have := (common_eq li h.symm).2
      exact one_ne_zero (α := K) (by linear_combination s * two - this)
    refine ⟨⟨⟨p, ?_⟩, no⟩, fun h => no ⟨0, ?_, ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨np, dir⟩, ?_⟩
    · rw [AffineSubspace.map_span, Set.image_pair]
      simp [← add_assoc, pp, Set.pair_comm]
    · exact left_mem_affineSpan_pair K _ _
    · rw [← h]; exact left_mem_affineSpan_pair K _ _
    · exact one_ne_zero (LinearIndependent.pair_iff.1 li 1 1 (by rw [one_smul, one_smul, ← h])).1
    · exact one_ne_zero (LinearIndependent.pair_iff.1 li 1 (-1) (by rw [h]; simp)).1
    · rintro ⟨t, ht⟩
      exact no ⟨p, mem_first.2 ⟨t, ht⟩, left_mem_affineSpan_pair K _ _⟩
  · obtain ⟨K, _, h⟩ := exists_field 2 2 Nat.prime_two (by norm_num)
    exact ⟨K, _, h, (two_iff h Nat.prime_two).2 rfl⟩
  · rw [mem_first, mem_second]
    constructor
    · rintro ⟨⟨t, rfl⟩, s, h⟩
      obtain ⟨rfl, h2⟩ := common_eq li h.symm
      rw [eq_inv_of_mul_eq_one_left (a := t) (b := 1 + 1) (by linear_combination h2)]
    · rintro rfl
      refine ⟨⟨_, rfl⟩, ((1 : K) + 1)⁻¹, ?_⟩
      have h : ((1 : K) + 1)⁻¹ + (1 + 1)⁻¹ = 1 := by field_simp
      linear_combination (norm := module) -(h • p)

/-- The second fact of the next drill says that `1 + 1 ≠ 0`. -/
theorem second_fact (K : Type*) [DivisionRing K] : (∃ a b c d x y z : PPoint K,
      FourPoints POn a b c d x y z ∧ ¬ ∃ l, POn x l ∧ POn y l ∧ POn z l) ↔ (1 : K) + 1 ≠ 0 := by
  constructor
  · rintro ⟨a, b, c, d, x, y, z, h, n⟩
    exact (diagonals_iff h).not.1 n
  · intro n
    obtain ⟨a, b, c, d, x, y, z, h⟩ := exists_fourPoints K
    exact ⟨a, b, c, d, x, y, z, h, (diagonals_iff h).not.2 n⟩

/-- What the drill knows of `K`: the figure of Pappus on two lines through `0` of `K²` always closes, and
the projective plane over `K` has four points, no three on a line, whose three diagonal points do not lie
on a line. -/
def Known (K : Type*) [DivisionRing K] : Prop :=
  Lessons.PlaneGeometry.Pappus.allFrames K ∧
    ∃ a b c d x y z : PPoint K, FourPoints POn a b c d x y z ∧ ¬ ∃ l, POn x l ∧ POn y l ∧ POn z l

/-- Drill `dev.geo.projective.moulton.half-of-glass/which-numbers`. Over a division ring the first fact
says that any two numbers can be exchanged, and the second that `1 + 1 ≠ 0`. The rational numbers and
every field with `5` elements satisfy both. The quaternions do not, as `ij ≠ ji`, and no field with `4`
elements does, as `1 + 1 = 0` there. Such fields exist. -/
theorem which_numbers :
    (Known ℚ ∧ ¬ Known ℍ[ℝ] ∧ (∀ (K : Type*) [Field K], Nat.card K = 4 → ¬ Known K) ∧
      ∀ (K : Type*) [Field K], Nat.card K = 5 → Known K) ∧
    (∀ (K : Type*) [DivisionRing K],
      (Lessons.PlaneGeometry.Pappus.allFrames K ↔ ∀ l m : K, l * m = m * l) ∧
      ((∃ a b c d x y z : PPoint K, FourPoints POn a b c d x y z ∧
        ¬ ∃ l, POn x l ∧ POn y l ∧ POn z l) ↔ (1 : K) + 1 ≠ 0)) ∧
    qi * qj ≠ qj * qi ∧ (∀ (K : Type*) [Field K], Nat.card K = 4 → (1 : K) + 1 = 0) ∧
    ∀ q ∈ [4, 5], ∃ (K : Type) (_ : Field K), Nat.card K = q := by
  have ne : qi * qj ≠ qj * qi := by
    rw [units_rules.2.1.1, units_rules.2.1.2]; exact units_ne.2.2.2.1
  refine ⟨⟨⟨Lessons.PlaneGeometry.Pappus.pappus.2 mul_comm, (second_fact ℚ).2 (by norm_num)⟩,
      fun h => ne (Lessons.PlaneGeometry.Pappus.pappus.1 h.1 _ _),
      fun K _ h k => (second_fact K).1 k.2 (two_eq (Or.inr (Or.inl h))),
      fun K _ h => ⟨Lessons.PlaneGeometry.Pappus.pappus.2 mul_comm, (second_fact K).2 ?_⟩⟩,
    fun K _ => ⟨Lessons.PlaneGeometry.Pappus.pappus, second_fact K⟩, ne,
    fun K _ h => two_eq (Or.inr (Or.inl h)), ?_⟩
  · rw [Ne, two_iff (p := 5) (n := 1) h Nat.prime_five]
    norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact exists_field 2 2 Nat.prime_two (by norm_num)
    · exact exists_field 5 1 Nat.prime_five (by norm_num)

end Arche.Drills.Items.HalfOfGlass
