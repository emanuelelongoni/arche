import Arche.Developments.HalfOfGlass.Claim1
import Arche.Developments.HalfOfGlass.Claim3

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.geo.projective.moulton.half-of-glass`, stated in the exercise
"Ten points, and one of them in the glass" and in the section around it.

The points and lines of the glass plane, and `Inc p l` for "`p` lies on `l`", are those of `Claim1`:
`(none, c)` is the vertical line `x = c`, and `(some m, b)` has the slope `m` where there is no glass
and enters the glass at the height `b`. `Completion.inc play` is the incidence of the projective plane
that belongs to it: its points are the points of the glass plane and the classes of parallel lines, its
lines are the lines of the glass plane and one line of all these classes. The projective plane over a
division ring `K` is `ℙ K (Fin 3 → K)`, and a line of it is a subspace of dimension 2, as in `Claim3`.
-/

namespace Arche.Developments.HalfOfGlass.Claim2

open scoped LinearAlgebra.Projectivization
open Module
open Arche.Lessons.ProjectivePlanes
open Arche.Lessons.ProjectivePlanes.Moulton (Pt Line Inc g bend)
open Arche.Developments.HalfOfGlass.Claim1 (play)

noncomputable section

/-- The point `O` of the figure. -/
def O : Pt := (-9, 0)
/-- The corner `A` of the first triangle. -/
def A : Pt := (-1, 0)
/-- The corner `A'` of the second triangle. -/
def A' : Pt := (-5, 0)
/-- The corner `B` of the first triangle. -/
def B : Pt := (-3, 3)
/-- The corner `B'` of the second triangle. -/
def B' : Pt := (-5, 2)
/-- The corner `C` of the first triangle. -/
def C : Pt := (-3, -3)
/-- The corner `C'` of the second triangle. -/
def C' : Pt := (-7, -1)
/-- The common point of `AB` and `A'B'`. -/
def P : Pt := (-5, 6)
/-- The common point of `BC` and `B'C'`. -/
def Q : Pt := (-3, 5)
/-- The common point of `CA` and `C'A'`, the only point in the glass. -/
def R : Pt := (1, 3)

/-- `l` is the only line through the points `X` and `Y`. -/
def IsLine (X Y : Pt) (l : Line) : Prop := ∀ k, Inc X k ∧ Inc Y k ↔ k = l

theorem isLine {X Y : Pt} {l : Line} (h : X ≠ Y) (hX : Inc X l) (hY : Inc Y l) : IsLine X Y l :=
  fun _ => ⟨fun hk => (Moulton.join X Y h).unique hk ⟨hX, hY⟩, fun hk => hk ▸ ⟨hX, hY⟩⟩

/-- `Z` is the only common point of two lines that have different slopes. -/
theorem common {l k : Line} (h : l.1 ≠ k.1) {Z : Pt} (hl : Inc Z l) (hk : Inc Z k) (X : Pt) :
    Inc X l ∧ Inc X k ↔ X = Z :=
  ⟨fun hX => (Claim1.meet_once h).unique hX ⟨hl, hk⟩, fun hX => hX ▸ ⟨hl, hk⟩⟩

/-- Three points are the corners of a triangle: no line contains all three. -/
def Triangle (X Y Z : Pt) : Prop := ¬ ∃ l, Inc X l ∧ Inc Y l ∧ Inc Z l

theorem triangle {X Y Z : Pt} {l : Line} (h : IsLine X Y l) (hZ : ¬ Inc Z l) : Triangle X Y Z := by
  rintro ⟨k, hX, hY, hk⟩
  exact hZ ((h k).1 ⟨hX, hY⟩ ▸ hk)

theorem line_OA : IsLine O A (some 0, 0) :=
  isLine (by norm_num [O, A]) (by norm_num [Inc, O, g]) (by norm_num [Inc, A, g])
theorem line_OB : IsLine O B (some (1 / 2), 9 / 2) :=
  isLine (by norm_num [O, B]) (by norm_num [Inc, O, g]) (by norm_num [Inc, B, g])
theorem line_OC : IsLine O C (some (-1 / 2), -9 / 2) :=
  isLine (by norm_num [O, C]) (by norm_num [Inc, O, g]) (by norm_num [Inc, C, g])
theorem line_AB : IsLine A B (some (-3 / 2), -3 / 2) :=
  isLine (by norm_num [A, B]) (by norm_num [Inc, A, g]) (by norm_num [Inc, B, g])
theorem line_AB' : IsLine A' B' (none, -5) :=
  isLine (by norm_num [A', B']) (by norm_num [Inc, A']) (by norm_num [Inc, B'])
theorem line_BC : IsLine B C (none, -3) :=
  isLine (by norm_num [B, C]) (by norm_num [Inc, B]) (by norm_num [Inc, C])
theorem line_BC' : IsLine B' C' (some (3 / 2), 19 / 2) :=
  isLine (by norm_num [B', C']) (by norm_num [Inc, B', g]) (by norm_num [Inc, C', g])
theorem line_CA : IsLine C A (some (3 / 2), 3 / 2) :=
  isLine (by norm_num [C, A]) (by norm_num [Inc, C, g]) (by norm_num [Inc, A, g])
theorem line_CA' : IsLine C' A' (some (1 / 2), 5 / 2) :=
  isLine (by norm_num [C', A']) (by norm_num [Inc, C', g]) (by norm_num [Inc, A', g])
theorem line_PQ : IsLine P Q (some (-1 / 2), 7 / 2) :=
  isLine (by norm_num [P, Q]) (by norm_num [Inc, P, g]) (by norm_num [Inc, Q, g])

theorem common_P (X : Pt) : Inc X (some (-3 / 2), -3 / 2) ∧ Inc X (none, -5) ↔ X = P :=
  common (by simp) (by norm_num [Inc, P, g]) (by norm_num [Inc, P]) X
theorem common_Q (X : Pt) : Inc X (none, -3) ∧ Inc X (some (3 / 2), 19 / 2) ↔ X = Q :=
  common (by simp) (by norm_num [Inc, Q]) (by norm_num [Inc, Q, g]) X
theorem common_R (X : Pt) : Inc X (some (3 / 2), 3 / 2) ∧ Inc X (some (1 / 2), 5 / 2) ↔ X = R :=
  common (by norm_num) (by norm_num [Inc, R, g, bend]) (by norm_num [Inc, R, g, bend]) X

theorem misses : Triangle P Q R :=
  triangle line_PQ (by norm_num [Inc, R, g, bend])

/-- The points of the glass plane cannot be given different names in a projective space `P(W)` over a
division ring, so that each line gets the points of a line of `P(W)`: then the figure would close. -/
theorem no_names {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W] (f : Pt → ℙ K W)
    (inj : Function.Injective f)
    (hf : ∀ l : Line, ∃ L : Submodule K W, finrank K L = 2 ∧
      ∀ p, Inc p l ↔ (f p).submodule ≤ L) : False := by
  choose F dim on using hf
  -- the image of the line `XY` is the line through the images
  have im : ∀ {X Y : Pt} {l : Line}, X ≠ Y → IsLine X Y l →
      F l = (f X).submodule ⊔ (f Y).submodule := fun {X Y l} h hl =>
    Claim3.eq_sup (dim l) ((on l X).1 ((hl l).2 rfl).1) ((on l Y).1 ((hl l).2 rfl).2) (inj.ne h)
  -- a point that is not on both lines shows that the images are different
  have sep : ∀ {l k : Line} (X : Pt), Inc X l → ¬ Inc X k → F l ≠ F k := fun {l k} X h h' e =>
    h' ((on k X).2 (e ▸ (on l X).1 h))
  have seen : Claim3.Seen (F (some 0, 0)) (F (some (1 / 2), 9 / 2)) (F (some (-1 / 2), -9 / 2))
      (f O) (f A) (f A') (f B) (f B') (f C) (f C') :=
    { lines := ⟨dim _, dim _, dim _⟩
      different := ⟨sep A (by norm_num [Inc, A, g]) (by norm_num [Inc, A, g]),
        sep B (by norm_num [Inc, B, g]) (by norm_num [Inc, B, g]),
        sep C (by norm_num [Inc, C, g]) (by norm_num [Inc, C, g])⟩
      onL := ⟨(on _ _).1 (by norm_num [Inc, O, g]), (on _ _).1 (by norm_num [Inc, A, g]),
        (on _ _).1 (by norm_num [Inc, A', g])⟩
      onM := ⟨(on _ _).1 (by norm_num [Inc, O, g]), (on _ _).1 (by norm_num [Inc, B, g]),
        (on _ _).1 (by norm_num [Inc, B', g])⟩
      onN := ⟨(on _ _).1 (by norm_num [Inc, O, g]), (on _ _).1 (by norm_num [Inc, C, g]),
        (on _ _).1 (by norm_num [Inc, C', g])⟩
      neL := ⟨inj.ne (by norm_num [O, A]), inj.ne (by norm_num [O, A']),
        inj.ne (by norm_num [A, A'])⟩
      neM := ⟨inj.ne (by norm_num [O, B]), inj.ne (by norm_num [O, B']),
        inj.ne (by norm_num [B, B'])⟩
      neN := ⟨inj.ne (by norm_num [O, C]), inj.ne (by norm_num [O, C']),
        inj.ne (by norm_num [C, C'])⟩ }
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, P₀, Q₀, R₀, -, -,
    -, hP, hQ, hR, l, hl, lP, lQ, lR⟩ := Claim3.desargues seen
  rw [← im (by norm_num [A, B]) line_AB, ← im (by norm_num [A', B']) line_AB'] at hP
  rw [← im (by norm_num [B, C]) line_BC, ← im (by norm_num [B', C']) line_BC'] at hQ
  rw [← im (by norm_num [C, A]) line_CA, ← im (by norm_num [C', A']) line_CA'] at hR
  have eP := (hP (f P)).1 ⟨(on _ _).1 ((common_P P).2 rfl).1, (on _ _).1 ((common_P P).2 rfl).2⟩
  have eQ := (hQ (f Q)).1 ⟨(on _ _).1 ((common_Q Q).2 rfl).1, (on _ _).1 ((common_Q Q).2 rfl).2⟩
  have eR := (hR (f R)).1 ⟨(on _ _).1 ((common_R R).2 rfl).1, (on _ _).1 ((common_R R).2 rfl).2⟩
  subst eP eQ eR
  -- the line through the images of `P` and `Q` is the image of the line `PQ`
  have hPQ : P ≠ Q := by norm_num [P, Q]
  have e : l = F (some (-1 / 2), 7 / 2) :=
    (Claim3.eq_sup hl lP lQ (inj.ne hPQ)).trans (im hPQ line_PQ).symm
  exact misses ⟨_, ((line_PQ _).2 rfl).1, ((line_PQ _).2 rfl).2, (on _ _).2 (e ▸ lR)⟩

/-- The claim `m2`. -/
theorem certificate :
    -- the three lines through `O`, which are different
    ((IsLine O A (some 0, 0) ∧ Inc A' (some 0, 0)) ∧
      (IsLine O B (some (1 / 2), 9 / 2) ∧ Inc B' (some (1 / 2), 9 / 2)) ∧
      (IsLine O C (some (-1 / 2), -9 / 2) ∧ Inc C' (some (-1 / 2), -9 / 2)) ∧
      ((some 0, 0) : Line) ≠ (some (1 / 2), 9 / 2) ∧
      ((some (1 / 2), 9 / 2) : Line) ≠ (some (-1 / 2), -9 / 2) ∧
      ((some (-1 / 2), -9 / 2) : Line) ≠ (some 0, 0)) ∧
    -- the triangles
    (Triangle A B C ∧ Triangle A' B' C') ∧
    -- the sides `AB` and `A'B'`, two different lines with the only common point `P = (-5, 6)`
    (IsLine A B (some (-3 / 2), -3 / 2) ∧ IsLine A' B' (none, -5) ∧
      ((some (-3 / 2), -3 / 2) : Line) ≠ (none, -5) ∧
      ∀ X, Inc X (some (-3 / 2), -3 / 2) ∧ Inc X (none, -5) ↔ X = (-5, 6)) ∧
    -- the sides `BC` and `B'C'`, two different lines with the only common point `Q = (-3, 5)`
    (IsLine B C (none, -3) ∧ IsLine B' C' (some (3 / 2), 19 / 2) ∧
      ((none, -3) : Line) ≠ (some (3 / 2), 19 / 2) ∧
      ∀ X, Inc X (none, -3) ∧ Inc X (some (3 / 2), 19 / 2) ↔ X = (-3, 5)) ∧
    -- the sides `CA` and `C'A'`, two different lines with the only common point `R = (1, 3)`
    (IsLine C A (some (3 / 2), 3 / 2) ∧ IsLine C' A' (some (1 / 2), 5 / 2) ∧
      ((some (3 / 2), 3 / 2) : Line) ≠ (some (1 / 2), 5 / 2) ∧
      ∀ X, Inc X (some (3 / 2), 3 / 2) ∧ Inc X (some (1 / 2), 5 / 2) ↔ X = (1, 3)) ∧
    -- the line `PQ` contains `(0, 7/2)` and `(1, 5/2)`, and no line contains `P`, `Q` and `R`
    (IsLine (-5, 6) (-3, 5) (some (-1 / 2), 7 / 2) ∧ Inc (0, 7 / 2) (some (-1 / 2), 7 / 2) ∧
      Inc (1, 5 / 2) (some (-1 / 2), 7 / 2) ∧
      ¬ ∃ l, Inc (-5, 6) l ∧ Inc (-3, 5) l ∧ Inc (1, 3) l) ∧
    -- in the usual plane `P`, `Q`, `R` lie on `y = 7/2 - x/2`
    (∀ X ∈ ({(-5, 6), (-3, 5), (1, 3)} : Set Pt), X.2 = 7 / 2 - X.1 / 2) ∧
    -- no bijection from the points of the projective plane of the glass plane to those of `P²(K)`,
    -- `K` a division ring, sends lines to lines
    (∀ (K : Type*) [DivisionRing K],
      ¬ ∃ f : (Pt ⊕ Completion.D play) ≃ ℙ K (Fin 3 → K), ∀ l : Option Line,
        ∃ L : Submodule K (Fin 3 → K), finrank K L = 2 ∧
          f '' {p | Completion.inc play p l} = {X | X.submodule ≤ L}) ∧
    -- even the points of the glass plane alone cannot be given different names in `P²(K)`, so that
    -- each line consists of the points whose names lie on a line of `P²(K)`
    ∀ (K : Type*) [DivisionRing K],
      ¬ ∃ f : Pt → ℙ K (Fin 3 → K), Function.Injective f ∧ ∀ l : Line,
        ∃ L : Submodule K (Fin 3 → K), finrank K L = 2 ∧ ∀ p, Inc p l ↔ (f p).submodule ≤ L := by
  refine ⟨⟨⟨line_OA, by norm_num [Inc, A', g]⟩, ⟨line_OB, by norm_num [Inc, B', g]⟩,
      ⟨line_OC, by norm_num [Inc, C', g]⟩, by norm_num, by norm_num, by norm_num⟩,
    ⟨triangle line_AB (by norm_num [Inc, C, g]), triangle line_AB' (by norm_num [Inc, C'])⟩,
    ⟨line_AB, line_AB', by simp, common_P⟩, ⟨line_BC, line_BC', by simp, common_Q⟩,
    ⟨line_CA, line_CA', by norm_num, common_R⟩,
    ⟨line_PQ, by norm_num [Inc, g], by norm_num [Inc, g, bend], misses⟩, ?_, ?_, ?_⟩
  · rintro X (rfl | rfl | rfl) <;> norm_num
  · rintro K _ ⟨f, hf⟩
    refine no_names (fun p => f (.inl p)) (f.injective.comp Sum.inl_injective) fun l => ?_
    obtain ⟨L, hL, h⟩ := hf (some l)
    refine ⟨L, hL, fun p => ?_⟩
    have h1 : f (.inl p) ∈ f '' {p | Completion.inc play p (some l)} ↔ Inc p l :=
      f.injective.mem_set_image
    rw [← h1, h]
    rfl
  · rintro K _ ⟨f, inj, hf⟩
    exact no_names f inj hf

end

end Arche.Developments.HalfOfGlass.Claim2
