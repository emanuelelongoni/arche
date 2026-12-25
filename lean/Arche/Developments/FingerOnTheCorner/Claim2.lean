import Arche.Lessons.First.W1Types.Groupoids
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.logic.objects.identity.finger-on-the-corner`, stated in the
section "The sheet". It puts together the certificates of `logic.typed.groupoids` and
`logic.typed.false-one-proof`, and adds what the turns do to a corner, a diagonal and the centre. The
sheet is the square in the plane with the corners `(±1, ±1)`, and `u ≫ v` is first `u` and then `v`.
-/

namespace Arche.Developments.FingerOnTheCorner.Claim2
open CategoryTheory Arche.Lessons.First.W1Types.Groupoids

universe w v u

/-- The turn of the plane by a quarter about the centre `(0, 0)` -/
def quarterPlane (p : ℝ × ℝ) : ℝ × ℝ := (-p.2, p.1)

/-- The turn of the plane by `k` quarters -/
def turnPlane (k : Turn) : ℝ × ℝ → ℝ × ℝ := quarterPlane^[(Multiplicative.toAdd k).val]

/-- A corner as a point of the plane -/
def point (p : Corner) : ℝ × ℝ := (((p.1 : ℤ) : ℝ), ((p.2 : ℤ) : ℝ))

/-- The two diagonals, as lines -/
def rising : Set (ℝ × ℝ) := {p | p.2 = p.1}
/-- The other diagonal -/
def falling : Set (ℝ × ℝ) := {p | p.2 = -p.1}

lemma turnPlane_point (k : Turn) (p : Corner) : turnPlane k (point p) = point (turn k p) := by
  have hq : Function.Semiconj point quarter quarterPlane := fun p => by
    simp [point, quarter, quarterPlane]
  exact ((hq.iterate_right _).eq p).symm

lemma point_injective : Function.Injective point := fun p q h => by
  simp only [point, Prod.mk.injEq, Int.cast_inj, Units.val_inj] at h
  exact Prod.ext h.1 h.2

lemma image_rising : quarterPlane '' rising = falling := by
  ext ⟨x, y⟩
  simp only [quarterPlane, rising, falling, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq,
    Prod.exists]
  exact ⟨by rintro ⟨a, b, h, rfl, rfl⟩; linarith, fun h => ⟨y, -x, by linarith, by ring, rfl⟩⟩

lemma image_falling : quarterPlane '' falling = rising := by
  ext ⟨x, y⟩
  simp only [quarterPlane, rising, falling, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq,
    Prod.exists]
  exact ⟨by rintro ⟨a, b, h, rfl, rfl⟩; linarith, fun h => ⟨y, -x, by linarith, by ring, rfl⟩⟩

lemma rising_ne : rising ≠ falling := fun h => by
  have : ((1, 1) : ℝ × ℝ) ∈ falling := h ▸ (rfl : (1 : ℝ) = 1)
  simp only [falling, Set.mem_ofPred_eq] at this
  linarith

lemma forall_turn {P : Turn → Prop} : (∀ k, P k) ↔ P (.ofAdd 0) ∧ P (.ofAdd 1) ∧ P (.ofAdd 2) ∧
    P (.ofAdd 3) :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, fun ⟨h0, h1, h2, h3⟩ k => by
    change Fin 4 at k
    fin_cases k
    exacts [h0, h1, h2, h3]⟩

/-- A line that a quarter carries to a different line, and that one back, is fixed by the turns by
`0` and `2` quarters only. -/
lemma line_fixed {D D' : Set (ℝ × ℝ)} (h : quarterPlane '' D = D') (h' : quarterPlane '' D' = D)
    (ne : D ≠ D') (k : Turn) : turnPlane k '' D = D ↔ k = .ofAdd 0 ∨ k = .ofAdd 2 := by
  have e0 : turnPlane (.ofAdd 0) '' D = D := Set.image_id D
  have e1 : turnPlane (.ofAdd 1) '' D = D' := h
  have e2 : turnPlane (.ofAdd 2) '' D = D := by
    change (quarterPlane ∘ quarterPlane) '' D = D
    rw [Set.image_comp, h, h']
  have e3 : turnPlane (.ofAdd 3) '' D = D' := by
    change (quarterPlane ∘ quarterPlane ∘ quarterPlane) '' D = D'
    rw [Set.image_comp, Set.image_comp, h, h', h]
  revert k
  rw [forall_turn, e0, e1, e2, e3]
  exact ⟨by simp, iff_of_false ne.symm (by decide), by simp, iff_of_false ne.symm (by decide)⟩

lemma card_line {D : Set (ℝ × ℝ)}
    (h : ∀ k, turnPlane k '' D = D ↔ k = .ofAdd 0 ∨ k = .ofAdd 2) :
    Nat.card {k : Turn // turnPlane k '' D = D} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
  decide

lemma centre (k : Turn) : turnPlane k (0, 0) = (0, 0) :=
  Function.iterate_fixed (by simp [quarterPlane]) _

/-- The claim `m2`. -/
theorem certificate :
    -- the arrow `(refl_x, q)` from `(x, x, refl_x)` to `(x, y, q)`
    (∀ (A : Type u) [Groupoid.{v} A] (x y : A) (q : x ⟶ y),
      ∃ f : (⟨x, x, 𝟙 x⟩ : Triple A) ⟶ ⟨x, y, q⟩, Square.u f = 𝟙 x ∧ Square.v f = q) ∧
    -- the rule J for families of sets, with uniqueness; the value at `(x, y, q)` is the image of
    -- `d(x)` under the map of that arrow
    (∀ (A : Type u) [Groupoid.{v} A] (C : Triple A ⥤ Type w) (d : ∀ x, (onDiagonal C).obj x),
      IsElement (onDiagonal C) d →
        (∃! c : ∀ t, C.obj t, IsElement C c ∧ ∀ x, c ⟨x, x, 𝟙 x⟩ = d x) ∧
        ∀ c : ∀ t, C.obj t, IsElement C c → (∀ x, c ⟨x, x, 𝟙 x⟩ = d x) →
          ∀ t, c t = C.map (toTriple t) (d t.x)) ∧
    -- this choice fits with all arrows: for an arrow `(u, v)` from `q` to `q'`, first `(refl_x, q)` and
    -- then `(u, v)` is the same as first `(u, u)` and then `(refl_x', q')`; the map along `(u, u)`
    -- takes `d(x)` to `d(x')`; so the map along `(u, v)` takes the one choice to the other
    (∀ (A : Type u) [Groupoid.{v} A] (C : Triple A ⥤ Type w) (d : ∀ x, (onDiagonal C).obj x),
      IsElement (onDiagonal C) d → ∀ ⦃s t : Triple A⦄ (f : s ⟶ t),
        s.q ≫ Square.v f = Square.u f ≫ t.q ∧
        toTriple s ≫ f = (diagonal A).map (Square.u f) ≫ toTriple t ∧
        C.map ((diagonal A).map (Square.u f)) (d s.x) = d t.x ∧
        C.map f (C.map (toTriple s) (d s.x)) = C.map (toTriple t) (d t.x)) ∧
    -- one object with a group as arrows: as many arrows as elements, and some are not `refl`
    (∀ (G : Type v) [Group G] [Nontrivial G],
      (∀ x : Pt.{v, u} G, x = .star) ∧
      (∃ e : ((Pt.star : Pt.{v, u} G) ⟶ .star) ≃ G,
        e (𝟙 _) = 1 ∧ ∀ a b, e (a ≫ b) = e b * e a) ∧
      ∃ q : (Pt.star : Pt.{v, u} G) ⟶ .star, q ≠ 𝟙 _) ∧
    -- so the rule J does not give that every element of `a = a` is `refl`
    (¬ ∀ (A : Type) [Groupoid.{0} A], RuleJ.{w} A → ∀ (a : A) (q : a ⟶ a), q = 𝟙 a) ∧
    -- the sheet: `* = *` has four elements
    Nat.card ((Pt.star : Pt.{0, 0} Turn) ⟶ .star) = 4 ∧
    -- the transport of the corners that the rule J gives is the turn itself
    (∃ c : ∀ t : Triple (Pt.{0, 0} Turn), corners.obj t.x → corners.obj t.y,
      (∀ c', (IsElement (maps corners) c' ∧ ∀ x, c' ⟨x, x, 𝟙 x⟩ = fun b => b) ↔ c' = c) ∧
        ∀ (k : Turn) (p : Corner), point (c ⟨.star, .star, k⟩ p) = turnPlane k (point p)) ∧
    -- along `refl` no corner moves, and along a quarter every corner moves
    (∀ p : Corner, turnPlane 1 (point p) = point p) ∧
    (∀ p : Corner, turnPlane (.ofAdd 1) (point p) ≠ point p) ∧
    -- the number of turns that fix a corner, a diagonal as a line, the centre
    (∀ p : Corner, Nat.card {k : Turn // turnPlane k (point p) = point p} = 1) ∧
    (point (1, 1) ∈ rising ∧ point (-1, -1) ∈ rising ∧ point (-1, 1) ∈ falling ∧
      point (1, -1) ∈ falling) ∧
    Nat.card {k : Turn // turnPlane k '' rising = rising} = 2 ∧
    Nat.card {k : Turn // turnPlane k '' falling = falling} = 2 ∧
    Nat.card {k : Turn // turnPlane k (0, 0) = (0, 0)} = 4 := by
  obtain ⟨h4, -, ⟨c, hc, hk⟩, -, -, hmove⟩ := square
  have fixed : ∀ (p : Corner) (k : Turn), turnPlane k (point p) = point p ↔ k = 1 := fun p k => by
    rw [turnPlane_point, point_injective.eq_iff]
    exact ⟨fun h => by_contra fun hk => hmove k hk p h, fun h => h ▸ rfl⟩
  refine ⟨fun A _ x y q => ⟨toTriple ⟨x, y, q⟩, rfl, rfl⟩,
    fun A _ C d hd => ⟨exactly_one C d hd, fun c h1 h2 => forced C d c h1 h2⟩,
    fun A _ C d hd s t f => ⟨Square.comm f, two_ways f, hd (Square.u f), (allowed C d hd).1 f⟩,
    groupoids.{w, v, u}.2, false_one_proof, h4, ⟨c, hc, fun k p => ?_⟩,
    fun p => (fixed p 1).2 rfl, fun p h => absurd ((fixed p _).1 h) (by decide), fun p => ?_,
    by simp [point, rising, falling],
    card_line (line_fixed image_rising image_falling rising_ne),
    card_line (line_fixed image_falling image_rising rising_ne.symm), ?_⟩
  · rw [hk, turnPlane_point]
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (fixed p)), Nat.card_unique]
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv centre)]
    exact Nat.card_zmod 4

end Arche.Developments.FingerOnTheCorner.Claim2
