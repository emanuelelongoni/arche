import Arche.Lessons.First.W1Types.Groupoids
import Arche.Lessons.First.W1Types.Paths
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.FingerOnTheCorner

/-!
Certificates for the drills of `library/drills/dev.logic.objects.identity.finger-on-the-corner.yaml`.

Two proofs of an equation of Lean are always equal, so Lean's `=` cannot say how many proofs there are.
Two other readings are used, both from the certificates of the atoms.

* `a ≐ a'` (`Paths`) is an inductive type with the single constructor `refl`, used only through its
  recursor, the rule J. What is made here holds wherever the rule J holds.
* In a groupoid (`Groupoids`) the proofs of `a = a'` are the arrows from `a` to `a'`. The rule J holds
  there too, and there can be many arrows. `p ≫ q` is first `p` and then `q`, as `p · q` in the drills.
-/

open CategoryTheory
open Arche.Lessons.First.W1Types.Paths
open Arche.Lessons.First.W1Types.Groupoids

universe u v w

noncomputable section

/-! ### Using one rule -/

/-- The four families `C(x, y, q)` of the drill `which-family`, for a fixed element `c` and the two
elements `a`, `a'` in question. None of them mentions `q`. -/
def Family {A : Type u} (c a a' : A) : Fin 4 → A → A → Type u
  | 0, _, _ => (a' ≐ c) → (a ≐ c)
  | 1, x, y => x ≐ y
  | 2, x, y => (y ≐ c) → (x ≐ c)
  | 3, x, _ => (x ≐ c) → (x ≐ c)

/-- One has something to begin with: for all types and elements there is an element of
`C(x, x, refl_x)` for every `x`. -/
def Begins (i : Fin 4) : Prop :=
  ∀ (A : Type u) (c a a' : A), Nonempty (∀ x, Family c a a' i x x)

/-- One gets what one wants: for all types and elements, `C(a, a', q)` is the type
`(a' = c) → (a = c)`, up to a bijection. -/
def Arrives (i : Fin 4) : Prop :=
  ∀ (A : Type u) (c a a' : A), Nonempty (Family c a a' i a a' ≃ ((a' ≐ c) → (a ≐ c)))

/-- A proof of `a = c` from `q : a = a'` and a proof of `a' = c`: the rule J with
`C(x, y, q) = ((y = c) → (x = c))`, where for `y = x` the function that does nothing is given. -/
def join {A : Type u} (c : A) {a a' : A} (q : a ≐ a') : (a' ≐ c) → (a ≐ c) :=
  J (C := fun x y _ => Family c a a' 2 x y) (fun _ r => r) q

/-- `f a = f a'` from `q : a = a'`: the rule J with `C(x, y, q) = (f x = f y)` and
`d(x) = refl_(f x)`. -/
def ap {A : Type u} {B : Type v} (f : A → B) {a a' : A} (q : a ≐ a') : f a ≐ f a' :=
  J (C := fun x y _ => f x ≐ f y) (fun x => refl (f x)) q

/-- An element of `a = a'` gives an equation of Lean. -/
theorem toEq {A : Type u} {a a' : A} (q : a ≐ a') : a = a' :=
  J (C := fun x y _ => PLift (x = y)) (fun _ => ⟨rfl⟩) q |>.down

/-- Drill `dev.logic.objects.identity.finger-on-the-corner/which-family`. Only for option 2 one has
elements of all `C(x, x, refl_x)` to begin with *and* `C(a, a', q)` is the type `(a' = c) → (a = c)`; and
with it the rule J gives `join c q`, which for `q = refl_x` does nothing. Option 0 arrives at the right
type, but to begin one needs the claim itself: an element of `C(x, x, refl_x)` for every `x` is as good as
one of `(a' = c) → (a = c)`. The options 1 and 3 begin, but they do not arrive. -/
theorem which_family :
    (∀ i, (Begins.{u} i ∧ Arrives.{u} i) ↔ i = 2) ∧
    (∀ (A : Type u) (c x : A) (r : x ≐ c), join c (refl x) r = r) ∧
    (Arrives.{u} 0 ∧ ¬ Begins.{u} 0 ∧
      ∀ (A : Type u) (c a a' : A),
        Nonempty (∀ x, Family c a a' 0 x x) ↔ Nonempty ((a' ≐ c) → (a ≐ c))) ∧
    (Begins.{u} 1 ∧ ¬ Arrives.{u} 1) ∧ (Begins.{u} 3 ∧ ¬ Arrives.{u} 3) := by
  have ne : ((⟨true⟩ : ULift.{u} Bool) ≐ ⟨false⟩) → False := fun p =>
    Bool.noConfusion (congrArg ULift.down (toEq p))
  have b0 : ¬ Begins.{u} 0 := fun h => by
    obtain ⟨d⟩ := h (ULift Bool) ⟨false⟩ ⟨true⟩ ⟨false⟩
    exact ne (d ⟨true⟩ (refl _))
  have a0 : Arrives.{u} 0 := fun _ _ _ _ => ⟨Equiv.refl _⟩
  have b1 : Begins.{u} 1 := fun _ _ _ _ => ⟨fun x => refl x⟩
  have a1 : ¬ Arrives.{u} 1 := fun h => by
    obtain ⟨e⟩ := h (ULift Bool) ⟨true⟩ ⟨true⟩ ⟨false⟩
    exact ne (e.symm fun _ => refl _)
  have b2 : Begins.{u} 2 := fun _ _ _ _ => ⟨fun _ r => r⟩
  have a2 : Arrives.{u} 2 := fun _ _ _ _ => ⟨Equiv.refl _⟩
  have b3 : Begins.{u} 3 := fun _ _ _ _ => ⟨fun _ r => r⟩
  have a3 : ¬ Arrives.{u} 3 := fun h => by
    obtain ⟨e⟩ := h (ULift Bool) ⟨false⟩ ⟨true⟩ ⟨false⟩
    exact ne (e (fun r => r) (refl _))
  refine ⟨fun i => ⟨fun h => ?_, ?_⟩, fun _ _ _ _ => rfl,
    ⟨a0, b0, fun A c a a' => ⟨fun ⟨d⟩ => ⟨d a⟩, fun ⟨p⟩ => ⟨fun _ => p⟩⟩⟩,
    ⟨b1, a1⟩, b3, a3⟩
  · fin_cases i
    · exact (b0 h.1).elim
    · exact (a1 h.2).elim
    · rfl
    · exact (a3 h.2).elim
  · rintro rfl
    exact ⟨b2, a2⟩

/-- An element of `(p⁻¹)⁻¹ = p`, by the rule J -/
def invInv {A : Type u} {a b : A} (p : a ≐ b) : inv (inv p) ≐ p :=
  J (C := fun _ _ p => inv (inv p) ≐ p) (fun x => refl (refl x)) p

/-- An element of `(p · q)⁻¹ = q⁻¹ · p⁻¹`. The path `p` is pulled in; then `q⁻¹ = q⁻¹ · refl` is left. -/
def invOfComp {A : Type u} {a b c : A} (p : a ≐ b) (q : b ≐ c) :
    inv (comp p q) ≐ comp (inv q) (inv p) :=
  J (C := fun _ y p => ∀ (c : A) (q : y ≐ c), inv (comp p q) ≐ comp (inv q) (inv p))
    (fun _ _ q => inv (compRefl (inv q))) p c q

/-- The five equations between proofs of the drill `which-laws-of-paths`, for the arrows of a
groupoid. -/
def Law (A : Type u) [Groupoid.{v} A] : Fin 5 → Prop :=
  ![∀ (a b : A) (p : a ⟶ b), p ≫ Groupoid.inv p = 𝟙 a,
    ∀ (a : A) (p q : a ⟶ a), p ≫ q = q ≫ p,
    ∀ (a b c : A) (p : a ⟶ b) (q : b ⟶ c),
      Groupoid.inv (p ≫ q) = Groupoid.inv q ≫ Groupoid.inv p,
    ∀ (a : A) (p : a ⟶ a), p = 𝟙 a,
    ∀ (a b : A) (p : a ⟶ b), Groupoid.inv (Groupoid.inv p) = p]

/-- Drill `dev.logic.objects.identity.finger-on-the-corner/which-laws-of-paths`. The equations 0, 2 and
4 have proofs in every type, made with the rule J alone. The options 1 and 3 do not follow from the rule:
it holds in every groupoid, and exactly the equations 0, 2 and 4 hold in all groupoids. For every group
`G` there is a groupoid with one thing whose arrows are `G`; there option 1 says that the order never
matters in `G`, and option 3 that `G` has only the neutral element. The first fails for the permutations
of three things, the second for the group with two elements. -/
theorem which_laws_of_paths :
    (∀ A : Type u,
      Nonempty (∀ (a b : A) (p : a ≐ b), comp p (inv p) ≐ refl a) ∧
      Nonempty (∀ (a b c : A) (p : a ≐ b) (q : b ≐ c),
        inv (comp p q) ≐ comp (inv q) (inv p)) ∧
      Nonempty (∀ (a b : A) (p : a ≐ b), inv (inv p) ≐ p)) ∧
    (∀ (A : Type u) [Groupoid.{v} A], RuleJ.{w} A) ∧
    (∀ i, (∀ (A : Type) [Groupoid.{0} A], Law A i) ↔ i = 0 ∨ i = 2 ∨ i = 4) ∧
    (∀ (A : Type u) [Groupoid.{v} A], Law A 0 ∧ Law A 2 ∧ Law A 4) ∧
    (∀ (G : Type v) [Group G],
      (∃ e : ((Pt.star : Pt.{v, u} G) ⟶ .star) ≃ G,
        e (𝟙 _) = 1 ∧ ∀ p q, e (p ≫ q) = e q * e p) ∧
      (Law (Pt.{v, u} G) 1 ↔ ∀ g h : G, g * h = h * g) ∧
      (Law (Pt.{v, u} G) 3 ↔ ∀ g : G, g = 1)) ∧
    ¬ Law (Pt.{0, 0} (Equiv.Perm (Fin 3))) 1 ∧
    (Nat.card ℤˣ = 2 ∧ ¬ Law (Pt.{0, 0} ℤˣ) 3) := by
  have good : ∀ (A : Type u) [Groupoid.{v} A], Law A 0 ∧ Law A 2 ∧ Law A 4 := fun A _ =>
    ⟨fun _ _ p => Groupoid.comp_inv p, fun _ _ _ p q => by simp [Groupoid.inv_eq_inv],
      fun _ _ p => by simp [Groupoid.inv_eq_inv]⟩
  have good0 : ∀ (A : Type) [Groupoid.{0} A], Law A 0 ∧ Law A 2 ∧ Law A 4 := fun A _ =>
    ⟨fun _ _ p => Groupoid.comp_inv p, fun _ _ _ p q => by simp [Groupoid.inv_eq_inv],
      fun _ _ p => by simp [Groupoid.inv_eq_inv]⟩
  have n1 : ¬ Law (Pt.{0, 0} (Equiv.Perm (Fin 3))) 1 := fun h =>
    absurd (h .star (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) (Equiv.swap 1 2 : Equiv.Perm (Fin 3)))
      (by decide : ¬ (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) =
        Equiv.swap 0 1 * Equiv.swap 1 2)
  have n3 : ¬ Law (Pt.{0, 0} ℤˣ) 3 := fun h =>
    absurd (h .star (-1 : ℤˣ)) (by decide : ¬ (-1 : ℤˣ) = 1)
  refine ⟨fun A => ⟨⟨fun _ _ => compInv⟩, ⟨fun _ _ _ => invOfComp⟩, ⟨fun _ _ => invInv⟩⟩,
    fun A _ => ruleJ A, fun i => ⟨fun h => ?_, ?_⟩, good, fun G _ => ⟨?_, ?_, ?_⟩, n1, ?_, n3⟩
  · fin_cases i
    · simp
    · exact (n1 (h _)).elim
    · simp
    · exact (n3 (h _)).elim
    · simp
  · rintro (rfl | rfl | rfl) A _
    exacts [(good0 A).1, (good0 A).2.1, (good0 A).2.2]
  · exact ⟨Equiv.refl G, rfl, fun _ _ => rfl⟩
  · exact ⟨fun h g k => h .star k g, fun h _ p q => h q p⟩
  · exact ⟨fun h g => h .star g, fun h _ p => h p⟩
  · rw [Nat.card_eq_fintype_card]
    decide

/-- The place of the sheet, as a world with one thing, whose arrows are the four turns -/
abbrev Place : Type := Pt.{0, 0} Turn

/-- The turn by `k` quarters, as a proof that the place is equal to itself -/
def byQuarters (k : ZMod 4) : (Pt.star : Place) ⟶ .star := Multiplicative.ofAdd k

/-- Drill `dev.logic.objects.identity.finger-on-the-corner/quarters`. With `p` the turn by `1` and `q` the
turn by `2` quarters the three results are the turns by `0`, `1` and `3` quarters. The turns by `0`, `1`,
`2`, `3` quarters are all the proofs, and they are different. The same is calculated with the turns
themselves, as maps of the corners, and for an element `g` of any group with `g⁴ = 1`, so it does not
matter in which direction one turns. -/
theorem quarters :
    (byQuarters 1 ≫ byQuarters 2 ≫ byQuarters 1 = byQuarters 0 ∧
      Groupoid.inv (byQuarters 1 ≫ byQuarters 2) = byQuarters 1 ∧
      byQuarters 1 ≫ byQuarters 1 ≫ byQuarters 1 = byQuarters 3) ∧
    (Function.Bijective byQuarters ∧ byQuarters 0 = 𝟙 _ ∧
      Nat.card ((Pt.star : Place) ⟶ .star) = 4) ∧
    ((∀ c, quarter (quarter^[2] (quarter c)) = c) ∧
      (∀ c, quarter^[2] (quarter (quarter c)) = c) ∧
      ∀ c, quarter (quarter (quarter c)) = quarter^[3] c) ∧
    ∀ (G : Type u) [Group G] (g : G), g ^ 4 = 1 →
      g * g ^ 2 * g = 1 ∧ (g * g ^ 2)⁻¹ = g ∧ g * g * g = g ^ 3 := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨Multiplicative.ofAdd.bijective, rfl, Nat.card_zmod 4⟩,
    ⟨by decide, by decide, by decide⟩, fun G _ g h => ⟨?_, ?_, ?_⟩⟩
  · rw [← h]; group
  · rw [inv_eq_iff_mul_eq_one, ← h]; group
  · rw [pow_succ, pow_two]

/-! ### More than one proof -/

/-- The turn of the plane by a quarter about the centre `(0, 0)` of the sheet -/
def quarterPlane : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (-LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)

/-- The turn of the plane by `k` quarters: what is carried along the proof `k` is turned by it. -/
def turnPlane (k : Turn) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := quarterPlane ^ (Multiplicative.toAdd k).val

/-- The point of the plane in which a corner `(±1, ±1)` lies -/
def point (c : Corner) : ℝ × ℝ := (((c.1 : ℤ) : ℝ), ((c.2 : ℤ) : ℝ))

/-- The diagonal through the corner `c`, as a line: all points between `c` and the opposite corner -/
def diagonalLine (c : Corner) : Set (ℝ × ℝ) := segment ℝ (point c) (point (-c))

theorem quarterPlane_point (c : Corner) : quarterPlane (point c) = point (quarter c) := by
  simp [quarterPlane, point, quarter]

/-- On the corners the turn of the plane is the transport of the atom. -/
theorem turnPlane_point (k : Turn) (c : Corner) : turnPlane k (point c) = point (turn k c) := by
  have h : ∀ (n : ℕ) (c : Corner), (quarterPlane ^ n) (point c) = point (quarter^[n] c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      rw [pow_succ, mul_apply_eq_comp, quarterPlane_point, ih, Function.iterate_succ_apply]
  exact h _ c

theorem point_injective : Function.Injective point := by
  intro c d h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [point, Int.cast_inj, Units.val_inj] at h1 h2
  exact Prod.ext h1 h2

theorem point_neg (c : Corner) : point (-c) = -point c := by
  simp [point]

/-- A diagonal is the line of another corner only if this is one of its two ends. -/
theorem diagonalLine_eq (c d : Corner) : diagonalLine d = diagonalLine c ↔ d = c ∨ d = -c := by
  constructor
  · intro h
    have hd : point d ∈ diagonalLine c := h ▸ left_mem_segment ℝ _ _
    obtain ⟨s, t, -, -, -, e⟩ := hd
    rw [point_neg] at e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    obtain ⟨c1, c2⟩ := c
    obtain ⟨d1, d2⟩ := d
    rcases Int.units_eq_one_or c1 with rfl | rfl <;> rcases Int.units_eq_one_or c2 with rfl | rfl <;>
      rcases Int.units_eq_one_or d1 with rfl | rfl <;>
      rcases Int.units_eq_one_or d2 with rfl | rfl <;>
      first
      | exact .inl rfl
      | exact .inr rfl
      | (exfalso; simp [point] at e1 e2; linarith)
  · rintro (rfl | rfl)
    · rfl
    · rw [diagonalLine, diagonalLine, neg_neg, segment_symm]

theorem turnPlane_diagonal (k : Turn) (c : Corner) :
    turnPlane k '' diagonalLine c = diagonalLine (turn k c) := by
  have h : ∀ (k : Turn) (c : Corner), turn k (-c) = -turn k c := by decide
  rw [diagonalLine, ← LinearMap.coe_toAffineMap, image_segment]
  simp only [LinearMap.coe_toAffineMap, turnPlane_point, h, diagonalLine]

/-- Drill `dev.logic.objects.identity.finger-on-the-corner/what-stays`. Of the four proofs exactly one
carries a corner back to where it was, two a diagonal as a line, and four the centre; this holds for each
corner and each diagonal. A corner stays only for the turn by `0`. A diagonal comes back for the turns by
`0` and by `2` quarters, and the turn by `2` quarters exchanges its ends. All four proofs do the same with
the centre, but different ones never do the same with a corner. -/
theorem what_stays :
    (∀ c, Nat.card {k : Turn // turnPlane k (point c) = point c} = 1) ∧
    (∀ c, Nat.card {k : Turn // turnPlane k '' diagonalLine c = diagonalLine c} = 2) ∧
    Nat.card {k : Turn // turnPlane k (0, 0) = (0, 0)} = 4 ∧
    (∀ c k, turnPlane k (point c) = point c ↔ k = 1) ∧
    (∀ c k, turnPlane k '' diagonalLine c = diagonalLine c ↔ k = 1 ∨ k = .ofAdd 2) ∧
    (∀ c, turnPlane (.ofAdd 2) (point c) = point (-c) ∧
      turnPlane (.ofAdd 2) (point (-c)) = point c ∧ point c ≠ point (-c)) ∧
    (∀ k l, turnPlane k (0, 0) = turnPlane l (0, 0)) ∧
    (∀ c k l, turnPlane k (point c) = turnPlane l (point c) → k = l) ∧
    ∀ k c, turnPlane k (point c) = point (corners.map (byQuarters k.toAdd) c) := by
  have hc : ∀ c k, turnPlane k (point c) = point c ↔ k = 1 := fun c k => by
    rw [turnPlane_point, point_injective.eq_iff]
    revert c k
    decide
  have hd : ∀ c k, turnPlane k '' diagonalLine c = diagonalLine c ↔ k = 1 ∨ k = .ofAdd 2 :=
    fun c k => by
      rw [turnPlane_diagonal, diagonalLine_eq]
      revert c k
      decide
  have h0 : ∀ k, turnPlane k (0, 0) = (0, 0) := fun k => map_zero (turnPlane k)
  refine ⟨fun c => ?_, fun c => ?_, ?_, hc, hd, fun c => ⟨?_, ?_, ?_⟩,
    fun k l => (h0 k).trans (h0 l).symm, fun c k l h => ?_, fun k c => turnPlane_point k c⟩
  · simp only [hc]
    rw [Nat.card_eq_fintype_card]
    decide
  · simp only [hd]
    rw [Nat.card_eq_fintype_card]
    decide
  · simp only [h0]
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)]
    exact Nat.card_zmod 4
  · rw [turnPlane_point]
    exact congrArg point ((by decide : ∀ c, turn (.ofAdd 2) c = -c) c)
  · rw [turnPlane_point]
    exact congrArg point ((by decide : ∀ c, turn (.ofAdd 2) (-c) = c) c)
  · rw [Ne, point_injective.eq_iff]
    revert c
    decide
  · rw [turnPlane_point, turnPlane_point, point_injective.eq_iff] at h
    revert c k l
    decide

/-- Drill `dev.logic.objects.identity.finger-on-the-corner/where-it-breaks`. Option 1: if in a groupoid
there is any family `C(x, y, q)` for all `x`, `y` and `q` which for `y = x` has an element exactly if `q`
is `refl_x`, then every proof of `a = a` is `refl_a`. So for the place of the sheet there is no such
family. Option 0: the rule gives elements also for the proofs of `a = a`; with it such a proof can be
turned round. Option 2: `refl_a = refl_a` has a proof. Option 3: in the place of the sheet the rule J
holds, and `* = *` has four proofs, so not every one is `refl`. -/
theorem where_it_breaks :
    (∀ (A : Type u) [Groupoid.{v} A] (C : Triple A ⥤ Type w),
      (∀ (x : A) (q : x ⟶ x), Nonempty (C.obj ⟨x, x, q⟩) ↔ q = 𝟙 x) →
        ∀ (a : A) (q : a ⟶ a), q = 𝟙 a) ∧
    (¬ ∃ C : Triple Place ⥤ Type w,
      ∀ (x : Place) (q : x ⟶ x), Nonempty (C.obj ⟨x, x, q⟩) ↔ q = 𝟙 x) ∧
    ((∀ (A : Type u) (C : (x y : A) → x ≐ y → Type v), (∀ x, C x x (refl x)) →
        ∀ (a : A) (q : a ≐ a), Nonempty (C a a q)) ∧
      ∀ (A : Type u) (a : A) (q : a ≐ a), Nonempty (comp (inv q) q ≐ refl a)) ∧
    (∀ (A : Type u) (a : A), Nonempty (refl a ≐ refl a)) ∧
    (RuleJ.{w} Place ∧ Nat.card ((Pt.star : Place) ⟶ .star) = 4 ∧
      ¬ ∀ q : (Pt.star : Place) ⟶ .star, q = 𝟙 _) := by
  have key : ∀ (A : Type u) [Groupoid.{v} A] (C : Triple A ⥤ Type w),
      (∀ (x : A) (q : x ⟶ x), Nonempty (C.obj ⟨x, x, q⟩) ↔ q = 𝟙 x) →
        ∀ (a : A) (q : a ⟶ a), q = 𝟙 a := fun A _ C h a q => by
    obtain ⟨d⟩ := (h a (𝟙 a)).2 rfl
    exact (h a q).1 ⟨C.map (toTriple ⟨a, a, q⟩) d⟩
  have many : ¬ ∀ q : (Pt.star : Place) ⟶ .star, q = 𝟙 _ := fun h =>
    absurd (h (byQuarters 1)) (by decide : ¬ (Multiplicative.ofAdd 1 : Turn) = 1)
  refine ⟨key, ?_, ⟨fun A C d a q => ⟨J d q⟩, fun A a q => ⟨invComp q⟩⟩,
    fun A a => ⟨refl (refl a)⟩, ruleJ Place, Nat.card_zmod 4, many⟩
  rintro ⟨C, h⟩
  refine many fun q => ?_
  obtain ⟨d⟩ := (h .star (𝟙 _)).2 rfl
  exact (h .star q).1 ⟨C.map (toTriple ⟨.star, .star, q⟩) d⟩

/-- A function that decides equality in `A`: for any two elements a proof that they are equal, or a proof
that they are not -/
abbrev Decides (A : Type u) : Type u := (x y : A) → (x ≐ y) ⊕ ((x ≐ y) → Empty)

/-- The official proof: what the function returned, if this is a proof of the equation. If it is a
refutation, `p` contradicts it. -/
def official {X : Type u} (s : X ⊕ (X → Empty)) (p : X) : X :=
  Sum.rec (motive := fun _ => X) (fun k => k) (fun n => (n p).elim) s

/-- The official proof does not depend on `p`. -/
def officialSame {X : Type u} (s : X ⊕ (X → Empty)) (p q : X) : official s p ≐ official s q :=
  Sum.rec (motive := fun s => official s p ≐ official s q) (fun k => refl k)
    (fun n => (n p).elim) s

/-- Every proof `q` of `x = y` is equal to `k(x, x)⁻¹ · k(x, y)`, by the rule J. -/
def compare {A : Type u} (k : Decides A) {x y : A} (q : x ≐ y) :
    comp (inv (official (k x x) (refl x))) (official (k x y) q) ≐ q :=
  J (C := fun x y q => comp (inv (official (k x x) (refl x))) (official (k x y) q) ≐ q)
    (fun x => invComp (official (k x x) (refl x))) q

/-- Where equality can be decided, any two proofs of an equation are equal. Only the rule J is used for
the proofs of equations. -/
def onlyOne {A : Type u} (k : Decides A) {x y : A} (p q : x ≐ y) : p ≐ q :=
  comp (inv (compare k p)) (comp
    (ap (comp (inv (official (k x x) (refl x)))) (officialSame (k x y) p q)) (compare k q))

/-- For the natural numbers there is a function that decides equality. -/
def decideNat : Decides ℕ := fun x y =>
  if h : x = y then .inl (h ▸ refl x) else .inr fun q => (h (toEq q)).elim

/-- In a groupoid: the family `(x, y) ↦ (x = y) + ¬(x = y)` over the pairs of things. A pair `(u, v)` of
arrows carries a proof `r` of `x = y` to `u⁻¹ · r · v`. -/
def decision (A : Type u) [Groupoid.{v} A] : A × A ⥤ Type v where
  obj p := (p.1 ⟶ p.2) ⊕ ((p.1 ⟶ p.2) → Empty)
  map f := TypeCat.ofHom (Sum.map (fun r => Groupoid.inv f.1 ≫ r ≫ f.2)
    fun n r => n (f.1 ≫ r ≫ Groupoid.inv f.2))
  map_id p := by
    ext s
    rcases s with r | n
    · simp [Groupoid.inv_eq_inv]
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  map_comp f g := by
    ext s
    rcases s with r | n
    · simp [Groupoid.inv_eq_inv]
    · exact congrArg Sum.inr (Subsingleton.elim _ _)

/-- In a groupoid a function that decides equality leaves only one arrow between two things. -/
theorem one_arrow (A : Type u) [Groupoid.{v} A] (k : ∀ p, (decision A).obj p)
    (hk : IsElement (decision A) k) (a : A) (q : a ⟶ a) : q = 𝟙 a := by
  have h := hk (x := (a, a)) (y := (a, a)) (𝟙 a, q)
  generalize k (a, a) = s at h
  rcases s with r | n
  · have h1 : Groupoid.inv (𝟙 a) ≫ r ≫ q = r := Sum.inl.inj h
    rw [Groupoid.inv_eq_inv, IsIso.inv_id, Category.id_comp] at h1
    rw [← cancel_epi r, h1, Category.comp_id]
  · exact (n (𝟙 a)).elim

/-- Drill `dev.logic.objects.identity.finger-on-the-corner/if-one-can-decide`. If a function decides
equality in `A`, then the trivial proof is a proof of `a = a`, and any two proofs of `a = a'` are equal;
this is made with the rule J alone. In the reading as a groupoid, where there can be many proofs, a
function that decides leaves exactly one proof of `a = a`: so not none, not two, and not any number. For
the natural numbers there is such a function; for the place of the sheet, with its four proofs, there is
none. -/
theorem if_one_can_decide :
    (∀ A : Type u, Decides A → (∀ a : A, Nonempty (a ≐ a)) ∧
      ∀ (a a' : A) (p q : a ≐ a'), Nonempty (p ≐ q)) ∧
    (∀ (A : Type u) [Groupoid.{v} A], (∃ k, IsElement (decision A) k) →
      ∀ a : A, Nat.card (a ⟶ a) = 1 ∧ ∀ q : a ⟶ a, q = 𝟙 a) ∧
    Nonempty (Decides ℕ) ∧
    (Nat.card ((Pt.star : Place) ⟶ .star) = 4 ∧ ¬ ∃ k, IsElement (decision Place) k) := by
  refine ⟨fun A k => ⟨fun a => ⟨refl a⟩, fun _ _ p q => ⟨onlyOne k p q⟩⟩, fun A _ ⟨k, hk⟩ a => ?_,
    ⟨decideNat⟩, Nat.card_zmod 4, fun ⟨k, hk⟩ => ?_⟩
  · have h := one_arrow A k hk a
    exact ⟨Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => (h p).trans (h q).symm⟩, ⟨𝟙 a⟩⟩, h⟩
  · exact absurd (one_arrow Place k hk .star (byQuarters 1))
      (by decide : ¬ (Multiplicative.ofAdd 1 : Turn) = 1)

end

end Arche.Drills.Items.FingerOnTheCorner
