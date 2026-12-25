import Arche.Developments.WhichHand.Claim3
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

namespace Arche.Developments.WhichHand.Claim5

open Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Function

/-!
Certificate for the claim `m5` of `dev.logic.sentences.symmetry.which-hand`, stated in the section
"To name is to break a symmetry": the table for the integers, and the mirror of space.
-/

/-! ### The table -/

/-- The language without any sign; there is still `=`. -/
def Bare : Language where
  Fn _ := Empty
  Rel _ := Empty

/-- A set without any further structure. -/
def bareStr (M : Type) : Str Bare M where
  fn f := f.elim
  rel r := r.elim

theorem bare_iso_iff {M : Type} (h : M → M) :
    IsIso (bareStr M) (bareStr M) h ↔ Bijective h :=
  ⟨fun hh => hh.bij, fun hb => ⟨hb, fun f => f.elim, fun r => r.elim⟩⟩

/-- The language with `+` and `<`. -/
def PlusOrd : Language where
  Fn := OpFn False False
  Rel := OrdRel

/-- The integers with `+` and `<`. -/
def plusOrdStr : Str PlusOrd ℤ where
  fn := (opStr False False ℤ).fn
  rel := (ordStr ℤ).rel

/-- An element that some symmetry moves has no name. -/
theorem not_named {L : Language} {S : Str L ℤ} {h : ℤ → ℤ} (hh : IsIso S S h) {n : ℤ}
    (hn : h n ≠ n) : ¬ DefinableSet S {n} := fun hD =>
  hn ((invariant_set hD hh n).1 rfl)

/-- A bijection of `ℤ` that respects `+` is `x` or `-x`. -/
theorem eq_id_or_neg {h : ℤ → ℤ} (hs : Surjective h) (hadd : ∀ x y, h (x + y) = h x + h y) :
    h = id ∨ h = fun x => -x := by
  have h1 : ∀ n, h n = n * h 1 := fun n => by
    simpa using map_zsmul (AddMonoidHom.mk' h hadd) n 1
  obtain ⟨m, hm⟩ := hs 1
  rw [h1] at hm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hm with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact Or.inl (funext fun n => by rw [h1, h2, mul_one, id])
  · exact Or.inr (funext fun n => by rw [h1, h2, mul_neg_one])

theorem plus_iso_iff (h : ℤ → ℤ) :
    IsIso (opStr False False ℤ) (opStr False False ℤ) h ↔ h = id ∨ h = fun x => -x := by
  constructor
  · exact fun hh => eq_id_or_neg hh.bij.surjective fun x y => hh.map_fn OpFn.add ![x, y]
  · rintro (rfl | rfl)
    · exact op_iso bijective_id (fun _ _ => rfl) False.elim False.elim False.elim
    · exact int_addition.1

theorem plusOrd_iso_iff (h : ℤ → ℤ) : IsIso plusOrdStr plusOrdStr h ↔ h = id := by
  constructor
  · intro hh
    rcases eq_id_or_neg hh.bij.surjective fun x y => hh.map_fn OpFn.add ![x, y] with h1 | h1
    · exact h1
    · have h2 : (0 : ℤ) < 1 ↔ h 0 < h 1 := hh.map_rel OrdRel.lt ![0, 1]
      rw [h1] at h2
      norm_num at h2
  · rintro rfl
    exact ⟨bijective_id, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- The formula `x + x = x`, which says that `x` is `0`; in the language with `+` and `<`. -/
def isZero (x : ℕ) : Formula PlusOrd := .eq (.app OpFn.add ![.var x, .var x]) (.var x)

theorem free_isZero (x : ℕ) : (isZero x).free ⊆ {x} := by
  rintro z (⟨i, h⟩ | h)
  · fin_cases i <;> exact h
  · exact h

theorem holds_isZero (x : ℕ) (a : ℕ → ℤ) : (isZero x).Holds plusOrdStr a ↔ a x = 0 := by
  change a x + a x = a x ↔ _
  omega

theorem zero_named : DefinableSet (opStr False False ℤ) {0} := by
  refine (definableSet_iff _ _).2 ⟨.eq (plus (.var 0) (.var 0)) (.var 0), 0, ?_, fun a => ?_⟩
  · intro z
    simp [Formula.free, vars_plus, Term.vars]
  · change a 0 = 0 ↔ a 0 + a 0 = a 0
    omega

/-! ### The mirror -/

/-- Space: `ℝ³` with its usual distance. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The mirror `(x, y, z) ↦ (-x, y, z)`. -/
def mirror (p : Space) : Space := !₂[-p 0, p 1, p 2]

/-- The only sign of the language of distances, a relation with four places. -/
inductive DistRel : ℕ → Type
  | same : DistRel 4

def Dist4 : Language where
  Fn _ := Empty
  Rel := DistRel

/-- Space with the relation "the distance of `a` and `b` is the distance of `c` and `d`". -/
noncomputable def distStr : Str Dist4 Space where
  fn f := f.elim
  rel | .same => {m | dist (m 0) (m 1) = dist (m 2) (m 3)}

/-- The determinant whose rows are the three differences `p₁ - p₀`, `p₂ - p₀`, `p₃ - p₀`. Its sign is the
orientation of the list of the four points. -/
noncomputable def orient (p : Fin 4 → Space) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 3 => p i.succ j - p 0 j)

theorem mirror_mirror (p : Space) : mirror (mirror p) = p := by
  ext i
  fin_cases i <;> simp [mirror]

theorem dist_mirror (p q : Space) : dist (mirror p) (mirror q) = dist p q := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, mirror]
  congr 1
  simp
  ring

theorem orient_mirror (p : Fin 4 → Space) : orient (fun i => mirror (p i)) = -orient p := by
  simp [orient, Matrix.det_fin_three, mirror]
  ring

theorem mirror_iso : IsIso distStr distStr mirror := by
  refine ⟨Involutive.bijective mirror_mirror, fun f => f.elim, fun r m => ?_⟩
  cases r
  change dist _ _ = dist _ _ ↔ dist (mirror _) (mirror _) = dist (mirror _) (mirror _)
  rw [dist_mirror, dist_mirror]

/-- The corner of a cube with its three neighbours. -/
noncomputable def corner : Fin 4 → Space :=
  ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]

theorem orient_corner : orient corner = 1 := by
  simp [orient, Matrix.det_fin_three, corner, Fin.succ]

/-- The claim `m5`. -/
theorem certificate :
    -- only `=`: every bijection is a symmetry, and no element is definable
    ((∀ h : ℤ → ℤ, IsIso (bareStr ℤ) (bareStr ℤ) h ↔ Bijective h) ∧
      ∀ n : ℤ, ¬ DefinableSet (bareStr ℤ) {n}) ∧
    -- `<`: the symmetries are exactly the shifts, and no element is definable
    ((∀ h : ℤ → ℤ, IsIso (ordStr ℤ) (ordStr ℤ) h ↔ ∃ n : ℤ, h = fun x => x + n) ∧
      ∀ n : ℤ, ¬ DefinableSet (ordStr ℤ) {n}) ∧
    -- `+`: the symmetries are exactly `x` and `-x`, and `0` is the only definable element
    ((∀ h : ℤ → ℤ, IsIso (opStr False False ℤ) (opStr False False ℤ) h ↔
        h = id ∨ h = fun x => -x) ∧
      ∀ n : ℤ, DefinableSet (opStr False False ℤ) {n} ↔ n = 0) ∧
    -- `+` and `<`: only the identity is a symmetry, and every element is definable
    ((∀ h : ℤ → ℤ, IsIso plusOrdStr plusOrdStr h ↔ h = id) ∧
      ∀ n : ℤ, DefinableSet plusOrdStr {n}) ∧
    -- the mirror of `ℝ³` is a bijection and its own inverse, keeps all distances, and so is a symmetry
    ((∀ p : Space, mirror p 0 = -p 0 ∧ mirror p 1 = p 1 ∧ mirror p 2 = p 2) ∧
      Bijective mirror ∧ (∀ p, mirror (mirror p) = p) ∧
      (∀ p q, dist (mirror p) (mirror q) = dist p q) ∧ IsIso distStr distStr mirror) ∧
    -- it exchanges the two orientations of lists of four points, and both of them occur
    ((∀ p : Fin 4 → Space, (0 < orient p ↔ orient (fun i => mirror (p i)) < 0) ∧
        (orient p < 0 ↔ 0 < orient (fun i => mirror (p i)))) ∧
      (∃ p, 0 < orient p) ∧ ∃ p, orient p < 0) ∧
    -- so the set of the positively oriented lists is not definable from equality of distances
    ¬ Definable distStr {p : Fin 4 → Space | 0 < orient p} := by
  have hc : 0 < orient corner := by rw [orient_corner]; exact one_pos
  have hm : orient (fun i => mirror (corner i)) < 0 := by
    rw [orient_mirror]; exact neg_neg_of_pos hc
  refine ⟨⟨bare_iso_iff, fun n => ?_⟩, ⟨fun h => ⟨fun hh => ⟨h 0, funext ?_⟩, ?_⟩, fun n => ?_⟩,
    ⟨plus_iso_iff, fun n => ⟨fun hD => ?_, ?_⟩⟩, ⟨plusOrd_iso_iff, ?_⟩,
    ⟨fun p => ⟨rfl, rfl, rfl⟩, mirror_iso.bij, mirror_mirror, dist_mirror, mirror_iso⟩,
    ⟨fun p => ?_, ⟨_, hc⟩, _, hm⟩, fun hD => ?_⟩
  · refine not_named ((bare_iso_iff _).2 (Equiv.swap n (n + 1)).bijective) ?_
    rw [Equiv.swap_apply_left]
    omega
  · obtain ⟨hb, hlt⟩ := ord_iso_iff.1 hh
    exact Claim3.eq_shift hb.surjective hlt
  · rintro ⟨n, rfl⟩
    exact shift_iso n
  · exact not_named (shift_iso 1) (by omega)
  · by_contra h0
    exact not_named int_addition.1 (by omega) hD
  · rintro rfl
    exact zero_named
  · exact Claim3.all_named (R := OrdRel.lt) (fun _ => Iff.rfl) free_isZero holds_isZero
  · rw [orient_mirror]
    constructor <;> constructor <;> intro h <;> linarith
  · exact lt_asymm hm ((invariant (hD.from ∅) mirror_iso (fun _ hb => hb.elim) corner).1 hc)

end Arche.Developments.WhichHand.Claim5
