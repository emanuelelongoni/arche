import Arche.Lessons.GroupProofs.FreePresentations1.Shared
import Mathlib.Tactic.Group

/-!
# Consequences of relators: the group of words modulo moves
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations1.WordsModuloMoves

open FreePresentations2.Shared FreeWords1.FreeEquivalence Shared Relation
open FreeGroup (invRev)

universe u

variable {X : Type u} (R : Set (Word X))

/-- `u ≈ v`: moves carry `u` to `v`. -/
def movesSetoid : Setoid (Word X) := ⟨Moves R, fun _ => .refl, Moves.symm, Moves.trans⟩

/-- The set `Q` of the classes of words modulo moves. -/
def Q : Type u := Quotient (movesSetoid R)

/-- The class `[w]`. -/
def cls (w : Word X) : Q R := Quotient.mk (movesSetoid R) w

variable {R}

lemma cls_eq {u v : Word X} : cls R u = cls R v ↔ Moves R u v := Quotient.eq (r := movesSetoid R)

/-- The relation is a congruence for concatenation. -/
lemma append_congr {u u' v v' : Word X} (hu : Moves R u u') (hv : Moves R v v') :
    Moves R (u ++ v) (u' ++ v') := by
  have h₁ := hu.context [] v
  have h₂ := hv.context u' []
  simp only [List.append_nil, List.nil_append] at h₁ h₂
  exact h₁.trans h₂

/-- Formal inversion respects the relation. -/
lemma invRev_congr {u v : Word X} (h : Moves R u v) : Moves R (invRev u) (invRev v) := by
  -- `u⁻¹ → u⁻¹ v v⁻¹ → u⁻¹ u v⁻¹ → v⁻¹`
  have h₁ := ((moves_mul_inv (R := R) v).context (invRev u) []).symm
  have h₂ := h.symm.context (invRev u) (invRev v)
  have h₃ := (moves_inv_mul (R := R) u).context [] (invRev v)
  simp only [List.append_nil, List.nil_append, List.append_assoc] at h₁ h₂ h₃
  exact (h₁.trans h₂).trans h₃

/-- `Q` is a group under `[u][v] = [uv]`. -/
instance : Group (Q R) where
  mul := Quotient.map₂ (· ++ ·) fun _ _ hu _ _ hv => append_congr hu hv
  one := cls R []
  inv := Quotient.map invRev fun _ _ h => invRev_congr h
  mul_assoc := by
    rintro ⟨u⟩ ⟨v⟩ ⟨w⟩
    exact congrArg (cls R) (List.append_assoc u v w)
  one_mul := by rintro ⟨u⟩; rfl
  mul_one := by rintro ⟨u⟩; exact congrArg (cls R) (List.append_nil u)
  inv_mul_cancel := by rintro ⟨u⟩; exact cls_eq.2 (moves_inv_mul u)

lemma cls_mul (u v : Word X) : cls R u * cls R v = cls R (u ++ v) := rfl

lemma cls_nil : cls R [] = 1 := rfl

lemma cls_inv (u : Word X) : (cls R u)⁻¹ = cls R (invRev u) := rfl

/-- The value of `w` in `Q` under `x ↦ [x]` is `[w]`. -/
lemma val_cls (w : Word X) : val (fun x => cls R [(x, true)]) w = cls R w := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    have e : cls R (y :: w) = cls R [y] * cls R w := rfl
    rw [val_cons, ih, e]
    rcases y with ⟨x, b⟩
    cases b <;> rfl

/-- The relators hold in `Q`, by a move (M2). -/
lemma cls_relator {r : Word X} (h : r ∈ R) : cls R r = 1 :=
  cls_eq.2 (.single (.inr (by simpa using Ins.rel (R := R) [] [] r h)))

variable (R) in
/-- The homomorphism from the presented group to `Q` with `x̄ ↦ [x]`. -/
def toQ : Pres R →* Q R :=
  dyck (fun x => cls R [(x, true)]) fun r hr => (val_cls r).trans (cls_relator hr)

lemma toQ_bar (w : Word X) : toQ R (bar R w) = cls R w := (dyck_bar _ _ w).trans (val_cls w)

/-- A word freely equivalent to a conjugate followed by a product is again a product. -/
lemma isProduct_insert {p q r v : Word X} {ε : Bool} (hr : r ∈ R) (h : IsProduct R v)
    (e : FreeGroup.mk (p ++ q) =
      FreeGroup.mk p * FreeGroup.mk (sgn r ε) * (FreeGroup.mk p)⁻¹ * FreeGroup.mk v) :
    IsProduct R (p ++ q) := by
  obtain ⟨L, hL, e'⟩ := h
  refine ⟨(p, r, ε) :: L, fun t ht => ?_, freeEq_iff_mk.2 ?_⟩
  · rcases List.mem_cons.1 ht with rfl | ht
    exacts [hr, hL t ht]
  · have : blocks ((p, r, ε) :: L) = (p ++ sgn r ε ++ invRev p) ++ blocks L := rfl
    rw [e, this, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
      freeEq_iff_mk.1 e']

/-- One move carries products of conjugates to products of conjugates. -/
lemma isProduct_move {u v : Word X} (h : Move R u v) (hu : IsProduct R u) : IsProduct R v := by
  have pair (p q : Word X) (y : X × Bool) :
      rho (p ++ q) = rho (p ++ [y, (y.1, !y.2)] ++ q) := by
    have := freeEq_iff.1 (freeEq_insert p q [y])
    simpa [invRev] using this
  rcases h with h | h
  · cases h with
    | pair p q y => obtain ⟨L, hL, e⟩ := hu; exact ⟨L, hL, (pair p q y).symm.trans e⟩
    | rel p q r h =>
      -- `p r q` is `p r p⁻¹ · p q`
      rw [List.append_assoc]
      refine isProduct_insert (ε := true) h hu ?_
      simp only [sgn, Bool.cond_true, ← FreeGroup.mul_mk]; group
    | relInv p q r h =>
      rw [List.append_assoc]
      refine isProduct_insert (ε := false) h hu ?_
      simp only [sgn, Bool.cond_false, ← FreeGroup.mul_mk]; group
  · cases h with
    | pair p q y => obtain ⟨L, hL, e⟩ := hu; exact ⟨L, hL, (pair p q y).trans e⟩
    | rel p q r h =>
      -- `p q` is `p r⁻¹ p⁻¹ · p r q`
      refine isProduct_insert (ε := false) h hu ?_
      simp only [sgn, Bool.cond_false, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]; group
    | relInv p q r h =>
      refine isProduct_insert (ε := true) h hu ?_
      simp only [sgn, Bool.cond_true, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]; group

/-- Along a chain of moves that starts at the empty word every word is a product. -/
lemma isProduct_of_moves {w : Word X} (h : Moves R [] w) : IsProduct R w := by
  induction h with
  | refl => exact ⟨[], by simp, rfl⟩
  | tail _ s ih => exact isProduct_move s ih

/-- A product of conjugates of relators and their inverses has value `e`. -/
lemma bar_blocks (L : List (Word X × Word X × Bool)) (hL : ∀ t ∈ L, t.2.1 ∈ R) :
    bar R (blocks L) = 1 := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have ih := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
    have hr := bar_relator (hL t List.mem_cons_self)
    obtain ⟨u, r, ε⟩ := t
    have e : blocks ((u, r, ε) :: L) = (u ++ sgn r ε ++ invRev u) ++ blocks L := rfl
    simp only [bar] at ih hr ⊢
    rw [e, val_append, ih, val_append, val_append, val_invRev]
    cases ε <;> simp [sgn, val_invRev, hr]

/-- The equivalences: (1) ⇔ (3) ⇒ (2) ⇒ (1). -/
lemma equivalent (R : Set (Word X)) (w : Word X) :
    List.TFAE [bar R w = 1, IsProduct R w, Moves R w []] := by
  tfae_have 1 → 3 := fun h => cls_eq.1 (by rw [← toQ_bar, h, map_one]; rfl)
  tfae_have 3 → 1 := fun h => h.bar_eq
  tfae_have 3 → 2 := fun h => isProduct_of_moves h.symm
  tfae_have 2 → 1 := by
    rintro ⟨L, hL, e⟩
    rw [← mk_eq_bar, freeEq_iff_mk.1 e, mk_eq_bar, bar_blocks L hL]
  tfae_finish

/-- grp.free.consequence-of-relations.proof-words-modulo-moves.
For every set `R` of relators the three conditions are equivalent and (a), (b) hold; for every set `E`
of relations, read as relators, (c) holds; and the presented group is isomorphic to the group `Q` of
words modulo moves, by `w̄ ↦ [w]`. -/
theorem consequences :
    (∀ R : Set (Word X), Consequences R) ∧ (∀ E : Set (Word X × Word X), Relations E) ∧
      ∀ R : Set (Word X), ∃ f : Pres R ≃* Q R, ∀ w, f (bar R w) = cls R w := by
  refine ⟨fun R => consequences_of (equivalent R),
    fun E => relations_of (consequences_of (equivalent (relators E))).same_value, fun R =>
      ⟨MulEquiv.ofBijective (toQ R) ⟨(injective_iff_map_eq_one _).2 fun g hg => ?_, ?_⟩, toQ_bar⟩⟩
  · obtain ⟨w, rfl⟩ := bar_surjective R g
    rw [toQ_bar] at hg
    exact Moves.bar_eq (cls_eq.1 hg)
  · rintro ⟨w⟩
    exact ⟨bar R w, toQ_bar w⟩

end Arche.Lessons.GroupProofs.FreePresentations1.WordsModuloMoves
