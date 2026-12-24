import Arche.Lessons.Cells.AlexanderValues

/-! `top.knots.alexander.proof`, step 5 and the whole statement. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.Trefoil

open Arche.Lessons.Cells.Alexander
open Arche.Lessons.Knots Diagram Colouring
open AlexanderModule KnotPlane
open scoped LaurentPolynomial Matrix
open LaurentPolynomial (T)

/-- Running along the trefoil: lower and upper passages alternate. -/
def around : Equiv.Perm (Fin 3 × Bool) where
  toFun p := (p.1 + 2, !p.2)
  invFun p := (p.1 + 1, !p.2)
  left_inv := by decide
  right_inv := by decide

/-- The five regions: the middle, the outside, and three with two corners. -/
def number (s : Bool) (c : (Fin 3 × Bool) × Bool) : Fin 5 :=
  if s then (if c.1.2 = c.2 then (if c.2 then ⟨c.1.1 + 2, by omega⟩ else ⟨c.1.1 + 2, by omega⟩) else if c.1.2 then 0 else 1)
  else if c.1.2 = c.2 then (if c.2 then 0 else 1) else ⟨c.1.1 + 2, by omega⟩

def pick (s : Bool) (i : Fin 5) : (Fin 3 × Bool) × Bool :=
  if s then ![((0, true), false), ((0, false), true), ((0, true), true), ((1, true), true), ((2, true), true)] i
  else ![((0, true), true), ((0, false), false), ((0, true), false), ((1, true), false), ((2, true), false)] i

lemma regions (s : Bool) : Nat.card (Region around fun _ => s) = 5 := by
  have e : Region around (fun _ => s) ≃ Fin 5 :=
    { toFun := Quot.lift (number s) (by
        intro a b h
        cases h with
        | ne v h | nw v h | sw v h | se v h => obtain rfl : s = true := h; revert v; decide
        | ne' v h | nw' v h | sw' v h | se' v h => obtain rfl : s = false := h; revert v; decide)
      invFun := fun i => Quot.mk _ (pick s i)
      left_inv := by
        intro r
        induction r using Quot.ind with | _ a =>
        cases s
        · have h1 : ∀ v : Fin 3, (Quot.mk _ ((v, true), false) : Region around fun _ => false) =
            Quot.mk _ ((v, false), true) := fun v => Quot.sound (.ne' v rfl)
          have h2 : ∀ v : Fin 3, (Quot.mk _ ((v, true), true) : Region around fun _ => false) =
            Quot.mk _ ((v + 1, true), true) := fun v => Quot.sound (.nw' v rfl)
          have h4 : ∀ v : Fin 3, (Quot.mk _ ((v + 1, false), false) : Region around fun _ => false) =
            Quot.mk _ ((v, false), false) := fun v => Quot.sound (.se' v rfl)
          obtain ⟨⟨v, _ | _⟩, _ | _⟩ := a <;> fin_cases v
          all_goals first
            | rfl
            | exact h1 _
            | exact h2 _
            | exact (h4 _).symm
            | exact (h2 2).symm
            | exact h4 2
        · have h1 : ∀ v : Fin 3, (Quot.mk _ ((v, true), false) : Region around fun _ => true) =
            Quot.mk _ ((v + 1, true), false) := fun v => Quot.sound (.ne v rfl)
          have h2 : ∀ v : Fin 3, (Quot.mk _ ((v, true), true) : Region around fun _ => true) =
            Quot.mk _ ((v, false), false) := fun v => Quot.sound (.nw v rfl)
          have h3 : ∀ v : Fin 3, (Quot.mk _ ((v + 1, false), true) : Region around fun _ => true) =
            Quot.mk _ ((v, false), true) := fun v => Quot.sound (.sw v rfl)
          obtain ⟨⟨v, _ | _⟩, _ | _⟩ := a <;> fin_cases v
          all_goals first
            | rfl
            | exact h1 _
            | exact h2 _
            | exact (h3 _).symm
            | exact (h1 2).symm
            | exact h3 2
      right_inv := by cases s <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The diagram of the trefoil with three positive or three negative crossings. -/
def trefoil (s : Bool) : KnotDiagram (Fin 3) where
  next := around
  sign _ := s
  single := by
    have : ∀ p q, ∃ n : Fin 6, (around ^ (n : ℕ)) p = q := by decide
    exact fun p q => let ⟨n, h⟩ := this p q; ⟨n, h⟩
  planar := by rw [regions]; rfl

lemma upper_eq (s : Bool) (v : Fin 3) : (trefoil s).upper v = (trefoil s).start (v + 1) := by
  have := (trefoil s).arc_over v
  exact this.symm

lemma incoming_eq (s : Bool) (v : Fin 3) : (trefoil s).incoming v = (trefoil s).start (v + 2) := by
  have h : (trefoil s).incoming v = (trefoil s).upper (v + 1) := rfl
  rw [h, upper_eq, add_assoc]; rfl

/-- The list of crossings is, up to the names of the arcs, that of the certified trefoil diagram. -/
theorem trefoil_twist (s : Bool) : Chain (trefoil s).code (twist s) := by
  let e : Fin 3 ≃ (trefoil s).Arc := (Equiv.addRight (2 : Fin 3)).symm.trans ((Equiv.addRight (2 : Fin 3)).trans
    ((Equiv.addRight (1 : Fin 3)).trans (trefoil s).arcs))
  have he : ∀ v, e v = (trefoil s).start (v + 1) := fun v => by
    change (trefoil s).start _ = _
    congr 1
    revert v; decide
  refine .symm (.trans (.rename _ e) (.localMoves (.rel _ _ (.reorder ?_))))
  have hl : (Finset.univ : Finset (Fin 3)).toList.Perm [0, 1, 2] := by
    rw [List.perm_iff_count]
    intro a
    rw [List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
    revert a; decide
  refine List.Perm.trans (.of_eq ?_) (hl.map _).symm
  simp only [twist, List.map_cons, List.map_nil, Patch.rename, Wire.rename, wire, upper_eq, incoming_eq, he]
  rfl

lemma adjugate_three [inst : DecidableEq (Fin 3)] (P : Matrix (Fin 3) (Fin 3) Λ) :
    P.adjugate 0 0 = P 1 1 * P 2 2 - P 1 2 * P 2 1 := by
  obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
  rw [Matrix.adjugate_apply, Matrix.det_fin_three]
  simp [Matrix.updateRow_apply]

noncomputable section
open Classical

/-- Part (e), the determinant. -/
theorem trefoil_minor (s : Bool) (σ : Fin 3 ≃ (trefoil s).Arc) (v : Fin 3) :
    Associated (minor (trefoil s) σ v) (t ^ 2 - t + 1) := by
  refine (minors_associated _ σ (trefoil s).arcs v 0).trans (.of_eq ?_)
  have hs : ∀ a b : Fin 3, (Pi.single ((trefoil s).start a) 1 : (trefoil s).Arc → Λ) ((trefoil s).arcs b) =
      if b = a then 1 else 0 := fun a b => by
    rw [Pi.single_apply]
    exact if_congr (trefoil s).arcs.injective.eq_iff rfl rfl
  have hr : sq (trefoil s) (trefoil s).arcs = if s then !![1, -(1 - t), -t; -t, 1, -(1 - t); -(1 - t), -t, 1]
      else !![-t, -(1 - t), 1; 1, -t, -(1 - t); -(1 - t), 1, -t] := by
    ext1 x y
    change row (trefoil s) x ((trefoil s).arcs y) = _
    unfold row
    rw [upper_eq, incoming_eq]
    cases s
    · change (Pi.single _ 1 - (t • Pi.single _ 1 + (1 - t) • Pi.single _ 1) : _ → Λ) _ = _
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hs, smul_eq_mul]
      fin_cases x <;> fin_cases y <;> simp [Fin.ext_iff]
    · change (Pi.single _ 1 - (t • Pi.single _ 1 + (1 - t) • Pi.single _ 1) : _ → Λ) _ = _
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hs, smul_eq_mul]
      fin_cases x <;> fin_cases y <;> simp [Fin.ext_iff]
  have h3 := @adjugate_three (fun a b => Classical.propDecidable (a = b)) (sq (trefoil s) (trefoil s).arcs)
  rw [minor_eq]
  refine h3.trans ?_
  rw [hr]
  generalize t = u
  cases s
  · simp; ring
  · simp; ring

/-- `t²-t+1` is not a unit: its value at `-1` is `3`. -/
theorem not_unit : ¬ IsUnit (t ^ 2 - t + 1 : Λ) := fun h => by
  have := h.map (val (-1))
  rw [map_add, map_sub, map_pow, val_t, map_one, Int.isUnit_iff] at this
  norm_num at this

/-- Part (e): the trefoil is not trivial. -/
theorem trefoil_nontrivial (s : Bool) : ¬ Chain (trefoil s).code circle := fun h =>
  not_unit (((trefoil_minor s (trefoil s).arcs 0).symm.trans (trivial_knot _ h _ _)).isUnit_iff.mpr isUnit_one)

/-- The determinant that arises from `B` by leaving out the row of the crossing `v` and the column of the arc
`a`. The bijection `e` fixes the order of the remaining columns. -/
def cofactor {V : Type} [Fintype V] (K : KnotDiagram V) (v : V) (a : K.Arc)
    (e : {x // x ≠ v} ≃ {b // b ≠ a}) : Λ := (Matrix.of fun i j => row K i.1 (e j).1).det

lemma cofactor_minor {V : Type} [Fintype V] (K : KnotDiagram V) (v : V) (a : K.Arc)
    (e : {x // x ≠ v} ≃ {b // b ≠ a}) : ∃ s : V ≃ K.Arc, cofactor K v a e = minor K s v := by
  let u : {x // x = v} ≃ {b // b = a} := Equiv.ofUnique _ _
  let s : V ≃ K.Arc := (Equiv.sumCompl (· = v)).symm.trans ((Equiv.sumCongr u e).trans (Equiv.sumCompl (· = a)))
  refine ⟨s, ?_⟩
  unfold cofactor minor
  congr 1
  ext1 i j
  have : s j.1 = (e j).1 := by
    simp only [s, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_neg (p := (· = v)) j.2]
    rfl
  simp only [Matrix.of_apply, this]

/-- `top.knots.alexander.proof`, the whole statement. A knot diagram with at least one crossing is a
`KnotDiagram`; its list of crossings `code` and equivalence `Chain` are those of the certified files on knots,
and `circle` is the circle without crossings. `cofactor K v a e` is any of the determinants. -/
theorem certificate :
    (∀ u : Λ, IsUnit u ↔ ∃ k : ℤ, u = T k ∨ u = -T k) ∧
    -- (a)
    (∀ {A B : Type} (D : Code A) (E : Code B), Chain D E → Nonempty (Mod D ≃ₗ[Λ] Mod E)) ∧
    (∀ {V : Type} [Fintype V] (K : KnotDiagram V),
      -- (b)
      Nat.card K.Arc = Fintype.card V ∧
      (∀ v a e v' a' e', Associated (cofactor K v a e) (cofactor K v' a' e')) ∧
      (∀ {V' : Type} [Fintype V'] (K' : KnotDiagram V'), Chain K.code K'.code →
        ∀ v a e v' a' e', Associated (cofactor K v a e) (cofactor K' v' a' e')) ∧
      (Chain K.code circle → ∀ v a e, Associated (cofactor K v a e) 1) ∧
      ∀ v a e,
        -- (c)
        ((val 1 (cofactor K v a e) = 1 ∨ val 1 (cofactor K v a e) = -1) ∧ cofactor K v a e ≠ 0) ∧
        -- (d)
        ∀ p : ℕ, p.Prime →
          ((∃ f : Colors p K.code, ¬ ∀ a b, f.1 a = f.1 b) ↔ (p : ℤ) ∣ val (-1) (cofactor K v a e))) ∧
    -- (e)
    ¬ IsUnit (t ^ 2 - t + 1 : Λ) ∧
    ∀ s : Bool, Chain (trefoil s).code (twist s) ∧
      (∀ v a e, Associated (cofactor (trefoil s) v a e) (t ^ 2 - t + 1)) ∧ ¬ Chain (trefoil s).code circle := by
  refine ⟨unit_iff, fun D E h => AlexanderModule.invariant h, fun K => ⟨?_, ?_, ?_, ?_, ?_⟩, not_unit,
    fun s => ⟨trefoil_twist s, ?_, trefoil_nontrivial s⟩⟩
  · rw [← Nat.card_congr K.arcs, Nat.card_eq_fintype_card]
  · intro v a e v' a' e'
    obtain ⟨s, hs⟩ := cofactor_minor K v a e
    obtain ⟨s', hs'⟩ := cofactor_minor K v' a' e'
    rw [hs, hs']; exact minors_associated K s s' v v'
  · intro V' _ K' h v a e v' a' e'
    obtain ⟨s, hs⟩ := cofactor_minor K v a e
    obtain ⟨s', hs'⟩ := cofactor_minor K' v' a' e'
    rw [hs, hs']; exact alexander_invariant K K' h s v s' v'
  · intro h v a e
    obtain ⟨s, hs⟩ := cofactor_minor K v a e
    rw [hs]; exact trivial_knot K h s v
  · intro v a e
    obtain ⟨s, hs⟩ := cofactor_minor K v a e
    rw [hs]
    refine ⟨⟨value_one K s v, fun h => ?_⟩, fun p hp => value_neg_one K p hp s v⟩
    have := value_one K s v
    rw [h, map_zero] at this
    omega
  · intro v a e
    obtain ⟨σ, hs⟩ := cofactor_minor (trefoil s) v a e
    rw [hs]; exact trefoil_minor s σ v
end
end Arche.Lessons.Cells.Trefoil
