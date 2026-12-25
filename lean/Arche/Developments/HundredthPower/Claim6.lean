import Arche.Lessons.CharPoly.Nilpotent

set_option autoImplicit false

namespace Arche.Developments.HundredthPower.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.annihilate.nilpotent.hundredth-power`, stated in the
problem "Tasks that wait for each other". `V` is the finite set and `r x y` the relation (on the
page: the task `y` waits directly for the task `x`).
-/

open Classical in
/-- The matrix with the entry 1 in the place `(x, y)` if `r x y` holds, and 0 otherwise. -/
noncomputable def adj {V : Type*} (r : V → V → Prop) : Matrix V V ℚ :=
  Matrix.of fun x y => if r x y then 1 else 0

/-- The chains `x = z 0, z 1, ..., z k = y` of length `k`, each member related to the next. -/
def Chain {V : Type*} (r : V → V → Prop) (k : ℕ) (x y : V) : Type _ :=
  {z : Fin (k + 1) → V // z 0 = x ∧ z (Fin.last k) = y ∧ ∀ i : Fin k, r (z i.castSucc) (z i.succ)}

variable {V : Type*} {r : V → V → Prop}

instance [Finite V] (k : ℕ) (x y : V) : Finite (Chain r k x y) :=
  inferInstanceAs (Finite {_z : Fin (k + 1) → V // _})

/-- A chain of length `k + 1` from `x` is a first step and a chain of length `k` from there. -/
def chainSucc (k : ℕ) (x y : V) :
    Chain r (k + 1) x y ≃ Σ w : {w // r x w}, Chain r k w.1 y where
  toFun c := ⟨⟨c.1 1, by have h := c.2.2.2 0; rw [Fin.castSucc_zero, c.2.1] at h; exact h⟩,
    ⟨fun i => c.1 i.succ, rfl, c.2.2.1, fun i => c.2.2.2 i.succ⟩⟩
  invFun s := ⟨Fin.cons x s.2.1, rfl, s.2.2.2.1, fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := s.1.2
      rw [← s.2.2.1] at h
      exact h
    · exact s.2.2.2.2 j⟩
  left_inv c := by
    refine Subtype.ext (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => rfl) i
    exact c.2.1.symm
  right_inv := by
    rintro ⟨⟨w, hw⟩, ⟨z, h0, h⟩⟩
    change z 0 = w at h0
    subst h0
    rfl

/-- The entry `(x, y)` of the `k`-th power counts the chains of length `k` from `x` to `y`. -/
theorem pow_apply [Fintype V] [DecidableEq V] (k : ℕ) (x y : V) :
    (adj r ^ k) x y = Nat.card (Chain r k x y) := by
  classical
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      have : Unique (Chain r 0 x x) :=
        { default := ⟨fun _ => x, rfl, rfl, fun i => i.elim0⟩
          uniq := fun c => Subtype.ext (funext fun i => by
            rw [Fin.fin_one_eq_zero i]; exact c.2.1) }
      simp
    · have : IsEmpty (Chain r 0 x y) := ⟨fun c => h (c.2.1.symm.trans c.2.2.1)⟩
      simp
  | succ k ih =>
    have hs := Finset.sum_subtype (Finset.univ.filter fun w => r x w) (F := inferInstance)
      (p := fun w => r x w)
      (by simp) fun w => (Nat.card (Chain r k w y) : ℚ)
    rw [pow_succ', Matrix.mul_apply, Nat.card_congr (chainSucc k x y), Nat.card_sigma,
      Nat.cast_sum, ← hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih, adj, Matrix.of_apply, ite_mul, one_mul, zero_mul]

/-- The trace criterion, for matrices whose rows and columns are numbered by any finite set. -/
theorem nilpotent_iff_trace [Fintype V] [DecidableEq V] (A : Matrix V V ℚ) :
    IsNilpotent A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → (A ^ k).trace = 0 := by
  let e := Fintype.equivFin V
  let f := Matrix.reindexAlgEquiv ℚ ℚ e
  have h1 : IsNilpotent (f A) ↔ IsNilpotent A := IsNilpotent.map_iff f.injective
  rw [← h1, Arche.Lessons.CharPoly.Nilpotent.traces]
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [← map_pow]
  have : (f (A ^ k)).trace = (A ^ k).trace := by
    simp only [Matrix.trace, Matrix.diag, f, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact e.symm.sum_comp fun i => (A ^ k) i i
  rw [this]

/-- Let `r` be a relation on a finite set `V` and `A` its matrix of zeros and ones over the rational
numbers. The entry `(x, y)` of `A ^ k` is the number of chains of length `k` from `x` to `y`. There
is no closed chain of length at least 1 exactly if `A` is nilpotent, and exactly if
`A ^ k` has the trace 0 for `k = 1, ..., n`, where `n` is the number of elements. In that case the
elements can be numbered `0, ..., n - 1` so that the relation only goes from smaller to larger
numbers. -/
theorem certificate {V : Type*} [Fintype V] [DecidableEq V] (r : V → V → Prop) :
    (∀ (k : ℕ) (x y : V), (adj r ^ k) x y = Nat.card (Chain r k x y)) ∧
    ((∀ k : ℕ, 1 ≤ k → ∀ x : V, IsEmpty (Chain r k x x)) ↔ IsNilpotent (adj r)) ∧
    ((∀ k : ℕ, 1 ≤ k → ∀ x : V, IsEmpty (Chain r k x x)) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → (adj r ^ k).trace = 0) ∧
    ((∀ k : ℕ, 1 ≤ k → ∀ x : V, IsEmpty (Chain r k x x)) →
      ∃ e : V ≃ Fin (Fintype.card V), ∀ x y : V, r x y → e x < e y) := by
  have key : (∀ k : ℕ, 1 ≤ k → ∀ x : V, IsEmpty (Chain r k x x)) ↔ IsNilpotent (adj r) := by
    constructor
    · intro h
      rw [nilpotent_iff_trace]
      intro k hk _
      refine Finset.sum_eq_zero fun x _ => ?_
      have := h k hk x
      rw [Matrix.diag_apply, pow_apply, Nat.card_of_isEmpty, Nat.cast_zero]
    · intro h k hk x
      have ht : (adj r ^ k).trace = 0 :=
        (Matrix.isNilpotent_trace_of_isNilpotent (h.pow_of_pos (by omega))).eq_zero
      have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by
        rw [Matrix.diag_apply, pow_apply]; positivity)).1 ht x (Finset.mem_univ x)
      rw [Matrix.diag_apply, pow_apply, Nat.cast_eq_zero, Nat.card_eq_zero] at hx
      exact hx.resolve_right fun hi => hi.not_finite inferInstance
  refine ⟨pow_apply, key, key.trans (nilpotent_iff_trace _), fun h => ?_⟩
  have chain : ∀ x y : V, Relation.TransGen r x y → ∃ k : ℕ, 1 ≤ k ∧ Nonempty (Chain r k x y) := by
    intro x y hxy
    induction hxy using Relation.TransGen.head_induction_on with
    | single hs =>
      exact ⟨1, le_rfl, ⟨(chainSucc 0 _ _).symm
        ⟨⟨y, hs⟩, ⟨fun _ => y, rfl, rfl, fun i => i.elim0⟩⟩⟩⟩
    | head hs _ ih =>
      obtain ⟨k, _, ⟨c⟩⟩ := ih
      exact ⟨k + 1, by omega, ⟨(chainSucc k _ _).symm ⟨⟨_, hs⟩, c⟩⟩⟩
  have irr : ∀ x : V, ¬ Relation.TransGen r x x := fun x hx => by
    obtain ⟨k, hk, ⟨c⟩⟩ := chain x x hx
    exact (h k hk x).false c
  let _ : PartialOrder V :=
    { le := Relation.ReflTransGen r
      le_refl := fun _ => .refl
      le_trans := fun _ _ _ => .trans
      le_antisymm := fun x y hxy hyx => by
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hxy with h1 | h1
        · exact h1.symm
        · exact (irr x (h1.trans_left hyx)).elim }
  let _ : Fintype (LinearExtension V) := ‹Fintype V›
  let e : LinearExtension V ≃o Fin (Fintype.card V) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension V) rfl).symm
  refine ⟨e.toEquiv, fun x y hxy => ?_⟩
  have hle : toLinearExtension x ≤ toLinearExtension y :=
    toLinearExtension.monotone (Relation.ReflTransGen.single hxy)
  have hne : x ≠ y := by
    rintro rfl
    exact irr x (.single hxy)
  exact e.lt_iff_lt.2 (lt_of_le_of_ne hle hne)

end Arche.Developments.HundredthPower.Claim6
