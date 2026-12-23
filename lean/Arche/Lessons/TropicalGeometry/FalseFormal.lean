import Arche.Lessons.TropicalGeometry.Roots

namespace Arche.Lessons.TropicalGeometry.FalseFormal

open Finset Univariate

/-- The function of a quadratic tropical polynomial. -/
theorem trop3 (a : Fin 3 → WithTop ℝ) (x : ℝ) :
    trop (n := 2) a x = min (a 0) (min (a 1 + (x : ℝ)) (a 2 + ((2 * x : ℝ) : WithTop ℝ))) := by
  simp [trop, Fin.univ_succ]

/-- `min(0, 2x) ≤ x`, because `x` is the mean of `0` and `2x`. -/
theorem mean (x : ℝ) : min 0 (2 * x) ≤ x := by
  rcases le_total 0 x with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- A middle coefficient `b ≥ 0` has no influence. -/
theorem middle (b : ℝ) (hb : 0 ≤ b) (x : ℝ) :
    trop (n := 2) ![0, (b : WithTop ℝ), 0] x = ((min 0 (2 * x) : ℝ) : WithTop ℝ) := by
  rw [trop3]
  have h : min (0 : ℝ) (min (b + x) (2 * x)) = min 0 (2 * x) := by
    have := mean x
    refine le_antisymm (min_le_min_left _ (min_le_right _ _)) (le_min (min_le_left _ _) ?_)
    exact le_min (by linarith) (min_le_right _ _)
  rw [← h]
  simp

/-- The refuted claim: the function determines the coefficients. -/
def Claim : Prop := ∀ (n : ℕ) (a b : Fin (n + 1) → ℝ),
  (∀ x : ℝ, trop (fun i => (a i : WithTop ℝ)) x = trop (fun i => (b i : WithTop ℝ)) x) →
    ∀ i, a i = b i

theorem refuted : ¬ Claim := by
  intro h
  have e : ∀ b : ℝ, (fun i => ((![0, b, 0] : Fin 3 → ℝ) i : WithTop ℝ)) =
      ![0, (b : WithTop ℝ), 0] := fun b => by ext i; fin_cases i <;> rfl
  have := h 2 ![0, 1, 0] ![0, 2, 0] (fun x => by
    rw [e, e, middle 1 zero_le_one, middle 2 zero_le_two]) 1
  norm_num at this

/-- The formal product: the coefficient of `x^k` is `min_{i+j=k} (a_i + b_j)`. -/
noncomputable def fmul {m n : ℕ} (a : Fin (m + 1) → WithTop ℝ) (b : Fin (n + 1) → WithTop ℝ) :
    Fin (m + n + 1) → WithTop ℝ :=
  fun k => (univ.filter fun p : Fin (m + 1) × Fin (n + 1) => (p.1 : ℕ) + p.2 = k).inf
    fun p => a p.1 + b p.2

/-- The formal linear factor `x ⊕ r`. -/
def lin (r : WithTop ℝ) : Fin (1 + 1) → WithTop ℝ := ![r, 0]

theorem lin_mul (r s : WithTop ℝ) : fmul (lin r) (lin s) = ![r + s, min r s, 0] := by
  have e0 : (univ.filter fun p : Fin (1 + 1) × Fin (1 + 1) => (p.1 : ℕ) + p.2 = 0) = {(0, 0)} := by
    decide
  have e1 : (univ.filter fun p : Fin (1 + 1) × Fin (1 + 1) => (p.1 : ℕ) + p.2 = 1) =
    {(0, 1), (1, 0)} := by decide
  have e2 : (univ.filter fun p : Fin (1 + 1) × Fin (1 + 1) => (p.1 : ℕ) + p.2 = 2) = {(1, 1)} := by
    decide
  funext k
  fin_cases k
  · change (univ.filter fun p : Fin (1 + 1) × Fin (1 + 1) => (p.1 : ℕ) + p.2 = 0).inf _ = r + s
    rw [e0]; simp [lin]
  · change (univ.filter fun p : Fin (1 + 1) × Fin (1 + 1) => (p.1 : ℕ) + p.2 = 1).inf _ = min r s
    rw [e1]; simp [lin]
  · change (univ.filter fun p : Fin (1 + 1) × Fin (1 + 1) => (p.1 : ℕ) + p.2 = 2).inf _ = 0
    rw [e2]; simp [lin]

/-- The function of `(x ⊕ r) ⊙ (x ⊕ s)` is `min(x, r) + min(x, s)`. -/
theorem trop_lin_mul (r s : WithTop ℝ) (x : ℝ) : trop (n := 2) ![r + s, min r s, 0] x =
    min (x : WithTop ℝ) r + min (x : WithTop ℝ) s := by
  rw [trop3]
  have h2 : ((2 * x : ℝ) : WithTop ℝ) = (x : WithTop ℝ) + x := by rw [two_mul, WithTop.coe_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add, h2]
  rw [min_add_add_right_aux]
where
  min_add_add_right_aux : min (r + s) (min (min r s + x) ((x : WithTop ℝ) + x)) =
      min (x : WithTop ℝ) r + min (x : WithTop ℝ) s := by
    induction r using WithTop.recTopCoe with
    | top =>
      induction s using WithTop.recTopCoe with
      | top => simp
      | coe s =>
        simp only [WithTop.top_add, min_eq_right le_top, min_eq_left le_top]
        norm_cast
        rw [min_add_add_right, ← min_comm, add_comm]
    | coe r =>
      induction s using WithTop.recTopCoe with
      | top =>
        simp only [WithTop.add_top, min_eq_right le_top, min_eq_left le_top]
        norm_cast
        rw [min_add_add_right, ← min_comm]
      | coe s =>
        norm_cast
        rcases le_total x r with h1 | h1 <;> rcases le_total x s with h2 | h2 <;>
          rcases le_total r s with h3 | h3 <;>
          simp only [min_def] <;> split_ifs <;> linarith

/-- The only formal product of linear factors with the function `min(0, 2x)` is `(0, 0, 0)`. -/
theorem only_zero (c r s : WithTop ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : (fun k => c + fmul (lin r) (lin s) k) = ![0, (b : WithTop ℝ), 0]) : b = 0 := by
  rw [lin_mul] at h
  have hc : c = 0 := by simpa using congrFun h 2
  subst hc
  simp only [zero_add] at h
  have h' : ![r + s, min r s, 0] = ![0, (b : WithTop ℝ), 0] := h
  have h1 : IsRoots (n := 2) ![0, (b : WithTop ℝ), 0] {r, s} := by
    refine ⟨rfl, fun x => ?_⟩
    rw [← h', trop_lin_mul]
    simp [Fin.last]
  have h2 : IsRoots (n := 2) ![0, (b : WithTop ℝ), 0] {0, 0} := by
    refine ⟨rfl, fun x => ?_⟩
    have := trop_lin_mul 0 0 x
    rw [show (![0 + 0, min 0 0, 0] : Fin 3 → WithTop ℝ) = ![0, ((0 : ℝ) : WithTop ℝ), 0] by simp,
      middle 0 le_rfl] at this
    rw [middle b hb, this]
    simp [Fin.last]
  have h3 := (Roots.roots (n := 2) (a := ![0, (b : WithTop ℝ), 0])
    (by simp [Fin.last])).1.unique h1 h2
  have hr : r = 0 := by
    have : r ∈ ({0, 0} : Multiset (WithTop ℝ)) := h3 ▸ (by simp)
    simpa using this
  have hs : s = 0 := by
    have : s ∈ ({0, 0} : Multiset (WithTop ℝ)) := h3 ▸ (by simp)
    simpa using this
  have := congrFun h' 1
  simp only [hr, hs, min_self, Matrix.cons_val_one, Matrix.cons_val_zero] at this
  exact_mod_cast this.symm

/-- geo.tropical.false-formal.witness. The claim is false, for `(0,1,0)` and `(0,2,0)`. And what is
true: both have the function `min(x,0) + min(x,0)`; the formal product `(x ⊕ 0) ⊙ (x ⊕ 0)` has the
coefficients `(0,0,0)`; neither polynomial is formally `c ⊙ (x ⊕ r) ⊙ (x ⊕ s)`; and `(0,0,0)` has
this function and is, coefficient by coefficient, the smallest such list. -/
theorem false_formal : ¬ Claim ∧
    (∀ x : ℝ, trop (n := 2) ![0, 1, 0] x = trop (n := 2) ![0, 2, 0] x) ∧
    (∀ x : ℝ, trop (n := 2) ![0, 1, 0] x = min (x : WithTop ℝ) 0 + min (x : WithTop ℝ) 0) ∧
    fmul (lin 0) (lin 0) = ![0, 0, 0] ∧
    (∀ c r s : WithTop ℝ, (fun k => c + fmul (lin r) (lin s) k) ≠ ![0, 1, 0] ∧
      (fun k => c + fmul (lin r) (lin s) k) ≠ ![0, 2, 0]) ∧
    (∀ x : ℝ, trop (n := 2) ![0, 0, 0] x = trop (n := 2) ![0, 1, 0] x) ∧
    ∀ a : Fin 3 → WithTop ℝ, (∀ x : ℝ, trop (n := 2) a x = trop (n := 2) ![0, 1, 0] x) →
      ∀ i, 0 ≤ a i := by
  have m0 := middle 0 le_rfl
  have m1 := middle 1 zero_le_one
  have m2 := middle 2 zero_le_two
  norm_cast at m0 m1
  rw [WithTop.coe_ofNat] at m2
  have z : fmul (lin 0) (lin 0) = ![0, 0, 0] := by rw [lin_mul]; simp
  refine ⟨refuted, fun x => by rw [m1, m2], fun x => ?_, z, fun c r s => ⟨fun h => ?_, fun h => ?_⟩,
    fun x => by rw [m0, m1], fun a ha i => ?_⟩
  · rw [← trop_lin_mul, m1, ← m0]; simp
  · exact one_ne_zero (only_zero c r s 1 zero_le_one (by exact_mod_cast h))
  · exact two_ne_zero (only_zero c r s 2 zero_le_two (by exact_mod_cast h))
  · have h0 := ha 0
    rw [m1] at h0
    have h1 : trop (n := 2) a 0 ≤ a i + (((i : ℕ) * (0 : ℝ) : ℝ) : WithTop ℝ) :=
      inf_le (f := fun i : Fin (2 + 1) => a i + (((i : ℕ) * (0 : ℝ) : ℝ) : WithTop ℝ)) (mem_univ i)
    rw [h0] at h1
    simpa using h1

end Arche.Lessons.TropicalGeometry.FalseFormal
