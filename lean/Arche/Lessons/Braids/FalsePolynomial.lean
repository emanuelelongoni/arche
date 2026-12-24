import Arche.Lessons.Braids.FourCrossings
import Arche.Lessons.Knots.Jones

/-! # The two trefoils have the same Alexander polynomial

The closed braids of `σ_1³` and `σ_1⁻³` in `B_2` are separated by the Jones polynomial, for the two
relations on diagrams that the certificates of this library know: Markov's operations on braids, and
the moves on the smoothed diagram of the certificate of `top.knots.jones`. -/

namespace Arche.Lessons.Braids.FalsePolynomial
open LaurentPolynomial Burau LinkGroupDef TemperleyLieb SplitLink
open Jones (J θ cube tr trR braid signs bracket curves weight)
open Knots.Bracket (Resolution eval δ)
open Knots.Bracket.Resolution

/-- The generator `σ_1` of `B_2`. -/
abbrev s1 : Braid 2 := TwoStrands.s1

/-! ### Two relations between closed braids -/

/-- Two braids are connected by Markov's operations. A braid with `m+1` strands is a pair `⟨m, β⟩`. -/
inductive Markov : (Σ m : ℕ, Braid (m + 1)) → (Σ m : ℕ, Braid (m + 1)) → Prop
  | conj {m : ℕ} (b g : Braid (m + 1)) : Markov ⟨m, b⟩ ⟨m, g * b * g⁻¹⟩
  | stab {m : ℕ} (b : Braid (m + 1)) :
      Markov ⟨m, b⟩ ⟨m + 1, Action.incl (Nat.le_succ _) b * σ (n := m + 2) (Fin.last m)⟩
  | stabInv {m : ℕ} (b : Braid (m + 1)) :
      Markov ⟨m, b⟩ ⟨m + 1, Action.incl (Nat.le_succ _) b * (σ (n := m + 2) (Fin.last m))⁻¹⟩
  | refl (x) : Markov x x
  | symm {x y} : Markov x y → Markov y x
  | trans {x y z} : Markov x y → Markov y z → Markov x z

lemma J_markov {x y : Σ m : ℕ, Braid (m + 1)} (h : Markov x y) : J x.2 = J y.2 := by
  induction h with
  | conj b g => exact (Jones.J_conj (by omega) b g).symm
  | stab b => exact (Jones.J_stab (by omega) b).1.symm
  | stabInv b => exact (Jones.J_stab (by omega) b).2.symm
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

lemma J_markov' {m m' : ℕ} {b : Braid (m + 1)} {c : Braid (m' + 1)} (h : Markov ⟨m, b⟩ ⟨m', c⟩) :
    J b = J c := by
  have := J_markov h
  dsimp only at this
  exact this

/-- The tree of the smoothings of a diagram with `m` crossings. The number `f s` belongs to the
state `s`; the left branch is the `A`-smoothing (`true`). -/
def tree : (m : ℕ) → ((Fin m → Bool) → ℕ) → Resolution
  | 0, f => leaf (f Fin.elim0)
  | m + 1, f => fork (tree m fun s => f (Fin.cons true s)) (tree m fun s => f (Fin.cons false s))

/-- The closed braid of the word `w`, as in the certificate of `top.knots.jones`: the sum of the signs
of its crossings and the tree of its smoothings, with the number of closed curves beyond the first. -/
noncomputable def diagram {n m : ℕ} (w : Fin m → Fin (n - 1) × Bool) : Knots.Jones.Data :=
  (signs w, tree m fun s => curves w s - 1)

variable {K : Type} [Field K] {a : K}

/-- The value of an element of `ℤ[A, A⁻¹]` at `A = a`. -/
noncomputable def val (ha : a ≠ 0) : Jones.Λ →+* K := eval₂ (Int.castRingHom K) (Units.mk0 a ha)

lemma val_T (ha : a ≠ 0) (k : ℤ) : val ha (T k) = a ^ k := by simp [val]

lemma val_dl (ha : a ≠ 0) : val ha Jones.dl = δ a := by
  rw [Jones.dl_eq, δ, map_sub, map_neg, map_pow, map_pow, val_T, val_T, zpow_one, zpow_neg_one]

lemma eval_tree (ha : a ≠ 0) : ∀ (m : ℕ) (f : (Fin m → Bool) → ℕ),
    eval a (tree m f) = ∑ s : Fin m → Bool, a ^ weight s * δ a ^ f s
  | 0, f => by
    have : ∀ s : Fin 0 → Bool, s = Fin.elim0 := fun s => funext fun i => i.elim0
    rw [tree, eval, Fintype.sum_eq_single Fin.elim0 fun s hs => (hs (this s)).elim]
    simp [weight]
  | m + 1, f => by
    have w : ∀ (c : Bool) (s : Fin m → Bool),
        weight (Fin.cons c s : Fin (m + 1) → Bool) = (if c then 1 else -1) + weight s := by
      intro c s; simp [weight, Fin.sum_univ_succ]
    have e : (∑ s : Fin (m + 1) → Bool, a ^ weight s * δ a ^ f s) =
        ∑ x : Bool × (Fin m → Bool), a ^ weight (Fin.cons x.1 x.2 : Fin (m + 1) → Bool) *
          δ a ^ f (Fin.cons x.1 x.2) :=
      (Equiv.sum_comp (Fin.consEquiv fun _ => Bool) fun s => a ^ weight s * δ a ^ f s).symm
    rw [tree, eval, eval_tree ha m, eval_tree ha m, e, Fintype.sum_prod_type, Fintype.sum_bool,
      Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_ <;> rw [w, zpow_add₀ ha] <;> simp [mul_assoc]

/-- `J(β)` is the Jones polynomial of the closed diagram. -/
lemma val_J (ha : a ≠ 0) {n m : ℕ} (hn : 1 ≤ n) (w : Fin m → Fin (n - 1) × Bool) :
    val ha (J (braid w)) = Knots.Jones.X a (diagram w) := by
  have c : val ha (cube : Jones.Λ) = -(a ^ 3) := by
    change val ha (-T 3) = _; rw [map_neg, val_T]; norm_cast
  have cz : val ha ((cube ^ (-signs w) : Jones.Λˣ) : Jones.Λ) = (-(a ^ 3)) ^ (-signs w) := by
    have := congrArg Units.val (map_zpow (Units.map (val ha).toMonoidHom) cube (-signs w))
    rw [Units.val_zpow_eq_zpow_val] at this
    refine Eq.trans this ?_
    congr 1
  rw [((Jones.jones n hn).2.2.2.2.2 m w).2, map_mul, cz, Knots.Jones.X, diagram, eval_tree ha, bracket,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, map_pow, val_T, val_dl]

lemma J_moves (ha : a ≠ 0) {n n' m m' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    {w : Fin m → Fin (n - 1) × Bool} {w' : Fin m' → Fin (n' - 1) × Bool}
    (h : Knots.Jones.Moves (diagram w) (diagram w')) :
    val ha (J (braid w)) = val ha (J (braid w')) := by
  rw [val_J ha hn, val_J ha hn', Knots.Jones.invariant ha h]

/-! ### The Jones polynomials of the two trefoils -/

/-- The trace of `(A + A⁻¹ e)³`, for `A = a` and for `A⁻¹ = a`. -/
lemma tr_cube {a b : Jones.Λ} (hab : a * b = 1) (hδ : Jones.dl = -a ^ 2 - b ^ 2) :
    tr 2 Jones.dl ((a • 1 + b • gen 2 Jones.dl 0) ^ 3) = a ^ 7 + a ^ 3 + b - b ^ 9 := by
  have t1 : tr 2 Jones.dl 1 = Jones.dl ^ 2 := Jones.tr_one Jones.dl
  have t2 : tr 2 Jones.dl (gen 2 Jones.dl 0) = Jones.dl := by
    have := Jones.tr_up_gen Jones.dl (n := 1) le_rfl 1
    rw [map_one, one_mul, Jones.tr_one, pow_one] at this
    exact this
  have sq : gen 2 Jones.dl 0 * gen 2 Jones.dl 0 = Jones.dl • gen 2 Jones.dl 0 := gen_sq Jones.dl _
  -- the element acts on `e` as the factor `-b³`
  have act : (a • 1 + b • gen 2 Jones.dl 0) * gen 2 Jones.dl 0 = (-b ^ 3) • gen 2 Jones.dl 0 := by
    have h : -b ^ 3 = a + b * Jones.dl := by rw [hδ]; linear_combination a * hab
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, sq, h]; module
  have p2 : (a • 1 + b • gen 2 Jones.dl 0) ^ 2 = (a ^ 2) • 1 + (1 - b ^ 4) • gen 2 Jones.dl 0 := by
    have h : a * b - b * b ^ 3 = 1 - b ^ 4 := by linear_combination hab
    rw [pow_two]
    nth_rewrite 2 [add_comm]
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, act, ← h]; module
  have p3 : (a • 1 + b • gen 2 Jones.dl 0) ^ 3 =
      (a ^ 3) • 1 + (a ^ 2 * b - b ^ 3 * (1 - b ^ 4)) • gen 2 Jones.dl 0 := by
    rw [pow_succ', p2, mul_add, mul_smul_comm, mul_smul_comm, act, mul_one]; module
  rw [p3, map_add, map_smul, map_smul, t1, t2, hδ, smul_eq_mul, smul_eq_mul]
  have h2 : a ^ 2 * b ^ 2 = 1 := by linear_combination (a * b + 1) * hab
  have h3 : a ^ 3 * b ^ 3 = 1 := by rw [← mul_pow, hab, one_pow]
  linear_combination (2 * a ^ 3 - b ^ 5) * h2 + b * h3 - a ^ 3 * hab

/-- The division by `δ` and by `(-A³)^e`. -/
lemma divide {a b : Jones.Λ} (hab : a * b = 1) (hδ : Jones.dl = -a ^ 2 - b ^ 2) :
    Jones.dl * (b ^ 4 + b ^ 12 - b ^ 16) = (-b ^ 3) ^ 3 * (a ^ 7 + a ^ 3 + b - b ^ 9) := by
  have h2 : a ^ 2 * b ^ 2 = 1 := by rw [← mul_pow, hab, one_pow]
  have h3 : a ^ 3 * b ^ 3 = 1 := by rw [← mul_pow, hab, one_pow]
  have h7 : a ^ 7 * b ^ 7 = 1 := by rw [← mul_pow, hab, one_pow]
  rw [hδ]
  linear_combination -(b ^ 2 + b ^ 10 - b ^ 14) * h2 + b ^ 2 * h7 + b ^ 6 * h3

lemma J_pos : J (s1 ^ 3) = T (-4) + T (-12) - T (-16) := by
  have t : (θ 2 (s1 ^ 3) : TL 2 Jones.dl) =
      ((T 1 : Jones.Λ) • 1 + (T (-1) : Jones.Λ) • gen 2 Jones.dl 0) ^ 3 := by
    rw [map_pow, Units.val_pow_eq_pow_val, Jones.θ_σ]
  have c : ((cube ^ (-(e (s1 ^ 3))) : Jones.Λˣ) : Jones.Λ) = (-T (-1) ^ 3) ^ 3 := by
    have : -(e (s1 ^ 3)) = -((3 : ℕ) : ℤ) := by rw [e_pow, e_σ]; rfl
    rw [this, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, T_pow]; rfl
  apply mul_left_cancel₀ Jones.dl_ne_zero
  rw [Jones.dl_J (by omega), t, tr_cube Jones.AA Jones.dl_eq, c, ← divide Jones.AA Jones.dl_eq,
    T_pow, T_pow, T_pow]
  rfl

/-- The inverse of `A + A⁻¹ e` is `A⁻¹ + A e`, so `A` and `A⁻¹` change places. -/
lemma J_neg : J (s1 ^ 3)⁻¹ = T 4 + T 12 - T 16 := by
  have t : (θ 2 (s1 ^ 3)⁻¹ : TL 2 Jones.dl) =
      ((T (-1) : Jones.Λ) • 1 + (T 1 : Jones.Λ) • gen 2 Jones.dl 0) ^ 3 := by
    rw [← inv_pow, map_pow, Units.val_pow_eq_pow_val, Jones.θ_σ_inv]
  have c : ((cube ^ (-(e (s1 ^ 3)⁻¹)) : Jones.Λˣ) : Jones.Λ) = (-T 1 ^ 3) ^ 3 := by
    have : -(e (s1 ^ 3)⁻¹) = ((3 : ℕ) : ℤ) := by rw [e_inv, e_pow, e_σ]; rfl
    rw [this, zpow_natCast, Units.val_pow_eq_pow_val, T_pow]; rfl
  apply mul_left_cancel₀ Jones.dl_ne_zero
  rw [Jones.dl_J (by omega), t, tr_cube Jones.AA' Jones.dl_eq', c, ← divide Jones.AA' Jones.dl_eq',
    T_pow, T_pow, T_pow]
  rfl

lemma J_ne : val (a := (2 : ℚ)) two_ne_zero (J (s1 ^ 3)) ≠
    val (a := (2 : ℚ)) two_ne_zero (J (s1 ^ 3)⁻¹) := by
  rw [J_pos, J_neg]
  simp only [map_add, map_sub, val_T]
  norm_num

/-- The groups of the closed braids of `β` and `β⁻¹` have the same relations. -/
lemma same_group {n : ℕ} (b : Braid n) :
    Subgroup.normalClosure (rels b⁻¹) = Subgroup.normalClosure (rels b) := by
  have h : ∀ b : Braid n, Subgroup.normalClosure (rels b⁻¹) ≤ Subgroup.normalClosure (rels b) := by
    intro b
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    have e : proj b (relator b⁻¹ i) = 1 := by
      have := proj_act b (act n b⁻¹ (.of i))
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
      rw [relator, map_mul, map_inv, ← this, mul_inv_cancel]
    exact (QuotientGroup.eq_one_iff _).1 e
  exact le_antisymm (h b) (by simpa using h b⁻¹)

/-- `P_γ = t⁻³ P_β`. -/
lemma P_inv : P (m := 1) (s1 ^ 3)⁻¹ = T (-3) * P (m := 1) (s1 ^ 3) := by
  have e : ((-1 : Λˣ) ^ (Braids.e (s1 ^ 3) + ((1 : ℕ) : ℤ))) = 1 := by
    rw [e_pow, e_σ]; exact (Even.neg_one_zpow (by decide))
  have h : -Braids.e (s1 ^ 3) = -3 := by rw [e_pow, e_σ]; rfl
  rw [PolynomialSymmetry.inverse (m := 1), e, h, Units.val_one, one_mul]

lemma same : Same (m := 1) (n := 1) (s1 ^ 3)⁻¹ (s1 ^ 3) := ⟨-3, .inl P_inv⟩

lemma not_markov : ¬ Markov ⟨1, s1 ^ 3⟩ ⟨1, (s1 ^ 3)⁻¹⟩ := by
  intro h
  have k := J_markov' h
  exact J_ne (by rw [k])

lemma not_moves (m m' : ℕ) (w : Fin m → Fin (2 - 1) × Bool) (w' : Fin m' → Fin (2 - 1) × Bool)
    (hw : braid w = s1 ^ 3) (hw' : braid w' = (s1 ^ 3)⁻¹) :
    ¬ Knots.Jones.Moves (diagram w) (diagram w') := by
  intro h
  have := J_moves (a := (2 : ℚ)) two_ne_zero (n := 2) (n' := 2) (by omega) (by omega) h
  rw [hw, hw'] at this
  exact J_ne this

/-- `grp.braids.false-polynomial.witness`. -/
theorem false_polynomial :
    -- the Alexander polynomials
    (P (m := 1) (s1 ^ 3) = 1 - T 1 + T 2 ∧
      P (m := 1) (s1 ^ 3)⁻¹ = T (-3) * P (m := 1) (s1 ^ 3) ∧ Same (m := 1) (n := 1) (s1 ^ 3)⁻¹ (s1 ^ 3)) ∧
    -- the Jones polynomials
    (J (s1 ^ 3) = T (-4) + T (-12) - T (-16) ∧ J (s1 ^ 3)⁻¹ = T 4 + T 12 - T 16 ∧
      J (s1 ^ 3)⁻¹ = invert (J (s1 ^ 3)) ∧ J (s1 ^ 3) ≠ J (s1 ^ 3)⁻¹) ∧
    -- the closed braids are not connected by Markov's operations
    ¬ Markov ⟨1, s1 ^ 3⟩ ⟨1, (s1 ^ 3)⁻¹⟩ ∧
    -- whatever words are taken, the closed diagrams are not connected by the moves of `top.knots.jones`
    (∀ (m m' : ℕ) (w : Fin m → Fin (2 - 1) × Bool) (w' : Fin m' → Fin (2 - 1) × Bool),
      braid w = s1 ^ 3 → braid w' = (s1 ^ 3)⁻¹ → ¬ Knots.Jones.Moves (diagram w) (diagram w')) ∧
    -- so the claim is false for both relations
    ¬ (∀ (n m : ℕ) (b : Braid (n + 1)) (c : Braid (m + 1)), Same b c → Markov ⟨n, b⟩ ⟨m, c⟩) ∧
    ¬ (∀ (n m k l : ℕ) (w : Fin k → Fin (n + 1 - 1) × Bool) (w' : Fin l → Fin (m + 1 - 1) × Bool),
      Same (braid w) (braid w') → Knots.Jones.Moves (diagram w) (diagram w')) ∧
    -- what is true: the groups of the two closed braids are equal
    (∀ (n : ℕ) (b : Braid n),
      Subgroup.normalClosure (rels b⁻¹) = Subgroup.normalClosure (rels b)) ∧
    ∃ f : G (s1 ^ 3)⁻¹ ≃* G (s1 ^ 3), ∀ i, f (x _ i) = x _ i := by
  refine ⟨⟨FourCrossings.P_trefoil, P_inv, same⟩, ⟨J_pos, J_neg, ?_, fun h => J_ne (congrArg _ h)⟩,
    not_markov, not_moves, fun h => not_markov (.symm (h 1 1 _ _ same)), fun h => ?_, fun _ => same_group,
    TwoStrands.presEquiv (same_group _), fun i => rfl⟩
  · rw [J_pos, J_neg]; simp
  · obtain ⟨m, w, hw⟩ := Jones.braid_surjective (s1 ^ 3)
    obtain ⟨m', w', hw'⟩ := Jones.braid_surjective (s1 ^ 3)⁻¹
    refine not_moves m m' w w' hw hw' (.symm _ _ (h 1 1 m' m w' w ?_))
    rw [hw, hw']; exact same

end Arche.Lessons.Braids.FalsePolynomial
