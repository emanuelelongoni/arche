import Arche.Lessons.Braids.FourCrossings
import Arche.Lessons.Knots.TwoTrefoils

/-! # The two trefoils have the same Alexander polynomial

The closed braids of `σ_1³` and `σ_1⁻³` in `B_2` are separated by the Jones polynomial, for two
relations: Markov's operations on braids, and Reidemeister's moves on oriented diagrams, given by PD
codes as in the certificates of `top.knots.jones` and `top.knots.two-trefoils`. For the second
relation the closed diagram of every nonempty word in `σ_1` and `σ_1⁻¹` is defined, and its Jones
polynomial is shown to be the element `J` of the braid. -/

namespace Arche.Lessons.Braids.FalsePolynomial
open LaurentPolynomial Burau LinkGroupDef TemperleyLieb SplitLink
open Jones (J θ cube tr trR braid signs)
open TauCeti (OrientedPDCode PDCode)
open TauCeti.TemperleyLieb (jonesDelta jonesDelta_def)
open Knots.AlternatingCircles (circles)
open Knots.Shared (wt)
open Knots.TwistedStrands (strands code)
open Knots.TwoTrefoils (trefoil)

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

/-! ### The closed diagram of a word in `σ_1` and `σ_1⁻¹` -/

section diagram
variable {m : ℕ} {R : Type*} [CommRing R]

/-- A word in `σ_1` (`true`) and `σ_1⁻¹` (`false`), written as in the certificate of
`grp.braids.jones`. -/
def word (w : Fin m → Bool) : Fin m → Fin (2 - 1) × Bool := fun i => (0, w i)

/-- The closed braid of a nonempty word in `σ_1` (`true`) and `σ_1⁻¹` (`false`), as an oriented PD
code: two parallel strands, both directed upwards, with one crossing for each letter, and with the
ends above joined to the ends below. The arcs and the directions are those of
`Knots.TwistedStrands.strands`; at the crossing `i` the strand from below on the left to above on the
right is the upper one if the letter `i` is `σ_1`, and the lower one if it is `σ_1⁻¹`. -/
def closed (w : Fin (m + 1) → Bool) : OrientedPDCode (m + 1) :=
  { strands m false with overPair := fun i => !w i }

/-- The slots, the arcs, the directions and the number of circles without crossings are those of the
twisted strands. -/
theorem closed_gluing (w : Fin (m + 1) → Bool) (o : Bool) :
    (closed w).halfEdge = (strands m o).halfEdge ∧ (closed w).edgePair = (strands m o).edgePair ∧
      (closed w).crossinglessComponentCount = (strands m o).crossinglessComponentCount ∧
      (closed w).orientation = (strands m o).orientation := ⟨rfl, rfl, rfl, rfl⟩

/-- If all letters are equal, the closed braid is the diagram of the twisted strands. -/
theorem closed_const (b : Bool) : closed (fun _ : Fin (m + 1) => b) = strands m (!b) := rfl

/-- The closed braid of `σ_1³` is the trefoil with three positive crossings. -/
theorem closed_pos : closed (fun _ : Fin 3 => true) = trefoil false := rfl

/-- The closed braid of `σ_1⁻³` is the trefoil with three negative crossings. -/
theorem closed_neg : closed (fun _ : Fin 3 => false) = trefoil true := rfl

/-- `σ_1` is a positive crossing, and `σ_1⁻¹` is a negative one. -/
theorem closed_sign (w : Fin (m + 1) → Bool) (i : Fin (m + 1)) :
    (closed w).crossingSign i = if w i then 1 else -1 := by
  have h : (closed w).crossingSign i = (strands m (!w i)).crossingSign i := by
    rw [OrientedPDCode.crossingSign_def, OrientedPDCode.crossingSign_def, PDCode.crossing_apply,
      PDCode.crossing_apply, PDCode.crossing_apply, PDCode.crossing_apply]
    rfl
  rw [h, Knots.TwistedStrands.sign]
  cases w i <;> rfl

/-- The diagram lies in the plane. -/
theorem closed_planar (w : Fin (m + 1) → Bool) : (closed w).toPDCode.IsPlanar := by
  have h := Knots.TwistedStrands.planar (m := m) false
  rw [PDCode.isPlanar_iff_faceCount_eq] at h ⊢
  exact h

theorem closed_writhe (w : Fin (m + 1) → Bool) : (closed w).writhe = signs (word w) := by
  rw [OrientedPDCode.writhe_def]
  exact Finset.sum_congr rfl fun i _ => closed_sign w i

/-! ### The states of the closed diagram -/

/-- The number of the crossings at which the state `s` cuts the strands across: those at which the
smoothing is not the one with the factor of `1` in `θ(σ_1^{±1})`. -/
def cutCount (w s : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => s i ≠ w i).card

/-- Two circles arise without a cut, and `k` circles with `k ≥ 1` cuts. -/
theorem closed_states (w s : Fin (m + 1) → Bool) :
    (closed w).stateLoopCount s = if cutCount w s = 0 then 2 else cutCount w s := by
  have c : (closed w).smoothingChoice s = fun i => decide (s i ≠ w i) := by
    funext i
    have h : (closed w).overPair i = !w i := rfl
    cases hs : s i <;> cases hw : w i <;> simp [PDCode.smoothingChoice, hs, h, hw]
  have g : ∀ x, circles (closed w).toPDCode x = circles (code m false) x := fun x => rfl
  have h0 : (closed w).crossinglessComponentCount = 0 := rfl
  rw [Knots.AlternatingCircles.loops, c, g, h0, add_zero]
  split_ifs with h
  · have hs : ∀ i, ¬ s i ≠ w i := fun i =>
      (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h)) (Finset.mem_univ i)
    simp only [hs, decide_false]
    exact Knots.TwistedStrands.no_cut false
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    rw [Knots.TwistedStrands.cuts false _ ⟨i, by simpa using hi⟩]
    simp [cutCount]

/-- The state sum of the closed diagram. -/
noncomputable def stateSum (w : Fin m → Bool) (a : Rˣ) : R :=
  ∑ s : Fin m → Bool, (∏ i, wt a (s i)) *
    jonesDelta a ^ ((if cutCount w s = 0 then 2 else cutCount w s) - 1)

theorem closed_bracket (w : Fin (m + 1) → Bool) (a : Rˣ) :
    (closed w).kauffmanBracket a = stateSum w a := by
  rw [PDCode.kauffmanBracket_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [closed_states, Knots.Shared.weight_prod]

/-- `δ` times the state sum, as a product over the crossings and a correction for the state without
a cut, which has two circles instead of none. -/
theorem delta_stateSum (w : Fin m → Bool) (a : Rˣ) : jonesDelta a * stateSum w a =
    ∏ i, (wt a (w i) + wt a (!w i) * jonesDelta a) + (jonesDelta a ^ 2 - 1) * ∏ i, wt a (w i) := by
  have zero : ∀ s : Fin m → Bool, cutCount w s = 0 ↔ s = w := fun s => by
    simp [cutCount, Finset.filter_eq_empty_iff, funext_iff]
  have term : ∀ s : Fin m → Bool, jonesDelta a * ((∏ i, wt a (s i)) *
      jonesDelta a ^ ((if cutCount w s = 0 then 2 else cutCount w s) - 1)) =
      ∏ i, (wt a (s i) * if s i ≠ w i then jonesDelta a else 1) +
        if s = w then (jonesDelta a ^ 2 - 1) * ∏ i, wt a (w i) else 0 := fun s => by
    have p : (∏ i, if s i ≠ w i then (jonesDelta a : R) else 1) = jonesDelta a ^ cutCount w s := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, cutCount]
    rw [Finset.prod_mul_distrib, p]
    by_cases h : s = w
    · rw [ite_eq_left ((zero s).2 h), ite_eq_left h, (zero s).2 h, h]; ring
    · have h' := mt (zero s).1 h
      rw [ite_eq_right h', ite_eq_right h, mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega), add_zero]
  rw [stateSum, Finset.mul_sum, Finset.sum_congr rfl fun s _ => term s, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ w, ite_eq_left (Finset.mem_univ w),
    ← Fintype.prod_sum fun i b => wt a b * if b ≠ w i then jonesDelta a else 1]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases w i <;> simp [add_comm]

end diagram

/-! ### `J` is the Jones polynomial of the closed diagram -/

/-- The variable `A` as a unit of `ℤ[A, A⁻¹]`. -/
noncomputable def var : Jones.Λˣ := ⟨T 1, T (-1), Jones.AA, Jones.AA'⟩

lemma delta_var : jonesDelta var = Jones.dl := by
  rw [jonesDelta_def, Jones.dl_eq]; simp only [var, Units.inv_mk]; ring

lemma tr_id : tr 2 Jones.dl 1 = Jones.dl ^ 2 := Jones.tr_one Jones.dl

lemma tr_e : tr 2 Jones.dl (gen 2 Jones.dl 0) = Jones.dl := by
  have := Jones.tr_up_gen Jones.dl (n := 1) le_rfl 1
  rw [map_one, one_mul, Jones.tr_one, pow_one] at this
  exact this

/-- The product of the factors `A + A⁻¹ e` and `A⁻¹ + A e` is `p + q e`. Here `p` belongs to the
state without a cut, and `p + q δ` arises if `δ` is put for `e`. -/
lemma θ_word {m : ℕ} (w : Fin m → Bool) : ∃ q : Jones.Λ,
    (θ 2 (braid (word w)) : TL 2 Jones.dl) = (∏ i, wt var (w i)) • 1 + q • gen 2 Jones.dl 0 ∧
      ∏ i, wt var (w i) + q * Jones.dl = ∏ i, (wt var (w i) + wt var (!w i) * Jones.dl) := by
  induction m with
  | zero => exact ⟨0, by simp [braid], by simp⟩
  | succ m ih =>
    obtain ⟨q, h1, h2⟩ := ih fun i => w i.succ
    have sq : gen 2 Jones.dl 0 * gen 2 Jones.dl 0 = Jones.dl • gen 2 Jones.dl 0 := gen_sq Jones.dl _
    have l : (θ 2 (if w 0 then σ (n := 2) 0 else (σ (n := 2) 0)⁻¹) : TL 2 Jones.dl) =
        (wt var (w 0) : Jones.Λ) • 1 + (wt var (!w 0) : Jones.Λ) • gen 2 Jones.dl 0 := by
      cases w 0
      · exact Jones.θ_σ_inv 0
      · exact Jones.θ_σ 0
    have b : braid (word w) = (if w 0 then σ (n := 2) 0 else (σ (n := 2) 0)⁻¹) *
        braid (word fun i : Fin m => w i.succ) := by
      rw [braid, List.ofFn_succ, List.prod_cons]; rfl
    refine ⟨wt var (w 0) * q + wt var (!w 0) * (∏ i : Fin m, wt var (w i.succ) + q * Jones.dl), ?_, ?_⟩
    · rw [b, Jones.θ_mul, l, h1, Fin.prod_univ_succ]
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, sq]
      module
    · rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← h2]; ring

/-- The state sum is `δ⁻¹ tr(θ(β))`. -/
lemma stateSum_eq {m : ℕ} (w : Fin m → Bool) :
    stateSum w var = trR 2 (θ 2 (braid (word w))) := by
  apply mul_left_cancel₀ Jones.dl_ne_zero
  obtain ⟨q, h1, h2⟩ := θ_word w
  have h := delta_stateSum w var
  rw [delta_var, ← h2] at h
  rw [h, Jones.dl_trR (by omega), h1, map_add, map_smul, map_smul, tr_id, tr_e, smul_eq_mul,
    smul_eq_mul]
  ring

section value
variable {R : Type*} [CommRing R]

/-- The value of an element of `ℤ[A, A⁻¹]` at `A = a`, for a unit `a` of a commutative ring. -/
noncomputable def val (a : Rˣ) : Jones.Λ →+* R := eval₂ (Int.castRingHom R) a

lemma val_T (a : Rˣ) (k : ℤ) : val a (T k) = ((a ^ k : Rˣ) : R) := by simp [val]

lemma val_wt (a : Rˣ) (b : Bool) : val a (wt var b) = wt a b := by
  cases b
  · exact (val_T a (-1)).trans (by rw [zpow_neg_one]; rfl)
  · exact (val_T a 1).trans (by rw [zpow_one]; rfl)

lemma val_delta (a : Rˣ) : val a (jonesDelta var) = jonesDelta a := by
  have h1 := val_wt a true
  have h2 := val_wt a false
  rw [Knots.Shared.wt_true, Knots.Shared.wt_true] at h1
  rw [Knots.Shared.wt_false, Knots.Shared.wt_false] at h2
  simp only [jonesDelta_def, map_add, map_neg, map_pow, h1, h2]

lemma val_cube (a : Rˣ) (k : ℤ) :
    val a ((cube ^ k : Jones.Λˣ) : Jones.Λ) = (((-a ^ 3) ^ k : Rˣ) : R) := by
  have c : Units.map (val a).toMonoidHom cube = -a ^ 3 := Units.ext <| by
    change val a (-T 3) = _
    rw [map_neg, val_T, Units.val_neg]; norm_cast
  rw [← c, ← map_zpow]; rfl

/-- The normalised bracket of the closed diagram of a word is the value of `J` of its braid. -/
theorem closed_J {m : ℕ} (w : Fin (m + 1) → Bool) (a : Rˣ) :
    (closed w).normalizedKauffmanBracket a = val a (J (braid (word w))) := by
  have s : val a (stateSum w var) = stateSum w a := by
    simp only [stateSum, map_sum, map_mul, map_prod, map_pow, val_wt, val_delta]
  rw [OrientedPDCode.normalizedKauffmanBracket_def, closed_bracket, closed_writhe, J, map_mul,
    val_cube, ← stateSum_eq, s, Jones.signs_eq]

/-- Diagrams that are connected by Reidemeister's moves have braids with the same `J`-values. -/
lemma J_reidemeister {m m' : ℕ} {w : Fin (m + 1) → Bool} {w' : Fin (m' + 1) → Bool}
    (h : OrientedPDCode.ReidemeisterEquiv (closed w) (closed w')) (a : Rˣ) :
    val a (J (braid (word w))) = val a (J (braid (word w'))) := by
  rw [← closed_J, ← closed_J, Knots.Jones.invariant h]

end value

/-! ### The Jones polynomials of the two trefoils -/

/-- The trace of `(A + A⁻¹ e)³`, for `A = a` and for `A⁻¹ = a`. -/
lemma tr_cube {a b : Jones.Λ} (hab : a * b = 1) (hδ : Jones.dl = -a ^ 2 - b ^ 2) :
    tr 2 Jones.dl ((a • 1 + b • gen 2 Jones.dl 0) ^ 3) = a ^ 7 + a ^ 3 + b - b ^ 9 := by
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
  rw [p3, map_add, map_smul, map_smul, tr_id, tr_e, hδ, smul_eq_mul, smul_eq_mul]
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

/-- For `A = 2` the two values differ. -/
lemma J_ne : val (Units.mk0 (2 : ℚ) two_ne_zero) (J (s1 ^ 3)) ≠
    val (Units.mk0 (2 : ℚ) two_ne_zero) (J (s1 ^ 3)⁻¹) := by
  rw [J_pos, J_neg]
  simp only [map_add, map_sub, val_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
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

lemma braid_pos : braid (word fun _ : Fin 3 => true) = s1 ^ 3 := by
  simp [braid, word, List.ofFn_succ, pow_succ, mul_assoc]

lemma braid_neg : braid (word fun _ : Fin 3 => false) = (s1 ^ 3)⁻¹ := by
  simp [braid, word, List.ofFn_succ, pow_succ, mul_assoc]

lemma not_reidemeister (m m' : ℕ) (w : Fin (m + 1) → Bool) (w' : Fin (m' + 1) → Bool)
    (hw : braid (word w) = s1 ^ 3) (hw' : braid (word w') = (s1 ^ 3)⁻¹) :
    ¬ OrientedPDCode.ReidemeisterEquiv (closed w) (closed w') := by
  intro h
  have := J_reidemeister h (Units.mk0 (2 : ℚ) two_ne_zero)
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
    -- the closed diagram of a word lies in the plane, `σ_1` is a positive and `σ_1⁻¹` a negative
    -- crossing, and `J` is the Jones polynomial of the diagram
    (∀ (m : ℕ) (w : Fin (m + 1) → Bool), (closed w).toPDCode.IsPlanar ∧
      (∀ i, (closed w).crossingSign i = if w i then 1 else -1) ∧
      ∀ {R : Type*} [CommRing R] (a : Rˣ),
        (closed w).normalizedKauffmanBracket a = val a (J (braid (word w)))) ∧
    -- the closed diagrams of `σ_1³` and `σ_1⁻³` are the two trefoils of `top.knots.two-trefoils`
    ((braid (word fun _ : Fin 3 => true) = s1 ^ 3 ∧ closed (fun _ : Fin 3 => true) = trefoil false) ∧
      braid (word fun _ : Fin 3 => false) = (s1 ^ 3)⁻¹ ∧
        closed (fun _ : Fin 3 => false) = trefoil true) ∧
    -- whatever words are taken, the closed diagrams are not connected by Reidemeister's moves
    (∀ (m m' : ℕ) (w : Fin (m + 1) → Bool) (w' : Fin (m' + 1) → Bool),
      braid (word w) = s1 ^ 3 → braid (word w') = (s1 ^ 3)⁻¹ →
        ¬ OrientedPDCode.ReidemeisterEquiv (closed w) (closed w')) ∧
    -- so the claim is false for both relations, for the second one already in `B_2`
    ¬ (∀ (n m : ℕ) (b : Braid (n + 1)) (c : Braid (m + 1)), Same b c → Markov ⟨n, b⟩ ⟨m, c⟩) ∧
    ¬ (∀ (m m' : ℕ) (w : Fin (m + 1) → Bool) (w' : Fin (m' + 1) → Bool),
      Same (m := 1) (n := 1) (braid (word w)) (braid (word w')) →
        OrientedPDCode.ReidemeisterEquiv (closed w) (closed w')) ∧
    -- what is true: the groups of the two closed braids are equal
    (∀ (n : ℕ) (b : Braid n),
      Subgroup.normalClosure (rels b⁻¹) = Subgroup.normalClosure (rels b)) ∧
    ∃ f : G (s1 ^ 3)⁻¹ ≃* G (s1 ^ 3), ∀ i, f (x _ i) = x _ i := by
  refine ⟨⟨FourCrossings.P_trefoil, P_inv, same⟩, ⟨J_pos, J_neg, ?_, fun h => J_ne (congrArg _ h)⟩,
    not_markov, fun m w => ⟨closed_planar w, closed_sign w, fun a => closed_J w a⟩,
    ⟨⟨braid_pos, closed_pos⟩, braid_neg, closed_neg⟩, not_reidemeister,
    fun h => not_markov (.symm (h 1 1 _ _ same)), fun h => ?_, fun _ => same_group,
    TwoStrands.presEquiv (same_group _), fun i => rfl⟩
  · rw [J_pos, J_neg]; simp
  · refine not_reidemeister 2 2 _ _ braid_pos braid_neg (.symm (h 2 2 _ _ ?_))
    rw [braid_pos, braid_neg]; exact same

end Arche.Lessons.Braids.FalsePolynomial
