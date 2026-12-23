import Arche.Lessons.Knots.TwistedStrands
import Arche.Lessons.Knots.Jones

namespace Arche.Lessons.Knots.TwoTrefoils
open TauCeti TauCeti.PDCode TauCeti.TemperleyLieb
open StateCircles AlternatingCircles TwistedStrands

variable {m : ℕ} {R : Type*} [CommRing R]

/-! ### The states of the twisted strands -/

/-- The number of `B`-smoothings of a state. -/
def b {n : ℕ} (s : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => s i = false).card

/-- If the crossings are positive for parallel strands, the `B`-smoothings cut the strands across. -/
theorem choice (s : Fin (m + 1) → Bool) : (code m false).smoothingChoice s = fun i => !s i := by
  funext i
  have h : (code m false).overPair i = false := rfl
  cases hs : s i <;> simp [smoothingChoice, hs, h]

/-- top.knots.two-trefoils.proof, step 1: without a `B`-smoothing two circles arise, and with
`k ≥ 1` of them `k` circles. -/
theorem states (s : Fin (m + 1) → Bool) :
    (code m false).stateLoopCount s = if b s = 0 then 2 else b s := by
  rw [loops, choice]
  have h0 : (code m false).crossinglessComponentCount = 0 := rfl
  rw [h0, add_zero]
  split_ifs with h
  · have hs : ∀ i, s i = true := fun i => by
      have := (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h)) (Finset.mem_univ i)
      simpa using this
    simp only [hs, Bool.not_true]
    exact no_cut false
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    rw [cuts false _ ⟨i, by simpa using hi⟩]
    simp [b]

/-- The weight of a state depends only on the number of the `B`-smoothings. -/
theorem weight (s : Fin (m + 1) → Bool) (a : Rˣ) :
    stateWeight s a = a ^ ((m + 1 : ℤ) - 2 * b s) := by
  rw [Shared.weight_eq]
  congr 1
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + 1))))
    (fun i => s i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
  unfold b
  omega

/-- The contribution of a state with `k` of the `B`-smoothings, if there are `n` crossings. -/
noncomputable def contribution (a : Rˣ) (n k : ℕ) : R :=
  ((a ^ ((n : ℤ) - 2 * k) : Rˣ) : R) * jonesDelta a ^ ((if k = 0 then 2 else k) - 1)

theorem bracket_strands (a : Rˣ) :
    (code m false).kauffmanBracket a = ∑ s : Fin (m + 1) → Bool, contribution a (m + 1) (b s) := by
  rw [kauffmanBracket_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [states, weight, contribution]
  push_cast
  rfl

/-! ### The trefoils -/

/-- The trefoil with three positive crossings (`false`) and the one with three negative crossings
(`true`), as in `top.knots.trefoil`: two parallel strands with three crossings of the same kind. -/
abbrev trefoil (o : Bool) : OrientedPDCode 3 := strands 2 o

/-- The trefoil has one component. -/
theorem trefoil_components (o : Bool) : (code 2 o).componentCount = 1 := by
  rw [PDCode.componentCount_eq, components]
  change _ + 0 = 1
  rw [add_zero]
  set R := parts (code 2 o) (fun _ k l => l = oppositeCrossingSlot k) with hR
  have s0 : ∀ i, R ((code 2 o).crossing i 0) ((code 2 o).crossing i 2) :=
    fun i => parts_slot (by decide)
  have s1 : ∀ i, R ((code 2 o).crossing i 1) ((code 2 o).crossing i 3) :=
    fun i => parts_slot (by decide)
  -- along a strand one gets from one side to the other side of the next crossing
  have u0 : ∀ i, R ((code 2 o).crossing i 0) ((code 2 o).crossing (i + 1) 1) := fun i => by
    rw [← arc_right]; exact R.trans (s0 i) (parts_arc _ _)
  have u1 : ∀ i, R ((code 2 o).crossing i 1) ((code 2 o).crossing (i + 1) 0) := fun i => by
    rw [← arc_left]; exact R.trans (s1 i) (parts_arc _ _)
  have all : ∀ i k, R ((code 2 o).crossing 0 0) ((code 2 o).crossing i k) := by
    have h1 := u0 0
    have h2 := R.trans h1 (u1 1)
    have h3 := R.trans h2 (u0 2)
    have h4 := R.trans h3 (u1 0)
    have h5 := R.trans h4 (u0 1)
    intro i k
    fin_cases i <;> fin_cases k
    · exact R.refl _
    · exact h3
    · exact s0 0
    · exact R.trans h3 (s1 0)
    · exact h4
    · exact h1
    · exact R.trans h4 (s0 1)
    · exact R.trans h1 (s1 1)
    · exact h2
    · exact h5
    · exact R.trans h2 (s0 2)
    · exact R.trans h5 (s1 2)
  exact (number_of_label (β := Unit) (fun _ _ => ()) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => ⟨0, 0, rfl⟩) (fun i k j l _ => R.trans (R.symm (all i k)) (all j l))).trans rfl

/-- top.knots.two-trefoils.proof, step 1: the eight states, collected by the number of the
`B`-smoothings. -/
theorem eight_states (a : Rˣ) : (code 2 false).kauffmanBracket a =
    (a : R) ^ 3 * jonesDelta a + 3 * a + 3 * ((a⁻¹ : Rˣ) : R) * jonesDelta a +
      ((a⁻¹ : Rˣ) : R) ^ 3 * jonesDelta a ^ 2 := by
  have collect : ∀ F : ℕ → R, ∑ s : Fin 3 → Bool, F (b s) = F 0 + 3 * F 1 + 3 * F 2 + F 3 := by
    intro F
    have h : ∀ s ∈ (Finset.univ : Finset (Fin 3 → Bool)), b s ∈ Finset.range 4 := by decide
    rw [← Finset.sum_fiberwise_of_maps_to' h]
    have c0 : (Finset.univ.filter fun s : Fin 3 → Bool => b s = 0).card = 1 := by decide
    have c1 : (Finset.univ.filter fun s : Fin 3 → Bool => b s = 1).card = 3 := by decide
    have c2 : (Finset.univ.filter fun s : Fin 3 → Bool => b s = 2).card = 3 := by decide
    have c3 : (Finset.univ.filter fun s : Fin 3 → Bool => b s = 3).card = 1 := by decide
    simp [Finset.sum_range_succ, c0, c1, c2, c3]
  rw [bracket_strands, collect]
  have e0 : (a ^ (((2 + 1 : ℕ) : ℤ) - 2 * (0 : ℕ)) : Rˣ) = a ^ 3 := by norm_num
  have e1 : (a ^ (((2 + 1 : ℕ) : ℤ) - 2 * (1 : ℕ)) : Rˣ) = a := by norm_num
  have e2 : (a ^ (((2 + 1 : ℕ) : ℤ) - 2 * (2 : ℕ)) : Rˣ) = a⁻¹ := by norm_num
  have e3 : (a ^ (((2 + 1 : ℕ) : ℤ) - 2 * (3 : ℕ)) : Rˣ) = a⁻¹ ^ 3 := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]; norm_num
  simp only [contribution, e0, e1, e2, e3]
  norm_num
  ring

/-- top.knots.two-trefoils.proof, step 1: insert `δ = -A² - A⁻²` and `δ² = A⁴ + 2 + A⁻⁴`. -/
theorem bracket_positive (a : Rˣ) : (code 2 false).kauffmanBracket a =
    ((a⁻¹ : Rˣ) : R) ^ 7 - ((a⁻¹ : Rˣ) : R) ^ 3 - (a : R) ^ 5 := by
  have h := a.mul_inv
  have square : (jonesDelta a : R) ^ 2 = (a : R) ^ 4 + 2 + ((a⁻¹ : Rˣ) : R) ^ 4 := by
    rw [jonesDelta_def]
    linear_combination (2 * (a : R) * ((a⁻¹ : Rˣ) : R) + 2) * h
  rw [eight_states, square, jonesDelta_def]
  generalize ((a⁻¹ : Rˣ) : R) = c at *
  generalize (a : R) = x at *
  linear_combination (x ^ 3 * c ^ 2 - 3 * x) * h

/-- The signs of the crossings do not depend on how the trefoil is directed. -/
theorem signs {o : Bool} {D : OrientedPDCode 3} (hD : D.toPDCode = code 2 o) (i : Fin 3) :
    D.crossingSign i = if o then -1 else 1 := by
  have arc2 : ∀ i, D.orientation ((code 2 o).crossing (i + 1) 1) =
      D.orientation ((code 2 o).crossing i 0) := fun i => by
    have h := D.orientation_edgePair (D.crossing i 2)
    rw [D.orientation_crossing_of_add_two_eq i (s := 0) (t := 2) (by decide), Bool.not_not, hD,
      arc_right] at h
    exact h
  have arc3 : ∀ i, D.orientation ((code 2 o).crossing (i + 1) 0) =
      D.orientation ((code 2 o).crossing i 1) := fun i => by
    have h := D.orientation_edgePair (D.crossing i 3)
    rw [D.orientation_crossing_of_add_two_eq i (s := 1) (t := 3) (by decide), Bool.not_not, hD,
      arc_left] at h
    exact h
  have h1 := arc2 i
  have h2 := arc3 (i + 1)
  have h3 := arc2 (i + 1 + 1)
  have e : ∀ i : Fin 3, i + 1 + 1 + 1 = i := by decide
  rw [e] at h3
  have same : D.orientation ((code 2 o).crossing i 0) = D.orientation ((code 2 o).crossing i 1) := by
    rw [h3, h2, h1]
  have ho : (code 2 o).overPair i = o := rfl
  rw [OrientedPDCode.crossingSign_def, hD, ho, same, Bool.xor_self]
  cases o <;> rfl

theorem writhe_trefoil {o : Bool} {D : OrientedPDCode 3} (hD : D.toPDCode = code 2 o) :
    D.writhe = if o then -3 else 3 := by
  rw [OrientedPDCode.writhe_def, Finset.sum_congr rfl fun i _ => signs hD i]
  cases o <;> simp

/-! ### Step 2 -/

/-- The other trefoil is the mirror image. -/
theorem mirror_code (o : Bool) : (code m o).mirror = code m (!o) :=
  PDCode.ext rfl rfl rfl rfl

/-- For the mirror image `A` is replaced by `A⁻¹`: the states with exchanged smoothings have the same
circles and inverse weights. -/
theorem mirror_bracket {n : ℕ} (D : PDCode n) (a : Rˣ) :
    D.mirror.kauffmanBracket a = D.kauffmanBracket a⁻¹ := by
  rw [kauffmanBracket_def, kauffmanBracket_def]
  have inv : Function.Involutive fun (s : Fin n → Bool) i => !s i := fun s => by
    funext i; simp
  refine Fintype.sum_equiv inv.toPerm _ _ fun s => ?_
  rw [stateLoopCount_mirror]
  have w : stateWeight (inv.toPerm _ s) a⁻¹ = stateWeight s a := by
    change stateWeight (fun i => !s i) a⁻¹ = _
    rw [stateWeight_not, stateWeight_inv, inv_inv]
  have d : jonesDelta a⁻¹ = (jonesDelta a : R) := by
    rw [jonesDelta_def, jonesDelta_def, inv_inv, add_comm]
  rw [w, d]
  rfl

theorem bracket_negative (a : Rˣ) : (code 2 true).kauffmanBracket a =
    (a : R) ^ 7 - (a : R) ^ 3 - ((a⁻¹ : Rˣ) : R) ^ 5 := by
  rw [← Bool.not_false, ← mirror_code, mirror_bracket, bracket_positive, inv_inv]

/-- top.knots.two-trefoils.proof, step 2: three positive crossings. -/
theorem X_positive {D : OrientedPDCode 3} (hD : D.toPDCode = code 2 false) (a : Rˣ) :
    D.normalizedKauffmanBracket a =
      ((a⁻¹ : Rˣ) : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 12 - ((a⁻¹ : Rˣ) : R) ^ 16 := by
  have f : ((-a ^ 3) ^ (-(3 : ℤ)) : Rˣ) = -a⁻¹ ^ 9 := by
    rw [zpow_neg, Odd.neg_zpow (by decide), inv_neg, inv_pow, ← zpow_natCast, ← zpow_mul,
      ← zpow_natCast]
    norm_num
  rw [OrientedPDCode.normalizedKauffmanBracket_def, writhe_trefoil hD, hD, bracket_positive]
  simp only [Bool.false_eq_true, ite_false, f, Units.val_neg, Units.val_pow_eq_pow_val]
  have h := a.mul_inv
  generalize ((a⁻¹ : Rˣ) : R) = c at *
  generalize (a : R) = x at *
  linear_combination (c ^ 4 * (x ^ 4 * c ^ 4 + x ^ 3 * c ^ 3 + x ^ 2 * c ^ 2 + x * c + 1)) * h

/-- top.knots.two-trefoils.proof, step 2: three negative crossings. -/
theorem X_negative {D : OrientedPDCode 3} (hD : D.toPDCode = code 2 true) (a : Rˣ) :
    D.normalizedKauffmanBracket a = (a : R) ^ 4 + (a : R) ^ 12 - (a : R) ^ 16 := by
  have f : ((-a ^ 3) ^ (-(-3 : ℤ)) : Rˣ) = -a ^ 9 := by
    rw [neg_neg, Odd.neg_zpow (by decide), ← zpow_natCast, ← zpow_mul, ← zpow_natCast]
    norm_num
  rw [OrientedPDCode.normalizedKauffmanBracket_def, writhe_trefoil hD, hD, bracket_negative]
  simp only [ite_true, f, Units.val_neg, Units.val_pow_eq_pow_val]
  have h := a.mul_inv
  generalize ((a⁻¹ : Rˣ) : R) = c at *
  generalize (a : R) = x at *
  linear_combination (x ^ 4 * (x ^ 4 * c ^ 4 + x ^ 3 * c ^ 3 + x ^ 2 * c ^ 2 + x * c + 1)) * h

/-- The two trefoils are not equivalent, however they are directed: for `A = 2` the two values
differ. -/
theorem not_equivalent {D D' : OrientedPDCode 3} (hD : D.toPDCode = code 2 false)
    (hD' : D'.toPDCode = code 2 true) : ¬ OrientedPDCode.ReidemeisterEquiv D D' := by
  intro h
  have e := Jones.invariant h (Units.mk0 (2 : ℚ) (by norm_num))
  rw [X_positive hD, X_negative hD'] at e
  norm_num at e

/-- top.knots.two-trefoils.proof. The trefoil is given by two parallel strands with three crossings
of the same kind and joined ends; `false` stands for positive and `true` for negative crossings.
Both are diagrams of a knot in the plane. For every commutative ring and every unit `A`, so also
for the variable of `ℤ[A, A⁻¹]`, the bracket and the normalised bracket have the values of the
atom, for both directions of the knot, and the two trefoils are not equivalent. -/
theorem certificate :
    (∀ o, (trefoil o).toPDCode.IsPlanar ∧ (trefoil o).toPDCode.componentCount = 1 ∧
      ∀ i, (trefoil o).crossingSign i = if o then -1 else 1) ∧
    (∀ {R : Type*} [CommRing R] (a : Rˣ), (trefoil false).toPDCode.kauffmanBracket a =
      ((a⁻¹ : Rˣ) : R) ^ 7 - ((a⁻¹ : Rˣ) : R) ^ 3 - (a : R) ^ 5) ∧
    (∀ {R : Type*} [CommRing R] (a : Rˣ) (D : OrientedPDCode 3),
      D.toPDCode = (trefoil false).toPDCode → D.normalizedKauffmanBracket a =
        ((a⁻¹ : Rˣ) : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 12 - ((a⁻¹ : Rˣ) : R) ^ 16) ∧
    (∀ {R : Type*} [CommRing R] (a : Rˣ) (D : OrientedPDCode 3),
      D.toPDCode = (trefoil true).toPDCode → D.normalizedKauffmanBracket a =
        (a : R) ^ 4 + (a : R) ^ 12 - (a : R) ^ 16) ∧
    (∀ D D' : OrientedPDCode 3, D.toPDCode = (trefoil false).toPDCode →
      D'.toPDCode = (trefoil true).toPDCode → ¬ OrientedPDCode.ReidemeisterEquiv D D') :=
  ⟨fun o => ⟨planar o, trefoil_components o, sign o⟩, fun a => bracket_positive a,
    fun a _ h => X_positive h a, fun a _ h => X_negative h a, fun _ _ h h' => not_equivalent h h'⟩

end Arche.Lessons.Knots.TwoTrefoils
