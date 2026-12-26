import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.PaperRings

/-!
Certificates for the drills of
`library/drills/dev.top.choices.classes.paper-rings.yaml`.
-/

/-! ### Ways to glue -/

section Glue

variable {V E : Type*}

/-- The pieces are `V` and the joints are `E`. The joint `e` is between the pieces `a e` and `b e`. A
way to glue is a sign at each joint: `1` where the marked sides fit, `-1` where they do not. The pieces
with `x v = -1` are turned over. This changes the sign at a joint once for each of its two pieces that is
turned over. -/
def turn (a b : E → V) (x : V → ℤˣ) (s : E → ℤˣ) : E → ℤˣ := fun e => x (a e) * s e * x (b e)

/-- Two ways are the same if one becomes the other by turning over pieces of the set `M`. -/
def same (a b : E → V) (M : Set V) : Setoid (E → ℤˣ) where
  r s s' := ∃ x : V → ℤˣ, (∀ v, v ∉ M → x v = 1) ∧ turn a b x s = s'
  iseqv := by
    refine ⟨fun s => ⟨1, fun _ _ => rfl, by ext; simp [turn]⟩, ?_, ?_⟩
    · rintro s _ ⟨x, hx, rfl⟩
      refine ⟨x, hx, funext fun e => ?_⟩
      calc x (a e) * (x (a e) * s e * x (b e)) * x (b e)
          = (x (a e) * x (a e)) * s e * (x (b e) * x (b e)) := by simp only [mul_assoc]
        _ = s e := by simp
    · rintro s _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      refine ⟨y * x, fun v hv => by simp [hx v hv, hy v hv], funext fun e => ?_⟩
      simp only [turn, Pi.mul_apply]
      rw [mul_comm (y (b e))]
      simp only [mul_assoc]

/-- The number of different ways, if the pieces of `M` may be turned over. -/
noncomputable def ways (a b : E → V) (M : Set V) : ℕ := Nat.card (Quotient (same a b M))

/-- If `f` does not change when pieces are turned over, and each way `s` is the same as the way `g (f s)`,
then there are as many ways as values of `f`. -/
theorem ways_eq {I : Type*} {a b : E → V} {M : Set V} (f : (E → ℤˣ) → I) (g : I → E → ℤˣ)
    (h : ∀ x : V → ℤˣ, (∀ v, v ∉ M → x v = 1) → ∀ s, f (turn a b x s) = f s)
    (hf : ∀ i, f (g i) = i) (hg : ∀ s, same a b M s (g (f s))) : ways a b M = Nat.card I := by
  refine Nat.card_congr ⟨Quotient.lift f ?_, fun i => Quotient.mk _ (g i), ?_, hf⟩
  · rintro s _ ⟨x, hx, rfl⟩
    exact (h x hx s).symm
  · intro q
    induction q using Quotient.inductionOn with
    | h s => exact (Quotient.sound (hg s)).symm

end Glue

/-- Five strips in an open chain: the joint `e` is between the strips `e` and `e + 1`. -/
def chainA : Fin 4 → Fin 5 := ![0, 1, 2, 3]
/-- The other strip at each joint of the chain. -/
def chainB : Fin 4 → Fin 5 := ![1, 2, 3, 4]
/-- Five strips in a ring: the joints of the chain, and the joint `4` between the strips `4` and `0`. -/
def ringA : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]
/-- The other strip at each joint of the ring. -/
def ringB : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]
/-- Two discs `0` and `1` and three strips `2`, `3`, `4`. The joints `0`, `1`, `2` are between the disc `0`
and the three strips, and the joints `3`, `4`, `5` between the disc `1` and the three strips. -/
def discA : Fin 6 → Fin 5 := ![0, 0, 0, 1, 1, 1]
/-- The strip at each joint of the discs. -/
def discB : Fin 6 → Fin 5 := ![2, 3, 4, 2, 3, 4]

theorem chain_same (s : Fin 4 → ℤˣ) : same chainA chainB Set.univ s 1 := by
  refine ⟨![1, s 0, s 0 * s 1, s 0 * s 1 * s 2, s 0 * s 1 * s 2 * s 3], by simp, ?_⟩
  ext e
  rcases Int.units_eq_one_or (s 0) with h0 | h0 <;> rcases Int.units_eq_one_or (s 1) with h1 | h1 <;>
  rcases Int.units_eq_one_or (s 2) with h2 | h2 <;> rcases Int.units_eq_one_or (s 3) with h3 | h3 <;>
  fin_cases e <;> simp [turn, chainA, chainB, h0, h1, h2, h3]

theorem ring_same (s : Fin 5 → ℤˣ) :
    same ringA ringB Set.univ s ![1, 1, 1, 1, ∏ e, s e] := by
  refine ⟨![1, s 0, s 0 * s 1, s 0 * s 1 * s 2, s 0 * s 1 * s 2 * s 3], by simp, ?_⟩
  ext e
  rcases Int.units_eq_one_or (s 0) with h0 | h0 <;> rcases Int.units_eq_one_or (s 1) with h1 | h1 <;>
  rcases Int.units_eq_one_or (s 2) with h2 | h2 <;> rcases Int.units_eq_one_or (s 3) with h3 | h3 <;>
  fin_cases e <;> simp [turn, ringA, ringB, Fin.prod_univ_five, h0, h1, h2, h3]

theorem ring_turn (x s : Fin 5 → ℤˣ) : ∏ e, turn ringA ringB x s e = ∏ e, s e := by
  simp only [turn, ringA, ringB, Fin.prod_univ_five, Matrix.cons_val]
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;> rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
  rcases Int.units_eq_one_or (x 2) with h2 | h2 <;> rcases Int.units_eq_one_or (x 3) with h3 | h3 <;>
  rcases Int.units_eq_one_or (x 4) with h4 | h4 <;> simp [h0, h1, h2, h3, h4]

/-- The product of the signs along the round trip over the strips `2` and `3`, and along the one over the
strips `2` and `4`. -/
def trips (s : Fin 6 → ℤˣ) : ℤˣ × ℤˣ := (s 0 * s 3 * s 4 * s 1, s 0 * s 3 * s 5 * s 2)

theorem disc_same (s : Fin 6 → ℤˣ) :
    same discA discB Set.univ s ![1, 1, 1, 1, (trips s).1, (trips s).2] := by
  refine ⟨![1, s 0 * s 3, s 0, s 1, s 2], by simp, ?_⟩
  ext e
  rcases Int.units_eq_one_or (s 0) with h0 | h0 <;> rcases Int.units_eq_one_or (s 1) with h1 | h1 <;>
  rcases Int.units_eq_one_or (s 2) with h2 | h2 <;> rcases Int.units_eq_one_or (s 3) with h3 | h3 <;>
  fin_cases e <;> simp [turn, discA, discB, trips, h0, h1, h2, h3]

theorem disc_turn (x : Fin 5 → ℤˣ) (s : Fin 6 → ℤˣ) : trips (turn discA discB x s) = trips s := by
  simp only [turn, discA, discB, trips, Matrix.cons_val]
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;> rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
  rcases Int.units_eq_one_or (x 2) with h2 | h2 <;> rcases Int.units_eq_one_or (x 3) with h3 | h3 <;>
  rcases Int.units_eq_one_or (x 4) with h4 | h4 <;> simp [h0, h1, h2, h3, h4]

/-- If only the three strips may be turned over, and not the discs, eight ways are left. -/
theorem disc_strips_only : ways discA discB {2, 3, 4} = 8 := by
  rw [ways_eq (I := ℤˣ × ℤˣ × ℤˣ) (fun s => (s 0 * s 3, s 1 * s 4, s 2 * s 5))
    (fun i => ![1, 1, 1, i.1, i.2.1, i.2.2])]
  · simp [Nat.card_eq_fintype_card]
  · intro x hx s
    have h0 : x 0 = 1 := hx 0 (by simp)
    have h1 : x 1 = 1 := hx 1 (by simp)
    simp only [turn, discA, discB, Matrix.cons_val, h0, h1]
    rcases Int.units_eq_one_or (x 2) with h2 | h2 <;> rcases Int.units_eq_one_or (x 3) with h3 | h3 <;>
    rcases Int.units_eq_one_or (x 4) with h4 | h4 <;> simp [h2, h3, h4]
  · intro i; simp
  · intro s
    refine ⟨![1, 1, s 0, s 1, s 2], ?_, ?_⟩
    · intro v hv
      fin_cases v <;> simp_all
    · ext e
      fin_cases e <;> simp [turn, discA, discB, mul_comm]

/-- Drill `dev.top.choices.classes.paper-rings/count-ways`. If every piece may be turned over, there is
one way for five strips in an open chain, there are two for five strips in a ring, and four for two discs
joined by three strips.

For the explanation: in the chain all joints can be made to fit. In the ring all but one can, and the last
one then has the product of all signs, which is `1` exactly if the number of joints that do not fit is
even. With the discs four joints can be made to fit, and turning over never changes the product of the
signs along a round trip; the two signs that are left are these products, and they can be anything.

If only the three *strips* may be turned over, and not the discs, the last number is `8` and not `4`. -/
theorem count_ways :
    (ways chainA chainB Set.univ = 1 ∧ ways ringA ringB Set.univ = 2 ∧
      ways discA discB Set.univ = 4) ∧
    (∀ s, same chainA chainB Set.univ s 1) ∧
    (∀ s, same ringA ringB Set.univ s ![1, 1, 1, 1, ∏ e, s e]) ∧
    (∀ s : Fin 5 → ℤˣ, ∏ e, s e = 1 ↔ Even (Finset.univ.filter fun e => s e = -1).card) ∧
    (∀ s, same discA discB Set.univ s ![1, 1, 1, 1, (trips s).1, (trips s).2]) ∧
    (∀ x s, trips (turn discA discB x s) = trips s) ∧
    (∀ p q : ℤˣ, trips ![1, 1, 1, 1, p, q] = (p, q)) ∧
    ways discA discB {2, 3, 4} = 8 := by
  refine ⟨⟨?_, ?_, ?_⟩, chain_same, ring_same, fun s => ?_, disc_same, disc_turn,
    fun p q => by simp [trips], disc_strips_only⟩
  · rw [ways_eq (I := Unit) (fun _ => ()) (fun _ => 1) (fun _ _ _ => rfl) (fun _ => rfl) chain_same]
    simp
  · rw [ways_eq (I := ℤˣ) (fun s => ∏ e, s e) (fun p => ![1, 1, 1, 1, p])
      (fun x _ s => ring_turn x s) (fun p => by simp [Fin.prod_univ_five]) ring_same]
    simp [Nat.card_eq_fintype_card]
  · rw [ways_eq (I := ℤˣ × ℤˣ) trips (fun p => ![1, 1, 1, 1, p.1, p.2])
      (fun x _ s => disc_turn x s) (fun p => by simp [trips]) disc_same]
    simp [Nat.card_eq_fintype_card]
  · have e : ∏ e, s e = ∏ e, if s e = -1 then (-1 : ℤˣ) else 1 :=
      Finset.prod_congr rfl fun e _ => by
        rcases Int.units_eq_one_or (s e) with h | h <;> simp [h]
    rw [e, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    exact neg_one_pow_eq_one_iff_even (by decide)

/-! ### Rules on the circle -/

section Rules

open TopologicalSpace

/-- `g` is an angle of the complex number `w`, in degrees. -/
def IsAngle (g : ℝ) (w : ℂ) : Prop := Complex.exp ((g * (Real.pi / 180) : ℝ) * Complex.I) = w

/-- A rule on the circle: for each open part `U` it names certain functions on `U`, the solutions, and says
how the functions from `U` to the whole numbers that are constant near each point act. -/
structure Rule where
  /-- Where the values of the solutions lie. -/
  Value : Type
  /-- The solutions over `U`. -/
  sol : (U : Opens Circle) → Set (U → Value)
  /-- How `n` acts on functions over `U`. -/
  act : (U : Opens Circle) → LocallyConstant U ℤ → (U → Value) → U → Value

/-- The question of the drill: for any two solutions over the same `U` there is exactly one `n` in `F(U)`
that leads from the first to the second. -/
def Rule.ExactlyOne (R : Rule) : Prop :=
  ∀ U, ∀ s ∈ R.sol U, ∀ t ∈ R.sol U, ∃! n, R.act U n s = t

/-- The five rules of the drill, in their order. -/
noncomputable def rules : Fin 5 → Rule := ![
  ⟨ℝ, fun _ => {g | Continuous g ∧ ∀ z, IsAngle (g z) (z : Circle)}, fun _ n g z => g z + 360 * n z⟩,
  ⟨ℝ, fun _ => {g | Continuous g ∧ ∀ z, IsAngle (g z) ((z : Circle) ^ 2 : ℂ)},
    fun _ n g z => g z + 360 * n z⟩,
  ⟨ℂ, fun _ => {r | Continuous r ∧ ∀ z, r z ^ 2 = (z : Circle)}, fun _ n r z => (-1) ^ n z * r z⟩,
  ⟨ℝ, fun _ => {g | Continuous g}, fun _ n g z => g z + n z⟩,
  ⟨ℤ, fun _ => {k | IsLocallyConstant k ∧ ∀ z, Odd (k z)}, fun _ n k z => k z + 2 * n z⟩]

/-- Two angles of the same number differ by whole turns. -/
theorem angle_diff {g h : ℝ} {w : ℂ} (hg : IsAngle g w) (hh : IsAngle h w) :
    ∃ k : ℤ, h = g + 360 * k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hh.trans hg.symm)
  refine ⟨k, ?_⟩
  have h2 : (h * (Real.pi / 180) : ℝ) = g * (Real.pi / 180) + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have := Real.pi_pos
  field_simp at h2
  linarith

/-- A continuous real function with whole values is constant near each point. -/
theorem locallyConstant_of_real {X : Type*} [TopologicalSpace X] {n : X → ℤ}
    (h : Continuous fun x => (n x : ℝ)) : IsLocallyConstant n :=
  (IsLocallyConstant.iff_continuous n).2
    (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 h)

/-- Two continuous angles of the same function differ by exactly one whole number of turns that is
constant near each point. -/
theorem angles_exactly {X : Type*} [TopologicalSpace X] {w : X → ℂ} {g h : X → ℝ}
    (hg : Continuous g) (hh : Continuous h) (ag : ∀ x, IsAngle (g x) (w x))
    (ah : ∀ x, IsAngle (h x) (w x)) :
    ∃! n : LocallyConstant X ℤ, (fun x => g x + 360 * (n x : ℝ)) = h := by
  choose k hk using fun x => angle_diff (ag x) (ah x)
  have e : (fun x => (k x : ℝ)) = fun x => (h x - g x) / 360 := by
    funext x
    rw [hk x]
    ring
  refine ⟨⟨k, locallyConstant_of_real (e ▸ by fun_prop)⟩, funext fun x => (hk x).symm, ?_⟩
  intro n hn
  ext x
  have h1 := congrFun hn x
  have h2 := hk x
  have : (n x : ℝ) = k x := by linarith
  exact_mod_cast this

/-- Two continuous square roots of the same function without zeros differ by exactly one sign that is
constant near each point. -/
theorem roots_exactly {X : Type*} [TopologicalSpace X] {r q : X → ℂ} (hr : Continuous r)
    (hq : Continuous q) (h0 : ∀ x, r x ≠ 0) (h : ∀ x, r x ^ 2 = q x ^ 2) :
    ∃! e : LocallyConstant X ℤˣ, (fun x => ((e x : ℤ) : ℂ) * r x) = q := by
  have h1 : ∀ x, ∃ e : ℤˣ, ((e : ℤ) : ℂ) * r x = q x := fun x => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h x) with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simp [h]⟩
  choose e he using h1
  have hc : IsLocallyConstant fun x => (e x : ℤ) := by
    apply locallyConstant_of_real
    have : (fun x => ((e x : ℤ) : ℝ)) = fun x => (q x / r x).re := by
      funext x
      rw [← he x, mul_div_cancel_right₀ _ (h0 x)]
      simp
    rw [this]
    exact Complex.continuous_re.comp (hq.div hr h0)
  refine ⟨⟨e, fun s => ?_⟩, funext he, ?_⟩
  · have := hc ((fun u : ℤˣ => (u : ℤ)) '' s)
    convert this using 1
    ext x
    simp [Units.val_inj]
  · intro n hn
    ext x
    have h3 : ((n x : ℤ) : ℂ) * r x = ((e x : ℤ) : ℂ) * r x := (congrFun hn x).trans (he x).symm
    exact_mod_cast mul_right_cancel₀ (h0 x) h3

/-- Near each point of the circle there is a continuous angle. -/
theorem angle_near (z : Circle) : ∃ U : Opens Circle, z ∈ U ∧
    ∃ g : U → ℝ, Continuous g ∧ ∀ y, IsAngle (g y) (y : Circle) := by
  have hc : Continuous fun y : Circle => ((y / z : Circle) : ℂ) := by fun_prop
  refine ⟨⟨{y | ((y / z : Circle) : ℂ) ∈ Complex.slitPlane}, Complex.isOpen_slitPlane.preimage hc⟩,
    by simp, fun y => (Complex.arg ((y / z : Circle) : ℂ) + Complex.arg z) * (180 / Real.pi), ?_, ?_⟩
  · refine Continuous.mul (Continuous.add ?_ continuous_const) continuous_const
    exact continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (f := fun y : {y : Circle | ((y / z : Circle) : ℂ) ∈ Complex.slitPlane} =>
        (((y : Circle) / z : Circle) : ℂ))
        (Complex.continuousAt_arg y.2) (hc.comp continuous_subtypeVal).continuousAt
  · intro y
    have e : (Complex.arg (((y : Circle) / z : Circle) : ℂ) + Complex.arg z) * (180 / Real.pi) *
        (Real.pi / 180) = Complex.arg (((y : Circle) / z : Circle) : ℂ) + Complex.arg z := by
      have := Real.pi_ne_zero
      field_simp
    have key : ∀ w : Circle, Complex.exp (Complex.arg w * Complex.I) = w := fun w => by
      simpa using Complex.norm_mul_exp_arg_mul_I (w : ℂ)
    rw [IsAngle, e, Complex.ofReal_add, add_mul, Complex.exp_add, key, key, ← Circle.coe_mul,
      div_mul_cancel]

/-- Near each point of the circle each of the five rules has a solution. -/
theorem solution_near (i : Fin 5) (z : Circle) :
    ∃ U : Opens Circle, z ∈ U ∧ ((rules i).sol U).Nonempty := by
  obtain ⟨U, hz, g, hg, ag⟩ := angle_near z
  refine ⟨U, hz, ?_⟩
  fin_cases i
  · exact ⟨g, hg, ag⟩
  · refine ⟨fun y => 2 * g y, by fun_prop, fun y => ?_⟩
    change Complex.exp ((2 * g y * (Real.pi / 180) : ℝ) * Complex.I) = _
    rw [← ag y, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · refine ⟨fun y => Complex.exp ((g y / 2 * (Real.pi / 180) : ℝ) * Complex.I), by fun_prop,
      fun y => ?_⟩
    rw [← ag y, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · exact ⟨g, hg⟩
  · exact ⟨fun _ => (1 : ℤ), IsLocallyConstant.const (1 : ℤ), fun _ => odd_one⟩

/-- The rule for square roots: `n` and `n'` have the same effect exactly if they differ by even
numbers. -/
theorem roots_effect {U : Opens Circle} {r : U → ℂ} (hr : r ∈ (rules 2).sol U)
    (n n' : LocallyConstant U ℤ) :
    (rules 2).act U n r = (rules 2).act U n' r ↔ ∀ z, Even (n z - n' z) := by
  have h0 : ∀ z, r z ≠ 0 := fun z h => by
    have h1 : r z ^ 2 = ((z : Circle) : ℂ) := hr.2 z
    rw [h] at h1
    exact Circle.coe_ne_zero (z : Circle) (by simpa using h1.symm)
  have key : ∀ m : ℤ, ((-1 : ℂ) ^ m = 1 ↔ Even m) := fun m => by
    rcases Int.even_or_odd m with h | h
    · simp [h.neg_one_zpow, h]
    · rw [h.neg_one_zpow]
      exact ⟨fun h' => by norm_num at h', fun h' => absurd h' (Int.not_even_iff_odd.2 h)⟩
  rw [funext_iff]
  refine forall_congr' fun z => ?_
  change (-1 : ℂ) ^ n z * r z = (-1 : ℂ) ^ n' z * r z ↔ _
  rw [mul_left_inj' (h0 z), ← key, zpow_sub₀ (by norm_num), div_eq_one_iff_eq]
  exact zpow_ne_zero _ (by norm_num)

/-- Drill `dev.top.choices.classes.paper-rings/which-are-torsors`. For the rules `0`, `1` and `4`, and for
no other, there is for any two solutions over the same open part of the circle exactly one `n` that leads
from the first to the second.

For the explanation: for the square roots there always is such an `n`, but `n` and `n'` have the same
effect exactly if they differ by even numbers, as `0` and `2` do. For the continuous real functions there
is at most one `n`, and none from the function `0` to the function `1/2`.

For the note: each of the five rules has solutions near each point of the circle. So the rules `0`, `1`, `4`
meet both conditions of a torsor (that the solutions form a sheaf is not stated here). The square roots differ by exactly one *sign* that is constant near each point, and the
continuous real functions by exactly one continuous real function. -/
theorem which_are_torsors :
    {i | (rules i).ExactlyOne} = {0, 1, 4} ∧
    (∀ U, ∀ r ∈ (rules 2).sol U, ∀ q ∈ (rules 2).sol U, ∃ n, (rules 2).act U n r = q) ∧
    (∀ U, ∀ r ∈ (rules 2).sol U, ∀ n n', (rules 2).act U n r = (rules 2).act U n' r ↔
      ∀ z, Even (n z - n' z)) ∧
    (∀ U, ∀ g ∈ (rules 3).sol U, ∀ n n', (rules 3).act U n g = (rules 3).act U n' g → n = n') ∧
    (∀ U : Opens Circle, (U : Set Circle).Nonempty → ∀ n : LocallyConstant U ℤ,
      (rules 3).act U n (fun _ => (0 : ℝ)) ≠ fun _ => (1 / 2 : ℝ)) ∧
    (∀ i z, ∃ U : Opens Circle, z ∈ U ∧ ((rules i).sol U).Nonempty) ∧
    (∀ (U : Opens Circle) (r q : U → ℂ), r ∈ (rules 2).sol U → q ∈ (rules 2).sol U →
      ∃! e : LocallyConstant U ℤˣ, (fun x => ((e x : ℤ) : ℂ) * r x) = q) ∧
    (∀ (U : Opens Circle) (g h : U → ℝ), g ∈ (rules 3).sol U → h ∈ (rules 3).sol U →
      ∃! a : C(U, ℝ), (fun x => g x + a x) = h) := by
  have hroots : ∀ (U : Opens Circle) (r q : U → ℂ), r ∈ (rules 2).sol U → q ∈ (rules 2).sol U →
      ∃! e : LocallyConstant U ℤˣ, (fun x => ((e x : ℤ) : ℂ) * r x) = q := by
    intro U r q hr hq
    refine roots_exactly hr.1 hq.1 (fun z h => ?_) fun z => (hr.2 z).trans (hq.2 z).symm
    have h1 : r z ^ 2 = ((z : Circle) : ℂ) := hr.2 z
    rw [h] at h1
    exact Circle.coe_ne_zero (z : Circle) (by simpa using h1.symm)
  have hhalf : ∀ U : Opens Circle, (U : Set Circle).Nonempty → ∀ n : LocallyConstant U ℤ,
      (rules 3).act U n (fun _ => (0 : ℝ)) ≠ fun _ => (1 / 2 : ℝ) := by
    rintro U ⟨z, hz⟩ n h
    have h1 : (0 : ℝ) + n ⟨z, hz⟩ = 1 / 2 := congrFun h ⟨z, hz⟩
    have h2 : ((2 * n ⟨z, hz⟩ : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    have h3 : 2 * n ⟨z, hz⟩ = 1 := by exact_mod_cast h2
    omega
  refine ⟨?_, ?_, fun U r hr => roots_effect hr, ?_, hhalf, solution_near, hroots, ?_⟩
  · have h0 : (rules 0).ExactlyOne := fun U s hs t ht => angles_exactly hs.1 ht.1 hs.2 ht.2
    have h1 : (rules 1).ExactlyOne := fun U s hs t ht => angles_exactly hs.1 ht.1 hs.2 ht.2
    have h2 : ¬ (rules 2).ExactlyOne := by
      intro h
      obtain ⟨U, hz, (r : U → ℂ), hr⟩ := solution_near 2 1
      obtain ⟨n, -, hn⟩ := h U r hr r hr
      have e0 := hn (LocallyConstant.const U 0) (funext fun z => one_mul (r z))
      have e2 := hn (LocallyConstant.const U 2) (funext fun z => by
        change (-1 : ℂ) ^ (2 : ℤ) * r z = r z
        rw [(by norm_num : (-1 : ℂ) ^ (2 : ℤ) = 1)]
        exact one_mul (r z))
      have := LocallyConstant.congr_fun (e0.trans e2.symm) ⟨1, hz⟩
      simp at this
    have h3 : ¬ (rules 3).ExactlyOne := by
      intro h
      obtain ⟨n, hn, -⟩ := h ⊤ (fun _ => (0 : ℝ)) (continuous_const (Y := ℝ)) (fun _ => (1 / 2 : ℝ))
        (continuous_const (Y := ℝ))
      exact hhalf ⊤ ⟨1, trivial⟩ n hn
    have h4 : (rules 4).ExactlyOne := by
      intro U (s : U → ℤ) hs (t : U → ℤ) ht
      have hd : ∀ z, ∃ k : ℤ, s z + 2 * k = t z := fun z => by
        obtain ⟨a, ha⟩ := hs.2 z
        obtain ⟨b, hb⟩ := ht.2 z
        exact ⟨b - a, by rw [ha, hb]; ring⟩
      choose k hk using hd
      have e : k = fun z => (t z - s z) / 2 := by
        funext z
        have := hk z
        omega
      refine ⟨⟨k, ?_⟩, funext hk, fun n hn => ?_⟩
      · rw [e]
        exact (ht.1.sub hs.1).comp fun m : ℤ => m / 2
      · ext z
        have h5 : s z + 2 * n z = t z := congrFun hn z
        have h6 := hk z
        change n z = k z
        omega
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3, h4]
  · intro U (r : U → ℂ) hr (q : U → ℂ) hq
    obtain ⟨e, he, -⟩ := hroots U r q hr hq
    refine ⟨e.map fun u => if u = 1 then 0 else 1, ?_⟩
    rw [← he]
    funext z
    change (-1 : ℂ) ^ (if e z = 1 then (0 : ℤ) else 1) * r z = ((e z : ℤ) : ℂ) * r z
    rcases Int.units_eq_one_or (e z) with h | h <;> simp [h]
  · intro U (g : U → ℝ) _ n n' h
    ext z
    have h1 : (g z : ℝ) + n z = g z + n' z := congrFun h z
    exact_mod_cast add_left_cancel h1
  · intro U g h hg hh
    have hg' : Continuous g := hg
    have hh' : Continuous h := hh
    refine ⟨⟨fun x => h x - g x, hh'.sub hg'⟩, by funext x; simp, fun a ha => ?_⟩
    ext x
    have := congrFun ha x
    change a x = h x - g x
    linarith

end Rules

/-! ### Columns -/

/-- Drill `dev.top.choices.classes.paper-rings/columns`. Let `f i j` be whole numbers with
`f i j + f j k = f i k` for all `i`, `j`, `k`, and `f 0 1 = 2`, `f 1 2 = -5`. Then the family `t₁` of the
numbers `f 0 1`, `f 1 1`, `f 2 1` is `(2, 0, 5)`, and each member is by `2` greater than the member of
`t₀ = (0, -2, 3)` in the same place. The other numbers of the explanation are right too. There is exactly
one such table. In every table with the rule the columns `k` and `l` differ in each place by `f k l`. -/
theorem columns :
    (∀ f : Fin 3 → Fin 3 → ℤ, (∀ i j k, f i j + f j k = f i k) → f 0 1 = 2 → f 1 2 = -5 →
      (f 0 1 = 2 ∧ f 1 1 = 0 ∧ f 2 1 = 5 ∧ ∀ i d, f i 1 = f i 0 + d ↔ d = 2) ∧
      (f 0 2 = -3 ∧ f 2 0 = 3 ∧ f 0 0 = 0 ∧ f 1 0 = -2)) ∧
    (∃! f : Fin 3 → Fin 3 → ℤ, (∀ i j k, f i j + f j k = f i k) ∧ f 0 1 = 2 ∧ f 1 2 = -5) ∧
    (∀ f : Fin 3 → Fin 3 → ℤ, (∀ i j k, f i j + f j k = f i k) →
      (∀ i, f i i = 0) ∧ (∀ i j, f j i = -f i j) ∧ ∀ i k l, f i l - f i k = f k l) := by
  have key : ∀ f : Fin 3 → Fin 3 → ℤ, (∀ i j k, f i j + f j k = f i k) → f 0 1 = 2 → f 1 2 = -5 →
      f = ![![0, 2, -3], ![-2, 0, -5], ![3, 5, 0]] := by
    intro f h h1 h2
    have a := h 0 0 0
    have b := h 1 1 1
    have c := h 2 2 2
    have d := h 0 1 0
    have e := h 1 2 1
    have g := h 0 1 2
    have k := h 0 2 0
    funext i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  refine ⟨fun f h h1 h2 => ?_, ⟨_, ⟨by decide, rfl, rfl⟩, fun f h => key f h.1 h.2.1 h.2.2⟩,
    fun f h => ⟨fun i => by have := h i i i; omega, fun i j => ?_, fun i k l => ?_⟩⟩
  · rw [key f h h1 h2]
    refine ⟨⟨rfl, rfl, rfl, fun i d => ?_⟩, rfl, rfl, rfl, rfl⟩
    fin_cases i <;> simp <;> omega
  · have := h i j i
    have := h i i i
    omega
  · have := h i k l
    omega

/-! ### Scales -/

section Scales

/-- A strip, from its left end `0` to its right end `1`. -/
abbrev Strip := Set.Icc (0 : ℝ) 1

/-- What the factors `c₀₁`, `c₁₂`, `c₀₂` become if the readings on the strip `i` are multiplied by the
function `b i`. The factor `c i j` becomes `c i j * b j / b i`, with the values at the joint. The right end
of strip `0` is joined to the left end of strip `1`, the right end of strip `1` to the left end of strip
`2`, and the right end of strip `2` to the left end of strip `0`. -/
noncomputable def change (c : Fin 3 → ℝ) (b : Fin 3 → Strip → ℝ) : Fin 3 → ℝ :=
  ![c 0 * b 1 0 / b 0 1, c 1 * b 2 0 / b 1 1, c 2 * b 2 1 / b 0 0]

/-- One may multiply by these functions: they are continuous along the strip and nowhere `0`. -/
def Allowed (b : Fin 3 → Strip → ℝ) : Prop := ∀ i, Continuous (b i) ∧ ∀ x, b i x ≠ 0

/-- One can reach that the three factors all become `1`. -/
def Plain (c : Fin 3 → ℝ) : Prop := ∃ b, Allowed b ∧ change c b = 1

/-- A continuous function on a strip without zeros has the same sign everywhere. -/
theorem same_sign {b : Strip → ℝ} (hb : Continuous b) (h0 : ∀ x, b x ≠ 0) (x y : Strip) :
    0 < b x * b y := by
  by_contra h
  have h' := mul_neg_iff.1 (lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero (h0 x) (h0 y)))
  rcases h' with ⟨p, q⟩ | ⟨p, q⟩
  · obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hb ⟨y, q.le⟩ ⟨x, p.le⟩
    exact h0 z hz
  · obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hb ⟨x, p.le⟩ ⟨y, q.le⟩
    exact h0 z hz

/-- No allowed change alters the sign of the product of the three factors. -/
theorem product_sign (c : Fin 3 → ℝ) {b : Fin 3 → Strip → ℝ} (hb : Allowed b) :
    ∃ p : ℝ, 0 < p ∧ change c b 0 * change c b 1 * change c b 2 = p * (c 0 * c 1 * c 2) := by
  have h := fun i => same_sign (hb i).1 (hb i).2 0 1
  have n := fun i => (hb i).2
  refine ⟨(b 0 0 * b 0 1)⁻¹ * (b 1 0 * b 1 1 / b 1 1 ^ 2) * (b 2 0 * b 2 1), ?_, ?_⟩
  · have := h 0
    have := h 1
    have := h 2
    have := n 1 1
    positivity
  · have := n 0 0
    have := n 0 1
    have := n 1 1
    simp only [change, Matrix.cons_val]
    field_simp

/-- A function along the strip that is `1` on the first third, `u` on the last third, and changes slowly in
between. -/
noncomputable def slow (u : ℝ) (x : Strip) : ℝ := 1 + (u - 1) * max 0 (min 1 (3 * (x : ℝ) - 1))

theorem slow_spec {u : ℝ} (hu : 0 < u) : Continuous (slow u) ∧ (∀ x, 0 < slow u x) ∧
    (∀ x : Strip, (x : ℝ) ≤ 1 / 3 → slow u x = 1) ∧ ∀ x : Strip, 2 / 3 ≤ (x : ℝ) → slow u x = u := by
  refine ⟨by unfold slow; fun_prop, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h0 : 0 ≤ max 0 (min 1 (3 * (x : ℝ) - 1)) := le_max_left _ _
    have h1 : max 0 (min 1 (3 * (x : ℝ) - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    unfold slow
    generalize max 0 (min 1 (3 * (x : ℝ) - 1)) = m at h0 h1
    rcases h0.eq_or_lt with rfl | h0
    · simp
    · nlinarith [mul_pos hu h0]
  · rw [slow, max_eq_left ((min_le_right _ _).trans (by linarith))]
    simp
  · rw [slow, min_eq_left (by linarith), max_eq_right zero_le_one]
    ring

/-- If the product is positive, one can reach `1` everywhere, even with functions that are constant on the
first and on the last third of each strip. So it does not matter how wide the joints are. -/
theorem plain_of_pos {c : Fin 3 → ℝ} (h : 0 < c 0 * c 1 * c 2) :
    ∃ b, Allowed b ∧ change c b = 1 ∧ ∀ i (x : Strip),
      ((x : ℝ) ≤ 1 / 3 → b i x = b i 0) ∧ (2 / 3 ≤ (x : ℝ) → b i x = b i 1) := by
  have hc : c 0 ≠ 0 ∧ c 1 ≠ 0 ∧ c 2 ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro h0 <;> simp [h0] at h
  have hu : 0 < c 0 * c 1 / c 2 := by
    have : c 0 * c 1 / c 2 = c 0 * c 1 * c 2 / c 2 ^ 2 := by
      have := hc.2.2
      field_simp
    rw [this]
    have := hc.2.2
    positivity
  obtain ⟨sc, sp, s0, s1⟩ := slow_spec hu
  have e0 := s0 0 (by simp)
  have e1 := s1 1 (by norm_num)
  obtain ⟨n0, n1, n2⟩ := hc
  refine ⟨![fun _ => 1, fun _ => 1 / c 0, fun x => 1 / (c 0 * c 1) * slow (c 0 * c 1 / c 2) x],
    ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨continuous_const, fun _ => one_ne_zero⟩
    · exact ⟨continuous_const, fun _ => one_div_ne_zero n0⟩
    · exact ⟨continuous_const.mul sc, fun x =>
        mul_ne_zero (one_div_ne_zero (mul_ne_zero n0 n1)) (sp x).ne'⟩
  · funext i
    fin_cases i
    · simp [change, n0]
    · simp only [change, Fin.mk_one, Matrix.cons_val, e0, Pi.one_apply]
      field_simp
    · simp only [change, Fin.reduceFinMk, Matrix.cons_val, e1, Pi.one_apply]
      field_simp
  · intro i x
    fin_cases i
    · simp
    · simp
    · refine ⟨fun hx => ?_, fun hx => ?_⟩
      · simp only [Fin.reduceFinMk, Matrix.cons_val, e0, s0 x hx]
      · simp only [Fin.reduceFinMk, Matrix.cons_val, e1, s1 x hx]

/-- The ring becomes plain exactly if the product of the three factors is positive. -/
theorem plain_iff (c : Fin 3 → ℝ) : Plain c ↔ 0 < c 0 * c 1 * c 2 := by
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨p, hp, e⟩ := product_sign c hb
    rw [h] at e
    simp only [Pi.one_apply, mul_one] at e
    exact (mul_pos_iff_of_pos_left hp).1 (e ▸ one_pos)
  · intro h
    obtain ⟨b, hb, e, -⟩ := plain_of_pos h
    exact ⟨b, hb, e⟩

/-- The factors `c₀₁`, `c₁₂`, `c₀₂` of the five options. -/
def factors : Fin 5 → Fin 3 → ℝ :=
  ![![2, 3, 5], ![-1, 2, 3], ![-2, -1, 7], ![1, -1, -4], ![-1, -1, -1]]

/-- Drill `dev.top.choices.classes.paper-rings/which-become-plain`. For the options `0`, `2` and `3`, and for
no other, one can reach that all three factors become `1`.

For all factors this is possible exactly if `c₀₁ c₁₂ c₀₂` is positive, and then also with functions that are
constant on the first and last third of each strip, so that wide joints make no difference. An allowed
function has the same sign on the whole strip, and no allowed change alters the sign of the product. If the
product is positive, corrections `1` and `-1` make all factors positive, which is the first step of the note.

With a constant on each strip instead of a function, it is possible exactly if `c₀₁ c₁₂ = c₀₂`, for
factors that are not `0`, and so for none of the five options. -/
theorem which_become_plain :
    {i | Plain (factors i)} = {0, 2, 3} ∧
    (∀ c, Plain c ↔ 0 < c 0 * c 1 * c 2) ∧
    (∀ c : Fin 3 → ℝ, 0 < c 0 * c 1 * c 2 → ∃ b, Allowed b ∧ change c b = 1 ∧ ∀ i (x : Strip),
      ((x : ℝ) ≤ 1 / 3 → b i x = b i 0) ∧ (2 / 3 ≤ (x : ℝ) → b i x = b i 1)) ∧
    (∀ b : Strip → ℝ, Continuous b → (∀ x, b x ≠ 0) → ∀ x y, 0 < b x * b y) ∧
    (∀ c b, Allowed b →
      ∃ p : ℝ, 0 < p ∧ change c b 0 * change c b 1 * change c b 2 = p * (c 0 * c 1 * c 2)) ∧
    (∀ c : Fin 3 → ℝ, 0 < c 0 * c 1 * c 2 → ∃ e : Fin 3 → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∀ j, 0 < change c (fun i _ => e i) j) ∧
    (∀ c : Fin 3 → ℝ, (∀ i, c i ≠ 0) →
      ((∃ e : Fin 3 → ℝ, (∀ i, e i ≠ 0) ∧ change c (fun i _ => e i) = 1) ↔ c 0 * c 1 = c 2)) ∧
    (∀ i, factors i 0 * factors i 1 ≠ factors i 2) := by
  refine ⟨?_, plain_iff, fun c => plain_of_pos, fun b => same_sign, fun c b => product_sign c, ?_,
    ?_, ?_⟩
  · ext i
    rw [Set.mem_ofPred_eq, plain_iff]
    fin_cases i <;> simp [factors]
  · intro c h
    have n0 : c 0 ≠ 0 := by rintro h0; simp [h0] at h
    have n1 : c 1 ≠ 0 := by rintro h0; simp [h0] at h
    rcases n0.lt_or_gt with h0 | h0 <;> rcases n1.lt_or_gt with h1 | h1
    · have h2 : 0 < c 2 := (pos_iff_pos_of_mul_pos h).1 (mul_pos_of_neg_of_neg h0 h1)
      refine ⟨![1, -1, 1], fun i => by fin_cases i <;> simp, fun j => ?_⟩
      fin_cases j <;> simp [change, div_neg] <;> linarith
    · have h2 : c 2 < 0 := (neg_iff_neg_of_mul_pos h).1 (mul_neg_of_neg_of_pos h0 h1)
      refine ⟨![-1, 1, 1], fun i => by fin_cases i <;> simp, fun j => ?_⟩
      fin_cases j <;> simp [change, div_neg] <;> linarith
    · have h2 : c 2 < 0 := (neg_iff_neg_of_mul_pos h).1 (mul_neg_of_pos_of_neg h0 h1)
      refine ⟨![1, 1, -1], fun i => by fin_cases i <;> simp, fun j => ?_⟩
      fin_cases j <;> simp [change] <;> linarith
    · have h2 : 0 < c 2 := (pos_iff_pos_of_mul_pos h).1 (mul_pos h0 h1)
      refine ⟨![1, 1, 1], fun i => by fin_cases i <;> simp, fun j => ?_⟩
      fin_cases j <;> simp [change] <;> linarith
  · intro c hc
    constructor
    · rintro ⟨e, he, h⟩
      have a0 := congrFun h 0
      have a1 := congrFun h 1
      have a2 := congrFun h 2
      have := he 0
      have := he 1
      have := he 2
      simp only [change, Matrix.cons_val, Pi.one_apply] at a0 a1 a2
      rw [div_eq_one_iff_eq (he _)] at a0 a1 a2
      apply mul_right_cancel₀ (he 2)
      rw [mul_assoc, a1, a0, a2]
    · intro h
      have := hc 0
      have := hc 1
      refine ⟨![1, 1 / c 0, 1 / (c 0 * c 1)], fun i => by fin_cases i <;> simp [hc], ?_⟩
      funext j
      fin_cases j
      · simp [change, hc]
      · simp only [change, Fin.mk_one, Matrix.cons_val, Pi.one_apply]
        field_simp
      · simp only [change, Fin.reduceFinMk, Matrix.cons_val, Pi.one_apply, ← h]
        field_simp
  · intro i
    fin_cases i <;> simp [factors] <;> norm_num

end Scales

end Arche.Drills.Items.PaperRings
