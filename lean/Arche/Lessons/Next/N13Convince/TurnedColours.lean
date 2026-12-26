import Arche.Lessons.ZeroKnowledge.ThreeColouring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Turning the colours instead of mixing them

The conversation for three colours of `ZeroKnowledge.ThreeColouring` with a prover who draws only one
of the three turns. The colours are `Fin 3`, so the colours 1, 2, 3 of the prose are 0, 1, 2 here, and
the turns are the maps `a ↦ a + c`.
-/

namespace Arche.Lessons.Next.N13Convince.TurnedColours

open scoped ENNReal
open Arche.Lessons.ZeroKnowledge.Repetition Arche.Lessons.ZeroKnowledge.Shared
open Arche.Lessons.ZeroKnowledge.ThreeColouring (Colour Proper Different one_round)

variable {V : Type*} {G : SimpleGraph V}

/-- The turn by `c`: nobody changes, or `1 → 2 → 3 → 1`, or `1 → 3 → 2 → 1`. -/
def turn (c : Colour) : Equiv.Perm Colour := Equiv.addRight c

@[simp] lemma turn_apply (c a : Colour) : turn c a = a + c := rfl

/-- The three turns are the three renamings of the problem. -/
lemma turns : turn 0 = 1 ∧ (turn 1 0 = 1 ∧ turn 1 1 = 2 ∧ turn 1 2 = 0) ∧
    (turn 2 0 = 2 ∧ turn 2 2 = 1 ∧ turn 2 1 = 0) := by decide

/-! ### Step 1: the bound -/

/-- One round: the prover makes his random choice with the distribution `ρ`, and then, independently
of it, the verifier chooses an edge uniformly. -/
noncomputable def oneRound (G : SimpleGraph V) [Fintype G.edgeSet] [Nonempty G.edgeSet] {R : Type*}
    (ρ : PMF R) : PMF (R × G.edgeSet) :=
  ρ.bind fun r => (uniform G.edgeSet).map fun e => (r, e)

/-- A prover with random choices from `R`. When he fills the boxes of a round he knows all earlier
rounds, with his own choices, and his choice for this round, but not the edge. He may refuse to open
the boxes. -/
structure Prover (G : SimpleGraph V) (R : Type*) where
  boxes : List (R × G.edgeSet) → R → V → Option Colour
  opens : List (R × G.edgeSet) → R → G.edgeSet → Bool

/-- The verifier accepts the round with the random choices `w`. -/
def Prover.Good {R : Type*} (P : Prover G R) (past : List (R × G.edgeSet)) (w : R × G.edgeSet) :
    Prop := P.opens past w.1 w.2 = true ∧ Different (P.boxes past w.1) w.2

/-- All rounds are accepted. -/
def Prover.Accepted {R : Type*} (P : Prover G R) : List (R × G.edgeSet) → Prop :=
  AllAccepted (fun past w => past ++ [w]) P.Good []

/-- The prover of the problem: in each round he has some map `κ` from the vertices to the colours,
which may depend on the past, and his random choice is the turn. -/
def turning (κ : List (Colour × G.edgeSet) → V → Colour) : Prover G Colour where
  boxes past c x := some (turn c (κ past x))
  opens _ _ _ := true

variable [Fintype G.edgeSet] [Nonempty G.edgeSet]

/-- For each choice of the prover the contents are fixed before the verifier chooses. So the bound for
one round of the original conversation holds, and how the contents were found does not matter. -/
lemma round_le (h : ¬ ∃ κ, Proper G κ) {R : Type*} (ρ : PMF R) (P : Prover G R)
    (past : List (R × G.edgeSet)) :
    prob (oneRound G ρ) (P.Good past) ≤ ENNReal.ofReal (1 - 1 / Fintype.card G.edgeSet) := by
  rw [oneRound, prob_bind]
  calc _ ≤ ∑' r, ρ r * ENNReal.ofReal (1 - 1 / Fintype.card G.edgeSet) := by
        refine tsum_le_tsum fun r => ?_
        gcongr
        rw [prob_map]
        exact one_round h ⟨fun _ => P.boxes past r, fun _ => P.opens past r⟩ []
    _ = _ := by rw [ENNReal.tsum_mul_right, ρ.tsum_coe, one_mul]

theorem bound (h : ¬ ∃ κ, Proper G κ) {R : Type*} (ρ : PMF R) (P : Prover G R) (t : ℕ) :
    prob (draws (oneRound G ρ) t) P.Accepted ≤
      ENNReal.ofReal ((1 - 1 / Fintype.card G.edgeSet) ^ t) := by
  have pos : (1 : ℝ) ≤ Fintype.card G.edgeSet := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G.edgeSet)
  rw [ENNReal.ofReal_pow (by rw [sub_nonneg, div_le_one (by linarith)]; exact pos)]
  exact fix_the_past _ _ _ (round_le h ρ P) [] t

/-- A true claim is still accepted with certainty. -/
theorem certain {κ : V → Colour} (h : Proper G κ) (t : ℕ) :
    prob (draws (oneRound G (uniform Colour)) t) (turning fun _ => κ).Accepted = 1 := by
  rw [← one_pow t]
  refine fix_the_past_eq _ _ _ (fun past => prob_eq_one.mpr ?_) _ t
  rintro ⟨c, e, he⟩ -
  refine ⟨rfl, ?_⟩
  rintro x y rfl
  exact ⟨_, _, rfl, rfl, (turn c).injective.ne (h x y he)⟩

omit [Fintype G.edgeSet] [Nonempty G.edgeSet]

/-! ### Step 2: the differences -/

/-- What the verifier has seen in a round: the two vertices that he named, and the contents of their
boxes. -/
abbrev Look (V : Type*) := (V × V) × Colour × Colour

/-- The looks for the colouring `κ`, if the rounds have the turns and edges of the list `l`. -/
def looks (κ : V → Colour) (l : List (Colour × V × V)) : List (Look V) :=
  l.map fun r => (r.2, turn r.1 (κ r.2.1), turn r.1 (κ r.2.2))

open Classical in
/-- The difference of the colours of `y` and `x`, read from the first look at the edge `xy`, which
may have been named as `(x, y)` or as `(y, x)`. -/
noncomputable def diff (L : List (Look V)) (x y : V) : Colour :=
  match L.find? fun v => decide (v.1 = (x, y) ∨ v.1 = (y, x)) with
  | some v => if v.1 = (x, y) then v.2.2 - v.2.1 else v.2.1 - v.2.2
  | none => 0

/-- Add the differences along a path. -/
noncomputable def along (L : List (Look V)) : ∀ {x y : V}, G.Walk x y → Colour
  | _, _, .nil => 0
  | x, _, .cons (v := z) _ w => diff L x z + along L w

/-- The colouring that the verifier writes down: `x₀` gets the first colour, and every other vertex
the sum of the differences along a path from `x₀`. It depends on the looks only. -/
noncomputable def write (hG : G.Connected) (x₀ : V) (L : List (Look V)) (x : V) : Colour :=
  0 + along L (hG.preconnected x₀ x).some

/-- A turn adds a constant, so the difference is right, in whichever round it was seen. -/
lemma diff_eq (κ : V → Colour) (l : List (Colour × V × V)) {x y : V}
    (h : ∃ c, (c, x, y) ∈ l ∨ (c, y, x) ∈ l) : diff (looks κ l) x y = κ y - κ x := by
  classical
  unfold diff
  split
  · next v hv =>
    have h₁ : v.1 = (x, y) ∨ v.1 = (y, x) := by simpa using List.find?_some hv
    obtain ⟨⟨c, a, b⟩, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hv)
    simp only [Prod.mk.injEq, turn_apply] at h₁ ⊢
    split_ifs with h₂
    · obtain ⟨rfl, rfl⟩ := h₂; exact add_sub_add_right_eq_sub _ _ _
    · obtain ⟨rfl, rfl⟩ := h₁.resolve_left h₂; exact add_sub_add_right_eq_sub _ _ _
  · next hv =>
    exfalso
    rw [List.find?_eq_none] at hv
    obtain ⟨c, h | h⟩ := h
    · exact hv _ (List.mem_map_of_mem h) (by simp)
    · exact hv _ (List.mem_map_of_mem h) (by simp)

lemma along_eq (κ : V → Colour) (l : List (Colour × V × V))
    (h : ∀ x y, G.Adj x y → ∃ c, (c, x, y) ∈ l ∨ (c, y, x) ∈ l) {x y : V} (w : G.Walk x y) :
    along (looks κ l) w = κ y - κ x := by
  induction w with
  | nil => simp [along]
  | cons e w ih => rw [along, ih, diff_eq κ l (h _ _ e)]; abel

theorem written (hG : G.Connected) (x₀ : V) (κ : V → Colour) (l : List (Colour × V × V))
    (h : ∀ x y, G.Adj x y → ∃ c, (c, x, y) ∈ l ∨ (c, y, x) ∈ l) (x : V) :
    write hG x₀ (looks κ l) x = turn (0 - κ x₀) (κ x) := by
  rw [write, along_eq κ l h, turn_apply]; abel

/-! ### Step 3: only the uniform distribution -/

/-- The pair `(π(1), π(2))` determines `π`: the third colour is what is left. -/
lemma pair_determines {π σ : Equiv.Perm Colour} (h₀ : π 0 = σ 0) (h₁ : π 1 = σ 1) : π = σ := by
  have h₂ : π 2 = σ 2 := by
    have left (τ : Equiv.Perm Colour) : ∀ a, a ≠ τ 0 → a ≠ τ 1 → a = τ 2 := by
      intro a h h'
      obtain ⟨i, rfl⟩ := τ.surjective a
      fin_cases i <;> simp_all
    exact left σ _ (h₀ ▸ π.injective.ne (by decide)) (h₁ ▸ π.injective.ne (by decide))
  ext i
  fin_cases i <;> simp [h₀, h₁, h₂]

/-- The probability of a pair of values is the probability of the only `π` with these values. -/
lemma map_at {A : Type*} (p : PMF (Equiv.Perm Colour)) (f : Equiv.Perm Colour → A)
    (σ : Equiv.Perm Colour) (h : ∀ π, f π = f σ → π = σ) : p.map f (f σ) = p σ := by
  classical
  rw [PMF.map_apply, tsum_eq_single σ]
  · simp
  · intro π hπ
    rw [ite_eq_right fun e => hπ (h π e.symm)]

lemma move (p : PMF (Equiv.Perm Colour))
    (h : ∀ i j i' j' : Colour, i ≠ j → i' ≠ j' →
      p.map (fun π => (π i, π j)) = p.map fun π => (π i', π j')) (ρ σ : Equiv.Perm Colour) :
    p σ = p (σ * ρ⁻¹) := by
  calc p σ = p.map (fun π => (π 0, π 1)) (σ 0, σ 1) :=
        (map_at p (fun π => (π 0, π 1)) σ fun π e =>
          pair_determines (congrArg Prod.fst e) (congrArg Prod.snd e)).symm
    _ = p.map (fun π => (π (ρ 0), π (ρ 1))) (σ 0, σ 1) := by
        rw [h 0 1 (ρ 0) (ρ 1) (by decide) (ρ.injective.ne (by decide))]
    _ = p (σ * ρ⁻¹) := by
        have := map_at p (fun π => (π (ρ 0), π (ρ 1))) (σ * ρ⁻¹) fun π e => by
          refine eq_mul_inv_of_mul_eq (pair_determines ?_ ?_)
          · simpa using congrArg Prod.fst e
          · simpa using congrArg Prod.snd e
        simpa using this

theorem uniform_of_pairs (p : PMF (Equiv.Perm Colour))
    (h : ∀ i j i' j' : Colour, i ≠ j → i' ≠ j' →
      p.map (fun π => (π i, π j)) = p.map fun π => (π i', π j')) (σ : Equiv.Perm Colour) :
    p σ = 6⁻¹ := by
  have all (τ : Equiv.Perm Colour) : p τ = p σ := by
    have := move p h (τ⁻¹ * σ) σ
    rw [this]; congr 1; group
  have s := p.tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl fun τ _ => all τ, Finset.sum_const, Finset.card_univ,
    show Fintype.card (Equiv.Perm Colour) = 6 by decide, nsmul_eq_mul] at s
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact_mod_cast s)

/-- x.logic.interactive.turned-colours.solution. (a) Let the claim be false. Then the prover who turns
the colours is accepted in `t` rounds with probability at most `(1 - 1/m)^t`, whatever colours he
starts from; and so is every prover with any random choices. A true claim is accepted with certainty.
(b) Let `G` be connected and let each edge be named at least once, in rounds with any turns. Then the
colouring `write`, which is computed from the looks alone, is `κ` after the turn by `1 - κ(x₀)`.
(c) If `(π(i), π(j))` has the same distribution for all `i ≠ j`, then all six permutations have the
probability `1/6`. -/
theorem turned_colours (V : Type*) (G : SimpleGraph V) :
    (∀ [Fintype G.edgeSet] [Nonempty G.edgeSet] (t : ℕ),
      ((¬ ∃ κ, Proper G κ) →
        (∀ κ : List (Colour × G.edgeSet) → V → Colour,
          prob (draws (oneRound G (uniform Colour)) t) (turning κ).Accepted ≤
            ENNReal.ofReal ((1 - 1 / Fintype.card G.edgeSet) ^ t)) ∧
        ∀ (R : Type) (ρ : PMF R) (P : Prover G R),
          prob (draws (oneRound G ρ) t) P.Accepted ≤
            ENNReal.ofReal ((1 - 1 / Fintype.card G.edgeSet) ^ t)) ∧
      ∀ κ, Proper G κ →
        prob (draws (oneRound G (uniform Colour)) t) (turning fun _ => κ).Accepted = 1) ∧
    (∀ (hG : G.Connected) (x₀ : V) (κ : V → Colour) (l : List (Colour × V × V)),
      (∀ x y, G.Adj x y → ∃ c, (c, x, y) ∈ l ∨ (c, y, x) ∈ l) →
        ∀ x, write hG x₀ (looks κ l) x = turn (0 - κ x₀) (κ x)) ∧
    ∀ p : PMF (Equiv.Perm Colour),
      (∀ i j i' j' : Colour, i ≠ j → i' ≠ j' →
        p.map (fun π => (π i, π j)) = p.map fun π => (π i', π j')) → ∀ σ, p σ = 6⁻¹ :=
  ⟨fun t => ⟨fun h => ⟨fun _ => bound h _ _ t, fun _ ρ P => bound h ρ P t⟩, fun _ h => certain h t⟩,
    written, uniform_of_pairs⟩

end Arche.Lessons.Next.N13Convince.TurnedColours
