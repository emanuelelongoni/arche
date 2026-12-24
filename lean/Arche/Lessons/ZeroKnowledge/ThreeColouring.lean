import Arche.Lessons.ZeroKnowledge.Shared
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# The proof for three colours (logic.interactive.three-colouring) and the refuted shortcut

Completeness, soundness and perfect zero knowledge of the protocol with locked boxes, and the
witness against the version in which the permutation is chosen only once.

The boxes are modelled as in the prose: the contents of all boxes of a round are fixed before the
verifier chooses the edge, and he receives nothing but the contents of the two boxes that are
opened. Machine steps are not formalised.
-/

namespace Arche.Lessons.ZeroKnowledge.ThreeColouring

open scoped ENNReal
open Repetition Shared

/-- The three colours. -/
abbrev Colour := Fin 3

variable {V : Type*} {G : SimpleGraph V}

/-- Joined vertices have different colours. -/
def Proper (G : SimpleGraph V) (κ : V → Colour) : Prop := ∀ x y, G.Adj x y → κ x ≠ κ y

/-- The boxes of the ends of `e` contain two different colours. A box whose content is not a colour
is `none`. -/
def Different (box : V → Option Colour) (e : Sym2 V) : Prop :=
  ∀ x y, e = s(x, y) → ∃ i j, box x = some i ∧ box y = some j ∧ i ≠ j

/-! ### Step 1: true claims -/

/-- Part (a): the prover chooses `π` and the verifier an edge, uniformly and independently, and all
`t` rounds are accepted with certainty. -/
theorem part_a [Fintype G.edgeSet] [Nonempty G.edgeSet] {κ : V → Colour} (h : Proper G κ) (t : ℕ) :
    prob (draws (uniform (Equiv.Perm Colour × G.edgeSet)) t) (AllAccepted (fun _ _ => ())
      (fun _ c => Different (fun x => some (c.1 (κ x))) c.2) ()) = 1 := by
  rw [← one_pow t]
  refine fix_the_past_eq _ _ _ (fun _ => prob_eq_one.mpr ?_) _ t
  rintro ⟨π, e, he⟩ - x y rfl
  exact ⟨_, _, rfl, rfl, π.injective.ne (h x y he)⟩

/-! ### Step 2: false claims -/

/-- What has happened in a round: the contents of the boxes and the edge that was named. -/
abbrev Round (G : SimpleGraph V) := (V → Option Colour) × G.edgeSet

/-- An arbitrary prover. He fills the boxes when he knows the earlier rounds, but not the next edge.
He may refuse to open them. -/
structure Prover (G : SimpleGraph V) where
  boxes : List (Round G) → V → Option Colour
  opens : List (Round G) → G.edgeSet → Bool

def Prover.play (P : Prover G) (past : List (Round G)) (e : G.edgeSet) : List (Round G) :=
  past ++ [(P.boxes past, e)]

/-- The verifier accepts the round in which he names `e`. -/
def Good (P : Prover G) (past : List (Round G)) (e : G.edgeSet) : Prop :=
  P.opens past e = true ∧ Different (P.boxes past) e

/-- If every edge were accepted, the contents would be a colouring; vertices without an edge get any
colour. -/
lemma bad_edge (h : ¬ ∃ κ, Proper G κ) (P : Prover G) (past : List (Round G)) :
    ∃ e, ¬ Good P past e := by
  by_contra! k
  refine h ⟨fun x => (P.boxes past x).getD 0, fun x y hxy => ?_⟩
  obtain ⟨i, j, hi, hj, hij⟩ := (k ⟨s(x, y), hxy⟩).2 x y rfl
  simpa [hi, hj] using hij

lemma one_round [Fintype G.edgeSet] [Nonempty G.edgeSet] (h : ¬ ∃ κ, Proper G κ) (P : Prover G)
    (past : List (Round G)) : prob (uniform G.edgeSet) (Good P past) ≤
      ENNReal.ofReal (1 - 1 / Fintype.card G.edgeSet) := by
  classical
  obtain ⟨e, he⟩ := bad_edge h P past
  have pos : 0 < Fintype.card G.edgeSet := Fintype.card_pos
  have c : (Finset.univ.filter (Good P past)).card + 1 ≤ Fintype.card G.edgeSet := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card ((Finset.filter_ssubset).mpr ⟨e, Finset.mem_univ _, he⟩)
  have pos' : (0 : ℝ) < Fintype.card G.edgeSet := by exact_mod_cast pos
  rw [uniform_prob, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos pos', ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_mul_inv, one_sub_div pos'.ne']
  gcongr
  have : ((Finset.univ.filter (Good P past)).card : ℝ) + 1 ≤ Fintype.card G.edgeSet := by
    exact_mod_cast c
  linarith

/-- `(1 - 1/m)^t ≤ e^(-t/m) ≤ e^(-s)` for `t ≥ m s`. -/
lemma small {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {s : ℝ} (h : m * s ≤ t) :
    (1 - 1 / (m : ℝ)) ^ t ≤ Real.exp (-s) := by
  have pos : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact pos
  calc (1 - 1 / (m : ℝ)) ^ t ≤ Real.exp (-(1 / (m : ℝ))) ^ t := by
        gcongr; linarith [Real.add_one_le_exp (-(1 / (m : ℝ)))]
    _ = Real.exp (-(t / m)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    _ ≤ Real.exp (-s) := by
        gcongr
        rw [le_div_iff₀ (by linarith)]; linarith

/-- Part (b). -/
theorem part_b [Fintype G.edgeSet] [Nonempty G.edgeSet] (h : ¬ ∃ κ, Proper G κ) (P : Prover G)
    (t : ℕ) :
    prob (draws (uniform G.edgeSet) t) (AllAccepted P.play (Good P) []) ≤
        ENNReal.ofReal ((1 - 1 / Fintype.card G.edgeSet) ^ t) ∧
      ∀ s : ℝ, Fintype.card G.edgeSet * s ≤ t →
        prob (draws (uniform G.edgeSet) t) (AllAccepted P.play (Good P) []) ≤
          ENNReal.ofReal (Real.exp (-s)) := by
  have pos : 1 ≤ Fintype.card G.edgeSet := Fintype.card_pos
  have pos' : (1 : ℝ) ≤ Fintype.card G.edgeSet := by exact_mod_cast pos
  have h₁ := fix_the_past _ P.play _ (one_round h P) [] t
  rw [← ENNReal.ofReal_pow (by rw [sub_nonneg, div_le_one (by linarith)]; exact pos')] at h₁
  exact ⟨h₁, fun s hs => h₁.trans (ENNReal.ofReal_le_ofReal (small pos t hs))⟩

/-! ### Step 3: what is seen -/

/-- The six ordered pairs of different colours. -/
abbrev Six := {p : Colour × Colour // p.1 ≠ p.2}

instance : Nonempty Six := ⟨⟨(0, 1), by decide⟩⟩

/-- For `i ≠ j` and a uniform `π` the pair `(π i, π j)` is uniform among the six pairs. -/
lemma random_pair {i j : Colour} (h : i ≠ j) :
    (uniform (Equiv.Perm Colour)).map (fun π => (π i, π j)) = (uniform Six).map Subtype.val := by
  ext p
  rw [uniform_map, uniform_map]
  have h₁ : (Finset.univ.filter fun π : Equiv.Perm Colour => (π i, π j) = p).card =
      (Finset.univ.filter fun q : Six => q.1 = p).card := by
    revert i j p; decide
  rw [h₁, show Fintype.card (Equiv.Perm Colour) = Fintype.card Six by decide]

/-- A verifier `V*` who need not follow the rules. `R` contains his random choices, `Z` the words he
may know from the beginning. What he receives in a round is a pair of colours, or nothing. -/
structure Cheater (V R Z : Type*) where
  /-- the distribution of his random choices -/
  coins : SimpleGraph V → Z → PMF R
  /-- what he names after the pairs that he has received: two vertices, or something else -/
  ask : SimpleGraph V → Z → R → List (Option (Colour × Colour)) → Option (V × V)

open Classical in
/-- If an edge is named, its two boxes are opened. Otherwise no box is opened. -/
noncomputable def seen (G : SimpleGraph V) (content : V → Colour) :
    Option (V × V) → Option (Colour × Colour)
  | some e => if G.Adj e.1 e.2 then some (content e.1, content e.2) else none
  | none => none

/-- One round with the prover who knows `κ`. The question `q` was fixed before `π` is known. -/
noncomputable def realRound (G : SimpleGraph V) (κ : V → Colour) (q : Option (V × V)) :
    PMF (Option (Colour × Colour)) :=
  (uniform (Equiv.Perm Colour)).map fun π => seen G (fun x => π (κ x)) q

open Classical in
/-- One round of the simulator: for an edge a uniform pair of different colours, otherwise nothing
is opened. The number `1` counts the call of `V*`. -/
noncomputable def simulatedRound (G : SimpleGraph V) :
    Option (V × V) → PMF (ℕ × Option (Colour × Colour))
  | some e => if G.Adj e.1 e.2 then (uniform Six).map fun p => (1, some p.1) else PMF.pure (1, none)
  | none => PMF.pure (1, none)

lemma round_eq {κ : V → Colour} (h : Proper G κ) (q : Option (V × V)) :
    (simulatedRound G q).map Prod.snd = realRound G κ q := by
  have const : (PMF.pure (1, none)).map Prod.snd = (uniform (Equiv.Perm Colour)).map
      (Function.const _ (none : Option (Colour × Colour))) := by rw [PMF.map_const, PMF.pure_map]
  match q with
  | none => exact const
  | some e =>
    by_cases he : G.Adj e.1 e.2
    · simp only [simulatedRound, realRound, seen, he, ite_true]
      have := congrArg (PMF.map some) (random_pair (h _ _ he))
      rw [PMF.map_comp, PMF.map_comp] at this
      rw [PMF.map_comp]
      exact this.symm
    · simp only [simulatedRound, realRound, seen, he, ite_false]
      exact const

lemma round_calls (q : Option (V × V)) :
    expected (simulatedRound G q) (fun a => a.1) = 1 := by
  match q with
  | none => simp [simulatedRound, expected_pure]
  | some e =>
    by_cases he : G.Adj e.1 e.2
    · simp [simulatedRound, he, expected_map, expected_const]
    · simp [simulatedRound, he, expected_pure]

variable {R Z : Type*}

/-- The graph, the word `z`, the random choices, and all that `V*` receives. -/
abbrev View (V R Z : Type*) := SimpleGraph V × Z × R × List (Option (Colour × Colour))

/-- The view of `V*` in the conversation with the prover who knows `κ`. -/
noncomputable def view (W : Cheater V R Z) (G : SimpleGraph V) (κ : V → Colour) (z : Z) (t : ℕ) :
    PMF (View V R Z) :=
  (W.coins G z).bind fun r =>
    (rounds (fun past => realRound G κ (W.ask G z r past)) t).map fun h => (G, z, r, h)

/-- The simulator, who does not know a colouring. The first component is the number of calls of the
algorithm of `V*`. -/
noncomputable def simulator (W : Cheater V R Z) (G : SimpleGraph V) (z : Z) (t : ℕ) :
    PMF (ℕ × View V R Z) :=
  (W.coins G z).bind fun r =>
    (countedRounds (fun past => simulatedRound G (W.ask G z r past)) t).map
      fun s => (s.1, G, z, r, s.2)

/-- Part (c): the output of the simulator has the distribution of the view, with one call of `V*`
for each round. -/
theorem part_c (W : Cheater V R Z) {κ : V → Colour} (h : Proper G κ) (z : Z) (t : ℕ) :
    (simulator W G z t).map Prod.snd = view W G κ z t ∧
      expected (simulator W G z t) (fun s => s.1) = t := by
  constructor
  · rw [simulator, view, PMF.map_bind]
    congr 1; funext r
    rw [← countedRounds_snd fun past => round_eq h (W.ask G z r past), PMF.map_comp, PMF.map_comp]
    rfl
  · rw [simulator, expected_bind]
    simp only [expected_map, countedRounds_expected fun past => round_calls _]
    rw [expected_const, mul_one]

/-- logic.interactive.three-colouring.proof: the three parts. -/
theorem three_colouring (G : SimpleGraph V) [Fintype G.edgeSet] [Nonempty G.edgeSet] (t : ℕ) :
    (∀ κ, Proper G κ → prob (draws (uniform (Equiv.Perm Colour × G.edgeSet)) t)
      (AllAccepted (fun _ _ => ()) (fun _ c => Different (fun x => some (c.1 (κ x))) c.2) ()) = 1) ∧
    ((¬ ∃ κ, Proper G κ) → ∀ P : Prover G,
      prob (draws (uniform G.edgeSet) t) (AllAccepted P.play (Good P) []) ≤
          ENNReal.ofReal ((1 - 1 / Fintype.card G.edgeSet) ^ t) ∧
        ∀ s : ℝ, Fintype.card G.edgeSet * s ≤ t →
          prob (draws (uniform G.edgeSet) t) (AllAccepted P.play (Good P) []) ≤
            ENNReal.ofReal (Real.exp (-s))) ∧
    (∀ (R Z : Type) (W : Cheater V R Z) (κ : V → Colour) (z : Z), Proper G κ →
      (simulator W G z t).map Prod.snd = view W G κ z t ∧
        expected (simulator W G z t) (fun s => s.1) = t) :=
  ⟨fun _ h => part_a h t, fun h P => part_b h P t, fun _ _ W _ z h => part_c W h z t⟩

/-! ### The refuted claim: one permutation for all rounds -/

/-- What is seen at the edges `es` if the same `π` is used in all rounds. -/
noncomputable def sameView (κ : V → Colour) (es : List (V × V)) : PMF (List (Colour × Colour)) :=
  (uniform (Equiv.Perm Colour)).map fun π => es.map fun e => (π (κ e.1), π (κ e.2))

/-- `t` independent uniform pairs of different colours. -/
noncomputable def independentPairs (t : ℕ) : PMF (List (Colour × Colour)) :=
  (draws (uniform Six) t).map (List.map Subtype.val)

/-- The refuted claim logic.interactive.false-same-colours, for a verifier who names given edges. -/
def Claim : Prop := ∀ (V : Type) (G : SimpleGraph V) (κ : V → Colour), Proper G κ →
  ∀ es : List (V × V), (∀ e ∈ es, G.Adj e.1 e.2) → sameView κ es = independentPairs es.length

/-- The path with the vertices `x = 0`, `y = 1`, `z = 2` and the edges `xy` and `yz`. -/
def path : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}

/-- The two colours that are seen at `y` agree. -/
def SameAtY (l : List (Colour × Colour)) : Prop := ∃ p q, l = [p, q] ∧ p.2 = q.1

lemma same_always (κ : Fin 3 → Colour) : prob (sameView κ [(0, 1), (1, 2)]) SameAtY = 1 := by
  rw [sameView, prob_map, prob_eq_one]
  exact fun π _ => ⟨_, _, rfl, rfl⟩

/-- An entry of a uniform pair is each colour with probability `1/3`. -/
lemma entry_uniform (i : Colour) : prob (uniform Six) (fun q => i = q.1.1) = 3⁻¹ := by
  rw [uniform_prob, show (Finset.univ.filter fun q : Six => i = q.1.1).card = 2 by
    revert i; decide, show Fintype.card Six = 2 * 3 by decide]
  rw [Nat.cast_mul, ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rfl

lemma same_third : prob (independentPairs 2) SameAtY = 3⁻¹ := by
  have two : draws (uniform Six) 2 =
      (uniform Six).bind fun p => (uniform Six).map fun q => [p, q] := by
    simp [draws, PMF.pure_bind, PMF.bind_map, Function.comp_def]
  have e (p q : Six) : SameAtY ([p, q].map Subtype.val) ↔ p.1.2 = q.1.1 := by
    constructor
    · rintro ⟨_, _, h, h'⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      rwa [h.1, h.2]
    · exact fun h => ⟨_, _, rfl, h⟩
  rw [independentPairs, prob_map, two, prob_bind]
  simp only [prob_map, e, entry_uniform]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The colours at the two ends are equal in the view exactly if they are equal in `κ`. -/
lemma ends_seen (κ : Fin 3 → Colour) (π : Equiv.Perm Colour) :
    π (κ 0) = π (κ 2) ↔ κ 0 = κ 2 := π.injective.eq_iff

/-- There are at most as many edges as vertices whose pairs show the colouring `π ∘ κ`, whatever `κ`
and `π` are; and `π ∘ κ` is as good as `κ`. -/
def Reveals (V : Type*) [Fintype V] (G : SimpleGraph V) : Prop :=
    ∃ es : List (V × V), es.length ≤ Fintype.card V ∧ (∀ e ∈ es, G.Adj e.1 e.2) ∧
      ∃ find : List (Colour × Colour) → V → Colour, ∀ (κ : V → Colour) (π : Equiv.Perm Colour),
        find (es.map fun e => (π (κ e.1), π (κ e.2))) = (fun x => π (κ x)) ∧
          (Proper G κ → Proper G fun x => π (κ x))

/-- If every vertex belongs to an edge, a verifier can see the whole colouring `π ∘ κ`. -/
theorem damage [Fintype V] (hG : ∀ x, ∃ y, G.Adj x y) : Reveals V G := by
  choose f hf using hG
  let e := Fintype.equivFin V
  refine ⟨List.ofFn fun i => (e.symm i, f (e.symm i)), by simp, ?_,
    fun l x => (l.getD (e x) (0, 0)).1, fun κ π => ⟨?_, fun h x y hxy => π.injective.ne (h x y hxy)⟩⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hf _
  · funext x
    simp [List.getD_eq_getElem?_getD, List.map_ofFn]

/-- What is true: with a new permutation in each round the pairs at given edges are independent and
uniform. `e i` is the edge named in round `i`. -/
theorem what_is_true {κ : V → Colour} (h : Proper G κ) (e : ℕ → V × V)
    (he : ∀ i, G.Adj (e i).1 (e i).2) (t : ℕ) :
    rounds (fun past : List (Colour × Colour) => (uniform (Equiv.Perm Colour)).map fun π =>
      (π (κ (e past.length).1), π (κ (e past.length).2))) t = independentPairs t := by
  simp only [random_pair (h _ _ (he _))]
  unfold independentPairs
  induction t with
  | zero => simp [rounds, draws, PMF.pure_map]
  | succ t ih =>
    rw [rounds, ih, draws, PMF.map_bind, PMF.bind_map]
    congr 1; funext past
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1; funext p; simp

/-- logic.interactive.false-same-colours.witness: the claim is false. On the path the colours seen
at `y` agree with probability `1` for one permutation, and with probability `1/3` for independent
uniform pairs. This holds although the pair of each single round is uniform. The verifier also sees
whether `x` and `z` have the same colour, and in a graph without isolated vertices the whole
colouring. -/
theorem same_colours_false : ¬ Claim ∧
    (∀ κ, Proper path κ → prob (sameView κ [(0, 1), (1, 2)]) SameAtY = 1 ∧
      ∀ e : Fin 3 × Fin 3, path.Adj e.1 e.2 → sameView κ [e] = independentPairs 1) ∧
    prob (independentPairs 2) SameAtY = 3⁻¹ ∧
    (∀ (κ : Fin 3 → Colour) (π : Equiv.Perm Colour), π (κ 0) = π (κ 2) ↔ κ 0 = κ 2) ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ x, ∃ y, G.Adj x y) → Reveals V G := by
  refine ⟨fun h => ?_, fun κ hκ => ⟨same_always κ, fun e he => ?_⟩, same_third, ends_seen,
    fun _ _ _ hG => damage hG⟩
  · have proper : Proper path id := fun x y hxy => hxy.ne
    have := h _ path id proper [(0, 1), (1, 2)] (by simp [path])
    have h₁ := same_always id
    rw [this, List.length_cons, List.length_cons, List.length_nil, same_third] at h₁
    simp at h₁
  · have := congrArg (PMF.map fun p => [p]) (random_pair (hκ _ _ he))
    simpa [sameView, independentPairs, draws, PMF.map_comp, Function.comp_def, PMF.pure_bind]
      using this

end Arche.Lessons.ZeroKnowledge.ThreeColouring
