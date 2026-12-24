import Arche.Lessons.ZeroKnowledge.ColouringSimulator

/-!
# Three colours: perfect zero knowledge with machines

Part (c) of logic.interactive.three-colouring in the sense of `PerfectZK.lean`, and the theorem that
collects all parts. The number of rounds is `T(|x|)` for any polynomial `T`, for instance a constant.
-/

namespace Arche.Lessons.ZeroKnowledge.ColouringZK

open scoped ENNReal
open Function Polynomial Arche.Lessons.Complexity Arche.Lessons.Complexity.GraphsCode
open Arche.Lessons.SumCheck.IP (Word Action)
open TauCeti.BitString (pair)
open Repetition Shared PerfectZK ColouringSimulator
open ThreeColouring (Colour Proper Six random_pair)

variable {N : ℕ} {G : SimpleGraph (Fin N)} (V : Cheater) (T : Polynomial ℕ)

/-! ### What is seen when boxes are opened -/

/-- The six numbers and the six pairs. -/
def number : Fin 6 → Six :=
  ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 0), by decide⟩, ⟨(1, 2), by decide⟩,
    ⟨(2, 0), by decide⟩, ⟨(2, 1), by decide⟩]

/-- For an edge the simulated answer has the distribution of the answer of the prover. -/
lemma sixth_eq {κ : Fin N → Colour} (hκ : Proper G κ) {w : Word}
    (h : ∃ e : Fin N × Fin N, w = edgeWord e ∧ G.Adj e.1 e.2) :
    (pick 6).map sixth =
      (uniform (Equiv.Perm Colour)).map fun π => opened G (fun i => π (κ i)) w := by
  have e₁ : (uniform (Equiv.Perm Colour)).map (fun π => opened G (fun i => π (κ i)) w) =
      ((uniform Six).map Subtype.val).map show2 := by
    rw [← random_pair (hκ _ _ h.choose_spec.2), PMF.map_comp]
    congr 1; funext π
    simp only [opened, h, dite_true]; rfl
  have bij : Bijective number := by decide
  rw [e₁, ← uniform_equiv (Equiv.ofBijective number bij), PMF.map_comp, PMF.map_comp, pick,
    PMF.map_comp]
  congr 1; funext i
  exact (by decide : ∀ i : Fin 6, sixth (i.val + 1) = show2 (number i).1) i

/-! ### The proof -/

section proof
variable {V T}

lemma odd_eq (rs : List Word) : rs.foldl (fun b _ => !b) false = decide (rs.length % 2 = 1) := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs a ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    rw [← decide_not, decide_eq_decide]; omega

lemma waiting_iff {x z : Word} {cs : List ℕ} {rs : List Word} :
    waiting T (x, z, cs, rs) = true ↔ rs.length < 2 * T.eval x.length ∧ rs.length % 2 = 1 := by
  simp [waiting, isOpen, odd_eq]

/-- The distribution of the view if the conversation has reached `v`. If the boxes are closed on the
table, `π` is uniform. -/
noncomputable def law (V : Cheater) (T : Polynomial ℕ) (B : ℕ) (G : SimpleGraph (Fin N))
    (κ : Fin N → Colour) (v : View) : PMF View :=
  let k := T.eval v.1.length - v.2.2.2.length / 2
  if waiting T v then (uniform (Equiv.Perm Colour)).bind fun π =>
    talk V.act (reply G κ) v.1 v.2.1 B (k, some π) v.2.2.1 v.2.2.2
  else talk V.act (reply G κ) v.1 v.2.1 B (k, none) v.2.2.1 v.2.2.2

/-- What holds in all states: the rest of the conversation is bounded, and all entries are short. -/
def Inv (V : Cheater) (B : ℕ) (x z : Word) (v : View) : Prop :=
  v.1 = x ∧ v.2.1 = z ∧ v.2.2.1.length + v.2.2.2.length ≤ B ∧
    Within V.act B x z (B - (v.2.2.1.length + v.2.2.2.length)) v.2.2.1 v.2.2.2 ∧
    (∀ c ∈ v.2.2.1, c.size ≤ B) ∧ ∀ a ∈ v.2.2.2, a.length ≤ 4

lemma sixth_length (r : ℕ) : (sixth r).length = 4 := by
  unfold sixth; split_ifs <;> rfl

lemma inv_next {B : ℕ} {x z : Word} {v : View} (h : Inv V B x z v) (hs : stop V v = none) :
    1 ≤ bound V T v ∧ ∀ r, 1 ≤ r → r ≤ bound V T v → Inv V B x z (next V T (v, r)) ∧
      (next V T (v, r)).2.2.1.length + (next V T (v, r)).2.2.2.length =
        v.2.2.1.length + v.2.2.2.length + 1 := by
  obtain ⟨x, z, cs, rs⟩ := v
  obtain ⟨rfl, rfl, hl, hw, hc, hr⟩ := h
  simp only at hl hw hc hr
  have pos : cs.length + rs.length ≠ B := fun e => by rw [e, Nat.sub_self] at hw; exact hw
  obtain ⟨n, hn⟩ : ∃ n, B - (cs.length + rs.length) = n + 1 := ⟨B - (cs.length + rs.length) - 1, by omega⟩
  rw [hn] at hw
  cases ha : V.act (x, z, cs, rs) with
  | stop b => simp [stop, ha, Action.triple] at hs
  | choose M =>
    obtain ⟨h₁, h₂, h₃⟩ := (within_choose ha).mp hw
    have hb : bound V T (x, z, cs, rs) = M := by simp [bound, ha, Action.triple]
    rw [hb]
    refine ⟨h₁, fun r h₄ h₅ => ?_⟩
    have e : next V T ((x, z, cs, rs), r) = (x, z, cs ++ [r], rs) := by
      simp [next, ha, Action.triple]
    rw [e]
    refine ⟨⟨rfl, rfl, by simp; omega, ?_, ?_, hr⟩, by simp; omega⟩
    · have := h₃ r h₄ h₅
      rwa [show n = B - ((cs ++ [r]).length + rs.length) by simp; omega] at this
    · intro c hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hc c hm
      · rw [List.mem_singleton.mp hm]; exact (Nat.size_le_size h₅).trans h₂
  | send w =>
    obtain ⟨-, h₃⟩ := (within_send ha).mp hw
    refine ⟨by simp only [bound, ha, Action.triple]; split_ifs <;> simp_all, fun r _ _ => ?_⟩
    have e : next V T ((x, z, cs, rs), r) =
        (x, z, cs, rs ++ [if opens T (x, z, cs, rs) w then sixth r else []]) := by
      simp [next, ha, Action.triple]
    rw [e]
    refine ⟨⟨rfl, rfl, by simp; omega, ?_, hc, ?_⟩, by simp; omega⟩
    · have := h₃ (if opens T (x, z, cs, rs) w then sixth r else [])
      rwa [show n = B - (cs.length +
        (rs ++ [if opens T (x, z, cs, rs) w then sixth r else []]).length) by simp; omega] at this
    · intro a hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hr a hm
      · rw [List.mem_singleton.mp hm]; split_ifs
        · rw [sixth_length]
        · simp

/-- The equation of one action. -/
lemma law_next {B : ℕ} {z : Word} {κ : Fin N → Colour} (hκ : Proper G κ) {v : View}
    (h : Inv V B (graphWord G) z v) (hs : stop V v = none) :
    law V T B G κ v = (pick (bound V T v)).bind fun r => law V T B G κ (next V T (v, r)) := by
  have inv := (inv_next (T := T) h hs).2
  have one := (inv_next (T := T) h hs).1
  obtain ⟨x, z, cs, rs⟩ := v
  obtain ⟨rfl, rfl, hl, hw, -, -⟩ := h
  simp only at hl hw
  have pos : cs.length + rs.length ≠ B := fun e => by rw [e, Nat.sub_self] at hw; exact hw
  obtain ⟨B', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ B)
  -- One action less is enough after one action.
  have fuel (r : ℕ) (h₁ : 1 ≤ r) (h₂ : r ≤ bound V T (graphWord G, z, cs, rs)) (m : Memory) : ∀ cs' rs', next V T ((graphWord G, z, cs, rs), r) = (graphWord G, z, cs', rs') →
      talk V.act (reply G κ) (graphWord G) z B' m cs' rs' =
        talk V.act (reply G κ) (graphWord G) z (B' + 1) m cs' rs' := by
    intro cs' rs' e
    obtain ⟨⟨-, -, h₃, h₄, -⟩, h₅⟩ := inv r h₁ h₂
    rw [e] at h₃ h₄ h₅
    simp only at h₃ h₄ h₅
    rw [talk_fuel h₄ (by omega : _ ≤ B'), talk_fuel h₄ (by omega : _ ≤ B' + 1)]
  cases ha : V.act (graphWord G, z, cs, rs) with
  | stop b => simp [stop, ha, Action.triple] at hs
  | choose M =>
    have hb : bound V T (graphWord G, z, cs, rs) = M := by simp [bound, ha, Action.triple]
    have e (r : ℕ) : next V T ((graphWord G, z, cs, rs), r) = (graphWord G, z, cs ++ [r], rs) := by
      simp [next, ha, Action.triple]
    have hwait (r : ℕ) : waiting T (graphWord G, z, cs ++ [r], rs) =
      waiting T (graphWord G, z, cs, rs) := rfl
    rw [hb] at one fuel ⊢
    simp only [e, law, hwait]
    split_ifs
    · simp only [talk_choose ha]
      rw [PMF.bind_comm]
      refine bind_congr _ fun r hr => ?_
      obtain ⟨h₁, h₂⟩ := pick_support one hr
      congr 1; funext π
      exact fuel r h₁ h₂ _ _ _ (e r)
    · rw [talk_choose ha]
      refine bind_congr _ fun r hr => ?_
      obtain ⟨h₁, h₂⟩ := pick_support one hr
      exact fuel r h₁ h₂ _ _ _ (e r)
  | send w =>
    have e (r : ℕ) : next V T ((graphWord G, z, cs, rs), r) = (graphWord G, z, cs,
        rs ++ [if opens T (graphWord G, z, cs, rs) w then sixth r else []]) := by
      simp [next, ha, Action.triple]
    have hb : bound V T (graphWord G, z, cs, rs) =
        if opens T (graphWord G, z, cs, rs) w then 6 else 1 := by
      simp [bound, ha, Action.triple]
    by_cases hwait : waiting T (graphWord G, z, cs, rs) = true
    · -- The boxes are opened.
      obtain ⟨h₁, h₂⟩ := waiting_iff.mp hwait
      obtain ⟨k, hk⟩ : ∃ k, T.eval (graphWord G).length - rs.length / 2 = k + 1 :=
        ⟨T.eval (graphWord G).length - rs.length / 2 - 1, by omega⟩
      have after (a : Word) : waiting T (graphWord G, z, cs, rs ++ [a]) = false := by
        rw [Bool.eq_false_iff, Ne, waiting_iff]
        simp only [List.length_append, List.length_singleton]; omega
      have hk' (a : Word) : T.eval (graphWord G).length - (rs ++ [a]).length / 2 = k := by
        simp only [List.length_append, List.length_singleton]; omega
      have left : law V T (B' + 1) G κ (graphWord G, z, cs, rs) =
          ((uniform (Equiv.Perm Colour)).map fun π => opened G (fun i => π (κ i)) w).bind fun a =>
            talk V.act (reply G κ) (graphWord G) z B' (k, none) cs
              (rs ++ [a]) := by
        simp only [law, hwait, ite_true, hk, talk_send ha, reply, PMF.pure_bind, PMF.bind_map]
        rfl
      have right (r : ℕ) (h₃ : 1 ≤ r) (h₄ : r ≤ bound V T (graphWord G, z, cs, rs)) :
          law V T (B' + 1) G κ (next V T ((graphWord G, z, cs, rs), r)) =
            talk V.act (reply G κ) (graphWord G) z B' (k, none) cs
              (rs ++ [if opens T (graphWord G, z, cs, rs) w then sixth r else []]) := by
        rw [fuel r h₃ h₄ _ _ _ (e r), e r]
        simp only [law, after, hk']
        rfl
      rw [left, bind_congr _ fun r hr => right r (pick_support one hr).1 (pick_support one hr).2, hb]
      by_cases hn : names (graphWord G) w = true
      · have ho : opens T (graphWord G, z, cs, rs) w = true := by simp [opens, hwait, hn]
        simp only [ho, ite_true]
        rw [← sixth_eq hκ ((names_iff w).mp hn), PMF.bind_map]; rfl
      · have ho : opens T (graphWord G, z, cs, rs) w = false := by simp [opens, hn]
        have closed (c : Fin N → Colour) : opened G c w = [] := by
          rw [opened, dite_eq_right (mt (names_iff w).mpr hn)]
        simp only [ho, closed, PMF.bind_map, comp_def, PMF.bind_const]
        simp [pick_one]
    · -- New boxes are handed over, or the rounds are over.
      have hwait' : waiting T (graphWord G, z, cs, rs) = false := by simpa using hwait
      have ho : opens T (graphWord G, z, cs, rs) w = false := by simp [opens, hwait']
      have e' : next V T ((graphWord G, z, cs, rs), 1) = (graphWord G, z, cs, rs ++ [[]]) := by
        rw [e, ho]; rfl
      have fuel' := fuel 1 le_rfl one
      rw [hb, ho]
      simp only [Bool.false_eq_true, ite_false]
      rw [pick_one, PMF.pure_bind, e']
      rw [waiting_iff, not_and] at hwait
      have len : (rs ++ [([] : Word)]).length = rs.length + 1 := by simp
      by_cases h₁ : rs.length < 2 * T.eval (graphWord G).length
      · have h₂ := hwait h₁
        obtain ⟨k, hk⟩ : ∃ k, T.eval (graphWord G).length - rs.length / 2 = k + 1 :=
          ⟨T.eval (graphWord G).length - rs.length / 2 - 1, by omega⟩
        have hk' : T.eval (graphWord G).length - (rs ++ [([] : Word)]).length / 2 = k + 1 := by
          rw [len]; omega
        have after : waiting T (graphWord G, z, cs, rs ++ [[]]) = true := by
          rw [waiting_iff, len]; omega
        simp only [law, hwait', after, ite_true, Bool.false_eq_true, ite_false, hk, hk',
          talk_send ha]
        simp only [← fuel' _ _ _ e']
        simp only [reply, PMF.bind_map]
        rfl
      · have hk : T.eval (graphWord G).length - rs.length / 2 = 0 := by omega
        have hk' : T.eval (graphWord G).length - (rs ++ [([] : Word)]).length / 2 = 0 := by
          rw [len]; omega
        have after : waiting T (graphWord G, z, cs, rs ++ [[]]) = false := by
          rw [Bool.eq_false_iff, Ne, waiting_iff, len]; omega
        simp only [law, hwait', after, Bool.false_eq_true, ite_false, hk, hk', talk_send ha]
        simp only [← fuel' _ _ _ e']
        simp only [reply, PMF.pure_bind]

end proof

lemma inv_start (V : Cheater) (x z : Word) :
    Inv V (V.q.eval (x.length + z.length)) x z (x, z, [], []) :=
  ⟨rfl, rfl, by simp, by simpa using V.ends x z, by simp, by simp⟩

/-- The output of the simulator has the distribution of the view, and there are at most
`q(|x| + |z|) + 1` actions on average. -/
theorem analysis (V : Cheater) (T : Polynomial ℕ) {κ : Fin N → Colour} (hκ : Proper G κ) (z : Word) :
    (∀ v, (simulator V T).output (graphWord G, z, [], []) v =
      V.view (honest (T.eval (graphWord G).length) G κ) (graphWord G) z v) ∧
    (simulator V T).expectedActions (graphWord G, z, [], []) ≤
      1 + ((V.q.eval ((graphWord G).length + z.length) : ℕ) : ℝ≥0∞) := by
  have start := inv_start V (graphWord G) z
  have e : V.view (honest (T.eval (graphWord G).length) G κ) (graphWord G) z =
      law V T (V.q.eval ((graphWord G).length + z.length)) G κ (graphWord G, z, [], []) := by
    have : waiting T (graphWord G, z, [], []) = false := by
      rw [Bool.eq_false_iff, Ne, waiting_iff]; simp
    simp only [law, this]; rfl
  rw [e]
  generalize V.q.eval ((graphWord G).length + z.length) = B at *
  have main := Procedure.correct (S := simulator V T)
    (Inv V B (graphWord G) z) (law V T B G κ)
    (fun v => ((B - (v.2.2.1.length + v.2.2.2.length) : ℕ) : ℝ≥0∞))
    (fun v h hs r hr => by
      obtain ⟨h₁, h₂⟩ := inv_next (T := T) h hs
      obtain ⟨h₃, h₄⟩ := pick_support h₁ hr
      exact (h₂ r h₃ h₄).1)
    (fun v v' h hs => by
      change stop V v = some v' at hs
      obtain ⟨x, z, cs, rs⟩ := v
      cases ha : V.act (x, z, cs, rs) with
      | stop b =>
        have : v' = (x, z, cs, rs) := by
          simpa [stop, ha, Action.triple, eq_comm] using hs
        rw [this]
        simp only [law, talk_stop ha, PMF.bind_const, ite_self]
      | choose M => simp [stop, ha, Action.triple] at hs
      | send w => simp [stop, ha, Action.triple] at hs)
    (fun v h hs => law_next hκ h hs)
    (fun v h hs => by
      obtain ⟨h₁, h₂⟩ := inv_next (T := T) h hs
      have pos : v.2.2.1.length + v.2.2.2.length + 1 ≤ B := by
        have := (h₂ 1 le_rfl h₁).1.2.2.1
        rw [(h₂ 1 le_rfl h₁).2] at this
        exact this
      refine (add_le_add le_rfl (expected_mono _ (g := fun _ =>
        ((B - (v.2.2.1.length + v.2.2.2.length + 1) : ℕ) : ℝ≥0∞)) fun r hr => ?_)).trans ?_
      · obtain ⟨h₃, h₄⟩ := pick_support h₁ hr
        exact le_of_eq (by
          change (((B - ((next V T (v, r)).2.2.1.length + (next V T (v, r)).2.2.2.length) : ℕ)) :
            ℝ≥0∞) = _
          rw [(h₂ r h₃ h₄).2])
      · rw [expected_const]
        exact_mod_cast (by omega : 1 + (B - (v.2.2.1.length + v.2.2.2.length + 1)) ≤
          B - (v.2.2.1.length + v.2.2.2.length)))
    (s := (graphWord G, z, [], [])) start (by simp)
  simpa using main

/-- The proof for three colours has perfect zero knowledge, for `T(|x|)` rounds. -/
theorem perfect (T : Polynomial ℕ) : PerfectZK threeCol (Honest T) := by
  intro V
  refine ⟨simulator V T, 1 + X + V.q * (2 * V.q + 2) + V.q * 10 + V.q, fun x hx z => ⟨?_, ?_, ?_⟩⟩
  · rintro P ⟨N, G, κ, rfl, hκ, rfl⟩ v
    exact (analysis V T hκ z).1 v
  · intro v hv
    have h : Inv V _ x z v := hv.inv (inv_start V x z) fun t ht hs r h₁ h₂ =>
      ((inv_next (T := T) ht hs).2 r h₁ h₂).1
    refine ⟨?_, fun hs => (inv_next (T := T) h hs).1⟩
    obtain ⟨x, z', cs, rs⟩ := v
    obtain ⟨rfl, rfl, h₁, -, h₂, h₃⟩ := h
    refine (sz_view h₁ h₂ h₃).trans ?_
    simp only [eval_add, eval_mul, eval_one, eval_X, eval_ofNat]
    omega
  · obtain ⟨N, G, rfl, κ, hκ⟩ := hx
    refine (analysis V T hκ z).2.trans ?_
    simp only [eval_add, eval_mul, eval_one, eval_X, eval_ofNat]
    norm_cast
    omega

/-- A word is in the problem exactly if there is a prover for it who follows the rules. -/
lemma honest_iff (T : Polynomial ℕ) (x : Word) : x ∈ threeCol ↔ (Honest T x).Nonempty :=
  ⟨fun ⟨N, G, e, κ, h⟩ => ⟨_, N, G, κ, e, h, rfl⟩, fun ⟨_, N, G, κ, e, h, _⟩ => ⟨N, G, e, κ, h⟩⟩

/-- logic.interactive.three-colouring.proof: all parts. (a) The verifier accepts with certainty. (b) If
there is no colouring, every prover is accepted in `t` rounds with probability at most `(1 - 1/m)^t`,
and at most `e^(-s)` for `t ≥ m s`. (c) The proof with `T(|x|)` rounds has perfect zero knowledge, for
each polynomial `T`. -/
theorem three_colouring :
    (∀ (V : Type) (G : SimpleGraph V) [Fintype G.edgeSet] [Nonempty G.edgeSet] (t : ℕ),
      (∀ κ, Proper G κ → prob (draws (uniform (Equiv.Perm Colour × G.edgeSet)) t)
        (AllAccepted (fun _ _ => ())
          (fun _ c => ThreeColouring.Different (fun x => some (c.1 (κ x))) c.2) ()) = 1) ∧
      ((¬ ∃ κ, Proper G κ) → ∀ P : ThreeColouring.Prover G,
        prob (draws (uniform G.edgeSet) t) (AllAccepted P.play (ThreeColouring.Good P) []) ≤
            ENNReal.ofReal ((1 - 1 / Fintype.card G.edgeSet) ^ t) ∧
          ∀ s : ℝ, Fintype.card G.edgeSet * s ≤ t →
            prob (draws (uniform G.edgeSet) t) (AllAccepted P.play (ThreeColouring.Good P) []) ≤
              ENNReal.ofReal (Real.exp (-s)))) ∧
    ∀ T : Polynomial ℕ, (∀ x, x ∈ threeCol ↔ (Honest T x).Nonempty) ∧
      PerfectZK threeCol (Honest T) :=
  ⟨fun _ _ _ _ t => ⟨fun _ h => ThreeColouring.part_a h t, fun h P => ThreeColouring.part_b h P t⟩,
    fun T => ⟨honest_iff T, perfect T⟩⟩

end Arche.Lessons.ZeroKnowledge.ColouringZK
