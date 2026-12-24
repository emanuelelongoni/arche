import Arche.Lessons.ZeroKnowledge.IsomorphismStates

/-!
# Isomorphic graphs: perfect zero knowledge with machines

Part (c) of logic.interactive.graph-isomorphism in the sense of `PerfectZK.lean`, and the theorem that
collects all parts. The number of rounds is `T(|x|)` for any polynomial `T`, for instance a constant.
-/

namespace Arche.Lessons.ZeroKnowledge.IsomorphismZK

open scoped ENNReal
open Function Polynomial Arche.Lessons.Complexity Arche.Lessons.Complexity.GraphsCode
open Arche.Lessons.SumCheck.IP (Word Action)
open TauCeti.BitString (pair)
open Repetition (prob draws AllAccepted)
open Shared PerfectZK BlindStates IsomorphismLaw IsomorphismSimulator
open IsomorphismStates
open BlindVerifier (entryAt vertices)
open GraphIsomorphism (answer)

variable {N : ℕ}

section proof
variable {V : Cheater} {T : Polynomial ℕ} {G₀ G₁ : Graph N} {φ : Perm N} {z : Word} {B : ℕ}

/-! ### The steps -/

lemma K_pos : 1 ≤ K N B := by unfold K; omega

/-- A new attempt: on average, it costs less than one action of `V*` is allowed to cost. -/
lemma begin_attempt (h : shuffle φ G₀ = G₁) {k n cs rs w} (hs : Small V G₀ G₁ z B (n + 1) cs rs)
    (hk : Rounds T G₀ G₁ (k + 1) rs) (ha : V.act (word G₀ G₁, z, cs, rs) = .send w) :
    ∃ (g' : ℕ → PMF View) (f' : ℕ → ℝ≥0∞),
      (∀ r, 1 ≤ r → r ≤ 2 → Runs V T G₀ G₁ φ z B
        (settle (word G₀ G₁, z, cs, rs) r (names (List.finRange N)) []) (g' r) (f' r)) ∧
      real V G₀ G₁ φ z (n + 1) (k + 1, none) cs rs = (pick 2).bind g' ∧
      1 + expected (pick 2) f' ≤ (((n + 1) * K N B : ℕ) : ℝ≥0∞) := by
  refine ⟨_, _, fun r h₁ h₂ => settled (b := r) (o := []) ⟨hs, hk, by omega, w, ha⟩ ha
    (List.length_finRange (n := N)) (List.nodup_finRange N) (by simp), ?_, ?_⟩
  · have law : real V G₀ G₁ φ z (n + 1) (k + 1, none) cs rs = (uniform (Perm N)).bind fun σ =>
        follow V.act (word G₀ G₁) z (fun q => cont V G₀ G₁ φ z k
          (listWord (names (ord (answer φ σ q))))) (halt G₀ G₁ z) n cs
            (rs ++ [graphWord (shuffle σ G₀)]) := by
      simp only [← talk_follow]
      rw [real, talk_send ha]
      simp only [reply, PMF.bind_map]; rfl
    ext v
    have := one_round (act := V.act) (x := word G₀ G₁) (z := z) h (cont V G₀ G₁ φ z k)
      (halt G₀ G₁ z) (real V G₀ G₁ φ z (n + 1) (k + 1, none) cs rs) n cs rs v
    rw [← law] at this
    rw [pick_two]
    simp only [List.nil_append, result]
    rw [this, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  · have half : expected (pick 2) (fun b => (orders N (List.finRange N)).bind
        (fun o' => fails V G₀ G₁ z n cs rs b ([] ++ o')) true) = 2⁻¹ := by
      rw [← bind_expected, pick_two]
      have := one_round (act := V.act) (x := word G₀ G₁) (z := z) h
        (fun _ _ _ _ => PMF.pure false) (fun _ _ => PMF.pure false) (PMF.pure true) n cs rs true
      simp only [List.nil_append, fails]
      rw [this]
      simp [follow_const]
    rw [expected_add, expected_const, expected_mul, half]
    have hn : n ≤ B := by have := hs.length; omega
    have e : (2⁻¹ : ℝ≥0∞) * (K N B : ℕ) = ((N + B + 1 : ℕ) : ℝ≥0∞) := by
      rw [K, Nat.cast_mul, ← mul_assoc, Nat.cast_two, ENNReal.inv_mul_cancel (by simp) (by simp),
        one_mul]
    rw [e]
    have : 1 + (N + (n + n * K N B) + (N + B + 1)) ≤ (n + 1) * K N B := by
      rw [add_mul, one_mul]; unfold K; omega
    exact_mod_cast this

/-- If the next state does not depend on a choice. -/
lemma sure {S : ℕ → State} {M : ℕ} {g g₁ : PMF View} {f f₁ : ℝ≥0∞} {R : State → PMF View → ℝ≥0∞ → Prop}
    (h : ∀ r, R (S r) g₁ f₁) (hg : g = g₁) (hf : 1 + f₁ ≤ f) :
    ∃ (g' : ℕ → PMF View) (f' : ℕ → ℝ≥0∞), (∀ r, 1 ≤ r → r ≤ M → R (S r) (g' r) (f' r)) ∧
      g = (pick M).bind g' ∧ 1 + expected (pick M) f' ≤ f :=
  ⟨fun _ => g₁, fun _ => f₁, fun r _ _ => h r, by rw [PMF.bind_const, hg],
    by rwa [expected_const]⟩

lemma isOpen_iff {k cs rs} (hk : Rounds T G₀ G₁ k rs) :
    isOpen T (word G₀ G₁, z, cs, rs) = decide (k ≠ 0) := by
  rw [isOpen, decide_eq_decide]
  simp only [Rounds] at hk ⊢
  omega

/-- The equation of one action, and the bound. -/
lemma step (h : shuffle φ G₀ = G₁) {s g f} (hs : Runs V T G₀ G₁ φ z B s g f)
    (hstop : stop V s = none) : 1 ≤ bound V T s ∧
    ∃ (g' : ℕ → PMF View) (f' : ℕ → ℝ≥0∞),
      (∀ r, 1 ≤ r → r ≤ bound V T s → Runs V T G₀ G₁ φ z B (next V T (s, r)) (g' r) (f' r)) ∧
      g = (pick (bound V T s)).bind g' ∧ 1 + expected (pick (bound V T s)) f' ≤ f := by
  cases hs with
  | done hs ha => simp [stop, rest, ha, Action.triple] at hstop
  | @idle k n cs rs hs hk =>
    obtain ⟨n, rfl⟩ := hs.pos
    cases ha : V.act (word G₀ G₁, z, cs, rs) with
    | stop b => simp [stop, rest, ha, Action.triple] at hstop
    | choose M =>
      have hM := ((within_choose ha).mp hs.within).1
      have hb : bound V T (rest (word G₀ G₁, z, cs, rs)) = M := by
        simp [bound, rest, ha, Action.triple]
      have hnext (r : ℕ) : next V T (rest (word G₀ G₁, z, cs, rs), r) =
          rest (word G₀ G₁, z, cs ++ [r], rs) := by
        simp [next, rest, ha, Action.triple, IsomorphismSimulator.choose]
      rw [hb]
      refine ⟨hM, _, fun _ => ((n * K N B : ℕ) : ℝ≥0∞), fun r h₁ h₂ => ?_, talk_choose ha, ?_⟩
      · rw [hnext]; exact .idle (hs.choose ha h₁ h₂) hk
      · rw [expected_const]
        have := K_pos (N := N) (B := B)
        exact_mod_cast (by rw [add_mul]; omega : 1 + n * K N B ≤ (n + 1) * K N B)
    | send w =>
      cases k with
      | zero =>
        have ho : isOpen T (word G₀ G₁, z, cs, rs) = false := by simp [isOpen_iff hk]
        have hb : bound V T (rest (word G₀ G₁, z, cs, rs)) = 1 := by
          simp [bound, rest, ha, Action.triple, ho]
        have hnext (r : ℕ) : next V T (rest (word G₀ G₁, z, cs, rs), r) =
            rest (word G₀ G₁, z, cs, rs ++ [[]]) := by
          simp [next, rest, ha, Action.triple, ho, IsomorphismSimulator.receive]
        rw [hb]
        refine ⟨le_rfl, sure (g₁ := real V G₀ G₁ φ z n (0, none) cs (rs ++ [[]]))
          (f₁ := (n * K N B : ℕ)) (fun r => ?_) ?_ ?_⟩
        · rw [hnext]
          refine .idle (k := 0) (hs.receive ha (by simp)) ?_
          simp only [Rounds, true_and, List.length_append, List.length_singleton] at hk ⊢
          omega
        · rw [real, talk_send ha]; simp only [reply, PMF.pure_bind]
        · have := K_pos (N := N) (B := B)
          exact_mod_cast (by rw [add_mul]; omega : 1 + n * K N B ≤ (n + 1) * K N B)
      | succ k =>
        have ho : isOpen T (word G₀ G₁, z, cs, rs) = true := by simp [isOpen_iff hk]
        have hb : bound V T (rest (word G₀ G₁, z, cs, rs)) = 2 := by
          simp [bound, rest, ha, Action.triple, ho]
        have hnext (r : ℕ) : next V T (rest (word G₀ G₁, z, cs, rs), r) =
            settle (word G₀ G₁, z, cs, rs) r (names (List.finRange N)) [] := by
          rw [← vertices_eq G₀ G₁]
          simp [next, rest, ha, Action.triple, ho]
        rw [hb]
        simp only [hnext]
        exact ⟨by omega, begin_attempt h hs hk ha⟩
  | @forming k n cs rs b m l o hB hl hn ho =>
    have ne : l ≠ [] := by rintro rfl; simp at hl
    obtain ⟨w, ha⟩ : ∃ w, V.act (word G₀ G₁, z, cs, rs) = .send w := hB.sends
    have hb : bound V T ((word G₀ G₁, z, cs, rs), b, names l, names o, (word G₀ G₁, z, cs, rs)) =
        m + 1 := by
      simp only [bound, names_ne ne, ← hl]; simp [names]
    rw [hb]
    let p (r : ℕ) : PMF (List (Fin N)) :=
      (l[r - 1]?).elim (PMF.pure []) fun v => (orders m (l.erase v)).map (v :: ·)
    have hp : orders (m + 1) l = (pick (m + 1)).bind p := rfl
    refine ⟨by omega, fun r => (p r).bind fun o' => result V G₀ G₁ φ z k n cs rs b (o ++ o'),
      fun r => ((m + (n + n * K N B) : ℕ) : ℝ≥0∞) +
        (p r).bind (fun o' => fails V G₀ G₁ z n cs rs b (o ++ o')) true * K N B,
      fun r h₁ h₂ => ?_, by rw [hp, PMF.bind_bind], ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h₁
      have hi : i < l.length := by omega
      have hnext : next V T (((word G₀ G₁, z, cs, rs), b, names l, names o,
          (word G₀ G₁, z, cs, rs)), i + 1) =
          settle (word G₀ G₁, z, cs, rs) b (names (l.erase l[i])) (names (o ++ [l[i]])) := by
        simp only [next, names_ne ne, entryAt_names hi, Option.elim_some, filter_names hn]
        simp [names]
      rw [hnext]
      have := settled (φ := φ) (m := m) (o := o ++ [l[i]]) hB ha
        (by rw [List.length_erase_of_mem (List.getElem_mem hi), hl]; rfl) (hn.erase l[i])
        (by rw [List.length_erase_of_mem (List.getElem_mem hi)]; simp; omega)
      simp only [p, Nat.add_sub_cancel, List.getElem?_eq_getElem hi, Option.elim_some, PMF.bind_map]
      simpa only [comp_def, List.append_assoc, List.singleton_append] using this
    · rw [expected_add, expected_const, expected_mul, ← bind_expected, ← PMF.bind_bind, ← hp,
        ← add_assoc]
      gcongr
      exact_mod_cast (by omega : 1 + (m + (n + n * K N B)) ≤ (m + 1) + (n + n * K N B))
  | @testing k n cs rs b o m cs' rs' hB ho hs hr hm =>
    obtain ⟨m, rfl⟩ := hs.pos
    have b0 : b ≠ 0 := by have := hB.guess; omega
    -- A failed attempt is forgotten.
    have retreat : Runs V T G₀ G₁ φ z B (rest (word G₀ G₁, z, cs, rs))
        (real V G₀ G₁ φ z (n + 1) (k + 1, none) cs rs) (((n + 1) * K N B : ℕ)) :=
      .idle hB.small hB.rounds
    have cost₁ : 1 + (((n + 1) * K N B : ℕ) : ℝ≥0∞) ≤
        ((m + 1 + n * K N B : ℕ) : ℝ≥0∞) + (PMF.pure true : PMF Bool) true * K N B := by
      simp only [PMF.pure_apply_self, one_mul]
      exact_mod_cast (by rw [add_mul]; omega :
        1 + (n + 1) * K N B ≤ m + 1 + n * K N B + K N B)
    cases ha : V.act (word G₀ G₁, z, cs', rs') with
    | stop b' =>
      have hb : bound V T ((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs', rs')) = 1 := by
        simp [bound, ha, Action.triple]
      rw [hb]
      refine ⟨le_rfl, ?_⟩
      by_cases h1 : b = 1
      · refine sure (g₁ := PMF.pure (word G₀ G₁, z, cs', rs')) (f₁ := 0) (fun r => ?_) ?_ ?_
        · have : next V T (((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs', rs')), r) =
              rest (word G₀ G₁, z, cs', rs') := by simp [next, ha, Action.triple, h1]
          rw [this]; exact .done hs ha
        · simp [probe, ha, h1, halt]
        · refine le_trans ?_ (self_le_add_right _ _)
          exact_mod_cast (by omega : 1 + 0 ≤ m + 1 + n * K N B)
      · refine sure (g₁ := real V G₀ G₁ φ z (n + 1) (k + 1, none) cs rs)
          (f₁ := (((n + 1) * K N B : ℕ) : ℝ≥0∞)) (fun r => ?_) ?_ ?_
        · have : next V T (((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs', rs')), r) =
              rest (word G₀ G₁, z, cs, rs) := by simp [next, ha, Action.triple, h1]
          rw [this]; exact retreat
        · simp [probe, ha, h1]
        · simpa only [probe, ha, h1, ite_false] using cost₁
    | choose M =>
      have hM := ((within_choose ha).mp hs.within).1
      have hb : bound V T ((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs', rs')) = M := by
        simp [bound, ha, Action.triple]
      rw [hb]
      simp only [probe, ha]
      refine ⟨hM, _, fun r => ((m + n * K N B : ℕ) : ℝ≥0∞) +
        probe V.act (word G₀ G₁) z (fun _ _ _ => PMF.pure false) (fun _ _ => PMF.pure false)
          (PMF.pure true) b m (cs' ++ [r]) rs' true * K N B, fun r h₁ h₂ => ?_, rfl, ?_⟩
      · have : next V T (((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs', rs')), r) =
            ((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs' ++ [r], rs')) := by
          simp [next, ha, Action.triple, b0, IsomorphismSimulator.choose]
        rw [this]; exact .testing hB ho (hs.choose ha h₁ h₂) hr (by omega)
      · rw [expected_add, expected_const, expected_mul, ← bind_expected, ← add_assoc]
        gcongr
        exact_mod_cast (by omega : 1 + (m + n * K N B) ≤ m + 1 + n * K N B)
    | send w =>
      have hb : bound V T ((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs', rs')) = 1 := by
        simp [bound, ha, Action.triple, b0]
      rw [hb]
      refine ⟨le_rfl, ?_⟩
      by_cases h1 : decide (w = [true]) = decide (b = 2)
      · refine sure (g₁ := real V G₀ G₁ φ z m (k, none) cs' (rs' ++ [listWord (names o)]))
          (f₁ := ((m * K N B : ℕ) : ℝ≥0∞)) (fun r => ?_) ?_ ?_
        · have : next V T (((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs', rs')), r) =
              rest (word G₀ G₁, z, cs', rs' ++ [listWord (names o)]) := by
            simp only [next, ha, Action.triple, h1]
            simp [b0, IsomorphismSimulator.receive]
          rw [this]
          refine .idle (hs.receive ha (order_word ho)) ?_
          have := hB.rounds
          simp only [Rounds, List.length_append, List.length_singleton] at this ⊢
          omega
        · simp only [probe, ha, h1, ite_true, cont]
        · refine le_trans ?_ (self_le_add_right _ _)
          have : m * K N B ≤ n * K N B := Nat.mul_le_mul_right _ (by omega)
          exact_mod_cast (by omega : 1 + m * K N B ≤ m + 1 + n * K N B)
      · refine sure (g₁ := real V G₀ G₁ φ z (n + 1) (k + 1, none) cs rs)
          (f₁ := (((n + 1) * K N B : ℕ) : ℝ≥0∞)) (fun r => ?_) ?_ ?_
        · have : next V T (((word G₀ G₁, z, cs, rs), b, [], names o, (word G₀ G₁, z, cs', rs')), r) =
              rest (word G₀ G₁, z, cs, rs) := by
            simp only [next, ha, Action.triple, h1]
            simp [b0]
          rw [this]; exact retreat
        · simp only [probe, ha, h1, ite_false]
        · simpa only [probe, ha, h1, ite_false] using cost₁

end proof

/-- The simulator starts in one of the states of `Runs`. -/
lemma runs_start (V : Cheater) (T : Polynomial ℕ) (G₀ G₁ : Graph N) (φ : Perm N) (z : Word) :
    Runs V T G₀ G₁ φ z (V.q.eval ((word G₀ G₁).length + z.length))
      (rest (word G₀ G₁, z, [], []))
      (V.view (honest (T.eval (word G₀ G₁).length) G₀ φ) (word G₀ G₁) z)
      ((V.q.eval ((word G₀ G₁).length + z.length) *
        K N (V.q.eval ((word G₀ G₁).length + z.length)) : ℕ)) :=
  .idle ⟨by simp, by simp, by simp, V.ends _ z⟩ (.inl (by simp))

/-- The output of the simulator has the distribution of the view, and the expected number of actions
is bounded. -/
theorem analysis (V : Cheater) (T : Polynomial ℕ) {G₀ G₁ : Graph N} {φ : Perm N}
    (h : shuffle φ G₀ = G₁) (z : Word) :
    (∀ v, (simulator V T).output (rest (word G₀ G₁, z, [], [])) v =
      V.view (honest (T.eval (word G₀ G₁).length) G₀ φ) (word G₀ G₁) z v) ∧
    (simulator V T).expectedActions (rest (word G₀ G₁, z, [], [])) ≤
      1 + ((V.q.eval ((word G₀ G₁).length + z.length) *
        K N (V.q.eval ((word G₀ G₁).length + z.length)) : ℕ) : ℝ≥0∞) :=
  Procedure.correct_rel (S := simulator V T)
    (Runs V T G₀ G₁ φ z (V.q.eval ((word G₀ G₁).length + z.length)))
    (fun _ _ _ _ hs e => hs.stops e)
    (fun _ _ _ hs e => by
      obtain ⟨h₁, g', f', h₂, h₃⟩ := step h hs e
      exact ⟨g', f', fun r hr => h₂ r (pick_support h₁ hr).1 (pick_support h₁ hr).2, h₃⟩)
    (runs_start V T G₀ G₁ φ z) (ENNReal.natCast_ne_top _)

/-- The proof for isomorphic graphs has perfect zero knowledge, for `T(|x|)` rounds. -/
theorem perfect (T : Polynomial ℕ) : PerfectZK isoL (Honest T) := by
  intro V
  refine ⟨simulator V T, 2 * (X + V.q * (2 * V.q + 2) + V.q * (2 * (1 + X * (2 * X + 2)) + 2)) +
    2 + 2 * (X * (2 * X + 2)) + (1 + V.q * (2 * (X + V.q + 1))), fun x hx z => ⟨?_, ?_⟩⟩
  · rintro P ⟨N, G₀, G₁, φ, rfl, h, rfl⟩ v
    exact ((analysis V T h z).1 v)
  · obtain ⟨N, G₀, G₁, rfl, φ, h⟩ := hx
    have hN : N ≤ (word G₀ G₁).length + z.length := by
      have := length_matrix_le G₀
      rw [word, TauCeti.BitString.length_pair]; omega
    constructor
    · intro s hs
      obtain ⟨g, f, hr⟩ := hs.inv (Inv := fun s => ∃ g f, Runs V T G₀ G₁ φ z _ s g f)
        ⟨_, _, runs_start V T G₀ G₁ φ z⟩ fun t ⟨g, f, ht⟩ e r h₁ h₂ => by
          obtain ⟨-, g', f', h₃, -⟩ := step h ht e
          exact ⟨_, _, h₃ r h₁ h₂⟩
      refine ⟨hr.size.trans ?_, fun e => (step h hr e).1⟩
      simp only [eval_add, eval_mul, eval_one, eval_X, eval_ofNat]
      refine le_trans ?_ (Nat.le_add_right _ _)
      gcongr
    · refine (analysis V T h z).2.trans ?_
      simp only [eval_add, eval_mul, eval_one, eval_X, eval_ofNat]
      norm_cast
      refine le_trans ?_ (Nat.le_add_left _ _)
      unfold K
      gcongr

/-- A word is in the problem exactly if there is a prover for it who follows the rules. -/
lemma honest_iff (T : Polynomial ℕ) (x : Word) : x ∈ isoL ↔ (Honest T x).Nonempty :=
  ⟨fun ⟨N, G₀, G₁, e, φ, h⟩ => ⟨_, N, G₀, G₁, φ, e, h, rfl⟩,
    fun ⟨_, N, G₀, G₁, φ, e, h, _⟩ => ⟨N, G₀, G₁, e, φ, h⟩⟩

/-- logic.interactive.graph-isomorphism.proof: all parts. (a) The verifier accepts with certainty.
(b) If the graphs are not isomorphic, every prover is accepted in `t` rounds with probability at most
`2^(-t)`. (c) The proof with `T(|x|)` rounds has perfect zero knowledge, for each polynomial `T`. -/
theorem graph_isomorphism :
    (∀ (n : ℕ) (G₀ G₁ : Graph n) (t : ℕ),
      (∀ φ, shuffle φ G₀ = G₁ → prob (draws (uniform (Bool × Perm n)) t) (AllAccepted (fun _ _ => ())
        (fun _ c => shuffle (answer φ c.2 c.1) (side G₀ G₁ c.1) = shuffle c.2 G₀) ()) = 1) ∧
      (¬ Isomorphic G₀ G₁ → ∀ P : GraphIsomorphism.Prover n,
        prob (draws (uniform Bool) t) (AllAccepted P.play (GraphIsomorphism.Good G₀ G₁ P) []) ≤
          2⁻¹ ^ t)) ∧
    ∀ T : Polynomial ℕ, (∀ x, x ∈ isoL ↔ (Honest T x).Nonempty) ∧ PerfectZK isoL (Honest T) :=
  ⟨fun _ _ _ t => ⟨fun _ h => GraphIsomorphism.part_a h t, fun h P => GraphIsomorphism.part_b h P t⟩,
    fun T => ⟨honest_iff T, perfect T⟩⟩

end Arche.Lessons.ZeroKnowledge.IsomorphismZK
