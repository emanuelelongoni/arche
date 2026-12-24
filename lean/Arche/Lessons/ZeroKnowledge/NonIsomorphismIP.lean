import Arche.Lessons.ZeroKnowledge.BlindStates
import Arche.Lessons.ZeroKnowledge.NonIsomorphism

/-!
# The problem of non-isomorphic graphs is in IP

The verifier of `BlindVerifier.lean` with two rounds accepts two graphs that are not isomorphic with
probability `1` for a suitable prover, and all other words with probability at most `1/4`.
-/

namespace Arche.Lessons.ZeroKnowledge.NonIsomorphismIP

open Function Polynomial Arche.Lessons.Complexity
open Arche.Lessons.SumCheck.IP Arche.Lessons.Complexity.GraphsCode
open TauCeti.BitString (pair)
open Shared BlindVerifier BlindStates

variable {N : ℕ}

/-! ### Isomorphic graphs -/

section sound
variable {φ : Perm N} {G₀ G₁ : Graph N} {P : Prover} {B : ℕ}

/-- The value `K` if the answer to `H` is `b`, and `0` otherwise. -/
noncomputable def value (P : Prover) (B : ℕ) (x : Word) (ms : List Word) (G : Graph N) (b : ℕ)
    (K : ℝ) (o : List (Fin N)) : ℝ :=
  if (P x (ms ++ [matrixWord G o])).take B = [decide (b = 2)] then K else 0

/-- The same `H`, so the same answer, and it is right in one of the two cases only. -/
lemma value_add (x : Word) (ms : List Word) {G G' : Graph N} {K : ℝ} (hK : 0 ≤ K)
    {o o' : List (Fin N)} (e : matrixWord G' o' = matrixWord G o) :
    value P B x ms G 1 K o + value P B x ms G' 2 K o' ≤ K := by
  simp only [value, e]
  by_cases h : (P x (ms ++ [matrixWord G o])).take B = [false]
  · simp [h]
  · simp only [show decide ((1 : ℕ) = 2) = false from rfl, h, ite_false, zero_add]
    split_ifs <;> simp [hK]

/-- While the permutation is formed, the chance is at most the mean over the orders that are still
possible. `next` is the bound for the later rounds. -/
lemma forming (hN : N ≠ 0) {c b : ℕ} {ms : List Word} {K : ℝ} (hK : 0 ≤ K)
    (hm : ms.length = c + c)
    (next : ∀ t cs ms b O, state (names (List.finRange N)) cs = (c + 1, b, [], O) →
      ms.length = c + 1 + (c + 1) →
      win act P B (pair (graphWord G₀) (graphWord G₁)) t cs ms ≤ K)
    (m : ℕ) (t : ℕ) (cs : List ℕ) (l o : List (Fin N)) (hl : l.length = m) (hn : l.Nodup)
    (h : At cs c b l o) :
    win act P B (pair (graphWord G₀) (graphWord G₁)) t cs ms ≤
      mean (value P B (pair (graphWord G₀) (graphWord G₁)) ms (side G₀ G₁ (decide (b = 2))) b K)
        m l o := by
  have pos : ∀ o, 0 ≤ value P B (pair (graphWord G₀) (graphWord G₁)) ms
      (side G₀ G₁ (decide (b = 2))) b K o := fun o => by unfold value; split_ifs <;> simp [hK]
  induction m generalizing t cs l o with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    cases t with
    | zero => exact mean_nonneg pos _ _ _
    | succ t =>
      rw [win_send (act_send hN G₀ G₁ h hm)]
      simp only [mean, value]
      have hs : state (names (List.finRange N)) cs = (c + 1, b, [], names o) := h
      split_ifs with ha
      · exact next t cs _ b _ hs (by simp [hm]; omega)
      · cases t with
        | zero => exact le_rfl
        | succ t =>
          have := act_idle hN G₀ G₁ (ms := ms ++ [matrixWord (side G₀ G₁ (decide (b = 2))) o,
            (P (pair (graphWord G₀) (graphWord G₁))
              (ms ++ [matrixWord (side G₀ G₁ (decide (b = 2))) o])).take B]) hs
            (by simp [hm]; omega)
          rw [win_stop (b := false) (this.trans (by simp [idle, ha]))]
          simp
  | succ m ih =>
    have ne : l ≠ [] := by rintro rfl; simp at hl
    cases t with
    | zero => exact mean_nonneg pos _ _ _
    | succ t =>
      rw [win_choose (act_choose hN G₀ G₁ h ne), mean, hl]
      gcongr
      rw [← hl]
      refine sum_places l _ _ fun i hi => ?_
      exact ih t _ _ _ (by rw [List.length_erase_of_mem (List.getElem_mem hi), hl]; rfl)
        (hn.erase _) (at_pick h hn hi)

/-- With `k` rounds to come, isomorphic graphs are accepted with probability at most `2 ^ (-k)`. -/
lemma rounds_bound (hN : N ≠ 0) (hφ : shuffle φ G₀ = G₁) (k : ℕ) (t : ℕ) (cs : List ℕ)
    (ms : List Word) (c b : ℕ) (O : List Word) (hc : c + k = 2)
    (h : state (names (List.finRange N)) cs = (c, b, [], O)) (hm : ms.length = c + c) :
    win act P B (pair (graphWord G₀) (graphWord G₁)) t cs ms ≤ (1 / 2) ^ k := by
  induction k generalizing t cs ms c b O with
  | zero => simpa using (win_mem _ _ _ _ _ _ _).2
  | succ k ih =>
    have pos : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    cases t with
    | zero => simp only [win]; positivity
    | succ t =>
      have ha := act_idle hN G₀ G₁ h hm
      have h2 : ¬ c = 2 := by omega
      unfold idle at ha
      split_ifs at ha with h₁ h₃
      · rw [win_stop ha]; simp
      · simp [h2] at h₃
      · rw [win_choose ha, show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by simp)]
        have next := fun t cs ms b O => ih t cs ms (c + 1) b O (by omega)
        have w (r : ℕ) := forming (G₀ := G₀) (G₁ := G₁) hN pos hm next N t _ _ [] (by simp)
          (List.nodup_finRange N) (at_start hN h r)
        have w₁ := w 1
        have w₂ := w 2
        -- The mean for `G₁ = φ(G₀)` is a mean for `G₀`, with the same graphs `H`.
        have all : ((List.finRange N).map φ).Perm (List.finRange N) :=
          (List.perm_ext_iff_of_nodup ((List.nodup_finRange N).map φ.injective)
            (List.nodup_finRange N)).mpr fun v => by simpa using φ.surjective v
        rw [← mean_perm _ _ all, show ([] : List (Fin N)) = [].map φ from rfl, mean_rename] at w₂
        have both := mean_add (N := N) (K := (1 / 2) ^ k)
          (F := value P B (pair (graphWord G₀) (graphWord G₁)) ms (side G₀ G₁ (decide (1 = 2))) 1
            ((1 / 2) ^ k))
          (G := fun o => value P B (pair (graphWord G₀) (graphWord G₁)) ms
            (side G₀ G₁ (decide (2 = 2))) 2 ((1 / 2) ^ k) (o.map φ)) (fun o =>
            value_add _ _ pos (by
              rw [show side G₀ G₁ (decide (2 = 2)) = shuffle φ G₀ from hφ.symm]
              exact matrixWord_shuffle φ G₀ o)) N (List.finRange N) [] (by simp)
        rw [pow_succ]
        push_cast
        linarith

end sound

/-! ### Different graphs -/

section complete
variable {G₀ G₁ : Graph N} {B : ℕ}

/-- The number of actions with `k` rounds to come. -/
def steps (N k : ℕ) : ℕ := k * (N + 2) + 1

lemma ends_forming (hN : N ≠ 0) (hB : 1 + N * (2 * N + 2) ≤ B) {c b k : ℕ} {ms : List Word}
    (hm : ms.length = c + c)
    (next : ∀ t cs ms b O, state (names (List.finRange N)) cs = (c + 1, b, [], O) →
      ms.length = c + 1 + (c + 1) → steps N k ≤ t →
      Ends act B (pair (graphWord G₀) (graphWord G₁)) t cs ms)
    (m : ℕ) (t : ℕ) (cs : List ℕ) (l o : List (Fin N)) (hl : l.length = m) (hn : l.Nodup)
    (ho : o.length + m = N) (h : At cs c b l o) (ht : m + 1 + steps N k ≤ t) :
    Ends act B (pair (graphWord G₀) (graphWord G₁)) t cs ms := by
  induction m generalizing t cs l o with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one, ends_send (act_send hN G₀ G₁ h hm), length_matrixWord]
    rw [show o.length = N by omega]
    exact ⟨hB, fun a _ => next t cs _ b _ h (by simp [hm]; omega) (by omega)⟩
  | succ m ih =>
    have ne : l ≠ [] := by rintro rfl; simp at hl
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one, ends_choose (act_choose hN G₀ G₁ h ne), hl]
    refine ⟨by omega, ?_, fun r h₁ h₂ => ?_⟩
    · refine (Nat.size_le.mpr Nat.lt_two_pow_self).trans (le_trans ?_ hB)
      nlinarith [Nat.zero_le (N * N)]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h₁
      have hi : i < l.length := by omega
      exact ih t _ _ _ (by rw [List.length_erase_of_mem (List.getElem_mem hi), hl]; rfl)
        (hn.erase _) (by simp; omega) (at_pick h hn hi) (by omega)

lemma ends_rounds (hN : N ≠ 0) (hB : 1 + N * (2 * N + 2) ≤ B) (k : ℕ) (t : ℕ) (cs : List ℕ)
    (ms : List Word) (c b : ℕ) (O : List Word) (hc : c + k = 2)
    (h : state (names (List.finRange N)) cs = (c, b, [], O)) (hm : ms.length = c + c)
    (ht : steps N k ≤ t) : Ends act B (pair (graphWord G₀) (graphWord G₁)) t cs ms := by
  induction k generalizing t cs ms c b O with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by unfold steps at ht; omega : t ≠ 0)
    have ha := act_idle hN G₀ G₁ h hm
    have h2 : c = 2 := by omega
    unfold idle at ha
    split_ifs at ha with h₁ h₃
    · exact ends_stop ha
    · exact ends_stop ha
    · simp [h2] at h₃
  | succ k ih =>
    have e : steps N (k + 1) = N + 1 + steps N k + 1 := by unfold steps; ring
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have ha := act_idle hN G₀ G₁ h hm
    unfold idle at ha
    split_ifs at ha with h₁ h₃
    · rw [Nat.succ_eq_add_one]; exact ends_stop ha
    · rw [Nat.succ_eq_add_one]; exact ends_stop ha
    · rw [Nat.succ_eq_add_one, ends_choose ha]
      refine ⟨by omega, ?_, fun r _ _ => ?_⟩
      · have h₄ : 0 < N * (2 * N + 2) := Nat.mul_pos (Nat.pos_of_ne_zero hN) (by omega)
        have h₅ : Nat.size 2 ≤ 2 := Nat.size_le.mpr (by norm_num)
        omega
      · refine ends_forming hN hB hm (fun t cs ms b O => ih t cs ms (c + 1) b O (by omega)) N t _
          (List.finRange N) [] (by simp) (List.nodup_finRange N) (by simp) (at_start hN h r) (by omega)

open Classical in
/-- The prover tries all permutations: he answers `1` if the matrix that he has received is one of
`G₁`. -/
noncomputable def searcher (G₁ : Graph N) : Prover := fun _ ms =>
  [decide (∃ o : List (Fin N), o.Perm (List.finRange N) ∧ ms.getLast? = some (matrixWord G₁ o))]

/-- For graphs that are not isomorphic his answer is right. -/
lemma searcher_right (hG : ¬ Isomorphic G₀ G₁) (x : Word) (ms : List Word) (b : Bool)
    {o : List (Fin N)} (ho : o.Perm (List.finRange N)) :
    searcher G₁ x (ms ++ [matrixWord (side G₀ G₁ b) o]) = [b] := by
  classical
  simp only [searcher, List.getLast?_concat, Option.some.injEq, List.cons.injEq, and_true]
  cases b
  · refine decide_eq_false ?_
    rintro ⟨o', ho', e⟩
    exact hG (iso_of_matrixWord ho ho' e)
  · exact decide_eq_true ⟨o, ho, rfl⟩

lemma win_forming (hN : N ≠ 0) (hG : ¬ Isomorphic G₀ G₁) (hB : 1 ≤ B) {c b k : ℕ}
    {ms : List Word} (hm : ms.length = c + c)
    (next : ∀ t cs ms b O, state (names (List.finRange N)) cs = (c + 1, b, [], O) →
      ms.length = c + 1 + (c + 1) → ms.getLast? = some [decide (b = 2)] → steps N k ≤ t →
      win act (searcher G₁) B (pair (graphWord G₀) (graphWord G₁)) t cs ms = 1)
    (m : ℕ) (t : ℕ) (cs : List ℕ) (l o : List (Fin N)) (hl : l.length = m) (hn : l.Nodup)
    (ho : (o ++ l).Perm (List.finRange N)) (h : At cs c b l o) (ht : m + 1 + steps N k ≤ t) :
    win act (searcher G₁) B (pair (graphWord G₀) (graphWord G₁)) t cs ms = 1 := by
  induction m generalizing t cs l o with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one, win_send (act_send hN G₀ G₁ h hm),
      searcher_right hG _ _ _ (by simpa using ho), List.take_of_length_le (by simpa using hB)]
    exact next t cs _ b _ h (by simp [hm]; omega) (by simp) (by omega)
  | succ m ih =>
    have ne : l ≠ [] := by rintro rfl; simp at hl
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Nat.succ_eq_add_one, win_choose (act_choose hN G₀ G₁ h ne),
      Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun r hr => ?_]
    · have : (l.length : ℝ) ≠ 0 := by rw [hl]; positivity
      simp [this]
    · rw [Finset.mem_Icc] at hr
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hr.1
      have hi : i < l.length := by omega
      refine ih t _ _ _ (by rw [List.length_erase_of_mem (List.getElem_mem hi), hl]; rfl)
        (hn.erase _) ?_ (at_pick h hn hi) (by omega)
      rw [List.append_assoc]
      exact ((List.perm_cons_erase (List.getElem_mem hi)).symm.append_left o).trans ho

lemma win_rounds (hN : N ≠ 0) (hG : ¬ Isomorphic G₀ G₁) (hB : 1 ≤ B) (k : ℕ) (t : ℕ)
    (cs : List ℕ) (ms : List Word) (c b : ℕ) (O : List Word) (hc : c + k = 2)
    (h : state (names (List.finRange N)) cs = (c, b, [], O)) (hm : ms.length = c + c)
    (hr : c = 0 ∨ ms.getLast? = some [decide (b = 2)]) (ht : steps N k ≤ t) :
    win act (searcher G₁) B (pair (graphWord G₀) (graphWord G₁)) t cs ms = 1 := by
  induction k generalizing t cs ms c b O with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by unfold steps at ht; omega : t ≠ 0)
    have ha := act_idle hN G₀ G₁ h hm
    obtain rfl : c = 2 := by omega
    rw [Nat.succ_eq_add_one, win_stop (b := true) (ha.trans ?_)]
    · simp
    · simp [idle, hr.resolve_left (by omega)]
  | succ k ih =>
    have e : steps N (k + 1) = N + 1 + steps N k + 1 := by unfold steps; ring
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have ha : act (pair (graphWord G₀) (graphWord G₁), cs, ms) = .choose 2 := by
      rw [act_idle hN G₀ G₁ h hm]
      have h2 : ¬ c = 2 := by omega
      rcases hr with hr | hr <;> simp [idle, hr, h2]
    have one (r : ℕ) : win act (searcher G₁) B (pair (graphWord G₀) (graphWord G₁)) t
        (cs ++ [r]) ms = 1 := by
      refine win_forming hN hG hB hm (fun t cs ms b O h₁ h₂ h₃ =>
          ih t cs ms (c + 1) b O (by omega) h₁ h₂ (.inr h₃)) N t _ (List.finRange N) [] (by simp)
        (List.nodup_finRange N) (by simp) (at_start hN h r) (by omega)
    rw [Nat.succ_eq_add_one, win_choose ha]
    simp [one]

end complete

/-! ### The class IP -/

lemma size_bounds (G₀ G₁ : Graph N) :
    1 + N * (2 * N + 2) ≤ (pair (graphWord G₀) (graphWord G₁)).length ∧
      steps N 2 ≤ 2 * (pair (graphWord G₀) (graphWord G₁)).length + 5 := by
  have h : (pair (graphWord G₀) (graphWord G₁)).length =
      2 * (1 + N * (2 * N + 2)) + 1 + (1 + N * (2 * N + 2)) := by
    simp [TauCeti.BitString.pair_def, TauCeti.BitString.length_delim, graphWord_eq,
      length_matrixWord]
  have : N ≤ N * (2 * N + 2) := Nat.le_mul_of_pos_right _ (by omega)
  rw [h]
  unfold steps
  constructor <;> omega

lemma act_invalid {x : Word} (h : valid x ≠ true) (cs : List ℕ) (ms : List Word) :
    act (x, cs, ms) = .stop false := by simp [act, h]

/-- The verifier with the bound `2 |x| + 5`. -/
noncomputable def verifier : Verifier where
  act := act
  poly := poly_act
  q := 2 * X + 5
  ends x := by
    have e : (2 * X + 5 : Polynomial ℕ).eval x.length = 2 * x.length + 5 := by simp
    rw [e]
    by_cases h : valid x = true
    · obtain ⟨N, hN, G₀, G₁, rfl⟩ := valid_iff h
      obtain ⟨h₁, h₂⟩ := size_bounds G₀ G₁
      exact ends_rounds hN (by omega) 2 _ [] [] 0 0 [] rfl rfl rfl h₂
    · exact ends_stop (act_invalid h _ _)

lemma not_iso_ne {G₀ G₁ : Graph N} (h : ¬ Isomorphic G₀ G₁) : N ≠ 0 := by
  rintro rfl
  exact h ⟨1, by ext x; exact x.elim0⟩

/-- Pairs that are not isomorphic are accepted with probability `1` for a suitable prover, and all
other words with probability at most `1/4`, whatever the prover does. -/
theorem verifier_spec (x : Word) :
    (x ∈ nonIso → ∃ P, verifier.accepts P x = 1) ∧
      (x ∉ nonIso → ∀ P, verifier.accepts P x ≤ 1 / 4) := by
  have e : verifier.q.eval x.length = 2 * x.length + 5 := by simp [verifier]
  unfold Verifier.accepts
  rw [e]
  constructor
  · rintro ⟨N, G₀, G₁, rfl, hG⟩
    exact ⟨searcher G₁, win_rounds (not_iso_ne hG) hG (by omega) 2 _ [] [] 0 0 [] rfl rfl rfl
      (.inl rfl) (size_bounds G₀ G₁).2⟩
  · intro hx P
    by_cases h : valid x = true
    · obtain ⟨N, hN, G₀, G₁, rfl⟩ := valid_iff h
      have : Isomorphic G₀ G₁ := by
        by_contra hG; exact hx ⟨N, G₀, G₁, rfl, hG⟩
      obtain ⟨φ, hφ⟩ := this
      have := rounds_bound (P := P) (B := 2 * (pair (graphWord G₀) (graphWord G₁)).length + 5) hN hφ
        2 (2 * (pair (graphWord G₀) (graphWord G₁)).length + 5) [] [] 0 0 [] rfl rfl rfl
      exact this.trans (by norm_num)
    · change win act _ _ _ (_ + 1) _ _ ≤ _
      rw [win_stop (act_invalid h _ _)]
      norm_num

/-- The problem whether two graphs are not isomorphic is in `IP`. -/
theorem nonIso_mem_IP : nonIso ∈ IP :=
  ⟨verifier, fun x hx => by
    obtain ⟨P, hP⟩ := (verifier_spec x).1 hx
    exact ⟨P, by rw [hP]; norm_num⟩,
   fun x hx P => ((verifier_spec x).2 hx P).trans (by norm_num)⟩

open scoped ENNReal in
open Repetition NonIsomorphism in
/-- logic.interactive.graph-non-isomorphism.proof: (a) a prover who is right with certainty in one
round for graphs that are not isomorphic, (b) probability exactly `1/2` for isomorphic graphs and
every prover, also with random choices; after `t` rounds probability `1` for a suitable prover, and
at most `2 ^ (-t)` for every prover; and the problem is in `IP`. -/
theorem graph_non_isomorphism :
    (∀ (n : ℕ) (G₀ G₁ : Graph n),
      (¬ Isomorphic G₀ G₁ → ∃ f : Graph n → Bool,
        prob (uniform (Choice n)) (fun c => f (sent G₀ G₁ c) = c.1) = 1) ∧
      (Isomorphic G₀ G₁ → ∀ f : Graph n → Bool,
        prob (uniform (Choice n)) (fun c => f (sent G₀ G₁ c) = c.1) = 2⁻¹) ∧
      (Isomorphic G₀ G₁ → ∀ (S : Type) (ν : PMF S) (f : S → Graph n → Bool),
        prob (ν.bind fun s => (uniform (Choice n)).map fun c => (s, c))
          (fun p => f p.1 (sent G₀ G₁ p.2) = p.2.1) = 2⁻¹) ∧
      ∀ t, (¬ Isomorphic G₀ G₁ → ∃ P : NonIsomorphism.Prover n, success G₀ G₁ P t = 1) ∧
        (Isomorphic G₀ G₁ → ∀ P : NonIsomorphism.Prover n, success G₀ G₁ P t ≤ 2⁻¹ ^ t)) ∧
    nonIso ∈ IP :=
  ⟨fun _ _ _ => ⟨fun h => (part_a h).imp' (fun P => P []) fun _ hP => hP [], fun h f => half h f,
    fun h _ ν f => half_random h ν f,
    fun t => ⟨fun h => all_right h t, fun h P => (success_eq h P t).le⟩⟩, nonIso_mem_IP⟩

end Arche.Lessons.ZeroKnowledge.NonIsomorphismIP
