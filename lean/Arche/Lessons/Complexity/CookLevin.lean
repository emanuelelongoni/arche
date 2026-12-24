import Arche.Lessons.Complexity.CookLevinFormula

/-!
# The theorem of Cook and Levin

`logic.complexity.cook-levin.proof`: SAT is NP-complete. The clauses of `CookLevinFormula.lean` can be
made true exactly if there is a table that fulfils the local conditions (`sat_iff_table`), so exactly
if the machine with one tape accepts `x`, the mark and some short word (`CookLevinTable.table_iff`),
so exactly if `x` belongs to the given problem in NP. The machine with one tape comes from
`CookLevinMachine.exists_mono`, which rests on `Models.inP_iff`.
-/

namespace Arche.Lessons.Complexity.CookLevin

open Function CookLevinMachine CookLevinTable CookLevinFormula
open Polynomial hiding content
open TauCeti.Computability TauCeti.Propositional
open TauCeti.BitString (pair)
open Std.Sat (Literal)
open Loops (Word)

/-! ### Clauses that are made true -/

/-- The truth values `τ` make all clauses true. -/
def Sat (τ : ℕ → Bool) (F : Formula) : Prop := ∀ C ∈ F, ∃ l ∈ C, τ l.1 = l.2

variable {τ : ℕ → Bool}

lemma sat_nil : Sat τ [] := by simp [Sat]
lemma sat_cons {C : List Lit} {F : Formula} : Sat τ (C :: F) ↔ (∃ l ∈ C, τ l.1 = l.2) ∧ Sat τ F := by
  simp [Sat]
lemma sat_append {F G : Formula} : Sat τ (F ++ G) ↔ Sat τ F ∧ Sat τ G := List.forall_mem_append
lemma sat_flatMap {A : Type} {l : List A} {f : A → Formula} :
    Sat τ (l.flatMap f) ↔ ∀ a ∈ l, Sat τ (f a) := by
  simp only [Sat, List.mem_flatMap]
  exact ⟨fun h a ha C hC => h C ⟨a, ha, hC⟩, fun h C ⟨a, ha, hC⟩ => h a ha C hC⟩

variable {M : Mono} {x : Word} {m N : ℕ} {r : ℕ → ℕ → Entry M}

/-- The truth values describe the table `r`. -/
def Describes (τ : ℕ → Bool) (N : ℕ) (r : ℕ → ℕ → Entry M) : Prop :=
  ∀ i ≤ N, ∀ j ≤ 2 * N, ∀ a, τ (var (ones i) (ones j) (num a)) = true ↔ r i j = a

lemma lit_pos (h : Describes τ N r) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ 2 * N) (a : Entry M) :
    τ (lit (ones i) (ones j) a true).1 = (lit (ones i) (ones j) a true).2 ↔ r i j = a :=
  h i hi j hj a

lemma lit_neg (h : Describes τ N r) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ 2 * N) (a : Entry M) :
    τ (lit (ones i) (ones j) a false).1 = (lit (ones i) (ones j) a false).2 ↔ r i j ≠ a := by
  rw [Ne, ← h i hi j hj a, Bool.not_eq_true]; rfl

/-- The first kind of clauses says that the truth values describe a table. -/
lemma sat_place : (∀ i ≤ N, ∀ j ≤ 2 * N, Sat τ (placeClauses M (ones i) (ones j))) ↔
    ∃ r : ℕ → ℕ → Entry M, Describes τ N r := by
  classical
  constructor
  · intro h
    have key : ∀ i j, ∃ a : Entry M, i ≤ N → j ≤ 2 * N →
        ∀ b, τ (var (ones i) (ones j) (num b)) = true ↔ a = b := by
      intro i j
      by_cases hij : i ≤ N ∧ j ≤ 2 * N
      · obtain ⟨h₁, h₂⟩ := sat_cons.mp (h i hij.1 j hij.2)
        obtain ⟨l, hl, e⟩ := h₁
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl
        refine ⟨a, fun _ _ b => ⟨fun hb => ?_, fun hb => hb ▸ e⟩⟩
        by_contra ne
        have := sat_flatMap.mp (sat_flatMap.mp h₂ a (mem_all a)) b (mem_all b)
        rw [ite_eq_right ne, sat_cons] at this
        obtain ⟨⟨l, hl, e'⟩, -⟩ := this
        rcases List.mem_pair.mp hl with rfl | rfl
        · exact absurd (e.symm.trans e') (by simp [lit])
        · exact absurd (hb.symm.trans e') (by simp [lit])
      · exact ⟨void M, fun hi hj => absurd ⟨hi, hj⟩ hij⟩
    choose r hr using key
    exact ⟨r, fun i hi j hj => hr i j hi hj⟩
  · rintro ⟨r, h⟩ i hi j hj
    refine sat_cons.mpr ⟨⟨_, List.mem_map.mpr ⟨r i j, mem_all _, rfl⟩, (lit_pos h hi hj _).mpr rfl⟩,
      sat_flatMap.mpr fun a _ => sat_flatMap.mpr fun b _ => ?_⟩
    split_ifs with hab
    · exact sat_nil
    · refine sat_cons.mpr ⟨?_, sat_nil⟩
      by_cases ha : r i j = a
      · exact ⟨_, by simp, (lit_neg h hi hj b).mpr (ha ▸ hab)⟩
      · exact ⟨_, by simp, (lit_neg h hi hj a).mpr ha⟩

lemma okay_iff {j : ℕ} (a : Entry M) :
    okay x (ones m) (ones N) (ones j) a = true ↔ First x m (j - N) a := by
  classical
  have hc : (cell (ones N) (ones j)).length = j - N := by simp [cell]
  unfold okay First
  rw [hc]
  simp only [List.length_replicate, List.length_append]
  by_cases h₁ : N ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h₁
    have e : ((N + k : ℕ) : ℤ) - N = k := by push_cast; ring
    have e' : N + k - N = k := by omega
    rw [e, e', ite_eq_left (by simp)]
    by_cases h₂ : k ≤ x.length
    · have hl : lay (content x []) k = some (x.drop k).head? := by
        unfold lay content
        rw [ite_eq_left (by omega), Int.toNat_natCast, List.head?_drop]
        rcases Nat.lt_or_ge k x.length with h | h
        · rw [List.getElem?_append_left (by simpa using h)]; simp [h]
        · obtain rfl : k = x.length := by omega
          rw [List.getElem?_append_right (by simp)]; simp
      rw [hl, ite_eq_left (by simpa using h₂)]
      by_cases h₃ : k = 0
      · subst h₃; simp
      · rw [ite_eq_right (by simpa using h₃)]; simp [h₃]
    · have hl : lay (content x []) k = none := lay_first.mpr (by right; omega)
      rw [hl, ite_eq_right (by simpa using h₂)]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine or_congr Iff.rfl (and_congr ?_ Iff.rfl)
      omega
  · have hl : lay (content x []) ((j : ℤ) - N) = none := lay_first.mpr (by left; omega)
    rw [hl, ite_eq_right (by simpa using h₁)]
    simp only [decide_eq_true_eq]
    refine ⟨.inl, ?_⟩
    rintro (h | ⟨h, -⟩)
    · exact h
    · omega

lemma free_iff {j : ℕ} : free x (ones m) (ones N) (ones j) = true ↔ Free x m ((j : ℤ) - N) := by
  have hc : (cell (ones N) (ones j)).length = j - N := by simp [cell]
  unfold free Free
  rw [hc]
  simp only [List.length_replicate, List.length_append, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The second kind of clauses: the conditions for row `0`. -/
lemma sat_first (h : Describes τ N r) (hN : x.length + m + 1 ≤ N) {j : ℕ} (hj : j ≤ 2 * N) :
    Sat τ (firstClauses M x (ones m) (ones N) (ones j)) ↔ First x m (j - N) (r 0 j) ∧
      (Free x m (j - N) → r 0 j = void M → r 0 (j + 1) = void M) := by
  classical
  have n0 := fun a => lit_neg h (Nat.zero_le N) hj a
  refine sat_append.trans (and_congr ?_ ?_)
  · rw [sat_flatMap]
    constructor
    · intro H
      by_contra hc
      have := H (r 0 j) (mem_all _)
      rw [← okay_iff] at hc
      rw [ite_eq_right hc, sat_cons] at this
      obtain ⟨⟨l, hl, e⟩, -⟩ := this
      obtain rfl := List.mem_singleton.mp hl
      exact (n0 _).mp e rfl
    · intro H a _
      split_ifs with hc
      · exact sat_nil
      · refine sat_cons.mpr ⟨⟨_, List.mem_singleton_self _, (n0 a).mpr ?_⟩, sat_nil⟩
        rintro rfl
        exact hc (okay_iff _ |>.mpr H)
  · by_cases hf : Free x m ((j : ℤ) - N)
    · have hj' : j + 1 ≤ 2 * N := by unfold Free at hf; omega
      have n1 := fun a => lit_neg h (Nat.zero_le N) hj' a
      rw [ite_eq_left (free_iff.mpr hf), sat_flatMap]
      constructor
      · intro H _ hv
        by_contra hc
        have := H _ (mem_all (r 0 (j + 1)))
        rw [ite_eq_right hc, sat_cons] at this
        obtain ⟨⟨l, hl, e⟩, -⟩ := this
        rcases List.mem_pair.mp hl with rfl | rfl
        · exact (n0 _).mp e hv
        · exact (n1 _).mp e rfl
      · intro H b _
        split_ifs with hb
        · exact sat_nil
        · refine sat_cons.mpr ⟨?_, sat_nil⟩
          by_cases hv : r 0 j = void M
          · exact ⟨lit [] (true :: ones j) b false, by simp, (n1 b).mpr fun hc => hb (hc ▸ H hf hv)⟩
          · exact ⟨_, by simp, (n0 _).mpr hv⟩
    · rw [ite_eq_right (by rwa [free_iff])]
      exact iff_of_true sat_nil fun h => absurd h hf

/-- The third kind of clauses: each entry belongs to the three entries over it. -/
lemma sat_step (h : Describes τ N r) {i j : ℕ} (hi : i < N) (hj : j ≤ 2 * N) :
    Sat τ (stepClauses M (ones (2 * N + 1)) (ones i) (ones j)) ↔
      r (i + 1) j = window (before (r i) j) (r i j) (after N (r i) j) := by
  classical
  have key (a b c : Entry M) : Sat τ (windowClause (ones (2 * N + 1)) (ones i) (ones j) a b c) ↔
      (before (r i) j = a → r i j = b → after N (r i) j = c → r (i + 1) j = window a b c) := by
    have e₁ : (decide ((ones j).length ≤ 0)) = decide (j = 0) := by simp
    have e₂ : (decide ((ones (2 * N + 1)).length ≤ (true :: ones j).length)) =
        decide (j = 2 * N) := by
      simp only [List.length_cons, List.length_replicate, decide_eq_decide]; omega
    have p := lit_pos h (Nat.succ_le_of_lt hi) hj (window a b c)
    have n := lit_neg h hi.le hj b
    have ha : (∃ l ∈ (if decide (j = 0) then [] else [lit (ones i) (ones j).tail a false]),
        τ l.1 = l.2) ↔ j ≠ 0 ∧ before (r i) j ≠ a := by
      by_cases h0 : j = 0
      · simp [h0]
      · have t : (ones j).tail = ones (j - 1) := by simp
        simp only [h0, decide_false, Bool.false_eq_true, ite_false, List.mem_singleton,
          exists_eq_left, t, lit_neg h hi.le (show j - 1 ≤ 2 * N by omega) a, before]
        exact (and_iff_right h0).symm
    have hc : (∃ l ∈ (if decide (j = 2 * N) then [] else [lit (ones i) (true :: ones j) c false]),
        τ l.1 = l.2) ↔ j ≠ 2 * N ∧ after N (r i) j ≠ c := by
      by_cases h0 : j = 2 * N
      · simp [h0]
      · have t : true :: ones j = ones (j + 1) := by simp [ones, List.replicate_succ]
        simp only [h0, decide_false, Bool.false_eq_true, ite_false, List.mem_singleton,
          exists_eq_left, t, lit_neg h hi.le (show j + 1 ≤ 2 * N by omega) c, after]
        exact (and_iff_right h0).symm
    have t : true :: ones i = ones (i + 1) := by simp [ones, List.replicate_succ]
    unfold windowClause
    rw [e₁, e₂]
    split
    · rename_i hs
      refine iff_of_true sat_nil fun h₁ _ h₂ => ?_
      exfalso
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨h0, hs⟩ | ⟨h0, hs⟩
      · exact hs (by rw [← h₁, before, ite_eq_left h0])
      · exact hs (by rw [← h₂, after, ite_eq_left h0])
    · rename_i hs
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and,
        not_not] at hs
      rw [sat_cons, and_iff_left sat_nil]
      simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left,
        List.not_mem_nil, or_false, ha, hc, n]
      rw [t, p]
      have b0 : j = 0 → before (r i) j = a := fun h0 => by rw [before, ite_eq_left h0, hs.1 h0]
      have a0 : j = 2 * N → after N (r i) j = c := fun h0 => by rw [after, ite_eq_left h0, hs.2 h0]
      clear ha hc n p
      generalize (r (i + 1) j = window a b c) = D
      tauto
  unfold stepClauses
  simp only [sat_flatMap, key]
  exact ⟨fun H => H _ (mem_all _) _ (mem_all _) _ (mem_all _) rfl rfl rfl,
    fun H a _ b _ c _ h₁ h₂ h₃ => by rw [H, h₁, h₂, h₃]⟩

/-- The fourth kind: the last row contains the accepting state. -/
lemma sat_last (h : Describes τ N r) :
    (∃ l ∈ lastClause M (ones N) (ones (2 * N + 1)), τ l.1 = l.2) ↔
      ∃ j ≤ 2 * N, Accepts (r N j) := by
  classical
  simp only [lastClause, List.mem_flatMap, mem_units, List.mem_map, List.mem_filter,
    decide_eq_true_eq, List.length_replicate]
  constructor
  · rintro ⟨l, ⟨_, ⟨j, hj, rfl⟩, a, ⟨-, ha⟩, rfl⟩, e⟩
    exact ⟨j, by omega, by rwa [(lit_pos h le_rfl (by omega) a).mp e]⟩
  · rintro ⟨j, hj, ha⟩
    exact ⟨_, ⟨_, ⟨j, by omega, rfl⟩, _, ⟨mem_all _, ha⟩, rfl⟩, (lit_pos h le_rfl hj _).mpr rfl⟩

/-- **Step 3, first half.** The clauses can be made true exactly if there is a table that fulfils the
conditions. -/
theorem sat_iff_table (hN : x.length + m + 1 ≤ N) :
    (∃ τ, Sat τ (formula M x (ones m) (ones N) (ones (2 * N + 1)))) ↔
      ∃ r : ℕ → ℕ → Entry M, Good x m N r := by
  classical
  have t : true :: ones N = ones (N + 1) := by simp [ones, List.replicate_succ]
  have parts (τ : ℕ → Bool) : Sat τ (formula M x (ones m) (ones N) (ones (2 * N + 1))) ↔
      ∃ r : ℕ → ℕ → Entry M, Describes τ N r ∧ Good x m N r := by
    unfold formula
    simp only [sat_append, sat_flatMap, mem_units, sat_cons, and_iff_left (sat_nil (τ := τ)), t,
      List.length_replicate, forall_exists_index, and_imp,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      obtain ⟨r, hr⟩ := sat_place.mp fun i hi j hj => h₁ _ i hi rfl _ j hj rfl
      exact ⟨r, hr, fun j hj => ((sat_first hr hN hj).mp (h₂ _ j hj rfl)).1,
        fun j hj => ((sat_first hr hN hj).mp (h₂ _ j hj rfl)).2,
        fun i hi j hj => (sat_step hr hi hj).mp (h₃ _ i hi rfl _ j hj rfl), (sat_last hr).mp h₄⟩
    · rintro ⟨r, hr, G⟩
      refine ⟨?_, ?_, ?_, (sat_last hr).mpr G.last⟩
      · rintro _ i hi rfl _ j hj rfl
        exact sat_place.mpr ⟨r, hr⟩ i hi j hj
      · rintro _ j hj rfl
        exact (sat_first hr hN hj).mpr ⟨G.first j hj, G.blanks j hj⟩
      · rintro _ i hi rfl _ j hj rfl
        exact (sat_step hr hi hj).mpr (G.step i hi j hj)
  simp only [parts]
  refine ⟨fun ⟨_, r, _, G⟩ => ⟨r, G⟩, fun ⟨r, G⟩ => ?_⟩
  refine ⟨fun n => decide (∃ i j a, n = var (ones i) (ones j) (num a) ∧ r i j = a), r,
    fun i _ j _ a => ?_, G⟩
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i', j', a', e, h⟩
    obtain ⟨rfl, rfl, e'⟩ := var_inj e
    rw [h, num_inj e']
  · exact fun h => ⟨i, j, a, rfl, h⟩

/-- There are at most a constant times `(N + 1) (2 N + 1)` clauses. -/
theorem size_formula (M : Mono) : ∃ c, ∀ (x : Word) (m N : ℕ),
    (formula M x (ones m) (ones N) (ones (2 * N + 1))).length ≤ c * ((N + 1) * (2 * N + 1)) := by
  classical
  have bound {A B : Type} (l : List A) (f : A → List B) (c : ℕ) (h : ∀ a, (f a).length ≤ c) :
      (l.flatMap f).length ≤ l.length * c := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := h a; omega
  have lu (n : ℕ) : (units (ones n)).length = n := by simp [units]
  let e := (all M).length
  refine ⟨(1 + e * (e * 1)) + (e * 1 + e * 1) + e * (e * (e * 1)) + 1, fun x m N => ?_⟩
  have t : true :: ones N = ones (N + 1) := by simp [ones, List.replicate_succ]
  have h₁ (i j : Word) : (placeClauses M i j).length ≤ 1 + e * (e * 1) := by
    rw [placeClauses, List.length_cons, Nat.add_comm]
    gcongr
    exact bound _ _ _ fun a => bound _ _ _ fun b => by split_ifs <;> simp
  have h₂ (j : Word) : (firstClauses M x (ones m) (ones N) j).length ≤ e * 1 + e * 1 := by
    rw [firstClauses, List.length_append]
    gcongr
    · exact bound _ _ _ fun a => by split_ifs <;> simp
    · split_ifs
      · exact bound _ _ _ fun a => by split_ifs <;> simp
      · simp
  have h₃ (i j : Word) : (stepClauses M (ones (2 * N + 1)) i j).length ≤ e * (e * (e * 1)) :=
    bound _ _ _ fun a => bound _ _ _ fun b => bound _ _ _ fun c => by
      unfold windowClause; split_ifs <;> simp
  have a₁ := bound (units (ones (N + 1))) _ _ fun i =>
    bound (units (ones (2 * N + 1))) _ _ fun j => h₁ i j
  have a₂ := bound (units (ones (2 * N + 1))) _ _ h₂
  have a₃ := bound (units (ones N)) _ _ fun i =>
    bound (units (ones (2 * N + 1))) _ _ fun j => h₃ i j
  rw [lu, lu] at a₁ a₃
  rw [lu] at a₂
  rw [formula, t]
  simp only [List.length_append, List.length_singleton]
  refine (Nat.add_le_add a₁ (Nat.add_le_add a₂ (Nat.add_le_add_right a₃ 1))).trans ?_
  clear a₁ a₂ a₃ h₁ h₂ h₃
  generalize 1 + e * (e * 1) = c₁
  generalize e * 1 + e * 1 = c₂
  generalize e * (e * (e * 1)) = c₃
  have b₁ : (2 * N + 1) * c₂ ≤ (N + 1) * ((2 * N + 1) * c₂) := Nat.le_mul_of_pos_left _ (by omega)
  have b₂ : N * ((2 * N + 1) * c₃) ≤ (N + 1) * ((2 * N + 1) * c₃) := by gcongr; omega
  have b₃ : 1 ≤ (N + 1) * (2 * N + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc _ ≤ (N + 1) * ((2 * N + 1) * c₁) + ((N + 1) * ((2 * N + 1) * c₂) +
        ((N + 1) * ((2 * N + 1) * c₃) + (N + 1) * (2 * N + 1))) := by omega
    _ = _ := by ring

/-! ### The theorem -/

/-- SAT is in NP: the truth values are a certificate. -/
theorem sat_inNP : InNP satLang := by
  refine inNP_iff_poly.mpr ⟨fun q => CNFCertificateVerifier.checkPair (pair q.1 q.2), ?_, X,
    fun x => by simpa using mem_satLang_iff_exists_certificate x⟩
  have h := (Poly.ofPolyTime CNFCertificateVerifier.isPolyTime_checkPair).eq (.const [true])
  have h' : Poly CNFCertificateVerifier.checkPair := by
    convert h using 2 with y
    cases CNFCertificateVerifier.checkPair y <;> simp
  exact h'.comp (by fun_prop)

/-- Each problem in NP can be reduced to SAT: the word `x` is mapped to the clauses for the table. -/
theorem reduction {L : Language Bool} (hL : InNP L) : PolyTimeReducible L satLang := by
  obtain ⟨R, hR, p, hp⟩ := inNP_iff.mp hL
  obtain ⟨M, q, hM⟩ := exists_mono hR
  let Q : Polynomial ℕ := q.comp (X + p) + X + p + 1
  let F (x : Word) : Formula := formula M x (ones (p.eval x.length)) (ones (Q.eval x.length))
    (ones ((2 * Q + 1).eval x.length))
  refine reducible_iff_poly.mpr ⟨fun x => encodeCNF (F x), Poly.encodeCNF (poly_formula .id
    (Poly.clock p .id) (Poly.clock Q .id) (Poly.clock (2 * Q + 1) .id)), fun x => ?_⟩
  have eQ : Q.eval x.length =
      q.eval (x.length + p.eval x.length) + x.length + p.eval x.length + 1 := by simp [Q]
  have eW : (2 * Q + 1).eval x.length = 2 * Q.eval x.length + 1 := by simp
  have hN : x.length + p.eval x.length + 1 ≤ Q.eval x.length := by omega
  have sat : F x = formula M x (ones (p.eval x.length)) (ones (Q.eval x.length))
      (ones (2 * Q.eval x.length + 1)) := by simp only [F, eW]
  rw [encodeCNF_mem_satLang_iff, satisfiable_iff]
  simp only [models_cnfOfLists_iff]
  refine Iff.trans ?_ (Iff.trans (sat_iff_table (M := M) hN).symm (by rw [← sat]; exact Iff.rfl))
  rw [table_iff hN, hp]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  obtain ⟨b, hb, h⟩ := hM x w
  have le : q.eval (x.length + w.length) ≤ Q.eval x.length := by
    have := eval_mono q (Nat.add_le_add_left hw x.length); omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le le
  have stay : M.next (M.next^[q.eval (x.length + w.length)] (M.init x w)) =
      M.next^[q.eval (x.length + w.length)] (M.init x w) := by
    rw [Mono.next, ite_eq_left (by rw [hb]; rfl)]
  rw [hd, Nat.add_comm, iterate_add_apply, iterate_fixed stay, hb, ← h, Option.some.injEq]

/-- logic.complexity.cook-levin.proof. **SAT is NP-complete.** -/
theorem sat_complete : NPComplete satLang :=
  npComplete_iff.mpr ⟨sat_inNP, npHard_iff.mpr fun _ => reduction⟩

end Arche.Lessons.Complexity.CookLevin
