import Arche.Lessons.Complexity.NpFacts
import Arche.Lessons.Complexity.CookLevin
import TauCeti.Computability.SAT.ThreeSAT

/-!
# Three literals are enough

`satLang` and `kSatLang 3` are TauCeti's languages of codes of satisfiable formulas. The
reduction is its transducer `splitBits`; here it is shown that this transducer writes the chain
of the prose, and that the chain is equivalent to the long clause.
-/

namespace Arche.Lessons.Complexity.ThreeSat

open Function TauCeti.Computability TauCeti.Propositional TauCeti.Propositional.ThreeCNF
open Loops (Word)

/-- The chain for the truth values `l 1, …, l r` of the literals and `y 1, …, y (r - 3)` of the
new variables: `l₁ ∨ l₂ ∨ y₁`, then `¬yᵢ ∨ lᵢ₊₂ ∨ yᵢ₊₁`, and last `¬yᵣ₋₃ ∨ lᵣ₋₁ ∨ lᵣ`. -/
def Chain (r : ℕ) (l y : ℕ → Prop) : Prop :=
  (l 1 ∨ l 2 ∨ y 1) ∧ (∀ i, 1 ≤ i → i + 1 ≤ r - 3 → ¬ y i ∨ l (i + 2) ∨ y (i + 1)) ∧
    (¬ y (r - 3) ∨ l (r - 1) ∨ l r)

/-- Step 1. A clause with `r ≥ 4` literals is true if and only if there are truth values of the
new variables that make the chain true. -/
theorem chain_iff {r : ℕ} (hr : 4 ≤ r) (l : ℕ → Prop) :
    (∃ i, 1 ≤ i ∧ i ≤ r ∧ l i) ↔ ∃ y, Chain r l y := by
  constructor
  · rintro ⟨i, h₁, h₂, hi⟩
    -- the new variables `y j` with `j ≤ i - 2` are true
    refine ⟨fun j => j + 2 ≤ i, ?_, fun j hj hj' => ?_, ?_⟩
    · by_cases h : 3 ≤ i
      · exact .inr (.inr (by omega))
      · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        exacts [.inl hi, .inr (.inl hi)]
    · by_cases h : j + 2 ≤ i
      · by_cases h' : i = j + 2
        · exact .inr (.inl (h' ▸ hi))
        · exact .inr (.inr (by omega))
      · exact .inl h
    · by_cases h : r - 3 + 2 ≤ i
      · obtain rfl | rfl : i = r - 1 ∨ i = r := by omega
        exacts [.inr (.inl hi), .inr (.inr hi)]
      · exact .inl h
  · rintro ⟨y, h₁, h₂, h₃⟩
    by_contra hno
    push Not at hno
    -- all `y j` are forced to be true, one after the other
    have force : ∀ j, 1 ≤ j → j ≤ r - 3 → y j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        intro _
        exact (h₁.resolve_left (hno 1 le_rfl (by omega))).resolve_left
          (hno 2 (by omega) (by omega))
      | succ j hj ih =>
        intro hle
        exact ((h₂ j hj hle).resolve_left (not_not.mpr (ih (by omega)))).resolve_left
          (hno (j + 2) (by omega) (by omega))
    exact (h₃.resolve_left (not_not.mpr (force _ (by omega) le_rfl))).elim
      (hno (r - 1) (by omega) (by omega)) (hno r (by omega) le_rfl)

/-! ### The transducer writes this chain -/

/-- Some literal of the clause is true. -/
def True' (σ : ℕ → Bool) (C : List Lit) : Prop := ∃ l ∈ C, σ l.1 = l.2

@[simp] lemma true_nil (σ : ℕ → Bool) : ¬ True' σ [] := by simp [True']
@[simp] lemma true_cons (σ : ℕ → Bool) (l : Lit) (C : List Lit) :
    True' σ (l :: C) ↔ σ l.1 = l.2 ∨ True' σ C :=
  ⟨fun ⟨m, hm, h⟩ => (List.mem_cons.mp hm).elim (fun e => .inl (e ▸ h)) fun hm => .inr ⟨m, hm, h⟩,
    fun h => h.elim (fun h => ⟨l, by simp, h⟩) fun ⟨m, hm, h⟩ => ⟨m, by simp [hm], h⟩⟩

/-- The truth of the literal in the place `i ≥ 1` of a clause. -/
def lit (τ : ℕ → Bool) (C : List Lit) (i : ℕ) : Prop := ∃ l, C[i - 1]? = some l ∧ τ l.1 = l.2

lemma true_iff_lit (τ : ℕ → Bool) (C : List Lit) :
    True' τ C ↔ ∃ i, 1 ≤ i ∧ i ≤ C.length ∧ lit τ C i := by
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact ⟨i + 1, by omega, by omega, _, by simp [hi], h⟩
  · rintro ⟨i, -, -, l, hl, h⟩
    exact ⟨l, List.mem_of_getElem? hl, h⟩

/-- An assignment of the old variables and one of the new variables. -/
noncomputable def join (τ y : ℕ → Bool) : ℕ → Bool :=
  extend (Sum.elim originalNumber auxNumber) (Sum.elim τ y) fun _ => false

private lemma join_inj : Injective (Sum.elim originalNumber auxNumber) :=
  originalNumber_injective.sumElim auxNumber_injective originalNumber_ne_auxNumber

@[simp] lemma join_old (τ y : ℕ → Bool) (v : ℕ) : join τ y (originalNumber v) = τ v :=
  join_inj.extend_apply (Sum.elim τ y) _ (.inl v)
@[simp] lemma join_new (τ y : ℕ → Bool) (k : ℕ) : join τ y (auxNumber k) = y k :=
  join_inj.extend_apply (Sum.elim τ y) _ (.inr k)

private lemma tail_iff (τ y : ℕ → Bool) (k : ℕ) (a b : Lit) (C : List Lit) (m : ℕ)
    (hC : C.length = m + 2) :
    (∀ D ∈ splitTail originalNumber auxNumber k a b C, True' (join τ y) D) ↔
      (join τ y a.1 = a.2 ∨ join τ y b.1 = b.2 ∨ y k = true) ∧
      (∀ i < m, ¬ y (k + i) = true ∨ lit τ C (i + 1) ∨ y (k + i + 1) = true) ∧
      (¬ y (k + m) = true ∨ lit τ C (m + 1) ∨ lit τ C (m + 2)) := by
  induction m generalizing k a b C with
  | zero =>
    match C, hC with
    | [c, d], _ => simp [lit]
  | succ m ih =>
    match C, hC with
    | c :: d :: C, hC =>
      have hlen : (d :: C).length = m + 2 := by simpa using hC
      have shift (i : ℕ) : lit τ (c :: d :: C) (i + 1 + 1) ↔ lit τ (d :: C) (i + 1) := by
        simp [lit]
      rw [splitTail_cons_cons, List.forall_mem_cons, ih (k + 1) _ _ _ hlen]
      have first : (∀ i < m + 1, ¬ y (k + i) = true ∨ lit τ (c :: d :: C) (i + 1) ∨
          y (k + i + 1) = true) ↔ (¬ y k = true ∨ τ c.1 = c.2 ∨ y (k + 1) = true) ∧
          ∀ i < m, ¬ y (k + 1 + i) = true ∨ lit τ (d :: C) (i + 1) ∨ y (k + 1 + i + 1) = true := by
        constructor
        · intro h
          refine ⟨by simpa [lit] using h 0 (by omega), fun i hi => ?_⟩
          have := h (i + 1) (by omega)
          rwa [shift, show k + (i + 1) = k + 1 + i by omega] at this
        · rintro ⟨h₀, h⟩ i hi
          cases i with
          | zero => simpa [lit] using h₀
          | succ i =>
            have := h i (by omega)
            rwa [shift, show k + (i + 1) = k + 1 + i by omega]
      rw [first, shift, show m + 1 + 2 = (m + 1) + 1 + 1 from rfl, shift,
        show k + (m + 1) = k + 1 + m by omega]
      simp [and_assoc]

/-- For a clause with at least four literals the clauses that the transducer writes are exactly
those of the chain, with the new variables `y₁, y₂, …` in the places `k, k + 1, …`. -/
theorem split_iff_chain (τ y : ℕ → Bool) (k : ℕ) (C : List Lit) (hC : 4 ≤ C.length) :
    (∀ D ∈ splitClause originalNumber auxNumber k C, True' (join τ y) D) ↔
      Chain C.length (lit τ C) fun j => y (k + (j - 1)) = true := by
  match C, hC with
  | a :: b :: C, hC =>
    obtain ⟨m, hm⟩ : ∃ m, C.length = m + 2 := ⟨C.length - 2, by simp at hC; omega⟩
    have shift (i : ℕ) : lit τ (a :: b :: C) (i + 3) ↔ lit τ C (i + 1) := by simp [lit]
    have hr : (a :: b :: C).length = m + 4 := by simp [hm]
    rw [splitClause_cons_cons, tail_iff τ y k _ _ C m hm, hr, Chain]
    have e₁ : lit τ (a :: b :: C) 1 ↔ τ a.1 = a.2 := by simp [lit]
    have e₂ : lit τ (a :: b :: C) 2 ↔ τ b.1 = b.2 := by simp [lit]
    refine and_congr (by simp [e₁, e₂]) (and_congr ?_ ?_)
    · constructor
      · intro h i hi hi'
        obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have := h i (by omega)
        rwa [← shift] at this
      · intro h i hi
        have := h (i + 1) (by omega) (by omega)
        rw [← shift]
        exact this
    · rw [show m + 4 - 3 = m + 1 by omega, show m + 4 - 1 = m + 3 by omega, shift,
        show m + 4 = (m + 1) + 3 by omega, shift]
      simp

/-- Short clauses are kept. -/
lemma split_short (τ y : ℕ → Bool) (k : ℕ) (C : List Lit) (hC : C.length < 4) :
    (∀ D ∈ splitClause originalNumber auxNumber k C, True' (join τ y) D) ↔ True' τ C := by
  match C, hC with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp

/-- The truth of the new clauses depends only on the variables that belong to the chain. -/
lemma split_congr (τ y y' : ℕ → Bool) (k : ℕ) (C : List Lit)
    (h : ∀ j, k ≤ j → j < k + (C.length - 3) → y j = y' j) :
    (∀ D ∈ splitClause originalNumber auxNumber k C, True' (join τ y) D) ↔
      ∀ D ∈ splitClause originalNumber auxNumber k C, True' (join τ y') D := by
  by_cases hC : 4 ≤ C.length
  · rw [split_iff_chain _ _ _ _ hC, split_iff_chain _ _ _ _ hC, Chain, Chain]
    refine and_congr (by rw [h _ (by omega) (by omega)]) (and_congr ?_
      (by rw [h _ (by omega) (by omega)]))
    refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hi' => ?_
    rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]
  · rw [split_short _ _ _ _ (by omega), split_short _ _ _ _ (by omega)]

lemma split_iff (τ : ℕ → Bool) (k : ℕ) (C : List Lit) : True' τ C ↔
    ∃ y, ∀ D ∈ splitClause originalNumber auxNumber k C, True' (join τ y) D := by
  classical
  by_cases hC : 4 ≤ C.length
  · rw [true_iff_lit, chain_iff hC]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨fun j => decide (y (j - k + 1)), (split_iff_chain _ _ _ _ hC).mpr ?_⟩
      have e (j : ℕ) (hj : 1 ≤ j) : k + (j - 1) - k + 1 = j := by omega
      obtain ⟨h₁, h₂, h₃⟩ := hy
      refine ⟨by simpa using h₁, fun i hi hi' => ?_, ?_⟩
      · simpa only [decide_eq_true_eq, e i hi, e (i + 1) (by omega)] using h₂ i hi hi'
      · simpa only [decide_eq_true_eq, e (C.length - 3) (by omega)] using h₃
    · rintro ⟨y, hy⟩
      exact ⟨_, (split_iff_chain _ _ _ _ hC).mp hy⟩
  · simp [split_short _ _ _ _ (show C.length < 4 by omega)]

/-- All long clauses are replaced, with new variables for each. -/
theorem formula_iff (τ : ℕ → Bool) (F : Formula) (k : ℕ) : (∀ C ∈ F, True' τ C) ↔
    ∃ y, ∀ D ∈ splitFormula originalNumber auxNumber k F, True' (join τ y) D := by
  have congr (F : Formula) : ∀ (k : ℕ) (y y' : ℕ → Bool), (∀ j, k ≤ j → y j = y' j) →
      (∀ D ∈ splitFormula originalNumber auxNumber k F, True' (join τ y) D) →
      ∀ D ∈ splitFormula originalNumber auxNumber k F, True' (join τ y') D := by
    induction F with
    | nil => simp
    | cons C F ih =>
      intro k y y' h
      rw [splitFormula_cons, List.forall_mem_append, List.forall_mem_append]
      exact And.imp (split_congr τ y y' k C fun j hj _ => h j hj).mp
        (ih _ y y' fun j hj => h j (by omega))
  induction F generalizing k with
  | nil => simp
  | cons C F ih =>
    simp only [splitFormula_cons, List.forall_mem_append, List.forall_mem_cons]
    refine (and_congr (split_iff τ k C) (ih (k + (C.length - 3)))).trans ?_
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩
      refine ⟨fun j => if j < k + (C.length - 3) then y j else y' j,
        (split_congr τ y _ k C fun j _ hj => by simp [hj]).mp hy,
        congr F _ y' _ (fun j hj => by simp [Nat.not_lt.mpr hj]) hy'⟩
    · rintro ⟨y, h, h'⟩
      exact ⟨⟨y, h⟩, ⟨y, h'⟩⟩

theorem satisfiable_iff_split (F : Formula) :
    Satisfiable (cnfOfLists F : Set (Clause ℕ)) ↔ Satisfiable
      (cnfOfLists (splitFormula originalNumber auxNumber 0 F) : Set (Clause ℕ)) := by
  simp only [satisfiable_iff, models_cnfOfLists_iff]
  constructor
  · rintro ⟨τ, h⟩
    obtain ⟨y, hy⟩ := (formula_iff τ F 0).mp h
    exact ⟨_, hy⟩
  · rintro ⟨σ, h⟩
    refine ⟨fun v => σ (originalNumber v), (formula_iff (fun v => σ (originalNumber v)) F 0).mpr ⟨fun k => σ (auxNumber k), ?_⟩⟩
    -- all variables of the new formula are old or new ones
    let R := Set.range (Sum.elim originalNumber auxNumber)
    have old (c : Lit) : (Prod.map originalNumber id c : Lit).1 ∈ R := ⟨.inl c.1, rfl⟩
    have new (k : ℕ) (b : Bool) : ((auxNumber k, b) : Lit).1 ∈ R := ⟨.inr k, rfl⟩
    have vars (C : List Lit) : ∀ (k : ℕ) (a b : Lit), a.1 ∈ R → b.1 ∈ R →
        ∀ D ∈ splitTail originalNumber auxNumber k a b C, ∀ l ∈ D, l.1 ∈ R := by
      induction C with
      | nil =>
        intro k a b ha hb
        simp only [splitTail_nil, List.forall_mem_cons]
        exact ⟨⟨ha, hb, by simp⟩, by simp⟩
      | cons c C ih =>
        intro k a b ha hb
        cases C with
        | nil =>
          simp only [splitTail_singleton, List.forall_mem_cons]
          exact ⟨⟨ha, hb, old c, by simp⟩, by simp⟩
        | cons d C =>
          simp only [splitTail_cons_cons, List.forall_mem_cons]
          exact ⟨⟨ha, hb, new k true, by simp⟩, ih (k + 1) _ _ (new k false) (old c)⟩
    have all (F : Formula) : ∀ k, ∀ D ∈ splitFormula originalNumber auxNumber k F, ∀ l ∈ D,
        l.1 ∈ R := by
      induction F with
      | nil => simp
      | cons C F ih =>
        intro k
        rw [splitFormula_cons, List.forall_mem_append]
        refine ⟨?_, ih _⟩
        match C with
        | [] => simp
        | [a] =>
          simp only [splitClause_singleton, List.forall_mem_cons]
          exact ⟨⟨old a, by simp⟩, by simp⟩
        | a :: b :: C => exact vars C k _ _ (old a) (old b)
    intro D hD
    obtain ⟨l, hl, e⟩ := h D hD
    refine ⟨l, hl, ?_⟩
    rcases all F 0 D hD l hl with ⟨v | k, hv⟩
    · rw [← hv] at e ⊢; simpa using e
    · rw [← hv] at e ⊢; simpa using e

/-! ### The theorem -/

/-- Replacing the long clauses is a reduction of SAT to 3-SAT. -/
theorem reduction : PolyTimeReducible satLang (kSatLang 3) := by
  refine polyTimeReducible_iff.mpr ⟨splitBits, isPolyTime_splitBits, fun x => ?_⟩
  by_cases h : x ∈ Set.range encodeCNF
  · obtain ⟨F, rfl⟩ := h
    rw [splitBits_encodeCNF, encodeCNF_mem_satLang_iff, encodeCNF_mem_kSatLang_iff,
      satisfiable_iff_split]
    refine (and_iff_right fun C hC => ?_).symm
    obtain ⟨D, hD, rfl⟩ := mem_cnfOfLists_iff.mp hC
    exact D.toFinset_card_le.trans (length_le_three_of_mem_splitFormula _ _ 0 F D hD)
  · rw [splitBits_of_notMem_range h]
    exact iff_of_false (notMem_satLang_of_notMem_range h) (nil_notMem_kSatLang 3)

/-- 3-SAT is in NP: the certificates are those of SAT, and the width of the clauses is checked. -/
theorem inNP (k : ℕ) : InNP (kSatLang k) := by
  obtain ⟨d, hd, p, e⟩ := inNP_iff_poly.mp satLang_inNP
  have hw : Poly fun q : Word × Word => (parse q.1).elim false (narrow k) :=
    Poly.optElim (by fun_prop) (.const _) (s := fun _ F => narrow k F)
      (Poly.narrow k (by fun_prop))
  refine inNP_iff_poly.mpr ⟨fun q => d q && (parse q.1).elim false (narrow k), hd.and hw, p,
    fun x => ?_⟩
  have key : x ∈ kSatLang k ↔ x ∈ satLang ∧ (parse x).elim false (narrow k) = true := by
    rw [mem_kSatLang_iff, mem_satLang_iff]
    constructor
    · rintro ⟨F, rfl, hF, hs⟩
      exact ⟨⟨F, rfl, hs⟩, by simpa [narrow_iff] using hF⟩
    · rintro ⟨⟨F, rfl, hs⟩, h⟩
      exact ⟨F, rfl, (narrow_iff k F).mp (by simpa using h), hs⟩
  rw [key, e]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨w, hw, h⟩, h'⟩; exact ⟨w, hw, h, h'⟩
  · rintro ⟨w, hw, h, h'⟩; exact ⟨⟨w, hw, h⟩, h'⟩

/-- logic.complexity.three-sat.proof. 3-SAT is NP-complete. -/
theorem threeSat_complete : NPComplete (kSatLang 3) :=
  NpFacts.complete_of_reducible CookLevin.sat_complete (inNP 3) reduction

end Arche.Lessons.Complexity.ThreeSat
