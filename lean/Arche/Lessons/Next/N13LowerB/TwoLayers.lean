import Arche.Lessons.Next.N13LowerB.TwoLayersLower
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Wide circuits for the parity with two and with three layers. -/

namespace Arche.Lessons.Next.N13LowerB.TwoLayers

open Finset Arche.Lessons.LowerBounds.WideCircuit TwoLayersLower

variable {n m : ℕ}

/-! ### One more layer -/

/-- The same entry behind a longer list. -/
def lift {m' : ℕ} (φ : Fin m ↪ Fin m') : Entry n m → Entry n m'
  | .var i => .var i
  | .const b => .const b
  | .neg u => .neg (φ u)
  | .conj U => .conj (U.map φ)
  | .disj U => .disj (U.map φ)

theorem lift_val {m' : ℕ} (φ : Fin m ↪ Fin m') (e : Entry n m) (x : Cube n) {v : Fin m → Bool}
    {v' : Fin m' → Bool} (h : ∀ i, v' (φ i) = v i) : (lift φ e).val x v' = e.val x v := by
  cases e <;> simp [lift, Entry.val, h]

theorem lift_depth {m' : ℕ} (φ : Fin m ↪ Fin m') (e : Entry n m) {δ : Fin m → ℕ}
    {δ' : Fin m' → ℕ} (h : ∀ i, δ' (φ i) = δ i) : (lift φ e).depth δ' = e.depth δ := by
  have : δ' ∘ φ = δ := funext h
  cases e <;> simp [lift, Entry.depth, h, Finset.sup_map, this]

theorem lift_gates {m' : ℕ} (φ : Fin m ↪ Fin m') (e : Entry n m) :
    (lift φ e).gates = e.gates := by cases e <;> rfl

/-- `t` new entries that refer only to the entries of `c`. -/
theorem layerFin (c : Wide n m) (t : ℕ) (E : Fin t → Entry n m) :
    ∃ d : Wide n (m + t), (∀ x i, d.val x (Fin.castAdd t i) = c.val x i) ∧
      (∀ i, d.depths (Fin.castAdd t i) = c.depths i) ∧
      (∀ x j, d.val x (Fin.natAdd m j) = (E j).val x (c.val x)) ∧
      (∀ j, d.depths (Fin.natAdd m j) = (E j).depth c.depths) ∧
      d.size = c.size + ∑ j, (E j).gates := by
  induction t with
  | zero => exact ⟨c, fun _ _ => rfl, fun _ => rfl, fun _ j => j.elim0, fun j => j.elim0, by simp⟩
  | succ t ih =>
    obtain ⟨d, h1, h2, h3, h4, h5⟩ := ih fun j => E j.castSucc
    refine ⟨d.snoc (lift (Fin.castAddEmb t) (E (Fin.last t))), fun x i => ?_, fun i => ?_,
      fun x j => ?_, fun j => ?_, ?_⟩
    · exact (val_snoc_castSucc d _ x (Fin.castAdd t i)).trans (h1 x i)
    · exact (depths_snoc_castSucc d _ (Fin.castAdd t i)).trans (h2 i)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · exact (val_snoc_last d _ x).trans (lift_val _ _ x (h1 x))
      · exact (val_snoc_castSucc d _ x (Fin.natAdd m j)).trans (h3 x j)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · exact (depths_snoc_last d _).trans (lift_depth _ _ h2)
      · exact (depths_snoc_castSucc d _ (Fin.natAdd m j)).trans (h4 j)
    · change d.size + (lift _ _).gates = _
      rw [h5, lift_gates, Fin.sum_univ_castSucc, add_assoc]

/-- One new entry for each element of a finite type `T`. -/
theorem layer (c : Wide n m) (T : Type) [Fintype T] (E : T → Entry n m) :
    ∃ (m' : ℕ) (d : Wide n m') (old : Fin m → Fin m') (new : T → Fin m'),
      (∀ x i, d.val x (old i) = c.val x i) ∧ (∀ i, d.depths (old i) = c.depths i) ∧
      (∀ x j, d.val x (new j) = (E j).val x (c.val x)) ∧
      (∀ j, d.depths (new j) = (E j).depth c.depths) ∧
      d.size = c.size + ∑ j, (E j).gates ∧ ∀ i, (∃ j, i = old j) ∨ ∃ j, i = new j := by
  let e := Fintype.equivFin T
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := layerFin c (Fintype.card T) fun j => E (e.symm j)
  refine ⟨_, d, Fin.castAdd _, fun j => Fin.natAdd m (e j), h1, h2, fun x j => by simp [h3],
    fun j => by simp [h4], ?_, fun i => ?_⟩
  · rw [h5, Equiv.sum_comp e.symm fun j => (E j).gates]
  · refine Fin.addCases (fun i => .inl ⟨i, rfl⟩) (fun j => .inr ⟨e.symm j, by simp⟩) i

/-- A list without gates that contains the literals: `lit i b` is `1` if `x_i = b`. -/
theorem literals (n : ℕ) : ∃ (m : ℕ) (c : Wide n m) (lit : Fin n → Bool → Fin m),
    (∀ x i b, c.val x (lit i b) = decide (x i = b)) ∧ (∀ i, c.depths i = 0) ∧ c.size = 0 := by
  obtain ⟨m, c, o, v, -, -, h3, h4, h5, h6⟩ := layer (.nil : Wide n 0) (Fin n) .var
  obtain ⟨m', c', o', v', g1, g2, g3, g4, g5, g6⟩ := layer c (Fin n) fun i => .neg (v i)
  have d0 : ∀ i, c.depths i = 0 := fun i => by
    rcases h6 i with ⟨j, _⟩ | ⟨j, rfl⟩
    · exact j.elim0
    · exact h4 j
  refine ⟨m', c', fun i b => if b then o' (v i) else v' i, fun x i b => ?_, fun i => ?_, ?_⟩
  · cases b
    · simp [g3, h3, Entry.val]
    · simp [g1, h3, Entry.val]
  · rcases g6 i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [g2, d0]
    · rw [g4]; exact d0 _
  · rw [g5, h5]; simp [Entry.gates, Wide.size]

/-- The words with an odd number of ones. -/
abbrev OddWord (k : ℕ) := {a : Cube k // parity k a = true}

theorem card_oddWord {k : ℕ} (hk : 1 ≤ k) : Fintype.card (OddWord k) = 2 ^ (k - 1) := by
  rw [Fintype.card_subtype]
  exact card_alternating hk alternating_parity

/-- Step 4. One conjunction for each input with an odd number of ones, and their disjunction. -/
theorem step4 (hn : 2 ≤ n) : ∃ (m : ℕ) (c : Wide n (m + 1)), c.Computes (parity n) ∧
    c.depth ≤ 2 ∧ c.size = 2 ^ (n - 1) + 1 := by
  obtain ⟨m, c, lit, h1, h2, h3⟩ := literals n
  obtain ⟨m', d, o, v, g1, g2, g3, g4, g5, g6⟩ :=
    layer c (OddWord n) fun a => .conj (univ.image fun i => lit i (a.1 i))
  have dep : ∀ i, d.depths i ≤ 1 := fun i => by
    rcases g6 i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [g2, h2]; omega
    · rw [g4]; simp [Entry.depth, h2]
  refine ⟨m', d.snoc (.disj (univ.image v)), fun x => ?_, (depth_le_iff _ _).2 fun i => ?_, ?_⟩
  · have key : ∀ a : OddWord n, d.val x (v a) = true ↔ x = a.1 := fun a => by
      simp [g3, Entry.val, h1, funext_iff]
    rw [val_snoc_last, Entry.val, Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
      rw [(key a).1 h]; exact a.2
    · exact fun h => ⟨v ⟨x, h⟩, Finset.mem_image_of_mem _ (mem_univ _), (key _).2 rfl⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [depths_snoc_last]
      exact Nat.succ_le_succ (Finset.sup_le fun u _ => dep u)
    · rw [depths_snoc_castSucc]; exact (dep i).trans (by omega)
  · rw [Wide.size, g5, h3]
    simp only [Entry.gates, Finset.sum_const, card_univ, smul_eq_mul, mul_one, zero_add]
    rw [card_oddWord (by omega)]

/-- The parity of the parities of the blocks is the parity. -/
theorem parity_blocks {k : ℕ} (e : Fin k × Fin k ≃ Fin n) (x : Cube n) :
    parity k (fun i => parity k fun j => x (e (i, j))) = parity n x := by
  have h : ones x = ∑ i : Fin k, ones fun j => x (e (i, j)) := by
    simp only [ones, Finset.card_filter]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  unfold parity
  rw [h, decide_eq_decide, Finset.odd_sum_iff_odd_card_odd]
  simp [ones]

/-- Step 5. Three layers for `k²` variables in `k` blocks: the clauses "block `i` is not `b`", a
conjunction for each list `p` of parities with an odd sum, and their disjunction. -/
theorem step5 {k : ℕ} (hk : 1 ≤ k) (e : Fin k × Fin k ≃ Fin n) :
    ∃ (m : ℕ) (c : Wide n (m + 1)), c.Computes (parity n) ∧
      c.depth ≤ 3 ∧ c.size = k * 2 ^ k + 2 ^ (k - 1) + 1 := by
  obtain ⟨m, c, lit, h1, h2, h3⟩ := literals n
  -- the first layer
  obtain ⟨m₁, c₁, o₁, v₁, g1, g2, g3, g4, g5, g6⟩ :=
    layer c (Fin k × Cube k) fun q => .disj (univ.image fun j => lit (e (q.1, j)) (!q.2 j))
  -- the second layer
  obtain ⟨m₂, c₂, o₂, v₂, f1, f2, f3, f4, f5, f6⟩ :=
    layer c₁ (OddWord k) fun p => .conj ((univ.filter fun q : Fin k × Cube k =>
      parity k q.2 = !p.1 q.1).image v₁)
  have dep₁ : ∀ i, c₁.depths i ≤ 1 := fun i => by
    rcases g6 i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [g2, h2]; omega
    · rw [g4]; simp [Entry.depth, h2]
  have dep₂ : ∀ i, c₂.depths i ≤ 2 := fun i => by
    rcases f6 i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [f2]; exact (dep₁ j).trans (by omega)
    · rw [f4]; exact Nat.succ_le_succ (Finset.sup_le fun u _ => dep₁ u)
  refine ⟨m₂, c₂.snoc (.disj (univ.image v₂)), fun x => ?_, (depth_le_iff _ _).2 fun i => ?_, ?_⟩
  · have clause : ∀ q : Fin k × Cube k,
        c₁.val x (v₁ q) = true ↔ (fun j => x (e (q.1, j))) ≠ q.2 := fun q => by
      simp [g3, Entry.val, h1, funext_iff, Bool.eq_not]
    have list : ∀ p : OddWord k,
        c₂.val x (v₂ p) = true ↔ (fun i => parity k fun j => x (e (i, j))) = p.1 := fun p => by
      rw [f3, Entry.val, decide_eq_true_eq]
      constructor
      · intro h
        funext i
        by_contra hne
        exact (clause (i, fun j => x (e (i, j)))).1 (h _ (Finset.mem_image_of_mem _
          (mem_filter.2 ⟨mem_univ _, Bool.eq_not.2 hne⟩))) rfl
      · intro h u hu
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hu
        refine (clause q).2 fun e' => ?_
        have h1 := (mem_filter.1 hq).2
        rw [← h, ← e'] at h1
        simp at h1
    rw [val_snoc_last, Entry.val, Bool.eq_iff_iff, decide_eq_true_eq, ← parity_blocks e]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hu
      rw [(list p).1 h]; exact p.2
    · exact fun h => ⟨v₂ ⟨_, h⟩, Finset.mem_image_of_mem _ (mem_univ _), (list _).2 rfl⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [depths_snoc_last]
      exact Nat.succ_le_succ (Finset.sup_le fun u _ => dep₂ u)
    · rw [depths_snoc_castSucc]; exact (dep₂ i).trans (by omega)
  · rw [Wide.size, f5, g5, h3]
    simp only [Entry.gates, Finset.sum_const, card_univ, smul_eq_mul, mul_one, zero_add]
    rw [card_oddWord hk]
    simp [Cube]

/-- `logic.lower-bounds.two-layers.proof`. (a) For `n ≥ 2` each wide circuit of a depth of at most
`2` for the parity of `n` bits has at least `2^(n-1) + 1` gates, and one has exactly this number.
(b) For `k ≥ 1` there is one of a depth of at most `3` with `k 2^k + 2^(k-1) + 1` gates for `k²`
bits. For `100` bits the numbers are `2^99 + 1`, with `30` digits, and `10753`. -/
theorem two_layers :
    (∀ n : ℕ, 2 ≤ n →
      (∀ (m : ℕ) (c : Wide n (m + 1)), c.Computes (parity n) → c.depth ≤ 2 →
        2 ^ (n - 1) + 1 ≤ c.size) ∧
      ∃ (m : ℕ) (c : Wide n (m + 1)), c.Computes (parity n) ∧ c.depth ≤ 2 ∧
        c.size = 2 ^ (n - 1) + 1) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ (m : ℕ) (c : Wide (k ^ 2) (m + 1)), c.Computes (parity (k ^ 2)) ∧
      c.depth ≤ 3 ∧ c.size = k * 2 ^ k + 2 ^ (k - 1) + 1) ∧
    (100 = 10 ^ 2 ∧ (Nat.digits 10 (2 ^ (100 - 1) + 1)).length = 30 ∧
      10 * 2 ^ 10 + 2 ^ (10 - 1) + 1 = 10753) :=
  ⟨fun _ hn => ⟨fun _ c hc hd => lower hn c hc hd, step4 hn⟩,
    fun k hk => step5 hk (finProdFinEquiv.trans (finCongr (sq k).symm)), by norm_num, by norm_num,
    by norm_num⟩

end Arche.Lessons.Next.N13LowerB.TwoLayers
