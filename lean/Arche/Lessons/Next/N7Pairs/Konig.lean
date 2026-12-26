import Arche.Lessons.Matchings.Konig

/-! Blocks of unmarked squares, burnt squares, and matchings that cannot be extended. -/

namespace Arche.Lessons.Next.N7Pairs.Konig
open Finset Matchings.Konig

/-! ## A block that stops the rooks

`Match E M` says that the squares in `M` are marked and lie in different rows and columns. -/

/-- There are no `n` marked squares in different rows and different columns. -/
def Stopped {n : ℕ} (E : Fin n → Fin n → Prop) : Prop := ¬ ∃ M, Match E M ∧ M.card = n

/-- No square in the rows `R` and the columns `S` is marked, and `r + s = n + 1`. -/
def Block {n : ℕ} (E : Fin n → Fin n → Prop) (R S : Finset (Fin n)) : Prop :=
  R.card + S.card = n + 1 ∧ ∀ i ∈ R, ∀ j ∈ S, ¬ E i j

lemma Match.sub {A B : Type} {E : A → B → Prop} {M N : Edges A B} (h : Match E M) (s : N ⊆ M) :
    Match E N :=
  ⟨fun p hp => h.1 p (s hp), h.2.1.mono (coe_subset.mpr s), h.2.2.mono (coe_subset.mpr s)⟩

/-- If no `k` edges are independent, then fewer than `k` rows and columns contain all edges. -/
lemma small_cover {A B : Type} [Fintype A] [Fintype B] (E : A → B → Prop) {k : ℕ}
    (h : ¬ ∃ M, Match E M ∧ M.card = k) : ∃ L R, Cover E L R ∧ L.card + R.card < k := by
  obtain ⟨M, L, R, m, c, eq, -, -⟩ := byHall E
  refine ⟨L, R, c, ?_⟩
  by_contra big
  obtain ⟨N, sub, size⟩ := exists_subset_card_eq (show k ≤ M.card by omega)
  exact h ⟨N, Match.sub m sub, size⟩

/-- Step 1 -/
lemma block_of_stopped {n : ℕ} {E : Fin n → Fin n → Prop} (h : Stopped E) :
    ∃ R S, Block E R S := by
  obtain ⟨L, R, c, lt⟩ := small_cover E h
  -- further rows or columns
  obtain ⟨C, sub, -, size⟩ := exists_subsuperset_card_eq (subset_univ (L.disjSum R))
    (n := n - 1) (by rw [card_disjSum]; omega) (by simp; omega)
  refine ⟨Cᶜ.toLeft, Cᶜ.toRight, ?_, fun i hi j hj e => ?_⟩
  · rw [card_toLeft_add_card_toRight, card_compl, size]
    simp
    omega
  · rw [mem_toLeft, mem_compl] at hi
    rw [mem_toRight, mem_compl] at hj
    rcases c i j e with k | k
    · exact hi (sub (inl_mem_disjSum.mpr k))
    · exact hj (sub (inr_mem_disjSum.mpr k))

/-- Step 2 -/
lemma stopped_of_block {n : ℕ} {E : Fin n → Fin n → Prop} {R S : Finset (Fin n)}
    (h : Block E R S) : Stopped E := by
  rintro ⟨M, m, size⟩
  have c : Cover E Rᶜ Sᶜ := by
    intro i j e
    by_contra no
    simp only [mem_compl, not_or, not_not] at no
    exact h.2 i no.1 j no.2 e
  have bound := weak m c
  have r := card_le_univ R
  have s := card_le_univ S
  have sum := h.1
  rw [card_compl, card_compl] at bound
  simp only [Fintype.card_fin] at *
  omega

/-- comb.pairs.zero-block.proof. The equivalence, then the two remarks: a block has at least one row
and one column, and a block of zeros in a matrix makes each product of the determinant zero. -/
theorem zeroBlock {n : ℕ} (_ : 1 ≤ n) :
    (∀ E : Fin n → Fin n → Prop, Stopped E ↔ ∃ R S, Block E R S) ∧
    (∀ (E : Fin n → Fin n → Prop) (R S), Block E R S → 1 ≤ R.card ∧ 1 ≤ S.card) ∧
    (∀ (F : Type*) [Field F] (A : Matrix (Fin n) (Fin n) F) (R S),
      Block (fun i j => A i j ≠ 0) R S →
      (∀ σ : Equiv.Perm (Fin n), ∃ i, A (σ i) i = 0) ∧ A.det = 0) := by
  refine ⟨fun E => ⟨block_of_stopped, fun ⟨R, S, h⟩ => stopped_of_block h⟩, ?_, ?_⟩
  · intro E R S h
    have r := card_le_univ R
    have s := card_le_univ S
    have sum := h.1
    simp only [Fintype.card_fin] at r s
    omega
  · intro F _ A R S h
    have zero (σ : Equiv.Perm (Fin n)) : ∃ i, A (σ i) i = 0 := by
      by_contra no
      push Not at no
      refine stopped_of_block h ⟨univ.image fun i => (σ i, i), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro p hp
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        exact no i
      · intro p hp q hq e
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        obtain ⟨j, _, rfl⟩ := mem_image.mp hq
        rw [σ.injective e]
      · intro p hp q hq e
        obtain ⟨i, _, rfl⟩ := mem_image.mp hp
        obtain ⟨j, _, rfl⟩ := mem_image.mp hq
        rw [show i = j from e]
      · rw [card_image_of_injective _ fun i j e => congrArg Prod.snd e]
        simp
    refine ⟨zero, ?_⟩
    rw [Matrix.det_apply]
    refine sum_eq_zero fun σ _ => ?_
    obtain ⟨i, hi⟩ := zero σ
    have prod : ∏ i, A (σ i) i = 0 := prod_eq_zero (mem_univ i) hi
    exact (congrArg _ prod).trans (smul_zero _)

/-! ## Burnt squares -/

/-- `k` rooks can stand on squares outside `X`, no two of them in one row or in one column. -/
def Rooks {n : ℕ} (X : Finset (Fin n × Fin n)) (k : ℕ) : Prop :=
  ∃ M : Finset (Fin n × Fin n), M.card = k ∧ (∀ p ∈ M, p ∉ X) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

lemma rooks_iff {n : ℕ} (X : Finset (Fin n × Fin n)) (k : ℕ) :
    Rooks X k ↔ ∃ M, Match (fun i j => (i, j) ∉ X) M ∧ M.card = k := by
  constructor
  · rintro ⟨M, size, good, apart⟩
    exact ⟨M, ⟨good, fun p hp q hq e => by_contra fun ne => (apart p hp q hq ne).1 e,
      fun p hp q hq e => by_contra fun ne => (apart p hp q hq ne).2 e⟩, size⟩
  · rintro ⟨M, ⟨good, r, c⟩, size⟩
    exact ⟨M, size, good, fun p hp q hq ne => ⟨fun e => ne (r hp hq e), fun e => ne (c hp hq e)⟩⟩

/-- Step 1. Any `n - k + 1` whole rows are enough. -/
lemma burn_rows {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (T : Finset (Fin n)) (hT : T.card = n - k + 1) :
    (T ×ˢ (univ : Finset (Fin n))).card = n * (n - k + 1) ∧
      ¬ Rooks (T ×ˢ (univ : Finset (Fin n))) k := by
  refine ⟨by rw [card_product, hT, card_univ, Fintype.card_fin, mul_comm], fun h => ?_⟩
  obtain ⟨M, ⟨good, r, -⟩, size⟩ := (rooks_iff _ _).mp h
  have : M.card ≤ Tᶜ.card := card_le_card_of_injOn Prod.fst (fun p hp => by
    have := good p hp
    simpa using this) r
  rw [card_compl, hT, Fintype.card_fin] at this
  omega

/-- Step 2. Fewer burnt squares do not stop `k` rooks. -/
lemma burn_least {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (X : Finset (Fin n × Fin n))
    (h : ¬ Rooks X k) : n * (n - k + 1) ≤ X.card := by
  rw [rooks_iff] at h
  obtain ⟨L, R, c, lt⟩ := small_cover _ h
  have sub : Xᶜ ⊆ L ×ˢ univ ∪ univ ×ˢ R := by
    rintro ⟨i, j⟩ hp
    have := c i j (mem_compl.mp hp)
    simpa using this
  have good : Xᶜ.card ≤ (k - 1) * n := calc
    _ ≤ L.card * n + n * R.card := by
      simpa using (card_le_card sub).trans (card_union_le _ _)
    _ = (L.card + R.card) * n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have all := card_add_card_compl X
  rw [Fintype.card_prod, Fintype.card_fin] at all
  have split : n * (n - k + 1) + (k - 1) * n = n * n := by
    rw [mul_comm (k - 1), ← mul_add]
    congr 1
    omega
  omega

/-- x.comb.pairs.burnt-squares.solution -/
theorem burntSquares {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    IsLeast {m | ∃ X : Finset (Fin n × Fin n), X.card = m ∧ ¬ Rooks X k} (n * (n - k + 1)) := by
  constructor
  · obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := n - k + 1)
      (by simp; omega)
    exact ⟨_, burn_rows hk hn T hT⟩
  · rintro m ⟨X, rfl, h⟩
    exact burn_least hk hn X h

/-! ## Matchings that cannot be extended -/

section Stuck
variable {V : Type*} [DecidableEq V]

/-- `M` is a set of edges of `G`, and no two of them have a common end. -/
def IsMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f

/-- No edge can be added. -/
def IsStuck (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsMatching G (insert e M)

/-- The vertices that `M` covers. -/
def covered (M : Finset (Sym2 V)) : Finset V := M.biUnion Sym2.toFinset

lemma mem_covered {M : Finset (Sym2 V)} {v : V} : v ∈ covered M ↔ ∃ e ∈ M, v ∈ e := by
  simp [covered]

variable {G : SimpleGraph V} {M N : Finset (Sym2 V)}

lemma card_covered (h : IsMatching G M) : (covered M).card = 2 * M.card := by
  unfold covered
  rw [card_biUnion fun e he f hf ne => disjoint_left.mpr fun v hv hw =>
      ne (h.2 e he f hf v (Sym2.mem_toFinset.mp hv) (Sym2.mem_toFinset.mp hw)),
    sum_congr rfl fun e he =>
      Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (h.1 e he))]
  simp [mul_comm]

/-- Every edge has an end that is covered by a matching which cannot be extended. -/
lemma meets (h : IsMatching G M) (stuck : IsStuck G M) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ v ∈ e, v ∈ covered M := by
  by_contra no
  push Not at no
  have free : ∀ f ∈ M, ∀ v, v ∈ e → v ∉ f := fun f hf v hv hw => no v hv (mem_covered.mpr ⟨f, hf, hw⟩)
  by_cases k : e ∈ M
  · exact free e k _ e.out_fst_mem e.out_fst_mem
  · refine stuck e he k ⟨fun f hf => ?_, fun f hf g hg v hv hw => ?_⟩
    · rcases mem_insert.mp hf with rfl | hf
      exacts [he, h.1 f hf]
    · rcases mem_insert.mp hf with rfl | hf' <;> rcases mem_insert.mp hg with rfl | hg'
      · rfl
      · exact (free g hg' v hv hw).elim
      · exact (free f hf' v hw hv).elim
      · exact h.2 f hf' g hg' v hv hw

lemma half (h : IsMatching G M) (stuck : IsStuck G M) (k : IsMatching G N) :
    N.card ≤ 2 * M.card := by
  rcases N.eq_empty_or_nonempty with rfl | ⟨e₀, _⟩
  · simp
  have : Nonempty V := ⟨e₀.out.1⟩
  rw [← card_covered h]
  choose! v mem cov using fun e (he : e ∈ N) => meets h stuck (k.1 e he)
  exact card_le_card_of_injOn v cov fun e he f hf eq =>
    k.2 e he f hf (v e) (mem e he) (eq ▸ mem f hf)

end Stuck

/-- The path with the edges `12`, `23`, `34`; the vertices `1, 2, 3, 4` are `0, 1, 2, 3` here. -/
def path : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}

lemma path_edges (e : Sym2 (Fin 4)) :
    e ∈ path.edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  simp only [path, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases h with rfl | rfl | rfl <;> simp

lemma middle_matching : IsMatching path {s(1, 2)} := by
  constructor
  · simp [path_edges]
  · intro e he f hf _ _ _
    rw [mem_singleton.mp he, mem_singleton.mp hf]

lemma middle_stuck : IsStuck path {s(1, 2)} := by
  intro e he ne h
  rcases (path_edges e).mp he with rfl | rfl | rfl
  · exact absurd (h.2 s(0, 1) (by simp) s(1, 2) (by simp) 1 (by simp) (by simp)) (by decide)
  · simp at ne
  · exact absurd (h.2 s(2, 3) (by simp) s(1, 2) (by simp) 2 (by simp) (by simp)) (by decide)

lemma outer_matching : IsMatching path {s(0, 1), s(2, 3)} := by
  constructor
  · intro e he
    rw [path_edges]
    simp only [mem_insert, mem_singleton] at he
    tauto
  · decide

/-- comb.pairs.false-stuck.witness. The claim is refuted by the path, and a matching that cannot be
extended has at least half as many edges as any matching, so as a maximum matching. -/
theorem stuck :
    (¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)),
      IsMatching G M → IsStuck G M → ∀ N, IsMatching G N → N.card ≤ M.card) ∧
    (IsMatching path {s(1, 2)} ∧ IsStuck path {s(1, 2)} ∧ IsMatching path {s(0, 1), s(2, 3)} ∧
      ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 2) ∧
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (M N : Finset (Sym2 V)),
      IsMatching G M → IsStuck G M → IsMatching G N →
      (∀ e ∈ N, ∃ v ∈ e, v ∈ covered M) ∧ (covered M).card = 2 * M.card ∧
        N.card ≤ 2 * M.card := by
  have two : ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))).card = 2 := by decide
  refine ⟨fun h => ?_, ⟨middle_matching, middle_stuck, outer_matching, two⟩, ?_⟩
  · have := h _ path _ middle_matching middle_stuck _ outer_matching
    rw [two] at this
    simp at this
  · intro V _ _ G M N m s k
    exact ⟨fun e he => meets m s (k.1 e he), card_covered m, half m s k⟩

end Arche.Lessons.Next.N7Pairs.Konig
