import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Selecting a basis from a list

Certificates of `lin.coords.adjoin.proof`, `lin.bases.finite-selection.proof`,
`lin.bases.false-descending.witness` and `x.lin.bases.choose.solution`. Spans and independence are
Mathlib's `Submodule.span` and `LinearIndepOn`; a set `J` of vectors is independent if
`LinearIndepOn K id J`.
-/

open Submodule Set

namespace Arche.Lessons.First.L1Bases.Selection

section General
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### `lin.coords.adjoin` -/

/-- Step 1: in a relation the coefficient of the new vector is `0`, since one could divide by it. -/
lemma adjoin_of_notMem {J : Set V} (hJ : LinearIndepOn K id J) {v : V} (hv : v ∉ span K J) :
    LinearIndepOn K id (insert v J) := by
  classical
  rw [linearIndepOn_iff'] at hJ ⊢
  intro t g ht h
  have hsub : (↑(t.erase v) : Set V) ⊆ J := fun u hu => by
    simp only [Finset.coe_erase, mem_sdiff, Finset.mem_coe, mem_singleton_iff] at hu
    exact (ht hu.1).resolve_left hu.2
  by_cases hvt : v ∈ t
  · have e : g v • v + ∑ u ∈ t.erase v, g u • u = 0 := by
      rw [Finset.add_sum_erase t (fun u => g u • u) hvt]
      exact h
    have ha : g v = 0 := by
      by_contra ha
      apply hv
      have : v = -(g v)⁻¹ • ∑ u ∈ t.erase v, g u • u := by
        rw [eq_neg_of_add_eq_zero_right e, neg_smul, smul_neg, neg_neg, smul_smul,
          inv_mul_cancel₀ ha, one_smul]
      rw [this]
      exact smul_mem _ _ (sum_mem fun u hu => smul_mem _ _ (subset_span (hsub hu)))
    rw [ha, zero_smul, zero_add] at e
    have hr := hJ (t.erase v) g hsub e
    intro u hu
    by_cases huv : u = v
    · rw [huv, ha]
    · exact hr u (Finset.mem_erase.2 ⟨huv, hu⟩)
  · rw [Finset.erase_eq_of_notMem hvt] at hsub
    exact hJ t g hsub h

/-- Step 2: write `v` as a combination of vectors of `J`; this is a relation with coefficient `1`
at `v`. -/
lemma not_adjoin_of_mem {J : Set V} {v : V} (hvJ : v ∉ J) (hv : v ∈ span K J) :
    ¬ LinearIndepOn K id (insert v J) := by
  classical
  intro h
  rw [linearIndepOn_iff'] at h
  obtain ⟨a, t, ht, -, e⟩ := mem_span_iff_exists_finset_subset.1 hv
  have hvt : v ∉ t := fun hh => hvJ (ht hh)
  have hs : ∑ u ∈ t, (if u = v then (1 : K) else -a u) • id u = -v := by
    refine Eq.trans ?_ (congrArg Neg.neg e)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huv : u ≠ v := by rintro rfl; exact hvt hu
    rw [ite_eq_right huv, neg_smul, id]
  have := h (insert v t) (fun u => if u = v then 1 else -a u)
    (by rw [Finset.coe_insert]; exact insert_subset_insert ht)
    (by rw [Finset.sum_insert hvt, hs]; simp) v (Finset.mem_insert_self _ _)
  simp at this

/-- `lin.coords.adjoin.proof`. If `J` is independent and `v ∉ J`, then `J ∪ {v}` is independent if
and only if `v` is not in the span of `J`. -/
theorem adjoin {J : Set V} (hJ : LinearIndepOn K id J) {v : V} (hvJ : v ∉ J) :
    LinearIndepOn K id (J ∪ {v}) ↔ v ∉ span K J := by
  rw [union_singleton]
  exact ⟨fun h hv => not_adjoin_of_mem hvJ hv h, adjoin_of_notMem hJ⟩

/-! ### `lin.bases.finite-selection` -/

variable (K) in
/-- The rule: `v_k` is kept if it is not a combination of the earlier vectors of the list. -/
def Kept {n : ℕ} (v : Fin n → V) (k : Fin n) : Prop := v k ∉ span K (v '' {i | i < k})

variable (K) in
/-- The set `B_j` of the vectors that are kept among the first `j` ones. -/
def keptSet {n : ℕ} (v : Fin n → V) (j : ℕ) : Set V := v '' {i : Fin n | (i : ℕ) < j ∧ Kept K v i}

lemma first_succ {n : ℕ} (k : Fin n) : {i : Fin n | (i : ℕ) < k + 1} = insert k {i | i < k} := by
  ext i
  simp only [mem_ofPred_eq, mem_insert_iff, Fin.ext_iff, Fin.lt_def]
  omega

lemma keptSet_succ_of_kept {n : ℕ} (v : Fin n → V) (k : Fin n) (h : Kept K v k) :
    {i : Fin n | (i : ℕ) < k + 1 ∧ Kept K v i} = insert k {i : Fin n | (i : ℕ) < k ∧ Kept K v i} := by
  ext i
  simp only [mem_ofPred_eq, mem_insert_iff, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases e : (i : ℕ) = k
    · exact Or.inl e
    · exact Or.inr ⟨by omega, h2⟩
  · rintro (e | ⟨h1, h2⟩)
    · exact ⟨by omega, by rwa [Fin.ext e]⟩
    · exact ⟨by omega, h2⟩

lemma keptSet_succ_of_not {n : ℕ} (v : Fin n → V) (j : ℕ) (h : ∀ k : Fin n, (k : ℕ) = j →
    ¬ Kept K v k) :
    {i : Fin n | (i : ℕ) < j + 1 ∧ Kept K v i} = {i : Fin n | (i : ℕ) < j ∧ Kept K v i} := by
  ext i
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  have : (i : ℕ) ≠ j := fun e => h i e h2
  omega

/-- Step 1: `B_j` has the same span as the first `j` vectors. -/
lemma span_keptSet {n : ℕ} (v : Fin n → V) (j : ℕ) :
    span K (keptSet K v j) = span K (v '' {i : Fin n | (i : ℕ) < j}) := by
  induction j with
  | zero => simp [keptSet]
  | succ j ih =>
    by_cases hj : j < n
    · let k : Fin n := ⟨j, hj⟩
      have hfirst : v '' {i : Fin n | (i : ℕ) < j + 1} =
          insert (v k) (v '' {i : Fin n | (i : ℕ) < j}) := by
        rw [← image_insert_eq]
        exact congrArg _ (first_succ k)
      by_cases hk : Kept K v k
      · have : keptSet K v (j + 1) = insert (v k) (keptSet K v j) := by
          rw [keptSet, keptSet, ← image_insert_eq]
          exact congrArg _ (keptSet_succ_of_kept v k hk)
        rw [this, hfirst, span_insert, span_insert, ih]
      · have : keptSet K v (j + 1) = keptSet K v j :=
          congrArg (v '' ·) (keptSet_succ_of_not v j fun i hi => by rwa [show i = k from Fin.ext hi])
        have hmem : v k ∈ span K (v '' {i : Fin n | (i : ℕ) < j}) := not_not.1 hk
        rw [this, hfirst, span_insert_eq_span hmem, ih]
    · have e1 : {i : Fin n | (i : ℕ) < j + 1} = {i : Fin n | (i : ℕ) < j} := by
        ext i; simp only [mem_ofPred_eq]; omega
      have e2 : keptSet K v (j + 1) = keptSet K v j :=
        congrArg (v '' ·) (keptSet_succ_of_not v j fun i hi => absurd i.2 (by omega))
      rw [e2, e1, ih]

/-- Step 2: `B_j` is independent, and the kept vectors are different from each other. -/
lemma keptSet_independent {n : ℕ} (v : Fin n → V) (j : ℕ) :
    LinearIndepOn K id (keptSet K v j) ∧ InjOn v {i : Fin n | (i : ℕ) < j ∧ Kept K v i} := by
  induction j with
  | zero => simp [keptSet, linearIndepOn_empty]
  | succ j ih =>
    by_cases h : ∃ k : Fin n, (k : ℕ) = j ∧ Kept K v k
    · obtain ⟨k, rfl, hk⟩ := h
      have hv : v k ∉ span K (keptSet K v k) := by
        rw [span_keptSet]
        exact hk
      have hB : v k ∉ keptSet K v k := fun h => hv (subset_span h)
      have hs := keptSet_succ_of_kept v k hk
      constructor
      · rw [keptSet, hs, image_insert_eq, ← union_singleton]
        exact (adjoin ih.1 hB).2 hv
      · rw [hs, injOn_insert (by simp)]
        exact ⟨ih.2, hB⟩
    · have hs := keptSet_succ_of_not v j fun k hk hkk => h ⟨k, hk, hkk⟩
      rw [keptSet, hs]
      exact ih

/-- The case `j = n` of both steps, for any finite list. -/
lemma kept_basis_of_span {n : ℕ} (v : Fin n → V) :
    LinearIndependent K (fun i : {i // Kept K v i} => v i) ∧
      span K (range fun i : {i // Kept K v i} => v i) = span K (range v) := by
  have hs : {i : Fin n | (i : ℕ) < n ∧ Kept K v i} = {i | Kept K v i} := by
    ext i; simp
  constructor
  · obtain ⟨h1, h2⟩ := keptSet_independent (K := K) v n
    rw [keptSet, hs] at h1
    rw [hs] at h2
    exact (linearIndepOn_iff_image h2).2 h1
  · have h := span_keptSet (K := K) v n
    rw [keptSet, hs] at h
    have e : (range fun i : {i // Kept K v i} => v i) = v '' {i | Kept K v i} := by
      ext x; simp
    rw [e, h]
    congr 1
    ext x; simp

/-- Step 3: an equation `v_k = ∑_{i<k} aᵢvᵢ` is a relation with the coefficient `1` at `v_k`. -/
lemma kept_of_independent {n m : ℕ} (v : Fin n → V) (hm : m ≤ n)
    (h : LinearIndependent K fun i : Fin m => v (Fin.castLE hm i)) (k : Fin m) :
    Kept K v (Fin.castLE hm k) := by
  classical
  intro hk
  obtain ⟨a, ha, e⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hk
  have hind : LinearIndepOn K v (range (Fin.castLE hm)) :=
    (linearIndepOn_range_iff (Fin.castLE_injective hm) v).2 h
  have hrel := linearIndepOn_iff.1 hind (Finsupp.single (Fin.castLE hm k) 1 - a)
    (sub_mem (Finsupp.single_mem_supported K _ ⟨k, rfl⟩)
      (Finsupp.supported_mono (show {i | i < Fin.castLE hm k} ⊆ range (Fin.castLE hm) from
        fun i hi => ⟨⟨i, lt_trans (Fin.lt_def.1 hi) k.2⟩, rfl⟩) ha))
    (by rw [map_sub, e, Finsupp.linearCombination_single, one_smul, sub_self])
  have hak : a (Fin.castLE hm k) = 0 := by
    by_contra hne
    exact lt_irrefl _ (show Fin.castLE hm k < Fin.castLE hm k from
      ha (Finsupp.mem_support_iff.2 hne))
  have := DFunLike.congr_fun hrel (Fin.castLE hm k)
  simp [hak] at this

/-- `lin.bases.finite-selection.proof`. For vectors `v₁, …, vₙ` that span `V`: (a) the kept vectors
are a basis; (b) if the first `m` vectors are independent, they are all kept. Last sentence: for an
independent list `u₁, …, uₘ`, the list `u₁, …, uₘ, v₁, …, vₙ` gives a basis that contains all
`uᵢ`. -/
theorem finite_selection {n : ℕ} (v : Fin n → V) (hv : span K (range v) = ⊤) :
    (LinearIndependent K (fun i : {i // Kept K v i} => v i) ∧
      span K (range fun i : {i // Kept K v i} => v i) = ⊤) ∧
    (∀ (m : ℕ) (hm : m ≤ n), LinearIndependent K (fun i : Fin m => v (Fin.castLE hm i)) →
      ∀ i : Fin m, Kept K v (Fin.castLE hm i)) ∧
    ∀ (m : ℕ) (u : Fin m → V), LinearIndependent K u →
      (LinearIndependent K (fun i : {i // Kept K (Fin.append u v) i} => Fin.append u v i) ∧
        span K (range fun i : {i // Kept K (Fin.append u v) i} => Fin.append u v i) = ⊤) ∧
      ∀ i : Fin m, Kept K (Fin.append u v) (Fin.castAdd n i) := by
  refine ⟨hv ▸ kept_basis_of_span v, fun m hm h => kept_of_independent v hm h, fun m u hu => ?_⟩
  have htop : span K (range (Fin.append u v)) = ⊤ := by
    rw [eq_top_iff, ← hv]
    refine span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.natAdd m i, Fin.append_right u v i⟩
  refine ⟨htop ▸ kept_basis_of_span (Fin.append u v), fun i => ?_⟩
  refine kept_of_independent (Fin.append u v) (Nat.le_add_right m n) ?_ i
  convert hu using 2 with i
  exact Fin.append_left u v i

/-! ### `lin.bases.false-descending` -/

/-- A relation uses finitely many vectors, and these lie together in one set of the chain. -/
lemma union_independent (C : Set (Set V)) (hC : ∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S)
    (h : ∀ S ∈ C, LinearIndepOn K id S) : LinearIndepOn K id (⋃₀ C) := by
  classical
  have key : ∀ t : Finset V, (t : Set V) ⊆ ⋃₀ C → t = ∅ ∨ ∃ S ∈ C, (t : Set V) ⊆ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => Or.inl rfl
    | insert x t _ ih =>
      intro ht
      rw [Finset.coe_insert, insert_subset_iff] at ht
      obtain ⟨S, hS, hx⟩ := ht.1
      right
      rcases ih ht.2 with rfl | ⟨T, hT, htT⟩
      · exact ⟨S, hS, by simpa using hx⟩
      · rcases hC S hS T hT with hST | hTS
        · exact ⟨T, hT, by simpa [insert_subset_iff] using ⟨hST hx, htT⟩⟩
        · exact ⟨S, hS, by simpa [insert_subset_iff] using ⟨hx, htT.trans hTS⟩⟩
  rw [linearIndepOn_iff']
  intro t g ht e
  rcases key t ht with rfl | ⟨S, hS, htS⟩
  · simp
  · exact linearIndepOn_iff'.1 (h S hS) t g htS e

/-- Leaving out vectors one after another until none can be spared. -/
lemma leave_out (S : Finset V) : span K (S : Set V) = ⊤ →
    ∃ B ⊆ S, span K (B : Set V) = ⊤ ∧ ∀ b ∈ B, span K ((B : Set V) \ {b}) ≠ ⊤ := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    by_cases h : ∃ b ∈ S, span K ((S : Set V) \ {b}) = ⊤
    · obtain ⟨b, hb, hb'⟩ := h
      obtain ⟨B, hB, h1, h2⟩ := ih (S.erase b) (Finset.erase_ssubset hb) (by simpa using hb')
      exact ⟨B, hB.trans (Finset.erase_subset _ _), h1, h2⟩
    · push Not at h
      exact ⟨S, Finset.Subset.refl S, hS, h⟩

/-- If no vector of a spanning set can be spared, the set is independent. -/
lemma independent_of_none_spared (B : Set V) (hB : span K B = ⊤)
    (h : ∀ b ∈ B, span K (B \ {b}) ≠ ⊤) : LinearIndepOn K id B := by
  rw [linearIndepOn_iff_notMem_span]
  intro b hb hmem
  rw [image_id, id] at hmem
  apply h b hb
  rw [← span_insert_eq_span hmem, insert_sdiff_singleton, insert_eq_of_mem hb, hB]

/-- The end piece `Sₙ = {n, n+1, n+2, …}` of the natural numbers, in `ℚ`. -/
def endPiece (n : ℕ) : Set ℚ := {q | ∃ m : ℕ, n ≤ m ∧ q = m}

/-- `lin.bases.false-descending.witness`. The sets `Sₙ`, `n ≥ 1`, span the line `ℚ`, they decrease,
and their intersection is empty and spans only `{0}`; so the claim is false. Then the two true facts
of the remarks: unions of chains of independent sets are independent, and from a finite spanning set
one can leave out vectors until none can be spared, and then what remains is a basis. -/
theorem false_descending :
    (∀ n : ℕ, 1 ≤ n → (n : ℚ) ∈ endPiece n ∧ (∀ q : ℚ, q = (q / n) • (n : ℚ)) ∧
      span ℚ (endPiece n) = ⊤) ∧
    (∀ n, endPiece (n + 1) ⊆ endPiece n) ∧
    ⋂₀ {S | ∃ n, 1 ≤ n ∧ S = endPiece n} = ∅ ∧
    span ℚ (∅ : Set ℚ) = ⊥ ∧
    (¬ ∀ (F W : Type) [Field F] [AddCommGroup W] [Module F W] (C : Set (Set W)), C.Nonempty →
      (∀ S ∈ C, span F S = ⊤) → (∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S) → span F (⋂₀ C) = ⊤) ∧
    (∀ C : Set (Set V), (∀ S ∈ C, ∀ T ∈ C, S ⊆ T ∨ T ⊆ S) → (∀ S ∈ C, LinearIndepOn K id S) →
      LinearIndepOn K id (⋃₀ C)) ∧
    (∀ S : Finset V, span K (S : Set V) = ⊤ →
      ∃ B ⊆ S, span K (B : Set V) = ⊤ ∧ ∀ b ∈ B, span K ((B : Set V) \ {b}) ≠ ⊤) ∧
    ∀ B : Set V, span K B = ⊤ → (∀ b ∈ B, span K (B \ {b}) ≠ ⊤) → LinearIndepOn K id B := by
  have hq : ∀ n : ℕ, 1 ≤ n → ∀ q : ℚ, q = (q / n) • (n : ℚ) := fun n hn q => by
    have : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [smul_eq_mul, div_mul_cancel₀ _ this]
  have hmem : ∀ n : ℕ, (n : ℚ) ∈ endPiece n := fun n => ⟨n, le_rfl, rfl⟩
  have hspan : ∀ n : ℕ, 1 ≤ n → span ℚ (endPiece n) = ⊤ := fun n hn =>
    eq_top_iff.2 fun q _ => by
      rw [hq n hn q]
      exact smul_mem _ _ (subset_span (hmem n))
  have mono : ∀ {a b : ℕ}, a ≤ b → endPiece b ⊆ endPiece a :=
    fun h _ ⟨m, hm, e⟩ => ⟨m, h.trans hm, e⟩
  have hempty : ⋂₀ {S | ∃ n, 1 ≤ n ∧ S = endPiece n} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨m, -, rfl⟩ := hq _ ⟨1, le_rfl, rfl⟩
    obtain ⟨m', hm', e⟩ := hq _ ⟨m + 1, by omega, rfl⟩
    have : m = m' := by exact_mod_cast e
    omega
  refine ⟨fun n hn => ⟨hmem n, hq n hn, hspan n hn⟩, fun n => mono n.le_succ, hempty, span_empty,
    fun h => ?_, union_independent, leave_out, independent_of_none_spared⟩
  have := h ℚ ℚ {S | ∃ n, 1 ≤ n ∧ S = endPiece n} ⟨_, 1, le_rfl, rfl⟩
    (by rintro _ ⟨n, hn, rfl⟩; exact hspan n hn)
    (by
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
      exact (le_total a b).symm.imp mono mono)
  rw [hempty, span_empty] at this
  exact bot_ne_top this

/-! ### `x.lin.bases.choose` -/

/-- What the rule asks for the four places of a list of length four. -/
lemma kept_four (v : Fin 4 → V) :
    (Kept K v 0 ↔ v 0 ≠ 0) ∧ (Kept K v 1 ↔ v 1 ∉ span K {v 0}) ∧
    (Kept K v 2 ↔ v 2 ∉ span K {v 0, v 1}) ∧ (Kept K v 3 ↔ v 3 ∉ span K {v 0, v 1, v 2}) := by
  have h2 : {i : Fin 4 | i < 2} = {0, 1} := by ext i; fin_cases i <;> simp
  have h3 : {i : Fin 4 | i < 3} = {0, 1, 2} := by ext i; fin_cases i <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Kept]
  · simp [Kept]
  · simp [Kept, h2, image_insert_eq]
  · simp [Kept, h3, image_insert_eq]

end General

section Choose
variable (K : Type*) [Field K]

/-- The list `v₁, v₂, v₃, v₄`; the place `i` of the prose is `i - 1` here. -/
def list : Fin 4 → Fin 3 → K := ![![1, 1, 0], ![1, -1, 0], ![0, 1, 1], ![1, 0, 1]]

/-- The list `v₄, v₃, v₂, v₁`. -/
def tsil : Fin 4 → Fin 3 → K := ![list K 3, list K 2, list K 1, list K 0]

lemma rel : list K 3 = list K 1 + list K 2 := by
  ext i; fin_cases i <;> simp [list]

/-- Step 1. -/
lemma kept_list : Kept K (list K) 0 ∧ (Kept K (list K) 1 ↔ (1 + 1 : K) ≠ 0) ∧
    Kept K (list K) 2 ∧ ¬ Kept K (list K) 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := kept_four (K := K) (list K)
  refine ⟨h0.2 fun h => ?_, h1.trans (not_congr ?_), h2.2 fun h => ?_, fun h => h3.1 h ?_⟩
  · simpa [list] using congrFun h 0
  · rw [mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      have e0 : r = 1 := by simpa [list] using congrFun hr 0
      have e1 : r = -1 := by simpa [list] using congrFun hr 1
      linear_combination e1 - e0
    · intro h
      refine ⟨1, ?_⟩
      have e : (1 : K) = -1 := by linear_combination h
      ext i; fin_cases i
      · simp [list]
      · simpa [list] using e
      · simp [list]
  · obtain ⟨a, b, hab⟩ := mem_span_pair.1 h
    simpa [list] using congrFun hab 2
  · rw [rel]
    exact add_mem (subset_span (by simp)) (subset_span (by simp))

/-- Step 3. -/
lemma kept_tsil : Kept K (tsil K) 0 ∧ Kept K (tsil K) 1 ∧ ¬ Kept K (tsil K) 2 ∧
    (Kept K (tsil K) 3 ↔ (1 + 1 : K) ≠ 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := kept_four (K := K) (tsil K)
  refine ⟨h0.2 fun h => ?_, h1.2 fun h => ?_, fun h => h2.1 h ?_, h3.trans (not_congr ?_)⟩
  · simpa [tsil, list] using congrFun h 0
  · obtain ⟨r, hr⟩ := mem_span_singleton.1 h
    simpa [tsil, list] using congrFun hr 1
  · have : tsil K 2 = tsil K 0 - tsil K 1 := eq_sub_of_add_eq (rel K).symm
    rw [this]
    exact sub_mem (subset_span (by simp)) (subset_span (by simp))
  · -- `v₂` lies in the span of `v₄, v₃`, so only these two count
    have e2 : tsil K 2 ∈ span K {tsil K 0, tsil K 1} := by
      have : tsil K 2 = tsil K 0 - tsil K 1 := eq_sub_of_add_eq (rel K).symm
      rw [this]
      exact sub_mem (subset_span (by simp)) (subset_span (by simp))
    have e : span K {tsil K 0, tsil K 1, tsil K 2} = span K {tsil K 0, tsil K 1} := by
      rw [← span_insert_eq_span e2]
      congr 1
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [e, mem_span_pair]
    constructor
    · rintro ⟨a, b, hab⟩
      have c0 : a = 1 := by simpa [tsil, list] using congrFun hab 0
      have c1 : b = 1 := by simpa [tsil, list] using congrFun hab 1
      have c2 : a + b = 0 := by simpa [tsil, list] using congrFun hab 2
      rw [← c2, c0, c1]
    · intro h
      refine ⟨1, 1, ?_⟩
      ext i; fin_cases i
      · simp [tsil, list]
      · simp [tsil, list]
      · simpa [tsil, list] using h

/-- `x.lin.bases.choose.solution`. (a) The places kept in the order `v₁, v₂, v₃, v₄` are the first
three if `1 + 1 ≠ 0`, and the first and the third if `1 + 1 = 0`; (b) `v₄ = v₂ + v₃`, which is
`v₁ + v₃` if `1 + 1 = 0`; (c) in the order `v₄, v₃, v₂, v₁` the vectors `v₄, v₃, v₁` are kept if
`1 + 1 ≠ 0`, and `v₄, v₃` if `1 + 1 = 0`. In both orders the kept vectors are a basis of the span `V`
of the four vectors; the two bases are different sets with the same number of vectors. -/
theorem choose :
    ((1 + 1 : K) ≠ 0 → {i | Kept K (list K) i} = {0, 1, 2}) ∧
    ((1 + 1 : K) = 0 → {i | Kept K (list K) i} = {0, 2}) ∧
    list K 3 = list K 1 + list K 2 ∧
    ((1 + 1 : K) = 0 → list K 1 = list K 0 ∧ list K 3 = list K 0 + list K 2) ∧
    ((1 + 1 : K) ≠ 0 → {i | Kept K (tsil K) i} = {0, 1, 3}) ∧
    ((1 + 1 : K) = 0 → {i | Kept K (tsil K) i} = {0, 1}) ∧
    (LinearIndependent K (fun i : {i // Kept K (list K) i} => list K i) ∧
      span K (range fun i : {i // Kept K (list K) i} => list K i) = span K (range (list K))) ∧
    (LinearIndependent K (fun i : {i // Kept K (tsil K) i} => tsil K i) ∧
      span K (range fun i : {i // Kept K (tsil K) i} => tsil K i) = span K (range (list K))) ∧
    list K '' {i | Kept K (list K) i} ≠ tsil K '' {i | Kept K (tsil K) i} ∧
    (list K '' {i | Kept K (list K) i}).ncard = (tsil K '' {i | Kept K (tsil K) i}).ncard := by
  obtain ⟨a0, a1, a2, a3⟩ := kept_list K
  obtain ⟨b0, b1, b2, b3⟩ := kept_tsil K
  have A : (1 + 1 : K) ≠ 0 → {i | Kept K (list K) i} = {0, 1, 2} := fun h => by
    ext i; fin_cases i <;> simp [a0, a1.2 h, a2, a3]
  have A' : (1 + 1 : K) = 0 → {i | Kept K (list K) i} = {0, 2} := fun h => by
    have : ¬ Kept K (list K) 1 := fun h' => a1.1 h' h
    ext i; fin_cases i <;> simp [a0, this, a2, a3]
  have B : (1 + 1 : K) ≠ 0 → {i | Kept K (tsil K) i} = {0, 1, 3} := fun h => by
    ext i; fin_cases i <;> simp [b0, b1, b2, b3.2 h]
  have B' : (1 + 1 : K) = 0 → {i | Kept K (tsil K) i} = {0, 1} := fun h => by
    have : ¬ Kept K (tsil K) 3 := fun h' => b3.1 h' h
    ext i; fin_cases i <;> simp [b0, b1, b2, this]
  have two : (1 + 1 : K) = 0 → list K 1 = list K 0 := fun h => by
    have e : (-1 : K) = 1 := by linear_combination -h
    ext i; fin_cases i
    · simp [list]
    · simpa [list] using e
    · simp [list]
  have hr : range (tsil K) = range (list K) := by
    have h : ∀ i, tsil K i = list K (Fin.rev i) := by intro i; fin_cases i <;> rfl
    ext x
    exact ⟨fun ⟨i, e⟩ => ⟨Fin.rev i, (h i).symm.trans e⟩,
      fun ⟨i, e⟩ => ⟨Fin.rev i, by rw [h, Fin.rev_rev, e]⟩⟩
  have inj : ∀ v : Fin 4 → Fin 3 → K, InjOn v {i | Kept K v i} := fun v => by
    have := (keptSet_independent (K := K) v 4).2
    exact fun i hi j hj => this ⟨i.2, hi⟩ ⟨j.2, hj⟩
  refine ⟨A, A', rel K, fun h => ⟨two h, by rw [rel, two h]⟩, B, B', kept_basis_of_span _,
    hr ▸ kept_basis_of_span (tsil K), fun h => ?_, ?_⟩
  · -- `v₄` is kept only in the second order
    have h4 : list K 3 ∈ list K '' {i | Kept K (list K) i} := h ▸ ⟨0, b0, rfl⟩
    obtain ⟨i, hi, e⟩ := h4
    fin_cases i
    · simpa [list] using congrFun e 1
    · simpa [list] using congrFun e 1
    · simpa [list] using congrFun e 0
    · exact a3 hi
  · rw [(inj _).ncard_image, (inj _).ncard_image]
    by_cases h : (1 + 1 : K) = 0
    · rw [A' h, B' h, ncard_pair (by decide), ncard_pair (by decide)]
    · rw [A h, B h, ncard_eq_three.2 ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩,
        ncard_eq_three.2 ⟨0, 1, 3, by decide, by decide, by decide, rfl⟩]
end Choose

end Arche.Lessons.First.L1Bases.Selection
