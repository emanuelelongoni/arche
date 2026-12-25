import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Exchange of vectors

Certificates of `lin.exchange.one.proof` and of the two proofs of `lin.exchange.steinitz`: by exchange,
and by homogeneous equations. No lemma of Mathlib that compares the sizes of independent and spanning
families is used.
-/

open Set Submodule

namespace Arche.Lessons.First.L1Dimension.Exchange

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### Exchanging one vector -/

/-- Step 1: read `v = s + a u` backwards. -/
lemma backwards (S : Set V) (u v : V) (hv : v ∈ span K (S ∪ {u})) (hS : v ∉ span K S) :
    u ∈ span K (S ∪ {v}) ∧ span K (S ∪ {u}) = span K (S ∪ {v}) := by
  have hu : u ∈ span K (S ∪ {v}) := by
    rw [union_singleton, mem_span_insert] at hv
    obtain ⟨a, s, hs, e⟩ := hv
    have ha : a ≠ 0 := by
      rintro rfl
      exact hS (by simpa [e] using hs)
    have eu : u = a⁻¹ • (v - s) := by simp [e, smul_smul, ha]
    rw [eu]
    exact smul_mem _ _ (sub_mem (subset_span (by simp)) (span_mono subset_union_left hs))
  refine ⟨hu, le_antisymm (span_le.2 ?_) (span_le.2 ?_)⟩
  · exact union_subset (subset_union_left.trans subset_span) (singleton_subset_iff.2 hu)
  · exact union_subset (subset_union_left.trans subset_span) (singleton_subset_iff.2 hv)

/-- A combination of the new family, written with the old one and the vector `v`. -/
lemma combination {I : Type*} [DecidableEq I] (b : I → V) (v : V) (k : I) (c : I →₀ K) :
    Finsupp.linearCombination K (Function.update b k v) c =
      c k • v + Finsupp.linearCombination K b (c.erase k) := by
  conv_lhs => rw [← Finsupp.single_add_erase k c]
  rw [map_add, Finsupp.linearCombination_single, Function.update_self]
  congr 1
  refine Finsupp.sum_congr fun i hi => ?_
  have : i ≠ k := by
    rintro rfl
    simp at hi
  simp [Function.update_of_ne this]

/-- Step 2: if the coefficient is not zero, the new family is a basis. -/
lemma new_basis {I : Type*} [DecidableEq I] (b : I → V) (hb : LinearIndependent K b)
    (hs : span K (range b) = ⊤) (a : I →₀ K) (k : I) (ha : a k ≠ 0) :
    LinearIndependent K (Function.update b k (a.sum fun i c => c • b i)) ∧
      span K (range (Function.update b k (a.sum fun i c => c • b i))) = ⊤ := by
  set v := a.sum fun i c => c • b i with hv
  have ev : v = Finsupp.linearCombination K b a := rfl
  constructor
  · rw [linearIndependent_iff]
    intro c hc
    rw [combination, ev, ← map_smul, ← map_add] at hc
    have h := linearIndependent_iff.1 hb _ hc
    have hk : c k = 0 := by
      have := DFunLike.congr_fun h k
      simpa [ha] using this
    ext i
    by_cases hi : i = k
    · rw [hi, hk]; rfl
    · have := DFunLike.congr_fun h i
      simpa [hk, Finsupp.erase_ne hi] using this
  · have other : ∀ i, i ≠ k → b i ∈ span K (range (Function.update b k v)) := fun i hi =>
      subset_span ⟨i, by simp [hi]⟩
    have self : v ∈ span K (range (Function.update b k v)) := subset_span ⟨k, by simp⟩
    have split : v = a k • b k + Finsupp.linearCombination K b (a.erase k) := by
      conv_lhs => rw [ev, ← Finsupp.single_add_erase k a]
      rw [map_add, Finsupp.linearCombination_single]
    have hk : b k ∈ span K (range (Function.update b k v)) := by
      have e : b k = (a k)⁻¹ • (v - Finsupp.linearCombination K b (a.erase k)) := by
        rw [split]; simp [smul_smul, ha]
      rw [e]
      refine smul_mem _ _ (sub_mem self (sum_mem fun i hi => smul_mem _ _ (other i ?_)))
      rintro rfl
      simp at hi
    rw [eq_top_iff, ← hs, span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = k
    · rw [hi]; exact hk
    · exact other i hi

/-- Step 3: if the coefficient is zero, `v` is a combination of the other members. -/
lemma not_independent {I : Type*} [DecidableEq I] (b : I → V) (a : I →₀ K) (k : I) (ha : a k = 0) :
    ¬ LinearIndependent K (Function.update b k (a.sum fun i c => c • b i)) := by
  intro h
  refine h.notMem_span_image (s := {k}ᶜ) (x := k) (by simp) ?_
  rw [Function.update_self]
  refine sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, ?_, ?_⟩)
  · rintro rfl
    exact (Finsupp.mem_support_iff.1 hi) ha
  · refine Function.update_of_ne ?_ _ _
    rintro rfl
    exact (Finsupp.mem_support_iff.1 hi) ha

/-- Certifies `lin.exchange.one.proof`. In (b) the basis is a family `b` that is independent and spans,
`a` is the setting of the coefficients of `v`, and `Function.update b k v` has `v` in the place `k`. -/
theorem one (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ (S : Set V) (u v : V), v ∈ span K (S ∪ {u}) → v ∉ span K S →
      u ∈ span K (S ∪ {v}) ∧ span K (S ∪ {u}) = span K (S ∪ {v})) ∧
    (∀ (I : Type*) [DecidableEq I] (b : I → V), LinearIndependent K b → span K (range b) = ⊤ →
      ∀ (v : V) (a : I →₀ K), v = a.sum (fun i c => c • b i) → ∀ k : I,
        ((LinearIndependent K (Function.update b k v) ∧
          span K (range (Function.update b k v)) = ⊤) ↔ a k ≠ 0)) := by
  refine ⟨backwards, ?_⟩
  rintro I _ b hb hs _ a rfl k
  exact ⟨fun h ha => not_independent b a k ha h.1, new_basis b hb hs a k⟩

/-! ### What follows from the bound -/

/-- The last sentence of `lin.exchange.steinitz` for one independent family of any kind, from the bound
for lists. -/
lemma family_bound {n : ℕ} (h : ∀ (m : ℕ) (u : Fin m → V), LinearIndependent K u → m ≤ n)
    {ι : Type*} (f : ι → V) (hf : LinearIndependent K f) : Finite ι ∧ Nat.card ι ≤ n := by
  have fin : Finite ι := by
    by_contra hι
    have : Infinite ι := not_finite_iff_infinite.1 hι
    have := h (n + 1) (fun i => f (Infinite.natEmbedding ι i))
      (hf.comp _ ((Infinite.natEmbedding ι).injective.comp Fin.val_injective))
    omega
  exact ⟨fin, h _ (f ∘ (Finite.equivFin ι).symm) (hf.comp _ (Finite.equivFin ι).symm.injective)⟩

/-! ### First proof: exchange -/

/-- Add the members of `W` one after another: there is a first `w i` after which `x` is in the span. -/
lemma first_member {n : ℕ} (w : Fin n → V) (A : Set V) (x : V) (hA : x ∉ span K A) (W : Finset (Fin n)) :
    x ∈ span K (A ∪ w '' W) → ∃ t ⊆ W, ∃ i ∈ W, i ∉ t ∧ x ∉ span K (A ∪ w '' t) ∧
      x ∈ span K (A ∪ w '' t ∪ {w i}) := by
  induction W using Finset.induction_on with
  | empty => intro h; simp at h; exact absurd h hA
  | insert i s hi ih =>
    intro h
    by_cases hx : x ∈ span K (A ∪ w '' s)
    · obtain ⟨t, ht, j, hj, r⟩ := ih hx
      exact ⟨t, ht.trans (Finset.subset_insert _ _), j, Finset.mem_insert_of_mem hj, r⟩
    · refine ⟨s, Finset.subset_insert _ _, i, Finset.mem_insert_self _ _, hi, hx, ?_⟩
      convert h using 2
      rw [Finset.coe_insert, image_insert_eq, union_singleton, union_insert]

/-- Step 1: one exchange. That `W` is not empty is contained in `∃ i ∈ W`. -/
lemma one_exchange {n m : ℕ} (w : Fin n → V) (u : Fin m → V) (hu : LinearIndependent K u) (k : ℕ)
    (hk : k < m) (W : Finset (Fin n)) (hs : span K (u '' {j | (j : ℕ) < k} ∪ w '' W) = ⊤) :
    ∃ i ∈ W, span K (u '' {j | (j : ℕ) < k + 1} ∪ w '' (W.erase i)) = ⊤ := by
  set A := u '' {j | (j : ℕ) < k} with hA
  set x := u ⟨k, hk⟩ with hx
  have hxA : x ∉ span K A := hu.notMem_span_image (by simp)
  obtain ⟨t, ht, i, hi, hit, no, yes⟩ := first_member w A x hxA W (hs ▸ mem_top)
  have hwi := (backwards _ _ _ yes no).1
  have sub : A ⊆ u '' {j | (j : ℕ) < k + 1} := image_mono fun j (hj : (j : ℕ) < k) => Nat.lt_succ_of_lt hj
  have hxm : x ∈ u '' {j | (j : ℕ) < k + 1} := ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
  refine ⟨i, hi, ?_⟩
  rw [eq_top_iff, ← hs, span_le]
  rintro y (hy | ⟨j, hj, rfl⟩)
  · exact subset_span (Or.inl (sub hy))
  · by_cases hji : j = i
    · subst hji
      refine span_mono ?_ hwi
      rintro y ((hy | ⟨l, hl, rfl⟩) | rfl)
      · exact Or.inl (sub hy)
      · refine Or.inr ⟨l, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, ht hl⟩), rfl⟩
        rintro rfl
        exact hit hl
      · exact Or.inl hxm
    · exact subset_span (Or.inr ⟨j, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hji, hj⟩), rfl⟩)

/-- Step 2: all exchanges. -/
lemma all_exchanges {n m : ℕ} (w : Fin n → V) (hw : span K (range w) = ⊤) (u : Fin m → V)
    (hu : LinearIndependent K u) (k : ℕ) (hk : k ≤ m) :
    k ≤ n ∧ ∃ W : Finset (Fin n), W.card = n - k ∧
      span K (u '' {j | (j : ℕ) < k} ∪ w '' W) = ⊤ := by
  induction k with
  | zero => exact ⟨Nat.zero_le _, Finset.univ, by simp, by simpa using hw⟩
  | succ k ih =>
    obtain ⟨_, W, hW, hs⟩ := ih (by omega)
    obtain ⟨i, hi, h⟩ := one_exchange w u hu k hk W hs
    have pos : 0 < W.card := Finset.card_pos.2 ⟨i, hi⟩
    exact ⟨by omega, W.erase i, by rw [Finset.card_erase_of_mem hi]; omega, h⟩

/-- Certifies `lin.exchange.steinitz.proof-by-exchange`: (a) and (b), then the two consequences. -/
theorem steinitz_by_exchange (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ (n m : ℕ) (w : Fin n → V) (u : Fin m → V), span K (range w) = ⊤ → LinearIndependent K u →
      m ≤ n ∧ ∃ W : Finset (Fin n), W.card = n - m ∧ span K (range u ∪ w '' W) = ⊤) ∧
    (∀ (n m : ℕ) (b : Fin n → V) (c : Fin m → V), LinearIndependent K b → span K (range b) = ⊤ →
      LinearIndependent K c → span K (range c) = ⊤ → n = m) ∧
    (∀ (n : ℕ) (w : Fin n → V), span K (range w) = ⊤ → ∀ (ι : Type*) (f : ι → V),
      LinearIndependent K f → Finite ι ∧ Nat.card ι ≤ n) := by
  have main : ∀ (n m : ℕ) (w : Fin n → V) (u : Fin m → V), span K (range w) = ⊤ →
      LinearIndependent K u →
      m ≤ n ∧ ∃ W : Finset (Fin n), W.card = n - m ∧ span K (range u ∪ w '' W) = ⊤ := by
    intro n m w u hw hu
    simpa using all_exchanges w hw u hu m le_rfl
  exact ⟨main, fun n m b c hb sb hc sc =>
      le_antisymm (main m n c b sc hb).1 (main n m b c sb hc).1,
    fun n w hw ι f hf => family_bound (fun m u hu => (main n m w u hw hu).1) f hf⟩

/-! ### Second proof: equations -/

/-- Step 1: `n` homogeneous equations in `m > n` unknowns have a solution that is not zero. -/
lemma nonzero_solution (n : ℕ) : ∀ (m : ℕ), n < m → ∀ a : Fin n → Fin m → K,
    ∃ x : Fin m → K, x ≠ 0 ∧ ∀ i, ∑ j, a i j * x j = 0 := by
  induction n with
  | zero =>
    intro m hm a
    exact ⟨fun _ => 1, fun h => one_ne_zero (congr_fun h ⟨0, hm⟩), fun i => i.elim0⟩
  | succ n ih =>
    intro m hm a
    by_cases h0 : ∀ j, a (Fin.last n) j = 0
    · -- The last equation says nothing.
      obtain ⟨x, hx, h⟩ := ih m (by omega) fun i => a i.castSucc
      exact ⟨x, hx, Fin.lastCases (by simp [h0]) h⟩
    · -- The last equation gives the unknown with the number `k`.
      push Not at h0
      obtain ⟨k, hk⟩ := h0
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      let l : Fin m → K := fun j => a (Fin.last n) (k.succAbove j)
      obtain ⟨y, hy, h⟩ := ih m (by omega) fun i j =>
        a i.castSucc (k.succAbove j) - a i.castSucc k * (a (Fin.last n) k)⁻¹ * l j
      let z : K := -(a (Fin.last n) k)⁻¹ * ∑ j, l j * y j
      refine ⟨k.insertNth z y, ?_, Fin.lastCases ?_ fun i => ?_⟩
      · intro e
        exact hy (funext fun j => by simpa using congr_fun e (k.succAbove j))
      · rw [Fin.sum_univ_succAbove _ k]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, z, l]
        field_simp
        ring
      · rw [Fin.sum_univ_succAbove _ k]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, z]
        have := h i
        simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
        linear_combination this

/-- Step 2: no independent list is longer than a spanning one. -/
lemma not_longer {n m : ℕ} (w : Fin n → V) (hw : span K (range w) = ⊤) (u : Fin m → V)
    (hu : LinearIndependent K u) : m ≤ n := by
  by_contra hmn
  have comb : ∀ j, ∃ c : Fin n → K, ∑ i, c i • w i = u j := fun j =>
    (mem_span_range_iff_exists_fun K).1 (hw ▸ mem_top)
  choose a ha using comb
  obtain ⟨x, hx, h⟩ := nonzero_solution n m (by omega) fun i j => a j i
  refine hx (funext (Fintype.linearIndependent_iff.1 hu x ?_))
  calc ∑ j, x j • u j = ∑ j, ∑ i, (a j i * x j) • w i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ha j, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
    _ = ∑ i, (∑ j, a j i * x j) • w i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
    _ = 0 := by simp [h]

/-- Step 3, going through the `w i` with `i` in `T`: the list of the `u j` and the chosen `w i`, `i ∈ W`,
is independent, and its span contains all `w i` met so far. -/
lemma go_through {n m : ℕ} (w : Fin n → V) (u : Fin m → V) (hu : LinearIndependent K u)
    (T : Finset (Fin n)) : ∃ W : Finset (Fin n),
      LinearIndepOn K (Sum.elim u w) (range Sum.inl ∪ Sum.inr '' (W : Set (Fin n))) ∧
      ∀ i ∈ T, w i ∈ span K (range u ∪ w '' W) := by
  have im : ∀ W : Set (Fin n), Sum.elim u w '' (range Sum.inl ∪ Sum.inr '' W) = range u ∪ w '' W := by
    intro W
    rw [image_union, ← range_comp, ← image_comp, Sum.elim_comp_inl, Sum.elim_comp_inr]
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅, ?_, by simp⟩
    rw [Finset.coe_empty, image_empty, union_empty]
    exact (linearIndepOn_range_iff Sum.inl_injective _).2 hu
  | insert i T hi ih =>
    obtain ⟨W, ind, hT⟩ := ih
    by_cases h : w i ∈ span K (range u ∪ w '' W)
    · exact ⟨W, ind, fun j hj => (Finset.mem_insert.1 hj).elim (fun e => e ▸ h) (hT j)⟩
    · have iW : i ∉ W := fun hW => h (subset_span (Or.inr ⟨i, hW, rfl⟩))
      refine ⟨insert i W, ?_, fun j hj => ?_⟩
      · rw [Finset.coe_insert, image_insert_eq, union_insert, linearIndepOn_insert (by simpa using iW), im]
        exact ⟨ind, h⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact subset_span (Or.inr ⟨j, by simp, rfl⟩)
        · refine span_mono (union_subset_union_right _ (image_mono ?_)) (hT j hj)
          simp

/-- Step 3: `n - m` of the `w i` complete the `u j` to a spanning list. -/
lemma complete {n m : ℕ} (w : Fin n → V) (hw : span K (range w) = ⊤) (u : Fin m → V)
    (hu : LinearIndependent K u) :
    ∃ W : Finset (Fin n), W.card = n - m ∧ span K (range u ∪ w '' W) = ⊤ := by
  obtain ⟨W, ind, h⟩ := go_through w u hu Finset.univ
  have few : m + W.card ≤ n := by
    let e : Fin m ⊕ Fin W.card → Fin m ⊕ Fin n := Sum.map id fun i => (W.equivFin.symm i : Fin n)
    have he : Function.Injective e :=
      Function.injective_id.sumMap (Subtype.val_injective.comp W.equivFin.symm.injective)
    have hr : range e ⊆ range Sum.inl ∪ Sum.inr '' (W : Set (Fin n)) := by
      rintro _ ⟨i | i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨_, (W.equivFin.symm i).2, rfl⟩
    have := (linearIndepOn_range_iff he _).1 (ind.mono hr)
    exact not_longer w hw _ (this.comp finSumFinEquiv.symm finSumFinEquiv.symm.injective)
  -- If fewer than `n - m` were added, add any others.
  obtain ⟨W', hW, card⟩ := Finset.exists_superset_card_eq (s := W) (n := n - m) (by omega) (by simp)
  refine ⟨W', card, ?_⟩
  rw [eq_top_iff, ← hw, span_le]
  rintro _ ⟨i, rfl⟩
  exact span_mono (union_subset_union_right _ (image_mono (Finset.coe_subset.2 hW)))
    (h i (Finset.mem_univ i))

/-- Certifies `lin.exchange.steinitz.proof-by-equations`: (a) and (b), then the two consequences. -/
theorem steinitz_by_equations (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ (n m : ℕ) (w : Fin n → V) (u : Fin m → V), span K (range w) = ⊤ → LinearIndependent K u →
      m ≤ n ∧ ∃ W : Finset (Fin n), W.card = n - m ∧ span K (range u ∪ w '' W) = ⊤) ∧
    (∀ (n m : ℕ) (b : Fin n → V) (c : Fin m → V), LinearIndependent K b → span K (range b) = ⊤ →
      LinearIndependent K c → span K (range c) = ⊤ → n = m) ∧
    (∀ (n : ℕ) (w : Fin n → V), span K (range w) = ⊤ → ∀ (ι : Type*) (f : ι → V),
      LinearIndependent K f → Finite ι ∧ Nat.card ι ≤ n) :=
  ⟨fun _ _ w u hw hu => ⟨not_longer w hw u hu, complete w hw u hu⟩,
    fun _ _ b c hb sb hc sc => le_antisymm (not_longer c sc b hb) (not_longer b sb c hc),
    fun _ w hw _ f hf => family_bound (fun _ u hu => not_longer w hw u hu) f hf⟩

end Arche.Lessons.First.L1Dimension.Exchange
