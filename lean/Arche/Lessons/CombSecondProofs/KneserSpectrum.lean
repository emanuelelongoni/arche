import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! The eigenvalues of the Kneser graph, by functions that depend on few elements. -/

namespace Arche.Lessons.CombSecondProofs.KneserSpectrum
open Finset Matrix
variable {n k : ℕ}

/-- The subsets of `{1, …, n}` with `k` elements. -/
abbrev Vert (n k : ℕ) := {s : Finset (Fin n) | s.card = k}

/-- The Kneser graph: disjoint sets are joined. (For `k = 0` the loop at `∅` is left out.) -/
def kneserGraph (n k : ℕ) : SimpleGraph (Vert n k) where
  Adj K L := K ≠ L ∧ Disjoint K.1 L.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel (kneserGraph n k).Adj :=
  fun K L => inferInstanceAs (Decidable (K ≠ L ∧ Disjoint K.1 L.1))

/-- No set is joined to itself, because `k ≥ 1`. -/
lemma joined (hk : 1 ≤ k) {K L : Vert n k} : (kneserGraph n k).Adj K L ↔ Disjoint K.1 L.1 := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  have := K.2
  simp [disjoint_self.mp h] at this
  omega

/-- The adjacency matrix of the Kneser graph. -/
noncomputable abbrev adj (n k : ℕ) : Matrix (Vert n k) (Vert n k) ℝ :=
  (kneserGraph n k).adjMatrix ℝ

/-- The numbers `c_j` and `μ_j = (-1)^j c_j`. -/
def c (n k j : ℕ) : ℝ := (n - k - j).choose (k - j)
def mu (n k j : ℕ) : ℝ := (-1) ^ j * c n k j

/-- The function `e_J`: does `K` contain `J`? And the function: does `K` avoid `J`? -/
def e (J : Finset (Fin n)) (K : Vert n k) : ℝ := if J ⊆ K.1 then 1 else 0
def av (J : Finset (Fin n)) (K : Vert n k) : ℝ := if Disjoint J K.1 then 1 else 0

/-- Step 1. The sets `K'` that contain `J` and avoid `K` are `J` with `k - j` further elements. -/
lemma count {J : Finset (Fin n)} (hJ : J.card ≤ k) (K : Vert n k) (d : Disjoint J K.1) :
    (univ.filter fun L : Vert n k => Disjoint K.1 L.1 ∧ J ⊆ L.1).card =
      (n - k - J.card).choose (k - J.card) := by
  have size : ((K.1 ∪ J)ᶜ).card = n - k - J.card := by
    rw [card_compl, card_union_of_disjoint d.symm, Fintype.card_fin, K.2, Nat.sub_sub]
  rw [← size, ← card_powersetCard]
  have away {T} (h : T ∈ powersetCard (k - J.card) (K.1 ∪ J)ᶜ) :
      Disjoint T K.1 ∧ Disjoint T J := by
    have := subset_compl_iff_disjoint_right.mp (mem_powersetCard.mp h).1
    exact disjoint_union_right.mp this
  refine card_bij' (fun L _ => L.1 \ J)
    (fun T h => ⟨T ∪ J, by
      change (T ∪ J).card = k
      rw [card_union_of_disjoint (away h).2, (mem_powersetCard.mp h).2]; omega⟩) ?_ ?_ ?_ ?_
  · intro L h
    obtain ⟨a, b⟩ := (mem_filter.mp h).2
    refine mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_right.mpr (disjoint_union_right.mpr
      ⟨a.symm.mono_left sdiff_subset, sdiff_disjoint⟩), ?_⟩
    rw [card_sdiff_of_subset b, L.2]
  · intro T h
    exact mem_filter.mpr ⟨mem_univ _, disjoint_union_right.mpr ⟨(away h).1.symm, d.symm⟩,
      subset_union_right⟩
  · intro L h
    exact Subtype.ext (sdiff_union_of_subset (mem_filter.mp h).2.2)
  · intro T h
    exact union_sdiff_cancel_right (away h).2

/-- Step 1, the first claim: `A e_J = c_j` times the function "`K` avoids `J`". -/
lemma apply_e (hk : 1 ≤ k) {J : Finset (Fin n)} (hJ : J.card ≤ k) :
    adj n k *ᵥ e J = c n k J.card • av J := by
  funext K
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  have eq : ∑ L ∈ (kneserGraph n k).neighborFinset K, e J L =
      ((univ.filter fun L : Vert n k => Disjoint K.1 L.1 ∧ J ⊆ L.1).card : ℝ) := by
    simp only [e, SimpleGraph.neighborFinset_eq_filter, joined hk]
    rw [sum_boole, filter_filter]
  rw [eq]
  by_cases d : Disjoint J K.1
  · simp [count hJ K d, av, d, c]
  · rw [filter_eq_empty_iff.mpr]
    · simp [av, d]
    · rintro L - ⟨a, b⟩
      exact d (a.symm.mono_left b)

/-- A product of functions `e_{a}` with `a ∈ I` is `e_I`. -/
lemma prod_e (I : Finset (Fin n)) : (∏ a ∈ I, e (k := k) {a}) = e I := by
  funext K
  simp only [Finset.prod_apply, e, singleton_subset_iff]
  by_cases h : I ⊆ K.1
  · rw [ite_eq_left h]
    exact prod_eq_one fun a i => ite_eq_left (h i)
  · rw [ite_eq_right h]
    obtain ⟨a, i, j⟩ := not_subset.mp h
    exact prod_eq_zero i (ite_eq_right j)

/-- "`K` avoids `J`" is the product of the functions `1 - e_{a}`. -/
lemma av_prod (J : Finset (Fin n)) : av (k := k) J = ∏ a ∈ J, (1 - e {a}) := by
  funext K
  simp only [Finset.prod_apply, Pi.sub_apply, Pi.one_apply, e, singleton_subset_iff, av]
  by_cases h : Disjoint J K.1
  · rw [ite_eq_left h]
    exact (prod_eq_one fun a i => by simp [disjoint_left.mp h i]).symm
  · rw [ite_eq_right h]
    obtain ⟨a, i, j⟩ := not_disjoint_iff.mp h
    exact (prod_eq_zero i (by simp [j])).symm

lemma av_sum (J : Finset (Fin n)) :
    av (k := k) J = ∑ I ∈ J.powerset, (-1 : ℝ) ^ I.card • e I := by
  rw [av_prod, prod_sub]
  refine sum_congr rfl fun I _ => ?_
  rw [prod_e, prod_const_one, mul_one]
  funext K
  simp

/-- The space of the combinations of the `e_I` with `|I| < j`; in the prose it is `U_{j-1}`. -/
def U (n k j : ℕ) : Submodule ℝ (Vert n k → ℝ) :=
  Submodule.span ℝ {f | ∃ I : Finset (Fin n), I.card < j ∧ e I = f}

lemma mem_U {I : Finset (Fin n)} {j : ℕ} (h : I.card < j) : e I ∈ U n k j :=
  Submodule.subset_span ⟨I, h, rfl⟩

lemma U_mono {i j : ℕ} (h : i ≤ j) : U n k i ≤ U n k j :=
  Submodule.span_mono fun _ ⟨I, a, b⟩ => ⟨I, a.trans_le h, b⟩

/-- Step 1, the second claim: `A e_J - μ_j e_J` needs only smaller sets. -/
lemma step1 (hk : 1 ≤ k) {J : Finset (Fin n)} (hJ : J.card ≤ k) :
    adj n k *ᵥ e J - mu n k J.card • e J ∈ U n k J.card := by
  have eq : adj n k *ᵥ e J - mu n k J.card • e J =
      c n k J.card • ∑ I ∈ J.powerset.erase J, (-1 : ℝ) ^ I.card • e I := by
    rw [apply_e hk hJ, av_sum, ← add_sum_erase _ _ (mem_powerset_self J), smul_add, smul_smul,
      mu, mul_comm (c n k J.card), add_sub_cancel_left]
  rw [eq]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I h => Submodule.smul_mem _ _ (mem_U ?_))
  obtain ⟨a, b⟩ := mem_erase.mp h
  exact card_lt_card ((mem_powerset.mp b).ssubset_of_ne a)

/-- Step 2. `A f - μ_j f ∈ U_{j-1}` for `f ∈ U_j`. -/
lemma lower (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k) {f : Vert n k → ℝ} (hf : f ∈ U n k (j + 1)) :
    adj n k *ᵥ f - mu n k j • f ∈ U n k j := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨I, hI, rfl⟩ := h
    rcases (Nat.lt_succ_iff.mp hI).eq_or_lt with rfl | h
    · exact step1 hk hj
    · have first := U_mono h.le (step1 hk (h.le.trans hj))
      have := Submodule.add_mem _ first (Submodule.smul_mem _ (mu n k I.card) (mem_U h))
      rw [sub_add_cancel] at this
      exact Submodule.sub_mem _ this (Submodule.smul_mem _ _ (mem_U h))
  | zero => simp
  | add f g _ _ a b =>
    have := Submodule.add_mem _ a b
    rwa [sub_add_sub_comm, ← mulVec_add, ← smul_add] at this
  | smul r f _ a =>
    have := Submodule.smul_mem _ r a
    rwa [smul_sub, ← mulVec_smul, smul_comm] at this

/-- Step 2. `U_k` contains all functions, as `e_K` is `1` at `K` and `0` elsewhere. -/
lemma all (f : Vert n k → ℝ) : f ∈ U n k (k + 1) := by
  have eq : f = ∑ K, f K • e K.1 := by
    funext L
    rw [Finset.sum_apply, sum_eq_single L]
    · simp [e]
    · intro K _ ne
      have : ¬ K.1 ⊆ L.1 := fun h =>
        ne (Subtype.ext (eq_of_subset_of_card_le h (by rw [K.2, L.2])))
      simp [e, this]
    · simp
  rw [eq]
  exact Submodule.sum_mem _ fun K _ => Submodule.smul_mem _ _
    (mem_U (Nat.lt_succ_of_le (le_of_eq K.2)))

/-- Step 2. There are no other eigenvalues. -/
lemma step2 (hk : 1 ≤ k) {l : ℝ} {f : Vert n k → ℝ} (h0 : f ≠ 0)
    (h : adj n k *ᵥ f = l • f) : ∃ j ≤ k, l = mu n k j := by
  classical
  have ex : ∃ m, f ∈ U n k m := ⟨_, all f⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find ex := ⟨_, rfl⟩
  have mem : f ∈ U n k m := hm ▸ Nat.find_spec ex
  have le : m ≤ k + 1 := hm ▸ Nat.find_min' ex (all f)
  cases m with
  | zero => exact (h0 (by simpa [U] using mem)).elim
  | succ j =>
    have hj : j ≤ k := by omega
    have out : f ∉ U n k j := Nat.find_min ex (by omega)
    refine ⟨j, hj, ?_⟩
    by_contra ne
    have low := lower hk hj mem
    rw [h, ← sub_smul] at low
    exact out ((Submodule.smul_mem_iff _ (sub_ne_zero.mpr ne)).mp low)

/-- Multiply out a product of differences: from each pair one takes the first or the second. -/
lemma expand {j : ℕ} (p q : Fin j → Vert n k → ℝ) :
    ∏ i, (p i - q i) = ∑ s : Finset (Fin j), (-1 : ℝ) ^ s.card •
      ∏ i, if i ∈ s then q i else p i := by
  rw [prod_sub, powerset_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_ite]
  funext K
  simp only [Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, smul_eq_mul,
    filter_mem_eq_inter, univ_inter, ← sdiff_eq_filter]
  ring

/-- Step 3. The product of the differences `e_{a_i} - e_{b_i}` is an eigenfunction. -/
lemma pairs (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ k) (a b : Fin j → Fin n) (ha : Function.Injective a)
    (hb : Function.Injective b) (ab : ∀ i l, a i ≠ b l) :
    adj n k *ᵥ (∏ i, (e {a i} - e {b i})) = mu n k j • ∏ i, (e {a i} - e {b i}) := by
  let g (s : Finset (Fin j)) (i : Fin j) := if i ∈ s then b i else a i
  have inj (s) : Function.Injective (g s) := by
    intro i l h
    dsimp only [g] at h
    split_ifs at h
    exacts [hb h, (ab _ _ h.symm).elim, (ab _ _ h).elim, ha h]
  let J (s : Finset (Fin j)) := univ.image (g s)
  have size (s) : (J s).card = j := by simp [J, card_image_of_injective _ (inj s)]
  have one (s : Finset (Fin j)) : (∏ i, if i ∈ s then e (k := k) {b i} else e {a i}) = e (J s) := by
    rw [← prod_e, prod_image fun _ _ _ _ h => inj s h]
    exact prod_congr rfl fun i _ => by dsimp only [g]; split_ifs <;> rfl
  have two (s : Finset (Fin j)) :
      (∏ i, if i ∈ s then 1 - e (k := k) {b i} else 1 - e {a i}) = av (J s) := by
    rw [av_prod, prod_image fun _ _ _ _ h => inj s h]
    exact prod_congr rfl fun i _ => by dsimp only [g]; split_ifs <;> rfl
  calc
    _ = ∑ s : Finset (Fin j), (-1 : ℝ) ^ s.card • (adj n k *ᵥ e (J s)) := by
      rw [expand, mulVec_sum]
      exact sum_congr rfl fun s _ => by rw [one, mulVec_smul]
    _ = c n k j • ∑ s : Finset (Fin j), (-1 : ℝ) ^ s.card • av (J s) := by
      rw [smul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [apply_e hk ((size s).trans_le hj), size, smul_comm]
    _ = c n k j • ∏ i, ((1 - e {a i}) - (1 - e {b i})) := by
      rw [expand]
      simp only [two]
    _ = _ := by
      have (i : Fin j) : (1 - e (k := k) {a i}) - (1 - e {b i}) = -(e {a i} - e {b i}) := by ring
      simp only [this, prod_neg, card_univ, Fintype.card_fin]
      funext K
      simp [mu]
      ring

/-- Step 3. Every number `μ_j` occurs. -/
lemma step3 (hk : 1 ≤ k) (hn : 2 * k ≤ n) {j : ℕ} (hj : j ≤ k) :
    ∃ f : Vert n k → ℝ, f ≠ 0 ∧ adj n k *ᵥ f = mu n k j • f := by
  let a (i : Fin j) : Fin n := ⟨i, by omega⟩
  let b (i : Fin j) : Fin n := ⟨j + i, by omega⟩
  refine ⟨_, ?_, pairs hk hj a b (fun i l h => by simpa [a, Fin.ext_iff] using h)
    (fun i l h => by simpa [b, Fin.ext_iff] using h)
    (fun i l h => by simp [a, b, Fin.ext_iff] at h; omega)⟩
  -- The first `j` elements, and `k - j` elements after the pairs.
  let g (i : Fin k) : Fin n := if i.val < j then ⟨i, by omega⟩ else ⟨j + i, by omega⟩
  have inj : Function.Injective g := by
    intro i l h
    dsimp only [g] at h
    split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega
  let K : Vert n k := ⟨univ.image g, by
    change (univ.image g).card = k
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]⟩
  have hA (i : Fin j) : a i ∈ K.1 :=
    mem_image.mpr ⟨⟨i, by omega⟩, mem_univ _, by simp [g, a]⟩
  have hB (i : Fin j) : b i ∉ K.1 := by
    intro h
    obtain ⟨l, -, h⟩ := mem_image.mp h
    dsimp only [g, b] at h
    split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega
  intro zero
  have := congrFun zero K
  simp [Finset.prod_apply, e, hA, hB] at this

/-- Step 4. `c_j ≥ c_{j+1}`. -/
lemma decreasing (hn : 2 * k ≤ n) {j : ℕ} (hj : j < k) : c n k (j + 1) ≤ c n k j := by
  obtain ⟨N, hN⟩ : ∃ N, n - k - j = N + 1 := ⟨n - k - j - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, k - j = r + 1 := ⟨k - j - 1, by omega⟩
  unfold c
  rw [show n - k - (j + 1) = N by omega, show k - (j + 1) = r by omega, hN, hr,
    Nat.choose_succ_succ]
  exact_mod_cast Nat.le_add_right _ _

/-- Step 4. The least of the numbers is `μ_1`. -/
lemma step4 (hn : 2 * k ≤ n) {j : ℕ} (hj : j ≤ k) : mu n k 1 ≤ mu n k j := by
  have pos (i) : 0 ≤ c n k i := Nat.cast_nonneg _
  rcases j.even_or_odd with h | h
  · simp only [mu, h.neg_one_pow, pow_one, one_mul]
    linarith [pos 1, pos j]
  · have mono : ∀ i, 1 ≤ i → i ≤ k → c n k i ≤ c n k 1 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i _ ih => exact fun h => (decreasing hn (by omega)).trans (ih (by omega))
    simp only [mu, h.neg_one_pow, pow_one]
    linarith [mono j h.pos hj]

/-- comb.second-proofs.kneser-spectrum.proof. (a) The eigenvalues of the adjacency matrix are the
numbers `μ_0, …, μ_k`; (b) the least one is `μ_1`; the numbers for the Petersen graph. -/
theorem kneser_spectrum :
    (∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n →
      {l : ℝ | Module.End.HasEigenvalue (adj n k).mulVecLin l} =
        {l | ∃ j ≤ k, l = (-1) ^ j * ((n - k - j).choose (k - j) : ℝ)} ∧
      IsLeast {l : ℝ | Module.End.HasEigenvalue (adj n k).mulVecLin l}
        (-((n - k - 1).choose (k - 1) : ℝ))) ∧
    {l : ℝ | Module.End.HasEigenvalue (adj 5 2).mulVecLin l} = {3, -2, 1} := by
  have main (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
      {l : ℝ | Module.End.HasEigenvalue (adj n k).mulVecLin l} = {l | ∃ j ≤ k, l = mu n k j} := by
    ext l
    constructor
    · intro h
      obtain ⟨f, hf⟩ := h.exists_hasEigenvector
      exact step2 hk hf.2 (by simpa using hf.apply_eq_smul)
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨f, h0, hf⟩ := step3 hk hn hj
      exact Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hf), h0⟩)
  refine ⟨fun n k hk hn => ⟨main n k hk hn, ?_⟩, ?_⟩
  · rw [main n k hk hn, show (-((n - k - 1).choose (k - 1) : ℝ)) = mu n k 1 by simp [mu, c]]
    exact ⟨⟨1, hk, rfl⟩, by rintro _ ⟨j, hj, rfl⟩; exact step4 hn hj⟩
  · rw [main 5 2 (by omega) (by omega)]
    have m0 : mu 5 2 0 = 3 := by norm_num [mu, c]
    have m1 : mu 5 2 1 = -2 := by norm_num [mu, c]
    have m2 : mu 5 2 2 = 1 := by norm_num [mu, c]
    ext l
    constructor
    · rintro ⟨j, hj, rfl⟩
      interval_cases j <;> simp [m0, m1, m2]
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, by omega, m0.symm⟩, ⟨1, by omega, m1.symm⟩, ⟨2, le_rfl, m2.symm⟩]

end Arche.Lessons.CombSecondProofs.KneserSpectrum
