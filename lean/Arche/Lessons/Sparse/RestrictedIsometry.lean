import Arche.Lessons.Sparse.NullSpace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Sort

/-! `ana.sparse.restricted-isometry`: a matrix that almost keeps the length of sparse vectors
recovers them. -/

namespace Arche.Lessons.Sparse.RestrictedIsometry

open Finset Matrix Shared NullSpace

variable {m n : ℕ}

/-- The Euclidean length. -/
noncomputable def len (x : Fin n → ℝ) : ℝ := √(Shared.sq x)

lemma sq_nonneg' (x : Fin n → ℝ) : 0 ≤ Shared.sq x := sum_nonneg fun _ _ => sq_nonneg _

lemma len_nonneg (x : Fin n → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _

lemma len_sq (x : Fin n → ℝ) : len x ^ 2 = Shared.sq x := Real.sq_sqrt (sq_nonneg' x)

lemma sq_eq_zero {x : Fin n → ℝ} (h : Shared.sq x = 0) : x = 0 := by
  funext i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp h i (mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.mp this

lemma len_eq_zero {x : Fin n → ℝ} (h : len x = 0) : x = 0 :=
  sq_eq_zero (by rw [← len_sq, h]; norm_num)

/-- The square of the length of a combination of two vectors. -/
lemma sq_comb (a b : ℝ) (u v : Fin n → ℝ) :
    Shared.sq (a • u + b • v) = a ^ 2 * Shared.sq u + 2 * (a * b) * (u ⬝ᵥ v) + b ^ 2 * Shared.sq v := by
  simp only [Shared.sq, dotProduct, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => by ring

lemma dot_self (x : Fin n → ℝ) : x ⬝ᵥ x = Shared.sq x := sum_congr rfl fun _ _ => (pow_two _).symm

/-- The part on `S` as a sum over `S`. -/
lemma sum_part (f : ℝ → ℝ) (h0 : f 0 = 0) (S : Finset (Fin n)) (x : Fin n → ℝ) :
    ∑ i, f (part S x i) = ∑ i ∈ S, f (x i) := by
  rw [← sum_subset (subset_univ S) fun i _ hi => by simp [part, hi, h0]]
  exact sum_congr rfl fun i hi => by simp [part, hi]

lemma sq_part (S : Finset (Fin n)) (x : Fin n → ℝ) : Shared.sq (part S x) = ∑ i ∈ S, x i ^ 2 :=
  sum_part (· ^ 2) (by norm_num) S x

lemma l1_part (S : Finset (Fin n)) (x : Fin n → ℝ) : l1 (part S x) = ∑ i ∈ S, |x i| :=
  sum_part (|·|) abs_zero S x

lemma supp_part (S : Finset (Fin n)) (x : Fin n → ℝ) : supp (part S x) ⊆ S := by
  intro i hi
  by_contra hS
  exact mem_supp.mp hi (by simp [part, hS])

/-- The least number exists: every matrix has a restricted isometry constant of every order. -/
theorem constant_exists (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ∃ δ, IsIsometryConstant A k δ := by
  let C := ∑ i, ∑ j, A i j ^ 2
  have hC : ∀ x, Shared.sq (A *ᵥ x) ≤ C * Shared.sq x := fun x => by
    simp only [C, sum_mul]
    exact sum_le_sum fun i _ => by
      rw [← sum_mul]
      exact sum_mul_sq_le_sq_mul_sq univ (A i) x
  have hne : {δ | KeepsLength A k δ}.Nonempty := by
    refine ⟨max 1 C, le_max_of_le_left zero_le_one, fun x _ => ⟨?_, ?_⟩⟩
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith [le_max_left 1 C]) (sq_nonneg' x)).trans
        (sq_nonneg' _)
    · exact (hC x).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right 1 C])
        (sq_nonneg' x))
  have hcl : IsClosed {δ | KeepsLength A k δ} := by
    have e : {δ | KeepsLength A k δ} = Set.Ici 0 ∩ ⋂ x, ⋂ (_ : IsSparse k x),
        {δ : ℝ | (1 - δ) * Shared.sq x ≤ Shared.sq (A *ᵥ x)} ∩ {δ | Shared.sq (A *ᵥ x) ≤ (1 + δ) * Shared.sq x} := by
      ext δ
      simp [KeepsLength]
    rw [e]
    refine isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun _ => ?_)
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hb : BddBelow {δ | KeepsLength A k δ} := ⟨0, fun _ h => h.1⟩
  exact ⟨_, hcl.csInf_mem hne hb, fun _ h => csInf_le hb h⟩

/-- Step 1: the images of vectors with disjoint supports are almost perpendicular. The vectors
`|v| u` and `|u| v` of equal length take the place of the two unit vectors. -/
lemma almost_perpendicular {A : Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {δ : ℝ}
    (hA : KeepsLength A k δ) {u v : Fin n → ℝ} (hd : Disjoint (supp u) (supp v))
    (hk : (supp u).card + (supp v).card ≤ k) :
    |(A *ᵥ u) ⬝ᵥ (A *ᵥ v)| ≤ δ * (len u * len v) := by
  rcases (len_nonneg u).eq_or_lt with hu | hu
  · simp [len_eq_zero hu.symm, len, Shared.sq]
  rcases (len_nonneg v).eq_or_lt with hv | hv
  · simp [len_eq_zero hv.symm, len, Shared.sq]
  have huv : u ⬝ᵥ v = 0 := sum_eq_zero fun i _ => by
    by_cases hi : i ∈ supp u
    · have := Finset.disjoint_left.mp hd hi
      rw [mem_supp, not_not] at this
      simp [this]
    · rw [mem_supp, not_not] at hi
      simp [hi]
  have sparse : ∀ a b : ℝ, IsSparse k (a • u + b • v) := fun a b => by
    refine (card_le_card (t := supp u ∪ supp v) fun i hi => ?_).trans ((card_union_le _ _).trans hk)
    rw [mem_union, mem_supp, mem_supp]
    by_contra! h
    exact mem_supp.mp hi (by simp [h.1, h.2])
  have hp := hA.2 _ (sparse (len v) (len u))
  have hm := hA.2 _ (sparse (len v) (-len u))
  simp only [mulVec_add, mulVec_smul, sq_comb, huv, neg_sq] at hp hm
  rw [← len_sq u, ← len_sq v] at hp hm
  have hpos : 0 < len u * len v := mul_pos hu hv
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [hp.1, hm.2]
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [hp.2, hm.1]

/-- Sort the indices outside `S` by the size of the entries and cut the list into blocks with `s`
elements. The blocks are numbered from `0`, and they are empty from the number `N` on. -/
lemma blocks (h : Fin n → ℝ) (S : Finset (Fin n)) {s : ℕ} (hs : 1 ≤ s) :
    ∃ (N : ℕ) (T : ℕ → Finset (Fin n)), (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
      (∀ i, i ∈ Sᶜ ↔ ∃ j < N, i ∈ T j) ∧ T N = ∅ ∧ (∀ j, (T j).card ≤ s) ∧
      ∀ j, ∀ i ∈ T (j + 1), (T j).card = s ∧ ∀ k ∈ T j, |h i| ≤ |h k| := by
  classical
  let N := Sᶜ.card
  let f : Fin N ≃ (Sᶜ : Finset (Fin n)) := Sᶜ.equivFin.symm
  let g : Fin N → ℝ := fun p => -|h (f p)|
  let e : Fin N ≃ (Sᶜ : Finset (Fin n)) := (Tuple.sort g).trans f
  have sorted : ∀ p q, p ≤ q → |h (e q)| ≤ |h (e p)| := fun p q hpq =>
    neg_le_neg_iff.mp (Tuple.monotone_sort g hpq)
  let ε : Fin N ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let P : ℕ → Finset (Fin N) := fun j => univ.filter fun p => (p : ℕ) / s = j
  have hP : ∀ j p, p ∈ P j ↔ j * s ≤ p ∧ (p : ℕ) < j * s + s := fun j p => by
    simp only [P, mem_filter, mem_univ, true_and]
    rw [Nat.div_eq_iff (by omega)]
    omega
  have hle : ∀ j, (P j).card ≤ s := fun j => by
    have h1 : ((P j).map Fin.valEmbedding) ⊆ Ico (j * s) (j * s + s) := fun a ha => by
      obtain ⟨p, hp, rfl⟩ := mem_map.mp ha
      exact mem_Ico.mpr ((hP j p).mp hp)
    simpa using card_le_card h1
  refine ⟨N, fun j => (P j).map ε, fun i j hij => ?_, fun i => ⟨fun hi => ?_, ?_⟩, ?_,
    fun j => by simpa using hle j, fun j i hi => ?_⟩
  · refine (disjoint_map ε).mpr (Finset.disjoint_left.mpr fun p hp hq => hij ?_)
    exact (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
  · refine ⟨(e.symm ⟨i, hi⟩ : ℕ) / s, (Nat.div_le_self _ _).trans_lt (Fin.is_lt _), ?_⟩
    exact mem_map.mpr ⟨e.symm ⟨i, hi⟩, by simp [P], by simp [ε]⟩
  · rintro ⟨j, _, hj⟩
    obtain ⟨p, _, rfl⟩ := mem_map.mp hj
    exact (e p).2
  · rw [map_eq_empty]
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have := ((hP N p).mp hp).1
    have := Nat.le_mul_of_pos_right N hs
    omega
  · obtain ⟨p, hp, rfl⟩ := mem_map.mp hi
    have hp' := ((hP _ p).mp hp).1
    rw [add_mul, one_mul] at hp'
    constructor
    · rw [card_map]
      refine le_antisymm (hle j) ?_
      have h1 : Ico (j * s) (j * s + s) ⊆ (P j).map Fin.valEmbedding := fun a ha => by
        have ha' := mem_Ico.mp ha
        exact mem_map.mpr ⟨⟨a, by omega⟩, (hP j _).mpr ha', rfl⟩
      simpa using card_le_card h1
    · intro k hk
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hk
      have := ((hP j q).mp hq).2
      exact sorted q p (Fin.le_def.mpr (by omega))

/-- Step 2 for one block: its length is controlled by the sum of the block before it. -/
lemma next_block {h : Fin n → ℝ} {T T' : Finset (Fin n)} {s : ℕ} (hs : 1 ≤ s) (hc : T'.card ≤ s)
    (hT : ∀ i ∈ T', T.card = s ∧ ∀ k ∈ T, |h i| ≤ |h k|) :
    len (part T' h) ≤ 1 / √s * l1 (part T h) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hl : 0 ≤ l1 (part T h) := sum_nonneg fun _ _ => abs_nonneg _
  have entry : ∀ i ∈ T', |h i| ≤ l1 (part T h) / s := fun i hi => by
    obtain ⟨hcard, hk⟩ := hT i hi
    rw [le_div_iff₀ hs0, l1_part, mul_comm, ← hcard, ← nsmul_eq_mul]
    exact card_nsmul_le_sum T _ _ hk
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc Shared.sq (part T' h) = ∑ i ∈ T', h i ^ 2 := sq_part _ _
    _ ≤ T'.card • (l1 (part T h) / s) ^ 2 := sum_le_card_nsmul _ _ _ fun i hi => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (entry i hi) 2
    _ ≤ s * (l1 (part T h) / s) ^ 2 := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
    _ = (1 / √s * l1 (part T h)) ^ 2 := by
        rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hs0.le]
        field_simp

/-- Steps 2 to 4: a kernel vector is not concentrated on `s` places. -/
lemma not_concentrated {A : Matrix (Fin m) (Fin n) ℝ} {s : ℕ} (hs : 1 ≤ s) {δ : ℝ}
    (hA : KeepsLength A (2 * s) δ) (hδ : δ < √2 - 1) : NullSpaceProperty A s := by
  intro h h0 hker S hS
  obtain ⟨N, T, hdis, hun, hN, hcard, hord⟩ := blocks h S hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.mpr hs0
  have r2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r2pos : 0 < √(2 : ℝ) := by positivity
  have hδ0 := hA.1
  have hδ1 : δ < 1 := by nlinarith
  have hST : ∀ j, Disjoint S (T j) := fun j => Finset.disjoint_left.mpr fun i hi hj => by
    by_cases hjN : j < N
    · exact mem_compl.mp ((hun i).mpr ⟨j, hjN, hj⟩) hi
    · -- a block with a later number is empty as well
      have : ∀ d, T (N + d) = ∅ := fun d => by
        induction d with
        | zero => exact hN
        | succ d ih =>
          refine eq_empty_of_forall_notMem fun i hi => ?_
          have := (hord (N + d) i hi).1
          rw [ih, card_empty] at this
          omega
      rw [← Nat.add_sub_cancel' (not_lt.mp hjN), this] at hj
      exact notMem_empty _ hj
  -- a sum over the complement of `S` is the sum over all blocks
  have hbi : Sᶜ = (range N).biUnion T := by
    ext i
    rw [hun]
    simp
  have hsum : ∀ f : Fin n → ℝ, ∑ i ∈ Sᶜ, f i = ∑ j ∈ range N, ∑ i ∈ T j, f i := fun f => by
    rw [hbi, sum_biUnion fun i _ j _ hij => hdis i j hij]
  let L := l1 (part Sᶜ h)
  have hL0 : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  let R := ∑ j ∈ range N, len (part (T (j + 1)) h)
  -- Step 2
  have step2 : R ≤ 1 / √s * L := by
    have : L = ∑ j ∈ range N, l1 (part (T j) h) := by
      simp only [L, l1_part]
      exact hsum _
    rw [this, mul_sum]
    exact sum_le_sum fun j _ => next_block hs (hcard _) (hord j)
  -- Step 3
  let hT := part S h + part (T 0) h
  have sqT : Shared.sq hT = Shared.sq (part S h) + Shared.sq (part (T 0) h) := by
    simp only [Shared.sq, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hT, part, hi, Finset.disjoint_left.mp (hST 0) hi]
    · simp [hT, part, hi]
  have sparseT : IsSparse (2 * s) hT := by
    refine (card_le_card (t := S ∪ T 0) fun i hi => ?_).trans ((card_union_le _ _).trans
      (by have := hcard 0; omega))
    rw [mem_union]
    by_contra! hc
    exact mem_supp.mp hi (by simp [hT, part, hc.1, hc.2])
  have split : h = hT + ∑ j ∈ range N, part (T (j + 1)) h := by
    have h1 : part Sᶜ h = ∑ j ∈ range (N + 1), part (T j) h := by
      funext i
      rw [Finset.sum_apply]
      by_cases hi : i ∈ S
      · simp [part, hi, fun j => Finset.disjoint_left.mp (hST j) hi]
      · obtain ⟨j, hj, hij⟩ := (hun i).mp (mem_compl.mpr hi)
        rw [sum_eq_single j (fun k _ hk => by
          simp [part, Finset.disjoint_left.mp (hdis j k hk.symm) hij])
          (fun hj' => absurd (mem_range.mpr (by omega)) hj')]
        simp [part, hi, hij]
    rw [sum_range_succ'] at h1
    have h2 := part_add_part (disjoint_compl_right (a := S)) (x := h) (by simp)
    rw [h1] at h2
    calc h = part S h + (∑ j ∈ range N, part (T (j + 1)) h + part (T 0) h) := h2.symm
      _ = _ := by simp only [hT]; abel
  have image : A *ᵥ hT = -∑ j ∈ range N, A *ᵥ part (T (j + 1)) h := by
    rw [eq_neg_iff_add_eq_zero, ← mulVec_sum, ← mulVec_add, ← split, hker]
  have perp : ∀ (U : Finset (Fin n)) j, U.card ≤ s → Disjoint U (T (j + 1)) →
      -((A *ᵥ part U h) ⬝ᵥ (A *ᵥ part (T (j + 1)) h)) ≤
        δ * (len (part U h) * len (part (T (j + 1)) h)) := fun U j hU hd => by
    refine (neg_le_abs _).trans (almost_perpendicular hA ?_ ?_)
    · exact disjoint_of_subset_left (supp_part _ _) (disjoint_of_subset_right (supp_part _ _) hd)
    · have := card_le_card (supp_part U h)
      have := card_le_card (supp_part (T (j + 1)) h)
      have := hcard (j + 1)
      omega
  have key : (1 - δ) * len hT ^ 2 ≤ δ * (len (part S h) + len (part (T 0) h)) * R := by
    calc (1 - δ) * len hT ^ 2 ≤ Shared.sq (A *ᵥ hT) := by
          rw [len_sq]
          exact (hA.2 _ sparseT).1
      _ = ∑ j ∈ range N, -((A *ᵥ hT) ⬝ᵥ (A *ᵥ part (T (j + 1)) h)) := by
          rw [← dot_self]
          nth_rw 2 [image]
          rw [dotProduct_neg, dotProduct_sum, sum_neg_distrib]
      _ ≤ ∑ j ∈ range N, δ * (len (part S h) + len (part (T 0) h)) *
            len (part (T (j + 1)) h) := by
          refine sum_le_sum fun j _ => ?_
          have h1 := perp S j hS (hST _)
          have h2 := perp (T 0) j (hcard 0) (hdis _ _ (by omega))
          simp only [hT, mulVec_add, add_dotProduct]
          linarith
      _ = _ := by rw [← mul_sum]
  have two : len (part S h) + len (part (T 0) h) ≤ √2 * len hT := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg r2pos.le (len_nonneg _)) |>.2
    rw [mul_pow, r2, len_sq, sqT, ← len_sq, ← len_sq]
    nlinarith [sq_nonneg (len (part S h) - len (part (T 0) h))]
  let ρ := √2 * δ / (1 - δ)
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (by linarith)
  have step3 : len hT ≤ ρ / √s * L := by
    rcases (len_nonneg hT).eq_or_lt with hz | hz
    · rw [← hz]
      positivity
    have h1 : (1 - δ) * len hT ≤ √2 * δ * (1 / √s * L) := by
      refine le_of_mul_le_mul_right ?_ hz
      calc (1 - δ) * len hT * len hT ≤ δ * (len (part S h) + len (part (T 0) h)) * R := by
            rw [mul_assoc, ← pow_two]
            exact key
        _ ≤ δ * (√2 * len hT) * (1 / √s * L) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left two hδ0) step2
              (sum_nonneg fun _ _ => len_nonneg _) ?_
            exact mul_nonneg hδ0 (mul_nonneg r2pos.le hz.le)
        _ = _ := by ring
    calc len hT ≤ √2 * δ * (1 / √s * L) / (1 - δ) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
      _ = _ := by simp only [ρ]; ring
  -- Step 4
  have hρ1 : ρ < 1 := by
    rw [div_lt_one (by linarith)]
    nlinarith
  have cs : l1 (part S h) ≤ √s * len (part S h) := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hrs.le (len_nonneg _)) |>.2
    rw [mul_pow, Real.sq_sqrt hs0.le, len_sq, l1_part, sq_part]
    calc (∑ i ∈ S, |h i|) ^ 2 ≤ S.card * ∑ i ∈ S, |h i| ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ s * ∑ i ∈ S, h i ^ 2 := by
          simp only [sq_abs]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS)
            (sum_nonneg fun _ _ => sq_nonneg _)
  have le : l1 (part S h) ≤ ρ * L := by
    calc l1 (part S h) ≤ √s * len (part S h) := cs
      _ ≤ √s * len hT := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by rw [sqT]; linarith [sq_nonneg' (part (T 0) h)])) hrs.le
      _ ≤ √s * (ρ / √s * L) := mul_le_mul_of_nonneg_left step3 hrs.le
      _ = ρ * L := by field_simp
  have hLpos : 0 < L := by
    refine hL0.lt_of_ne fun hz => h0 ?_
    have h1 : l1 (part S h) = 0 :=
      le_antisymm (by rw [← hz, mul_zero] at le; exact le) (sum_nonneg fun _ _ => abs_nonneg _)
    have h2 : l1 h = 0 := by rw [l1_split S, h1]; simpa [L] using hz.symm
    funext i
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (h i)).mp h2 i
      (mem_univ i))
  calc l1 (part S h) ≤ ρ * L := le
    _ < 1 * L := mul_lt_mul_of_pos_right hρ1 hLpos
    _ = L := one_mul L

/-- `ana.sparse.restricted-isometry.proof`. If the restricted isometry constant of order `2s` is
less than `√2 - 1`, then every `s`-sparse vector is recovered by the smallest sum of absolute
values. The constant exists for every matrix and every order. -/
theorem restrictedIsometry (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ k, ∃ δ, IsIsometryConstant A k δ) ∧
    ∀ s : ℕ, 1 ≤ s → ∀ δ, IsIsometryConstant A (2 * s) δ → δ < √2 - 1 →
      ∀ x, IsSparse s x → ∀ z, z ≠ x → A *ᵥ z = A *ᵥ x → l1 x < l1 z :=
  ⟨constant_exists A, fun s hs _ hδ hlt => (nullSpace A s).mpr (not_concentrated hs hδ.1 hlt)⟩

end Arche.Lessons.Sparse.RestrictedIsometry
