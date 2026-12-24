import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace Arche.Lessons.SecondProofs.SteinitzLemma

open Finset Module

section

open scoped Classical

variable {ι : Type*}

/-! ### Step 1: move along a linear relation -/

/-- The indices in `s` whose coordinate lies strictly between zero and one. -/
noncomputable def frac (s : Finset ι) (t : ι → ℝ) : Finset ι := {i ∈ s | 0 < t i ∧ t i < 1}

lemma mem_frac {s : Finset ι} {t : ι → ℝ} {i : ι} :
    i ∈ frac s t ↔ i ∈ s ∧ 0 < t i ∧ t i < 1 := by simp [frac]

lemma frac_subset (s : Finset ι) (t : ι → ℝ) : frac s t ⊆ s := filter_subset _ _

/-- Let the parameter grow until one of the coordinates is zero or one for the first time. -/
lemma firstTime {F : Finset ι} {t r : ι → ℝ} (ht : ∀ i ∈ F, 0 < t i ∧ t i < 1)
    (hr : ∃ i ∈ F, r i ≠ 0) :
    ∃ x : ℝ, (∀ i ∈ F, 0 ≤ t i + x * r i ∧ t i + x * r i ≤ 1) ∧
      ∃ i ∈ F, t i + x * r i = 0 ∨ t i + x * r i = 1 := by
  let τ : ι → ℝ := fun i => if 0 < r i then (1 - t i) / r i else t i / (-r i)
  obtain ⟨i₀, h₀, hr₀⟩ := hr
  obtain ⟨j, hj, least⟩ := exists_min_image {i ∈ F | r i ≠ 0} τ ⟨i₀, by simp [h₀, hr₀]⟩
  simp only [mem_filter] at hj least
  have nonneg : 0 ≤ τ j := by
    obtain ⟨h1, h2⟩ := ht j hj.1
    simp only [τ]
    split_ifs with h
    · exact div_nonneg (by linarith) h.le
    · exact div_nonneg h1.le (by linarith)
  refine ⟨τ j, fun i hi => ?_, j, hj.1, ?_⟩
  · obtain ⟨h1, h2⟩ := ht i hi
    rcases lt_trichotomy (r i) 0 with h | h | h
    · have l := least i ⟨hi, h.ne⟩
      have e : τ i = t i / (-r i) := by simp [τ, h.le]
      rw [e, le_div_iff₀ (by linarith)] at l
      constructor <;> nlinarith
    · rw [h, mul_zero, add_zero]; exact ⟨h1.le, h2.le⟩
    · have l := least i ⟨hi, h.ne'⟩
      have e : τ i = (1 - t i) / r i := by simp [τ, h]
      rw [e, le_div_iff₀ h] at l
      constructor <;> nlinarith
  · rcases lt_or_gt_of_ne hj.2 with h | h
    · left
      have e : τ j = t j / (-r j) := by simp [τ, h.le]
      have := h.ne
      rw [e]; field_simp; ring
    · right
      have e : τ j = (1 - t j) / r j := by simp [τ, h]
      rw [e, div_mul_cancel₀ _ h.ne']; ring

/-- Step 1. The coefficients can be changed, with the same sum, so that at most as many of them
are fractional as the dimension says. -/
lemma step1 {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (s : Finset ι) (u : ι → V) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1) :
    ∃ t' : ι → ℝ, (∀ i ∈ s, 0 ≤ t' i ∧ t' i ≤ 1) ∧ ∑ i ∈ s, t' i • u i = ∑ i ∈ s, t i • u i ∧
      #(frac s t') ≤ finrank ℝ V := by
  let Q : ℕ → Prop := fun n => ∃ t' : ι → ℝ, (∀ i ∈ s, 0 ≤ t' i ∧ t' i ≤ 1) ∧
    ∑ i ∈ s, t' i • u i = ∑ i ∈ s, t i • u i ∧ #(frac s t') = n
  have ex : ∃ n, Q n := ⟨_, t, ht, rfl, rfl⟩
  obtain ⟨t', h1, h2, h3⟩ := Nat.find_spec ex
  refine ⟨t', h1, h2, ?_⟩
  by_contra! big
  set F := frac s t'
  have dep : ¬ LinearIndependent ℝ (fun i : F => u i) := fun li => by
    have := li.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨g, hg, ⟨j, hj⟩, hne⟩ := Fintype.not_linearIndependent_iff.mp dep
  let r : ι → ℝ := fun i => if h : i ∈ F then g ⟨i, h⟩ else 0
  have rel : ∑ i ∈ F, r i • u i = 0 := by
    rw [← sum_coe_sort, ← hg]
    exact sum_congr rfl (fun i _ => by simp [r])
  obtain ⟨x, hx, k, hk, end_⟩ := firstTime (F := F) (t := t') (r := r)
    (fun i hi => (mem_frac.mp hi).2) ⟨j, hj, by simpa [r, hj] using hne⟩
  let t'' : ι → ℝ := fun i => t' i + x * r i
  have off (i : ι) (hi : i ∉ F) : t'' i = t' i := by simp [t'', r, hi]
  have fewer : #(frac s t'') < #F := by
    refine card_lt_card (ssubset_iff_of_subset (fun i hi => ?_) |>.mpr ⟨k, hk, fun hk' => ?_⟩)
    · by_contra no
      rw [mem_frac, off i no] at hi
      exact no (mem_frac.mpr hi)
    · have := (mem_frac.mp hk').2
      rcases end_ with h | h
      · exact this.1.ne' h
      · exact this.2.ne h
  rw [h3] at fewer
  refine Nat.find_min ex fewer ⟨t'', fun i hi => ?_, ?_, rfl⟩
  · by_cases h : i ∈ F
    · exact hx i h
    · rw [off i h]; exact h1 i hi
  · rw [← h2]
    have : ∑ i ∈ s, (x * r i) • u i = 0 := by
      rw [← sum_subset (frac_subset s t') (fun i _ hi => by
        rw [show r i = 0 from dite_eq_right hi, mul_zero, zero_smul])]
      simp_rw [mul_smul]
      rw [← smul_sum, rel, smul_zero]
    simp only [t'', add_smul, sum_add_distrib, this, add_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Step 2: rounding -/

/-- Step 2, for a finite family of vectors. -/
lemma rounding (s : Finset ι) (v : ι → E) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) (l : ι → ℝ)
    (hl : ∀ i ∈ s, 0 ≤ l i ∧ l i ≤ 1) :
    ∃ μ : ι → ℝ, (∀ i, μ i = 0 ∨ μ i = 1) ∧
      ‖∑ i ∈ s, l i • v i - ∑ i ∈ s, μ i • v i‖ ≤ finrank ℝ E := by
  obtain ⟨t, h1, h2, h3⟩ := step1 s v l hl
  refine ⟨fun i => if t i = 1 then 1 else 0, fun i => ?_, ?_⟩
  · by_cases h : t i = 1 <;> simp [h]
  rw [← h2, ← sum_sub_distrib]
  have zero (i : ι) (hi : i ∈ s) (hf : i ∉ frac s t) :
      t i • v i - (if t i = 1 then (1:ℝ) else 0) • v i = 0 := by
    by_cases h : t i = 1
    · simp [h]
    · have : t i = 0 := by
        by_contra h0
        exact hf (mem_frac.mpr ⟨hi, lt_of_le_of_ne (h1 i hi).1 (Ne.symm h0),
          lt_of_le_of_ne (h1 i hi).2 h⟩)
      simp [this]
  rw [← sum_subset (frac_subset s t) zero]
  calc _ ≤ ∑ i ∈ frac s t, (1:ℝ) := by
        refine norm_sum_le_of_le _ (fun i hi => ?_)
        obtain ⟨his, h0, h1'⟩ := mem_frac.mp hi
        simp only [h1'.ne, ite_false, zero_smul, sub_zero]
        rw [norm_smul, Real.norm_of_nonneg h0.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) h1'.le).trans (hv i his)
    _ = #(frac s t) := by simp
    _ ≤ finrank ℝ E := by exact_mod_cast h3

/-! ### Step 3: a chain of sets -/

/-- The property of the sets `A k` in Step 3, where `k` is the number of elements. -/
def Good (v : ι → E) (A : Finset ι) : Prop :=
  ∃ l : ι → ℝ, (∀ i ∈ A, 0 ≤ l i ∧ l i ≤ 1) ∧ ∑ i ∈ A, l i = #A - (finrank ℝ E : ℝ) ∧
    ∑ i ∈ A, l i • v i = 0

omit [FiniteDimensional ℝ E] in
/-- The start of the chain. -/
lemma start {v : ι → E} {A : Finset ι} (h : finrank ℝ E < #A) (h0 : ∑ i ∈ A, v i = 0) :
    Good v A := by
  have c : (finrank ℝ E : ℝ) < #A := by exact_mod_cast h
  have p : (0:ℝ) < #A := lt_of_le_of_lt (by positivity) c
  refine ⟨fun _ => (#A - (finrank ℝ E : ℝ)) / #A, fun _ _ => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact div_nonneg (by linarith) p.le
  · rw [div_le_one p]; linarith [(Nat.cast_nonneg (finrank ℝ E) : (0:ℝ) ≤ _)]
  · rw [sum_const, nsmul_eq_mul]; field_simp
  · rw [← smul_sum, h0, smul_zero]

/-- Step 3. From a set with more than `d` elements one element can be removed. -/
lemma step3 {v : ι → E} {A : Finset ι} (hA : finrank ℝ E < #A) (g : Good v A) :
    ∃ i ∈ A, Good v (A.erase i) := by
  obtain ⟨l, h1, h2, h3⟩ := g
  have c : (finrank ℝ E : ℝ) + 1 ≤ #A := by exact_mod_cast hA
  set q : ℝ := (#A - 1 - finrank ℝ E) / (#A - finrank ℝ E) with hq
  have q0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have q1 : q ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  obtain ⟨t, b, eq, few⟩ := step1 A (fun i => (v i, (1:ℝ))) (fun i => q * l i) (fun i hi =>
    ⟨mul_nonneg q0 (h1 i hi).1, (mul_le_of_le_one_left (h1 i hi).1 q1).trans (h1 i hi).2⟩)
  have sumv : ∑ i ∈ A, t i • v i = 0 := by
    have := congrArg Prod.fst eq
    simp only [Prod.fst_sum, Prod.smul_fst, mul_smul] at this
    rw [this, ← smul_sum, h3, smul_zero]
  have sum1 : ∑ i ∈ A, t i = #A - 1 - finrank ℝ E := by
    have := congrArg Prod.snd eq
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_one] at this
    rw [this, ← mul_sum, h2, hq, div_mul_cancel₀ _ (by linarith)]
  rw [finrank_prod, finrank_self] at few
  obtain ⟨i, hi, zero⟩ : ∃ i ∈ A, t i = 0 := by
    by_contra! no
    have pos (i : ι) (hi : i ∈ A) : 0 < t i := lt_of_le_of_ne (b i hi).1 (no i hi).symm
    -- the coordinates that are not fractional are one
    have ones : ∑ i ∈ A \ frac A t, t i = #(A \ frac A t) := by
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => ?_)]
      · simp
      · obtain ⟨hi, hf⟩ := mem_sdiff.mp hi
        by_contra h
        exact hf (mem_frac.mpr ⟨hi, pos i hi, lt_of_le_of_ne (b i hi).2 h⟩)
    have sub := frac_subset A t
    have total := sum_sdiff (f := t) sub
    have count : (#(A \ frac A t) : ℝ) + #(frac A t) = #A := by
      exact_mod_cast card_sdiff_add_card_eq_card sub
    have few' : (#(frac A t) : ℝ) ≤ finrank ℝ E + 1 := by exact_mod_cast few
    rcases (frac A t).eq_empty_or_nonempty with e | ne
    · rw [e] at total count ones
      simp only [sum_empty, card_empty, Nat.cast_zero] at total count
      linarith [(Nat.cast_nonneg (finrank ℝ E) : (0:ℝ) ≤ _)]
    · have : 0 < ∑ i ∈ frac A t, t i := sum_pos (fun i hi => (mem_frac.mp hi).2.1) ne
      linarith
  refine ⟨i, hi, t, fun j hj => b j (mem_of_mem_erase hj), ?_, ?_⟩
  · rw [sum_erase _ zero, sum1, card_erase_of_mem hi, Nat.cast_sub (by omega)]
    push_cast; ring
  · rw [sum_erase _ (by rw [zero, zero_smul]), sumv]

/-! ### Step 4: the order -/

omit [FiniteDimensional ℝ E] in
/-- The sum over a set of the chain is short. -/
lemma short {v : ι → E} {A : Finset ι} (hv : ∀ i ∈ A, ‖v i‖ ≤ 1) (g : Good v A) :
    ‖∑ i ∈ A, v i‖ ≤ finrank ℝ E := by
  obtain ⟨l, h1, h2, h3⟩ := g
  have e : ∑ i ∈ A, v i = ∑ i ∈ A, (1 - l i) • v i := by
    simp only [sub_smul, one_smul, sum_sub_distrib, h3, sub_zero]
  rw [e]
  calc _ ≤ ∑ i ∈ A, (1 - l i) := by
        refine norm_sum_le_of_le _ (fun i hi => ?_)
        have := h1 i hi
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        exact mul_le_of_le_one_right (by linarith) (hv i hi)
    _ = finrank ℝ E := by rw [sum_sub_distrib, h2]; simp

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A sum of `k` of the vectors has a norm of at most `k`. -/
lemma listNorm {v : ι → E} (L : List ι) (h : ∀ i ∈ L, ‖v i‖ ≤ 1) :
    ‖(L.map v).sum‖ ≤ L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have h1 := h i (by simp)
    have h2 := ih (fun j hj => h j (by simp [hj]))
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    linarith [norm_add_le (v i) (L.map v).sum]

/-- Step 4 along the chain. An order of a set is a list without repetition. -/
lemma chainOrder {v : ι → E} (A : Finset ι) (hv : ∀ i ∈ A, ‖v i‖ ≤ 1)
    (h : #A ≤ finrank ℝ E ∨ Good v A) :
    ∃ L : List ι, L.Nodup ∧ L.toFinset = A ∧
      ∀ k, ‖((L.take k).map v).sum‖ ≤ finrank ℝ E := by
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  subst hn
  rcases le_or_gt #A (finrank ℝ E) with small | large
  · refine ⟨A.toList, A.nodup_toList, A.toList_toFinset, fun k => ?_⟩
    have := listNorm (v := v) (A.toList.take k)
      (fun i hi => hv i (mem_toList.mp (List.mem_of_mem_take hi)))
    refine this.trans ?_
    rw [List.length_take, length_toList]
    exact_mod_cast (min_le_right _ _).trans small
  · have g := h.resolve_left (by omega)
    obtain ⟨i, hi, g'⟩ := step3 large g
    obtain ⟨L, nd, set, bound⟩ := ih _ (card_erase_lt_of_mem hi) (A.erase i)
      (fun j hj => hv j (mem_of_mem_erase hj)) (Or.inr g') rfl
    have notin : i ∉ L := fun hL => by
      have : i ∈ A.erase i := set ▸ List.mem_toFinset.mpr hL
      simp at this
    have nd' : (L ++ [i]).Nodup := by
      rw [List.nodup_append]
      exact ⟨nd, List.nodup_singleton _, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; exact fun e => notin (e ▸ ha)⟩
    have set' : (L ++ [i]).toFinset = A := by
      rw [List.toFinset_append, set]
      ext j
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [hj]
    refine ⟨L ++ [i], nd', set', fun k => ?_⟩
    rcases le_or_gt k L.length with hk | hk
    · rw [List.take_append_of_le_length hk]; exact bound k
    · rw [List.take_of_length_le (by simp; omega), ← List.sum_toFinset v nd', set']
      exact short hv g

/-- Step 4 for a finite family whose sum is zero. -/
lemma order {v : ι → E} (A : Finset ι) (hv : ∀ i ∈ A, ‖v i‖ ≤ 1) (h0 : ∑ i ∈ A, v i = 0) :
    ∃ L : List ι, L.Nodup ∧ (∀ i, i ∈ L ↔ i ∈ A) ∧
      ∀ k, ‖((L.take k).map v).sum‖ ≤ finrank ℝ E := by
  obtain ⟨L, nd, set, bound⟩ := chainOrder A hv ((le_or_gt _ _).imp_right (fun h => start h h0))
  exact ⟨L, nd, fun i => by rw [← set, List.mem_toFinset], bound⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- ana.second-proofs.steinitz-lemma.proof. Both parts, in a real vector space of dimension `d`
with any norm. The order in (b) is `v (σ 0), v (σ 1), …`. -/
theorem steinitz {d n : ℕ} (hd : finrank ℝ E = d) (v : Fin n → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    (∀ l : Fin n → ℝ, (∀ i, 0 ≤ l i ∧ l i ≤ 1) → ∃ μ : Fin n → ℝ, (∀ i, μ i = 0 ∨ μ i = 1) ∧
      ‖∑ i, l i • v i - ∑ i, μ i • v i‖ ≤ d) ∧
    (∑ i, v i = 0 → ∃ σ : Equiv.Perm (Fin n), ∀ k ≤ n,
      ‖∑ i with (i : Fin n).val < k, v (σ i)‖ ≤ d) := by
  subst hd
  refine ⟨fun l hl => rounding univ v (fun i _ => hv i) l (fun i _ => hl i), fun h0 => ?_⟩
  obtain ⟨L, nd, set, bound⟩ := order univ (fun i _ => hv i) h0
  have len : L.length = n := by
    have all : L.toFinset = univ := by ext i; simp [set]
    rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
  let f : Fin n → Fin n := fun i => L.get (i.cast len.symm)
  have inj : Function.Injective f := fun i j h => by
    have := (List.nodup_iff_injective_get.mp nd) h
    simpa using this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun k hk => ?_⟩
  have prefix_ : ∑ i with (i : Fin n).val < k, v (f i) = ((L.take k).map v).sum := by
    induction k with
    | zero => simp
    | succ k ih =>
      have split : univ.filter (fun i : Fin n => i.val < k + 1) =
          insert ⟨k, hk⟩ (univ.filter (fun i : Fin n => i.val < k)) := by
        ext i; simp [Fin.ext_iff]; omega
      rw [split, sum_insert (by simp), ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by omega : k < L.length), List.map_append, List.sum_append,
        add_comm]
      congr 1
      simp [f]
  simp only [Equiv.ofBijective_apply]
  rw [prefix_]
  exact bound k

end Arche.Lessons.SecondProofs.SteinitzLemma
