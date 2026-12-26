import Mathlib

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Words
open Finset Polynomial
noncomputable section

variable {K : Type*} [Field K]

def valid (α : K) (p : K[X]) : Prop :=
  p.natDegree < 26 ∧ ∀ k : ℕ, k < 17 → p.eval (α ^ k) = 0

def signs (p : K[X]) (i : Fin 26) := p.coeff i.val

def beta (α : K) (i : Fin 26) := α ^ i.val

def moment (α : K) (s : Finset (Fin 26)) (e : Fin 26 → K) (k : ℕ) :=
  ∑ i ∈ s, e i * beta α i ^ k

def locator (α : K) (s : Finset (Fin 26)) : K[X] := ∏ i ∈ s, (X - C (beta α i))

variable {α : K} {s : Finset (Fin 26)} {e : Fin 26 → K}

lemma at_place (hi : Function.Injective (beta α)) (i : Fin 26) :
    (locator α s).eval (beta α i) = 0 ↔ i ∈ s := by
  simp [locator, eval_prod, prod_eq_zero_iff, sub_eq_zero, hi.eq_iff]

lemma combine {u : ℕ → K} {m j : ℕ} (P : K[X]) (hd : P.natDegree ≤ m)
    (hu : ∀ k ≤ m, u (j+k) = moment α s e (j+k)) :
    ∑ k ∈ range (m+1), P.coeff k * u (j+k) =
      moment α s (fun i => e i * P.eval (beta α i)) j := by
  calc
    _ = ∑ k ∈ range (m+1), P.coeff k * moment α s e (j+k) := by
      exact sum_congr rfl fun k hk => congrArg _ (hu k (Nat.le_of_lt_succ (mem_range.mp hk)))
    _ = _ := by
      unfold moment
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_add]
      ring

lemma isolate (hi : Function.Injective (beta α)) {i : Fin 26} (his : i ∈ s)
    {u : ℕ → K} (hu : ∀ k < s.card, u k = moment α s e k) :
    let P := locator α (s.erase i)
    P.eval (beta α i) ≠ 0 ∧ e i = (∑ k ∈ range s.card, P.coeff k * u k) / P.eval (beta α i) := by
  let P := locator α (s.erase i)
  have hn : P.eval (beta α i) ≠ 0 := mt (at_place hi i).mp (notMem_erase i s)
  refine ⟨hn, (eq_div_iff hn).mpr ?_⟩
  have hc : (s.erase i).card + 1 = s.card := card_erase_add_one his
  have h := combine (m := (s.erase i).card) (j := 0) (u := u) (α := α) (s := s) (e := e)
    P (by simp [P, locator]) (fun k hk => hu _ (by omega))
  simp only [zero_add, hc, moment, pow_zero, mul_one] at h
  rw [h, sum_eq_single_of_mem i his]
  intro b hb hbi
  rw [(at_place hi b).mpr (mem_erase.mpr ⟨hbi,hb⟩), mul_zero]

lemma vanish (hi : Function.Injective (beta α)) (hz : ∀ k < s.card, moment α s e k = 0)
    (i : Fin 26) (his : i ∈ s) : e i = 0 := by
  simpa using (isolate hi his (e := e) (u := fun _ => 0) (fun k hk => (hz k hk).symm)).2

variable [DecidableEq K]

def changes (r p : K[X]) := univ.filter (fun i => signs r i ≠ signs p i)

lemma observed {r p : K[X]} (hr : r.natDegree < 26) (hp : valid α p) (k : ℕ) (hk : k < 17) :
    r.eval (α ^ k) = moment α (changes r p) (signs r - signs p) k := by
  have ev (f : K[X]) (hf : f.natDegree < 26) :
      f.eval (α ^ k) = ∑ i : Fin 26, signs f i * beta α i ^ k := by
    rw [eval_eq_sum_range' hf, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    unfold signs beta
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  calc
    _ = r.eval (α ^ k) - p.eval (α ^ k) := by rw [hp.2 k hk, sub_zero]
    _ = _ := by
      rw [ev r hr, ev p hp.1, ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      exact (Finset.sum_subset (filter_subset _ _) (by
        intro i hi hn
        have h : signs r i = signs p i := by simpa [changes] using hn
        simp [h])).symm

lemma far (hi : Function.Injective (beta α)) {p q : K[X]} (hp : valid α p) (hq : valid α q)
    (hne : p ≠ q) : 18 ≤ hammingDist (signs p) (signs q) := by
  change 18 ≤ (changes p q).card
  by_contra! h
  have hz : ∀ k < (changes p q).card, moment α (changes p q) (signs p - signs q) k = 0 := by
    intro k hk
    rw [← observed hp.1 hq k (by omega), hp.2 k (by omega)]
  apply hne
  ext n
  by_cases hn : n < 26
  · let i : Fin 26 := ⟨n,hn⟩
    change signs p i = signs q i
    by_contra hne'
    exact hne' (sub_eq_zero.mp (vanish hi hz i (mem_filter.mpr ⟨mem_univ _, hne'⟩)))
  · rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_le (le_of_not_gt hn)),
        coeff_eq_zero_of_natDegree_lt (hq.1.trans_le (le_of_not_gt hn))]

theorem zero_far (hi : Function.Injective (beta α)) {p q : K[X]} (hp : valid α p) (hq : valid α q) :
    (p ≠ q → 18 ≤ hammingDist (signs p) (signs q)) ∧
    (∀ t : Finset (Fin 26), t.card = 9 → (∀ i ∈ t, signs p i = signs q i) → p = q) ∧
    (∀ r : Fin 26 → K, hammingDist (signs p) r ≤ 8 → hammingDist (signs q) r ≤ 8 → p = q) ∧
    (∀ r : Fin 26 → K, hammingDist (signs p) r = 9 → ¬ hammingDist (signs q) r ≤ 8) := by
  refine ⟨far hi hp hq, ?_, ?_, ?_⟩
  · intro t ht he
    by_contra hn
    have hc : changes p q ⊆ tᶜ := fun i h => mem_compl.mpr fun hit => (mem_filter.mp h).2 (he i hit)
    have h := (far hi hp hq hn).trans (card_le_card hc)
    simp [Finset.card_compl, ht] at h
  · intro r hr hr'
    by_contra hn
    have h := (far hi hp hq hn).trans (hammingDist_triangle_right _ _ r)
    omega
  · intro r hr hr'
    by_cases hn : p = q
    · subst q
      omega
    have h := (far hi hp hq hn).trans (hammingDist_triangle_right _ _ r)
    omega

def solves (u : ℕ → K) (m : ℕ) (L : K[X]) : Prop :=
  L.Monic ∧ L.natDegree = m ∧
    ∀ j : ℕ, j + m ≤ 16 → ∑ k ∈ range (m+1), L.coeff k * u (j+k) = 0

omit [DecidableEq K] in
lemma locate (hi : Function.Injective (beta α)) (hs : s.card ≤ 8) (he : ∀ i ∈ s, e i ≠ 0)
    {u : ℕ → K} (hu : ∀ k < 17, u k = moment α s e k)
    {m : ℕ} (hm : m ≤ s.card) (L : K[X]) :
    solves u m L ↔ m = s.card ∧ L = locator α s := by
  have mon : (locator α s).Monic := monic_prod_X_sub_C _ _
  have deg : (locator α s).natDegree = s.card := by simp [locator]
  constructor
  · rintro ⟨hl,hd,hz⟩
    have hz' : ∀ j < s.card, moment α s (fun i => e i * L.eval (beta α i)) j = 0 := by
      intro j hj
      rw [← combine (u := u) L hd.le (fun k hk => hu _ (by omega))]
      exact hz j (by omega)
    have dvd : locator α s ∣ L := by
      apply Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hi).set_pairwise _)
      intro i his
      exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp (vanish hi hz' i his)).resolve_left (he i his))
    have hL := eq_of_monic_of_dvd_of_natDegree_le mon hl dvd (by omega)
    exact ⟨by rw [← hd, hL, deg], hL⟩
  · rintro ⟨rfl',rfl⟩
    subst m
    refine ⟨mon,deg,?_⟩
    intro j hj
    rw [combine (α := α) (s := s) (e := e) _ deg.le (fun k hk => hu _ (by omega))]
    apply Finset.sum_eq_zero
    intro i his
    simp only [(at_place hi i (s := s)).mpr his, mul_zero, zero_mul]

theorem zero_find (hi : Function.Injective (beta α)) {p r : K[X]} (hp : valid α p)
    (hr : r.natDegree < 26) (hs : (changes r p).card ∈ Finset.Icc 1 8) :
    let t := changes r p
    let u := fun k : ℕ => r.eval (α ^ k)
    (∀ m ≤ t.card, ∀ L : K[X], solves u m L ↔ m = t.card ∧ L = locator α t) ∧
    (∀ i, (locator α t).eval (beta α i) = 0 ↔ i ∈ t) ∧
    (∀ i ∈ t, let P := locator α (t.erase i)
              P.eval (beta α i) ≠ 0 ∧
              signs r i - signs p i = (∑ k ∈ range t.card, P.coeff k * u k) / P.eval (beta α i)) := by
  have h8 := (Finset.mem_Icc.mp hs).2
  have he : ∀ i ∈ changes r p, (signs r - signs p) i ≠ 0 :=
    fun _ his => sub_ne_zero.mpr (mem_filter.mp his).2
  exact ⟨fun _ hm L => locate hi h8 he (observed hr hp) hm L,
    fun i => at_place hi i, fun _ his =>
      isolate hi his (e := signs r - signs p) (u := fun k : ℕ => r.eval (α ^ k))
        (fun k hk => observed hr hp k (by omega))⟩

end
end Arche.Lessons.Astra.TreatisesHalvesZero.Words
