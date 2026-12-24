import Arche.Lessons.LocalFields.Basic

/-!
# Digits in a local field

Certificate for `nt.local-fields.expansion.proof`, by the five steps of the prose: the element of
smallest value in an ideal, convergence of the series, the successive digits and the first index at
which two expansions differ, the sums of length `m` as representatives modulo `𝔭 ^ m`, and the
repeated choice of a digit that occurs infinitely often.
-/

namespace Arche.Lessons.LocalFields.Expansion

open Arche.Lessons.LocalFields.Basic

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {π : K}

/-! ### Step 1: the ideals -/

/-- Every nonzero ideal of `𝒪` is a power of `𝔭`. -/
theorem ideal_eq_pow (hv : IsLocalField v) (I : Ideal (𝒪 v)) (hI : I ≠ ⊥) :
    ∃ m : ℕ, I = 𝔭 v ^ m := by
  classical
  have hex : ∃ m : ℕ, ∃ y ∈ I, v (y : K) = ((m : ℤ) : WithTop ℤ) := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have h0 : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
    have h1 : 0 ≤ ord v (y : K) := (le_iff_ord v h0).1 y.2
    refine ⟨(ord v (y : K)).toNat, y, hy, ?_⟩
    rw [Int.toNat_of_nonneg h1, coe_ord v h0]
  obtain ⟨y, hy, hym⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, le_antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · rw [hv.mem_𝔭_pow]
    by_cases h0 : (x : K) = 0
    · simp [h0]
    · have h1 : 0 ≤ ord v (x : K) := (le_iff_ord v h0).1 x.2
      rw [le_iff_ord v h0]
      have := Nat.find_min' hex ⟨x, hx, (by
        rw [Int.toNat_of_nonneg h1, coe_ord v h0] :
          v (x : K) = (((ord v (x : K)).toNat : ℤ) : WithTop ℤ))⟩
      omega
  · rw [hv.mem_𝔭_pow] at hx
    have hy0 : (y : K) ≠ 0 := ne_zero_of_eq v hym
    have hq : 0 ≤ v ((x : K) / y) := by
      by_cases h0 : (x : K) = 0
      · simp [h0]
      · have := (le_iff_ord v h0).1 hx
        refine (le_iff_ord v (m := 0) (div_ne_zero h0 hy0)).2 ?_
        rw [ord_div v h0 hy0, ord_eq v hym]; omega
    have : x = ⟨(x : K) / y, hq⟩ * y := Subtype.ext (div_mul_cancel₀ _ hy0).symm
    rw [this]; exact I.mul_mem_left _ hy

/-! ### Step 2: series converge -/

/-- The partial sum `∑_{i<n} a i π^i`. -/
def psum (π : K) (a : ℕ → 𝒪 v) (n : ℕ) : K := ∑ i ∈ Finset.range n, (a i : K) * π ^ i

/-- `x` is the sum of the series `∑ a i π^i`. -/
def HasSeries (π : K) (a : ℕ → 𝒪 v) (x : K) : Prop := Conv v (psum π a) x

theorem psum_succ (a : ℕ → 𝒪 v) (n : ℕ) : psum π a (n + 1) = psum π a n + a n * π ^ n :=
  Finset.sum_range_succ _ _

theorem le_val_term (hπ : IsUnif v π) (a : 𝒪 v) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ v ((a : K) * π ^ n) := by
  simpa using coe_add_le v (m := 0) a.2 (hπ.val_pow n).ge

theorem psum_mem (hπ : IsUnif v π) (a : ℕ → 𝒪 v) (n : ℕ) : psum π a n ∈ 𝒪 v :=
  Subring.sum_mem _ fun i _ => Subring.mul_mem _ (a i).2 (Subring.pow_mem _ hπ.mem_𝒪 i)

theorem HasSeries.le_val_sub (hπ : IsUnif v π) {a : ℕ → 𝒪 v} {x : K} (h : HasSeries π a x) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ v (x - psum π a n) :=
  Conv.le_val_sub h fun k hk => by
    rw [psum_succ, add_sub_cancel_left]
    exact le_trans (WithTop.coe_le_coe.2 (by omega)) (le_val_term hπ (a k) k)

/-- Every series `∑ a i π^i` with integral coefficients converges in `𝒪`. -/
theorem exists_hasSeries (hv : IsLocalField v) (hπ : IsUnif v π) (a : ℕ → 𝒪 v) :
    ∃ x ∈ 𝒪 v, HasSeries π a x := by
  obtain ⟨x, hx, -⟩ := hv.exists_limit (x := psum π a) fun n => by
    rw [psum_succ, add_sub_cancel_left]; exact le_val_term hπ (a n) n
  exact ⟨x, hx.nonneg fun n => psum_mem hπ a n, hx⟩

/-! ### Step 3: the digits -/

/-- `R` contains exactly one element of each class modulo `𝔭`, and `0 ∈ R`. -/
structure IsReps (v : AddValuation K (WithTop ℤ)) (R : Set (𝒪 v)) : Prop where
  zero_mem : 0 ∈ R
  existsUnique : ∀ c : Res v, ∃! a, a ∈ R ∧ red v a = c

theorem exists_reps (v : AddValuation K (WithTop ℤ)) : ∃ R : Set (𝒪 v), IsReps v R := by
  classical
  let s : Res v → 𝒪 v := fun c => if c = 0 then 0 else (red_surjective v c).choose
  have hs : ∀ c, red v (s c) = c := fun c => by
    by_cases h : c = 0
    · simp [s, h]
    · simp only [s, h, ite_false]; exact (red_surjective v c).choose_spec
  refine ⟨Set.range s, ⟨0, by simp [s]⟩, fun c => ⟨s c, ⟨⟨c, rfl⟩, hs c⟩, ?_⟩⟩
  rintro _ ⟨⟨d, rfl⟩, hd⟩
  rw [hs] at hd; rw [hd]

variable {R : Set (𝒪 v)}

theorem IsReps.eq_of_sub_mem (hR : IsReps v R) {a b : 𝒪 v} (ha : a ∈ R) (hb : b ∈ R)
    (h : a - b ∈ 𝔭 v) : a = b :=
  (hR.existsUnique (red v b)).unique ⟨ha, (red_eq v).2 h⟩ ⟨hb, rfl⟩

/-- The digit of `x`: the element of `R` in the class of `x`. -/
noncomputable def IsReps.rep (hR : IsReps v R) (x : 𝒪 v) : 𝒪 v := (hR.existsUnique (red v x)).choose

theorem IsReps.rep_mem (hR : IsReps v R) (x : 𝒪 v) : hR.rep x ∈ R :=
  (hR.existsUnique (red v x)).choose_spec.1.1

theorem IsReps.sub_rep_mem (hR : IsReps v R) (x : 𝒪 v) : x - hR.rep x ∈ 𝔭 v :=
  (red_eq v).1 (hR.existsUnique (red v x)).choose_spec.1.2.symm

/-- `(x - a) / π`, where `a` is the digit of `x`. -/
noncomputable def next (hπ : IsUnif v π) (hR : IsReps v R) (x : 𝒪 v) : 𝒪 v :=
  ⟨π ^ (-1 : ℤ) * ((x : K) - hR.rep x), hπ.le_iff.1 (hR.sub_rep_mem x)⟩

theorem next_spec (hπ : IsUnif v π) (hR : IsReps v R) (x : 𝒪 v) :
    (x : K) = hR.rep x + π * next hπ hR x := by
  have := hπ.ne_zero
  simp only [next]; field_simp; ring

/-- The rest `x i` after `i` digits. -/
noncomputable def rest (hπ : IsUnif v π) (hR : IsReps v R) (x : 𝒪 v) : ℕ → 𝒪 v
  | 0 => x
  | n + 1 => next hπ hR (rest hπ hR x n)

/-- The digit `a i` of `x`. -/
noncomputable def digit (hπ : IsUnif v π) (hR : IsReps v R) (x : 𝒪 v) (i : ℕ) : 𝒪 v :=
  hR.rep (rest hπ hR x i)

theorem digit_mem (hπ : IsUnif v π) (hR : IsReps v R) (x : 𝒪 v) (i : ℕ) : digit hπ hR x i ∈ R :=
  hR.rep_mem _

/-- `x = a 0 + a 1 π + ⋯ + a (n-1) π^(n-1) + π^n x n`. -/
theorem eq_psum_add (hπ : IsUnif v π) (hR : IsReps v R) (x : 𝒪 v) (n : ℕ) :
    (x : K) = psum π (digit hπ hR x) n + π ^ n * rest hπ hR x n := by
  induction n with
  | zero => simp [psum, rest]
  | succ n ih =>
    rw [psum_succ, ih.trans (congrArg _ (congrArg _ (next_spec hπ hR (rest hπ hR x n))))]
    simp only [digit, rest]; ring

theorem le_val_sub_digits (hπ : IsUnif v π) (hR : IsReps v R) (x : 𝒪 v) (n : ℕ) :
    ((n : ℤ) : WithTop ℤ) ≤ v ((x : K) - psum π (digit hπ hR x) n) := by
  have e : (x : K) - psum π (digit hπ hR x) n = rest hπ hR x n * π ^ n := by
    rw [sub_eq_iff_eq_add, add_comm, mul_comm]; exact eq_psum_add hπ hR x n
  rw [e]; exact le_val_term hπ _ n

theorem hasSeries_digit (hπ : IsUnif v π) (hR : IsReps v R) (x : 𝒪 v) :
    HasSeries π (digit hπ hR x) x := toInf_of_le (le_val_sub_digits hπ hR x)

theorem psum_congr {a b : ℕ → 𝒪 v} {n : ℕ} (h : ∀ i < n, a i = b i) : psum π a n = psum π b n :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

/-- If `j` is the first index with `a j ≠ b j`, partial sums of length `> j` differ by an element of
value `j`. -/
theorem val_psum_sub (hπ : IsUnif v π) (hR : IsReps v R) {a b : ℕ → 𝒪 v} {j : ℕ}
    (ha : a j ∈ R) (hb : b j ∈ R) (hlt : ∀ i < j, a i = b i) (hne : a j ≠ b j) :
    v (psum π a (j + 1) - psum π b (j + 1)) = ((j : ℤ) : WithTop ℤ) := by
  have e : psum π a (j + 1) - psum π b (j + 1) = ((a j - b j : 𝒪 v) : K) * π ^ j := by
    rw [psum_succ, psum_succ, psum_congr hlt, AddSubgroupClass.coe_sub]; ring
  have h : v ((a j - b j : 𝒪 v) : K) = 0 :=
    (not_mem_𝔭 v).1 fun h => hne (hR.eq_of_sub_mem ha hb h)
  rw [e, v.map_mul, h, hπ.val_pow, zero_add]

/-- The difference of two series whose first different digit has the index `j` has the value `j`. -/
theorem val_sub_eq (hπ : IsUnif v π) (hR : IsReps v R) {a b : ℕ → 𝒪 v} {x y : K}
    (hx : HasSeries π a x) (hy : HasSeries π b y) {j : ℕ} (ha : a j ∈ R) (hb : b j ∈ R)
    (hlt : ∀ i < j, a i = b i) (hne : a j ≠ b j) : v (x - y) = ((j : ℤ) : WithTop ℤ) := by
  have h1 := v.map_le_sub (hx.le_val_sub hπ (j + 1)) (hy.le_val_sub hπ (j + 1))
  have h2 := val_psum_sub hπ hR ha hb hlt hne
  have e : x - y = (psum π a (j + 1) - psum π b (j + 1)) +
      ((x - psum π a (j + 1)) - (y - psum π b (j + 1))) := by ring
  rw [e, map_add_of_lt v, h2]
  rw [h2]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by push_cast; omega)) h1

theorem hasSeries_unique (hπ : IsUnif v π) (hR : IsReps v R) {a b : ℕ → 𝒪 v} {x : K}
    (hx : HasSeries π a x) (hy : HasSeries π b x) (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ R) :
    a = b := by
  classical
  by_contra hne
  have hex : ∃ j, a j ≠ b j := Function.ne_iff.1 hne
  have := val_sub_eq hπ hR hx hy (ha _) (hb _)
    (fun i hi => not_not.1 (Nat.find_min hex hi)) (Nat.find_spec hex)
  rw [sub_self, v.map_zero] at this
  exact WithTop.top_ne_coe this

theorem hasSeries_zero : HasSeries (v := v) π (fun _ => 0) 0 := by
  have : psum (v := v) π (fun _ => 0) = fun _ => 0 := by funext n; simp [psum]
  rw [HasSeries, this]; exact conv_const 0

/-- The value is the first index with a nonzero digit. -/
theorem val_eq_first (hπ : IsUnif v π) (hR : IsReps v R) {a : ℕ → 𝒪 v} {x : K}
    (hx : HasSeries π a x) (ha : ∀ i, a i ∈ R) (hx0 : x ≠ 0) :
    ∃ j : ℕ, a j ≠ 0 ∧ (∀ i < j, a i = 0) ∧ v x = ((j : ℤ) : WithTop ℤ) := by
  classical
  have hex : ∃ j, a j ≠ 0 := by
    by_contra h
    push Not at h
    have e : a = fun _ => 0 := funext h
    rw [e] at hx
    exact hx0 (hx.unique hasSeries_zero)
  have hlt : ∀ i < Nat.find hex, a i = 0 := fun i hi => not_not.1 (Nat.find_min hex hi)
  refine ⟨Nat.find hex, Nat.find_spec hex, hlt, ?_⟩
  simpa using val_sub_eq hπ hR hx hasSeries_zero (ha _) hR.zero_mem hlt (Nat.find_spec hex)

/-! ### Step 4: the number of residues -/

/-- The digits `c` of length `m`, followed by zeros. -/
def extend {m : ℕ} (c : Fin m → R) (i : ℕ) : 𝒪 v := if h : i < m then c ⟨i, h⟩ else 0

theorem extend_mem (hR : IsReps v R) {m : ℕ} (c : Fin m → R) (i : ℕ) : extend c i ∈ R := by
  unfold extend; split_ifs
  · exact (c _).2
  · exact hR.zero_mem

/-- The class of `∑_{i<m} c i π^i` modulo `𝔭 ^ m`. -/
noncomputable def sumClass (hπ : IsUnif v π) (m : ℕ) (c : Fin m → R) : 𝒪 v ⧸ 𝔭 v ^ m :=
  Ideal.Quotient.mk _ ⟨psum π (extend c) m, psum_mem hπ _ m⟩

theorem psum_sub_of_le (hπ : IsUnif v π) (a : ℕ → 𝒪 v) {j m : ℕ} (h : j ≤ m) :
    ((j : ℤ) : WithTop ℤ) ≤ v (psum π a m - psum π a j) :=
  le_val_sub (fun n hn => by
    rw [psum_succ, add_sub_cancel_left]
    exact le_trans (WithTop.coe_le_coe.2 (by omega)) (le_val_term hπ (a n) n)) h

theorem sumClass_bijective (hv : IsLocalField v) (hπ : IsUnif v π) (hR : IsReps v R) (m : ℕ) :
    Function.Bijective (sumClass (R := R) hπ m) := by
  classical
  constructor
  · intro c d hcd
    by_contra hne
    have h := (hv.mem_𝔭_pow).1 (Ideal.Quotient.eq.1 hcd)
    have hex : ∃ j, extend c j ≠ extend d j := by
      by_contra h'
      push Not at h'
      refine hne (funext fun i => Subtype.ext ?_)
      simpa [extend] using h' i
    have hjm : Nat.find hex < m := by
      by_contra hj
      exact Nat.find_spec hex (by rw [extend, extend, dite_eq_right hj, dite_eq_right hj])
    have h2 := val_psum_sub hπ hR (extend_mem hR c _) (extend_mem hR d _)
      (fun i hi => not_not.1 (Nat.find_min hex hi)) (Nat.find_spec hex)
    have h3 := v.map_le_sub (psum_sub_of_le hπ (extend c) hjm) (psum_sub_of_le hπ (extend d) hjm)
    have h4 : (((Nat.find hex + 1 : ℕ) : ℤ) : WithTop ℤ) ≤
        v (psum π (extend c) m - psum π (extend d) m) :=
      le_trans (WithTop.coe_le_coe.2 (by omega)) h
    have h5 := v.map_le_sub h4 h3
    have e : psum π (extend c) m - psum π (extend d) m -
        (psum π (extend c) m - psum π (extend c) (Nat.find hex + 1) -
          (psum π (extend d) m - psum π (extend d) (Nat.find hex + 1))) =
        psum π (extend c) (Nat.find hex + 1) - psum π (extend d) (Nat.find hex + 1) := by ring
    rw [e, h2] at h5
    have := WithTop.coe_le_coe.1 h5
    push_cast at this; omega
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨fun i => ⟨digit hπ hR x i, digit_mem hπ hR x i⟩, ?_⟩
    refine (Ideal.Quotient.eq.2 ((hv.mem_𝔭_pow).2 ?_)).symm
    have e : psum π (extend fun i : Fin m => (⟨digit hπ hR x i, digit_mem hπ hR x i⟩ : R)) m =
        psum π (digit hπ hR x) m := psum_congr fun i hi => by simp [extend, hi]
    simp only [AddSubgroupClass.coe_sub, e]
    exact le_val_sub_digits hπ hR x m

theorem card_reps (hR : IsReps v R) : Nat.card R = resCard v := by
  refine Nat.card_congr (Equiv.ofBijective (fun a : R => red v a) ⟨fun a b h => ?_, fun c => ?_⟩)
  · exact Subtype.ext (hR.eq_of_sub_mem a.2 b.2 ((red_eq v).1 h))
  · obtain ⟨a, ⟨ha, hc⟩, -⟩ := hR.existsUnique c
    exact ⟨⟨a, ha⟩, hc⟩

/-- `𝒪 / 𝔭 ^ m` has `q ^ m` elements. -/
theorem card_quotient (hv : IsLocalField v) (m : ℕ) :
    Nat.card (𝒪 v ⧸ 𝔭 v ^ m) = resCard v ^ m := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨R, hR⟩ := exists_reps v
  rw [← Nat.card_congr (Equiv.ofBijective _ (sumClass_bijective hv hπ hR m)), Nat.card_fun,
    card_reps hR, Nat.card_fin]

theorem finite_quotient (hv : IsLocalField v) (m : ℕ) : Finite (𝒪 v ⧸ 𝔭 v ^ m) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_quotient hv]; exact pow_ne_zero _ hv.resCard_pos.ne')

/-! ### Step 5: convergent subsequences -/

/-- A sequence of integers has a subsequence that converges in `𝒪`. -/
theorem exists_subseq (hv : IsLocalField v) (x : ℕ → 𝒪 v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y ∈ 𝒪 v, Conv v (fun n => (x (φ n) : K)) y := by
  classical
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨R, hR⟩ := exists_reps v
  have hfin : Finite R := Nat.finite_of_card_ne_zero (by
    rw [card_reps hR]; exact hv.resCard_pos.ne')
  -- one more digit: infinitely many members of an infinite set have the same digit `j`
  have step : ∀ (j : ℕ) (S : {S : Set ℕ // S.Infinite}), ∃ c : R,
      {n ∈ S.1 | digit hπ hR (x n) j = c}.Infinite := by
    intro j S
    by_contra h
    push Not at h
    refine S.2 ((Set.finite_iUnion h).subset fun n hn => ?_)
    exact Set.mem_iUnion.2 ⟨⟨digit hπ hR (x n) j, digit_mem hπ hR _ j⟩, hn, rfl⟩
  choose c hc using step
  let S : ℕ → {S : Set ℕ // S.Infinite} := fun j =>
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun j S => ⟨_, hc j S⟩) j
  have hS : ∀ j, (S (j + 1)).1 = {n ∈ (S j).1 | digit hπ hR (x n) j = c j (S j)} := fun _ => rfl
  have hanti : ∀ i j, i ≤ j → (S j).1 ⊆ (S i).1 := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih => rw [hS]; exact (Set.sep_subset _ _).trans ih
  let a : ℕ → 𝒪 v := fun j => c j (S j)
  have hdig : ∀ i j n, i < j → n ∈ (S j).1 → digit hπ hR (x n) i = a i := fun i j n hij hn => by
    have := hanti (i + 1) j hij hn
    rw [hS] at this; exact this.2
  -- the indices `n 0 < n 1 < ⋯`
  have hφ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, φ j ∈ (S j).1 := by
    let g : ℕ → ℕ := fun j => Nat.rec 0 (fun j n => ((S (j + 1)).2.exists_gt n).choose) j
    refine ⟨g, strictMono_nat_of_lt_succ fun j => ((S (j + 1)).2.exists_gt (g j)).choose_spec.2,
      fun j => ?_⟩
    cases j with
    | zero => exact Set.mem_univ _
    | succ j => exact ((S (j + 1)).2.exists_gt (g j)).choose_spec.1
  obtain ⟨φ, hmono, hmem⟩ := hφ
  obtain ⟨y, hy, hs⟩ := exists_hasSeries hv hπ a
  refine ⟨φ, hmono, y, hy, toInf_of_le fun n => ?_⟩
  have e : psum π (digit hπ hR (x (φ n))) n = psum π a n :=
    psum_congr fun i hi => hdig i n _ hi (hmem n)
  have := v.map_le_sub (hs.le_val_sub hπ n) (e ▸ le_val_sub_digits hπ hR (x (φ n)) n)
  simpa using this

/-- The same for finitely many sequences at once. -/
theorem exists_subseq_pi (hv : IsLocalField v) {ι : Type*} (s : Finset ι) (x : ι → ℕ → 𝒪 v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ι → K, ∀ i ∈ s, y i ∈ 𝒪 v ∧
      Conv v (fun n => (x i (φ n) : K)) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨φ, hφ, y, hy⟩ := ih
    obtain ⟨ψ, hψ, z, hz, hzc⟩ := exists_subseq hv fun n => x a (φ n)
    refine ⟨φ ∘ ψ, hφ.comp hψ, Function.update y a z, fun i hi => ?_⟩
    by_cases h : i = a
    · subst h; simpa using ⟨hz, hzc⟩
    · have := hy i ((Finset.mem_insert.1 hi).resolve_left h)
      rw [Function.update_of_ne h]
      exact ⟨this.1, this.2.comp hψ⟩

/-! ### The statement -/

/-- **Digits in a local field** (`nt.local-fields.expansion.proof`), parts (a), (b) and (c). -/
theorem expansion (hv : IsLocalField v) (hπ : IsUnif v π) (hR : IsReps v R) :
    -- (a)
    ((∀ I : Ideal (𝒪 v), I ≠ ⊥ ↔ ∃ m : ℕ, I = 𝔭 v ^ m) ∧
      ∀ m : ℕ, Nat.card (𝒪 v ⧸ 𝔭 v ^ m) = resCard v ^ m) ∧
    -- (b)
    ((∀ a : ℕ → 𝒪 v, ∃ x ∈ 𝒪 v, HasSeries π a x) ∧
      (∀ x ∈ 𝒪 v, ∃! a : ℕ → 𝒪 v, (∀ i, a i ∈ R) ∧ HasSeries π a x) ∧
      ∀ (a : ℕ → 𝒪 v) (x : K), (∀ i, a i ∈ R) → HasSeries π a x → x ≠ 0 →
        ∃ j : ℕ, IsLeast {i | a i ≠ 0} j ∧ v x = ((j : ℤ) : WithTop ℤ)) ∧
    -- (c)
    ∀ x : ℕ → 𝒪 v, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ y ∈ 𝒪 v, Conv v (fun n => (x (φ n) : K)) y := by
  refine ⟨⟨fun I => ⟨ideal_eq_pow hv I, ?_⟩, card_quotient hv⟩,
    ⟨exists_hasSeries hv hπ, fun x hx => ?_, fun a x ha hx h0 => ?_⟩, exists_subseq hv⟩
  · rintro ⟨m, rfl⟩ h
    have h1 : (⟨π, hπ.mem_𝒪⟩ : 𝒪 v) ^ m ∈ 𝔭 v ^ m :=
      (hv.mem_𝔭_pow).2 (by simpa using (hπ.val_pow m).ge)
    rw [h, Ideal.mem_bot] at h1
    exact pow_ne_zero m hπ.ne_zero (by simpa using congrArg Subtype.val h1)
  · exact ⟨digit hπ hR ⟨x, hx⟩, ⟨digit_mem hπ hR _, hasSeries_digit hπ hR ⟨x, hx⟩⟩,
      fun b hb => hasSeries_unique hπ hR hb.2 (hasSeries_digit hπ hR ⟨x, hx⟩) hb.1
        (digit_mem hπ hR _)⟩
  · obtain ⟨j, h1, h2, h3⟩ := val_eq_first hπ hR hx ha h0
    exact ⟨j, ⟨h1, fun i hi => not_lt.1 fun h => hi (h2 i h)⟩, h3⟩

end Arche.Lessons.LocalFields.Expansion
