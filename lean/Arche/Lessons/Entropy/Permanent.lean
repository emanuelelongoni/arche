import Mathlib
import Arche.Lessons.Entropy.Shared

noncomputable section
namespace Arche.Lessons.Entropy.Permanent
open Finset Real Equiv
open Arche.Lessons.FiniteChance.Space Arche.Lessons.FiniteChance.Entropy
open Arche.Lessons.FiniteChance.Shearer Arche.Lessons.Entropy.Shared
open scoped Classical
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) (Fin 2))

/-- The permutations that meet only ones of the matrix. -/
def allowed : Finset (Perm (Fin n)) := univ.filter fun σ => ∀ i, A i (σ i) = 1

/-- The number of the ones in the row `i`. -/
def ones (i : Fin n) : ℕ := #(univ.filter fun c => A i c = 1)

/-- `N_i(σ, τ)`: the free places in the row `i`, if the rows come in the order in which `τ i` is
the place of the row `i`. -/
def free (σ τ : Perm (Fin n)) (i : Fin n) : ℕ :=
  #(univ.filter fun c => A i c = 1 ∧ ∀ j, τ j < τ i → σ j ≠ c)

/-- Step 1. The bound for each order of the rows. -/
lemma freePlaces [Nonempty (allowed A)] (τ : Perm (Fin n)) :
    log #(allowed A) / log 2 ≤
      ∑ i, E (uniform (allowed A)) fun σ => log (free A σ.val τ i) / log 2 := by
  set p := uniform (allowed A)
  -- the value in the row that has the place `k`
  let X (σ : allowed A) (k : Fin n) : Fin n := σ.val (τ.symm k)
  have fin (t : Finset (Fin n)) : Fintype (Set.range fun σ : allowed A =>
    proj (D := fun _ => Fin n) t (X σ)) := Fintype.ofFinite _
  have c := (chain (D := fun _ => Fin n) p X univ).2 (by simp)
  have inj : Function.Injective X := fun σ ρ h => Subtype.ext (Equiv.ext fun i => by
    simpa [X] using congrFun h (τ i))
  rw [same _ _ X (by simp [eqBlock, funext_iff]), uniformH X inj, Fintype.card_coe] at c
  rw [← c, ← Equiv.sum_comp τ]
  refine sum_le_sum fun i _ => ?_
  rw [inc, condCongr p _ (block (D := fun _ => Fin n) X (prev (τ i))) (fun σ => σ.val i)
    (block (D := fun _ => Fin n) X (prev (τ i))) (by simp [eqBlock, X]) (fun _ _ => Iff.rfl)]
  refine condBound p _ _ _ fun σ => ⟨_, le_rfl, fun ρ e => ?_⟩
  rw [eqBlock] at e
  refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ρ.2).2 i, fun j hj h => ?_⟩
  have := e (τ j) (mem_filter.mpr ⟨mem_univ _, hj⟩)
  simp only [X, symm_apply_apply] at this
  exact hj.ne (congrArg τ (ρ.val.injective (this.trans h)))

/-- In a fixed order the rows of a set have the places `1, …, #R` from its end, each once. -/
lemma places (τ : Perm (Fin n)) (R : Finset (Fin n)) (f : ℕ → ℝ) :
    ∑ i ∈ R, f #(R.filter fun j => τ i ≤ τ j) = ∑ k ∈ Icc 1 #R, f k := by
  have inj : Set.InjOn (fun i => #(R.filter fun j => τ i ≤ τ j)) R := by
    have key {a b} (ha : a ∈ R) (h : τ a ≤ τ b)
        (e : #(R.filter fun j => τ a ≤ τ j) = #(R.filter fun j => τ b ≤ τ j)) : a = b := by
      have s : (R.filter fun j => τ b ≤ τ j) = R.filter fun j => τ a ≤ τ j :=
        eq_of_subset_of_card_le (fun j hj => mem_filter.mpr
          ⟨(mem_filter.mp hj).1, h.trans (mem_filter.mp hj).2⟩) e.le
      have m : a ∈ R.filter fun j => τ b ≤ τ j := s ▸ mem_filter.mpr ⟨ha, le_rfl⟩
      exact τ.injective (le_antisymm h (mem_filter.mp m).2)
    intro a ha b hb e
    rcases le_total (τ a) (τ b) with h | h
    · exact key ha h e
    · exact (key hb h e.symm).symm
  have im : R.image (fun i => #(R.filter fun j => τ i ≤ τ j)) = Icc 1 #R := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact mem_Icc.mpr ⟨card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩⟩, card_filter_le _ _⟩
    · rw [card_image_of_injOn inj]
      simp
  rw [← im, sum_image inj]

/-- In a random order each row of the set has each place with the same probability. -/
lemma randomPlace (R : Finset (Fin n)) {i : Fin n} (hi : i ∈ R) (f : ℕ → ℝ) :
    E (uniform (Perm (Fin n))) (fun τ => f #(R.filter fun j => τ i ≤ τ j)) =
      1 / #R * ∑ k ∈ Icc 1 #R, f k := by
  -- exchange two rows of the set
  have symmetric (a) (ha : a ∈ R) :
      ∑ τ : Perm (Fin n), f #(R.filter fun j => τ a ≤ τ j) =
      ∑ τ : Perm (Fin n), f #(R.filter fun j => τ i ≤ τ j) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (swap i a))]
    refine sum_congr rfl fun τ _ => congrArg f ?_
    have stay (j) (hj : j ∈ R) : swap i a j ∈ R := by
      rw [swap_apply_def]
      split_ifs <;> assumption
    refine card_nbij' (swap i a) (swap i a) ?_ ?_
      (fun j _ => swap_apply_self i a j) (fun j _ => swap_apply_self i a j)
    · intro j hj
      have hj := mem_filter.mp hj
      exact mem_coe.mpr (mem_filter.mpr ⟨stay j hj.1, by simpa using hj.2⟩)
    · intro j hj
      have hj := mem_filter.mp hj
      exact mem_coe.mpr (mem_filter.mpr ⟨stay j hj.1, by simpa using hj.2⟩)
  have s : ∑ a ∈ R, ∑ τ : Perm (Fin n), f #(R.filter fun j => τ a ≤ τ j) =
      Fintype.card (Perm (Fin n)) * ∑ k ∈ Icc 1 #R, f k := by
    rw [sum_comm]
    simp_rw [places]
    simp
  rw [sum_congr rfl symmetric, sum_const, nsmul_eq_mul] at s
  have r : (#R : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i, hi⟩).ne'
  have q : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [uniformE]
  field_simp
  linarith

lemma logFactorial (d : ℕ) : ∑ k ∈ Icc 1 d, log k = log d.factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by positivity), add_comm]

/-- For a fixed permutation the number of free places is uniform on `1, …, d_i`. -/
lemma meanFree {σ : Perm (Fin n)} (hσ : σ ∈ allowed A) (i : Fin n) :
    E (uniform (Perm (Fin n))) (fun τ => log (free A σ τ i) / log 2) =
      1 / ones A i * log (ones A i).factorial / log 2 := by
  let R := univ.filter fun j => A i (σ j) = 1
  have hi : i ∈ R := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2 i⟩
  have size : #R = ones A i :=
    card_equiv σ fun j => by simp [R]
  have e (τ : Perm (Fin n)) : free A σ τ i = #(R.filter fun j => τ i ≤ τ j) := by
    symm
    refine card_equiv σ fun j => ?_
    simp only [R, mem_filter, mem_univ, true_and]
    refine and_congr_right fun _ => ⟨fun h k hk e => ?_, fun h => ?_⟩
    · exact hk.not_ge (σ.injective e ▸ h)
    · exact not_lt.mp fun l => h j l rfl
  simp_rw [e]
  rw [randomPlace R hi fun k => log k / log 2, size, ← sum_div, mul_div_assoc]
  rw [logFactorial]

/-- The bound, from the mean over a random order of the rows.
A row without ones contributes the factor 1, and then there is no such permutation; so the
hypothesis `d_i ≥ 1` of the statement is not needed. -/
theorem bound :
    (#(allowed A) : ℝ) ≤ ∏ i, ((ones A i).factorial : ℝ) ^ (1 / ones A i : ℝ) := by
  have f (i) : (0 : ℝ) < (ones A i).factorial := by exact_mod_cast Nat.factorial_pos _
  have pos : 0 < ∏ i, ((ones A i).factorial : ℝ) ^ (1 / ones A i : ℝ) :=
    prod_pos fun i _ => rpow_pos_of_pos (f i) _
  rcases (allowed A).eq_empty_or_nonempty with e | ne
  · simpa [e] using pos.le
  have : Nonempty (allowed A) := ne.to_subtype
  have m := mono (uniform (Perm (Fin n))) (freePlaces A)
  rw [const, sums] at m
  have t (i : Fin n) : E (uniform (Perm (Fin n))) (fun τ =>
      E (uniform (allowed A)) fun σ => log (free A σ.val τ i) / log 2) =
      1 / ones A i * log (ones A i).factorial / log 2 := by
    trans E (uniform (allowed A)) fun σ =>
      E (uniform (Perm (Fin n))) fun τ => log (free A σ.val τ i) / log 2
    · simp only [E, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp_rw [fun σ : allowed A => meanFree A σ.2 i]
      exact const _ _
  simp_rw [t] at m
  rw [← sum_div, div_le_div_iff_of_pos_right two] at m
  rw [← log_le_log_iff (by exact_mod_cast ne.card_pos) pos,
    log_prod fun i _ => (rpow_pos_of_pos (f i) _).ne']
  simpa only [log_rpow (f _)] using m

/-- Square blocks of ones of size `d` along the diagonal. -/
def blocks (n d : ℕ) : Matrix (Fin n) (Fin n) (Fin 2) := fun i j =>
  if i.val / d = j.val / d then 1 else 0

lemma blockSize {m d : ℕ} (k : Fin m) :
    #(univ.filter fun c : Fin (m * d) => c.divNat = k) = d := by
  trans #(({k} : Finset (Fin m)) ×ˢ (univ : Finset (Fin d)))
  · refine card_equiv finProdFinEquiv.symm fun c => ?_
    simp [finProdFinEquiv, eq_comm]
  · simp

lemma blocksOne {m d : ℕ} (i j : Fin (m * d)) :
    blocks (m * d) d i j = 1 ↔ j.divNat = i.divNat := by
  simp [blocks, Fin.ext_iff, Fin.divNat, eq_comm]

/-- The case of equality: the number is `(d!) ^ (n / d)`, and the bound has the same value. -/
theorem equality {n d : ℕ} (hd : 1 ≤ d) (h : d ∣ n) :
    (∀ i, ones (blocks n d) i = d) ∧ #(allowed (blocks n d)) = d.factorial ^ (n / d) ∧
    (#(allowed (blocks n d)) : ℝ) =
      ∏ i, ((ones (blocks n d) i).factorial : ℝ) ^ (1 / ones (blocks n d) i : ℝ) := by
  obtain ⟨m, rfl⟩ := h
  rw [mul_comm d m, Nat.mul_div_cancel _ hd]
  have o (i : Fin (m * d)) : ones (blocks (m * d) d) i = d := by
    simp only [ones, blocksOne]
    exact blockSize _
  have c : #(allowed (blocks (m * d) d)) = d.factorial ^ m := by
    have s := DomMulAct.stabilizer_card (Fin.divNat : Fin (m * d) → Fin m)
    simp only [Fintype.card_subtype, blockSize, prod_const, card_univ, Fintype.card_fin] at s
    rw [← s]
    simp only [allowed, blocksOne, funext_iff, Function.comp_apply]
  refine ⟨o, c, ?_⟩
  simp_rw [c, o]
  have dp : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [prod_const, card_univ, Fintype.card_fin, ← rpow_natCast, ← rpow_mul (by positivity)]
  push_cast
  rw [show 1 / (d : ℝ) * (m * d) = m by field_simp, rpow_natCast]

/-- prob.entropy.permanent.proof: the bound for every matrix, and equality for the blocks. -/
theorem result (n : ℕ) :
    (∀ A : Matrix (Fin n) (Fin n) (Fin 2),
      (#(allowed A) : ℝ) ≤ ∏ i, ((ones A i).factorial : ℝ) ^ (1 / ones A i : ℝ)) ∧
    ∀ d, 1 ≤ d → d ∣ n → #(allowed (blocks n d)) = d.factorial ^ (n / d) ∧
      (#(allowed (blocks n d)) : ℝ) =
        ∏ i, ((ones (blocks n d) i).factorial : ℝ) ^ (1 / ones (blocks n d) i : ℝ) :=
  ⟨bound, fun _ hd h => (equality hd h).2⟩
end Arche.Lessons.Entropy.Permanent
