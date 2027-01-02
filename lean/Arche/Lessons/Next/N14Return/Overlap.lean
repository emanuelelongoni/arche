import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Many sets of one measure overlap; Khinchin's theorem on return with bounded gaps. -/

open MeasureTheory Finset
namespace Arche.Lessons.Next.N14Return.Overlap

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Step 1, the integrals. For `f = ∑ 1_{A_i}` we have `∫ f = r a` and `∫ f² = ∑_{i,j} μ(A_i ∩ A_j)`, and
the square of the first is at most the second. -/
lemma squareOfSum {r : ℕ} {a : ℝ} (A : Fin r → Set X) (mA : ∀ i, MeasurableSet (A i))
    (hA : ∀ i, μ.real (A i) = a) :
    ((r:ℝ)*a)^2 ≤ ∑ i, ∑ j, μ.real (A i ∩ A j) := by
  let f (x : X) : ℝ := ∑ i, (A i).indicator 1 x
  have int1 (B : Set X) (hB : MeasurableSet B) : Integrable (B.indicator (1 : X → ℝ)) μ :=
    (integrable_const 1).indicator hB
  have ind (B : Set X) (hB : MeasurableSet B) : ∫ x, B.indicator (1 : X → ℝ) x ∂μ = μ.real B :=
    integral_indicator_one hB
  have intf : Integrable f μ := integrable_finsetSum _ fun i _ => int1 _ (mA i)
  have mean : ∫ x, f x ∂μ = r*a := by
    rw [integral_finsetSum _ fun i _ => int1 _ (mA i)]
    simp [ind _ (mA _), hA]
  have sq (x : X) : f x^2 = ∑ i, ∑ j, (A i ∩ A j).indicator 1 x := by
    simp only [f, pow_two, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [Set.inter_indicator_one]; rfl
  have intsq : Integrable (fun x => f x^2) μ := by
    simp only [sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      int1 _ ((mA i).inter (mA j))
  have second : ∫ x, f x^2 ∂μ = ∑ i, ∑ j, μ.real (A i ∩ A j) := by
    simp only [sq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      int1 _ ((mA i).inter (mA j))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => int1 _ ((mA i).inter (mA j))]
    exact sum_congr rfl fun j _ => ind _ ((mA i).inter (mA j))
  -- the inequality of Cauchy and Schwarz for `f` and the constant `1`
  have cs : (∫ x, f x ∂μ)^2 ≤ ∫ x, f x^2 ∂μ := by
    have h0 : 0 ≤ ∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ = ∫ x, f x^2 ∂μ - (∫ x, f x ∂μ)^2 := by
      set c := ∫ y, f y ∂μ with hc
      have : (fun x => (f x - c)^2) = fun x => f x^2 - 2*c*f x + c^2 := by funext x; ring
      have i1 : Integrable (fun x => f x^2 - 2*c*f x) μ := intsq.sub (intf.const_mul _)
      rw [this, integral_add i1 (integrable_const _),
        integral_sub intsq (intf.const_mul _), integral_const_mul, ← hc]
      simp
      ring
    linarith
  rwa [mean, second] at cs

/-- Part (a). The mean over the pairs with `i ≠ j` is reached by some pair. -/
lemma partA {r : ℕ} (hr : 2 ≤ r) {a : ℝ} (A : Fin r → Set X) (mA : ∀ i, MeasurableSet (A i))
    (hA : ∀ i, μ.real (A i) = a) :
    ∃ i j, i < j ∧ a^2-(a-a^2)/(r-1) ≤ μ.real (A i ∩ A j) := by
  have r2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  set b := a^2-(a-a^2)/(r-1) with hb
  have mean : (r*(r-1):ℝ)*b = (r*a)^2-r*a := by
    have : (r:ℝ)-1 ≠ 0 := by linarith
    rw [hb]; field_simp; ring
  by_contra! none
  have small (i j : Fin r) (h : i ≠ j) : μ.real (A i ∩ A j) < b := by
    rcases lt_or_gt_of_ne h with h | h
    · exact none i j h
    · rw [Set.inter_comm]; exact none j i h
  have := squareOfSum A mA hA
  -- the members with `i = j` contribute `r a`
  have row (i : Fin r) : ∑ j, μ.real (A i ∩ A j) < a+(r-1)*b := by
    rw [← add_sum_erase _ _ (mem_univ i), Set.inter_self, hA]
    have ne : (univ.erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
    have := sum_lt_sum_of_nonempty ne fun j hj => small i j (ne_of_mem_erase hj).symm
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith
  have ne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have total := sum_lt_sum_of_nonempty ne fun i _ => row i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  nlinarith

/-- The number `n` is good if the overlap after `n` steps is at least `a² - ε`. -/
def Good (μ : Measure X) (T : X → X) (A : Set X) (ε : ℝ) (n : ℕ) : Prop :=
  μ.real A^2-ε ≤ μ.real (A ∩ T^[n] ⁻¹' A)

/-- Step 2. A list without a good difference has at most `1 + (a - a²)/ε` members. -/
lemma step2 {T : X → X} (hT : MeasurePreserving T μ μ) {A : Set X} (mA : MeasurableSet A) {ε : ℝ}
    (hε : 0 < ε) {M : Finset ℕ} (h : ∀ m ∈ M, ∀ n ∈ M, m < n → ¬ Good μ T A ε (n-m)) :
    (#M:ℝ) ≤ 1+(μ.real A-μ.real A^2)/ε := by
  set a := μ.real A with ha
  have a0 : 0 ≤ a := measureReal_nonneg
  have a1 : a ≤ 1 := measureReal_le_one
  have num : 0 ≤ a-a^2 := by nlinarith
  by_cases small : #M ≤ 1
  · have : (#M:ℝ) ≤ 1 := by exact_mod_cast small
    have := div_nonneg num hε.le
    linarith
  have r2 : 2 ≤ #M := by omega
  have r2' : (2:ℝ) ≤ #M := by exact_mod_cast r2
  let m := M.orderEmbOfFin rfl
  obtain ⟨i, j, hij, big⟩ := partA (μ := μ) r2 (fun i => T^[m i] ⁻¹' A)
    (fun i => (hT.measurable.iterate _) mA) (a := a)
    (fun i => (hT.iterate _).measureReal_preimage mA.nullMeasurableSet)
  have lt : m i < m j := (M.orderEmbOfFin rfl).strictMono hij
  have e : T^[m i] ⁻¹' A ∩ T^[m j] ⁻¹' A = T^[m i] ⁻¹' (A ∩ T^[m j-m i] ⁻¹' A) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, ← Function.iterate_add_apply]
    rw [Nat.sub_add_cancel lt.le]
  have bad := h _ (M.orderEmbOfFin_mem rfl i) _ (M.orderEmbOfFin_mem rfl j) lt
  rw [Good, not_le] at bad
  change a^2-(a-a^2)/((#M:ℝ)-1) ≤ μ.real (T^[m i] ⁻¹' A ∩ T^[m j] ⁻¹' A) at big
  rw [e, (hT.iterate _).measureReal_preimage
    (mA.inter ((hT.measurable.iterate _) mA)).nullMeasurableSet] at big
  have key : ε < (a-a^2)/((#M:ℝ)-1) := by linarith
  rw [lt_div_iff₀ (by linarith)] at key
  have : (#M:ℝ)-1 ≤ (a-a^2)/ε := by rw [le_div_iff₀ hε]; linarith
  linarith

/-- Step 3. There is a longest list without a good difference, and it cannot be made longer. -/
lemma step3 {T : X → X} (hT : MeasurePreserving T μ μ) {A : Set X} (mA : MeasurableSet A) {ε : ℝ}
    (hε : 0 < ε) : ∃ g ≥ 1, ∀ t ≥ 1, ∃ n, t ≤ n ∧ n ≤ t+g-1 ∧ Good μ T A ε n := by
  classical
  let Free (M : Finset ℕ) := ∀ m ∈ M, ∀ n ∈ M, m < n → ¬ Good μ T A ε (n-m)
  let lengths : Set ℕ := {r | ∃ M, Free M ∧ #M = r}
  have bound : BddAbove lengths := by
    refine ⟨⌊1+(μ.real A-μ.real A^2)/ε⌋₊, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    exact Nat.le_floor (step2 hT mA hε hM)
  have one : 1 ∈ lengths := ⟨{0}, by simp [Free], card_singleton 0⟩
  obtain ⟨M₀, free₀, card₀⟩ := Nat.sSup_mem ⟨1, one⟩ bound
  have ne₀ : M₀.Nonempty := by
    rw [← card_pos, card₀]; exact le_csSup bound one
  -- subtract the least member from all members
  let M := M₀.image (· - M₀.min' ne₀)
  have low (m) (hm : m ∈ M₀) : M₀.min' ne₀ ≤ m := M₀.min'_le m hm
  have free : Free M := by
    simp only [Free, M, mem_image]
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ lt
    have := low m hm
    have := low n hn
    rw [show n-M₀.min' ne₀-(m-M₀.min' ne₀) = n-m by omega]
    exact free₀ m hm n hn (by omega)
  have card : #M = sSup lengths := by
    rw [← card₀]
    refine card_image_of_injOn fun m hm n hn e => ?_
    have := low m hm
    have := low n hn
    change m-M₀.min' ne₀ = n-M₀.min' ne₀ at e
    omega
  have ne : M.Nonempty := ne₀.image _
  let L := M.max' ne
  refine ⟨L+1, by omega, fun t ht => ?_⟩
  have new : t+L ∉ M := fun h => by have : t+L ≤ L := M.le_max' _ h; omega
  by_contra! none
  -- otherwise the list with `t + L` added is a longer one
  have longer : #(insert (t+L) M) ∈ lengths := by
    refine ⟨_, fun m hm n hn lt => ?_, rfl⟩
    rw [mem_insert] at hm hn
    rcases hn with rfl | hn
    · rcases hm with rfl | hm
      · omega
      · have : m ≤ L := M.le_max' _ hm
        exact none _ (by omega) (by omega)
    · have : n ≤ L := M.le_max' _ hn
      rcases hm with rfl | hm
      · omega
      · exact free m hm n hn lt
  have := le_csSup bound longer
  rw [card_insert_of_notMem new, card] at this
  omega

/-- `ana.recurrence.overlap.proof`. (a) Among `r ≥ 2` measurable sets of the same measure `a` in a space
of the measure `1` there are two whose overlap has at least the measure `a² - (a - a²)/(r - 1)`.
(b) (Khinchin) If `T` preserves `μ` and `ε > 0`, then for some `g ≥ 1` there is among any `g` successive
positive integers `t, …, t + g - 1` an `n` with `μ(A ∩ T^{-n}(A)) ≥ μ(A)² - ε`. -/
theorem overlap :
    (∀ (r : ℕ) (a : ℝ) (A : Fin r → Set X), 2 ≤ r → (∀ i, MeasurableSet (A i)) →
      (∀ i, μ.real (A i) = a) → ∃ i j, i < j ∧ a^2-(a-a^2)/(r-1) ≤ μ.real (A i ∩ A j)) ∧
    ∀ (T : X → X) (A : Set X) (a ε : ℝ), MeasurePreserving T μ μ → MeasurableSet A →
      μ.real A = a → 0 < ε → ∃ g ≥ 1, ∀ t ≥ 1, ∃ n, t ≤ n ∧ n ≤ t+g-1 ∧
        a^2-ε ≤ μ.real (A ∩ T^[n] ⁻¹' A) := by
  refine ⟨fun r a A hr mA hA => partA hr A mA hA, ?_⟩
  rintro T A _ ε hT mA rfl hε
  exact step3 hT mA hε

end Arche.Lessons.Next.N14Return.Overlap
