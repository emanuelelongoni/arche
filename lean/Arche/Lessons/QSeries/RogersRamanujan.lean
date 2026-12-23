import Mathlib
import Arche.Lessons.QSeries.RogersRamanujanLimit

/-! Step 6 of nt.q-series.rogers-ramanujan.proof, the statement on partitions, and the theorem. -/

namespace Arche.Lessons.QSeries.RogersRamanujan
open Finset PowerSeries
open Arche.Lessons.Partitions.Gaussian Arche.Lessons.Partitions.TripleProduct
open Arche.Lessons.QSeries.Series Arche.Lessons.QSeries.RogersRamanujanLimit
noncomputable section

/-- Any two parts differ by at least `2`. -/
def Spread {n : ℕ} (u : Nat.Partition n) : Prop :=
  u.parts.Pairwise fun a b => a+2 ≤ b ∨ b+2 ≤ a

/-! ### Adding `b, b+2, b+4, …` to the parts, beginning with the smallest -/

def lift : ℕ → List ℕ → List ℕ
  | _, [] => []
  | b, x :: l => (x+b) :: lift (b+2) l

lemma lift_length (b : ℕ) (l : List ℕ) : (lift b l).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => simp [lift, ih]

/-- For `b = 1+h` the numbers added have the sum `k²+hk`. -/
lemma lift_sum (h : ℕ) (l : List ℕ) :
    (lift (1+h) l).sum = l.length^2 + h*l.length + l.sum := by
  induction l generalizing h with
  | nil => simp [lift]
  | cons x l ih =>
    rw [lift, List.sum_cons, show 1+h+2 = 1+(h+2) by omega, ih, List.sum_cons, List.length_cons]
    ring

lemma lift_low (b c : ℕ) (l : List ℕ) (h : ∀ x ∈ l, c ≤ x) : ∀ y ∈ lift b l, c+b ≤ y := by
  induction l generalizing b with
  | nil => simp [lift]
  | cons x l ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · have := h x (by simp); omega
    · have := ih (b+2) (fun z hz => h z (by simp [hz])) y hy; omega

lemma lift_spread (b : ℕ) (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    (lift b l).Pairwise fun x y => x+2 ≤ y := by
  induction l generalizing b with
  | nil => simp [lift]
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rw [lift, List.pairwise_cons]
    refine ⟨fun y hy => ?_, ih (b+2) h.2⟩
    have := lift_low (b+2) x l h.1 y hy
    omega

lemma lift_inj (b : ℕ) (l k : List ℕ) (h : lift b l = lift b k) : l = k := by
  induction l generalizing b k with
  | nil => cases k <;> simp_all [lift]
  | cons x l ih =>
    cases k with
    | nil => simp [lift] at h
    | cons y k =>
      simp only [lift, List.cons.injEq] at h
      rw [ih _ _ h.2, Nat.add_right_cancel h.1]

/-- What is left after the subtraction is an arbitrary partition with at most as many parts. -/
lemma lower (b : ℕ) (a : List ℕ) (h : a.Pairwise fun x y => x+2 ≤ y) (hb : ∀ y ∈ a, b ≤ y) :
    ∃ l : List ℕ, l.Pairwise (· ≤ ·) ∧ lift b l = a ∧
      ∀ c, (∀ y ∈ a, c+b ≤ y) → ∀ x ∈ l, c ≤ x := by
  induction a generalizing b with
  | nil => exact ⟨[], by simp [lift]⟩
  | cons y a ih =>
    rw [List.pairwise_cons] at h
    have by_ := hb y (by simp)
    obtain ⟨l, h₁, h₂, h₃⟩ := ih (b+2) h.2 (fun z hz => by have := h.1 z hz; omega)
    refine ⟨(y-b) :: l, List.pairwise_cons.mpr ⟨?_, h₁⟩, ?_, ?_⟩
    · exact h₃ (y-b) fun z hz => by have := h.1 z hz; omega
    · rw [lift, h₂, Nat.sub_add_cancel by_]
    · intro c hc x hx
      have := hc y (by simp)
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact h₃ c (fun z hz => by have := h.1 z hz; omega) x hx

/-! ### Counting -/

/-- The rows that are left for partitions of `n` with `k` parts. -/
def remainders (h n k : ℕ) := (box k (n+1)).filter fun l => k^2+h*k+l.sum = n

/-- The partitions of `n` with differences at least `2` and parts at least `1+h`, sorted by the
number `k` of their parts. -/
lemma subtraction (h n : ℕ) :
    Nat.card {u : Nat.Partition n // Spread u ∧ ∀ i ∈ u.parts, 1+h ≤ i} =
      ∑ k ∈ range (n+1), #(remainders h n k) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_sigma]
  have member (z : Σ _ : ℕ, List ℕ) (hz : z ∈ (range (n+1)).sigma (remainders h n)) :
      z.2.length = z.1 ∧ z.2.Pairwise (· ≤ ·) ∧ (lift (1+h) z.2).sum = n := by
    simp only [mem_sigma, remainders, mem_filter, rectangle] at hz
    refine ⟨hz.2.1.1, hz.2.1.2.1, ?_⟩
    rw [lift_sum, hz.2.1.1]
    exact hz.2.2
  symm
  apply card_bij (fun z hz => (⟨↑(lift (1+h) z.2), fun {i} hi => by
      have := lift_low (1+h) 0 z.2 (by simp) i (by simpa using hi)
      omega, by simpa using (member z hz).2.2⟩ : Nat.Partition n))
  · intro z hz
    rw [mem_filter]
    refine ⟨mem_univ _, ⟨_, rfl, ?_⟩, fun i hi => ?_⟩
    · exact (lift_spread (1+h) z.2 (member z hz).2.1).imp fun g => Or.inl g
    · have := lift_low (1+h) 0 z.2 (by simp) i (by simpa using hi)
      omega
  · rintro ⟨k, l⟩ hz ⟨k', l'⟩ hz' eq
    have p : (lift (1+h) l).Perm (lift (1+h) l') :=
      Multiset.coe_eq_coe.mp (congrArg Nat.Partition.parts eq)
    have s (z) (hz) := (lift_spread (1+h) z.2 (member z hz).2.1).imp
      (S := (· ≤ ·)) fun g => by omega
    have := lift_inj _ _ _ (p.eq_of_pairwise (fun a b _ _ => le_antisymm) (s _ hz) (s _ hz'))
    subst this
    have a := (member _ hz).1
    have b := (member _ hz').1
    simp only at a b
    rw [← a, ← b]
  · intro u hu
    obtain ⟨hs, hb⟩ := (mem_filter.mp hu).2
    let a := u.parts.sort (· ≤ ·)
    have ha : (a : Multiset ℕ) = u.parts := Multiset.sort_eq _ _
    have sym : Std.Symm fun a b : ℕ => a+2 ≤ b ∨ b+2 ≤ a := ⟨fun _ _ => Or.symm⟩
    have sp : a.Pairwise fun x y => x+2 ≤ y := by
      unfold Spread at hs
      rw [← ha, Multiset.pairwise_coe_iff_pairwise] at hs
      exact (hs.and (Multiset.pairwise_sort u.parts (· ≤ ·))).imp fun g => by omega
    obtain ⟨l, h₁, h₂, _⟩ := lower (1+h) a sp fun y hy => hb y (by rw [← ha]; exact hy)
    have total : (lift (1+h) l).sum = n := by
      rw [h₂, ← u.parts_sum, ← ha, Multiset.sum_coe]
    have total' := total
    rw [lift_sum] at total'
    refine ⟨⟨l.length, l⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range, remainders, mem_filter, rectangle]
      have sq := Nat.le_self_pow two_ne_zero l.length
      refine ⟨by linarith [Nat.zero_le (h*l.length), Nat.zero_le l.sum], ⟨trivial, h₁, fun x hx => ?_⟩, total'⟩
      have := List.single_le_sum (fun j _ => Nat.zero_le j) x hx
      omega
    · apply Nat.Partition.ext
      simp only
      rw [h₂, ha]

variable {K : Type} [Field K]

/-- For fixed `k` these partitions are counted by `q^(k²+hk)/(q)_k`. -/
lemma counted (h n k : ℕ) :
    coeff n ((X : K⟦X⟧)^(k^2+h*k) * (e k : K⟦X⟧)) = #(remainders h n k) := by
  have c : cut (n+1) ((X : K⟦X⟧)^(k^2+h*k) * e k) =
      cut (n+1) (X^(k^2+h*k) * G X k (n+1)) := by
    rw [map_mul, map_mul, manyColumns]
  rw [cut_coeff c (Nat.lt_succ_self n), G, mul_sum, map_sum, remainders, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro l _
  rw [← pow_add, coeff_X_pow]
  simp [eq_comm]

/-- Step 6. The left sides count the partitions with differences at least `2`. -/
theorem spreadCount (h n : ℕ) :
    (Nat.card {u : Nat.Partition n // Spread u ∧ ∀ i ∈ u.parts, 1+h ≤ i} : K) =
      coeff n (value h) := by
  rw [subtraction, value, coeff_mk, side, map_sum, Nat.cast_sum]
  exact sum_congr rfl fun k _ => (counted h n k).symm

open scoped PowerSeries.WithPiTopology
open Filter

/-- The right sides count the partitions with parts from two classes modulo `5`. -/
theorem classCount (h : ℕ) (hh : h ≤ 1) (n : ℕ) :
    (Nat.card {u : Nat.Partition n // ∀ i ∈ u.parts, i%5 = 1+h ∨ i%5 = 4-h} : ℚ) =
      coeff n (value h) := by
  classical
  let p (i : ℕ) : Prop := i%5 = 1+h ∨ i%5 = 4-h
  have known := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ p
  have geometric (i : ℕ) : (∑' j : ℕ, (X : ℚ⟦X⟧)^((i+1)*j)) = (1-X^(i+1))⁻¹ := by
    have c : constantCoeff (1-(X : ℚ⟦X⟧)^(i+1)) ≠ 0 := by
      rw [unitFactor _ (by omega)]; exact one_ne_zero
    rw [PowerSeries.eq_inv_iff_mul_eq_one c]
    simp only [pow_mul]
    exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  simp_rw [geometric] at known
  have blocks (N : ℕ) : ∏ i ∈ range (5*N),
      (if p (i+1) then (1-(X : ℚ⟦X⟧)^(i+1))⁻¹ else 1) = ∏ m ∈ range N, factor h m := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 5*(N+1) = 5*N+1+1+1+1+1 by ring]
      simp only [prod_range_succ]
      rw [ih, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
      congr 1
      have r₁ : (5*N+1)%5 = 1 := by omega
      have r₂ : (5*N+1+1)%5 = 2 := by omega
      have r₃ : (5*N+1+1+1)%5 = 3 := by omega
      have r₄ : (5*N+1+1+1+1)%5 = 4 := by omega
      have r₅ : (5*N+1+1+1+1+1)%5 = 0 := by omega
      simp only [p, r₁, r₂, r₃, r₄, r₅]
      unfold factor
      rw [PowerSeries.mul_inv_rev]
      rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> norm_num [add_assoc, mul_comm]
  have t₁ := known.tendsto_prod_nat.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 5))
  have t₂ := (identity (K := ℚ) h hh).2.tendsto_prod_nat
  have same := tendsto_nhds_unique (t₁.congr blocks) t₂
  rw [← same, coeff_mk, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- nt.q-series.rogers-ramanujan.proof. Both identities between power series, over any field and
with convergence of each coefficient, and both statements on partitions. -/
theorem rogersRamanujan :
    (∀ (K : Type) [Field K] [TopologicalSpace K],
      (∃ A : K⟦X⟧,
        HasSum (fun n : ℕ => X^(n^2) * (∏ i ∈ range n, (1-X^(i+1)))⁻¹) A ∧
        HasProd (fun m : ℕ => ((1-X^(5*m+1))*(1-X^(5*m+4)))⁻¹) A) ∧
      (∃ B : K⟦X⟧,
        HasSum (fun n : ℕ => X^(n^2+n) * (∏ i ∈ range n, (1-X^(i+1)))⁻¹) B ∧
        HasProd (fun m : ℕ => ((1-X^(5*m+2))*(1-X^(5*m+3)))⁻¹) B)) ∧
    (∀ n : ℕ,
      Nat.card {u : Nat.Partition n // Spread u} =
        Nat.card {u : Nat.Partition n // ∀ i ∈ u.parts, i%5 = 1 ∨ i%5 = 4} ∧
      Nat.card {u : Nat.Partition n // Spread u ∧ 1 ∉ u.parts} =
        Nat.card {u : Nat.Partition n // ∀ i ∈ u.parts, i%5 = 2 ∨ i%5 = 3}) := by
  refine ⟨fun K _ _ => ⟨⟨value 0, ?_⟩, ⟨value 1, ?_⟩⟩, fun n => ⟨?_, ?_⟩⟩
  · simpa [factor, euler] using identity (K := K) 0 (by norm_num)
  · simpa [factor, euler] using identity (K := K) 1 le_rfl
  · have a := (spreadCount (K := ℚ) 0 n).trans (classCount 0 (by norm_num) n).symm
    have b : Nat.card {u : Nat.Partition n // Spread u} =
        Nat.card {u : Nat.Partition n // Spread u ∧ ∀ i ∈ u.parts, 1+0 ≤ i} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun u =>
        ⟨fun g => ⟨g, fun i hi => u.parts_pos hi⟩, fun g => g.1⟩)
    rw [b]
    exact_mod_cast a
  · have a := (spreadCount (K := ℚ) 1 n).trans (classCount 1 le_rfl n).symm
    have b : Nat.card {u : Nat.Partition n // Spread u ∧ 1 ∉ u.parts} =
        Nat.card {u : Nat.Partition n // Spread u ∧ ∀ i ∈ u.parts, 1+1 ≤ i} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun u =>
        and_congr_right fun _ => ⟨fun g i hi => by
          have := u.parts_pos hi
          have : i ≠ 1 := fun e => g (e ▸ hi)
          omega, fun g hi => by have := g 1 hi; omega⟩)
    rw [b]
    exact_mod_cast a

end
end Arche.Lessons.QSeries.RogersRamanujan
