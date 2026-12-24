import Mathlib

/-!
# Products over the cycles of a permutation

`prodCycles p a` is the product of the `a r` over the lengths `r` of the cycles of `p`, fixed points
included. For power sums it counts the functions that are constant on the cycles, and the mean
values over all symmetric groups form a product of exponential series.
-/
namespace Arche.Lessons.Symmetric.CycleSums
open Finset Equiv PowerSeries
noncomputable section
open scoped Classical Nat
variable {n : ℕ} {A : Type} [CommRing A]

/-- The product of the `a r` over the lengths `r` of all cycles. -/
def prodCycles (p : Perm (Fin n)) (a : ℕ → A) : A := (p.partition.parts.map a).prod

lemma prod_hom {B : Type} [CommRing B] (g : A →+* B) (p : Perm (Fin n)) (a : ℕ → A) :
    g (prodCycles p a) = prodCycles p fun r => g (a r) := by
  unfold prodCycles
  rw [map_multiset_prod, Multiset.map_map]
  rfl

lemma prod_mul (p : Perm (Fin n)) (a b : ℕ → A) :
    prodCycles p (fun r => a r * b r) = prodCycles p a * prodCycles p b :=
  Multiset.prod_map_mul

lemma prod_inv (p : Perm (Fin n)) (a : ℕ → A) : prodCycles p⁻¹ a = prodCycles p a := by
  unfold prodCycles
  rw [(Perm.partition_eq_of_isConj (σ := p⁻¹) (τ := p)).mp]
  rw [Perm.isConj_iff_cycleType_eq, Perm.cycleType_inv]

/-! ### The cycles as classes of labels -/

/-- The class of a label is its cycle. -/
abbrev Cyc (p : Perm (Fin n)) := Quotient (Perm.SameCycle.setoid p)

lemma mk_eq {p : Perm (Fin n)} {x y : Fin n} :
    (Quotient.mk (Perm.SameCycle.setoid p) x) = Quotient.mk _ y ↔ p.SameCycle x y := Quotient.eq

def size (p : Perm (Fin n)) (q : Cyc p) : ℕ := #{x | Quotient.mk (Perm.SameCycle.setoid p) x = q}

lemma prod_classes (p : Perm (Fin n)) (a : ℕ → A) : ∏ q : Cyc p, a (size p q) = prodCycles p a := by
  let moved (q : Cyc p) : Prop := ∃ x, Quotient.mk (Perm.SameCycle.setoid p) x = q ∧ p x ≠ x
  rw [← prod_filter_mul_prod_filter_not univ moved, prodCycles, Perm.parts_partition,
    Multiset.map_add, Multiset.prod_add]
  congr 1
  · rw [Perm.cycleType_def, Multiset.map_map]
    change _ = ∏ c ∈ p.cycleFactorsFinset, a #c.supportFinset
    refine prod_bij (fun q _ => Quotient.lift (fun x => p.cycleOf x)
      (fun x y h => Perm.SameCycle.cycleOf_eq h) q) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨x, rfl, hx⟩ := (mem_filter.mp hq).2
      exact Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_supportFinset_iff.mpr hx)
    · intro q hq q' hq' e
      obtain ⟨x, rfl, hx⟩ := (mem_filter.mp hq).2
      obtain ⟨y, rfl, hy⟩ := (mem_filter.mp hq').2
      refine mk_eq.mpr ?_
      change p.cycleOf x = p.cycleOf y at e
      have : y ∈ (p.cycleOf x).supportFinset := by
        rw [e, Perm.mem_supportFinset_iff, Perm.cycleOf_apply_self]
        exact hy
      exact (Perm.mem_supportFinset_cycleOf_iff.mp this).1
    · intro c hc
      obtain ⟨x, hx⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_supportFinset
      have e := Perm.cycle_is_cycleOf hx hc
      refine ⟨Quotient.mk _ x, mem_filter.mpr ⟨mem_univ _, x, rfl, ?_⟩, e.symm⟩
      rw [e] at hc
      exact Perm.mem_supportFinset_iff.mp (Perm.cycleOf_mem_cycleFactorsFinset_iff.mp hc)
    · intro q hq
      obtain ⟨x, rfl, hx⟩ := (mem_filter.mp hq).2
      congr 1
      unfold size
      congr 1
      ext y
      change _ ↔ y ∈ (p.cycleOf x).supportFinset
      rw [Perm.mem_supportFinset_cycleOf_iff, mem_filter, mk_eq]
      exact ⟨fun h => ⟨h.2.symm, Perm.mem_supportFinset_iff.mpr hx⟩, fun h => ⟨mem_univ _, h.1.symm⟩⟩
  · rw [Multiset.map_replicate, Multiset.prod_replicate, Fintype.card_fin]
    have one : ∀ q ∈ univ.filter (fun q => ¬ moved q), a (size p q) = a 1 := by
      intro q hq
      induction q using Quotient.inductionOn with | _ x => ?_
      have hx : p x = x := by
        by_contra h
        exact (mem_filter.mp hq).2 ⟨x, rfl, h⟩
      congr 1
      unfold size
      rw [card_eq_one]
      refine ⟨x, ?_⟩
      ext y
      rw [mem_filter, mk_eq, mem_singleton]
      constructor
      · rintro ⟨_, h⟩
        exact (h.symm.eq_of_left hx).symm
      · rintro rfl
        exact ⟨mem_univ _, Perm.SameCycle.refl _ _⟩
    rw [prod_congr rfl one, prod_const]
    congr 1
    have : n - #p.supportFinset = #p.supportFinsetᶜ := by rw [card_compl, Fintype.card_fin]
    rw [this]
    symm
    refine card_bij (fun x _ => Quotient.mk _ x) ?_ ?_ ?_
    · intro x hx
      have hx : p x = x := by simpa using hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rintro ⟨y, h, hy⟩
      have := (mk_eq.mp h).symm.eq_of_left hx
      exact hy (this ▸ hx)
    · intro x hx y _ h
      have hx : p x = x := by simpa using hx
      exact (mk_eq.mp h).eq_of_left hx
    · intro q hq
      induction q using Quotient.inductionOn with | _ x => ?_
      refine ⟨x, ?_, rfl⟩
      have hx : p x = x := by
        by_contra h
        exact (mem_filter.mp hq).2 ⟨x, rfl, h⟩
      simpa using hx

/-- A product of power sums distributes the cycles in all ways. -/
lemma power_sums {I : Type} [Fintype I] (p : Perm (Fin n)) (x : I → A) :
    prodCycles p (fun r => ∑ i, x i ^ r) =
      ∑ r : Fin n → I with r ∘ p = r, ∏ j, x (r j) := by
  rw [← prod_classes, prod_univ_sum, Fintype.piFinset_univ]
  refine sum_bij (fun c _ j => c (Quotient.mk _ j)) ?_ ?_ ?_ ?_
  · intro c _
    refine mem_filter.mpr ⟨mem_univ _, funext fun j => congrArg c (mk_eq.mpr ?_)⟩
    exact Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl _ _)
  · intro c _ d _ e
    funext q
    induction q using Quotient.inductionOn with | _ j => ?_
    exact congrFun e j
  · intro r hr
    have fix := (mem_filter.mp hr).2
    have pow (k : ℕ) (j) : r ((p ^ k) j) = r j := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        exact (congrFun fix _).trans ih
    have all : ∀ i j : Fin n, p.SameCycle i j → r i = r j := by
      intro i j h
      obtain ⟨k, _, rfl⟩ := h.exists_pow_eq'
      exact (pow k i).symm
    exact ⟨Quotient.lift r all, mem_univ _, rfl⟩
  · intro c _
    rw [← prod_fiberwise univ (Quotient.mk (Perm.SameCycle.setoid p))]
    refine prod_congr rfl fun q _ => ?_
    rw [size, ← prod_const]
    exact prod_congr rfl fun j hj => congrArg (fun q => x (c q)) (mem_filter.mp hj).2.symm

/-! ### Counting by cycle types -/

/-- The lengths of the cycles as a partition of `n`. -/
def type (p : Perm (Fin n)) : n.Partition :=
  ⟨p.partition.parts, p.partition.parts_pos, by rw [p.partition.parts_sum, Fintype.card_fin]⟩

/-- The number of permutations with `c_r` cycles of the length `r` is `n!/z`. -/
lemma count_type (s : n.Partition) :
    #{p : Perm (Fin n) | type p = s} * ∏ i ∈ s.parts.toFinset,
      (i ^ s.parts.count i * (s.parts.count i)!) = n ! := by
  let m := s.parts.filter fun i => 2 ≤ i
  have split : s.parts = m + Multiset.replicate (s.parts.count 1) 1 := by
    rw [← Multiset.filter_eq' s.parts 1]
    conv_lhs => rw [← Multiset.filter_add_not (fun i => 2 ≤ i) s.parts]
    congr 1
    refine Multiset.filter_congr fun i hi => ?_
    have := s.parts_pos hi
    omega
  have sum : m.sum + s.parts.count 1 = n := by
    have h := congrArg Multiset.sum split
    rw [s.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at h
    exact h.symm
  have two : ∀ i ∈ m, 2 ≤ i := fun i hi => (Multiset.mem_filter.mp hi).2
  have same (p : Perm (Fin n)) : type p = s ↔ p.cycleType = m := by
    constructor
    · intro h
      rw [← Perm.filter_parts_partition_eq_cycleType]
      exact congrArg (fun s : n.Partition => s.parts.filter fun i => 2 ≤ i) h
    · intro h
      apply Nat.Partition.ext
      change p.partition.parts = _
      rw [Perm.parts_partition, ← Perm.sum_cycleType, h, split, Fintype.card_fin]
      congr 2
      omega
  have h := Perm.card_of_cycleType_mul_eq (Fin n) m
  rw [ite_eq_left ⟨by rw [Fintype.card_fin]; omega, two⟩, Fintype.card_fin] at h
  simp only [same]
  rw [← h]
  congr 1
  rw [prod_mul_distrib, ← prod_multiset_count, show n - m.sum = s.parts.count 1 by omega]
  have e1 : s.parts.prod = m.prod := by
    conv_lhs => rw [split]
    rw [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
  have no : 1 ∉ m.toFinset := fun h => by have := two 1 (Multiset.mem_toFinset.mp h); omega
  have e2 : ∏ i ∈ s.parts.toFinset, (s.parts.count i)! =
      (s.parts.count 1)! * ∏ i ∈ m.toFinset, (m.count i)! := by
    rw [prod_subset (s₂ := insert 1 m.toFinset)]
    · rw [prod_insert no]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [Multiset.count_filter_of_pos (two i (Multiset.mem_toFinset.mp hi))]
    · intro i hi
      have hi := Multiset.mem_toFinset.mp hi
      have := s.parts_pos hi
      by_cases h1 : i = 1
      · exact h1 ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
          ⟨hi, by omega⟩))
    · intro i _ hi
      rw [Multiset.count_eq_zero.mpr fun h => hi (Multiset.mem_toFinset.mpr h)]
      rfl
  rw [e1, e2]
  ring

/-! ### The series of the mean values -/
variable [Algebra ℚ A]

/-- The series with the mean value of `prodCycles` over `S_n` as the coefficient of `X^n`. -/
def means (a : ℕ → A) : A⟦X⟧ :=
  PowerSeries.mk fun n => ((n ! : ℚ)⁻¹) • ∑ p : Perm (Fin n), prodCycles p a

/-- The coefficient of the series of `exp (a r X^r / r)`. -/
def term (a : ℕ → A) (r c : ℕ) : A := ((r ^ c * c ! : ℚ)⁻¹) • a r ^ c

lemma means_gen (a : ℕ → A) : means a = Nat.Partition.genFun (term a) := by
  ext n
  rw [Nat.Partition.coeff_genFun, means, PowerSeries.coeff_mk,
    ← sum_fiberwise univ (type (n := n)), smul_sum]
  refine sum_congr rfl fun s _ => ?_
  have h1 : ∑ p : Perm (Fin n) with type p = s, prodCycles p a =
      (#{p : Perm (Fin n) | type p = s} : ℚ) • (s.parts.map a).prod := by
    rw [sum_congr rfl fun p hp => show prodCycles p a = (s.parts.map a).prod by
      rw [← (mem_filter.mp hp).2]; rfl]
    rw [sum_const, Nat.cast_smul_eq_nsmul]
  rw [h1, smul_smul, Finsupp.prod, Multiset.toFinsupp_support, prod_multiset_map_count]
  simp only [term, Multiset.toFinsupp_apply]
  rw [prod_smul, prod_inv_distrib]
  congr 1
  have h2 := count_type s
  have h3 : (#{p : Perm (Fin n) | type p = s} : ℚ) * ∏ i ∈ s.parts.toFinset,
      ((i : ℚ) ^ s.parts.count i * (s.parts.count i)!) = n ! := by exact_mod_cast h2
  have ne : (n ! : ℚ) ≠ 0 := by positivity
  have ne' : ∏ i ∈ s.parts.toFinset, ((i : ℚ) ^ s.parts.count i * (s.parts.count i)!) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h3
    exact ne h3.symm
  field_simp
  linarith

/-- The factor `exp (a r X^r / r)`. -/
def factor (a : ℕ → A) (r : ℕ) (hr : r ≠ 0) : A⟦X⟧ :=
  expand r hr (rescale (((r : ℚ)⁻¹) • a r) (exp A))

lemma factor_add (a b : ℕ → A) (r : ℕ) (hr : r ≠ 0) :
    factor (fun r => a r + b r) r hr = factor a r hr * factor b r hr := by
  unfold factor
  rw [← map_mul, exp_mul_exp_eq_exp_add, smul_add]

section
open scoped PowerSeries.WithPiTopology
variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

lemma factor_tsum (a : ℕ → A) (r : ℕ) (hr : r ≠ 0) :
    1 + ∑' j, term a r (j + 1) • (X : A⟦X⟧) ^ (r * (j + 1)) = factor a r hr := by
  have h := PowerSeries.hasSum_of_monomials_self (factor a r hr)
  have inj : Function.Injective fun j => r * j := mul_right_injective₀ hr
  rw [← inj.hasSum_iff] at h
  · have co (j : ℕ) : coeff (r * j) (factor a r hr) = term a r j := by
      rw [factor, coeff_expand_mul, coeff_rescale, coeff_exp, term, smul_pow,
        Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, mul_one]
      congr 1
      rw [mul_inv, inv_pow]
      simp
    have mono (j : ℕ) : (monomial (r * j)) (term a r j) = term a r j • (X : A⟦X⟧) ^ (r * j) := by
      rw [monomial_eq_mk, X_pow_eq]
      ext i
      simp [coeff_monomial]
    have h' : HasSum (fun j => term a r j • (X : A⟦X⟧) ^ (r * j)) (factor a r hr) := by
      convert h using 2 with j
      simp only [Function.comp_apply]
      rw [co, mono]
    rw [← h'.tsum_eq, h'.summable.tsum_eq_zero_add]
    simp [term]
  · intro d hd
    have : ¬ r ∣ d := fun ⟨j, hj⟩ => hd ⟨j, hj.symm⟩
    rw [factor, coeff_expand_of_not_dvd _ _ _ this, map_zero]
end

/-- The series of the mean values is a product of exponentials, so it turns sums into products. -/
lemma means_add (a b : ℕ → A) : means (fun r => a r + b r) = means a * means b := by
  open scoped PowerSeries.WithPiTopology in
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  have prod (a : ℕ → A) : HasProd (fun i => factor a (i + 1) i.succ_ne_zero) (means a) := by
    have h := Nat.Partition.hasProd_genFun (term a)
    simp only [factor_tsum a _ (Nat.succ_ne_zero _)] at h
    rwa [← means_gen] at h
  have h := (prod a).mul (prod b)
  simp only [← factor_add] at h
  exact (prod _).unique h

lemma means_zero : means (fun _ => (0 : A)) = 1 := by
  have h := means_add (fun _ => (0 : A)) fun _ => 0
  simp only [add_zero] at h
  have c : constantCoeff (means fun _ => (0 : A)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, means, coeff_mk]
    simp [prodCycles, Perm.parts_partition]
  have u : IsUnit (means fun _ => (0 : A)) := isUnit_iff_constantCoeff.mpr (by rw [c]; exact isUnit_one)
  exact u.mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- For the powers of one element all permutations contribute the same. -/
lemma means_pow (z : A) : means (fun r => z ^ r) = PowerSeries.mk fun n => z ^ n := by
  ext n
  rw [means, coeff_mk, coeff_mk]
  have h (p : Perm (Fin n)) : prodCycles p (fun r => z ^ r) = z ^ n := by
    unfold prodCycles
    have : p.partition.parts.sum = n := p.partition.parts_sum.trans (Fintype.card_fin n)
    conv_rhs => rw [← this]
    induction p.partition.parts using Multiset.induction_on with
    | empty => simp
    | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.sum_cons, pow_add]
  rw [sum_congr rfl fun p _ => h p, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The mean values of the products of power sums. -/
theorem means_power_sums {I : Type} (s : Finset I) (z : I → A) :
    means (fun r => ∑ i ∈ s, z i ^ r) = ∏ i ∈ s, PowerSeries.mk fun n => z i ^ n := by
  induction s using Finset.induction_on with
  | empty => simpa using means_zero
  | insert i s hi ih =>
    simp only [sum_insert hi, prod_insert hi]
    rw [means_add, ih, means_pow]

end
end Arche.Lessons.Symmetric.CycleSums
