import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Families, their combinations, and bases

Certificates of `lin.bases.dependent.proof`, `lin.bases.coordinate-map.proof`,
`lin.bases.staircase.proof`, `lin.bases.eg-sequences`, `lin.bases.eg-binomials` and
`x.lin.bases.geometric.solution`. Independence, spanning and bases are written out as in
`lin.coords.basis`: a setting is a finitely supported function `c : I →₀ K`.
-/

open Polynomial

namespace Arche.Lessons.First.L1Bases.Families

section Defs
variable {I V : Type*} (K : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- The combination `S(c) = ∑ᵢ cᵢ bᵢ`, a sum over the finitely many `i` with `cᵢ ≠ 0`. -/
def comb {K : Type*} [Field K] [Module K V] (b : I → V) (c : I →₀ K) : V :=
  ∑ i ∈ c.support, c i • b i

/-- The family is independent: `S(c) = 0` only for `c = 0`. -/
def Independent (b : I → V) : Prop := ∀ c : I →₀ K, comb b c = 0 → c = 0

/-- The family spans: every vector is some `S(c)`. -/
def Spans (b : I → V) : Prop := ∀ v : V, ∃ c : I →₀ K, comb b c = v

/-- A basis is an independent family that spans. -/
def IsBasis (b : I → V) : Prop := Independent K b ∧ Spans K b
end Defs

section General
variable {I V K : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The sum may be taken over any finite set that contains all indices with `cᵢ ≠ 0`. -/
lemma comb_of_subset (b : I → V) (c : I →₀ K) {s : Finset I} (h : c.support ⊆ s) :
    comb b c = ∑ i ∈ s, c i • b i :=
  Finset.sum_subset h fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, zero_smul]

lemma comb_fintype [Fintype I] (b : I → V) (c : I →₀ K) : comb b c = ∑ i, c i • b i :=
  comb_of_subset b c (Finset.subset_univ _)

/-- Coefficients on a finite set of indices are a setting. -/
lemma exists_setting (b : I → V) (s : Finset I) (a : I → K) :
    ∃ c : I →₀ K, (∀ i ∈ s, c i = a i) ∧ (∀ i ∉ s, c i = 0) ∧ comb b c = ∑ i ∈ s, a i • b i := by
  classical
  let c : I →₀ K := Finsupp.onFinset s (fun i => if i ∈ s then a i else 0)
    fun i hi => by by_contra h; simp [h] at hi
  have h1 : ∀ i ∈ s, c i = a i := fun i hi => by simp [c, hi]
  have h2 : ∀ i ∉ s, c i = 0 := fun i hi => by simp [c, hi]
  refine ⟨c, h1, h2, ?_⟩
  rw [comb_of_subset b c (s := s) fun i hi => by
    by_contra h; exact Finsupp.mem_support_iff.1 hi (h2 i h)]
  exact Finset.sum_congr rfl fun i hi => by rw [h1 i hi]

/-! ### `lin.bases.dependent` -/

/-- Step 1: subtract all terms with `i ≠ k` and multiply by `c_k⁻¹`. -/
lemma solve_for (b : I → V) (c : I →₀ K) (hc : comb b c = 0) {k : I} (hk : c k ≠ 0) :
    ∃ a : I →₀ K, a k = 0 ∧ (∀ i, i ≠ k → a i = -(c k)⁻¹ * c i) ∧ b k = comb b a := by
  classical
  obtain ⟨a, h1, h2, h3⟩ :=
    exists_setting b (c.support.erase k) fun i => -(c k)⁻¹ * c i
  refine ⟨a, h2 k (by simp), fun i hi => ?_, ?_⟩
  · by_cases h : c i = 0
    · rw [h2 i (by simp [h]), h, mul_zero]
    · exact h1 i (by simp [h, hi])
  have e : c k • b k = -∑ i ∈ c.support.erase k, c i • b i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ (fun i => c i • b i)
      (Finsupp.mem_support_iff.2 hk)]
    exact hc
  calc b k = (c k)⁻¹ • c k • b k := by rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
    _ = comb b a := by
      rw [e, h3, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, neg_mul, neg_smul]

/-- Step 2: the coefficients `1` at `k` and `-aᵢ` elsewhere give the zero vector. -/
lemma not_independent_of_comb (b : I → V) (k : I) (a : I →₀ K) (hk : a k = 0)
    (h : b k = comb b a) : ¬ Independent K b := by
  classical
  intro hb
  have hka : k ∉ a.support := by simp [hk]
  obtain ⟨c, h1, -, h3⟩ :=
    exists_setting b (insert k a.support) fun i => if i = k then (1 : K) else -a i
  have hs : ∑ i ∈ a.support, (if i = k then (1 : K) else -a i) • b i = -comb b a := by
    rw [comb, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := by rintro rfl; exact hka hi
    rw [ite_eq_right hik, neg_smul]
  have h0 : comb b c = 0 := by
    rw [h3, Finset.sum_insert hka, hs, ite_eq_left rfl, one_smul, h, add_neg_cancel]
  have := h1 k (Finset.mem_insert_self _ _)
  rw [hb c h0] at this
  simp at this

/-- `lin.bases.dependent.proof`. (a) A family is dependent if and only if some `b_k` is a
combination of the others: a combination whose coefficient at `k` is `0`. (b) An independent family
has no zero vector and no repetition; one vector `v ≠ 0` is an independent family. -/
theorem dependent (b : I → V) :
    (¬ Independent K b ↔ ∃ k : I, ∃ a : I →₀ K, a k = 0 ∧ b k = comb b a) ∧
    (Independent K b → (∀ i, b i ≠ 0) ∧ ∀ i j, i ≠ j → b i ≠ b j) ∧
    ∀ v : V, v ≠ 0 → Independent K (fun _ : Unit => v) := by
  classical
  refine ⟨⟨fun h => ?_, fun ⟨k, a, hk, h⟩ => not_independent_of_comb b k a hk h⟩,
    fun hb => ⟨fun k hk => ?_, fun k l hkl h => ?_⟩, fun v hv c hc => ?_⟩
  · simp only [Independent, not_forall] at h
    obtain ⟨c, hc, h0⟩ := h
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 h0
    obtain ⟨a, h1, -, h2⟩ := solve_for b c hc hk
    exact ⟨k, a, h1, h2⟩
  · -- Step 3: `0` is the empty combination
    exact not_independent_of_comb b k 0 rfl (by simp [comb, hk]) hb
  · -- Step 3: `b_k = 1 b_l`
    obtain ⟨a, -, h2, h3⟩ := exists_setting b {l} fun _ => (1 : K)
    exact not_independent_of_comb b k a (h2 k (by simpa using hkl)) (by simp [h3, h]) hb
  · -- Step 4
    have : c () • v = 0 := by simpa [comb_fintype] using hc
    ext
    exact (smul_eq_zero.1 this).resolve_right hv

/-! ### `lin.bases.coordinate-map` -/

/-- Step 2: both sums are taken over one finite set. -/
lemma comb_linear (b : I → V) (c d : I →₀ K) (r : K) :
    comb b (c + r • d) = comb b c + r • comb b d := by
  classical
  have h : (c + r • d).support ⊆ c.support ∪ d.support := by
    intro i hi
    by_contra h
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at h
    simp [h.1, h.2] at hi
  rw [comb_of_subset b _ h, comb_of_subset b c Finset.subset_union_left,
    comb_of_subset b d Finset.subset_union_right, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [add_smul, smul_smul]

/-- The linear map `S`. -/
def S (b : I → V) : (I →₀ K) →ₗ[K] V where
  toFun := comb b
  map_add' c d := by simpa using comb_linear b c d 1
  map_smul' r d := by simpa [comb] using comb_linear b 0 d r

/-- Step 1: the value of `∑ᵢ cᵢeᵢ` at `j` is `c_j`. -/
lemma comb_single (c : I →₀ K) : comb (fun i => Finsupp.single i (1 : K)) c = c := by
  classical
  ext j
  simp [comb, Finsupp.single_apply, eq_comm]

/-- Step 3. -/
lemma S_injective_iff (b : I → V) : Function.Injective (S (K := K) b) ↔ Independent K b := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rfl

/-- `lin.bases.coordinate-map.proof`. (a) The unit functions are a basis of `K^(I)` and the
coordinates of `c` are its values; the same for `Kⁿ`. (b) `S` is linear, injective iff the family is
independent, surjective iff it spans. (c) The family is a basis iff `S` is an isomorphism, whose
inverse then gives the coordinates, which depend linearly on the vector. -/
theorem coordinate_map (b : I → V) :
    (IsBasis K (fun i : I => Finsupp.single i (1 : K)) ∧
      ∀ c : I →₀ K, comb (fun i => Finsupp.single i (1 : K)) c = c) ∧
    (∀ n : ℕ, IsBasis K (fun i : Fin n => (Pi.single i 1 : Fin n → K)) ∧
      ∀ c : Fin n → K, ∑ i, c i • (Pi.single i 1 : Fin n → K) = c) ∧
    (∃ S : (I →₀ K) →ₗ[K] V, (∀ c, S c = ∑ i ∈ c.support, c i • b i) ∧
      (Function.Injective S ↔ Independent K b) ∧ (Function.Surjective S ↔ Spans K b)) ∧
    (IsBasis K b ↔ ∃ S : (I →₀ K) ≃ₗ[K] V, ∀ c, S c = ∑ i ∈ c.support, c i • b i) ∧
    ∀ S : (I →₀ K) ≃ₗ[K] V, (∀ c, S c = ∑ i ∈ c.support, c i • b i) →
      (∀ v, comb b (S.symm v) = v ∧ ∀ c, comb b c = v → c = S.symm v) ∧
      ∀ v w r i, S.symm (v + r • w) i = S.symm v i + r * S.symm w i := by
  classical
  have fin : ∀ (n : ℕ) (c : Fin n → K), ∑ i, c i • (Pi.single i 1 : Fin n → K) = c := by
    intro n c
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨⟨⟨fun c hc => by rwa [comb_single] at hc, fun v => ⟨v, comb_single v⟩⟩, comb_single⟩,
    fun n => ⟨⟨fun c hc => ?_, fun v => ⟨Finsupp.equivFunOnFinite.symm v, ?_⟩⟩, fin n⟩,
    ⟨S b, fun _ => rfl, S_injective_iff b, Iff.rfl⟩, ⟨fun h => ?_, fun ⟨T, hT⟩ => ?_⟩,
    fun T hT => ⟨fun v => ⟨?_, fun c hc => ?_⟩, fun v w r i => ?_⟩⟩
  · rw [comb_fintype, fin] at hc
    exact DFunLike.coe_injective hc
  · rw [comb_fintype]
    exact fin n v
  · exact ⟨LinearEquiv.ofBijective (S b) ⟨(S_injective_iff b).2 h.1, h.2⟩, fun _ => rfl⟩
  · have e : (T : (I →₀ K) →ₗ[K] V) = S b := LinearMap.ext hT
    exact ⟨(S_injective_iff b).1 (e ▸ T.injective), fun v => ⟨T.symm v, by
      rw [comb, ← hT, T.apply_symm_apply]⟩⟩
  · rw [comb, ← hT, T.apply_symm_apply]
  · rw [← hc, comb, ← hT, T.symm_apply_apply]
  · simp

end General

/-! ### `lin.bases.staircase` -/

section Staircase
variable {K : Type*} [Field K]

/-- Step 1, by induction on `n`: subtract `c aₙ⁻¹ pₙ`. -/
lemma staircase_reach (p : ℕ → K[X]) (hp : ∀ n, (p n).degree = n) (n : ℕ) :
    ∀ q : K[X], q.degree < n → ∃ c : ℕ → K, q = ∑ i ∈ Finset.range n, c i • p i := by
  induction n with
  | zero =>
    intro q hq
    exact ⟨0, by simpa [Nat.WithBot.lt_zero_iff] using hq⟩
  | succ n ih =>
    intro q hq
    have ha : (p n).coeff n ≠ 0 := coeff_ne_zero_of_eq_degree (hp n)
    set t := q.coeff n * ((p n).coeff n)⁻¹ with ht
    have hlt : (q - t • p n).degree < n := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rcases hm.eq_or_lt with rfl | hm
      · rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ht, mul_assoc,
          inv_mul_cancel₀ ha, mul_one, sub_self]
      · rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, (degree_lt_iff_coeff_zero q _).1 hq m hm,
          coeff_eq_zero_of_degree_lt (by rw [hp n]; exact_mod_cast hm), smul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih _ hlt
    refine ⟨fun i => if i = n then t else c i, ?_⟩
    have hs : ∑ i ∈ Finset.range n, (if i = n then t else c i) • p i = q - t • p n := by
      rw [hc]
      exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_range.1 hi).ne]
    simp only [Finset.sum_range_succ, hs, ite_true, sub_add_cancel]

/-- Step 2: look at the greatest index `k` with `c_k ≠ 0` and at the coefficient of `x^k`. -/
lemma staircase_cancel (p : ℕ → K[X]) (hp : ∀ n, (p n).degree = n) (s : Finset ℕ) (c : ℕ → K)
    (h : ∑ i ∈ s, c i • p i = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨j, hj, hcj⟩ := hne
  have hn : (s.filter fun i => c i ≠ 0).Nonempty := ⟨j, by simp [hj, hcj]⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ id hn
  simp only [Finset.mem_filter, id] at hk hmax
  have e := congrArg (fun q => q.coeff k) h
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_zero] at e
  rw [Finset.sum_eq_single k (fun i hi hik => ?_) (fun hk' => absurd hk.1 hk')] at e
  · exact mul_ne_zero hk.2 (coeff_ne_zero_of_eq_degree (hp k)) e
  · by_cases hc : c i = 0
    · rw [hc, zero_mul]
    · have : i < k := lt_of_le_of_ne (hmax i ⟨hi, hc⟩) hik
      rw [coeff_eq_zero_of_degree_lt (by rw [hp i]; exact_mod_cast this), mul_zero]

/-- `lin.bases.staircase.proof`. If `pₙ` has degree `n` for every `n`, then `(pₙ)` is a basis of
`K[x]`, and `p₀, …, pₙ₋₁` is a basis of the space of the polynomials of degree less than `n`
(the zero polynomial has degree `⊥`, so it is included). -/
theorem staircase (p : ℕ → K[X]) (hp : ∀ n, (p n).degree = n) :
    IsBasis K p ∧
    ∀ n : ℕ, (∀ q, q ∈ degreeLT K n ↔ q.degree < n) ∧
      ∃ h : ∀ i : Fin n, p i ∈ degreeLT K n,
        IsBasis K (fun i : Fin n => (⟨p i, h i⟩ : degreeLT K n)) := by
  classical
  refine ⟨⟨fun c hc => ?_, fun q => ?_⟩, fun n => ⟨fun q => mem_degreeLT, fun i =>
    mem_degreeLT.2 (by rw [hp]; exact_mod_cast i.2), fun c hc => ?_, fun ⟨q, hq⟩ => ?_⟩⟩
  · ext i
    by_contra hi
    exact hi (staircase_cancel p hp c.support c hc i (Finsupp.mem_support_iff.2 hi))
  · obtain ⟨a, ha⟩ := staircase_reach p hp (q.natDegree + 1) q
      (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))
    obtain ⟨c, -, -, hc⟩ := exists_setting p (Finset.range (q.natDegree + 1)) a
    exact ⟨c, hc.trans ha.symm⟩
  · have h := congrArg Subtype.val hc
    rw [comb_fintype] at h
    simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] at h
    let a : ℕ → K := fun i => if hi : i < n then c ⟨i, hi⟩ else 0
    have h' : ∑ i ∈ Finset.range n, a i • p i = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => a i • p i), ← h]
      exact Finset.sum_congr rfl fun i _ => by simp [a]
    ext i
    simpa [a] using staircase_cancel p hp _ a h' i (Finset.mem_range.2 i.2)
  · obtain ⟨a, ha⟩ := staircase_reach p hp n q (mem_degreeLT.1 hq)
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => a i, Subtype.ext ?_⟩
    rw [comb_fintype]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => a i • p i), ← ha]
end Staircase

/-! ### `lin.bases.eg-sequences` -/

section Sequences
variable {K : Type*} [Field K]

/-- The sequence with `1` at the place `i` and `0` elsewhere. -/
def unitSeq (K : Type*) [Field K] (i : ℕ) : ℕ → K := fun j => if j = i then 1 else 0

/-- The entry of `∑ᵢ cᵢeᵢ` at the place `k` is `c_k`. -/
lemma comb_unitSeq (c : ℕ →₀ K) (k : ℕ) : comb (unitSeq K) c k = c k := by
  simp [comb, Finset.sum_apply, unitSeq]

/-- `lin.bases.eg-sequences`. In the space of all sequences the unit sequences are independent;
their combinations are exactly the sequences with finitely many nonzero entries, each being the sum
of its `aᵢeᵢ`; the sequence `1, 1, 1, …` is not one of them, so the family is not a basis. -/
theorem eg_sequences :
    Independent K (unitSeq K) ∧
    (∀ a : ℕ → K, (∃ c : ℕ →₀ K, comb (unitSeq K) c = a) ↔ {i | a i ≠ 0}.Finite) ∧
    (∀ (a : ℕ → K) (h : {i | a i ≠ 0}.Finite), a = ∑ i ∈ h.toFinset, a i • unitSeq K i) ∧
    (¬ ∃ c : ℕ →₀ K, comb (unitSeq K) c = fun _ => 1) ∧
    ¬ IsBasis K (unitSeq K) := by
  have fwd : ∀ a : ℕ → K, (∃ c : ℕ →₀ K, comb (unitSeq K) c = a) → {i | a i ≠ 0}.Finite := by
    rintro a ⟨c, rfl⟩
    refine c.support.finite_toSet.subset fun i hi => ?_
    simpa [comb_unitSeq] using hi
  have sum : ∀ (a : ℕ → K) (h : {i | a i ≠ 0}.Finite),
      a = ∑ i ∈ h.toFinset, a i • unitSeq K i := by
    intro a h
    ext k
    simp [Finset.sum_apply, unitSeq]
  have one : ¬ ∃ c : ℕ →₀ K, comb (unitSeq K) c = fun _ => 1 := fun h => by
    have := fwd _ h
    simp only [ne_eq, one_ne_zero, not_false_eq_true, Set.ofPred_true] at this
    exact Set.infinite_univ this
  refine ⟨fun c hc => ?_, fun a => ⟨fwd a, fun h => ?_⟩, sum, one, fun h => one (h.2 _)⟩
  · ext k
    rw [← comb_unitSeq, hc]
    rfl
  · obtain ⟨c, -, -, hc⟩ := exists_setting (unitSeq K) h.toFinset a
    exact ⟨c, hc.trans (sum a h).symm⟩
end Sequences

/-! ### `x.lin.bases.geometric` -/

section Geometric
variable {K : Type*} [Field K]

/-- The sequence `1, l, l², …` (in Lean `0 ^ 0 = 1`). -/
def geo (l : K) : ℕ → K := fun n => l ^ n

/-- The shift `T(a)ₙ = aₙ₊₁`. -/
def shift (K : Type*) [Field K] : (ℕ → K) →ₗ[K] (ℕ → K) where
  toFun a := fun n => a (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_geo (l : K) : shift K (geo l) = l • geo l := by
  ext n
  simp [shift, geo, pow_succ']

/-- Step 1. -/
lemma shift_sub (l m : K) : shift K (geo l) - m • geo l = (l - m) • geo l := by
  rw [shift_geo, sub_smul]

/-- Step 2, by induction on the number of terms: apply `T - m` for the last number `m`. -/
lemma geo_relation [DecidableEq K] (s : Finset K) :
    ∀ c : K → K, ∑ l ∈ s, c l • geo l = 0 → ∀ l ∈ s, c l = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    intro c h
    have h1 : ∑ l ∈ s, (c l * (l - m)) • geo l = 0 := by
      have e : (shift K - m • (LinearMap.id : (ℕ → K) →ₗ[K] (ℕ → K)))
          (∑ l ∈ insert m s, c l • geo l) =
          ∑ l ∈ insert m s, (c l * (l - m)) • geo l := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, mul_smul, ← shift_sub]
        rfl
      rw [h, map_zero, Finset.sum_insert hm, sub_self, mul_zero, zero_smul, zero_add] at e
      exact e.symm
    have h2 : ∀ l ∈ s, c l = 0 := fun l hl =>
      (mul_eq_zero.1 (ih _ h1 l hl)).resolve_right (sub_ne_zero.2 fun e => hm (e ▸ hl))
    have h3 : c m • geo m = 0 := by
      rwa [Finset.sum_insert hm, Finset.sum_eq_zero fun l hl => by rw [h2 l hl, zero_smul],
        add_zero] at h
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · simpa [geo] using congrFun h3 0
    · exact h2 l hl

/-- `x.lin.bases.geometric.solution`. (a) `T - m` multiplies `g_l` by `l - m`, and the family of all
`g_l` is independent. (b) It is not a basis: `0, 1, 0, 0, …` is not in its span. -/
theorem geometric :
    (∀ l m : K, shift K (geo l) - m • geo l = (l - m) • geo l) ∧
    Independent K (fun l : K => geo l) ∧
    (¬ ∃ c : K →₀ K, comb (fun l : K => geo l) c = fun n => if n = 1 then 1 else 0) ∧
    ¬ IsBasis K (fun l : K => geo l) := by
  classical
  have ind : Independent K (fun l : K => geo l) := fun c hc => by
    ext l
    by_contra hl
    exact hl (geo_relation c.support c hc l (Finsupp.mem_support_iff.2 hl))
  -- Step 3
  have miss : ¬ ∃ c : K →₀ K, comb (fun l : K => geo l) c = fun n => if n = 1 then 1 else 0 := by
    rintro ⟨c, hc⟩
    have h0 : geo (0 : K) = ∑ l ∈ insert 0 c.support, (c l * l) • geo l := by
      have e := congrArg (shift K) hc
      rw [comb_of_subset _ c (Finset.subset_insert 0 _), map_sum] at e
      calc geo (0 : K) = shift K (fun n => if n = 1 then 1 else 0) := by
            ext n
            cases n <;> simp [geo, shift]
        _ = _ := by
            rw [← e]
            exact Finset.sum_congr rfl fun l _ => by rw [map_smul, shift_geo, mul_smul]
    have h1 : ∑ l ∈ insert 0 c.support, (c l * l - if l = 0 then 1 else 0) • geo l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← h0, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_insert_self, ite_true, sub_self]
    have := geo_relation _ _ h1 0 (Finset.mem_insert_self _ _)
    simp at this
  exact ⟨shift_sub, ind, miss, fun h => miss (h.2 _)⟩
end Geometric

/-! ### `lin.bases.eg-binomials` -/

section Binomials

/-- The polynomial `x(x-1)⋯(x-k+1)/k!`. -/
noncomputable def binom (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range k, (X - C (i : ℚ))

/-- The linear map `(Δp)(x) = p(x+1) - p(x)`. -/
noncomputable def diff : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun p := p.comp (X + 1) - p
  map_add' p q := by rw [add_comp]; ring
  map_smul' r p := by simp [smul_comp, smul_sub]

lemma binom_degree (k : ℕ) : (binom k).degree = k := by
  rw [binom, degree_C_mul (inv_ne_zero (by exact_mod_cast k.factorial_ne_zero)), degree_prod]
  simp only [degree_X_sub_C, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- The common factor `x(x-1)⋯(x-k+1)/(k+1)!` is taken out; the bracket is `k+1`. -/
lemma diff_binom (k : ℕ) : diff (binom (k + 1)) = binom k := by
  have hs : (∏ i ∈ Finset.range (k + 1), (X - C (i : ℚ))).comp (X + 1) =
      (X + 1) * ∏ i ∈ Finset.range k, (X - C (i : ℚ)) := by
    rw [prod_comp, Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i _ => by simp
  have hf : C (((k + 1).factorial : ℚ)⁻¹) * ((X + 1) - (X - C (k : ℚ))) =
      C ((k.factorial : ℚ)⁻¹) := by
    have : (X + 1 : ℚ[X]) - (X - C (k : ℚ)) = C ((k : ℚ) + 1) := by
      rw [C_add, C_1]; ring
    rw [this, ← C_mul, Nat.factorial_succ]
    congr 1
    have := k.factorial_ne_zero
    push_cast
    field_simp
  change (binom (k + 1)).comp (X + 1) - binom (k + 1) = binom k
  rw [binom, mul_comp, C_comp, hs, Finset.prod_range_succ, binom, ← hf]
  ring

lemma diff_binom_zero : diff (binom 0) = 0 := by simp [diff, binom]

lemma diff_eval (p : ℚ[X]) (x : ℚ) : (diff p).eval x = p.eval (x + 1) - p.eval x := by
  simp [diff, eval_comp]

/-- The values at natural numbers are the binomial coefficients. -/
lemma binom_eval : ∀ n k : ℕ, (binom k).eval (n : ℚ) = n.choose k
  | _, 0 => by simp [binom]
  | 0, k + 1 => by
    simp [binom, eval_prod, Finset.prod_range_succ']
  | n + 1, k + 1 => by
    have h := diff_eval (binom (k + 1)) n
    rw [diff_binom, binom_eval n k, binom_eval n (k + 1)] at h
    rw [Nat.choose_succ_succ]
    push_cast
    linarith

lemma sq_eq : (X ^ 2 : ℚ[X]) = binom 1 + 2 * binom 2 := by
  have h : (2 : ℚ[X]) * C (1 / 2) = 1 := by
    rw [← C_ofNat, ← C_mul]; norm_num
  simp only [binom, Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial]
  norm_num
  linear_combination (-(X * (X - 1)) : ℚ[X]) * h

/-- `lin.bases.eg-binomials`. The polynomials `binom k` have degree `k` and are a basis of `ℚ[x]`;
the differences; the coordinates `0, 1, 2` (and `0` from there on) of `x²`; the sum of the first
squares, also in terms of the numbers `n.choose k`, with the case `n = 5`. -/
theorem eg_binomials :
    ((∀ k, (binom k).degree = k) ∧ IsBasis ℚ binom) ∧
    ((∀ p x, (diff p).eval x = p.eval (x + 1) - p.eval x) ∧
      (∀ k, 1 ≤ k → diff (binom k) = binom (k - 1)) ∧ diff (binom 0) = 0) ∧
    ((X ^ 2 : ℚ[X]) = binom 1 + 2 * binom 2 ∧
      ∀ c : ℕ →₀ ℚ, comb binom c = X ^ 2 →
        c 0 = 0 ∧ c 1 = 1 ∧ c 2 = 2 ∧ ∀ k, 3 ≤ k → c k = 0) ∧
    ((binom 2 + 2 * binom 3).eval 0 = 0 ∧ diff (binom 2 + 2 * binom 3) = X ^ 2 ∧
      (∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℚ) ^ 2 = (binom 2 + 2 * binom 3).eval (n : ℚ)) ∧
      (∀ n : ℕ, ∑ i ∈ Finset.range n, i ^ 2 = n.choose 2 + 2 * n.choose 3) ∧
      0 + 1 + 4 + 9 + 16 = 30 ∧ Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10) := by
  have hb : IsBasis ℚ binom := (staircase binom binom_degree).1
  have two : ∀ p : ℚ[X], 2 * p = (2 : ℚ) • p := fun p => by rw [smul_eq_C_mul, C_ofNat]
  have hd : diff (binom 2 + 2 * binom 3) = X ^ 2 := by
    rw [two, map_add, map_smul, diff_binom, diff_binom, ← two, sq_eq]
  have h0 : (binom 2 + 2 * binom 3).eval 0 = 0 := by
    simp [binom, Finset.prod_range_succ]
  have hsum : ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (i : ℚ) ^ 2 = (binom 2 + 2 * binom 3).eval (n : ℚ) := by
    intro n
    induction n with
    | zero => simpa using h0.symm
    | succ n ih =>
      have h := diff_eval (binom 2 + 2 * binom 3) n
      rw [hd, eval_pow, eval_X] at h
      rw [Finset.sum_range_succ, ih, h]
      push_cast
      ring
  refine ⟨⟨binom_degree, hb⟩, ⟨diff_eval, fun k hk => ?_, diff_binom_zero⟩,
    ⟨sq_eq, fun c hc => ?_⟩, h0, hd, hsum, fun n => ?_, by norm_num, by decide, by decide⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact diff_binom k
  · obtain ⟨d, h1, h2, h3⟩ := exists_setting binom {1, 2} fun i => (i : ℚ)
    have hd2 : comb binom d = X ^ 2 := by
      rw [h3, sq_eq, two]; simp
    have : c = d := by
      have h := comb_linear binom c d (-1)
      rw [hc, hd2, neg_one_smul ℚ (X ^ 2 : ℚ[X]), add_neg_cancel] at h
      have h' := hb.1 _ h
      rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h'
    subst this
    exact ⟨h2 0 (by simp), by simpa using h1 1 (by simp), by simpa using h1 2 (by simp),
      fun k hk => h2 k (by simp; omega)⟩
  · have h := hsum n
    rw [eval_add, eval_mul, binom_eval, binom_eval] at h
    simp only [eval_ofNat] at h
    exact_mod_cast h
end Binomials

end Arche.Lessons.First.L1Bases.Families
