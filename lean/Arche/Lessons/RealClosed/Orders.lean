import Arche.Lessons.RealClosed.Shared
import Mathlib.Order.Zorn

/-! # Which fields can be ordered (logic.real.orders.proof) -/

namespace Arche.Lessons.RealClosed.Orders
open Shared

section Cones
variable {K : Type*} [Field K] {P : Set K}

lemma IsCone.zero (hP : IsCone P) : (0 : K) ∈ P := by simpa using hP.sq 0
lemma IsCone.one (hP : IsCone P) : (1 : K) ∈ P := by simpa using hP.sq 1

/-- The set of the elements `≥ 0` of an order is a cone. -/
lemma isCone_nonneg [LinearOrder K] [IsStrictOrderedRing K] : IsCone {x : K | 0 ≤ x} where
  add := fun ha hb => add_nonneg (α := K) ha hb
  mul := fun ha hb => mul_nonneg (α := K) ha hb
  sq a := sq_nonneg a
  neg_one h := by
    have : (0 : K) ≤ -1 := h
    linarith [zero_lt_one' K]

/-! ### Step 1: one more element -/

/-- `P - aP`. -/
def extend (P : Set K) (a : K) : Set K := {x | ∃ p ∈ P, ∃ q ∈ P, x = p - a * q}

lemma subset_extend (hP : IsCone P) (a : K) : P ⊆ extend P a :=
  fun p hp => ⟨p, hp, 0, IsCone.zero hP, by simp⟩

lemma neg_mem_extend (hP : IsCone P) (a : K) : -a ∈ extend P a :=
  ⟨0, IsCone.zero hP, 1, IsCone.one hP, by simp⟩

lemma isCone_extend (hP : IsCone P) {a : K} (ha : a ∉ P) : IsCone (extend P a) where
  add := by
    rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨p', hp', q', hq', rfl⟩
    exact ⟨p + p', hP.add hp hp', q + q', hP.add hq hq', by ring⟩
  mul := by
    rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨p', hp', q', hq', rfl⟩
    exact ⟨p * p' + a ^ 2 * (q * q'), hP.add (hP.mul hp hp') (hP.mul (hP.sq a) (hP.mul hq hq')),
      p * q' + q * p', hP.add (hP.mul hp hq') (hP.mul hq hp'), by ring⟩
  sq b := subset_extend hP a (hP.sq b)
  neg_one := by
    rintro ⟨p, hp, q, hq, h⟩
    have haq : a * q = 1 + p := by linear_combination h
    by_cases h0 : q = 0
    · exact hP.neg_one (by simpa [h, h0] using hp)
    · apply ha
      have : a = (1 + p) * q * (1 / q) ^ 2 := by rw [← haq]; field_simp
      rw [this]
      exact hP.mul (hP.mul (hP.add (IsCone.one hP) hp) hq) (hP.sq _)

/-! ### Step 2: largest cones -/

/-- A cone that contains `b` or `-b` for each `b` is the set of the elements `≥ 0` of an order. -/
lemma exists_order (hP : IsCone P) (tot : ∀ b, b ∈ P ∨ -b ∈ P) :
    ∃ _ : LinearOrder K, IsStrictOrderedRing K ∧ ∀ x y : K, x ≤ y ↔ y - x ∈ P := by
  classical
  have anti : ∀ b, b ∈ P → -b ∈ P → b = 0 := by
    intro b hb hb'
    by_contra h0
    apply hP.neg_one
    have : (-1 : K) = b * -b * (1 / b) ^ 2 := by field_simp
    rw [this]
    exact hP.mul (hP.mul hb hb') (hP.sq _)
  let o : LinearOrder K :=
    { le := fun x y => y - x ∈ P
      le_refl := fun x => by simpa using IsCone.zero hP
      le_trans := fun x y z h h' => by simpa using hP.add h h'
      le_antisymm := fun x y h h' => (sub_eq_zero.1 (anti _ h (by simpa using h'))).symm
      le_total := fun x y => by simpa using tot (y - x)
      toDecidableLE := Classical.decRel _ }
  have hle : ∀ x y : K, x ≤ y ↔ y - x ∈ P := fun _ _ => Iff.rfl
  refine ⟨o, ?_, hle⟩
  have : IsOrderedAddMonoid K := ⟨fun a b h c => by rw [hle] at h ⊢; simpa using h,
    fun a b h c => by rw [hle] at h ⊢; simpa using h⟩
  have : ZeroLEOneClass K := ⟨by rw [hle]; simpa using IsCone.one hP⟩
  refine .of_mul_pos fun a b ha hb => lt_of_le_of_ne ?_ (mul_ne_zero ha.ne' hb.ne').symm
  have ha' := (hle _ _).1 ha.le
  have hb' := (hle _ _).1 hb.le
  rw [hle]
  simpa using hP.mul (by simpa using ha') (by simpa using hb')

/-- Part (a). -/
theorem exists_order_neg (hP : IsCone P) {a : K} (ha : a ∉ P) :
    ∃ _ : LinearOrder K, IsStrictOrderedRing K ∧ (∀ p ∈ P, 0 ≤ p) ∧ a < 0 := by
  obtain ⟨Q, hPQ, hQ⟩ := zorn_subset_nonempty {Q : Set K | IsCone Q}
    (fun c hc hchain hne => by
      refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
        rcases hchain.total hs ht with h | h
        · exact ⟨t, ht, (hc ht).add (h hx) hy⟩
        · exact ⟨s, hs, (hc hs).add hx (h hy)⟩
      · rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
        rcases hchain.total hs ht with h | h
        · exact ⟨t, ht, (hc ht).mul (h hx) hy⟩
        · exact ⟨s, hs, (hc hs).mul hx (h hy)⟩
      · obtain ⟨s, hs⟩ := hne
        exact fun b => ⟨s, hs, (hc hs).sq b⟩
      · rintro ⟨s, hs, h⟩
        exact (hc hs).neg_one h)
    (extend P a) (isCone_extend hP ha)
  have hQc : IsCone Q := hQ.prop
  have tot : ∀ b, b ∈ Q ∨ -b ∈ Q := by
    intro b
    by_contra! h
    exact h.2 (hQ.le_of_ge (isCone_extend hQc h.1) (subset_extend hQc b) (neg_mem_extend hQc b))
  obtain ⟨o, ho, hle⟩ := exists_order hQc tot
  refine ⟨o, ho, fun p hp => (hle _ _).2 (by simpa using hPQ (subset_extend hP a hp)), ?_⟩
  refine lt_of_le_of_ne ((hle _ _).2 (by simpa using hPQ (neg_mem_extend hP a))) ?_
  rintro rfl
  exact ha (IsCone.zero hP)

/-! ### Step 3: the other parts -/

lemma isCone_sumSq (h : ¬ IsSumSq (-1 : K)) : IsCone {x : K | IsSumSq x} where
  add := IsSumSq.add
  mul := IsSumSq.mul
  sq a := by simp [sq]
  neg_one := h

/-- Part (b), first claim. -/
theorem orderable_iff :
    (∃ _ : LinearOrder K, IsStrictOrderedRing K) ↔ ¬ IsSumSq (-1 : K) := by
  constructor
  · rintro ⟨_, _⟩ h
    linarith [h.nonneg, zero_lt_one' K]
  · intro h
    obtain ⟨o, ho, -⟩ := exists_order_neg (isCone_sumSq h) h
    exact ⟨o, ho⟩

/-- Part (b), second claim. -/
theorem isSumSq_iff (h : ∃ _ : LinearOrder K, IsStrictOrderedRing K) (a : K) :
    IsSumSq a ↔ ∀ _ : LinearOrder K, IsStrictOrderedRing K → 0 ≤ a := by
  refine ⟨fun ha _ _ => ha.nonneg, fun ha => ?_⟩
  by_contra hs
  obtain ⟨o, ho, -, hlt⟩ := exists_order_neg (isCone_sumSq (orderable_iff.1 h)) hs
  exact absurd (ha o ho) (not_le.2 hlt)

end Cones

section Extensions
variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Field L] [Algebra K L]

omit [IsStrictOrderedRing K] in
lemma isWeightedSum_of_fintype {ι : Type*} [Fintype ι] (p : ι → K) (z : ι → L)
    (hp : ∀ i, 0 ≤ p i) : IsWeightedSum K (∑ i, algebraMap K L (p i) * z i ^ 2) :=
  let e := (Fintype.equivFin ι).symm
  ⟨_, p ∘ e, z ∘ e, fun _ => hp _, (e.sum_comp fun i => algebraMap K L (p i) * z i ^ 2).symm⟩

/-- The sums `∑ pᵢ zᵢ²` form a cone if they do not contain `-1`. -/
lemma isCone_weightedSum (h : ¬ IsWeightedSum K (-1 : L)) :
    IsCone {x : L | IsWeightedSum K x} where
  add := by
    rintro _ _ ⟨m, p, z, hp, rfl⟩ ⟨n, q, w, hq, rfl⟩
    have := isWeightedSum_of_fintype (L := L) (Sum.elim p q) (Sum.elim z w)
      (by rintro (i | i); exacts [hp i, hq i])
    simpa using this
  mul := by
    rintro _ _ ⟨m, p, z, hp, rfl⟩ ⟨n, q, w, hq, rfl⟩
    have := isWeightedSum_of_fintype (L := L) (fun i : Fin m × Fin n => p i.1 * q i.2)
      (fun i => z i.1 * w i.2) (fun i => mul_nonneg (hp _) (hq _))
    rw [Set.mem_ofPred_eq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine (congrArg (IsWeightedSum K) (Finset.sum_congr rfl fun i _ => ?_)).mpr this
    rw [map_mul]
    ring
  sq a := ⟨1, fun _ => 1, fun _ => a, fun _ => zero_le_one, by simp⟩
  neg_one := h

/-- Part (c). -/
theorem orderExtends_iff : OrderExtends K L ↔ ¬ IsWeightedSum K (-1 : L) := by
  constructor
  · rintro ⟨_, _, hle⟩ ⟨n, p, z, hp, h⟩
    have : (0 : L) ≤ ∑ i, algebraMap K L (p i) * z i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg
        (by rw [← map_zero (algebraMap K L), hle]; exact hp i) (sq_nonneg _)
    linarith [zero_lt_one' L]
  · intro h
    obtain ⟨o, ho, hpos, -⟩ := exists_order_neg (isCone_weightedSum h) h
    have hmono : Monotone (algebraMap K L) := by
      intro x y hxy
      have := hpos (algebraMap K L (y - x))
        ⟨1, fun _ => y - x, fun _ => 1, fun _ => sub_nonneg.2 hxy, by simp⟩
      rw [map_sub] at this
      exact sub_nonneg.1 this
    exact ⟨o, ho, fun x y =>
      (hmono.strictMono_of_injective (algebraMap K L).injective).le_iff_le⟩

end Extensions

/-- logic.real.orders.proof. The elements `≥ 0` of an order form a cone. (a) If `P` is a cone and
`a ∉ P`, some order has `P ≥ 0` and `a < 0`. (b) A field has an order if and only if `-1` is not a sum
of squares, and then the sums of squares are the elements that are `≥ 0` in every order. (c) The
order of `K` extends to `L` if and only if `-1` is not a sum `∑ pᵢ zᵢ²` with `pᵢ ≥ 0` in `K`. -/
theorem orders (K : Type*) [Field K] :
    (∀ _ : LinearOrder K, IsStrictOrderedRing K → IsCone {x : K | 0 ≤ x}) ∧
    (∀ (P : Set K) (a : K), IsCone P → a ∉ P →
      ∃ _ : LinearOrder K, IsStrictOrderedRing K ∧ (∀ p ∈ P, 0 ≤ p) ∧ a < 0) ∧
    ((∃ _ : LinearOrder K, IsStrictOrderedRing K) ↔ ¬ IsSumSq (-1 : K)) ∧
    ((∃ _ : LinearOrder K, IsStrictOrderedRing K) → ∀ a : K,
      IsSumSq a ↔ ∀ _ : LinearOrder K, IsStrictOrderedRing K → 0 ≤ a) ∧
    ∀ (_ : LinearOrder K), IsStrictOrderedRing K → ∀ (L : Type*) [Field L] [Algebra K L],
      OrderExtends K L ↔ ¬ ∃ (n : ℕ) (p : Fin n → K) (z : Fin n → L), (∀ i, 0 ≤ p i) ∧
        -1 = ∑ i, algebraMap K L (p i) * z i ^ 2 :=
  ⟨fun _ _ => isCone_nonneg, fun _ _ hP ha => exists_order_neg hP ha, orderable_iff,
    isSumSq_iff, fun _ _ _ _ _ => orderExtends_iff⟩

end Arche.Lessons.RealClosed.Orders
