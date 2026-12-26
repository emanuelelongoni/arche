import TauCeti.GroupTheory.CompositionSeries.Prod
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! # Lists of composition factors

Shared lemmas for the certificates of `grp.pieces.cube.proof`, `grp.pieces.large-lower-piece.proof`
and `grp.pieces.prime-lists.proof`. Composition series, the multiset `compositionFactors` of a
finite group and its additivity (`grp.series.length-additive`, cited by the prose) are those of
TauCeti. -/

namespace Arche.Lessons.Next.N2Pieces.Factors

open TauCeti Subgroup

/-- The group `G`, finite or not, has a composition series whose factors are, up to order and
isomorphism, the groups `S i`. -/
def HasPieces (G : Type*) [Group G] {ι : Type*} (S : ι → Type*) [∀ i, Group (S i)] : Prop :=
  ∃ s : GroupCompositionSeries G, ∃ e : Fin s.length ≃ ι,
    ∀ i, Nonempty ((s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) ≃* S (e i))

/-- A group with a composition series with finite factors is finite. -/
theorem finite_of_series {G : Type*} [Group G] (s : GroupCompositionSeries G)
    (h : ∀ i : Fin s.length, Finite (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))) :
    Finite G := by
  have all : ∀ i : Fin (s.length + 1), Finite (s i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [s.apply_zero]; infer_instance
    | succ i ih =>
      have := h i
      have le : s i.castSucc ≤ s i.succ := (s.strictMono Fin.castSucc_lt_succ).le
      have : Finite ((s i.castSucc).subgroupOf (s i.succ)) :=
        Finite.of_equiv _ (subgroupOfEquivOfLe le).symm.toEquiv
      exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup
        (s := (s i.castSucc).subgroupOf (s i.succ))).symm
  have := all (Fin.last s.length)
  rw [s.apply_last] at this
  exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv

/-- For finite `S i`, the group has the pieces `S i` exactly if it is finite and its multiset of
composition factors is that of the classes of the `S i`. -/
theorem hasPieces_iff {G : Type*} [Group G] {ι : Type*} [Fintype ι] {S : ι → Type*}
    [∀ i, Group (S i)] [∀ i, Finite (S i)] :
    HasPieces G S ↔ ∃ _ : Finite G,
      compositionFactors G = Finset.univ.val.map fun i => IsoClass.mk (S i) := by
  constructor
  · rintro ⟨s, e, h⟩
    have fin : Finite G := finite_of_series s fun i => Finite.of_equiv _ (h i).some.symm.toEquiv
    refine ⟨fin, ?_⟩
    rw [← s.factors_eq_compositionFactors, s.factors_def, ← Finset.univ_map_equiv_to_embedding e,
      Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => IsoClass.mk_eq_mk_of_mulEquiv (h i).some
  · rintro ⟨fin, h⟩
    obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := G)
    rw [← s.factors_eq_compositionFactors, s.factors_def] at h
    obtain ⟨e, he⟩ : ∃ e : Fin s.length ≃ ι, ∀ i, IsoClass.mk
        (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) = IsoClass.mk (S (e i)) := by
      classical
      have fib (c : IsoClass) := congrArg (Multiset.count c) h
      simp only [Multiset.count_map] at fib
      have card (c : IsoClass) : Nonempty
          ({i : Fin s.length // IsoClass.mk
            (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) = c} ≃
            {i : ι // IsoClass.mk (S i) = c}) := by
        refine Fintype.card_eq.1 ?_
        rw [Fintype.card_subtype, Fintype.card_subtype]
        simpa [Finset.card, eq_comm] using fib c
      refine ⟨Equiv.ofFiberEquiv fun c => (card c).some, fun i => ?_⟩
      exact (Equiv.ofFiberEquiv_map (fun c => (card c).some) i).symm
    exact ⟨s, e, fun i => IsoClass.mk_eq_mk_iff.1 (he i)⟩

/-- The cyclic group with `p` elements, for a prime `p`. -/
abbrev C (p : Nat.Primes) : Type := Multiplicative (ZMod p)

instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩

instance (p : Nat.Primes) : Finite (C p) := inferInstanceAs (Finite (ZMod p))

theorem card_C (p : Nat.Primes) : Nat.card (C p) = p := Nat.card_zmod p

/-- The class of the cyclic group with `p` elements. -/
noncomputable def cyc (p : Nat.Primes) : IsoClass := IsoClass.mk (C p)

theorem cyc_injective : Function.Injective cyc := fun p q h => by
  obtain ⟨e⟩ := IsoClass.mk_eq_mk_iff.1 h
  exact Subtype.ext (by rw [← card_C p, ← card_C q, Nat.card_congr e.toEquiv])

/-- The second term `N` of a composition series: it is normal with simple quotient, and the pieces
of `G` are the class of `G / N` and the pieces of `N`. -/
theorem second_term (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, ∃ _ : N.Normal, IsSimpleGroup (G ⧸ N) ∧
      compositionFactors G = IsoClass.mk (G ⧸ N) ::ₘ compositionFactors N := by
  obtain ⟨s⟩ := nonempty_groupCompositionSeries (G := G)
  have pos : s.length ≠ 0 := by
    rw [s.length_eq_compositionLength]
    exact fun h => not_subsingleton G (compositionLength_eq_zero_iff.1 h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
  let i : Fin s.length := ⟨k, by omega⟩
  have step := s.step i
  have top : s i.succ = ⊤ := by
    rw [show i.succ = Fin.last s.length from Fin.ext (by simp [i, hk])]; exact s.apply_last
  have step' : (s i.castSucc).IsCompositionStep ⊤ := top ▸ step
  generalize s i.castSucc = N at step'
  have nor : N.Normal := by
    refine ⟨fun n hn g => ?_⟩
    exact step'.normal.conj_mem ⟨n, mem_top n⟩ hn ⟨g, mem_top g⟩
  have simple : IsSimpleGroup (G ⧸ N) := by
    have := step'.normal
    have := step'.isSimpleGroup_quotient
    exact (QuotientGroup.congr (N.subgroupOf ⊤) N Subgroup.topEquiv (by
      ext x; simp [mem_subgroupOf, Subgroup.mem_map])).symm.isSimpleGroup
  refine ⟨N, nor, simple, ?_⟩
  rw [← compositionFactors_quotient_add N, compositionFactors_of_isSimpleGroup]
  rfl

theorem mk_eq_cyc {G : Type*} [Group G] [Finite G] {p : Nat.Primes} (h : Nat.card G = p) :
    IsoClass.mk G = cyc p := by
  have := Fact.mk p.2
  exact IsoClass.mk_eq_mk_of_mulEquiv (mulEquivOfPrimeCardEq h (card_C p))

/-- A group of prime order has one piece. -/
theorem factors_of_prime {G : Type*} [Group G] [Finite G] {p : Nat.Primes}
    (h : Nat.card G = p) : compositionFactors G = {cyc p} := by
  have := Fact.mk p.2
  have := isSimpleGroup_of_prime_card h
  rw [compositionFactors_of_isSimpleGroup, mk_eq_cyc h]

/-- A normal subgroup of prime index: the pieces are one cyclic group and those of `N`. -/
theorem factors_of_quotient_prime {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {p : Nat.Primes} (h : Nat.card (G ⧸ N) = p) :
    compositionFactors G = cyc p ::ₘ compositionFactors N := by
  rw [← compositionFactors_quotient_add N, factors_of_prime h]
  rfl

/-- The product of a list of primes. -/
def product (M : Multiset Nat.Primes) : ℕ := (M.map fun p : Nat.Primes => (p : ℕ)).prod

@[simp] theorem product_zero : product 0 = 1 := by simp [product]

@[simp] theorem product_cons (p : Nat.Primes) (M : Multiset Nat.Primes) :
    product (p ::ₘ M) = p * product M := by
  unfold product; rw [Multiset.map_cons, Multiset.prod_cons]

theorem product_pos (M : Multiset Nat.Primes) : 0 < product M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih => rw [product_cons]; exact Nat.mul_pos p.2.pos ih

/-- `grp.series.abelian-composition-series`, part 2, which the prose cites: the pieces of a finite
abelian group are the cyclic groups of the primes in its order. Split off a subgroup of prime
order. -/
theorem factors_of_abelian (M : Multiset Nat.Primes) : ∀ {G : Type*} [Group G] [Finite G],
    (∀ a b : G, a * b = b * a) → Nat.card G = product M →
    compositionFactors G = M.map cyc := by
  induction M using Multiset.induction_on with
  | empty =>
    intro G _ _ _ h
    exact compositionFactors_eq_zero_iff.2 (Finite.card_le_one_iff_subsingleton.1 (h.trans product_zero).le)
  | cons p M ih =>
    intro G _ _ comm h
    rw [product_cons] at h
    have := Fact.mk p.2
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) (p : ℕ) ⟨_, h⟩
    have nor : (zpowers x).Normal := ⟨fun n hn g => by rwa [comm g n, mul_inv_cancel_right]⟩
    have card : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, hx]
    have quot : Nat.card (G ⧸ zpowers x) = product M := by
      have := card_eq_card_quotient_mul_card_subgroup (zpowers x)
      rw [h, card, mul_comm] at this
      exact (Nat.eq_of_mul_eq_mul_right p.2.pos this).symm
    have := ih (G := G ⧸ zpowers x) (by
      intro a b
      induction a using QuotientGroup.induction_on
      induction b using QuotientGroup.induction_on
      rw [← QuotientGroup.mk_mul, comm]; rfl) quot
    rw [← compositionFactors_quotient_add (zpowers x), this, factors_of_prime card,
      Multiset.map_cons, add_comm]
    rfl

end Arche.Lessons.Next.N2Pieces.Factors
