import Mathlib
import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Numbers

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Cyclic
open Subgroup MulAction
open Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Numbers
open Arche.Lessons.Foundations.MixedSheet
open scoped Pointwise
universe u

lemma inherited {m n : ℕ} (h : n.Coprime n.totient) (d : m ∣ n) :
    m.Coprime m.totient :=
  (h.coprime_dvd_left d).coprime_dvd_right (Nat.totient_dvd_of_dvd d)

lemma arithmetic {n : ℕ} (hn : 0 < n) :
    n.Coprime n.totient ↔ Squarefree n ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → ¬ p ∣ q - 1 := by
  constructor
  · intro h
    refine ⟨sf h,fun p q hp hq pd qd e => ?_⟩
    have qt := Nat.totient_dvd_of_dvd qd
    rw [Nat.totient_prime hq] at qt
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt pd (e.trans qt) h
  · rintro ⟨sq,none⟩
    by_contra h
    rcases totientNoncoprimeForcesPrimeObstruction hn h with
      ⟨p,hp,d⟩ | ⟨p,q,hp,hq,pd,qd,e⟩
    · exact Nat.squarefree_iff_prime_squarefree.mp sq p hp (by simpa [pow_two] using d)
    · exact none p q hp hq pd qd e

variable {G : Type u} [Group G] [Finite G]

/-- The two routes converge here: the complement acts trivially on the cyclic normal
subgroup, so the product of generators has the full group order. -/
lemma combine (cop : (Nat.card G).Coprime (Nat.card G).totient)
    (K H : Subgroup G) [K.Normal] [IsCyclic K] [IsCyclic H]
    (prod : Nat.card K * Nat.card H = Nat.card G) : IsCyclic G := by
  let f : H →* MulAut K := (MulAut.conjNormal (H := K)).comp H.subtype
  have a : Nat.card f.range ∣ Nat.card G := (card_range_dvd f).trans H.card_subgroup_dvd_card
  have b : Nat.card f.range ∣ (Nat.card G).totient := by
    apply f.range.card_subgroup_dvd_card.trans
    rw [IsCyclic.card_mulAut]
    exact Nat.totient_dvd_of_dvd K.card_subgroup_dvd_card
  have trivial : f.range = ⊥ := card_eq_one.mp (Nat.eq_one_of_dvd_coprimes cop a b)
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := K)
  obtain ⟨y,hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have eq : f y = 1 := by
    have h : f y ∈ f.range := ⟨y,rfl⟩
    rwa [trivial,mem_bot] at h
  have conj : (y : G) * x * (y : G)⁻¹ = x :=
    congrArg Subtype.val (DFunLike.congr_fun eq x)
  have commute : Commute (x : G) (y : G) := (mul_inv_eq_iff_eq_mul.mp conj).symm
  have c : (orderOf (x : G)).Coprime (orderOf (y : G)) := by
    rw [Subgroup.orderOf_coe,Subgroup.orderOf_coe,hx,hy]
    exact Nat.coprime_of_squarefree_mul (prod.symm ▸ sf cop)
  apply isCyclic_of_orderOf_eq_card ((x : G) * y)
  rw [commute.orderOf_mul_eq_mul_orderOf_of_coprime c,Subgroup.orderOf_coe,
    Subgroup.orderOf_coe,hx,hy,prod]

theorem normal {n : ℕ} (hn : 1 ≤ n) (cop : n.Coprime n.totient)
    (G : Type u) [Group G] (eq : Nat.card G = n) : IsCyclic G := by
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    subst n
    by_cases one : Nat.card G = 1
    · have := (Nat.card_eq_one_iff_unique.mp one).1
      infer_instance
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := default
    obtain ⟨k,hk⟩ := P.isPGroup.exists_card_eq
    have card : Nat.card P = p := dvd_antisymm
      (hk.symm ▸ (sf cop).pow_dvd_of_pow_dvd (hk ▸ P.card_subgroup_dvd_card))
      (P.dvd_card_of_dvd_card d)
    have cyc : IsCyclic P := isCyclic_of_card_dvd_prime (p := p) card.dvd
    have bound := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rw [normalizerMonoidHom_ker,← index,← relIndex,cyc.card_mulAut] at bound
    have nc : normalizer P ≤ centralizer (P : Set G) :=
      relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes cop
        ((relIndex_dvd_card ..).trans (card_subgroup_dvd_card _))
        (bound.trans (Nat.totient_dvd_of_dvd P.card_subgroup_dvd_card)))
    let K := (MonoidHom.transferSylow P nc).ker
    have c : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P nc
    have lt : Nat.card K < Nat.card G := by
      rw [← c.card_mul_card]
      exact lt_mul_of_one_lt_right Nat.card_pos (card.symm ▸ hp.one_lt)
    have : IsCyclic K := ih _ lt Nat.card_pos (inherited cop K.card_subgroup_dvd_card) K rfl
    exact combine cop K P c.card_mul_card

/-- Count the disjoint punctured conjugates in each maximal-subgroup orbit.
The count is the same one used in ProperSubgroupsNilpotentSolvable. -/
lemma counting (G : Type u) [Group G] [Finite G] [Nontrivial G]
    (cyclicProper : ∀ x : G, zpowers x ≠ ⊤)
    (normProper : ∀ D : Subgroup G, D ≠ ⊤ → D ≠ ⊥ → normalizer (D : Set G) ≠ ⊤)
    (meet : ∀ A B : Subgroup G, IsCoatom A → IsCoatom B → A ≠ B → A ⊓ B = ⊥) : False := by
  classical
  -- self-normalising
  let family (M : Subgroup G) := orbit (ConjAct G) M
  let U (M : Subgroup G) : Set G := ⋃ K : family M, (K.val : Set G)
  have inside (M : Subgroup G) : (M : Set G) ⊆ U M :=
    Set.subset_iUnion (fun K : family M => (K.val : Set G)) ⟨M, mem_orbit_self M⟩
  have one (M : Subgroup G) : (1 : G) ∈ U M := inside M M.one_mem
  have conjugate (M : Subgroup G) (hm : IsCoatom M) (K : family M) :
      IsCoatom K.val ∧ Nat.card K.val = Nat.card M := by
    obtain ⟨g, hg⟩ := K.property
    rw [← hg]
    let e := MulAut.conj (ConjAct.ofConjAct g)
    exact ⟨(e.mapSubgroup.isCoatom_iff M).mpr hm,
      card_map_of_injective (f := e.toMonoidHom) e.injective⟩
  -- Use the equivalent additive identity to avoid truncated subtraction.
  have selfNormalising (M : Subgroup G) (hm : IsCoatom M) :
      1 < Nat.card M ∧ (U M).ncard + M.index = 1 + Nat.card G := by
    have nontriv : M ≠ ⊥ := by
      obtain ⟨x, hx⟩ := exists_ne (1 : G)
      intro e
      have le := (isCoatom_iff_ge_of_le.mp hm).2 (zpowers x) (cyclicProper x)
        (e ▸ bot_le)
      exact hx (mem_bot.mp (e ▸ (le (mem_zpowers x))))
    have self : normalizer (M : Set G) = M :=
      le_antisymm ((isCoatom_iff_ge_of_le.mp hm).2 _ (normProper M hm.1 nontriv)
        M.le_normalizer) M.le_normalizer
    -- Number of conjugates via MulAction.orbitEquivQuotientStabilizer
    -- and Subgroup.conjAct_pointwise_smul_iff.
    have num : Nat.card (family M) = M.index := by
      have stab : stabilizer (ConjAct G) M = M.comap ConjAct.ofConjAct.toMonoidHom := by
        ext g
        rw [mem_stabilizer_iff]
        change g • M = M ↔ ConjAct.ofConjAct g ∈ M
        exact (conjAct_pointwise_smul_iff (g := ConjAct.ofConjAct g) (H := M)).trans
          (by rw [self])
      rw [show family M = orbit (ConjAct G) M from rfl,
        Nat.card_congr (orbitEquivQuotientStabilizer (ConjAct G) M), stab]
      rfl
    -- Remove the identity before summing, then restore it once.
    let part (K : family M) : Set G := (K.val : Set G) \ {1}
    have disj : Pairwise (Function.onFun Disjoint part) := by
      intro K L ne
      apply Set.disjoint_left.mpr
      intro x hx hy
      have h : x ∈ K.val ⊓ L.val := ⟨hx.1, hy.1⟩
      rw [meet _ _ (conjugate M hm K).1 (conjugate M hm L).1 (mt Subtype.ext ne)] at h
      exact hx.2 (mem_bot.mp h)
    have size (K : family M) : (part K).ncard = Nat.card M - 1 := by
      unfold part
      rw [Set.ncard_sdiff_singleton_of_mem K.val.one_mem, ← Nat.card_coe_set_eq]
      exact congrArg (· - 1) (conjugate M hm K).2
    have union : U M \ {1} = ⋃ K, part K := by
      exact Set.iUnion_sdiff {1} (fun K : family M => (K.val : Set G))
    have countParts : (U M \ {1}).ncard = M.index * (Nat.card M - 1) := by
      let := Fintype.ofFinite (family M)
      rw [union, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) disj,
        finsum_eq_sum_of_fintype]
      simp only [size, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, num]
    have big := M.one_lt_card_iff_ne_bot.mpr nontriv
    rw [Set.ncard_sdiff_singleton_of_mem (one M), Nat.mul_sub, M.index_mul_card,
      mul_one] at countParts
    have pos := (Set.ncard_pos (Set.toFinite (U M))).mpr (show (U M).Nonempty from ⟨1, one M⟩)
    have bound := Nat.mul_le_mul_left M.index big.le
    rw [M.index_mul_card, mul_one] at bound
    exact ⟨big, by omega⟩

  -- count
  obtain ⟨M, hm, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  obtain ⟨m, cm⟩ := selfNormalising M hm
  have k := one_lt_index_of_ne_top hm.1
  have less : U M ≠ Set.univ := by
    intro e
    rw [e, Set.ncard_univ] at cm
    omega
  obtain ⟨x, _, out⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr less)
  obtain ⟨L, hl, sub⟩ := (eq_top_or_exists_le_coatom (zpowers x)).resolve_left (cyclicProper x)
  have different : L ∉ family M := fun h =>
    out (Set.mem_iUnion.mpr ⟨⟨L, h⟩, sub (mem_zpowers x)⟩)
  obtain ⟨l, cl⟩ := selfNormalising L hl
  have inter : U L ∩ U M = {1} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨one L, one M⟩)
    intro y hy
    obtain ⟨A, ha⟩ := Set.mem_iUnion.mp hy.1
    obtain ⟨B, hb⟩ := Set.mem_iUnion.mp hy.2
    have ne : A.val ≠ B.val := by
      intro e
      have eq : family L = family M :=
        (orbit_eq_iff.mpr A.property).symm.trans (orbit_eq_iff.mpr (e.symm ▸ B.property))
      exact different (eq ▸ (show L ∈ family L from mem_orbit_self L))
    have h : y ∈ A.val ⊓ B.val := ⟨ha, hb⟩
    rw [meet _ _ (conjugate L hl A).1 (conjugate M hm B).1 ne] at h
    exact mem_bot.mp h
  have half (H : Subgroup G) (big : 1 < Nat.card H) : H.index * 2 ≤ Nat.card G :=
    (Nat.mul_le_mul_left H.index big).trans_eq H.index_mul_card
  have total := Set.ncard_union_add_ncard_inter (U L) (U M)
  rw [inter, Set.ncard_singleton] at total
  have tooMany : Nat.card G + 1 ≤ (U L ∪ U M).ncard := by
    have := half L l
    have := half M m
    omega
  exact (Set.ncard_le_card _).not_gt tooMany

lemma lifted (K : Subgroup G) [K.Normal] [IsCyclic (G ⧸ K)] :
    ∃ x : G, Nat.card K * Nat.card (zpowers x) = Nat.card G := by
  obtain ⟨y,hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G ⧸ K)
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective K y
  have d : Nat.card (G ⧸ K) ∣ orderOf g := hy ▸ orderOf_map_dvd (QuotientGroup.mk' K) g
  refine ⟨g ^ (orderOf g / Nat.card (G ⧸ K)),?_⟩
  rw [Nat.card_zpowers,orderOf_pow_orderOf_div (orderOf_pos g).ne' d,
    ← K.index_eq_card,K.card_mul_index]

lemma minimalDirection (G : Type u) [Group G] [Finite G]
    (cop : (Nat.card G).Coprime (Nat.card G).totient) : IsCyclic G := by
  classical
  induction n : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
  subst n
  by_contra noncyclic
  have : Nontrivial G := Nontrivial.of_not_isCyclic noncyclic
  have proper (K : Subgroup G) (h : K ≠ ⊤) : IsCyclic K := by
    have lt := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr h)
    rw [card_top] at lt
    exact ih _ lt K (inherited cop K.card_subgroup_dvd_card) rfl
  have simple (K : Subgroup G) [K.Normal] (h : K ≠ ⊤) : K = ⊥ := by
    by_contra e
    have lt : Nat.card (G ⧸ K) < Nat.card G := by
      rw [← K.index_eq_card,← K.index_mul_card]
      exact lt_mul_of_one_lt_right (show 0 < K.index from Nat.card_pos)
        (K.one_lt_card_iff_ne_bot.mpr e)
    have : IsCyclic (G ⧸ K) := ih _ lt _ (inherited cop K.card_quotient_dvd_card) rfl
    have := proper K h
    obtain ⟨x,hx⟩ := lifted K
    exact noncyclic (combine cop K (zpowers x) hx)
  have cyclicProper (x : G) : zpowers x ≠ ⊤ :=
    fun e => noncyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,e⟩)
  have centerTrivial : center G = ⊥ := by
    apply simple
    intro top
    obtain ⟨x,ne⟩ := exists_ne (1 : G)
    have : (zpowers x).Normal := normal_of_le_center (by rw [top];exact le_top)
    have eq := simple (zpowers x) (cyclicProper x)
    exact ne (mem_bot.mp (eq ▸ mem_zpowers x))
  apply counting G cyclicProper
  · intro D hd hne eq
    have : D.Normal := normalizer_eq_top_iff.mp eq
    exact hne (simple D hd)
  · intro A B ha hb ne
    apply eq_bot_iff.mpr
    intro x hx
    rw [mem_bot]
    have cent (K : Subgroup G) (hK : IsCoatom K) (h : x ∈ K) : K ≤ centralizer {x} := by
      have := proper K hK.1
      intro y hy
      exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
        ((IsCyclic.commGroup (α := K)).mul_comm (⟨y,hy⟩ : K) (⟨x,h⟩ : K)))
    have top : centralizer {x} = ⊤ := by
      by_contra h
      exact ne ((cent A ha hx.1).antisymm ((isCoatom_iff_ge_of_le.mp ha).2 _ h (cent A ha hx.1))
        |>.trans (((cent B hb hx.2).antisymm ((isCoatom_iff_ge_of_le.mp hb).2 _ h (cent B hb hx.2))).symm))
    have h : x ∈ center G := centralizer_eq_top_iff_subset.mp top (Set.mem_singleton x)
    rwa [centerTrivial,mem_bot] at h

theorem minimal (n : ℕ) (hn : 1 ≤ n) :
    ((∀ (G : Type) [Group G], Nat.card G = n → IsCyclic G) ↔ n.Coprime n.totient) ∧
    (n.Coprime n.totient ↔ Squarefree n ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → ¬ p ∣ q - 1) ∧
    (n.Coprime n.totient → ∀ (G : Type u) [Group G], Nat.card G = n → IsCyclic G) := by
  have suff (h : n.Coprime n.totient) (G : Type u) [Group G] (eq : Nat.card G = n) : IsCyclic G := by
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact minimalDirection G (eq.symm ▸ h)
  refine ⟨⟨?_,?_⟩,arithmetic hn,suff⟩
  · intro all
    by_contra bad
    obtain ⟨K,_,eq,ne⟩ := counter hn bad
    exact ne (all K eq)
  · intro cop G _ eq
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact minimalDirection G (eq.symm ▸ cop)

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Cyclic
