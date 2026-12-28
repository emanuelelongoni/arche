import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Factors
import Arche.Lessons.GroupSeries.JordanHolder
import Arche.Lessons.GroupSeries.ChiefFactorStructure
import Arche.Lessons.GroupSeries.ChiefJordanHolder
import Arche.Lessons.GroupSeries.OrderFromFactors
import Arche.Lessons.GroupSeries.RefineToComposition
import Mathlib.GroupTheory.PGroup
import Arche.Lessons.GroupSeries.CompositionSeriesChainConditions

namespace Arche.Lessons.Astra.SeriesMixedSheet1.Length

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.JordanHolder
open Arche.Lessons.GroupSeries.UnrefinableSeries
open Arche.Lessons.GroupSeries.CompositionSeriesChainConditions

universe u
variable {G : Type u} [Group G] [Finite G]

noncomputable def len (G : Type u) [Group G] [Finite G] : ℕ :=
  (exists_composition_by_descent G).choose.length

lemma length_eq {S : Series G} (h : S.IsComposition) : S.length = len G :=
  (by_refinements S _ h (exists_composition_by_descent G).choose_spec).length_eq

lemma simple_of_one (h : len G = 1) : IsSimpleGroup G := by
  obtain ⟨S, hS⟩ := exists_composition_by_descent G
  have hl := (length_eq hS).trans h
  have f := factorsHave_iff.mp hS 0 (by omega)
  rw [tm_zero, tm_of_le S (show S.length ≤ 0 + 1 by omega)] at f
  obtain ⟨hn,hs⟩ := f
  obtain ⟨_, ⟨e⟩⟩ := factor_bot_equiv (⊤ : Subgroup G)
  exact isSimpleGroup_invariant _ _ ⟨e.trans Subgroup.topEquiv⟩ hs

abbrev SimpleStep (H K : Subgroup G) := FactorHas (fun Q _ => IsSimpleGroup Q) K H

def ChainBound (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ S : Series G, S.Strict → (∀ i, (S.term i).IsSubnormal) →
    S.length ≤ len G ∧ (S.length = len G ↔ S.IsComposition)

open Arche.Lessons.GroupSeries

omit [Finite G] in
lemma refinement_count {T S : Series G} (h : T.Refines S) :
    S.length ≤ T.length ∧ (S.length = T.length → S = T) := by
  obtain ⟨j,h0,hl,s,e⟩ := refines_iff.mp h
  have bound (p q : ℕ) (pq : p ≤ q) (hq : q ≤ S.length) :
      j p + q ≤ j q + p := by
    induction q,pq using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have := s k hq
      specialize ih (by omega)
      omega
  have := bound 0 S.length (Nat.zero_le _) le_rfl
  refine ⟨by omega, fun eq => series_ext eq fun i hi => ?_⟩
  have := bound 0 i (Nat.zero_le _) hi
  have := bound i S.length hi le_rfl
  rw [e i hi, show j i = i by omega]

/-- Insert the normal steps, remove repetitions and then refine to composition. -/
theorem byRefinement (G : Type u) [Group G] [Finite G] : ChainBound G := by
  intro S hs sn
  have mono : Monotone (fun i : Fin (S.length+1) => S.term i.rev) :=
    fun _ _ h => term_antitone S (Fin.rev_le_rev.mpr h)
  obtain ⟨T,ht,t⟩ := exists_series_through mono (fun i => sn i.rev)
  obtain ⟨C,hc⟩ := exists_composition_by_descent G
  obtain ⟨D,hd,r⟩ := ((RefineToComposition.refine_against_composition_series G C hc).1 _
    (reduced_isSubnormal ht) (reduced_strict T)).2
  have ref : D.Refines S := by
    apply refines_of_strict hs (strict_of_isComposition hd)
    intro i
    obtain ⟨k,hk⟩ := t i.rev
    simp only [Fin.rev_rev] at hk
    obtain ⟨j,hj,ej⟩ := ChiefSeriesExist.exists_tm_of_refines r k
    exact ⟨⟨j,by omega⟩, (ej.trans hk).symm.trans (tm_val D ⟨j,by omega⟩)⟩
  obtain ⟨le,eq⟩ := refinement_count ref
  rw [← length_eq hd]
  exact ⟨le, fun h => eq h ▸ hd, fun h => (length_eq h).trans (length_eq hd).symm⟩

noncomputable def order (S : Series G) (i : Fin S.length) :=
  Nat.card (S.term i.castSucc ⧸ (S.term i.succ).subgroupOf (S.term i.castSucc))

def Twos (G : Type u) [Group G] := ∀ S : Series G, S.IsComposition → ∀ i, order S i = 2

lemma product {S : Series G} (hs : S.IsComposition) :
    Nat.card G = ∏ i, order S i :=
  ((OrderFromFactors.order_from_factors.2 S
    (isSubnormal_of_factorsHave hs)).2.2 inferInstance).1

lemma orders {S : Series G} (hs : S.IsComposition) :
    2 ^ len G ≤ Nat.card G ∧ (2 ^ len G = Nat.card G ↔ ∀ i, order S i = 2) := by
  have two (i : Fin S.length) : 2 ≤ order S i := by
    obtain ⟨hn,h⟩ := hs i
    exact Finite.one_lt_card (α := Factor (S.term i.castSucc) (S.term i.succ))
  have p : 2 ^ len G = ∏ _i : Fin S.length, (2 : ℕ) := by simp [length_eq hs]
  rw [p, product hs]
  refine ⟨Finset.prod_le_prod (fun i _ => two i), ?_,
    fun h => Finset.prod_congr rfl fun i _ => (h i).symm⟩
  intro he i
  by_contra ne
  refine ne_of_lt ?_ he
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (order S) (Finset.mem_univ i)]
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (two i) (Ne.symm ne)) (by simp)) ?_
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod (fun j _ => two j))

lemma countOrders (G : Type u) [Group G] [Finite G] :
    2 ^ len G ≤ Nat.card G ∧ (2 ^ len G = Nat.card G ↔ Twos G) ∧
      (2 ^ len G = Nat.card G ↔ ∃ k : ℕ, Nat.card G = 2 ^ k) := by
  obtain ⟨S,hs⟩ := exists_composition_by_descent G
  have e : 2 ^ len G = Nat.card G ↔ Twos G :=
    ⟨fun h _ hT => (orders hT).2.mp h, fun h => (orders hs).2.mpr (h S hs)⟩
  refine ⟨(orders hs).1, e, fun h => ⟨_,h.symm⟩, ?_⟩
  rintro ⟨k,hk⟩
  apply e.mpr
  intro T ht i
  have d : order T i ∣ 2 ^ k := by
    rw [← hk, product ht]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨hn,h⟩ := ht i
  -- The centre of a nontrivial p-group is nontrivial, hence a simple one
  -- is abelian of prime order (IsPGroup.isSimpleGroup_iff_card_eq).
  exact (IsPGroup.of_card_dvd_pow
    (G := Factor (T.term i.castSucc) (T.term i.succ)) d).isSimpleGroup_iff_card_eq.mp h
def AllSimple (G : Type u) [Group G] :=
  ∀ H K : Subgroup G, IsChiefFactor H K → SimpleStep K H

lemma chiefCount {S : Series G} (hs : S.IsChief) :
    S.length ≤ len G ∧ (S.length = len G ↔ AllSimple G) := by
  let : ∀ i, (S.term i).Normal := hs.1
  obtain ⟨decomp,info⟩ :=
    (ChiefFactorStructure.chief_factor_structure G).2 inferInstance S hs
  choose k R gR T ht using decomp
  let : ∀ i, Group (R i) := gR
  obtain ⟨_,sum,factors⟩ := info k R T ht
  obtain ⟨C,hc⟩ := exists_composition_by_descent G
  obtain ⟨eq,le,_⟩ := sum C hc
  rw [length_eq hc] at le eq
  refine ⟨le, ?_, ?_⟩
  · intro h
    have ones (i : Fin S.length) : k i = 1 := by
      by_contra ne
      have l : (∑ _i : Fin S.length, (1 : ℕ)) < ∑ j, k j :=
        Finset.sum_lt_sum (fun j _ => (ht j).one_le)
          ⟨i, Finset.mem_univ _, lt_of_le_of_ne (ht i).one_le (Ne.symm ne)⟩
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at l
      omega
    intro H K hHK
    obtain ⟨i,hH,hK,_,_,e,_⟩ := (ChiefJordanHolder.by_operators G ⟨S,hs⟩).2.2.2.2 H K hHK S hs
    obtain ⟨D,hd⟩ := exists_composition_by_descent (Factor (S.term i.castSucc) (S.term i.succ))
    have l := ((factors i).1 D hd).1
    rw [length_eq hd, ones i] at l
    exact ⟨inferInstance, isSimpleGroup_invariant _ _ ⟨e.symm⟩ (simple_of_one l)⟩
  · intro h
    have ch : S.IsChief ↔ ∀ i : Fin S.length,
        IsChiefFactor (S.term i.castSucc) (S.term i.succ) :=
      ((ChiefByFactors.chief_by_factors G).2 S hs.1 hs.2.1).out 1 3
    exact length_eq (S := S) (fun i => h _ _ (ch.mp hs i))

open SimplePowers
variable {k : ℕ} {T : Fin k → Subgroup G}

/- Successive factors of the partial-product chain need not be isomorphic to one another. -/
omit [Finite G] in
lemma slice (h : IsInternalProduct T) (j : Fin k) :
    FactorLike (partialProduct T (j.val+1)) (partialProduct T j.val) (T j) := by
  have dis : T j ⊓ partialProduct T j.val = ⊥ := by
    refine disjoint_iff.mp ((iSupIndep_def.mp h.indep j).mono_right (iSup_le fun l => ?_))
    exact le_iSup₂_of_le l.1 (fun e => l.2.ne (congrArg Fin.val e)) le_rfl
  have le : T j ≤ partialProduct T (j.val+1) :=
    le_iSup_of_le ⟨j,Nat.lt_succ_self _⟩ le_rfl
  have sup : partialProduct T (j.val+1) ≤ partialProduct T j.val ⊔ T j := by
    refine iSup_le fun ⟨l,hl⟩ => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | eq
    · exact le_sup_of_le_left (le_iSup_of_le ⟨l,lt⟩ le_rfl)
    · obtain rfl : l = j := Fin.ext eq
      exact le_sup_right
  have iso := factorIso_second (normal_of_normal (partialProduct_normal h _))
    (partialProduct_mono j.val.le_succ) le sup
  rw [dis] at iso
  exact factorLike_of_iso (factorIso_symm iso) (factor_bot_equiv _)

omit [Finite G] in
lemma sliceAt (h : IsInternalProduct T) (i : Fin (chain h).length) :
    ∃ j, FactorLike ((chain h).term i.castSucc) ((chain h).term i.succ) (T j) := by
  have hi : i.val < k := i.2
  let j : Fin k := ⟨k - (i.val+1),by omega⟩
  refine ⟨j,?_⟩
  have s := slice h j
  rw [show j.val + 1 = k - i.val by dsimp [j]; omega] at s
  exact s

omit [Finite G] in
lemma normalChain (h : IsInternalProduct T) (nt : ∀ i, Nontrivial (T i)) :
    (chain h).IsNormal ∧ (chain h).Strict := by
  refine ⟨fun i => partialProduct_normal h _, ?_⟩
  intro i eq
  obtain ⟨j,hn,⟨e⟩⟩ := sliceAt h i
  have := nt j
  have := e.toEquiv.nontrivial
  exact not_subsingleton _ (subsingleton_factor_iff.mpr (le_of_eq eq.symm))

omit [Finite G] in
lemma minimalAtZero (h : IsInternalProduct T) (nt : ∀ i, Nontrivial (T i))
    {C : Series G} (hc : C.IsChief) (eq : k = C.length) (z : Fin k) (hz : z.val = 0) :
    MinimalNormal (T z) := by
  obtain ⟨hn,hs⟩ := normalChain h nt
  obtain ⟨D,hd,r⟩ := (ChiefJordanHolder.by_operators G ⟨C,hc⟩).2.2.1 _ hn hs
  have same := (refinement_count r).2
    (eq.trans (ChiefJordanHolder.length_eq (ChiefJordanHolder.equivalent_by_operators hc hd)))
  have pos : 0 < k := by omega
  have c : (chain h).IsChief := same.symm ▸ hd
  have m := ChiefJordanHolder.bottom_minimal c pos
  have e : tm (chain h) ((chain h).length - 1) = partialProduct T (k - (k-1)) := by
    unfold chain
    exact tm_mkSeries (i := k-1) (by omega)
  rw [e] at m
  rw [show k - (k-1) = 1 by omega] at m
  have p : partialProduct T 1 = T z := by
    refine le_antisymm (iSup_le fun ⟨l,hl⟩ => ?_) (le_iSup_of_le ⟨z,by omega⟩ le_rfl)
    obtain rfl : l = z := Fin.ext (by omega)
    exact le_rfl
  rwa [p] at m

omit [Finite G] in
lemma simpleAt (h : IsInternalProduct T) (nt : ∀ i, Nontrivial (T i))
    {C : Series G} (hc : C.IsChief) (eq : k = C.length) (i : Fin k) : IsSimpleGroup (T i) := by
  let z : Fin k := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  let σ := Equiv.swap z i
  have perm : IsInternalProduct (T ∘ σ) :=
    ⟨fun j => h.normal _, h.indep.comp σ.injective, (σ.surjective.iSup_comp T).trans h.generate⟩
  have m := minimalAtZero perm (fun j => nt _) hc eq z rfl
  simp only [Function.comp_apply, σ, Equiv.swap_apply_left] at m
  have := nt i
  constructor
  intro L nl
  have n := (Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Factors.other_factors_commute
    h).2.2.1 i L nl
  rcases m.2.2 _ n (Subgroup.map_subtype_le L) with e | e
  · exact Or.inl (Subgroup.map_subtype_inj.mp (by rw [e, Subgroup.map_bot]))
  · exact Or.inr (Subgroup.map_subtype_inj.mp
      (by rw [e, Subgroup.map_top, Subgroup.range_subtype]))

def sizes (G : Type u) [Group G] : Set ℕ :=
  {k | ∃ T : Fin k → Subgroup G, IsInternalProduct T ∧ ∀ i, Nontrivial (T i)}

noncomputable def rank (G : Type u) [Group G] := sSup (sizes G)

def SimpleProduct (G : Type u) [Group G] :=
  ∃ (k : ℕ) (T : Fin k → Subgroup G), IsInternalProduct T ∧ ∀ i, IsSimpleGroup (T i)

lemma sizes_nonempty (G : Type u) [Group G] : (sizes G).Nonempty := by
  rcases subsingleton_or_nontrivial G with _ | _
  · refine ⟨0,fun _ => ⊤,⟨fun i => i.elim0, iSupIndep_subsingleton _, ?_⟩,fun i => i.elim0⟩
    exact Subsingleton.elim _ _
  · exact ⟨1,fun _ => ⊤,⟨fun _ => inferInstance,iSupIndep_subsingleton _,by simp⟩,
      fun _ => inferInstance⟩

lemma directCount {C : Series G} (hc : C.IsChief) :
    rank G ≤ C.length ∧ (rank G = C.length ↔ rank G = len G) ∧
      (rank G = len G ↔ SimpleProduct G) := by
  have bound : C.length ∈ upperBounds (sizes G) := by
    rintro k ⟨T,h,nt⟩
    obtain ⟨hn,hs⟩ := normalChain h nt
    exact ChiefJordanHolder.length_le hc hn hs
  have b : BddAbove (sizes G) := ⟨_,bound⟩
  have attained : rank G ∈ sizes G := Nat.sSup_mem (sizes_nonempty G) b
  have lower : rank G ≤ C.length := bound attained
  have upper := (chiefCount hc).1
  have forward (eq : rank G = C.length) : SimpleProduct G := by
    obtain ⟨T,h,nt⟩ := attained
    exact ⟨_,T,h,simpleAt h nt hc eq⟩
  have backward (p : SimpleProduct G) : rank G = len G := by
    obtain ⟨k,T,h,sim⟩ := p
    have le : k ≤ rank G := le_csSup b
      (show k ∈ sizes G from ⟨T,h,fun i => by have := sim i; infer_instance⟩)
    have comp : (chain h).IsComposition := by
      intro i
      obtain ⟨j,f⟩ := sliceAt h i
      have := sim j
      exact factorLike_simple f
    have : k = len G := length_eq comp
    omega
  exact ⟨lower,⟨fun e => backward (forward e), by intro; omega⟩,
    fun e => forward (by omega), backward⟩

noncomputable def chiefLen (G : Type u) [Group G] [Finite G] :=
  (ChiefSeriesExist.by_length_bound G).2.2.1.choose.length

lemma chiefLength_eq {C : Series G} (hc : C.IsChief) : C.length = chiefLen G :=
  ChiefJordanHolder.length_eq (ChiefJordanHolder.equivalent_by_operators hc
    (ChiefSeriesExist.by_length_bound G).2.2.1.choose_spec)

/-- grp.series.length-inequalities.proof-refine-and-count, all four comparisons
    with their equality criteria, allowing empty series and empty products. -/
theorem refineAndCount (G : Type u) [Group G] [Finite G] :
    ChainBound G ∧
    (2 ^ len G ≤ Nat.card G ∧ (2 ^ len G = Nat.card G ↔ Twos G) ∧
      (2 ^ len G = Nat.card G ↔ ∃ k : ℕ, Nat.card G = 2 ^ k)) ∧
    (chiefLen G ≤ len G ∧ (chiefLen G = len G ↔ AllSimple G)) ∧
    (rank G ≤ chiefLen G ∧ (rank G = chiefLen G ↔ rank G = len G) ∧
      (rank G = len G ↔ SimpleProduct G)) := by
  have hc := (ChiefSeriesExist.by_length_bound G).2.2.1.choose_spec
  exact ⟨byRefinement G, countOrders G, chiefCount hc, directCount hc⟩

/-- The empty decomposition gives the equality case for a trivial group. -/
example [Subsingleton G] : rank G = 0 ∧ chiefLen G = 0 ∧ len G = 0 := by
  have h : len G = 0 :=
    (length_eq (S := trivialSeries G) (fun i => i.elim0)).symm
  have a := (refineAndCount G).2.2.1.1
  have b := (refineAndCount G).2.2.2.1
  omega

lemma len_iso {A B : Type u} [Group A] [Group B] [Finite A] [Finite B]
    (e : A ≃* B) : len A = len B := by
  obtain ⟨S,h⟩ := exists_composition_by_descent A
  exact (length_eq h).symm.trans (length_eq (S := transport S e)
    (transport_factorsHave isSimpleGroup_invariant h e))

/-- Additivity at a normal step, by splicing the two composition series. -/
lemma normalDrop {H K : Subgroup G} (lt : H < K) (hn : (H.subgroupOf K).Normal) :
    len H < len K ∧ (len H + 1 = len K → SimpleStep H K) := by
  obtain ⟨Q,hq⟩ := exists_composition_by_descent (Factor K H)
  obtain ⟨T,ht⟩ := exists_composition_by_descent (H.subgroupOf K)
  have add : Q.length + T.length = len K :=
    length_eq (S := splice Q T) (splice_factorsHave isSimpleGroup_invariant hq ht)
  have a := (length_eq ht).trans (len_iso (Subgroup.subgroupOfEquivOfLe lt.le))
  have pos : 0 < Q.length := by
    by_contra! h
    have e : (⊤ : Subgroup (Factor K H)) = ⊥ :=
      (tm_zero Q).symm.trans (tm_of_le Q h)
    apply lt.not_ge
    apply subsingleton_factor_iff.mp
    exact ⟨fun x y => by
      have z (w : Factor K H) : w = 1 := Subgroup.mem_bot.mp (e ▸
        (show w ∈ (⊤ : Subgroup (Factor K H)) from Subgroup.mem_top w))
      exact (z x).trans (z y).symm⟩
  refine ⟨by omega, fun eq => ⟨hn, simple_of_one ?_⟩⟩
  rw [← length_eq hq]
  omega

/-- Count strict drops, skipping equal terms in the witnessing normal chain. -/
lemma subnormalDrop {H K : Subgroup G} (lt : H < K) (sn : H.IsSubnormal) :
    len H < len K ∧ (len H + 1 = len K → SimpleStep H K) := by
  obtain ⟨n,f,h0,hn,step,_⟩ := joined_of_le sn lt.le
  have aux (i : ℕ) (hi : i ≤ n) : f i = K ∨
      (len (f i) < len K ∧ (len (f i) + 1 = len K → SimpleStep (f i) K)) := by
    induction i with
    | zero => exact Or.inl h0
    | succ i ih =>
      specialize ih (by omega)
      obtain ⟨le,norm⟩ := step i hi
      rcases le.eq_or_lt with eq | less
      · rwa [eq]
      have d := normalDrop less norm
      right
      rcases ih with eq | ⟨prev,_⟩
      · rwa [← eq]
      · exact ⟨lt_trans d.1 prev, fun e => by have := d.1; omega⟩
  have r := aux n le_rfl
  rw [hn] at r
  exact r.resolve_left lt.ne

/-- The length-drop proof for a strict chain of subnormal subgroups. -/
theorem byDrops (G : Type u) [Group G] [Finite G] : ChainBound G := by
  intro S hs sn
  let L (i : ℕ) := len (tm S i)
  have init : L 0 = len G := by
    unfold L
    rw [tm_zero]
    exact len_iso Subgroup.topEquiv
  have step (i : ℕ) (hi : i < S.length) :
      L (i+1) < L i ∧ (L (i+1) + 1 = L i → SimpleStep (tm S (i+1)) (tm S i)) := by
    apply subnormalDrop (tm_lt_of_strict hs (Nat.lt_succ_self i) hi)
    exact (tm_val S (⟨i+1,by omega⟩ : Fin (S.length+1))) ▸ sn ⟨i+1,by omega⟩
  have count (i j : ℕ) (le : i ≤ j) (hj : j ≤ S.length) :
      L j + j ≤ L i + i := by
    induction j,le using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      have := (step k hj).1
      specialize ih (by omega)
      omega
  have full := count 0 S.length (Nat.zero_le _) le_rfl
  refine ⟨by omega, fun eq => ?_, length_eq⟩
  intro i
  have left := count 0 i.val (Nat.zero_le _) i.isLt.le
  have right := count (i.val+1) S.length i.isLt le_rfl
  have drop := step i.val i.isLt
  have d := drop.2 (by omega)
  rw [← tm_val S i.succ, ← tm_val S i.castSucc]
  exact d

end Arche.Lessons.Astra.SeriesMixedSheet1.Length
