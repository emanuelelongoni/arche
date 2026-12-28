import Arche.Lessons.GroupSeries.InducedSeries
import Arche.Lessons.GroupSeries.SchreierRefinement
import Arche.Lessons.GroupSeries.NormalClosureSeries
import Arche.Lessons.GroupSeries.CyclicCompositionSeries
import Arche.Lessons.GroupSeries.JordanHolder
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-!
Certificates for worked solutions on subnormal series and refinements. A series of `G` is a
`Series G` of `GroupSeries/Defs.lean`, with terms `tm S i` (trivial beyond the length).
-/

namespace Arche.Lessons.Sol.L7.B14

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open scoped Pointwise

universe u

/-! ### Shared lemmas -/

section Shared

variable {G : Type u} [Group G]

/-- The property "cyclic", for `Series.FactorsHave`. -/
abbrev Cyc : ∀ (Q : Type u) [Group Q], Prop := fun Q _ => IsCyclic Q

theorem cyc_iso : ∀ (Q R : Type u) [Group Q] [Group R], Nonempty (Q ≃* R) →
    IsCyclic Q → IsCyclic R := fun _ _ _ _ ⟨e⟩ _ =>
  isCyclic_of_surjective e.toMonoidHom e.surjective

/-- `(A ∩ H)/(B ∩ H)` embeds into `A/B`. -/
theorem inf_embeds (A B H : Subgroup G) [(B.subgroupOf A).Normal] :
    ∃ _ : ((B ⊓ H).subgroupOf (A ⊓ H)).Normal,
      ∃ f : (↥(A ⊓ H) ⧸ (B ⊓ H).subgroupOf (A ⊓ H)) →* (A ⧸ B.subgroupOf A),
        Function.Injective f := by
  have hk : (B ⊓ H).subgroupOf (A ⊓ H) =
      ((QuotientGroup.mk' (B.subgroupOf A)).comp
        (Subgroup.inclusion (inf_le_left : A ⊓ H ≤ A))).ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
      Subgroup.coe_inclusion, Subgroup.mem_inf]
    exact and_iff_left x.2.2
  have hn : ((B ⊓ H).subgroupOf (A ⊓ H)).Normal := by rw [hk]; infer_instance
  refine ⟨hn, QuotientGroup.lift _ ((QuotientGroup.mk' (B.subgroupOf A)).comp
    (Subgroup.inclusion (inf_le_left : A ⊓ H ≤ A))) hk.le, ?_⟩
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [QuotientGroup.eq_one_iff, hk]
    exact hq

theorem cyc_inf {A B : Subgroup G} (h : FactorHas Cyc A B) (H : Subgroup G) :
    FactorHas Cyc (A ⊓ H) (B ⊓ H) := by
  obtain ⟨hn, hc⟩ := h
  obtain ⟨hn', f, hf⟩ := inf_embeds A B H
  exact ⟨hn', isCyclic_of_injective f hf⟩

/-- A chain whose steps are cyclic is generated, from position `i` down, by one element for
each step that really descends. -/
theorem generated (c : ℕ → Subgroup G) (n : ℕ) (hn : c n = ⊥) (hle : ∀ i < n, c (i + 1) ≤ c i)
    (hc : ∀ i < n, FactorHas Cyc (c i) (c (i + 1))) [DecidablePred fun i => c (i + 1) ≠ c i] :
    ∀ d i, i + d = n → ∃ s : Finset G,
      s.card ≤ ((Finset.Ico i n).filter fun j => c (j + 1) ≠ c j).card ∧
      Subgroup.closure (s : Set G) = c i := by
  classical
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = n := by omega
    exact ⟨∅, by simp, by simp [hn]⟩
  | succ d ih =>
    intro i hi
    have hin : i < n := by omega
    obtain ⟨s, hs, hsc⟩ := ih (i + 1) (by omega)
    have hsplit : Finset.Ico i n = insert i (Finset.Ico (i + 1) n) := by
      ext; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hni : i ∉ Finset.Ico (i + 1) n := by simp
    rw [hsplit, Finset.filter_insert]
    split_ifs with h
    swap
    · exact ⟨s, hs, by rw [hsc]; exact not_not.1 h⟩
    obtain ⟨hnor, hcy⟩ := hc i hin
    obtain ⟨q, hq⟩ := hcy.exists_generator
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨insert (x : G) s, ?_, le_antisymm ?_ fun g hg => ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h' => hni (Finset.mem_of_mem_filter _ h'))]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hs 1)
    · rw [Subgroup.closure_le, Finset.coe_insert, Set.insert_subset_iff]
      refine ⟨x.2, fun y hy => hle i hin ?_⟩
      rw [← hsc]; exact Subgroup.subset_closure hy
    · obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hq (QuotientGroup.mk ⟨g, hg⟩))
      rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, Subgroup.mem_subgroupOf, ← hsc] at ha
      have hsub : Subgroup.closure (s : Set G) ≤
          Subgroup.closure (insert (x : G) s : Finset G) :=
        Subgroup.closure_mono (by simp)
      have hx : (x : G) ∈ Subgroup.closure (insert (x : G) s : Finset G) :=
        Subgroup.subset_closure (by simp)
      have := Subgroup.mul_mem _ (Subgroup.zpow_mem _ hx a) (hsub ha)
      simpa using this

open Classical in
/-- The number of steps of `S` that really descend (the non-trivial factors). -/
noncomputable def steps (S : Series G) : ℕ :=
  ((Finset.range S.length).filter fun i => tm S (i + 1) ≠ tm S i).card

/-- x.grp.series.series-and-refinements.11.solution -/
theorem series_refinements_11 (S : Series G) (hS : S.FactorsHave Cyc) :
    (∃ s : Finset G, s.card ≤ steps S ∧ Subgroup.closure (s : Set G) = ⊤) ∧
    ∀ H : Subgroup G, ∃ s : Finset H, s.card ≤ steps S ∧ Subgroup.closure (s : Set H) = ⊤ := by
  classical
  have gen : ∀ {K : Type u} [Group K] (T : Series K), T.FactorsHave Cyc →
      ∃ s : Finset K, s.card ≤ steps T ∧ Subgroup.closure (s : Set K) = ⊤ := by
    intro K _ T hT
    obtain ⟨s, hs, hc⟩ := generated (tm T) T.length (tm_length T)
      (fun i _ => tm_antitone T i.le_succ) (factorsHave_iff.1 hT) T.length 0 (by omega)
    refine ⟨s, ?_, by rw [hc, tm_zero]⟩
    rw [steps, Finset.range_eq_Ico]
    convert hs
  refine ⟨gen S hS, fun H => ?_⟩
  have hR : (restrict S H).FactorsHave Cyc := factorsHave_iff.2 fun i hi => by
    have hsub := isSubnormal_of_factorsHave hS
    exact factorHas_of_iso cyc_iso (factorIso_symm (restrict_factor hsub H hi))
      (cyc_inf (factorsHave_iff.1 hS i hi) H)
  obtain ⟨s, hs, hc⟩ := gen (restrict S H) hR
  refine ⟨s, hs.trans (Finset.card_le_card fun i hi => ?_), hc⟩
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, fun h => hi.2 ?_⟩
  rw [tm_restrict, tm_restrict, h]

/-! ### Exercise 12 -/

/-- x.grp.series.series-and-refinements.12.solution -/
theorem series_refinements_12 (S : Series G) (hS : S.IsSubnormal) (N : Subgroup G) [N.Normal] :
    (∀ i < S.length,
      let L := tm S (i + 1) ⊔ tm S i ⊓ N
      (L : Set G) = (tm S (i + 1) : Set G) * (tm S i ⊓ N : Subgroup G) ∧
      tm S (i + 1) ≤ L ∧ L ≤ tm S i ∧ (L.subgroupOf (tm S i)).Normal ∧
      ((tm S (i + 1)).subgroupOf L).Normal ∧
      FactorIso L (tm S (i + 1)) (tm S i ⊓ N) (tm S (i + 1) ⊓ N) ∧
      FactorIso L (tm S (i + 1)) (tm (restrict S N) i) (tm (restrict S N) (i + 1)) ∧
      (tm S (i + 1) ⊔ N) ⊓ tm S i = L ∧
      FactorIso (tm S i) L (tm S i ⊔ N) (tm S (i + 1) ⊔ N) ∧
      FactorIso (tm S i) L
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i)
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1)) ∧
      (tm S (i + 1)).relIndex (tm S i) =
        (tm (restrict S N) (i + 1)).relIndex (tm (restrict S N) i) *
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1)).relIndex
          (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i)) ∧
    ∃ T : Series G, T.IsSubnormal ∧ T.Refines S ∧ T.length = 2 * S.length ∧
      ∀ i < S.length, tm T (2 * i) = tm S i ∧ tm T (2 * i + 1) = tm S (i + 1) ⊔ tm S i ⊓ N ∧
        tm T (2 * i + 2) = tm S (i + 1) := by
  have key : ∀ i < S.length,
      let L := tm S (i + 1) ⊔ tm S i ⊓ N
      (L : Set G) = (tm S (i + 1) : Set G) * (tm S i ⊓ N : Subgroup G) ∧
      tm S (i + 1) ≤ L ∧ L ≤ tm S i ∧ (L.subgroupOf (tm S i)).Normal ∧
      ((tm S (i + 1)).subgroupOf L).Normal ∧
      FactorIso L (tm S (i + 1)) (tm S i ⊓ N) (tm S (i + 1) ⊓ N) ∧
      FactorIso L (tm S (i + 1)) (tm (restrict S N) i) (tm (restrict S N) (i + 1)) ∧
      (tm S (i + 1) ⊔ N) ⊓ tm S i = L ∧
      FactorIso (tm S i) L (tm S i ⊔ N) (tm S (i + 1) ⊔ N) ∧
      FactorIso (tm S i) L
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i)
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1)) ∧
      (tm S (i + 1)).relIndex (tm S i) =
        (tm (restrict S N) (i + 1)).relIndex (tm (restrict S N) i) *
        (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) (i + 1)).relIndex
          (tm (image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) i) := by
    intro i hi L
    have C := Arche.Lessons.GroupSeries.InducedSeries.induced_by_isomorphism_theorems S hS
    obtain ⟨-, -, h1, -⟩ := C.subgroup_factor N i hi
    obtain ⟨q1, q2, q3, -⟩ := C.quotient_factor N i hi
    have hle := tm_antitone S i.le_succ
    have hL : tm S i ⊓ N ⊔ tm S (i + 1) = L := sup_comm _ _
    rw [hL] at h1
    have hLi : L ≤ tm S i := sup_le hle inf_le_left
    have hn := isSubnormal_iff.1 hS i hi
    obtain ⟨_, hLn, -⟩ := id q2
    have hb : FactorIso L (tm S (i + 1)) (tm (restrict S N) i) (tm (restrict S N) (i + 1)) :=
      factorIso_symm h1
    have hc := factorIso_trans (factorIso_symm q2) (factorIso_symm q1)
    refine ⟨q3, le_sup_left, hLi, hLn, normal_mono hn hLi, ?_, hb, ?_, factorIso_symm q2, hc, ?_⟩
    · exact factorIso_trans hb (restrict_factor hS N hi)
    · rw [inf_comm]
      exact Arche.Lessons.GroupSeries.InducedSeries.dedekind hle
    · obtain ⟨_, _, ⟨e1⟩⟩ := hb
      obtain ⟨_, _, ⟨e2⟩⟩ := hc
      change _ = Nat.card (Factor _ _) * Nat.card (Factor _ _)
      rw [← Nat.card_congr e1.toEquiv, ← Nat.card_congr e2.toEquiv]
      exact (Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left hLi).symm
  refine ⟨key, ?_⟩
  set f : ℕ → Subgroup G := fun k =>
    if k % 2 = 0 then tm S (k / 2) else tm S (k / 2 + 1) ⊔ tm S (k / 2) ⊓ N with hf
  have he : ∀ i, f (2 * i) = tm S i := fun i => by
    have h1 : 2 * i % 2 = 0 := by omega
    have h2 : 2 * i / 2 = i := by omega
    simp only [hf, h1, h2, ite_true]
  have ho : ∀ i, f (2 * i + 1) = tm S (i + 1) ⊔ tm S i ⊓ N := fun i => by
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp only [hf, h1, h2, one_ne_zero, ite_false]
  have he2 : ∀ i, f (2 * i + 2) = tm S (i + 1) := fun i => he (i + 1)
  have hstep : ∀ k < 2 * S.length, f (k + 1) ≤ f k ∧ ((f (k + 1)).subgroupOf (f k)).Normal := by
    intro k hk
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · obtain ⟨-, -, h3, h4, -⟩ := key i (by omega)
      rw [he, ho]; exact ⟨h3, h4⟩
    · obtain ⟨-, h2, -, -, h5, -⟩ := key i (by omega)
      rw [show 2 * i + 1 + 1 = 2 * i + 2 from rfl, he2, ho]; exact ⟨h2, h5⟩
  refine ⟨mkSeries (2 * S.length) f ((he 0).trans (tm_zero S)) ((he _).trans (tm_length S))
    (fun k hk => (hstep k hk).1), ?_, ?_, rfl, fun i hi => ?_⟩
  · refine isSubnormal_iff.2 fun k hk => ?_
    have hk : k < 2 * S.length := hk
    rw [tm_mkSeries hk, tm_mkSeries hk.le]; exact (hstep k hk).2
  · refine refines_iff.2 ⟨fun i => 2 * i, rfl, rfl, fun i _ => show 2 * i < 2 * (i + 1) by omega,
      fun i hi => ?_⟩
    rw [tm_mkSeries (show 2 * i ≤ 2 * S.length by omega), he]
  · rw [tm_mkSeries (by omega), tm_mkSeries (by omega), tm_mkSeries (by omega), he, ho, he2]
    exact ⟨rfl, rfl, rfl⟩

end Shared

/-! ### Exercise 13 -/

theorem normal_triv {G : Type u} [Group G] [Subsingleton G] (H : Subgroup G) : H.Normal :=
  ⟨fun x hx g => by rw [Subsingleton.elim (g * x * g⁻¹) x]; exact hx⟩

theorem pseries (p : ℕ) [Fact p.Prime] (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G],
    Nat.card G = p ^ n → ∃ S : Series G, S.length = n ∧ S.IsNormal ∧
      ∀ i < n, (tm S (i + 1)).relIndex (tm S i) = p := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero =>
    intro G _ _ hc
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 (by simpa using hc)).1
    exact ⟨trivialSeries G, rfl, fun i => normal_triv _, by simp⟩
  | succ n ih =>
    intro G _ _ hc
    have hG : IsPGroup p G := IsPGroup.of_card hc
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1
      (hc ▸ Nat.one_lt_pow (Nat.succ_ne_zero n) hp.one_lt)
    have hZ := hG.center_nontrivial
    have hpZ : p ∣ Nat.card (Subgroup.center G) := by
      obtain ⟨k, hk, hk'⟩ := (hG.to_subgroup (Subgroup.center G)).nontrivial_iff_card.1 hZ
      rw [hk']; exact dvd_pow_self p hk.ne'
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpZ
    set Z := Subgroup.zpowers (z : G) with hZdef
    have hZc : Nat.card Z = p := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
    have hZn : Z.Normal := ⟨fun x hx g => by
      have hx' : x ∈ Subgroup.center G := Subgroup.zpowers_le.2 z.2 hx
      rw [Subgroup.mem_center_iff.1 hx' g, mul_inv_cancel_right]; exact hx⟩
    have hq : Nat.card (G ⧸ Z) = p ^ n := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hc, hZc, pow_succ] at this
      exact (Nat.eq_of_mul_eq_mul_right hp.pos this).symm
    obtain ⟨Q, hQl, hQn, hQi⟩ := ih (G ⧸ Z) hq
    have hQs := isSubnormal_of_isNormal hQn
    have hOs : (oneStep Z).IsSubnormal := isSubnormal_of_isNormal oneStep_isNormal
    have hlen : (splice Q (oneStep Z)).length = n + 1 := by
      change Q.length + 1 = n + 1; rw [hQl]
    refine ⟨splice Q (oneStep Z), hlen, isNormal_iff.2 fun i => ?_, fun i hi => ?_⟩
    · rcases le_or_gt i Q.length with h | h
      · rw [tm_splice_left Q _ h]
        exact (isNormal_iff.1 hQn i).comap _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.le
        rw [tm_splice_right]
        rw [tm_of_le (oneStep Z) (show (oneStep Z).length ≤ j by change 1 ≤ j; omega),
          Subgroup.map_bot]
        infer_instance
    · rcases lt_or_ge i Q.length with h | h
      · obtain ⟨_, _, ⟨e⟩⟩ := splice_factor_left hQs (oneStep Z) h
        exact (Nat.card_congr e.toEquiv).trans (hQi i (hQl ▸ h))
      · obtain rfl : i = Q.length + 0 := by omega
        obtain ⟨_, _, ⟨e⟩⟩ := splice_factor_right Q hOs (j := 0) (show 0 < 1 by omega)
        refine (Nat.card_congr e.toEquiv).trans ?_
        change (tm (oneStep Z) (0 + 1)).relIndex (tm (oneStep Z) 0) = p
        rw [tm_zero, zero_add, tm_oneStep_one, Subgroup.relIndex_top_right,
          Subgroup.index_bot, hZc]

/-- x.grp.series.series-and-refinements.13.solution -/
theorem series_refinements_13 (p : ℕ) [Fact p.Prime] (n : ℕ) (G : Type u) [Group G] [Finite G]
    (hG : Nat.card G = p ^ n) :
    (∃ S : Series G, S.length = n ∧ S.IsNormal ∧
      ∀ i < n, (tm S (i + 1)).relIndex (tm S i) = p) ∧
    ∀ k ≤ n, ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ k := by
  obtain ⟨S, hl, hn, hi⟩ := pseries p n G hG
  refine ⟨⟨S, hl, hn, hi⟩, fun k hk => ?_⟩
  have card : ∀ m ≤ n, Nat.card (tm S (n - m)) = p ^ m := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.sub_zero, ← hl, tm_length]; simp
    | succ m ih =>
      intro hm
      have hle := tm_antitone S (n - (m + 1)).le_succ
      have e : n - (m + 1) + 1 = n - m := by omega
      rw [← Arche.Lessons.GroupSeries.CyclicCompositionSeries.relIndex_mul_card hle,
        hi _ (by omega), Nat.succ_eq_add_one, e, ih (by omega), pow_succ, mul_comm]
  exact ⟨tm S (n - k), isNormal_iff.1 hn _, card k hk⟩

/-! ### Exercise 14 -/

/-- Order `1` or a prime. -/
abbrev PrimeOrOne : ∀ (Q : Type u) [Group Q], Prop := fun Q _ =>
  Nat.card Q = 1 ∨ (Nat.card Q).Prime

theorem primeOrOne_dvd {a b : ℕ} (h : b = 1 ∨ b.Prime) (hd : a ∣ b) : a = 1 ∨ a.Prime := by
  rcases h with rfl | h
  · exact Or.inl (Nat.dvd_one.1 hd)
  · rcases (Nat.dvd_prime h).1 hd with r | r
    · exact Or.inl r
    · exact Or.inr (r ▸ h)

theorem part_a {G : Type u} [Group G] (S : Series G) (hS : S.FactorsHave PrimeOrOne) :
    (∀ H : Subgroup G, ∃ T : Series H, T.FactorsHave PrimeOrOne) ∧
    ∀ (N : Subgroup G) [N.Normal], ∃ T : Series (G ⧸ N), T.FactorsHave PrimeOrOne := by
  have hsub := isSubnormal_of_factorsHave hS
  refine ⟨fun H => ⟨restrict S H, factorsHave_iff.2 fun i hi => ?_⟩,
    fun N _ => ⟨image S (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N),
      factorsHave_iff.2 fun i hi => ?_⟩⟩
  · obtain ⟨_, hp⟩ := factorsHave_iff.1 hS i hi
    obtain ⟨_, f, hf⟩ := inf_embeds (tm S i) (tm S (i + 1)) H
    obtain ⟨_, _, ⟨e⟩⟩ := restrict_factor hsub H hi
    refine ⟨(restrict_factor hsub H hi).1, ?_⟩
    change Nat.card _ = 1 ∨ (Nat.card _).Prime
    rw [Nat.card_congr e.toEquiv]
    exact primeOrOne_dvd hp (Subgroup.card_dvd_of_injective f hf)
  · obtain ⟨_, hp⟩ := factorsHave_iff.1 hS i hi
    have C := Arche.Lessons.GroupSeries.InducedSeries.induced_by_isomorphism_theorems S hsub
    obtain ⟨q1, q2, -, -⟩ := C.quotient_factor N i hi
    have h := factorIso_trans q1 q2
    obtain ⟨_, _, ⟨e⟩⟩ := h
    refine ⟨q1.1, ?_⟩
    change Nat.card _ = 1 ∨ (Nat.card _).Prime
    rw [Nat.card_congr e.toEquiv]
    exact primeOrOne_dvd hp (Subgroup.relIndex_dvd_of_le_left _ le_sup_left)

/-- A finite group with a subnormal series with abelian factors has one with factors of prime
order. -/
theorem prime_refine (n : ℕ) : ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n →
    ∀ S : Series G, S.FactorsHave (fun Q _ => ∀ a b : Q, a * b = b * a) →
    ∃ T : Series G, T.IsSubnormal ∧
      ∀ i < T.length, ((tm T (i + 1)).relIndex (tm T i)).Prime := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn S hS
    rcases subsingleton_or_nontrivial G with h | h
    · exact ⟨trivialSeries G, isSubnormal_of_isNormal fun _ => normal_triv _,
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    classical
    have hex : ∃ k, tm S k ≠ ⊤ := ⟨S.length, by rw [tm_length]; exact bot_ne_top⟩
    set k := Nat.find hex with hk
    have hk0 : k ≠ 0 := fun h0 => Nat.find_spec hex (by rw [← hk, h0, tm_zero])
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hjt : tm S j = ⊤ := not_not.1 (Nat.find_min hex (by omega))
    have hjl : j < S.length := by
      by_contra hc
      rw [tm_of_le S (by omega)] at hjt
      exact bot_ne_top hjt
    have hMne : tm S (j + 1) ≠ ⊤ := by
      have := Nat.find_spec hex
      rwa [← hk, hj] at this
    set M := tm S (j + 1) with hM
    obtain ⟨hnM, hab⟩ := factorsHave_iff.1 hS j hjl
    have hMn : M.Normal := by
      refine ⟨fun x hx g => ?_⟩
      exact normalIn_iff.1 hnM g (hjt ▸ Subgroup.mem_top g) x hx (hjt ▸ Subgroup.mem_top x)
    have hcomm : ∀ a b : G ⧸ M, a * b = b * a := by
      intro a b
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      have := hab (QuotientGroup.mk ⟨x, hjt ▸ Subgroup.mem_top x⟩)
        (QuotientGroup.mk ⟨y, hjt ▸ Subgroup.mem_top y⟩)
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
        Subgroup.mem_subgroupOf] at this
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      exact this
    let _ : CommGroup (G ⧸ M) := { (inferInstance : Group (G ⧸ M)) with mul_comm := hcomm }
    have : Nontrivial (G ⧸ M) := by
      by_contra hc
      rw [not_nontrivial_iff_subsingleton] at hc
      exact hMne (QuotientGroup.subgroup_eq_top_of_subsingleton M hc)
    obtain h' | ⟨H, hH, -⟩ := eq_top_or_exists_le_coatom (⊥ : Subgroup (G ⧸ M))
    · exact absurd h' bot_ne_top
    have : IsSimpleGroup ((G ⧸ M) ⧸ H) := by
      have : Nontrivial ((G ⧸ M) ⧸ H) := by
        by_contra hc
        rw [not_nontrivial_iff_subsingleton] at hc
        exact hH.1 (QuotientGroup.subgroup_eq_top_of_subsingleton H hc)
      refine ⟨fun K _ => ?_⟩
      have hle : H ≤ K.comap (QuotientGroup.mk' H) := fun x hx => by
        rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
        exact K.one_mem
      have hs := Subgroup.comap_injective (QuotientGroup.mk'_surjective H)
      rcases hle.eq_or_lt with h1 | h1
      · left
        apply hs
        rw [← h1, MonoidHom.comap_bot, QuotientGroup.ker_mk']
      · right
        apply hs
        rw [hH.2 _ h1, Subgroup.comap_top]
    have hprime : H.index.Prime := Group.is_simple_iff_prime_card.1 this
    set N := H.comap (QuotientGroup.mk' M) with hN
    have hNn : N.Normal := inferInstance
    have hNi : N.index.Prime := by
      rw [hN, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective M)]
      exact hprime
    have hlt : Nat.card N < n := by
      rw [← hn, ← N.card_mul_index]
      exact lt_mul_of_one_lt_right Nat.card_pos hNi.one_lt
    have hR : (restrict S N).FactorsHave (fun Q _ => ∀ a b : Q, a * b = b * a) :=
      factorsHave_iff.2 fun i hi => by
        have hsub := isSubnormal_of_factorsHave hS
        obtain ⟨_, hp⟩ := factorsHave_iff.1 hS i hi
        obtain ⟨_, f, hf⟩ := inf_embeds (tm S i) (tm S (i + 1)) N
        obtain ⟨_, _, ⟨e⟩⟩ := restrict_factor hsub N hi
        refine ⟨(restrict_factor hsub N hi).1, fun a b => e.injective (hf ?_)⟩
        rw [map_mul, map_mul, map_mul, map_mul]
        exact hp _ _
    obtain ⟨T, hT, hTp⟩ := ih _ hlt N rfl (restrict S N) hR
    refine ⟨addTop T, addTop_isSubnormal hT, fun i hi => ?_⟩
    cases i with
    | zero =>
      obtain ⟨_, _, ⟨e⟩⟩ := addTop_factor_zero (N := N) T
      change (Nat.card (Factor (tm (addTop T) 0) (tm (addTop T) 1))).Prime
      rw [Nat.card_congr e.toEquiv]
      change ((⊥ : Subgroup (G ⧸ N)).relIndex ⊤).Prime
      rw [Subgroup.relIndex_top_right, Subgroup.index_bot]
      exact hNi
    | succ i =>
      have hi' : i < T.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨_, _, ⟨e⟩⟩ := addTop_factor_succ hT hi'
      change (Nat.card (Factor (tm (addTop T) (i + 1)) (tm (addTop T) (i + 2)))).Prime
      rw [Nat.card_congr e.toEquiv]
      exact hTp i hi'

theorem gen_factors_cyclic {G : Type u} [Group G] {H K : Subgroup G}
    (hn : (K.subgroupOf H).Normal) (hp : (K.relIndex H).Prime) : FactorHas Cyc H K := by
  have : Fact (K.relIndex H).Prime := ⟨hp⟩
  exact ⟨hn, isCyclic_of_prime_card (p := K.relIndex H) rfl⟩

theorem rat_not_fg (s : Finset (Multiplicative ℚ)) : Subgroup.closure (s : Set (Multiplicative ℚ)) ≠ ⊤ := by
  intro h
  set d : ℕ := ∏ x ∈ s, (Multiplicative.toAdd x).den with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => Rat.den_nz _
  have key : ∀ y ∈ Subgroup.closure (s : Set (Multiplicative ℚ)),
      ∃ m : ℤ, Multiplicative.toAdd y * d = m := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨e, he⟩ : (Multiplicative.toAdd x).den ∣ d := Finset.dvd_prod_of_mem _ hx
      refine ⟨(Multiplicative.toAdd x).num * e, ?_⟩
      rw [he]
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    | one => exact ⟨0, by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨k, hk⟩ := hb
      exact ⟨m + k, by rw [toAdd_mul, add_mul, hm, hk]; push_cast; rfl⟩
    | inv a _ ha =>
      obtain ⟨m, hm⟩ := ha
      exact ⟨-m, by rw [toAdd_inv, neg_mul, hm]; push_cast; rfl⟩
  obtain ⟨m, hm⟩ := key (Multiplicative.ofAdd (1 / (2 * d))) (h ▸ Subgroup.mem_top _)
  rw [toAdd_ofAdd] at hm
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd0
  have h2 : ((2 * m : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast; rw [← hm]; field_simp
  have := Int.cast_injective h2
  omega

/-- x.grp.series.series-and-refinements.14.solution -/
theorem series_refinements_14 :
    (∀ (G : Type u) [Group G] (S : Series G), S.FactorsHave PrimeOrOne →
      (∀ H : Subgroup G, ∃ T : Series H, T.FactorsHave PrimeOrOne) ∧
      ∀ (N : Subgroup G) [N.Normal], ∃ T : Series (G ⧸ N), T.FactorsHave PrimeOrOne) ∧
    ((∃ S : Series (Multiplicative ℚ), S.FactorsHave (fun Q _ => ∀ a b : Q, a * b = b * a)) ∧
      ¬ ∃ S : Series (Multiplicative ℚ), S.FactorsHave Cyc) ∧
    (∀ (G : Type u) [Group G] [Finite G] (S : Series G),
      S.FactorsHave (fun Q _ => ∀ a b : Q, a * b = b * a) →
      ∃ T : Series G, (∀ i < T.length, ((tm T (i + 1)).relIndex (tm T i)).Prime) ∧
        T.FactorsHave Cyc) ∧
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], IsCyclic N → IsCyclic (G ⧸ N) →
      IsSupersolvable G) := by
  refine ⟨fun G _ S hS => part_a S hS, ⟨?_, ?_⟩, fun G _ _ S hS => ?_, fun G _ N _ h1 h2 => ?_⟩
  · refine ⟨oneStep _, factorsHave_iff.2 fun i hi => ?_⟩
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    refine ⟨(isSubnormal_iff.1 (isSubnormal_of_isNormal oneStep_isNormal)) 0 hi,
      fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm (G := ↥(tm _ 0))]
  · rintro ⟨S, hS⟩
    obtain ⟨⟨s, _, hs⟩, _⟩ := series_refinements_11 S hS
    exact rat_not_fg s hs
  · obtain ⟨T, hT, hp⟩ := prime_refine _ G rfl S hS
    exact ⟨T, hp, factorsHave_iff.2 fun i hi =>
      gen_factors_cyclic (isSubnormal_iff.1 hT i hi) (hp i hi)⟩
  · have hN : (oneStep N).FactorsHave Cyc := factorsHave_iff.2 fun i hi => by
      obtain rfl : i = 0 := by change i < 1 at hi; omega
      rw [tm_zero, zero_add, tm_oneStep_one]
      obtain ⟨_, ⟨e⟩⟩ := factor_bot_equiv (⊤ : Subgroup N)
      exact ⟨inferInstance, isCyclic_of_surjective (Subgroup.topEquiv.symm.trans e.symm).toMonoidHom
        (Subgroup.topEquiv.symm.trans e.symm).surjective⟩
    have hQ : (oneStep (G ⧸ N)).FactorsHave Cyc := factorsHave_iff.2 fun i hi => by
      obtain rfl : i = 0 := by change i < 1 at hi; omega
      rw [tm_zero, zero_add, tm_oneStep_one]
      obtain ⟨_, ⟨e⟩⟩ := factor_bot_equiv (⊤ : Subgroup (G ⧸ N))
      exact ⟨inferInstance, isCyclic_of_surjective (Subgroup.topEquiv.symm.trans e.symm).toMonoidHom
        (Subgroup.topEquiv.symm.trans e.symm).surjective⟩
    refine ⟨splice (oneStep (G ⧸ N)) (oneStep N), isNormal_iff.2 fun i => ?_,
      splice_factorsHave cyc_iso hQ hN⟩
    match i with
    | 0 => rw [tm_zero]; infer_instance
    | 1 =>
      rw [tm_splice_left _ _ (show 1 ≤ 1 from le_rfl), tm_oneStep_one, MonoidHom.comap_bot,
        QuotientGroup.ker_mk']
      infer_instance
    | k + 2 =>
      rw [tm_of_le _ (show (splice (oneStep (G ⧸ N)) (oneStep N)).length ≤ k + 2 by
        change 2 ≤ k + 2; omega)]
      infer_instance

/-! ### Exercise 16 -/

section Sixteen

variable {G : Type u} [Group G]

/-- The `i`-th factor `Gᵢ / Gᵢ₊₁` is infinite. -/
def InfFactor (S : Series G) (i : Fin S.length) : Prop :=
  Infinite (↥(S.term i.castSucc) ⧸ (S.term i.succ).subgroupOf (S.term i.castSucc))

/-- In a cyclic factor `A / B`, a subgroup strictly above `B` has finite index in `A`. -/
theorem finite_index {A B U : Subgroup G} (h : FactorHas Cyc A B) (hBU : B ≤ U) (hUA : U ≤ A)
    (hne : U ≠ B) : U.relIndex A ≠ 0 := by
  obtain ⟨hn, hc⟩ := h
  have hcom : ∀ a b : A ⧸ B.subgroupOf A, a * b = b * a :=
    fun a b => (IsCyclic.isMulCommutative (α := A ⧸ B.subgroupOf A)).is_comm.comm a b
  set V := (U.subgroupOf A).map (QuotientGroup.mk' (B.subgroupOf A)) with hV
  have hVn : V.Normal := ⟨fun x hx g => by rw [hcom g x, mul_inv_cancel_right]; exact hx⟩
  have hidx : V.index = U.relIndex A := by
    rw [hV, Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _)]
    · rfl
    · rw [QuotientGroup.ker_mk']; exact Subgroup.comap_mono hBU
  rw [← hidx]
  obtain ⟨c, hcg⟩ := hc.exists_generator
  obtain ⟨u, huU, huB⟩ : ∃ u ∈ U, u ∉ B := by
    by_contra hcon
    push Not at hcon
    exact hne (le_antisymm hcon hBU)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hcg (QuotientGroup.mk ⟨u, hUA huU⟩))
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zpow_zero, eq_comm, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hm
    exact huB hm
  have hcm : c ^ m ∈ V := by
    rw [hm]
    exact ⟨⟨u, hUA huU⟩, huU, rfl⟩
  set c' := QuotientGroup.mk' V c with hc'
  have hfin : IsOfFinOrder c' := isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm0, by
    rw [hc', ← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hcm⟩
  have htop : Subgroup.zpowers c' = ⊤ := by
    rw [hc', ← MonoidHom.map_zpowers, (Subgroup.eq_top_iff' _).2 hcg,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective V)]
  have : Nat.card (Subgroup.zpowers c') = V.index := by
    rw [htop]; exact Subgroup.card_top
  rw [← this, Nat.card_zpowers]
  exact hfin.orderOf_pos.ne'

/-- Indicator of an infinite factor at position `i` (index `0` means infinite). -/
noncomputable def inf1 (S : Series G) (i : ℕ) : ℕ := if (tm S (i + 1)).relIndex (tm S i) = 0 then 1 else 0

noncomputable def hir (S : Series G) : ℕ := ∑ i ∈ Finset.range S.length, inf1 S i

theorem block {T : Series G} (hT : T.IsSubnormal) {A B : Subgroup G} (hAB : FactorHas Cyc A B)
    {a b : ℕ} (hab : a ≤ b) (hbl : b ≤ T.length) (ha : tm T a = A) (hb : tm T b = B) :
    (∀ k, a ≤ k → k < b → FactorHas Cyc (tm T k) (tm T (k + 1))) ∧
      ∑ k ∈ Finset.Ico a b, inf1 T k = if B.relIndex A = 0 then 1 else 0 := by
  have hA : ∀ k, a ≤ k → tm T k ≤ A := fun k hk => ha ▸ tm_antitone T hk
  have hB : ∀ k, k ≤ b → B ≤ tm T k := fun k hk => hb ▸ tm_antitone T hk
  constructor
  · intro k hak hkb
    have h := cyc_inf hAB (tm T k)
    rw [inf_eq_right.2 (hA k hak), inf_eq_left.2 (hB k hkb.le)] at h
    obtain ⟨hn, hc⟩ := h
    have hstep := isSubnormal_iff.1 hT k (lt_of_lt_of_le hkb hbl)
    have hle : B.subgroupOf (tm T k) ≤ (tm T (k + 1)).subgroupOf (tm T k) :=
      Subgroup.comap_mono (hB (k + 1) hkb)
    refine ⟨hstep, isCyclic_of_surjective (QuotientGroup.map (B.subgroupOf (tm T k))
      ((tm T (k + 1)).subgroupOf (tm T k)) (MonoidHom.id _) hle) fun q => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk x, rfl⟩
  · have main : ∀ c, a ≤ c → c ≤ b →
        ∑ k ∈ Finset.Ico a c, inf1 T k = if (tm T c).relIndex A = 0 then 1 else 0 := by
      intro c hac
      induction c, hac using Nat.le_induction with
      | base => intro _; rw [Finset.Ico_self, ha]; simp
      | succ c hac ih =>
        intro hcb
        rw [Finset.sum_Ico_succ_top hac, ih (by omega), inf1]
        have hmul := Subgroup.relIndex_mul_relIndex (tm T (c + 1)) (tm T c) A
          (tm_antitone T c.le_succ) (hA c hac)
        by_cases h1 : (tm T c).relIndex A = 0
        · have h2 : (tm T (c + 1)).relIndex A = 0 := by rw [← hmul, h1, mul_zero]
          have hcB : tm T c = B := by
            by_contra hne
            exact finite_index hAB (hB c (by omega)) (hA c hac) hne h1
          have hsB : tm T (c + 1) = B :=
            le_antisymm (hcB ▸ tm_antitone T c.le_succ) (hB _ hcb)
          rw [ite_eq_left h1, ite_eq_left h2, hsB, hcB, Subgroup.relIndex_self, ite_eq_right one_ne_zero]
        · have h3 : (tm T (c + 1)).relIndex A = 0 ↔
              (tm T (c + 1)).relIndex (tm T c) = 0 := by
            rw [← hmul, mul_eq_zero, or_iff_left h1]
          rw [ite_eq_right h1, zero_add]
          exact if_congr h3.symm rfl rfl
    rw [main b hab le_rfl, hb]

theorem refine_same {S T : Series G} (hS : S.FactorsHave Cyc) (hT : T.IsSubnormal)
    (h : T.Refines S) : T.FactorsHave Cyc ∧ hir T = hir S := by
  obtain ⟨j, h0, hl, hj, he⟩ := refines_iff.1 h
  have hmono : ∀ a b, a ≤ b → b ≤ S.length → j a ≤ j b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun hb => (ih (by omega)).trans (hj b hb).le
  have blk : ∀ i < S.length,
      (∀ k, j i ≤ k → k < j (i + 1) → FactorHas Cyc (tm T k) (tm T (k + 1))) ∧
      ∑ k ∈ Finset.Ico (j i) (j (i + 1)), inf1 T k = inf1 S i := fun i hi =>
    block hT (factorsHave_iff.1 hS i hi) (hj i hi).le (hl ▸ hmono _ _ hi le_rfl)
      (he i hi.le).symm (he (i + 1) hi).symm
  have main : ∀ n ≤ S.length, (∀ k < j n, FactorHas Cyc (tm T k) (tm T (k + 1))) ∧
      ∑ k ∈ Finset.range (j n), inf1 T k = ∑ i ∈ Finset.range n, inf1 S i := by
    intro n
    induction n with
    | zero => intro _; rw [h0]; simp
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨b1, b2⟩ := blk n hn
      refine ⟨fun k hk => ?_, ?_⟩
      · rcases lt_or_ge k (j n) with h' | h'
        · exact i1 k h'
        · exact b1 k h' hk
      · rw [← Finset.sum_range_add_sum_Ico _ (hj n hn).le, i2, b2, Finset.sum_range_succ]
  obtain ⟨m1, m2⟩ := main S.length le_rfl
  rw [hl] at m1 m2
  exact ⟨factorsHave_iff.2 m1, m2⟩

theorem equiv_same {S T : Series G} (h : S.Equivalent T) : hir S = hir T := by
  obtain ⟨σ, hσ⟩ := h
  have e : ∀ U : Series G, hir U = ∑ i : Fin U.length, inf1 U i := fun U =>
    (Fin.sum_univ_eq_sum_range (inf1 U) U.length).symm
  rw [e, e]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  obtain ⟨_, _, ⟨f⟩⟩ := hσ i
  have : (tm S (i + 1)).relIndex (tm S i) =
      (tm T ((σ i : ℕ) + 1)).relIndex (tm T (σ i)) := by
    rw [← term_succ, ← term_castSucc, ← term_succ, ← term_castSucc]
    exact Nat.card_congr f.toEquiv
  unfold inf1
  rw [this]

theorem hir_card (S : Series G) : hir S = Nat.card {i : Fin S.length //
    InfFactor S i} := by
  classical
  have h : ∀ i : Fin S.length, InfFactor S i ↔
      (tm S (i + 1)).relIndex (tm S i) = 0 := fun i => by
    rw [← term_succ, ← term_castSucc]
    change Infinite _ ↔ Nat.card (↥(S.term i.castSucc) ⧸
      (S.term i.succ).subgroupOf (S.term i.castSucc)) = 0
    rw [Nat.card_eq_zero]
    exact ⟨Or.inr, fun h => h.resolve_left (not_isEmpty_of_nonempty
      (α := ↥(S.term i.castSucc) ⧸ (S.term i.succ).subgroupOf (S.term i.castSucc)))⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter]
  exact (Fin.sum_univ_eq_sum_range (inf1 S) S.length).symm

end Sixteen

/-- The series `ℤ × ℤ ≥ ℤ × 0 ≥ 0`, written multiplicatively. -/
theorem zz_series : ∃ S : Series (Multiplicative ℤ × Multiplicative ℤ), S.FactorsHave Cyc ∧
    hir S = 2 := by
  set N : Subgroup (Multiplicative ℤ × Multiplicative ℤ) :=
    (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)).ker with hN
  set f : ℕ → Subgroup (Multiplicative ℤ × Multiplicative ℤ) := fun i =>
    if i = 0 then ⊤ else if i = 1 then N else ⊥ with hf
  set S := mkSeries 2 f rfl rfl (fun i hi => by
    interval_cases i
    · exact le_top
    · exact bot_le) with hS
  have t0 : tm S 0 = ⊤ := tm_zero S
  have t1 : tm S 1 = N := tm_mkSeries (by omega)
  have t2 : tm S 2 = ⊥ := tm_length S
  have q1 : Nonempty ((↥(⊤ : Subgroup (Multiplicative ℤ × Multiplicative ℤ)) ⧸ N.subgroupOf ⊤)
      ≃* Multiplicative ℤ) := by
    set g := (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)).comp
      (⊤ : Subgroup (Multiplicative ℤ × Multiplicative ℤ)).subtype with hg
    have hk : N.subgroupOf ⊤ = g.ker := rfl
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective g fun y => ⟨⟨(1, y), Subgroup.mem_top _⟩, rfl⟩)⟩
  have q2 : Nonempty ((↥N ⧸ (⊥ : Subgroup _).subgroupOf N) ≃* Multiplicative ℤ) := by
    set g := (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).comp N.subtype with hg
    have hk : (⊥ : Subgroup _).subgroupOf N = g.ker := by
      ext x
      have h2 : x.1.2 = 1 := x.2
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot, MonoidHom.mem_ker, Prod.ext_iff]
      exact and_iff_left h2
    have : ((⊥ : Subgroup _).subgroupOf N).Normal := by rw [hk]; infer_instance
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective g fun y => ⟨⟨(y, 1), rfl⟩, rfl⟩)⟩
  have hz : Nat.card (Multiplicative ℤ) = 0 := Nat.card_eq_zero_of_infinite
  refine ⟨S, factorsHave_iff.2 fun i hi => ?_, ?_⟩
  · have hi : i < 2 := hi
    interval_cases i
    · rw [t0, zero_add, t1]
      obtain ⟨e⟩ := q1
      have : N.Normal := by rw [hN]; infer_instance
      exact ⟨inferInstance, isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective⟩
    · rw [t1, show 1 + 1 = 2 from rfl, t2]
      obtain ⟨e⟩ := q2
      exact ⟨inferInstance, isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective⟩
  · have r1 : N.relIndex ⊤ = 0 := by
      obtain ⟨e⟩ := q1
      exact (Nat.card_congr e.toEquiv).trans hz
    have r2 : (⊥ : Subgroup _).relIndex N = 0 := by
      obtain ⟨e⟩ := q2
      exact (Nat.card_congr e.toEquiv).trans hz
    change ∑ i ∈ Finset.range 2, inf1 S i = 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, inf1, zero_add,
      show 1 + 1 = 2 from rfl, t0, t1, t2, r1, r2, ite_true]

/-- x.grp.series.series-and-refinements.16.solution -/
theorem series_refinements_16 :
    (∀ (G : Type u) [Group G] (S T : Series G), S.FactorsHave Cyc → T.IsSubnormal →
      T.Refines S → T.FactorsHave Cyc ∧
        Nat.card {i : Fin T.length // InfFactor T i} =
        Nat.card {i : Fin S.length // InfFactor S i}) ∧
    (∀ (G : Type u) [Group G] (S T : Series G), S.FactorsHave Cyc → T.FactorsHave Cyc →
      Nat.card {i : Fin S.length // InfFactor S i} =
      Nat.card {i : Fin T.length // InfFactor T i}) ∧
    (∃ S : Series (Multiplicative ℤ × Multiplicative ℤ), S.FactorsHave Cyc ∧
      Nat.card {i : Fin S.length // InfFactor S i} = 2) ∧
    (∀ (G : Type u) [Group G] [Finite G] (S : Series G),
      Nat.card {i : Fin S.length // InfFactor S i} = 0) := by
  refine ⟨fun G _ S T hS hT h => ?_, fun G _ S T hS hT => ?_, ?_, fun G _ _ S => ?_⟩
  · rw [← hir_card, ← hir_card]
    exact refine_same hS hT h
  · rw [← hir_card, ← hir_card]
    by_cases hG : Subsingleton G
    · have z : ∀ U : Series G, hir U = 0 := fun U => Finset.sum_eq_zero fun i _ => by
        have : tm U (i + 1) = tm U i := Subsingleton.elim _ _
        rw [inf1, this, Subgroup.relIndex_self, ite_eq_right one_ne_zero]
      rw [z, z]
    have pos : ∀ U : Series G, 1 ≤ U.length := fun U => by
      by_contra hc
      refine hG ⟨fun a b => ?_⟩
      have h1 : (⊤ : Subgroup G) = ⊥ := by rw [← tm_zero U, tm_of_le U (by omega)]
      have h2 : ∀ x : G, x = 1 := fun x => Subgroup.mem_bot.1 (h1 ▸ Subgroup.mem_top x)
      rw [h2 a, h2 b]
    obtain ⟨⟨S', T', h1, h2, h3, h4, h5⟩, -⟩ :=
      Arche.Lessons.GroupSeries.SchreierRefinement.schreier_by_grid S T
        (isSubnormal_of_factorsHave hS) (isSubnormal_of_factorsHave hT) (pos S) (pos T)
    rw [← (refine_same hS h1 h3).2, ← (refine_same hT h2 h4).2]
    exact equiv_same h5
  · obtain ⟨S, h1, h2⟩ := zz_series
    exact ⟨S, h1, (hir_card S).symm.trans h2⟩
  · have : IsEmpty {i : Fin S.length // InfFactor S i} := ⟨fun ⟨i, hi⟩ => by
      have : Infinite (↥(S.term i.castSucc) ⧸
        (S.term i.succ).subgroupOf (S.term i.castSucc)) := hi
      exact not_finite (↥(S.term i.castSucc) ⧸
        (S.term i.succ).subgroupOf (S.term i.castSucc))⟩
    exact Nat.card_of_isEmpty

/-! ### Exercise 15 -/

section Fifteen

open Arche.Lessons.GroupSeries.CyclicCompositionSeries

/-- Ordered factorisations of `n`. -/
def OF (n : ℕ) : Type := {l : List ℕ // (∀ a ∈ l, 1 < a) ∧ l.prod = n}

/-- The number of ordered factorisations of `n`. -/
noncomputable def cnt (n : ℕ) : ℕ := Nat.card (OF n)

theorem of_one_nil (l : OF 1) : l.1 = [] := by
  obtain ⟨l, h, hp⟩ := l
  cases l with
  | nil => rfl
  | cons a t =>
    have h1 := h a (by simp)
    rw [List.prod_cons] at hp
    have := Nat.eq_one_of_mul_eq_one_right hp
    omega

theorem of_zero (l : OF 0) : False := by
  obtain ⟨l, h, hp⟩ := l
  have h0 := h 0 (List.prod_eq_zero_iff.1 hp)
  omega

theorem cnt_one : cnt 1 = 1 := by
  have : Unique (OF 1) := ⟨⟨⟨[], by simp, rfl⟩⟩, fun l => Subtype.ext (of_one_nil l)⟩
  exact Nat.card_unique

def consMap (n : ℕ) (x : Σ d : n.properDivisors, OF d) : OF n :=
  ⟨(n / x.1) :: x.2.1, by
    obtain ⟨⟨d, hd⟩, ⟨t, ht, htp⟩⟩ := x
    obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.1 hd
    have h1 : 1 < n / d := Nat.one_lt_div_of_mem_properDivisors hd
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      exacts [h1, ht a ha]
    · dsimp only
      rw [List.prod_cons, htp, Nat.div_mul_cancel hdn]⟩

theorem consMap_bij {n : ℕ} (hn : 1 < n) : Function.Bijective (consMap n) := by
  constructor
  · rintro ⟨⟨d, hd⟩, ⟨t, ht⟩⟩ ⟨⟨d', hd'⟩, ⟨t', ht'⟩⟩ h
    have h' := congrArg Subtype.val h
    simp only [consMap, List.cons.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    obtain rfl : d = d' := ht.2.symm.trans ht'.2
    rfl
  · rintro ⟨l, h, hp⟩
    cases l with
    | nil => simp at hp; omega
    | cons a t =>
      have ha := h a (by simp)
      rw [List.prod_cons] at hp
      have ht0 : t.prod ≠ 0 := fun h0 => by rw [h0, mul_zero] at hp; omega
      have hlt : t.prod < n := by
        rw [← hp]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ht0) ha
      have hd : t.prod ∈ n.properDivisors :=
        Nat.mem_properDivisors.2 ⟨Dvd.intro_left a hp, hlt⟩
      refine ⟨⟨⟨t.prod, hd⟩, ⟨t, fun b hb => h b (List.mem_cons_of_mem _ hb), rfl⟩⟩,
        Subtype.ext ?_⟩
      change (n / t.prod) :: t = a :: t
      rw [← hp, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ht0)]

theorem of_finite (n : ℕ) : Finite (OF n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · have : IsEmpty (OF 0) := ⟨of_zero⟩
      infer_instance
    · have : Subsingleton (OF 1) :=
        ⟨fun a b => Subtype.ext ((of_one_nil a).trans (of_one_nil b).symm)⟩
      infer_instance
    · have : ∀ d : (n + 2).properDivisors, Finite (OF d) := fun d =>
        ih d (Nat.mem_properDivisors.1 d.2).2
      exact Finite.of_surjective _ (consMap_bij (by omega)).2

theorem cnt_rec {n : ℕ} (hn : 1 < n) : cnt n = ∑ d ∈ n.properDivisors, cnt d := by
  have : ∀ d : n.properDivisors, Finite (OF d) := fun d => of_finite _
  rw [cnt, ← Nat.card_eq_of_bijective _ (consMap_bij hn), Nat.card_sigma]
  exact Finset.sum_coe_sort n.properDivisors cnt

/-- A computable form of the recursion. -/
def cf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n = 1 then 1 else ∑ d ∈ n.properDivisors, cf k d

theorem cnt_cf (k : ℕ) : ∀ n, 0 < n → n < 2 ^ k → cnt n = cf (k + 1) n := by
  induction k with
  | zero => intro n h1 h2; simp at h2; omega
  | succ k ih =>
    intro n h1 h2
    rw [cf]
    split_ifs with h
    · rw [h, cnt_one]
    · rw [cnt_rec (by omega)]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.1 hd
      have h3 := Nat.one_lt_div_of_mem_properDivisors hd
      have h4 : d * 2 ≤ n := by
        calc d * 2 ≤ d * (n / d) := Nat.mul_le_mul_left d h3
          _ = n := Nat.mul_div_cancel' hdn
      exact ih d (Nat.pos_of_dvd_of_pos hdn h1) (by rw [pow_succ] at h2; omega)

theorem cnt_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : cnt (p ^ (k + 1)) = 2 ^ k := by
  have sum : ∀ k, cnt (p ^ (k + 1)) = ∑ j ∈ Finset.range (k + 1), cnt (p ^ j) := fun k => by
    rw [cnt_rec (Nat.one_lt_pow (Nat.succ_ne_zero k) hp.one_lt), Nat.properDivisors_prime_pow hp,
      Finset.sum_map]
    rfl
  induction k with
  | zero => rw [sum, Finset.sum_range_one, pow_zero, cnt_one, pow_zero]
  | succ k ih => rw [sum, Finset.sum_range_succ, ← sum, ih, pow_succ, mul_two]

/-! #### The count depends only on the exponents -/

def phi (n m : ℕ) (e : n.primeFactors ≃ m.primeFactors) (d : ℕ) : ℕ :=
  ∏ p : n.primeFactors, (e p : ℕ) ^ d.factorization p

theorem phi_mul {n m : ℕ} (e : n.primeFactors ≃ m.primeFactors) {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) : phi n m e (a * b) = phi n m e a * phi n m e b := by
  rw [phi, phi, phi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul ha hb, add_apply, pow_add]

theorem phi_one {n m : ℕ} (e : n.primeFactors ≃ m.primeFactors) : phi n m e 1 = 1 := by
  simp [phi]

theorem phi_ne {n m : ℕ} (e : n.primeFactors ≃ m.primeFactors) (d : ℕ) : phi n m e d ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun p _ =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (e p).2).ne_zero

theorem phi_fact {n m : ℕ} (e : n.primeFactors ≃ m.primeFactors) (d : ℕ)
    (q : n.primeFactors) : (phi n m e d).factorization (e q) = d.factorization q := by
  have hpr : ∀ p : n.primeFactors, (e p : ℕ).Prime := fun p =>
    Nat.prime_of_mem_primeFactors (e p).2
  rw [phi, Nat.factorization_prod fun p _ => pow_ne_zero _ (hpr p).ne_zero, sum_apply,
    Finset.sum_eq_single q]
  · rw [(hpr q).factorization_pow, Finsupp.single_eq_same]
  · intro p _ hpq
    rw [(hpr p).factorization_pow, Finsupp.single_eq_of_ne]
    exact fun h => hpq (e.injective (Subtype.ext h.symm))
  · simp

theorem prod_factors {d n : ℕ} (hd : d ≠ 0) (hdn : d.primeFactors ⊆ n.primeFactors) :
    ∏ p : n.primeFactors, (p : ℕ) ^ d.factorization p = d := by
  rw [Finset.prod_coe_sort n.primeFactors fun p => p ^ d.factorization p,
    ← Finset.prod_subset hdn]
  · exact (Nat.prod_primeFactors_pow_factorization hd).symm
  · intro p _ hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    rw [hp, pow_zero]

theorem phi_inv {n m : ℕ} (hn : n ≠ 0) (e : n.primeFactors ≃ m.primeFactors) {d : ℕ}
    (hd : d ∣ n) : phi m n e.symm (phi n m e d) = d := by
  have hd0 : d ≠ 0 := fun h => hn (zero_dvd_iff.1 (h ▸ hd))
  conv_rhs => rw [← prod_factors hd0 (Nat.primeFactors_mono hd hn)]
  rw [phi]
  refine (Fintype.prod_equiv e _ _ fun q => ?_).symm
  rw [Equiv.symm_apply_apply, phi_fact]

theorem phi_top {n m : ℕ} (hm : m ≠ 0) (e : n.primeFactors ≃ m.primeFactors)
    (he : ∀ p, m.factorization (e p) = n.factorization p) : phi n m e n = m := by
  conv_rhs => rw [← prod_factors hm (Finset.Subset.refl _)]
  refine Fintype.prod_equiv e _ _ fun q => ?_
  rw [he]

theorem phi_list {n m : ℕ} (e : n.primeFactors ≃ m.primeFactors) (l : List ℕ)
    (h : ∀ a ∈ l, a ≠ 0) : phi n m e l.prod = (l.map (phi n m e)).prod := by
  induction l with
  | nil => simp [phi_one]
  | cons a t ih =>
    have ht : ∀ b ∈ t, b ≠ 0 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih ht]
    exact phi_mul e (h a (by simp)) (List.prod_ne_zero fun h0 => ht 0 h0 rfl)

theorem cnt_le {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (e : n.primeFactors ≃ m.primeFactors)
    (he : ∀ p, m.factorization (e p) = n.factorization p) : cnt n ≤ cnt m := by
  have := of_finite m
  have dvd : ∀ l : OF n, ∀ a ∈ l.1, a ∣ n := fun l a ha => l.2.2 ▸ List.dvd_prod ha
  have back : ∀ l : OF n, (l.1.map (phi n m e)).map (phi m n e.symm) = l.1 := fun l => by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l.1]
    exact List.map_congr_left fun a ha => phi_inv hn e (dvd l a ha)
  have f1 : ∀ l : OF n, (∀ b ∈ l.1.map (phi n m e), 1 < b) ∧
      (l.1.map (phi n m e)).prod = m := fun l => by
    refine ⟨fun b hb => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      have h1 : phi n m e a ≠ 1 := fun h => by
        have := phi_inv hn e (dvd l a ha)
        rw [h, phi_one] at this
        exact (l.2.1 a ha).ne this
      have := phi_ne e a
      omega
    · rw [← phi_list e l.1 fun a ha => (Nat.zero_lt_of_lt (l.2.1 a ha)).ne', l.2.2,
        phi_top hm e he]
  refine Nat.card_le_card_of_injective (fun l : OF n => (⟨_, f1 l⟩ : OF m)) fun a b h => ?_
  have h' : a.1.map (phi n m e) = b.1.map (phi n m e) := congrArg Subtype.val h
  exact Subtype.ext (by rw [← back a, ← back b, h'])

theorem cnt_exponents {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (e : n.primeFactors ≃ m.primeFactors)
    (he : ∀ p, m.factorization (e p) = n.factorization p) : cnt n = cnt m :=
  le_antisymm (cnt_le hn hm e he) (cnt_le hm hn e.symm fun p => by
    have := he (e.symm p)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm)

theorem cnt_squarefree {n m : ℕ} (hn : Squarefree n) (hm : Squarefree m)
    (h : n.primeFactors.card = m.primeFactors.card) : cnt n = cnt m := by
  refine cnt_exponents hn.ne_zero hm.ne_zero (Finset.equivOfCardEq h) fun p => ?_
  have one : ∀ {k : ℕ}, Squarefree k → ∀ q ∈ k.primeFactors, k.factorization q = 1 :=
    fun {k} hk q hq => by
      obtain ⟨hq1, hq2, hk0⟩ := Nat.mem_primeFactors.1 hq
      have h1 := hk.natFactorization_le_one q
      have h2 := hq1.factorization_pos_of_dvd hk0 hq2
      omega
  rw [one hm _ (Finset.equivOfCardEq h p).2, one hn _ p.2]

theorem sqf_value {n q : ℕ} (hn : Squarefree n) (hq : Squarefree q) (hq0 : 0 < q)
    (hq8 : q < 2 ^ 8) (h : n.primeFactors.card = q.primeFactors.card) : cnt n = cf 9 q :=
  (cnt_squarefree hn hq h).trans (cnt_cf 8 q hq0 hq8)

/-! #### Ordered partitions of the primes -/

/-- Ordered partitions of `s` into non-empty blocks. -/
def OP (s : Finset ℕ) : Type := {l : List (Finset ℕ) //
  (∀ B ∈ l, B.Nonempty) ∧ l.Pairwise Disjoint ∧ l.foldr (· ∪ ·) ∅ = s}

theorem blocks_prod (l : List (Finset ℕ)) (h : l.Pairwise Disjoint) :
    (l.map fun B => ∏ p ∈ B, p).prod = ∏ p ∈ l.foldr (· ∪ ·) ∅, p := by
  induction l with
  | nil => simp
  | cons B t ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.prod_cons, List.foldr_cons, ih h.2, Finset.prod_union]
    have : ∀ u : List (Finset ℕ), (∀ C ∈ u, Disjoint B C) →
        Disjoint B (u.foldr (· ∪ ·) ∅) := fun u => by
      induction u with
      | nil => simp
      | cons C v ihv =>
        intro hC
        rw [List.foldr_cons, Finset.disjoint_union_right]
        exact ⟨hC C (by simp), ihv fun D hD => hC D (List.mem_cons_of_mem _ hD)⟩
    exact this t h.1

theorem subset_blocks (l : List (Finset ℕ)) : ∀ B ∈ l, B ⊆ l.foldr (· ∪ ·) ∅ := by
  induction l with
  | nil => simp
  | cons C t ih =>
    intro B hB
    rw [List.foldr_cons]
    rcases List.mem_cons.1 hB with rfl | hB
    · exact Finset.subset_union_left
    · exact (ih B hB).trans Finset.subset_union_right

theorem list_primes (l : List ℕ) (h : ∀ a ∈ l, a ≠ 0) (hs : Squarefree l.prod) :
    (l.map Nat.primeFactors).Pairwise Disjoint ∧
    (l.map Nat.primeFactors).foldr (· ∪ ·) ∅ = l.prod.primeFactors := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons] at hs
    have ht : ∀ b ∈ t, b ≠ 0 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨i1, i2⟩ := ih ht hs.of_mul_right
    have hc := Nat.coprime_of_squarefree_mul hs
    refine ⟨List.pairwise_cons.2 ⟨fun B hB => ?_, i1⟩, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB
      exact (hc.coprime_dvd_right (List.dvd_prod hb)).disjoint_primeFactors
    · rw [List.map_cons, List.foldr_cons, i2, List.prod_cons,
        Nat.primeFactors_mul (h a (by simp)) (List.prod_ne_zero fun h0 => ht 0 h0 rfl)]

theorem cnt_partitions {n : ℕ} (hn : Squarefree n) : cnt n = Nat.card (OP n.primeFactors) := by
  have dvd : ∀ l : OF n, ∀ a ∈ l.1, a ∣ n := fun l a ha => l.2.2 ▸ List.dvd_prod ha
  have h0 : ∀ l : OF n, ∀ a ∈ l.1, a ≠ 0 := fun l a ha => (Nat.zero_lt_of_lt (l.2.1 a ha)).ne'
  have f1 : ∀ l : OF n, (∀ B ∈ l.1.map Nat.primeFactors, B.Nonempty) ∧
      (l.1.map Nat.primeFactors).Pairwise Disjoint ∧
      (l.1.map Nat.primeFactors).foldr (· ∪ ·) ∅ = n.primeFactors := fun l => by
    obtain ⟨a1, a2⟩ := list_primes l.1 (h0 l) (l.2.2.symm ▸ hn)
    refine ⟨fun B hB => ?_, a1, a2.trans (by rw [l.2.2])⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hB
    exact Nat.nonempty_primeFactors.2 (l.2.1 a ha)
  have back : ∀ l : OF n, (l.1.map Nat.primeFactors).map (fun B => ∏ p ∈ B, p) = l.1 :=
    fun l => by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l.1]
      exact List.map_congr_left fun a ha =>
        Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (dvd l a ha))
  refine Nat.card_eq_of_bijective (fun l : OF n => (⟨_, f1 l⟩ : OP n.primeFactors)) ⟨?_, ?_⟩
  · intro a b h
    have h' : a.1.map Nat.primeFactors = b.1.map Nat.primeFactors := congrArg Subtype.val h
    exact Subtype.ext (by rw [← back a, ← back b, h'])
  · rintro ⟨l, hne, hd, hu⟩
    have pr : ∀ B ∈ l, ∀ p ∈ B, p.Prime := fun B hB p hp =>
      Nat.prime_of_mem_primeFactors (hu ▸ subset_blocks l B hB hp)
    have g1 : (∀ a ∈ l.map (fun B => ∏ p ∈ B, p), 1 < a) ∧
        (l.map fun B => ∏ p ∈ B, p).prod = n := by
      refine ⟨fun a ha => ?_, ?_⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 ha
        obtain ⟨p, hp⟩ := hne B hB
        exact lt_of_lt_of_le (pr B hB p hp).one_lt (Finset.single_le_prod
          (fun q hq => (pr B hB q hq).one_le) hp)
      · rw [blocks_prod l hd, hu, Nat.prod_primeFactors_of_squarefree hn]
    refine ⟨⟨_, g1⟩, Subtype.ext ?_⟩
    change (l.map fun B => ∏ p ∈ B, p).map Nat.primeFactors = l
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun B hB => Nat.primeFactors_prod (pr B hB)

/-! #### Series of a cyclic group -/

variable {G : Type u} [Group G] [IsCyclic G] [Finite G]

omit [IsCyclic G] [Finite G] in
theorem factorOrders_prod (S : Series G) : (factorOrders S).prod = Nat.card G := by
  have h := take_factorOrders S le_rfl
  have hl : (factorOrders S).length = S.length := by simp [factorOrders]
  rw [← hl, List.take_length, hl, tm_length] at h
  simpa using h

omit [IsCyclic G] in
theorem factorOrders_gt {S : Series G} (hS : S.Strict) : ∀ a ∈ factorOrders S, 1 < a := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hi
  have h1 : (tm S (i + 1)).relIndex (tm S i) ≠ 1 := fun h =>
    strict_iff.1 hS i hi (le_antisymm (tm_antitone S i.le_succ) (Subgroup.relIndex_eq_one.1 h))
  have h0 : (tm S (i + 1)).relIndex (tm S i) ≠ 0 := Subgroup.index_ne_zero_of_finite
  omega

theorem card_series : Nat.card {S : Series G // S.IsSubnormal ∧ S.Strict} = cnt (Nat.card G) ∧
    ∀ l : List ℕ, (∀ a ∈ l, 1 < a) → l.prod = Nat.card G →
      ∃ S : Series G, S.IsSubnormal ∧ S.Strict ∧ factorOrders S = l ∧
        ∀ i ≤ l.length, Nat.card (tm S i) = Nat.card G / (l.take i).prod := by
  have surj : ∀ l : List ℕ, (∀ a ∈ l, 1 < a) → l.prod = Nat.card G →
      ∃ S : Series G, S.IsSubnormal ∧ S.Strict ∧ factorOrders S = l ∧
        ∀ i ≤ l.length, Nat.card (tm S i) = Nat.card G / (l.take i).prod := by
    intro l h1 hp
    let f : ℕ → Subgroup G := fun i => ofOrder G ((l.drop i).prod)
    have hdvd : ∀ i, (l.drop i).prod ∣ Nat.card G := fun i =>
      hp ▸ Dvd.intro_left _ (List.prod_take_mul_prod_drop l i)
    have hcard : ∀ i, Nat.card (f i) = (l.drop i).prod := fun i => card_ofOrder (hdvd i)
    have hdrop : ∀ i (hi : i < l.length), Nat.card (f i) = l[i] * Nat.card (f (i + 1)) :=
      fun i hi => by rw [hcard, hcard, List.drop_eq_getElem_cons hi, List.prod_cons]
    have hle : ∀ i < l.length, f (i + 1) ≤ f i := fun i hi =>
      IsCyclic.subgroup_le_iff_card_dvd.2 (hdrop i hi ▸ Dvd.intro_left _ rfl)
    have hrel : ∀ i (hi : i < l.length), (f (i + 1)).relIndex (f i) = l[i] := fun i hi =>
      Nat.eq_of_mul_eq_mul_right Nat.card_pos ((relIndex_mul_card (hle i hi)).trans (hdrop i hi))
    have h0 : f 0 = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [hcard]; exact hp)
    have hn : f l.length = ⊥ := Subgroup.eq_bot_of_card_eq _ (by rw [hcard]; simp)
    set S := mkSeries l.length f h0 hn hle with hS
    have ht : ∀ i ≤ l.length, tm S i = f i := fun i hi => tm_mkSeries hi
    refine ⟨S, isSubnormal_iff.2 fun i _ => normal_of_cyclic _ _, strict_iff.2 fun i hi => ?_,
      ?_, fun i hi => ?_⟩
    · have hi : i < l.length := hi
      rw [ht _ hi, ht _ hi.le]
      intro h
      have := hrel i hi
      rw [h, Subgroup.relIndex_self] at this
      exact (h1 _ (List.getElem_mem hi)).ne this
    · refine List.ext_getElem (by simp [factorOrders, hS]) fun i h2 h3 => ?_
      simp only [factorOrders, List.getElem_map, List.getElem_range]
      rw [ht _ h3, ht _ h3.le, hrel i h3]
    · rw [ht i hi, hcard]
      have hne : (l.take i).prod ≠ 0 := List.prod_ne_zero fun h => by
        have := h1 0 (List.mem_of_mem_take h); omega
      rw [← hp, ← List.prod_take_mul_prod_drop l i,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hne)]
  refine ⟨Nat.card_eq_of_bijective (fun S => (⟨factorOrders S.1, factorOrders_gt S.2.2,
    factorOrders_prod S.1⟩ : OF (Nat.card G))) ⟨?_, ?_⟩, surj⟩
  · intro S T h
    have h : factorOrders S.1 = factorOrders T.1 := congrArg Subtype.val h
    have hl : S.1.length = T.1.length := by simpa [factorOrders] using congrArg List.length h
    refine Subtype.ext (series_ext hl fun i hi => ?_)
    have a := take_factorOrders S.1 hi
    have b := take_factorOrders T.1 (hl ▸ hi)
    rw [h] at a
    have hne : ((factorOrders T.1).take i).prod ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at a; exact Nat.card_pos.ne a
    have : Nat.card (tm S.1 i) = Nat.card (tm T.1 i) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) (a.trans b.symm)
    exact (eq_ofOrder this).trans (eq_ofOrder rfl).symm
  · rintro ⟨l, h1, hp⟩
    obtain ⟨S, a, b, c, -⟩ := surj l h1 hp
    exact ⟨⟨S, a, b⟩, Subtype.ext c⟩

omit [Finite G] in
theorem equivalent_iff (S T : Series G) :
    S.Equivalent T ↔ (factorOrders S).Perm (factorOrders T) := by
  have ms : ∀ U : Series G, ((factorOrders U : List ℕ) : Multiset ℕ) =
      Multiset.map (fun i : Fin U.length => (tm U (i + 1)).relIndex (tm U i))
        (Finset.univ : Finset (Fin U.length)).val := fun U => by
    rw [Fin.univ_val_map]
    congr 1
    refine List.ext_getElem (by simp [factorOrders]) fun i h1 h2 => ?_
    simp [factorOrders]
  rw [← Multiset.coe_eq_coe, ms, ms]
  have iso : ∀ (i : Fin S.length) (j : Fin T.length),
      FactorIso (S.term i.castSucc) (S.term i.succ) (T.term j.castSucc) (T.term j.succ) ↔
      (tm S (i + 1)).relIndex (tm S i) = (tm T (j + 1)).relIndex (tm T j) := by
    intro i j
    rw [term_succ, term_succ, term_castSucc, term_castSucc]
    constructor
    · rintro ⟨_, _, ⟨e⟩⟩
      exact Nat.card_congr e.toEquiv
    · intro h
      obtain ⟨n1, ⟨e1⟩⟩ := factor_cyclic (tm S i) (tm S (i + 1))
      obtain ⟨n2, ⟨e2⟩⟩ := factor_cyclic (tm T j) (tm T (j + 1))
      rw [h] at e1
      exact ⟨n1, n2, ⟨e1.trans e2.symm⟩⟩
  constructor
  · rintro ⟨σ, hσ⟩
    conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (iso _ _).1 (hσ i)
  · intro h
    obtain ⟨σ, hσ⟩ := Arche.Lessons.GroupSeries.JordanHolder.exists_equiv_of_fibres
      (fun i : Fin S.length => (tm S (i + 1)).relIndex (tm S i))
      (fun j : Fin T.length => (tm T (j + 1)).relIndex (tm T j)) (fun c => by
        have key : ∀ (k : ℕ) (f : Fin k → ℕ),
            Nat.card {i // f i = c} = (Finset.univ.val.map f).count c := fun k f => by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Multiset.count_map]
          simp only [eq_comm]
          rfl
        rw [key, key, h])
    exact ⟨σ, fun i => (iso _ _).2 (hσ i).symm⟩

/-- x.grp.series.series-and-refinements.15.solution -/
theorem series_refinements_15 :
    (∀ (G : Type u) [Group G] [IsCyclic G] [Finite G],
      Nat.card {S : Series G // S.IsSubnormal ∧ S.Strict} = cnt (Nat.card G) ∧
      (∀ d, d ∣ Nat.card G → ∃! H : Subgroup G, Nat.card H = d) ∧
      (∀ H K : Subgroup G, H ≤ K ↔ Nat.card H ∣ Nat.card K) ∧
      (∀ l : List ℕ, (∀ a ∈ l, 1 < a) → l.prod = Nat.card G →
        ∃ S : Series G, S.IsSubnormal ∧ S.Strict ∧ factorOrders S = l ∧
          ∀ i ≤ l.length, Nat.card (tm S i) = Nat.card G / (l.take i).prod) ∧
      (∀ S T : Series G, S.Equivalent T ↔ (factorOrders S).Perm (factorOrders T)) ∧
      (∀ m : Multiset ℕ, (∀ a ∈ m, 1 < a) → m.prod = Nat.card G →
        ∃ S : Series G, S.IsSubnormal ∧ S.Strict ∧ (factorOrders S : Multiset ℕ) = m)) ∧
    [cnt 1, cnt 2, cnt 3, cnt 4, cnt 5, cnt 6, cnt 7, cnt 8, cnt 9, cnt 10, cnt 11, cnt 12] =
      [1, 1, 1, 2, 1, 3, 1, 4, 2, 3, 1, 8] ∧
    cnt 1 = 1 ∧ (∀ n, 1 < n → cnt n = ∑ d ∈ n.properDivisors, cnt d) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k → cnt (p ^ k) = 2 ^ (k - 1)) ∧
    (∀ n, Squarefree n → cnt n = Nat.card (OP n.primeFactors) ∧
      (n.primeFactors.card = 1 → cnt n = 1) ∧ (n.primeFactors.card = 2 → cnt n = 3) ∧
      (n.primeFactors.card = 3 → cnt n = 13) ∧ (n.primeFactors.card = 4 → cnt n = 75)) ∧
    (∀ n m : ℕ, n ≠ 0 → m ≠ 0 → ∀ e : n.primeFactors ≃ m.primeFactors,
      (∀ p, m.factorization (e p) = n.factorization p) → cnt n = cnt m) ∧
    (cnt 12 = 8 ∧ cnt 18 = 8 ∧ cnt 20 = 8 ∧ cnt 36 = 26 ∧ cnt 100 = 26) := by
  have val : ∀ n v, 0 < n → n < 2 ^ 8 → cf 9 n = v → cnt n = v := fun n v h1 h2 h3 =>
    (cnt_cf 8 n h1 h2).trans h3
  refine ⟨fun G _ _ _ => ?_, ?_, cnt_one, fun n => cnt_rec, fun p k hp hk => ?_,
    fun n hn => ⟨cnt_partitions hn, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun n m hn hm e he => cnt_exponents hn hm e he, ?_⟩
  · obtain ⟨h1, h2⟩ := card_series (G := G)
    refine ⟨h1, fun d hd => ⟨ofOrder G d, card_ofOrder hd, fun H h => eq_ofOrder h⟩,
      fun H K => IsCyclic.subgroup_le_iff_card_dvd, h2, equivalent_iff, fun m hm hp => ?_⟩
    obtain ⟨S, a, b, c, -⟩ := h2 m.toList (fun x hx => hm x (Multiset.mem_toList.1 hx))
      (by rw [Multiset.prod_toList, hp])
    exact ⟨S, a, b, by rw [c, Multiset.coe_toList]⟩
  · rw [val 1 1 (by norm_num) (by norm_num) (by decide +kernel),
      val 2 1 (by norm_num) (by norm_num) (by decide +kernel),
      val 3 1 (by norm_num) (by norm_num) (by decide +kernel),
      val 4 2 (by norm_num) (by norm_num) (by decide +kernel),
      val 5 1 (by norm_num) (by norm_num) (by decide +kernel),
      val 6 3 (by norm_num) (by norm_num) (by decide +kernel),
      val 7 1 (by norm_num) (by norm_num) (by decide +kernel),
      val 8 4 (by norm_num) (by norm_num) (by decide +kernel),
      val 9 2 (by norm_num) (by norm_num) (by decide +kernel),
      val 10 3 (by norm_num) (by norm_num) (by decide +kernel),
      val 11 1 (by norm_num) (by norm_num) (by decide +kernel),
      val 12 8 (by norm_num) (by norm_num) (by decide +kernel)]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [cnt_prime_pow hp, Nat.add_sub_cancel]
  · rw [sqf_value hn (q := 2) Nat.prime_two.squarefree (by norm_num) (by norm_num)
      (by rw [h, Nat.prime_two.primeFactors]; rfl)]
    decide +kernel
  · have e : Nat.primeFactors 6 = {2, 3} := by
      rw [show (6 : ℕ) = ∏ p ∈ ({2, 3} : Finset ℕ), p by decide]
      exact Nat.primeFactors_prod (by simp [Nat.prime_two, Nat.prime_three])
    rw [sqf_value hn (q := 6) (by decide +kernel) (by norm_num) (by norm_num)
      (by rw [h, e]; rfl)]
    decide +kernel
  · have e : Nat.primeFactors 30 = {2, 3, 5} := by
      rw [show (30 : ℕ) = ∏ p ∈ ({2, 3, 5} : Finset ℕ), p by decide]
      exact Nat.primeFactors_prod (by simp [Nat.prime_two, Nat.prime_three, Nat.prime_five])
    rw [sqf_value hn (q := 30) (by decide +kernel) (by norm_num) (by norm_num)
      (by rw [h, e]; rfl)]
    decide +kernel
  · have e : Nat.primeFactors 210 = {2, 3, 5, 7} := by
      rw [show (210 : ℕ) = ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), p by decide]
      exact Nat.primeFactors_prod (by
        simp [Nat.prime_two, Nat.prime_three, Nat.prime_five, Nat.prime_seven])
    rw [sqf_value hn (q := 210) (by decide +kernel) (by norm_num) (by norm_num)
      (by rw [h, e]; rfl)]
    decide +kernel
  · exact ⟨val 12 8 (by norm_num) (by norm_num) (by decide +kernel),
      val 18 8 (by norm_num) (by norm_num) (by decide +kernel),
      val 20 8 (by norm_num) (by norm_num) (by decide +kernel),
      val 36 26 (by norm_num) (by norm_num) (by decide +kernel),
      val 100 26 (by norm_num) (by norm_num) (by decide +kernel)⟩

end Fifteen

/-! ### Subnormal series, exercise 1 -/

section One

open Arche.Lessons.GroupSeries.NormalClosureSeries Equiv

abbrev P4 := Perm (Fin 4)

def pa : P4 := swap 0 1 * swap 2 3
def pb : P4 := swap 0 2 * swap 1 3
def pc : P4 := swap 0 3 * swap 1 2
def px : P4 := swap 0 1 * swap 1 2
def py : P4 := pa * px * pa⁻¹

def V4 : Subgroup P4 where
  carrier := {g | g = 1 ∨ g = pa ∨ g = pb ∨ g = pc}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ g h : P4, (g = 1 ∨ g = pa ∨ g = pb ∨ g = pc) → (h = 1 ∨ h = pa ∨ h = pb ∨ h = pc) →
        (g * h = 1 ∨ g * h = pa ∨ g * h = pb ∨ g * h = pc) := by decide +kernel
    exact fun {a b} ha hb => h a b ha hb
  inv_mem' := by
    have h : ∀ g : P4, (g = 1 ∨ g = pa ∨ g = pb ∨ g = pc) →
        (g⁻¹ = 1 ∨ g⁻¹ = pa ∨ g⁻¹ = pb ∨ g⁻¹ = pc) := by decide +kernel
    exact fun {a} ha => h a ha

def H2 : Subgroup P4 where
  carrier := {g | g = 1 ∨ g = pa}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ g h : P4, (g = 1 ∨ g = pa) → (h = 1 ∨ h = pa) → (g * h = 1 ∨ g * h = pa) := by
      decide +kernel
    exact fun {a b} ha hb => h a b ha hb
  inv_mem' := by
    have h : ∀ g : P4, (g = 1 ∨ g = pa) → (g⁻¹ = 1 ∨ g⁻¹ = pa) := by decide +kernel
    exact fun {a} ha => h a ha

theorem H_eq : Subgroup.zpowers pa = H2 :=
  le_antisymm (Subgroup.zpowers_le.2 (Or.inr rfl)) (by
    rintro g (rfl | rfl)
    exacts [one_mem _, Subgroup.mem_zpowers _])

theorem top1 : closureIn (Subgroup.zpowers pa) ⊤ = V4 := by
  apply le_antisymm
  · rw [closureIn, Subgroup.closure_le]
    rintro _ ⟨k, -, h, hh, rfl⟩
    rw [H_eq] at hh
    have key : ∀ k h : P4, (h = 1 ∨ h = pa) →
        (k * h * k⁻¹ = 1 ∨ k * h * k⁻¹ = pa ∨ k * h * k⁻¹ = pb ∨ k * h * k⁻¹ = pc) := by
      decide +kernel
    exact key k h hh
  · have conj : ∀ g : P4, (∃ k : P4, k * pa * k⁻¹ = g) →
        g ∈ closureIn (Subgroup.zpowers pa) ⊤ := fun g ⟨k, hk⟩ =>
      Subgroup.subset_closure ⟨k, Subgroup.mem_top _, pa, Subgroup.mem_zpowers _, hk⟩
    rintro g (rfl | rfl | rfl | rfl)
    · exact one_mem _
    · exact conj _ (by decide +kernel)
    · exact conj _ (by decide +kernel)
    · exact conj _ (by decide +kernel)

theorem top2 : closureIn (Subgroup.zpowers pa) V4 = Subgroup.zpowers pa := by
  refine le_antisymm ?_ (le_closureIn _ _)
  rw [closureIn, Subgroup.closure_le]
  rintro _ ⟨k, hk, h, hh, rfl⟩
  rw [H_eq] at hh ⊢
  have key : ∀ k h : P4, (k = 1 ∨ k = pa ∨ k = pb ∨ k = pc) → (h = 1 ∨ h = pa) →
      (k * h * k⁻¹ = 1 ∨ k * h * k⁻¹ = pa) := by decide +kernel
  exact key k h hk hh

theorem K_le : Subgroup.zpowers px ≤ alternatingGroup (Fin 4) :=
  Subgroup.zpowers_le.2 (Perm.mem_alternatingGroup.2 (by decide +kernel))

theorem bot1 : closureIn (Subgroup.zpowers px) ⊤ = alternatingGroup (Fin 4) := by
  apply le_antisymm
  · exact closureIn_le le_top (normal_of_normal inferInstance) K_le
  · rw [← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro g hg
    have key : ∀ g : P4, g.supportFinset.card = 3 → ∃ k : P4, k * px * k⁻¹ = g := by decide +kernel
    obtain ⟨k, hk⟩ := key g (card_supportFinset_eq_three_iff.2 hg)
    exact Subgroup.subset_closure ⟨k, Subgroup.mem_top _, px, Subgroup.mem_zpowers _, hk⟩

theorem bot2 : closureIn (Subgroup.zpowers px) (alternatingGroup (Fin 4)) =
    alternatingGroup (Fin 4) := by
  refine le_antisymm (closureIn_le_self K_le) fun g hg => ?_
  set L := closureIn (Subgroup.zpowers px) (alternatingGroup (Fin 4)) with hL
  have hx : px ∈ L := le_closureIn _ _ (Subgroup.mem_zpowers _)
  have hy : py ∈ L := Subgroup.subset_closure
    ⟨pa, Perm.mem_alternatingGroup.2 (by decide +kernel), px, Subgroup.mem_zpowers _, rfl⟩
  have key : ∀ g : P4, Perm.sign g = 1 → ∃ u ∈ [1, px, py, px * px, py * py],
      ∃ v ∈ [1, px, py, px * px, py * py], ∃ w ∈ [1, px, py, px * px, py * py],
      u * v * w = g := by decide +kernel
  have gens : ∀ u ∈ [1, px, py, px * px, py * py], u ∈ L := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    exacts [one_mem _, hx, hy, mul_mem hx hx, mul_mem hy hy]
  obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := key g (Perm.mem_alternatingGroup.1 hg)
  exact mul_mem (mul_mem (gens u hu) (gens v hv)) (gens w hw)

/-- x.grp.series.subnormal-series.01.solution -/
theorem subnormal_01 :
    let a : Perm (Fin 4) := swap 0 1 * swap 2 3
    let x : Perm (Fin 4) := swap 0 1 * swap 1 2
    let H := Subgroup.zpowers a
    let K := Subgroup.zpowers x
    ({g : Perm (Fin 4) | ∃ k, k * a * k⁻¹ = g} =
        {a, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}) ∧
    ((closureTerm H ⊤ 1 : Set (Perm (Fin 4))) =
        {1, a, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}) ∧
    closureTerm H ⊤ 2 = H ∧ HasChain H ⊤ 2 ∧ IsDefect H 2 ∧ ¬ H.Normal ∧
    (∀ g : Perm (Fin 4), g.IsThreeCycle ↔ ∃ k, k * x * k⁻¹ = g) ∧
    Nat.card {g : Perm (Fin 4) // g.IsThreeCycle} = 8 ∧
    (∀ i, closureTerm K ⊤ (i + 1) = alternatingGroup (Fin 4)) ∧
    alternatingGroup (Fin 4) ≠ K ∧ ¬ ∃ d, HasChain K ⊤ d := by
  intro a x H K
  have h1 : closureTerm H ⊤ 1 = V4 := top1
  have h2 : closureTerm H ⊤ 2 = H := by
    change closureIn H (closureTerm H ⊤ 1) = H
    rw [h1]; exact top2
  have chain : HasChain H ⊤ 2 := ⟨closureTerm H ⊤, rfl, h2, fun i _ =>
    ⟨closureTerm_succ_le le_top i, closureIn_normal _ _⟩⟩
  have nn : ¬ H.Normal := fun hn => by
    have := hn.conj_mem a (Subgroup.mem_zpowers _) (swap 1 2)
    change _ ∈ Subgroup.zpowers pa at this
    rw [H_eq] at this
    revert this
    change ¬ (_ = 1 ∨ _ = pa)
    decide +kernel
  have three : ∀ g : Perm (Fin 4), g.IsThreeCycle ↔ ∃ k, k * x * k⁻¹ = g := fun g => by
    rw [← card_supportFinset_eq_three_iff]
    revert g
    change ∀ g : P4, g.supportFinset.card = 3 ↔ ∃ k : P4, k * px * k⁻¹ = g
    decide +kernel
  have low : ∀ i, closureTerm K ⊤ (i + 1) = alternatingGroup (Fin 4) := fun i => by
    induction i with
    | zero => exact bot1
    | succ i ih =>
      change closureIn K (closureTerm K ⊤ (i + 1)) = _
      rw [ih]; exact bot2
  have ne : alternatingGroup (Fin 4) ≠ K := fun h => by
    have : pa ∈ alternatingGroup (Fin 4) := Perm.mem_alternatingGroup.2 (by decide +kernel)
    rw [h] at this
    have le : K ≤ (show Subgroup (Perm (Fin 4)) from
        MulAction.stabilizer (Perm (Fin 4)) (3 : Fin 4)) :=
      Subgroup.zpowers_le.2 (show x 3 = 3 by decide +kernel)
    have h3 : pa 3 = 3 := le this
    revert h3
    decide +kernel
  refine ⟨?_, ?_, h2, chain, ⟨chain, fun e he => ?_⟩, nn, three, ?_, low, ne, ?_⟩
  · ext g
    have key : ∀ g : P4, (∃ k : P4, k * pa * k⁻¹ = g) ↔ (g = pa ∨ g = pb ∨ g = pc) := by
      decide +kernel
    exact key g
  · rw [h1]; rfl
  · obtain ⟨C, c0, cd, hC⟩ := he
    by_contra hlt
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · have h : H = ⊤ := cd.symm.trans c0
      exact nn (h ▸ inferInstance)
    · have h := (hC 0 (by omega)).2
      rw [show C (0 + 1) = H from cd, c0] at h
      exact nn ⟨fun y hy g =>
        normalIn_iff.1 h g (Subgroup.mem_top _) y hy (Subgroup.mem_top _)⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight
      fun g : Perm (Fin 4) => (card_supportFinset_eq_three_iff (σ := g)).symm),
      Nat.card_eq_fintype_card]
    decide +kernel
  · rintro ⟨d, C, c0, cd, hC⟩
    have anti : ∀ i ≤ d, K ≤ C i := fun i hi => by
      induction hi using Nat.decreasingInduction with
      | self => exact cd.ge
      | of_succ j hj ih => exact ih.trans (hC j hj).1
    have big : ∀ i ≤ d, alternatingGroup (Fin 4) ≤ C i := by
      intro i
      induction i with
      | zero => intro _; rw [c0]; exact le_top
      | succ i ih =>
        intro hi
        obtain ⟨hle, hn⟩ := hC i (by omega)
        refine le_trans ?_ (closureIn_le hle hn (anti _ hi))
        refine bot2.ge.trans ?_
        rw [closureIn, Subgroup.closure_le]
        rintro _ ⟨k, hk, y, hy, rfl⟩
        exact Subgroup.subset_closure ⟨k, ih (by omega) hk, y, hy, rfl⟩
    exact ne (le_antisymm (cd ▸ big d le_rfl) K_le)

end One

/-! ### Subnormal series, exercise 2 -/

open DihedralGroup in
def HD : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ g h : DihedralGroup 4, (g = 1 ∨ g = sr 0) → (h = 1 ∨ h = sr 0) →
        (g * h = 1 ∨ g * h = sr 0) := by decide +kernel
    exact fun {a b} ha hb => h a b ha hb
  inv_mem' := by
    have h : ∀ g : DihedralGroup 4, (g = 1 ∨ g = sr 0) → (g⁻¹ = 1 ∨ g⁻¹ = sr 0) := by
      decide +kernel
    exact fun {a} ha => h a ha

open DihedralGroup in
def KD : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ g h : DihedralGroup 4, (g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2) →
        (h = 1 ∨ h = r 2 ∨ h = sr 0 ∨ h = sr 2) →
        (g * h = 1 ∨ g * h = r 2 ∨ g * h = sr 0 ∨ g * h = sr 2) := by decide +kernel
    exact fun {a b} ha hb => h a b ha hb
  inv_mem' := by
    have h : ∀ g : DihedralGroup 4, (g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2) →
        (g⁻¹ = 1 ∨ g⁻¹ = r 2 ∨ g⁻¹ = sr 0 ∨ g⁻¹ = sr 2) := by decide +kernel
    exact fun {a} ha => h a ha

open DihedralGroup in
/-- The pair in `D₄`: `⟨s⟩ ⊴ ⟨r², s⟩ ⊴ D₄`, and `r s r⁻¹ = r² s ∉ ⟨s⟩`. -/
theorem d4_pair : HD = Subgroup.zpowers (sr 0) ∧ KD = Subgroup.closure {r 2, sr 0} ∧
    HD ≤ KD ∧ (HD.subgroupOf KD).Normal ∧ KD.Normal ∧ KD.index = 2 ∧
    (∀ a b : KD, a * b = b * a) ∧
    r 1 * sr 0 * (r 1)⁻¹ = (r 2 * sr 0 : DihedralGroup 4) ∧
    (r 2 * sr 0 : DihedralGroup 4) ∉ HD ∧ ¬ HD.Normal := by
  have e : (r 2 * sr 0 : DihedralGroup 4) ∉ HD := by
    change ¬ (_ = 1 ∨ _ = sr 0); decide +kernel
  have c : r 1 * sr 0 * (r 1)⁻¹ = (r 2 * sr 0 : DihedralGroup 4) := by decide +kernel
  have hle : HD ≤ KD := by
    rintro g (rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
  have kn : KD.Normal := ⟨fun n hn g => by
    have key : ∀ n g : DihedralGroup 4, (n = 1 ∨ n = r 2 ∨ n = sr 0 ∨ n = sr 2) →
        (g * n * g⁻¹ = 1 ∨ g * n * g⁻¹ = r 2 ∨ g * n * g⁻¹ = sr 0 ∨ g * n * g⁻¹ = sr 2) := by
      decide +kernel
    exact key n g hn⟩
  have comm : ∀ a b : DihedralGroup 4, (a = 1 ∨ a = r 2 ∨ a = sr 0 ∨ a = sr 2) →
      (b = 1 ∨ b = r 2 ∨ b = sr 0 ∨ b = sr 2) → a * b = b * a := by decide +kernel
  have kc : ∀ a b : KD, a * b = b * a := fun a b => Subtype.ext (comm _ _ a.2 b.2)
  refine ⟨?_, ?_, hle, ?_, kn, ?_, kc, c, e, fun h => e (c ▸ h.conj_mem _ (Or.inr rfl) (r 1))⟩
  · refine le_antisymm ?_ (Subgroup.zpowers_le.2 (Or.inr rfl))
    rintro g (rfl | rfl)
    exacts [one_mem _, Subgroup.mem_zpowers _]
  · apply le_antisymm
    · have h1 : (r 2 : DihedralGroup 4) ∈ Subgroup.closure {r 2, sr 0} :=
        Subgroup.subset_closure (by simp)
      have h2 : (sr 0 : DihedralGroup 4) ∈ Subgroup.closure {r 2, sr 0} :=
        Subgroup.subset_closure (by simp)
      have h3 : (sr 2 : DihedralGroup 4) = sr 0 * r 2 := by decide
      rintro g (rfl | rfl | rfl | rfl)
      exacts [one_mem _, h1, h2, h3 ▸ mul_mem h2 h1]
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
  · exact ⟨fun n hn g => by
      change (g * n * g⁻¹ : KD).1 ∈ HD
      rw [kc g n, mul_inv_cancel_right]; exact hn⟩
  · have h4 : Nat.card KD = 4 := by
      change Nat.card {g : DihedralGroup 4 // g = 1 ∨ g = r 2 ∨ g = sr 0 ∨ g = sr 2} = 4
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have := KD.card_mul_index
    rw [h4, DihedralGroup.nat_card] at this
    omega

open DihedralGroup in
/-- x.grp.series.subnormal-series.02.solution -/
theorem subnormal_02 :
    (∀ (G : Type u) [Group G] (H K : Subgroup G), H ≤ K → ∀ g : G,
      H.map (MulAut.conj g).toMonoidHom ≤ K.map (MulAut.conj g).toMonoidHom) ∧
    (∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal] (g : G),
      K.map (MulAut.conj g).toMonoidHom = K) ∧
    (∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal] (g : G), ∃ c : K ≃* K,
      (∀ x : K, (c x : G) = g * x * g⁻¹) ∧ ∀ x : K, (c.symm x : G) = g⁻¹ * x * g) ∧
    (∀ (G : Type u) [Group G] (H : Subgroup G),
      (∀ g : G, H.map (MulAut.conj g).toMonoidHom = H) → H.Normal) ∧
    (∃ H K : Subgroup (DihedralGroup 4), H = Subgroup.zpowers (sr 0) ∧
      K = Subgroup.closure {r 2, sr 0} ∧ H ≤ K ∧ (H.subgroupOf K).Normal ∧ K.Normal ∧
      (∃ c : MulAut K, (∀ x : K, (c x : DihedralGroup 4) =
          r 1 * (x : DihedralGroup 4) * (r 1)⁻¹) ∧
        ∃ x : K, (x : DihedralGroup 4) ∈ H ∧ (c x : DihedralGroup 4) ∉ H) ∧ ¬ H.Normal) ∧
    (∀ (G : Type u) [Group G] (K : Subgroup G) [K.Normal] (H : Subgroup K) [H.Characteristic],
      (H.map K.subtype).Normal) := by
  refine ⟨fun G _ H K h g => Subgroup.map_mono h, fun G _ K _ g => ?_, fun G _ K _ g => ?_,
    fun G _ H h => ⟨fun n hn g => ?_⟩, ?_, fun G _ K _ H _ => inferInstance⟩
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (inferInstance : K.Normal).conj_mem x hx g
    · intro x hx
      refine ⟨g⁻¹ * x * g, ?_, ?_⟩
      · simpa using (inferInstance : K.Normal).conj_mem x hx g⁻¹
      · simp [mul_assoc]
  · exact ⟨MulAut.conjNormal g, fun x => MulAut.conjNormal_apply g x,
      fun x => MulAut.conjNormal_symm_apply g x⟩
  · have : (MulAut.conj g).toMonoidHom n ∈ H.map (MulAut.conj g).toMonoidHom := ⟨n, hn, rfl⟩
    rw [h g] at this
    exact this
  · obtain ⟨p1, p2, p3, p4, p5, -, -, p6, p7, p8⟩ := d4_pair
    refine ⟨HD, KD, p1, p2, p3, p4, p5, ⟨MulAut.conjNormal (r 1),
      fun x => MulAut.conjNormal_apply _ x, ⟨sr 0, p3 (Or.inr rfl)⟩, Or.inr rfl, ?_⟩, p8⟩
    rw [MulAut.conjNormal_apply]
    change r 1 * sr 0 * (r 1)⁻¹ ∉ HD
    rw [p6]; exact p7

/-! ### Subnormal series, exercise 3 -/

/-- x.grp.series.subnormal-series.03.solution -/
theorem subnormal_03 :
    (∀ (G : Type u) [Group G] (H : ℕ → Subgroup G) (d : ℕ), H 0 = ⊤ →
      (∀ i < d, H (i + 1) ≤ H i ∧ ((H (i + 1)).subgroupOf (H i)).Normal) →
      ∀ K : Subgroup G,
        H 0 ⊓ K = K ∧ (∀ i < d, H (i + 1) ⊓ K ≤ H i ⊓ K) ∧
        (∀ i < d, ∀ x ∈ H i ⊓ K, ∀ y ∈ H (i + 1) ⊓ K,
          x * y * x⁻¹ ∈ H (i + 1) ∧ x * y * x⁻¹ ∈ K) ∧
        (∀ i < d, ((H (i + 1) ⊓ K).subgroupOf (H i ⊓ K)).Normal) ∧
        Arche.Lessons.GroupSeries.NormalClosureSeries.HasChain ((H d ⊓ K).subgroupOf K) ⊤ d) ∧
    (∀ (G : Type u) [Group G] (A B : Subgroup G), (∀ x ∈ A, ∀ y ∈ B, x * y * x⁻¹ ∈ B) →
      ∀ x ∈ A, B.map (MulAut.conj x).toMonoidHom = B) := by
  refine ⟨fun G _ H d h0 h K => ?_, fun G _ A B h x hx => ?_⟩
  · have sentence : ∀ i < d, ∀ x ∈ H i ⊓ K, ∀ y ∈ H (i + 1) ⊓ K,
        x * y * x⁻¹ ∈ H (i + 1) ∧ x * y * x⁻¹ ∈ K := fun i hi x hx y hy =>
      ⟨normalIn_iff.1 (h i hi).2 x hx.1 y hy.1 ((h i hi).1 hy.1),
        K.mul_mem (K.mul_mem hx.2 hy.2) (K.inv_mem hx.2)⟩
    have nor : ∀ i < d, ((H (i + 1) ⊓ K).subgroupOf (H i ⊓ K)).Normal := fun i hi =>
      normalIn_iff.2 fun x hx y hy _ => Subgroup.mem_inf.2 (sentence i hi x hx y hy)
    have le : ∀ i < d, H (i + 1) ⊓ K ≤ H i ⊓ K := fun i hi => inf_le_inf_right _ (h i hi).1
    refine ⟨by rw [h0, top_inf_eq], le, sentence, nor,
      fun i => (H i ⊓ K).subgroupOf K,
      show (H 0 ⊓ K).subgroupOf K = ⊤ by rw [h0, top_inf_eq, Subgroup.subgroupOf_self], rfl,
      fun i hi => ⟨Subgroup.comap_mono (le i hi), normalIn_iff.2 fun x hx y hy _ => ?_⟩⟩
    exact Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.2 (sentence i hi x
      (Subgroup.mem_subgroupOf.1 hx) y (Subgroup.mem_subgroupOf.1 hy)))
  · apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact h x hx y hy
    · intro y hy
      refine ⟨x⁻¹ * y * x, ?_, by simp [mul_assoc]⟩
      simpa using h x⁻¹ (A.inv_mem hx) y hy

/-! ### Subnormal series, exercise 4 -/

theorem small_normal (G : Type u) [Group G] [Finite G] (hG : Nat.card G < 8) (H K : Subgroup G)
    (hle : H ≤ K) (hHK : (H.subgroupOf K).Normal) [K.Normal] : H.Normal := by
  by_contra hn
  have h1 : H ≠ ⊥ := fun h => hn (h ▸ inferInstance)
  have h2 : ¬ K ≤ H := fun h => hn (le_antisymm hle h ▸ inferInstance)
  have h3 : K ≠ ⊤ := fun h => hn ⟨fun x hx g =>
    normalIn_iff.1 hHK g (h ▸ Subgroup.mem_top g) x hx (h ▸ Subgroup.mem_top x)⟩
  have a : 2 ≤ Nat.card H := by
    have := (Subgroup.one_lt_card_iff_ne_bot H).2 h1
    omega
  have b : 2 ≤ H.relIndex K := by
    have u : H.relIndex K ≠ 1 := fun h => h2 (Subgroup.relIndex_eq_one.1 h)
    have v : H.relIndex K ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  have c : 2 ≤ K.index := by
    have u : K.index ≠ 1 := fun h => h3 (Subgroup.index_eq_one.1 h)
    have v : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    omega
  have e1 := Arche.Lessons.GroupSeries.CyclicCompositionSeries.relIndex_mul_card hle
  have e2 := K.card_mul_index
  have : 2 * 2 * 2 ≤ Nat.card G := by
    rw [← e2, ← e1]
    exact Nat.mul_le_mul (Nat.mul_le_mul b a) c
  omega

open DihedralGroup in
/-- x.grp.series.subnormal-series.04.solution -/
theorem subnormal_04 :
    (Nat.card (DihedralGroup 4) = 8 ∧ ∃ H K : Subgroup (DihedralGroup 4),
      H = Subgroup.zpowers (sr 0) ∧ K = Subgroup.closure {r 2, sr 0} ∧ H ≤ K ∧ K.index = 2 ∧
      K.Normal ∧ (∀ a b : K, a * b = b * a) ∧ (H.subgroupOf K).Normal ∧
      r 1 * sr 0 * (r 1)⁻¹ = (r 2 * sr 0 : DihedralGroup 4) ∧
      (r 2 * sr 0 : DihedralGroup 4) ∉ H ∧ ¬ H.Normal) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 8 → ∀ H K : Subgroup G,
      H ≤ K → (H.subgroupOf K).Normal → K.Normal → H.Normal) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨
      Nat.card G = 5 ∨ Nat.card G = 7 → IsCyclic G) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 4 → ∀ a b : G, a * b = b * a) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧ ∀ H : Subgroup (QuaternionGroup 2), H.Normal) := by
  refine ⟨⟨DihedralGroup.nat_card, ?_⟩, fun G _ _ hG H K hle hn _ => small_normal G hG H K hle hn,
    fun G _ h => ?_, fun G _ h a b => ?_, ?_, fun H => ⟨fun n hn g => ?_⟩⟩
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := d4_pair
    exact ⟨HD, KD, p1, p2, p3, p6, p5, p7, p4, p8, p9, p10⟩
  · have prime : ∀ p : ℕ, p.Prime → Nat.card G = p → IsCyclic G := fun p hp hc => by
      have : Fact p.Prime := ⟨hp⟩
      exact isCyclic_of_prime_card hc
    rcases h with h | h | h | h | h
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
      infer_instance
    · exact prime 2 Nat.prime_two h
    · exact prime 3 Nat.prime_three h
    · exact prime 5 Nat.prime_five h
    · exact prime 7 Nat.prime_seven h
  · have : IsMulCommutative G := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2)
      (by rw [h]; norm_num)
    exact this.is_comm.comm a b
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · have key : ∀ g n : QuaternionGroup 2, g * n * g⁻¹ = n ∨ g * n * g⁻¹ = n⁻¹ := by
      decide +kernel
    rcases key g n with h | h <;> rw [h]
    exacts [hn, H.inv_mem hn]

end Arche.Lessons.Sol.L7.B14
