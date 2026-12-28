import Mathlib
import Arche.Lessons.Astra.SeriesJordanHolder1.Length
import Arche.Lessons.Astra.SeriesJordanHolder1.Products
import Arche.Lessons.Astra.SeriesJordanHolder1.Trivial
import Arche.Lessons.GroupSeries.InducedSeries
import Arche.Lessons.GroupSeries.OrderFromFactors
import Arche.Lessons.GroupSeries.IndecomposableCyclic
import Arche.Lessons.Catalogue.Sylow.AffineMapsOfOrderPQ

/-!
Certificates for worked solutions of the exercises on the Jordan-Hölder theorem and on
Krull-Remak-Schmidt (batch B03).
-/

namespace Arche.Lessons.Sol.L7.B03

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.JordanHolder
open Arche.Lessons.GroupSeries.UnrefinableSeries

universe u

/-! ### Common facts -/

/-- The order of a group is the product of the indices of the steps of a subnormal series. -/
theorem card_eq_prod {G : Type u} [Group G] [Finite G] (S : Series G) (hS : S.IsSubnormal) :
    Nat.card G = ∏ i : Fin S.length, (S.term i.succ).relIndex (S.term i.castSucc) :=
  (((Arche.Lessons.GroupSeries.OrderFromFactors.order_from_factors.2 S hS).2.2
    inferInstance).1)

theorem relIndex_eq_of_iso {G H : Type u} [Group G] [Group H] {A B : Subgroup G}
    {C D : Subgroup H} (h : FactorIso A B C D) : B.relIndex A = D.relIndex C := by
  obtain ⟨_, _, ⟨e⟩⟩ := h
  exact Nat.card_congr e.toEquiv

/-! ### x.grp.series.jordan-holder.12 -/

theorem unrefinable_reduced {G : Type u} [Group G] (S : Series G) (hS : S.IsSubnormal)
    (hU : ¬ ∃ T : Series G, T.IsSubnormal ∧ T.ProperlyRefines S) :
    (reduced S).IsComposition := by
  refine reduced_isComposition fun i hi hne => ?_
  have hn := isSubnormal_iff.1 hS i hi
  have hle := tm_antitone S i.le_succ
  refine (factorHas_isSimpleGroup_iff hle).2 ⟨hn, lt_of_le_of_ne hle hne, fun X h1 h2 hX => ?_⟩
  by_contra hc
  rw [not_or] at hc
  exact hU ⟨insertTerm S i hi X h1 h2, insert_isSubnormal hS hX,
    insert_properlyRefines (lt_of_le_of_ne h1 (Ne.symm hc.1)) (lt_of_le_of_ne h2 hc.2)⟩

theorem length_reduced_le {G : Type u} [Group G] (S : Series G) :
    (reduced S).length ≤ S.length ∧ ((reduced S).length = S.length ↔ S.Strict) := by
  classical
  obtain ⟨e, _⟩ := exists_reduced_pos S
  have h : (reduced S).length = Fintype.card {i : Fin S.length // tm S (i + 1) ≠ tm S i} := by
    simpa using Fintype.card_congr e.toEquiv
  have h' := Fintype.card_subtype_le (fun i : Fin S.length => tm S (i + 1) ≠ tm S i)
  rw [Fintype.card_fin] at h'
  refine ⟨h ▸ h', fun he => strict_iff.2 fun i hi => ?_, fun hs => ?_⟩
  · by_contra hc
    have := Fintype.card_subtype_lt (p := fun i : Fin S.length => tm S (i + 1) ≠ tm S i)
      (x := ⟨i, hi⟩) (not_not.2 hc)
    rw [Fintype.card_fin, ← h, he] at this
    exact lt_irrefl _ this
  · rw [h, Fintype.card_of_subtype (Finset.univ : Finset (Fin S.length))
      (fun i => by simpa using strict_iff.1 hs i i.2), Finset.card_univ, Fintype.card_fin]

theorem multiplicity_reduced {G : Type u} [Group G] (S : Series G) (hS : S.IsSubnormal)
    (Q : Type u) [Group Q] [Nontrivial Q] : multiplicity S Q = multiplicity (reduced S) Q := by
  obtain ⟨e, he⟩ := exists_reduced_pos S
  have key : ∀ i : Fin S.length,
      FactorHas (fun R _ => Nonempty (R ≃* Q)) (S.term i.castSucc) (S.term i.succ) →
      tm S (i + 1) ≠ tm S i := by
    intro i ⟨_, ⟨f⟩⟩ h
    have : Subsingleton (Factor (S.term i.castSucc) (S.term i.succ)) := by
      rw [subsingleton_factor_iff, term_castSucc, term_succ]
      exact h.ge
    exact not_subsingleton Q f.symm.toEquiv.subsingleton
  have hP : ∀ (A B : Type u) [Group A] [Group B], Nonempty (A ≃* B) → Nonempty (A ≃* Q) →
      Nonempty (B ≃* Q) := fun A B _ _ ⟨a⟩ ⟨b⟩ => ⟨a.symm.trans b⟩
  have match' : ∀ k : Fin (reduced S).length,
      FactorHas (fun R _ => Nonempty (R ≃* Q)) ((reduced S).term k.castSucc)
        ((reduced S).term k.succ) ↔
      FactorHas (fun R _ => Nonempty (R ≃* Q)) (S.term (e k).1.castSucc) (S.term (e k).1.succ) := by
    intro k
    rw [term_castSucc, term_succ, term_castSucc, term_succ, (he k).1, (he k).2]
  refine (Nat.card_congr ?_)
  refine
    { toFun := fun i => ⟨e.symm ⟨i.1, key i.1 i.2⟩, (match' _).2 (by
        rw [OrderIso.apply_symm_apply]; exact i.2)⟩
      invFun := fun k => ⟨(e k.1).1, (match' _).1 k.2⟩
      left_inv := fun i => by simp
      right_inv := fun k => by simp }

/-- x.grp.series.jordan-holder.12.solution -/
theorem unrefinable_series {G : Type u} [Group G] (S : Series G) (hS : S.IsSubnormal)
    (hU : ¬ ∃ T : Series G, T.IsSubnormal ∧ T.ProperlyRefines S) :
    (reduced S).IsComposition ∧
    (∀ T : Series G, T.IsComposition → (reduced S).Equivalent T ∧
      (∀ (Q : Type u) [Group Q] [Nontrivial Q], multiplicity S Q = multiplicity T Q) ∧
      T.length ≤ S.length ∧ (S.length = T.length ↔ S.Strict)) ∧
    (∀ S' : Series G, S'.IsSubnormal →
      (¬ ∃ T : Series G, T.IsSubnormal ∧ T.ProperlyRefines S') →
      (S.Equivalent S' ↔ S.length = S'.length)) := by
  have hc := unrefinable_reduced S hS hU
  refine ⟨hc, fun T hT => ?_, fun S' hS' hU' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have cl := by_refinements (reduced S) T hc hT
    have hl := length_reduced_le S
    refine ⟨cl.equivalent, fun Q _ _ => ?_, cl.length_eq ▸ hl.1, ?_⟩
    · rw [multiplicity_reduced S hS Q]; exact cl.multiplicity_eq Q
    · rw [← cl.length_eq]
      exact ⟨fun h => hl.2.1 h.symm, fun h => (hl.2.2 h).symm⟩
  · obtain ⟨σ, _⟩ := h
    simpa using Fintype.card_congr σ
  · exact Arche.Lessons.Astra.SeriesJordanHolder1.Trivial.extend
      (by_refinements _ _ hc (unrefinable_reduced S' hS' hU')).equivalent h

/-! ### x.grp.series.jordan-holder.14 -/

/-- x.grp.series.jordan-holder.14.solution -/
theorem prime_factors_inherited {G : Type u} [Group G] [Finite G] (S : Series G) (hS : S.IsNormal)
    (hp : S.FactorsHave fun Q _ => (Nat.card Q).Prime) :
    (∀ H : Subgroup G, ∃ T : Series H, T.IsNormal ∧ T.FactorsHave fun Q _ => (Nat.card Q).Prime) ∧
    (∀ (K : Subgroup G) [K.Normal], ∃ T : Series (G ⧸ K), T.IsNormal ∧
      T.FactorsHave fun Q _ => (Nat.card Q).Prime) := by
  have hsub : S.IsSubnormal := isSubnormal_of_isNormal hS
  have C := Arche.Lessons.GroupSeries.InducedSeries.induced_by_isomorphism_theorems S hsub
  have hprime : ∀ i < S.length, ((tm S (i + 1)).relIndex (tm S i)).Prime := fun i hi => by
    obtain ⟨_, h⟩ := factorsHave_iff.1 hp i hi
    exact h
  have reduce : ∀ {H : Type u} [Group H] (U : Series H), U.IsNormal →
      (∀ i < U.length, (tm U (i + 1)).relIndex (tm U i) ∣
        (tm S (i + 1)).relIndex (tm S i)) → U.length = S.length →
      ∃ T : Series H, T.IsNormal ∧ T.FactorsHave fun Q _ => (Nat.card Q).Prime := by
    intro H _ U hU hdvd hlen
    refine ⟨reduced U, reduced_isNormal hU, factorsHave_iff.2 fun k hk => ?_⟩
    obtain ⟨e, he⟩ := exists_reduced_pos U
    rw [(he ⟨k, hk⟩).1, (he ⟨k, hk⟩).2]
    set j := (e ⟨k, hk⟩).1 with hj
    have hne := (e ⟨k, hk⟩).2
    have hn : ((tm U (j + 1)).subgroupOf (tm U j)).Normal :=
      normal_of_normal (isNormal_iff.1 hU _)
    refine ⟨hn, ?_⟩
    change ((tm U (j + 1)).relIndex (tm U j)).Prime
    have hpr := hprime j (hlen ▸ j.2)
    rcases (Nat.dvd_prime hpr).1 (hdvd j j.2) with h1 | h1
    · exact absurd (le_antisymm (tm_antitone U (Nat.le_succ _)) (Subgroup.relIndex_eq_one.1 h1)) hne
    · rw [h1]; exact hpr
  constructor
  · intro H
    refine reduce (restrict S H) ((C.normal_series hS).1 H) (fun i hi => ?_) rfl
    have hi' : i < S.length := hi
    obtain ⟨_, _, _, _, _, ⟨f⟩⟩ := C.subgroup_factor H i hi'
    have := Subgroup.card_subgroup_dvd_card (Arche.Lessons.GroupSeries.InducedSeries.subFactor
      (tm S i) (tm S (i + 1)) (tm S i ⊓ H ⊔ tm S (i + 1)))
    rw [← Nat.card_congr f.toEquiv] at this
    exact this
  · intro K _
    refine reduce _ ((C.normal_series hS).2 K) (fun i hi => ?_) rfl
    have hi' : i < S.length := hi
    obtain ⟨h1, h2, _, _, _, _, ⟨f⟩⟩ := C.quotient_factor K i hi'
    rw [relIndex_eq_of_iso h1, relIndex_eq_of_iso h2]
    change Nat.card _ ∣ Nat.card _
    rw [Nat.card_congr f.toEquiv]
    exact Subgroup.card_quotient_dvd_card _

/-! ### x.grp.series.jordan-holder.15 -/

/-- x.grp.series.jordan-holder.15.solution -/
theorem coprime_normal {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hco : Nat.Coprime (Nat.card N) N.index) :
    (∀ K : Subgroup G, Nat.card K = Nat.card N → K = N) ∧
    (∀ (S : Series G) (T : Series N) (Q : Series (G ⧸ N)),
      S.IsComposition → T.IsComposition → Q.IsComposition →
      ∀ (X : Type u) [Group X] [IsSimpleGroup X],
        (Nat.card X ∣ Nat.card N → multiplicity S X = multiplicity T X) ∧
        (¬ Nat.card X ∣ Nat.card N → multiplicity S X = multiplicity Q X)) := by
  constructor
  · intro K hK
    have h1 : Nat.card (K.map (QuotientGroup.mk' N)) = 1 := by
      refine Nat.eq_one_of_dvd_coprimes hco ?_ (Subgroup.card_subgroup_dvd_card _)
      exact hK ▸ Subgroup.card_map_dvd _ _
    have h2 : K ≤ N := by
      have := (Subgroup.map_eq_bot_iff K).1 (Subgroup.card_eq_one.1 h1)
      rwa [QuotientGroup.ker_mk'] at this
    exact Subgroup.eq_of_le_of_card_ge h2 hK.ge
  · intro S T Q hS hT hQ X _ _
    have m := (((Arche.Lessons.Astra.SeriesJordanHolder1.Length.byCutting S hS).1 N).2
      T Q hT hQ).2 X
    have dvd : ∀ {H : Type u} [Group H] (U : Series H), multiplicity U X ≠ 0 →
        Nat.card X ∣ Nat.card H := by
      intro H _ U h
      obtain ⟨⟨i, _, ⟨f⟩⟩⟩ := (Nat.card_ne_zero.1 h).1
      rw [← Nat.card_congr f.toEquiv]
      exact (Subgroup.card_quotient_dvd_card _).trans (Subgroup.card_subgroup_dvd_card _)
    constructor
    · intro hX
      have : multiplicity Q X = 0 := by
        by_contra h
        have h1 := Nat.eq_one_of_dvd_coprimes hco hX (N.index_eq_card ▸ dvd Q h)
        have : Finite X := Nat.finite_of_card_ne_zero (by omega)
        have := Finite.one_lt_card (α := X)
        omega
      omega
    · intro hX
      have : multiplicity T X = 0 := by
        by_contra h
        exact hX (dvd T h)
      omega

/-! ### x.grp.series.jordan-holder.16 -/

instance normal_meet {G : Type u} [Group G] {ι : Type*} (M : ι → Subgroup G) [∀ i, (M i).Normal] :
    (⨅ i, M i).Normal := Subgroup.normal_iInf_normal inferInstance

/-- x.grp.series.jordan-holder.16.solution, the statement -/
theorem quotient_by_meet {G : Type u} [Group G] {k : ℕ} (M : Fin k → Subgroup G)
    [∀ i, (M i).Normal] (hinj : Function.Injective M) (hmax : ∀ i, MaximalNormal (M i)) :
    ∃ J : Finset (Fin k), Nonempty (G ⧸ (⨅ i, M i) ≃* ∀ j : J, G ⧸ M j) := by
  classical
  let φ : (J : Finset (Fin k)) → G →* (∀ j : J, G ⧸ M j) := fun J =>
    MonoidHom.pi fun j : J => QuotientGroup.mk' (M j)
  have h0 : Function.Surjective (φ ∅) := fun x => ⟨1, funext fun j => absurd j.2 (Finset.notMem_empty _)⟩
  obtain ⟨J, hJ, hmaxJ⟩ := Finset.exists_max_image
    (Finset.univ.filter fun J => Function.Surjective (φ J)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  have hs : Function.Surjective (φ J) := (Finset.mem_filter.1 hJ).2
  have hker : ∀ g, g ∈ (φ J).ker ↔ ∀ j ∈ J, g ∈ M j := fun g => by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h j hj
      exact (QuotientGroup.eq_one_iff _).1 (congrFun h ⟨j, hj⟩)
    · intro h
      exact funext fun j => (QuotientGroup.eq_one_iff _).2 (h j j.2)
  have claim : ∀ i, (φ J).ker ≤ M i := by
    intro i
    by_cases hi : i ∈ J
    · exact fun g hg => (hker g).1 hg i hi
    by_contra hD
    have htop : (φ J).ker ⊔ M i = ⊤ := by
      rcases (hmax i).2.2 ((φ J).ker ⊔ M i) inferInstance le_sup_right with h | h
      · exact absurd (h ▸ le_sup_left) hD
      · exact h
    have hs' : Function.Surjective (φ (insert i J)) := by
      intro x
      obtain ⟨g, hg⟩ := hs fun j => x ⟨j, Finset.mem_insert_of_mem j.2⟩
      obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (M i) (x ⟨i, Finset.mem_insert_self _ _⟩)
      have : g⁻¹ * y ∈ (φ J).ker ⊔ M i := htop ▸ Subgroup.mem_top _
      obtain ⟨d, hd, m, hm, e⟩ := Subgroup.mem_sup_of_normal_left.1 this
      refine ⟨g * d, funext fun ⟨j, hj⟩ => ?_⟩
      rcases Finset.mem_insert.1 hj with h | hj'
      · subst j
        change QuotientGroup.mk' (M i) (g * d) = x ⟨i, hj⟩
        rw [← hy]
        refine QuotientGroup.eq.2 ?_
        have : (g * d)⁻¹ * y = m := by
          rw [mul_inv_rev, mul_assoc, ← e, inv_mul_cancel_left]
        rw [this]; exact hm
      · change QuotientGroup.mk' (M j) (g * d) = x ⟨j, hj⟩
        have h1 : QuotientGroup.mk' (M j) d = 1 :=
          (QuotientGroup.eq_one_iff _).2 ((hker d).1 hd j hj')
        rw [map_mul, h1, mul_one]
        exact congrFun hg ⟨j, hj'⟩
    have := hmaxJ (insert i J) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega
  have hD : (⨅ i, M i) = (φ J).ker := by
    refine le_antisymm (fun g hg => (hker g).2 fun j _ => ?_) (le_iInf claim)
    exact Subgroup.mem_iInf.1 hg j
  exact ⟨J, ⟨(QuotientGroup.quotientMulEquivOfEq hD).trans
    (QuotientGroup.quotientKerEquivOfSurjective (φ J) hs)⟩⟩

/-- Two distinct maximal normal subgroups: the quotient by the meet is the product. -/
theorem quotient_by_two {G : Type u} [Group G] (A B : Subgroup G) [A.Normal] [B.Normal]
    (hA : MaximalNormal A) (hB : MaximalNormal B) (h : A ≠ B) :
    Nonempty (G ⧸ (A ⊓ B) ≃* (G ⧸ A) × (G ⧸ B)) := by
  let φ : G →* (G ⧸ A) × (G ⧸ B) := (QuotientGroup.mk' A).prod (QuotientGroup.mk' B)
  have hk : A ⊓ B = φ.ker := by
    rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
  have htop : A ⊔ B = ⊤ := by
    rcases hA.2.2 (A ⊔ B) inferInstance le_sup_left with e | e
    · have hBA : B ≤ A := e ▸ le_sup_right
      rcases hB.2.2 A hA.1 hBA with e' | e'
      · exact absurd e' h
      · exact absurd e' hA.2.1
    · exact e
  have hs : Function.Surjective φ := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective A x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective B y
    have : a⁻¹ * b ∈ A ⊔ B := htop ▸ Subgroup.mem_top _
    obtain ⟨p, hp, q, hq, e⟩ := Subgroup.mem_sup_of_normal_left.1 this
    refine ⟨a * p, Prod.ext ?_ ?_⟩
    · exact QuotientGroup.eq.2 (by simpa using A.inv_mem hp)
    · refine QuotientGroup.eq.2 ?_
      have : (a * p)⁻¹ * b = q := by rw [mul_inv_rev, mul_assoc, ← e, inv_mul_cancel_left]
      change (a * p)⁻¹ * b ∈ B
      rw [this]; exact hq
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hs)⟩

theorem maximal_of_index_two {G : Type u} [Group G] (A : Subgroup G) (h : A.index = 2) :
    A.Normal ∧ MaximalNormal A := by
  have hn := Subgroup.normal_of_index_eq_two h
  refine ⟨hn, hn, fun e => by simp [e] at h, fun X _ hX => ?_⟩
  have := Subgroup.relIndex_mul_index hX
  rw [h] at this
  rcases (Nat.dvd_prime Nat.prime_two).1 (Dvd.intro_left _ this) with e | e
  · exact Or.inr (Subgroup.index_eq_one.1 e)
  · rw [e] at this
    exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.1 (by omega)) hX)

abbrev V := Multiplicative (ZMod 2 × ZMod 2)

def kg : Fin 3 → V := ![.ofAdd (1, 0), .ofAdd (0, 1), .ofAdd (1, 1)]

/-- The first example: in `V₄` one cannot take all three. -/
theorem example_klein :
    ∃ M : Fin 3 → Subgroup V, Function.Injective M ∧ (∀ i, (M i).Normal ∧ MaximalNormal (M i)) ∧
      (⨅ i, M i) = ⊥ ∧ Nat.card (V ⧸ (⨅ i, M i)) = 4 ∧
      (∀ [∀ i, (M i).Normal], Nat.card (∀ i, V ⧸ M i) = 8 ∧
        ¬ Nonempty (V ⧸ (⨅ i, M i) ≃* ∀ i, V ⧸ M i)) := by
  let M : Fin 3 → Subgroup V := fun i => Subgroup.zpowers (kg i)
  have kg1 : ∀ i, kg i ≠ 1 := by decide
  have kg2 : ∀ i j, kg i = kg j → i = j := by decide
  have hV : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have ksq : ∀ i, kg i ^ 2 = 1 := by decide
  have ho : ∀ i, orderOf (kg i) = 2 := fun i => orderOf_eq_prime (ksq i) (kg1 i)
  have hc : ∀ i, Nat.card (M i) = 2 := fun i => (Nat.card_zpowers _).trans (ho i)
  have hi : ∀ i, (M i).index = 2 := fun i => by
    have := (M i).card_mul_index
    rw [hc, hV] at this
    omega
  have hmem : ∀ i x, x ∈ M i ↔ x = 1 ∨ x = kg i := by
    intro i x
    constructor
    · intro h
      obtain ⟨n, hn, rfl⟩ := (isOfFinOrder_of_finite (kg i)).mem_powers_iff_mem_range_orderOf.1
        (mem_powers_iff_mem_zpowers.2 h) |> Finset.mem_image.1
      rw [Finset.mem_range, ho] at hn
      interval_cases n
      · exact Or.inl (pow_zero _)
      · exact Or.inr (pow_one _)
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have hinj : Function.Injective M := by
    intro i j h
    have : kg i ∈ M j := h ▸ Subgroup.mem_zpowers _
    rcases (hmem j _).1 this with e | e
    · exact absurd e (kg1 i)
    · exact kg2 i j e
  have hbot : (⨅ i, M i) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    rcases (hmem 0 x).1 (Subgroup.mem_iInf.1 hx 0) with e | e
    · exact e
    rcases (hmem 1 x).1 (Subgroup.mem_iInf.1 hx 1) with e' | e'
    · exact e'
    exact absurd (kg2 0 1 (e.symm.trans e')) (by decide)
  have h4 : Nat.card (V ⧸ (⨅ i, M i)) = 4 := by
    rw [← Subgroup.index_eq_card, hbot, Subgroup.index_bot, hV]
  refine ⟨M, hinj, fun i => maximal_of_index_two _ (hi i), hbot, h4, ?_⟩
  intro _
  have h8 : Nat.card (∀ i, V ⧸ M i) = 8 := by
    have : ∀ i, Nat.card (V ⧸ M i) = 2 := fun i => (M i).index_eq_card ▸ hi i
    rw [Nat.card_pi, Finset.prod_congr rfl (fun i _ => this i)]
    rfl
  refine ⟨h8, fun ⟨e⟩ => ?_⟩
  have := Nat.card_congr e.toEquiv
  omega

abbrev P := Equiv.Perm (Fin 3)

/-- The second example, in `S₃ × S₃`. -/
theorem example_s3 :
    let a : P × P →* ℤˣ := Equiv.Perm.sign.comp (MonoidHom.fst P P)
    let b : P × P →* ℤˣ := Equiv.Perm.sign.comp (MonoidHom.snd P P)
    let M : Fin 3 → Subgroup (P × P) := ![a.ker, b.ker, (a * b).ker]
    Function.Injective M ∧ (∀ i, (M i).index = 2 ∧ (M i).Normal ∧ MaximalNormal (M i)) ∧
      (⨅ i, M i) = (alternatingGroup (Fin 3)).prod (alternatingGroup (Fin 3)) ∧
      (⨅ i, M i).index = 4 := by
  intro a b M
  let t : P := Equiv.swap 0 1
  have ht : Equiv.Perm.sign t = -1 := by decide
  have h1 : ∀ f : P × P →* ℤˣ, (∃ x, f x = -1) → f.ker.index = 2 := by
    intro f ⟨x, hx⟩
    have hs : Function.Surjective f := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one f⟩
      · exact ⟨x, hx⟩
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top,
      Nat.card_eq_fintype_card]
    rfl
  have hidx : ∀ i, (M i).index = 2 := by
    intro i
    fin_cases i
    · exact h1 a ⟨(t, 1), ht⟩
    · exact h1 b ⟨(1, t), ht⟩
    · exact h1 (a * b) ⟨(t, 1), by simp [a, b, ht]⟩
  have hinj : Function.Injective M := by
    have h01 : a.ker ≠ b.ker := fun e => by
      have : ((t, 1) : P × P) ∈ b.ker := by simp [b]
      rw [← e] at this
      simp [a, ht] at this
    have h02 : a.ker ≠ (a * b).ker := fun e => by
      have : ((1, t) : P × P) ∈ a.ker := by simp [a]
      rw [e] at this
      simp [a, b, ht] at this
    have h12 : b.ker ≠ (a * b).ker := fun e => by
      have : ((t, 1) : P × P) ∈ b.ker := by simp [b]
      rw [e] at this
      simp [a, b, ht] at this
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h h01
      | exact absurd h h02
      | exact absurd h h12
      | exact absurd h.symm h01
      | exact absurd h.symm h02
      | exact absurd h.symm h12
  have hmeet : (⨅ i, M i) = (alternatingGroup (Fin 3)).prod (alternatingGroup (Fin 3)) := by
    ext x
    rw [Subgroup.mem_iInf, Subgroup.mem_prod, Equiv.Perm.mem_alternatingGroup,
      Equiv.Perm.mem_alternatingGroup]
    constructor
    · intro h
      exact ⟨h 0, h 1⟩
    · rintro ⟨u, v⟩ i
      fin_cases i
      · exact u
      · exact v
      · change a x * b x = 1
        simp [a, b, u, v]
  refine ⟨hinj, fun i => ⟨hidx i, maximal_of_index_two _ (hidx i)⟩, hmeet, ?_⟩
  rw [hmeet]
  have hA : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  rw [Subgroup.index_prod, hA]

/-- x.grp.series.jordan-holder.16.solution -/
theorem meet_of_maximal_normal :
    (∀ (G : Type u) [Group G] (k : ℕ) (M : Fin k → Subgroup G) [∀ i, (M i).Normal],
      Function.Injective M → (∀ i, MaximalNormal (M i)) →
      ∃ J : Finset (Fin k), Nonempty (G ⧸ (⨅ i, M i) ≃* ∀ j : J, G ⧸ M j)) ∧
    (∀ (G : Type u) [Group G] (A B : Subgroup G) [A.Normal] [B.Normal],
      MaximalNormal A → MaximalNormal B → A ≠ B →
      Nonempty (G ⧸ (A ⊓ B) ≃* (G ⧸ A) × (G ⧸ B))) ∧
    (∃ M : Fin 3 → Subgroup V, Function.Injective M ∧ (∀ i, (M i).Normal ∧ MaximalNormal (M i)) ∧
      (⨅ i, M i) = ⊥ ∧ Nat.card (V ⧸ (⨅ i, M i)) = 4 ∧
      (∀ [∀ i, (M i).Normal], Nat.card (∀ i, V ⧸ M i) = 8 ∧
        ¬ Nonempty (V ⧸ (⨅ i, M i) ≃* ∀ i, V ⧸ M i))) ∧
    (let a : P × P →* ℤˣ := Equiv.Perm.sign.comp (MonoidHom.fst P P)
     let b : P × P →* ℤˣ := Equiv.Perm.sign.comp (MonoidHom.snd P P)
     let M : Fin 3 → Subgroup (P × P) := ![a.ker, b.ker, (a * b).ker]
     Function.Injective M ∧ (∀ i, (M i).index = 2 ∧ (M i).Normal ∧ MaximalNormal (M i)) ∧
      (⨅ i, M i) = (alternatingGroup (Fin 3)).prod (alternatingGroup (Fin 3)) ∧
      (⨅ i, M i).index = 4) :=
  ⟨fun _ _ _ M _ h h' => quotient_by_meet M h h', fun _ _ A B _ _ hA hB h =>
    quotient_by_two A B hA hB h, example_klein, example_s3⟩

/-! ### x.grp.series.jordan-holder.13 -/

theorem trivial_of_iso_prod (G H : Type u) [Group G] [Group H]
    (hG : ∃ S : Series G, S.IsComposition) (he : Nonempty (G ≃* G × H)) : Subsingleton H := by
  obtain ⟨A, hA⟩ := hG
  obtain ⟨e⟩ := he
  have F := Arche.Lessons.Astra.SeriesJordanHolder1.Products.byStacking G H
  have hP : (transport A e).IsComposition := transport_factorsHave isSimpleGroup_invariant hA e
  obtain ⟨_, B, hB⟩ := F.1.1.1 ⟨_, hP⟩
  have h := (F.1.2 _ A B hP hA hB).1
  have hl : (transport A e).length = A.length := rfl
  exact subsingleton_of_length (S := B) (by omega)

/-- x.grp.series.jordan-holder.13.solution -/
theorem product_with_itself :
    (∀ (G H : Type u) [Group G] [Group H], (∃ S : Series G, S.IsComposition) →
      Nonempty (G ≃* G × H) → Subsingleton H) ∧
    (∃ (W : Type) (_ : CommGroup W), Nontrivial W ∧ Infinite W ∧
      Nonempty (W ≃* W × Multiplicative (ZMod 2)) ∧ ¬ ∃ S : Series W, S.IsComposition) := by
  refine ⟨fun G H _ _ => trivial_of_iso_prod G H, ?_⟩
  let f : (ℕ →₀ ZMod 2) ≃+ (ℕ →₀ ZMod 2) × ZMod 2 :=
    { toFun := fun x => (x.comapDomain Nat.succ Nat.succ_injective.injOn, x 0)
      invFun := fun p => Finsupp.single 0 p.2 + p.1.mapDomain Nat.succ
      left_inv := fun x => by
        ext n
        rcases n with _ | n
        · simp [Finsupp.mapDomain_of_notMem_range]
        · simp [Finsupp.mapDomain_apply_of_injective Nat.succ_injective, ← Nat.succ_eq_add_one]
      right_inv := fun p => by
        refine Prod.ext (Finsupp.ext fun n => ?_) ?_
        · simp [Finsupp.mapDomain_apply_of_injective Nat.succ_injective]
        · simp [Finsupp.mapDomain_of_notMem_range]
      map_add' := fun x y => by
        refine Prod.ext (Finsupp.ext fun n => ?_) ?_ <;> simp }
  have e : Multiplicative (ℕ →₀ ZMod 2) ≃* Multiplicative (ℕ →₀ ZMod 2) × Multiplicative (ZMod 2) :=
    (AddEquiv.toMultiplicative f).trans (MulEquiv.prodMultiplicative _ _)
  have hnt : Nontrivial (ℕ →₀ ZMod 2) := inferInstance
  have hinf : Infinite (ℕ →₀ ZMod 2) :=
    Infinite.of_injective (fun n => Finsupp.single n 1)
      (fun a b h => Finsupp.single_left_injective (one_ne_zero) h)
  refine ⟨Multiplicative (ℕ →₀ ZMod 2), inferInstance, inferInstanceAs (Nontrivial (ℕ →₀ ZMod 2)),
    inferInstanceAs (Infinite (ℕ →₀ ZMod 2)), ⟨e⟩, fun h => ?_⟩
  have := trivial_of_iso_prod _ _ h ⟨e⟩
  exact not_subsingleton (Multiplicative (ZMod 2)) this

/-! ### x.grp.series.jordan-holder.11 -/

/-- In a commutative group of order `p * q` the composition series are `G > M > 1`, with `M` of
order `p` or `q`. -/
theorem series_pq {G : Type} [CommGroup G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : Nat.card G = p * q) :
    (∃ e : {S : Series G // S.IsComposition} ≃
        {M : Subgroup G // Nat.card M = p ∨ Nat.card M = q},
      ∀ S, tm S.1 1 = (e S).1) ∧
    (∀ S : Series G, S.IsComposition → S.length = 2) := by
  have prime_factor : ∀ {H K : Subgroup G}, FactorHas (fun Q _ => IsSimpleGroup Q) H K →
      (K.relIndex H).Prime := by
    rintro H K ⟨_, hs⟩
    exact Group.is_simple_iff_prime_card.1 hs
  have of_prime : ∀ {H K : Subgroup G}, (K.relIndex H).Prime →
      FactorHas (fun Q _ => IsSimpleGroup Q) H K := by
    intro H K hk
    exact ⟨inferInstance, Group.is_simple_iff_prime_card.2 hk⟩
  have hlen : ∀ S : Series G, S.IsComposition → S.length = 2 := by
    intro S hS
    have hc := card_eq_prod S (isSubnormal_of_factorsHave hS)
    have hpr : ∀ i : Fin S.length, ((S.term i.succ).relIndex (S.term i.castSucc)).Prime :=
      fun i => prime_factor (hS i)
    have hl := congrArg ArithmeticFunction.cardFactors (h.symm.trans hc)
    rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp,
      ArithmeticFunction.cardFactors_apply_prime hq] at hl
    have : ∀ s : Finset (Fin S.length), ArithmeticFunction.cardFactors
        (∏ i ∈ s, (S.term i.succ).relIndex (S.term i.castSucc)) = s.card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul (hpr a).ne_zero
          (Finset.prod_ne_zero_iff.2 fun i _ => (hpr i).ne_zero),
          ArithmeticFunction.cardFactors_apply_prime (hpr a), ih, Finset.card_insert_of_notMem ha,
          add_comm]
    rw [this, Finset.card_univ, Fintype.card_fin] at hl
    omega
  have hM : ∀ S : Series G, S.IsComposition →
      Nat.card (tm S 1) = p ∨ Nat.card (tm S 1) = q := by
    intro S hS
    have h2 := hlen S hS
    have h1 := prime_factor (factorsHave_iff.1 hS 1 (by omega))
    rw [show (1 : ℕ) + 1 = S.length by omega, tm_length, Subgroup.relIndex_bot_left] at h1
    have := (tm S 1).card_subgroup_dvd_card
    rw [h] at this
    rcases (Nat.Prime.dvd_mul h1).1 this with d | d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq h1 hp).1 d)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq h1 hq).1 d)
  refine ⟨?_, hlen⟩
  have inj : Function.Injective (fun S : {S : Series G // S.IsComposition} =>
      (⟨tm S.1 1, hM S.1 S.2⟩ : {M : Subgroup G // Nat.card M = p ∨ Nat.card M = q})) := by
    intro ⟨S, hS⟩ ⟨T, hT⟩ e
    have e : tm S 1 = tm T 1 := Subtype.ext_iff.1 e
    refine Subtype.ext (series_ext (by rw [hlen S hS, hlen T hT]) fun i hi => ?_)
    have h2 := hlen S hS
    have h3 := hlen T hT
    rcases i with _ | _ | i
    · rw [tm_zero, tm_zero]
    · exact e
    · rw [tm_of_le S (by omega), tm_of_le T (by omega)]
  have surj : Function.Surjective (fun S : {S : Series G // S.IsComposition} =>
      (⟨tm S.1 1, hM S.1 S.2⟩ : {M : Subgroup G // Nat.card M = p ∨ Nat.card M = q})) := by
    rintro ⟨M, hMc⟩
    have hMp : (Nat.card M).Prime := by
      rcases hMc with e | e <;> rw [e] <;> assumption
    have hidx : M.index.Prime := by
      have := M.card_mul_index
      rw [h] at this
      rcases hMc with e | e <;> rw [e] at this
      · rw [Nat.eq_of_mul_eq_mul_left hp.pos this]; exact hq
      · rw [mul_comm p q] at this
        rw [Nat.eq_of_mul_eq_mul_left hq.pos this]; exact hp
    have hT : (oneStep M).IsComposition := factorsHave_iff.2 fun i hi => by
      have hi : i < 1 := hi
      interval_cases i
      rw [tm_zero, tm_oneStep_one]
      refine ⟨inferInstance, Group.is_simple_iff_prime_card.2 ?_⟩
      change ((⊥ : Subgroup M).relIndex ⊤).Prime
      rw [Subgroup.relIndex_top_right, Subgroup.index_bot]
      exact hMp
    have hA : (addTop (oneStep M)).IsComposition :=
      addTop_isComposition (of_prime (by rwa [Subgroup.relIndex_top_right])) hT
    exact ⟨⟨_, hA⟩, Subtype.ext (tm_addTop_one (oneStep M))⟩
  exact ⟨Equiv.ofBijective _ ⟨inj, surj⟩, fun _ => rfl⟩

/-- Composition series of two groups of order `p * p`, `p` prime, are equivalent. -/
theorem equivalent_of_order_sq {G H : Type} [CommGroup G] [Finite G] [CommGroup H] [Finite H]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p * p) (hH : Nat.card H = p * p)
    (S : Series G) (T : Series H) (hS : S.IsComposition) (hT : T.IsComposition) :
    S.Equivalent T := by
  have key : ∀ (K : Type) [CommGroup K] [Finite K], Nat.card K = p * p → ∀ U : Series K,
      U.IsComposition → ∀ i : Fin U.length,
      (U.term i.succ).relIndex (U.term i.castSucc) = p := by
    intro K _ _ hK U hU i
    have hpr : ((U.term i.succ).relIndex (U.term i.castSucc)).Prime := by
      obtain ⟨_, hs⟩ := hU i
      exact Group.is_simple_iff_prime_card.1 hs
    have : (U.term i.succ).relIndex (U.term i.castSucc) ∣ p * p := by
      rw [← hK, card_eq_prod U (isSubnormal_of_factorsHave hU)]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact (Nat.prime_dvd_prime_iff_eq hpr hp).1 (or_self_iff.1 ((Nat.Prime.dvd_mul hpr).1 this))
  have hl : S.length = T.length := by
    rw [(series_pq hp hp hG).2 S hS, (series_pq hp hp hH).2 T hT]
  refine ⟨finCongr hl, fun i => ?_⟩
  have hn := isSubnormal_of_factorsHave hS i
  have hm := isSubnormal_of_factorsHave hT (finCongr hl i)
  refine ⟨hn, hm, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨mulEquivOfPrimeCardEq (p := p) (key G hG S hS i) (key H hH T hT _)⟩

theorem card_order_two_cyclic (n : ℕ) [NeZero n] {d : ℕ} (hd : d ∣ n) :
    Nat.card {M : Subgroup (Multiplicative (ZMod n)) // Nat.card M = d} = 1 := by
  have hG : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hex := Arche.Lessons.GroupSeries.CyclicCompositionSeries.card_ofOrder
    (G := Multiplicative (ZMod n)) (d := d) (by rwa [hG])
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨_, hex⟩⟩⟩
  rw [Arche.Lessons.GroupSeries.CyclicCompositionSeries.eq_ofOrder a.2,
    Arche.Lessons.GroupSeries.CyclicCompositionSeries.eq_ofOrder b.2]

theorem card_klein_subgroups : Nat.card {M : Subgroup V // Nat.card M = 2 ∨ Nat.card M = 2} = 3 := by
  obtain ⟨M, hinj, hM, _⟩ := example_klein
  have hV : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have hc : ∀ N : Subgroup V, Nat.card N = 2 → ∃ x : V, x ≠ 1 ∧ N = Subgroup.zpowers x := by
    intro N hN
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 (show N ≠ ⊥ from fun e => by
      rw [e, Subgroup.card_bot] at hN; omega)
    have hx1 : (x : V) ≠ 1 := fun e => hx (Subtype.ext e)
    refine ⟨x, hx1, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 x.2) ?_).symm⟩
    rw [hN, Nat.card_zpowers, orderOf_eq_prime (p := 2) (by revert hx1; generalize (x : V) = y; revert y; decide) hx1]
  have ho : ∀ x : V, x ≠ 1 → Nat.card (Subgroup.zpowers x) = 2 := fun x hx => by
    rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by clear hx; revert x; decide) hx]
  have hmem : ∀ x y : V, x ≠ 1 → y ≠ 1 → Subgroup.zpowers x = Subgroup.zpowers y → x = y := by
    intro x y hx hy e
    have : x ∈ Subgroup.zpowers y := e ▸ Subgroup.mem_zpowers x
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 this
    have h2 : y ^ 2 = 1 := by clear hx hy this e; revert y; decide
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact absurd (by rw [zpow_mul]; norm_cast; rw [h2, one_zpow]) hx
    · rw [zpow_add, zpow_mul, zpow_one]; norm_cast; rw [h2, one_zpow, one_mul]
  have e : {x : V // x ≠ 1} ≃ {M : Subgroup V // Nat.card M = 2 ∨ Nat.card M = 2} := by
    refine Equiv.ofBijective (fun x => ⟨Subgroup.zpowers x.1, Or.inl (ho _ x.2)⟩) ⟨?_, ?_⟩
    · intro a b h
      exact Subtype.ext (hmem _ _ a.2 b.2 (Subtype.ext_iff.1 h))
    · rintro ⟨N, hN⟩
      obtain ⟨x, hx, rfl⟩ := hc N (hN.elim id id)
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- x.grp.series.jordan-holder.11.solution -/
theorem true_or_false :
    -- (a) is true
    (∀ (G H : Type u) [Group G] [Group H] [Finite G] [Finite H] (S : Series G) (T : Series H),
      S.IsComposition → T.IsComposition → S.Equivalent T → Nat.card G = Nat.card H) ∧
    -- (b) is false: `C₄` and `V₄`
    (∃ (S : Series (Multiplicative (ZMod 4))) (T : Series V), S.IsComposition ∧ T.IsComposition ∧
      S.Equivalent T ∧
      Nat.card {S : Series (Multiplicative (ZMod 4)) // S.IsComposition} = 1 ∧
      Nat.card {T : Series V // T.IsComposition} = 3) ∧
    -- (c) is true
    (∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (S : Series G) (T : Series N),
      S.IsComposition → T.IsComposition →
      T.length ≤ S.length ∧ (T.length = S.length ↔ N = ⊤)) ∧
    -- (d) is false: `C₆`
    ((∀ S : Series (Multiplicative (ZMod 6)), S.IsComposition → ∀ i j : Fin S.length, i ≠ j →
        ¬ FactorIso (S.term i.castSucc) (S.term i.succ) (S.term j.castSucc) (S.term j.succ)) ∧
      Nat.card {S : Series (Multiplicative (ZMod 6)) // S.IsComposition} = 2) := by
  have c4 : Nat.card (Multiplicative (ZMod 4)) = 2 * 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have c6 : Nat.card (Multiplicative (ZMod 6)) = 2 * 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have cV : Nat.card V = 2 * 2 := by rw [Nat.card_eq_fintype_card]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G H _ _ _ _ S T hS hT ⟨σ, h⟩
    rw [card_eq_prod S (isSubnormal_of_factorsHave hS),
      card_eq_prod T (isSubnormal_of_factorsHave hT)]
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    obtain ⟨_, _, ⟨e⟩⟩ := h i
    exact Nat.card_congr e.toEquiv
  · obtain ⟨S, hS⟩ := exists_composition_by_descent (Multiplicative (ZMod 4))
    obtain ⟨T, hT⟩ := exists_composition_by_descent V
    refine ⟨S, T, hS, hT, equivalent_of_order_sq Nat.prime_two c4 cV S T hS hT, ?_, ?_⟩
    · obtain ⟨e, _⟩ := (series_pq Nat.prime_two Nat.prime_two c4).1
      rw [Nat.card_congr e, Nat.card_congr (Equiv.subtypeEquivRight
        (q := fun M : Subgroup (Multiplicative (ZMod 4)) => Nat.card M = 2) fun M => or_self_iff)]
      exact card_order_two_cyclic 4 (by norm_num)
    · obtain ⟨e, _⟩ := (series_pq Nat.prime_two Nat.prime_two cV).1
      rw [Nat.card_congr e]
      exact card_klein_subgroups
  · intro G _ _ N _ S T hS hT
    obtain ⟨Q, hQ⟩ := exists_composition_by_descent (G ⧸ N)
    have h := (((Arche.Lessons.Astra.SeriesJordanHolder1.Length.byCutting S hS).1 N).2
      T Q hT hQ).1
    refine ⟨by omega, fun e => ?_, fun e => ?_⟩
    · have : Subsingleton (G ⧸ N) := subsingleton_of_length (S := Q) (by omega)
      exact (Subgroup.eq_top_iff' N).2 fun x =>
        (QuotientGroup.eq_one_iff x).1 (Subsingleton.elim _ _)
    · have := QuotientGroup.subsingleton_quotient_top (G := G)
      have : Subsingleton (G ⧸ N) := (QuotientGroup.quotientMulEquivOfEq e).toEquiv.subsingleton
      have := length_eq_zero hQ
      omega
  · intro S hS i j hij hiso
    have h2 := (series_pq Nat.prime_two Nat.prime_three c6).2 S hS
    have hc := card_eq_prod S (isSubnormal_of_factorsHave hS)
    rw [c6] at hc
    have h := relIndex_eq_of_iso hiso
    have key : ∀ a b : Fin S.length, a ≠ b →
        (S.term a.succ).relIndex (S.term a.castSucc) *
          (S.term b.succ).relIndex (S.term b.castSucc) = 6 := by
      intro a b hab
      have hu : (Finset.univ : Finset (Fin S.length)) = {a, b} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
        rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin, h2]
      rw [hu, Finset.prod_pair hab] at hc
      omega
    have h6 := key i j hij
    rw [h] at h6
    have : ∀ n : ℕ, n * n ≠ 6 := by
      intro n hn
      have : n ≤ 6 := by nlinarith
      interval_cases n <;> omega
    exact this _ h6
  · obtain ⟨e, _⟩ := (series_pq Nat.prime_two Nat.prime_three c6).1
    rw [Nat.card_congr e]
    have a := card_order_two_cyclic 6 (d := 2) (by norm_num)
    have b := card_order_two_cyclic 6 (d := 3) (by norm_num)
    obtain ⟨_, ⟨A⟩⟩ := Nat.card_eq_one_iff_unique.1 a
    obtain ⟨_, ⟨B⟩⟩ := Nat.card_eq_one_iff_unique.1 b
    classical
    rw [Nat.card_congr (subtypeOrEquiv _ _ (by
      rw [Pi.disjoint_iff]
      intro M
      exact disjoint_iff.2 (eq_bot_iff.2 fun ⟨h2, h3⟩ => by omega))), Nat.card_sum, a, b]

/-! ### x.grp.series.jordan-holder.17 -/

/-- The orders of the factors of a series, from the top. -/
noncomputable def orders {G : Type u} [Group G] (S : Series G) : List ℕ :=
  (List.range S.length).map fun i => (tm S (i + 1)).relIndex (tm S i)

/-- `G` has the composition factors `C_p`, `p` running through `ps`. -/
def HasFactors (G : Type) [Group G] (ps : List ℕ) : Prop :=
  ∃ S : Series G, S.IsComposition ∧ (orders S).Perm ps

theorem prod_orders {G : Type u} [Group G] [Finite G] (S : Series G) (hS : S.IsSubnormal) :
    (orders S).prod = Nat.card G := by
  rw [card_eq_prod S hS]
  simp only [term_succ, term_castSucc]
  rw [Fin.prod_univ_eq_prod_range (fun i => (tm S (i + 1)).relIndex (tm S i))]
  rfl

theorem card_of_factors {G : Type} [Group G] {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime)
    (h : HasFactors G ps) : Finite G ∧ Nat.card G = ps.prod := by
  obtain ⟨S, hS, hperm⟩ := h
  have hsub := isSubnormal_of_factorsHave hS
  have : Finite G := by
    refine (((Arche.Lessons.GroupSeries.OrderFromFactors.order_from_factors.2 S hsub).2.1).2
      fun i => ?_)
    have := hsub i
    refine Nat.finite_of_card_ne_zero ?_
    change (S.term i.succ).relIndex (S.term i.castSucc) ≠ 0
    rw [term_succ, term_castSucc]
    refine (hp _ (hperm.mem_iff.1 ?_)).ne_zero
    exact List.mem_map.2 ⟨i, List.mem_range.2 i.2, rfl⟩
  exact ⟨this, (prod_orders S hsub).symm.trans hperm.prod_eq⟩

/-- A finite solvable group of order `p₁ ⋯ p_k` has these composition factors. -/
theorem factors_of_solvable (G : Type) [Group G] [Finite G] [Group.IsSolvable G] {ps : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime) (h : Nat.card G = ps.prod) : HasFactors G ps := by
  obtain ⟨S, hS⟩ := exists_composition_by_descent G
  have hsub := isSubnormal_of_factorsHave hS
  refine ⟨S, hS, ?_⟩
  have hpr : ∀ x ∈ orders S, x.Prime := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, hs⟩ := factorsHave_iff.1 hS i (List.mem_range.1 hi)
    have : Group.IsSolvable (Factor (tm S i) (tm S (i + 1))) :=
      Group.isSolvable_of_surjective (QuotientGroup.mk'_surjective _)
    have hc := IsSimpleGroup.comm_iff_isSolvable.2 this
    have : IsMulCommutative (Factor (tm S i) (tm S (i + 1))) := ⟨⟨hc⟩⟩
    exact Group.is_simple_iff_prime_card.1 hs
  have h1 := Nat.primeFactorsList_unique (prod_orders S hsub) hpr
  have h2 := Nat.primeFactorsList_unique h.symm hp
  exact h1.trans h2.symm

theorem totient_prod : ∀ (l : List ℕ), (∀ p ∈ l, p.Prime) → l.Nodup →
    Nat.totient l.prod = (l.map (· - 1)).prod
  | [], _, _ => by simp
  | a :: l, hp, hn => by
    rw [List.nodup_cons] at hn
    have ha := hp a (List.mem_cons_self ..)
    have hco : Nat.Coprime a l.prod := Nat.coprime_list_prod_right_iff.2 fun q hq =>
      (Nat.coprime_primes ha (hp q (List.mem_cons_of_mem _ hq))).2 fun e => hn.1 (e ▸ hq)
    rw [List.prod_cons, Nat.totient_mul hco, Nat.totient_prime ha,
      totient_prod l (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hn.2, List.map_cons,
      List.prod_cons]

theorem squarefree_list : ∀ (l : List ℕ), (∀ p ∈ l, p.Prime) → l.Nodup → Squarefree l.prod
  | [], _, _ => by simp
  | a :: l, hp, hn => by
    rw [List.nodup_cons] at hn
    have ha := hp a (List.mem_cons_self ..)
    have hco : Nat.Coprime a l.prod := Nat.coprime_list_prod_right_iff.2 fun q hq =>
      (Nat.coprime_primes ha (hp q (List.mem_cons_of_mem _ hq))).2 fun e => hn.1 (e ▸ hq)
    rw [List.prod_cons, Nat.squarefree_mul hco]
    exact ⟨ha.squarefree, squarefree_list l (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hn.2⟩

theorem cyclic_of_factors : ∀ (n : ℕ) (ps : List ℕ), ps.length = n → (∀ p ∈ ps, p.Prime) →
    ps.Nodup → (∀ p ∈ ps, ∀ q ∈ ps, ¬ p ∣ q - 1) → ∀ (G : Type) [Group G],
    HasFactors G ps → IsCyclic G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ps hn hp hnd hdvd G _ h
    obtain ⟨hfin, hcard⟩ := card_of_factors hp h
    obtain ⟨S, hS, hperm⟩ := h
    have hlen : S.length = ps.length := by
      rw [← hperm.length_eq]; simp [orders]
    by_cases h0 : S.length = 0
    · have : Subsingleton G := subsingleton_of_length h0
      infer_instance
    obtain ⟨M, hM, A, hA, hs, rfl⟩ := exists_addTop hS h0
    have horders : orders (addTop A) = M.index :: orders A := by
      have hl : (addTop A).length = A.length + 1 := rfl
      unfold orders
      rw [hl, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · rw [zero_add, tm_addTop_one, tm_zero, Subgroup.relIndex_top_right]
      · refine List.map_congr_left fun i _ => ?_
        change (tm (addTop A) (i + 1 + 1)).relIndex (tm (addTop A) (i + 1)) = _
        rw [tm_addTop_succ, tm_addTop_succ,
          Subgroup.relIndex_map_map_of_injective _ _ M.subtype_injective]
    rw [horders] at hperm
    have hmem : M.index ∈ ps := hperm.mem_iff.1 (List.mem_cons_self ..)
    have hpp := hp _ hmem
    have hrest : (orders A).Perm (ps.erase M.index) :=
      (List.cons_perm_iff_perm_erase.1 hperm).2
    have sub : ∀ q ∈ ps.erase M.index, q ∈ ps := fun q hq => List.mem_of_mem_erase hq
    have hcyc : IsCyclic M := by
      refine ih (ps.erase M.index).length ?_ _ rfl (fun q hq => hp q (sub q hq))
        (hnd.erase _) (fun a ha b hb => hdvd a (sub a ha) b (sub b hb)) M ⟨A, hA, hrest⟩
      rw [List.length_erase_of_mem hmem]
      have := List.length_pos_of_mem hmem
      omega
    have hMc : Nat.card M = (ps.erase M.index).prod :=
      (card_of_factors (fun q hq => hp q (sub q hq)) ⟨A, hA, hrest⟩).2
    have hcomm : IsMulCommutative M := IsCyclic.isMulCommutative
    let φ : G →* MulAut M := MulAut.conjNormal
    have hker : M ≤ φ.ker := fun m hm => by
      refine MonoidHom.mem_ker.2 (MulEquiv.ext fun x => Subtype.ext ?_)
      change (φ m x : G) = x
      rw [MulAut.conjNormal_apply]
      have : (⟨m, hm⟩ : M) * x = x * ⟨m, hm⟩ := hcomm.is_comm.comm _ _
      have : m * (x : G) = x * m := congrArg Subtype.val this
      rw [this, mul_inv_cancel_right]
    have h1 : φ.ker.index ∣ M.index := Subgroup.index_dvd_of_le hker
    have h2 : φ.ker.index ∣ Nat.totient (Nat.card M) := by
      rw [Subgroup.index_ker, ← IsCyclic.card_mulAut M]
      exact Subgroup.card_subgroup_dvd_card _
    have h3 : φ.ker.index = 1 := by
      rcases (Nat.dvd_prime hpp).1 h1 with e | e
      · exact e
      rw [e, hMc, totient_prod _ (fun q hq => hp q (sub q hq)) (hnd.erase _)] at h2
      obtain ⟨a, ha, hd⟩ := (Nat.prime_iff.1 hpp).dvd_prod_iff.1 h2
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact absurd hd (hdvd _ hmem q (sub q hq))
    have htop : φ.ker = ⊤ := Subgroup.index_eq_one.1 h3
    have hcen : M ≤ Subgroup.center G := fun m hm => by
      refine Subgroup.mem_center_iff.2 fun g => ?_
      have hg : φ g = 1 := MonoidHom.mem_ker.1 (htop ▸ Subgroup.mem_top g)
      have : (φ g ⟨m, hm⟩ : G) = m := by rw [hg]; rfl
      rw [MulAut.conjNormal_apply] at this
      exact mul_inv_eq_iff_eq_mul.1 this
    have : Fact M.index.Prime := ⟨hpp⟩
    have : IsCyclic (G ⧸ M) := isCyclic_of_prime_card (p := M.index) M.index_eq_card.symm
    let _ : CommGroup G := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' M)
      (by rwa [QuotientGroup.ker_mk'])
    have : IsZGroup G := IsZGroup.of_squarefree (hcard ▸ squarefree_list ps hp hnd)
    infer_instance

theorem coprime_totient_iff (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) :
    Nat.Coprime ps.prod (Nat.totient ps.prod) ↔
      ps.Nodup ∧ ∀ p ∈ ps, ∀ q ∈ ps, ¬ p ∣ q - 1 := by
  constructor
  · intro h
    have key : ∀ p ∈ ps, p ∣ Nat.totient ps.prod → False := fun p hm hd =>
      (hp p hm).not_dvd_one (h ▸ Nat.dvd_gcd (List.dvd_prod hm) hd)
    refine ⟨?_, fun p hm q hq hd => ?_⟩
    · refine List.nodup_iff_count_le_one.2 fun p => ?_
      by_contra hc
      have hs : List.Sublist (List.replicate 2 p) ps := List.replicate_sublist_iff.2 (by omega)
      have hm : p ∈ ps := hs.subset (by simp)
      have hd : p ^ 2 ∣ ps.prod := by
        have := hs.prod_dvd_prod
        rwa [List.prod_replicate] at this
      have := Nat.totient_dvd_of_dvd hd
      rw [Nat.totient_prime_pow (hp p hm) (by norm_num)] at this
      exact key p hm (dvd_trans (by simp) this)
    · have := Nat.totient_dvd_of_dvd (List.dvd_prod hq)
      rw [Nat.totient_prime (hp q hq)] at this
      exact key p hm (hd.trans this)
  · rintro ⟨hnd, hdvd⟩
    refine Nat.coprime_of_dvd fun r hr h1 h2 => ?_
    rw [totient_prod ps hp hnd] at h2
    obtain ⟨a, ha, hd⟩ := (Nat.prime_iff.1 hr).dvd_prod_iff.1 h2
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b, hb, hrb⟩ := (Nat.prime_iff.1 hr).dvd_prod_iff.1 h1
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (hp b hb)).1 hrb
    exact hdvd r hb q hq hd

theorem solvable_affine {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (G : Type)
    [Group G] (h : Nat.card G = p * q) : Group.IsSolvable G := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) q (h ▸ dvd_mul_left q p)
  have hc : Nat.card (Subgroup.zpowers x) = q := by rw [Nat.card_zpowers, hx]
  have hi : (Subgroup.zpowers x).index = p := by
    have := (Subgroup.zpowers x).card_mul_index
    rw [hc, h, mul_comm p q] at this
    exact Nat.eq_of_mul_eq_mul_left hq.pos this
  have hn : (Subgroup.zpowers x).Normal := by
    refine Subgroup.normal_of_index_eq_minFac_card ?_
    rw [hi, h]
    refine le_antisymm ?_ (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
    have hne : p * q ≠ 1 := fun e => hp.ne_one (Nat.eq_one_of_mul_eq_one_right e)
    have hm := Nat.minFac_prime hne
    rcases (Nat.Prime.dvd_mul hm).1 (Nat.minFac_dvd (p * q)) with d | d
    · exact ((Nat.prime_dvd_prime_iff_eq hm hp).1 d).ge
    · have := (Nat.prime_dvd_prime_iff_eq hm hq).1 d
      omega
  have : IsCyclic (G ⧸ Subgroup.zpowers x) :=
    isCyclic_of_prime_card (p := p) ((Subgroup.zpowers x).index_eq_card.symm.trans hi)
  have : IsMulCommutative (G ⧸ Subgroup.zpowers x) := IsCyclic.isMulCommutative
  have : IsMulCommutative (Subgroup.zpowers x) := inferInstance
  exact Group.isSolvable_of_ker_le_range (Subgroup.zpowers x).subtype
    (QuotientGroup.mk' (Subgroup.zpowers x)) (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

/-- x.grp.series.jordan-holder.17.solution -/
theorem exactly_one_group :
    (∀ ps : List ℕ, (∀ p ∈ ps, p.Prime) →
      (∃ (G : Type) (_ : Group G), HasFactors G ps) ∧
      ((∀ (G H : Type) [Group G] [Group H], HasFactors G ps → HasFactors H ps →
          Nonempty (G ≃* H)) ↔ Nat.Coprime ps.prod (Nat.totient ps.prod)) ∧
      (Nat.Coprime ps.prod (Nat.totient ps.prod) ↔
        ps.Nodup ∧ ∀ p ∈ ps, ∀ q ∈ ps, ¬ p ∣ q - 1)) ∧
    (Finset.range 60).filter (fun n => n ≠ 0 ∧ Nat.gcd n (Nat.totient n) = 1) =
      {1, 2, 3, 5, 7, 11, 13, 15, 17, 19, 23, 29, 31, 33, 35, 37, 41, 43, 47, 51, 53, 59} := by
  refine ⟨fun ps hp => ?_, by decide +kernel⟩
  have hn0 : ps.prod ≠ 0 := List.prod_ne_zero fun h => Nat.not_prime_zero (hp 0 h)
  have : NeZero ps.prod := ⟨hn0⟩
  have zcard : ∀ n : ℕ, Nat.card (Multiplicative (ZMod n)) = n := fun n => by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hC : HasFactors (Multiplicative (ZMod ps.prod)) ps :=
    factors_of_solvable _ hp (zcard _)
  refine ⟨⟨_, _, hC⟩, ⟨fun huniq => ?_, fun hco => ?_⟩, coprime_totient_iff ps hp⟩
  · rw [coprime_totient_iff ps hp]
    have hnd : ps.Nodup := by
      refine List.nodup_iff_count_le_one.2 fun p => ?_
      by_contra hc
      have hs : List.Sublist (List.replicate 2 p) ps :=
        List.replicate_sublist_iff.2 (by omega)
      have hm : p ∈ ps := hs.subset (by simp)
      have hd : p ^ 2 ∣ ps.prod := by
        have := hs.prod_dvd_prod
        rwa [List.prod_replicate] at this
      obtain ⟨k, hk⟩ := hd
      have hn : ps.prod = p * (p * k) := by rw [hk, sq, mul_assoc]
      have hp1 := hp p hm
      have : NeZero p := ⟨hp1.ne_zero⟩
      have hk0 : p * k ≠ 0 := fun e => hn0 (by rw [hn, e, mul_zero])
      have : NeZero (p * k) := ⟨hk0⟩
      have h2 : HasFactors (Multiplicative (ZMod p) × Multiplicative (ZMod (p * k))) ps :=
        factors_of_solvable _ hp (by rw [Nat.card_prod, zcard, zcard, ← hn])
      obtain ⟨e⟩ := huniq _ _ h2 hC
      have hcyc : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod (p * k))) :=
        isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
      have := (Group.isCyclic_prod_iff.1 hcyc).2.2
      rw [zcard, zcard] at this
      exact hp1.ne_one (Nat.Coprime.eq_one_of_dvd this (dvd_mul_right p k))
    refine ⟨hnd, fun p hm q hq hd => ?_⟩
    have hp1 := hp p hm
    have hq1 := hp q hq
    have hpq : p < q := by
      have := Nat.le_of_dvd (by have := hq1.two_le; omega) hd
      have := hq1.two_le
      omega
    have hmul : p * q ∣ ps.prod :=
      ((Nat.coprime_primes hp1 hq1).2 hpq.ne).mul_dvd_of_dvd_of_dvd (List.dvd_prod hm)
        (List.dvd_prod hq)
    obtain ⟨m, hm'⟩ := hmul
    have hm0 : m ≠ 0 := fun e => hn0 (by rw [hm', e, mul_zero])
    have : NeZero m := ⟨hm0⟩
    have : NeZero q := ⟨hq1.ne_zero⟩
    have cert := Arche.Lessons.Catalogue.Sylow.AffineMapsOfOrderPQ.certificate hp1 hq1 hpq hd
    have hF := cert.1.2.1
    have hnc := cert.2.2
    have : Group.IsSolvable (Arche.Lessons.Catalogue.Sylow.AffineMapsOfOrderPQ.Aff p q) :=
      solvable_affine hp1 hq1 hpq _ hF
    have h2 : HasFactors (Arche.Lessons.Catalogue.Sylow.AffineMapsOfOrderPQ.Aff p q ×
        Multiplicative (ZMod m)) ps :=
      factors_of_solvable _ hp (by rw [Nat.card_prod, hF, zcard, ← hm'])
    obtain ⟨e⟩ := huniq _ _ h2 hC
    refine hnc fun σ hσ τ hτ => ?_
    have : ((⟨σ, hσ⟩, 1) : Arche.Lessons.Catalogue.Sylow.AffineMapsOfOrderPQ.Aff p q ×
        Multiplicative (ZMod m)) * (⟨τ, hτ⟩, 1) = (⟨τ, hτ⟩, 1) * (⟨σ, hσ⟩, 1) :=
      e.injective (by rw [map_mul, map_mul, mul_comm])
    exact congrArg (fun z => (z.1 : Equiv.Perm (ZMod q))) this
  · intro G H _ _ hG hH
    obtain ⟨hnd, hdvd⟩ := (coprime_totient_iff ps hp).1 hco
    have c1 := cyclic_of_factors _ ps rfl hp hnd hdvd G hG
    have c2 := cyclic_of_factors _ ps rfl hp hnd hdvd H hH
    exact ⟨mulEquivOfCyclicCardEq ((card_of_factors hp hG).2.trans (card_of_factors hp hH).2.symm)⟩

/-! ### x.grp.series.krull-remak-schmidt.01 -/

open Arche.Lessons.GroupSeries.IndecomposableCyclic (IsRemak)

/-- A Remak decomposition, as a set of subgroups. -/
def IsDecomp {G : Type} [Group G] (s : Finset (Subgroup G)) : Prop :=
  IsRemak (fun H : s => (H : Subgroup G))

theorem cyclic_of_indecomposable {A : Type} [CommGroup A] [Finite A] (h : Indecomposable A) :
    IsCyclic A ∧ IsPrimePow (Nat.card A) := by
  classical
  obtain ⟨ι, hι, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have hnt := h.1
  have : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have : Subsingleton A := e.toEquiv.subsingleton
    exact not_subsingleton A this
  obtain ⟨i⟩ := this
  have hnt' : ∀ j, ∃ x : Multiplicative (ZMod (n j)), x ≠ 1 := fun j => by
    have : Fact (1 < n j) := ⟨hn j⟩
    exact ⟨.ofAdd 1, fun c => one_ne_zero (α := ZMod (n j)) c⟩
  have huniq : ∀ j, j = i := by
    intro j
    by_contra hj
    let H : Subgroup A := Subgroup.comap e.toMonoidHom
      (⨅ k, ⨅ _ : k ≠ i, (Pi.evalMonoidHom _ k).ker)
    let K : Subgroup A := Subgroup.comap e.toMonoidHom (Pi.evalMonoidHom _ i).ker
    have memH : ∀ a, a ∈ H ↔ ∀ k, k ≠ i → e a k = 1 := fun a => by
      simp [H, Subgroup.mem_iInf, MonoidHom.mem_ker]
    have memK : ∀ a, a ∈ K ↔ e a i = 1 := fun a => Iff.rfl
    have single : ∀ (k) (x : Multiplicative (ZMod (n k))), e (e.symm (Pi.mulSingle k x)) =
        Pi.mulSingle k x := fun k x => e.apply_symm_apply _
    refine h.2 ⟨H, K, ?_, ?_, inferInstance, inferInstance, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hnt' i
      intro c
      have : e.symm (Pi.mulSingle i x) ∈ H := (memH _).2 fun k hk => by
        rw [single, Pi.mulSingle_eq_of_ne hk]
      rw [c, Subgroup.mem_bot] at this
      have := congrArg e this
      rw [single, map_one] at this
      exact hx (by simpa using congrFun this i)
    · obtain ⟨x, hx⟩ := hnt' j
      intro c
      have : e.symm (Pi.mulSingle j x) ∈ K := (memK _).2 (by
        rw [single, Pi.mulSingle_eq_of_ne (Ne.symm hj)])
      rw [c, Subgroup.mem_bot] at this
      have := congrArg e this
      rw [single, map_one] at this
      exact hx (by simpa using congrFun this j)
    · refine (Subgroup.eq_top_iff' _).2 fun a => ?_
      have h1 : e.symm (Pi.mulSingle i (e a i)) ∈ H := (memH _).2 fun k hk => by
        rw [single, Pi.mulSingle_eq_of_ne hk]
      have h2 : (e.symm (Pi.mulSingle i (e a i)))⁻¹ * a ∈ K := (memK _).2 (by
        rw [map_mul, map_inv, single, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same,
          inv_mul_cancel])
      have := mul_mem (Subgroup.mem_sup_left (T := K) h1) (Subgroup.mem_sup_right (S := H) h2)
      rwa [mul_inv_cancel_left] at this
    · refine (Subgroup.eq_bot_iff_forall _).2 fun a ha => ?_
      refine e.injective ?_
      rw [map_one]
      funext k
      by_cases hk : k = i
      · subst hk; exact (memK _).1 ha.2
      · exact (memH _).1 ha.1 k hk
  have : Unique ι := ⟨⟨i⟩, huniq⟩
  have e' : A ≃* Multiplicative (ZMod (n i)) := e.trans
    { Equiv.piUnique (fun k => Multiplicative (ZMod (n k))) |>.trans
        (Equiv.cast (by rw [huniq default])) with
      map_mul' := fun x y => by
        have key : ∀ (k : ι) (hk : k = i) (x y : ∀ k, Multiplicative (ZMod (n k))),
            (Equiv.cast (by rw [hk])) ((x * y) k) =
              ((Equiv.cast (by rw [hk]) (x k) : Multiplicative (ZMod (n i)))) *
              (Equiv.cast (by rw [hk]) (y k)) := by
          rintro k rfl x y; rfl
        exact key default (huniq _) x y }
  have : NeZero (n i) := ⟨by have := hn i; omega⟩
  have hc : IsCyclic A := isCyclic_of_surjective e'.symm.toMonoidHom e'.symm.surjective
  refine ⟨hc, ?_⟩
  refine (Arche.Lessons.GroupSeries.IndecomposableCyclic.indecomposable_iff ?_).1 h
  exact Finite.one_lt_card_iff_nontrivial.2 hnt

section Decomp

variable {G : Type} [CommGroup G] [Finite G]

theorem decomp_iff (s : Finset (Subgroup G)) (hG : 1 < Nat.card G) :
    IsDecomp s ↔ (∀ H ∈ s, IsCyclic H ∧ IsPrimePow (Nat.card H)) ∧
      ∏ H ∈ s, Nat.card H = Nat.card G ∧ (⨆ H : s, (H : Subgroup G)) = ⊤ := by
  classical
  have hc : Pairwise fun i j : s => ∀ x y : G, x ∈ (i : Subgroup G) → y ∈ (j : Subgroup G) →
      Commute x y := fun _ _ _ x y _ _ => Commute.all x y
  have hpi : Nat.card (∀ H : s, (H : Subgroup G)) = ∏ H ∈ s, Nat.card H := by
    rw [Nat.card_pi]
    exact Finset.prod_coe_sort s (fun H => Nat.card H)
  constructor
  · intro h
    have hind := h.independent
    have hgen := h.generate
    refine ⟨fun H hH => cyclic_of_indecomposable (h.indecomposable ⟨H, hH⟩), ?_, hgen⟩
    rw [← hpi]
    refine Nat.card_congr (Equiv.ofBijective (Subgroup.noncommPiCoprod hc)
      ⟨Subgroup.injective_noncommPiCoprod_of_iSupIndep hind, MonoidHom.range_eq_top.1 ?_⟩)
    rw [Subgroup.noncommPiCoprod_range]
    exact hgen
  · rintro ⟨hcyc, hprod, hgen⟩
    have hs : Function.Surjective (Subgroup.noncommPiCoprod hc) := MonoidHom.range_eq_top.1 (by
      rw [Subgroup.noncommPiCoprod_range]; exact hgen)
    have hinj : Function.Injective (Subgroup.noncommPiCoprod hc) :=
      ((Nat.bijective_iff_surjective_and_card _).2 ⟨hs, hpi.trans hprod⟩).1
    refine
      { finite := inferInstance
        nonempty := ?_
        normal := fun _ => inferInstance
        indecomposable := fun H => ?_
        independent := fun i => ?_
        generate := hgen }
    · by_contra hn
      rw [not_nonempty_iff] at hn
      rw [iSup_of_empty] at hgen
      have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 hG
      exact bot_ne_top hgen
    · have := (hcyc H H.2).1
      exact Arche.Lessons.GroupSeries.IndecomposableCyclic.indecomposable_of_isPrimePow
        (hcyc H H.2).2
    · rw [Subgroup.disjoint_def]
      intro x hx hx'
      let K : Subgroup G := (Pi.evalMonoidHom (fun H : s => (H : Subgroup G)) i).ker.map
        (Subgroup.noncommPiCoprod hc)
      have hle : (⨆ j, ⨆ _ : j ≠ i, (j : Subgroup G)) ≤ K := by
        refine iSup₂_le fun j hj y hy => ⟨Pi.mulSingle j ⟨y, hy⟩, ?_, ?_⟩
        · refine MonoidHom.mem_ker.2 ?_
          exact Pi.mulSingle_eq_of_ne (Ne.symm hj) _
        · exact Subgroup.noncommPiCoprod_mulSingle j ⟨y, hy⟩
      obtain ⟨f, hf, e⟩ := hle hx'
      have : f = Pi.mulSingle i ⟨x, hx⟩ :=
        hinj (e.trans (Subgroup.noncommPiCoprod_mulSingle i ⟨x, hx⟩).symm)
      have h1 : f i = 1 := hf
      rw [this, Pi.mulSingle_eq_same] at h1
      exact congrArg Subtype.val h1

theorem generate_iff {n m : ℕ} (hm : 1 < m) (g : Fin n → G) (hg : ∀ i, g i ^ m = 1)
    (I : Finset (Fin n)) : (⨆ i ∈ I, Subgroup.zpowers (g i)) = ⊤ ↔
      ∀ x : G, ∃ f : Fin n → Fin m, x = ∏ i ∈ I, g i ^ (f i).val := by
  constructor
  · intro h x
    have : NeZero m := ⟨by omega⟩
    let K : Submonoid G :=
      { carrier := {x | ∃ f : Fin n → Fin m, x = ∏ i ∈ I, g i ^ (f i).val}
        one_mem' := ⟨fun _ => 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
          refine ⟨fun i => f i + f' i, ?_⟩
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add, Fin.val_add, ← pow_eq_pow_mod _ (hg i)] }
    have hK : ∀ i ∈ I, Subgroup.zpowers (g i) ≤
        { K with inv_mem' := fun {a} ha => by
                   have hf : IsOfFinOrder a := isOfFinOrder_of_finite a
                   exact (Submonoid.powers_le.2 ha) (hf.mem_powers_iff_mem_zpowers.2
                     (inv_mem (Subgroup.mem_zpowers a))) : Subgroup G } := by
      intro i hi
      refine Subgroup.zpowers_le.2 ⟨fun j => if j = i then ⟨1, hm⟩ else 0, ?_⟩
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · exact fun c => absurd hi c
    have := (iSup₂_le hK) (h ▸ Subgroup.mem_top x)
    exact this
  · intro h
    refine (Subgroup.eq_top_iff' _).2 fun x => ?_
    obtain ⟨f, rfl⟩ := h x
    exact prod_mem fun i hi => pow_mem (Subgroup.mem_iSup_of_mem i
      (Subgroup.mem_iSup_of_mem hi (Subgroup.mem_zpowers _))) _

open Classical in
/-- The decompositions, from a list `g` of generators of all cyclic subgroups of prime power
order. -/
theorem decomps {n m : ℕ} (hm : 1 < m) (g : Fin n → G) (o : Fin n → ℕ) (ho : ∀ i, orderOf (g i) = o i)
    (hpp : ∀ i, IsPrimePow (o i)) (hgm : ∀ i, g i ^ m = 1)
    (hinj : Function.Injective fun i => Subgroup.zpowers (g i))
    (hall : ∀ x : G, IsPrimePow (orderOf x) → ∃ i, Subgroup.zpowers (g i) = Subgroup.zpowers x)
    {N : ℕ} (hN : Nat.card G = N) (h1 : 1 < N) (L : Finset (Finset (Fin n)))
    (hL : ∀ I : Finset (Fin n), (∏ i ∈ I, o i = N ∧
      ∀ x : G, ∃ f : Fin n → Fin m, x = ∏ i ∈ I, g i ^ (f i).val) ↔ I ∈ L) :
    {s : Finset (Subgroup G) | IsDecomp s} =
      (fun I => I.image fun i => Subgroup.zpowers (g i)) '' (L : Set (Finset (Fin n))) ∧
    {s : Finset (Subgroup G) | IsDecomp s}.ncard = L.card := by
  have hc : ∀ i, Nat.card (Subgroup.zpowers (g i)) = o i := fun i =>
    (Nat.card_zpowers _).trans (ho i)
  have key : ∀ I : Finset (Fin n), IsDecomp (I.image fun i => Subgroup.zpowers (g i)) ↔ I ∈ L := by
    intro I
    rw [decomp_iff _ (hN ▸ h1), ← hL, ← generate_iff hm g hgm, Finset.prod_image hinj.injOn,
      Finset.prod_congr rfl (fun i _ => hc i), hN]
    have e : (⨆ H : (I.image fun i => Subgroup.zpowers (g i)), (H : Subgroup G)) =
        ⨆ i ∈ I, Subgroup.zpowers (g i) := by
      refine le_antisymm (iSup_le fun H => ?_) (iSup₂_le fun i hi => ?_)
      · obtain ⟨i, hi, e⟩ := Finset.mem_image.1 H.2
        exact e ▸ le_iSup₂ (f := fun i (_ : i ∈ I) => Subgroup.zpowers (g i)) i hi
      · exact le_iSup (fun H : (I.image fun i => Subgroup.zpowers (g i)) => (H : Subgroup G))
          ⟨_, Finset.mem_image_of_mem _ hi⟩
    rw [e]
    refine and_iff_right fun H hH => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hH
    exact ⟨inferInstance, (hc i).symm ▸ hpp i⟩
  have main : {s : Finset (Subgroup G) | IsDecomp s} =
      (fun I => I.image fun i => Subgroup.zpowers (g i)) '' (L : Set (Finset (Fin n))) := by
    ext s
    constructor
    · intro hs
      have hmem : ∀ H ∈ s, ∃ i, Subgroup.zpowers (g i) = H := by
        intro H hH
        obtain ⟨hcy, hpow⟩ := ((decomp_iff s (hN ▸ h1)).1 hs).1 H hH
        obtain ⟨x, hx⟩ := H.isCyclic_iff_exists_zpowers_eq.1 hcy
        have : orderOf x = Nat.card H := by rw [← hx, Nat.card_zpowers]
        obtain ⟨i, hi⟩ := hall x (this ▸ hpow)
        exact ⟨i, hi.trans hx⟩
      have e : s = (Finset.univ.filter fun i => Subgroup.zpowers (g i) ∈ s).image
          fun i => Subgroup.zpowers (g i) := by
        ext H
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hH
          obtain ⟨i, rfl⟩ := hmem H hH
          exact ⟨i, hH, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
      exact ⟨_, (key _).1 (e ▸ hs), e.symm⟩
    · rintro ⟨I, hI, rfl⟩
      exact (key I).2 hI
  refine ⟨main, ?_⟩
  rw [main, Set.ncard_image_of_injective _ (Finset.image_injective hinj), Set.ncard_coe_finset]

end Decomp

abbrev W24 := Multiplicative (ZMod 2 × ZMod 4)
abbrev W62 := Multiplicative (ZMod 6 × ZMod 2)

def va : V := .ofAdd (1, 0)
def vb : V := .ofAdd (0, 1)
def wa : W24 := .ofAdd (1, 0)
def wb : W24 := .ofAdd (0, 1)
def zc : W62 := .ofAdd (1, 0)
def zd : W62 := .ofAdd (0, 1)

open Classical in
/-- x.grp.series.krull-remak-schmidt.01.solution -/
theorem remak_decompositions :
    ({s : Finset (Subgroup V) | IsDecomp s} =
      {{.zpowers va, .zpowers vb}, {.zpowers va, .zpowers (va * vb)},
        {.zpowers vb, .zpowers (va * vb)}} ∧ {s : Finset (Subgroup V) | IsDecomp s}.ncard = 3) ∧
    ({s : Finset (Subgroup W24) | IsDecomp s} =
      {{.zpowers wa, .zpowers wb}, {.zpowers wa, .zpowers (wa * wb)},
        {.zpowers (wa * wb ^ 2), .zpowers wb}, {.zpowers (wa * wb ^ 2), .zpowers (wa * wb)}} ∧
      {s : Finset (Subgroup W24) | IsDecomp s}.ncard = 4) ∧
    ({s : Finset (Subgroup W62) | IsDecomp s} =
      {{.zpowers (zc ^ 2), .zpowers (zc ^ 3), .zpowers zd},
        {.zpowers (zc ^ 2), .zpowers (zc ^ 3), .zpowers (zc ^ 3 * zd)},
        {.zpowers (zc ^ 2), .zpowers zd, .zpowers (zc ^ 3 * zd)}} ∧
      {s : Finset (Subgroup W62) | IsDecomp s}.ncard = 3) := by
  have inj : ∀ {H : Type} [CommGroup H] [Fintype H] [DecidableEq H] {n m : ℕ} (g : Fin n → H),
      (∀ i j, (∀ x : H, (∃ k : Fin m, g i ^ k.val = x) ↔ (∃ k : Fin m, g j ^ k.val = x)) → i = j) →
      (∀ i, g i ^ m = 1) → 0 < m → Function.Injective fun i => Subgroup.zpowers (g i) := by
    intro H _ _ _ n m g h hg hm i j e
    refine h i j fun x => ?_
    have mem : ∀ i, x ∈ Subgroup.zpowers (g i) ↔ ∃ k : Fin m, g i ^ k.val = x := by
      intro i
      rw [← (isOfFinOrder_of_finite (g i)).mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨⟨k % m, Nat.mod_lt _ hm⟩, (pow_eq_pow_mod k (hg i)).symm⟩
      · rintro ⟨k, hk⟩; exact ⟨_, hk⟩
    rw [← mem, ← mem]
    exact iff_of_eq (congrArg (x ∈ ·) e)
  have same : ∀ {H : Type} [CommGroup H] [Finite H] (x y : H) (a b : ℕ), x ^ a = y → y ^ b = x →
      Subgroup.zpowers y = Subgroup.zpowers x := by
    intro H _ _ x y a b h1 h2
    refine le_antisymm (Subgroup.zpowers_le.2 ?_) (Subgroup.zpowers_le.2 ?_)
    · exact h1 ▸ pow_mem (Subgroup.mem_zpowers x) a
    · exact h2 ▸ pow_mem (Subgroup.mem_zpowers y) b
  refine ⟨?_, ?_, ?_⟩
  · have cV : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide
    let g : Fin 3 → V := ![va, vb, va * vb]
    have gm : ∀ i, g i ^ 2 = 1 := by decide
    have g1 : ∀ i, g i ≠ 1 := by decide
    obtain ⟨e1, e2⟩ := decomps (G := V) (m := 2) (by norm_num) g ![2, 2, 2]
      (fun i => by
        rw [show ![2, 2, 2] i = 2 by fin_cases i <;> rfl]
        exact orderOf_eq_prime (gm i) (g1 i))
      (fun i => by
        rw [show ![2, 2, 2] i = 2 by fin_cases i <;> rfl]
        exact Nat.prime_two.isPrimePow)
      gm (inj (m := 2) g (by decide) gm (by norm_num))
      (fun x hx => by
        have : x ≠ 1 := fun e => by rw [e, orderOf_one] at hx; exact not_isPrimePow_one hx
        have h : ∀ x : V, x ≠ 1 → ∃ i, g i = x := by decide
        obtain ⟨i, hi⟩ := h x this
        exact ⟨i, by rw [hi]⟩)
      cV (by norm_num) {{0, 1}, {0, 2}, {1, 2}} (by decide +kernel)
    refine ⟨?_, e2.trans (by decide)⟩
    rw [e1]
    simp [Set.image_insert_eq, g]
  · have cW : Nat.card W24 = 8 := by rw [Nat.card_eq_fintype_card]; decide
    let g : Fin 5 → W24 := ![wa, wb ^ 2, wa * wb ^ 2, wb, wa * wb]
    let o : Fin 5 → ℕ := ![2, 2, 2, 4, 4]
    have gm : ∀ i, g i ^ 4 = 1 := by decide
    have ord : ∀ i, orderOf (g i) = o i := fun i => by
      have two : ∀ x : W24, x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 := fun x h1 h2 =>
        orderOf_eq_prime h1 h2
      have four : ∀ x : W24, x ^ 4 = 1 → x ^ 2 ≠ 1 → orderOf x = 4 := fun x h1 h2 =>
        orderOf_eq_prime_pow (p := 2) (n := 1) h2 h1
      fin_cases i
      · exact two _ (by decide) (by decide)
      · exact two _ (by decide) (by decide)
      · exact two _ (by decide) (by decide)
      · exact four _ (by decide) (by decide)
      · exact four _ (by decide) (by decide)
    have hall : ∀ x : W24, IsPrimePow (orderOf x) →
        ∃ i, Subgroup.zpowers (g i) = Subgroup.zpowers x := by
      intro x hx
      have : x ≠ 1 := fun e => by rw [e, orderOf_one] at hx; exact not_isPrimePow_one hx
      have h : ∀ x : W24, x ≠ 1 → ∃ i, ∃ a b : Fin 4, x ^ a.val = g i ∧ g i ^ b.val = x := by
        decide +kernel
      obtain ⟨i, a, b, h1, h2⟩ := h x this
      exact ⟨i, same x (g i) a b h1 h2⟩
    obtain ⟨e1, e2⟩ := decomps (G := W24) (m := 4) (by norm_num) g o ord
      (fun i => by
        fin_cases i
        · exact Nat.prime_two.isPrimePow
        · exact Nat.prime_two.isPrimePow
        · exact Nat.prime_two.isPrimePow
        · exact ⟨2, 2, Nat.prime_two.prime, by norm_num, rfl⟩
        · exact ⟨2, 2, Nat.prime_two.prime, by norm_num, rfl⟩)
      gm (inj (m := 4) g (by decide +kernel) gm (by norm_num)) hall
      cW (by norm_num) {{0, 3}, {0, 4}, {2, 3}, {2, 4}} (by decide +kernel)
    refine ⟨?_, e2.trans (by decide)⟩
    rw [e1]
    simp [Set.image_insert_eq, g]
  · have cW : Nat.card W62 = 12 := by rw [Nat.card_eq_fintype_card]; decide
    let g : Fin 4 → W62 := ![zc ^ 2, zc ^ 3, zd, zc ^ 3 * zd]
    let o : Fin 4 → ℕ := ![3, 2, 2, 2]
    have gm : ∀ i, g i ^ 6 = 1 := by decide
    have ord : ∀ i, orderOf (g i) = o i := fun i => by
      have two : ∀ x : W62, x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 := fun x h1 h2 =>
        orderOf_eq_prime h1 h2
      have three : ∀ x : W62, x ^ 3 = 1 → x ≠ 1 → orderOf x = 3 := fun x h1 h2 =>
        orderOf_eq_prime h1 h2
      fin_cases i
      · exact three _ (by decide) (by decide)
      · exact two _ (by decide) (by decide)
      · exact two _ (by decide) (by decide)
      · exact two _ (by decide) (by decide)
    have hall : ∀ x : W62, IsPrimePow (orderOf x) →
        ∃ i, Subgroup.zpowers (g i) = Subgroup.zpowers x := by
      intro x hx
      have h : ∀ x : W62, x = 1 ∨ (x ^ 6 = 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1) ∨
          ∃ i, ∃ a b : Fin 6, x ^ a.val = g i ∧ g i ^ b.val = x := by
        decide +kernel
      rcases h x with e | ⟨h6, h2, h3⟩ | ⟨i, a, b, h1, h2⟩
      · rw [e, orderOf_one] at hx; exact absurd hx not_isPrimePow_one
      · have : orderOf x = 6 := by
          have hd := orderOf_dvd_of_pow_eq_one h6
          have d2 : ¬ orderOf x ∣ 2 := fun d => h2 (orderOf_dvd_iff_pow_eq_one.1 d)
          have d3 : ¬ orderOf x ∣ 3 := fun d => h3 (orderOf_dvd_iff_pow_eq_one.1 d)
          have le := Nat.le_of_dvd (by norm_num) hd
          have key : ∀ k ≤ 6, k ∣ 6 → ¬ k ∣ 2 → ¬ k ∣ 3 → k = 6 := by decide
          exact key _ le hd d2 d3
        rw [this] at hx
        obtain ⟨p, k, hp, hk, e⟩ := (isPrimePow_nat_iff _).1 hx
        have a2 : p ∣ 2 := by
          have : 2 ∣ p ^ k := by rw [e]; norm_num
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow this)
          rw [this]
        have a3 : p = 3 := by
          have : 3 ∣ p ^ k := by rw [e]; norm_num
          exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
            (Nat.prime_three.dvd_of_dvd_pow this)).symm
        rw [a3] at a2
        norm_num at a2
      · exact ⟨i, same x (g i) a b h1 h2⟩
    obtain ⟨e1, e2⟩ := decomps (G := W62) (m := 6) (by norm_num) g o ord
      (fun i => by
        fin_cases i
        · exact Nat.prime_three.isPrimePow
        · exact Nat.prime_two.isPrimePow
        · exact Nat.prime_two.isPrimePow
        · exact Nat.prime_two.isPrimePow)
      gm (inj (m := 6) g (by decide +kernel) gm (by norm_num)) hall
      cW (by norm_num) {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} (by decide +kernel)
    refine ⟨?_, e2.trans (by decide)⟩
    rw [e1]
    simp [Set.image_insert_eq, Finset.image_insert, g]

end Arche.Lessons.Sol.L7.B03
