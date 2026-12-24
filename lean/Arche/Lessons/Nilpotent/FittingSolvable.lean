import Arche.Lessons.Cosets.Statements.DedekindLaw
import Arche.Lessons.Cosets.Statements.CentraliserNormalInNormaliser
import Arche.Lessons.Cosets.Statements.Lagrange
import Arche.Lessons.Nilpotent.Fitting
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Solvable

namespace Arche.Lessons.Nilpotent.FittingSolvable

open Fitting
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- quoted result: grp.nilpotent.central-quotient-criterion, part 1 in class at
most one. A central kernel contains the derived group if the quotient is abelian. -/
private theorem classTwoOfCentralQuotient (D : Subgroup G) (N : Subgroup D) [N.Normal]
    [Group.IsNilpotent (D ⧸ N)] (central : N.map D.subtype ≤ Subgroup.centralizer (D : Set G))
    (small : Group.nilpotencyClass (D ⧸ N) ≤ 1) : D.lowerCentralSeries 2 = ⊥ := by
  have ab := Group.IsNilpotent.nilpotencyClass_le_one_iff.mp small
  have contained := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp ab
  have mapped := Subgroup.map_mono (f := D.subtype) contained
  rw [commutator, Subgroup.map_commutator, Subgroup.map_top, D.range_subtype] at mapped
  rw [show (2 : ℕ) = (0 + 1) + 1 by rfl, Subgroup.lowerCentralSeries_succ,
    Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
    Subgroup.commutator_eq_bot_iff_le_centralizer]
  exact mapped.trans central

/-- grp.nilpotent.fitting-self-centralising.proof-last-term-of-the-derived-series-of-c. A solvable centralizer
of the Fitting subgroup lies in the Fitting subgroup, for arbitrary groups. -/
theorem centralizer_le_fittingSubgroup_of_solvable
    [Group.IsSolvable (Subgroup.centralizer (fittingSubgroup G : Set G))] :
    Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G := by
  classical
  let F := fittingSubgroup G
  let C := Subgroup.centralizer (F : Set G)
  let : F.Characteristic := fittingSubgroup_characteristic
  -- series: grp.cosets.centraliser-normal-in-normaliser, with N_G(F) = G.
  let : C.Normal := by
    obtain ⟨hle, hn⟩ :=
      Cosets.Statements.CentraliserNormalInNormaliser.centraliserNormalInNormaliser F
    have h := (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp hn
    rw [F.normalizer_eq_top, top_le_iff] at h
    exact Subgroup.normalizer_eq_top_iff.mp h
  let D (n : ℕ) := (Subgroup.derivedSeries C n).map C.subtype
  have hD (n : ℕ) : D n ≤ C := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hzero : D 0 = C := by
    change (Subgroup.derivedSeries C 0).map C.subtype = C
    rw [Subgroup.derivedSeries_zero, Subgroup.map_top, C.range_subtype]
  -- Mathlib: derivedSeries_characteristic and characteristic-in-normal.
  have series : (∀ i, (D i).Normal) ∧ ∃ n, D n = ⊥ := by
    obtain ⟨n, hn⟩ := (Group.isSolvable_def C).mp inferInstance
    exact ⟨fun i => by dsimp [D]; infer_instance, n, by simp [D, hn]⟩
  by_contra hC
  -- last-outside
  have lastOutside : ∃ k, ¬ D k ≤ F ∧ ⁅D k, D k⁆ ≤ F := by
    obtain ⟨n, hn⟩ := series.2
    have inside : ∃ i, D i ≤ F := ⟨n, hn.le.trans bot_le⟩
    let m := Nat.find inside
    have hm : D m ≤ F := Nat.find_spec inside
    have pos : m ≠ 0 := fun h => hC (by rwa [h, hzero] at hm)
    refine ⟨m - 1, Nat.find_min inside (show m - 1 < m by omega), ?_⟩
    have next : D (m - 1 + 1) ≤ F := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    simpa only [D, Subgroup.derivedSeries_succ, Subgroup.map_commutator] using next
  obtain ⟨k, hout, hcomm⟩ := lastOutside
  -- class-two: the lower central series computation in Step 3.
  have classTwo : (D k).lowerCentralSeries 2 = ⊥ := by
    have central : ⁅D k, D k⁆ ≤ Subgroup.centralizer (D k : Set G) :=
      Subgroup.le_centralizer_iff.mpr ((hD k).trans (Subgroup.centralizer_le hcomm))
    -- Mathlib: quotient_commutative_iff_commutator_le, nilpotencyClass_le_one_iff.
    let N := commutator (D k)
    have ab : IsMulCommutative (D k ⧸ N) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
    have small : Group.nilpotencyClass (D k ⧸ N) ≤ 1 :=
      Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr ab
    refine classTwoOfCentralQuotient (D k) N ?_ small
    unfold N commutator
    rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
    exact central
  -- absorb
  have absorb : D k ≤ F := le_fittingSubgroup _ (series.1 k)
    (Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot classTwo)
  exact hout absorb

/-- Source: grp.nilpotent.fitting-self-centralising. In a solvable group the
centralizer of the Fitting subgroup is contained in the Fitting subgroup. -/
theorem centralizer_le_fittingSubgroup [Group.IsSolvable G] :
    Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G :=
  centralizer_le_fittingSubgroup_of_solvable

/-- Source: grp.nilpotent.fitting-self-centralising. The centre of a subgroup,
viewed in the ambient group, is its intersection with its centralizer. -/
theorem centralizer_inf_eq_center_map (H : Subgroup G) :
    Subgroup.centralizer (H : Set G) ⊓ H = (Subgroup.center H).map H.subtype := by
  ext g
  constructor
  · intro hg
    refine ⟨⟨g, hg.2⟩, Subgroup.mem_center_iff.mpr fun x ↦ Subtype.ext ?_, rfl⟩
    exact Subgroup.mem_centralizer_iff.mp hg.1 x x.property
  · rintro ⟨g, hg, rfl⟩
    exact ⟨Subgroup.mem_centralizer_iff.mpr fun x hx ↦
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hg ⟨x, hx⟩), g.property⟩

/-- Source: grp.nilpotent.fitting-self-centralising. With solvable centralizer,
that centralizer equals the centre of the Fitting subgroup in the ambient group. -/
theorem centralizer_eq_center_of_solvable
    [Group.IsSolvable (Subgroup.centralizer (fittingSubgroup G : Set G))] :
    Subgroup.centralizer (fittingSubgroup G : Set G) =
      (Subgroup.center (fittingSubgroup G)).map (fittingSubgroup G).subtype := by
  rw [← centralizer_inf_eq_center_map, inf_eq_left.mpr centralizer_le_fittingSubgroup_of_solvable]

/-- Source: grp.nilpotent.fitting-self-centralising. Both equivalent conclusions
hold in any solvable group. -/
theorem fitting_self_centralising [Group.IsSolvable G] :
    Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G ∧
    Subgroup.centralizer (fittingSubgroup G : Set G) =
      (Subgroup.center (fittingSubgroup G)).map (fittingSubgroup G).subtype :=
  ⟨centralizer_le_fittingSubgroup, centralizer_eq_center_of_solvable⟩

/-- grp.nilpotent.fitting-self-centralising.proof-last-term-of-the-derived-series-of-c.
Both forms under either solvability hypothesis, via the four steps above. -/
theorem lastTermOfTheDerivedSeriesOfC (G : Type*) [Group G] :
    let F := fittingSubgroup G
    let C := Subgroup.centralizer (F : Set G)
    let conclusion := C ≤ F ∧ C = (Subgroup.center F).map F.subtype
    (Group.IsSolvable C → conclusion) ∧ (Group.IsSolvable G → conclusion) := by
  -- Mathlib supplies the IsSolvable instance for subgroups.
  exact ⟨fun _ => ⟨centralizer_le_fittingSubgroup_of_solvable,
    centralizer_eq_center_of_solvable⟩, fun _ => fitting_self_centralising⟩

/-- Source: grp.nilpotent.p-core-self-centralising, parts 1 and 2. If every
normal subgroup of order prime to `p` is trivial, the Fitting subgroup is the
`p`-core. In the solvable case the core also contains its centralizer. -/
theorem p_core_self_centralising [Finite G] (p : ℕ) [Fact p.Prime]
    (h : ∀ N : Subgroup G, N.Normal → ¬ p ∣ Nat.card N → N = ⊥) :
    fittingSubgroup G = pCore p G ∧
      (Group.IsSolvable G → Subgroup.centralizer (pCore p G) ≤ pCore p G) := by
  let F := fittingSubgroup G
  let : F.Characteristic := fittingSubgroup_characteristic
  let : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  have hp : p.Prime := Fact.out
  have hF : IsPGroup p F := by
    apply (isPGroup_iff_primeFactors_card_subset hp.ne_zero).mpr
    intro q hq
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have : Fact q.Prime := ⟨hqprime⟩
    rw [hp.primeFactors, Finset.mem_singleton]
    by_contra hqp
    let Q : Sylow q F := default
    let : (Q : Subgroup F).Characteristic := Q.characteristic_of_normal inferInstance
    let N := (Q : Subgroup F).map F.subtype
    obtain ⟨n, hn⟩ := Q.isPGroup.exists_card_eq
    have hcard : Nat.card N = q ^ n := by
      rw [← hn]
      exact Nat.card_congr ((Q : Subgroup F).equivMapOfInjective F.subtype F.subtype_injective).symm.toEquiv
    have hnot : ¬ p ∣ Nat.card N := by
      rw [hcard]
      exact fun hd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp hqprime).mp (hp.dvd_of_dvd_pow hd)).symm
    have hbot : N = ⊥ := h N (by dsimp [N]; infer_instance) hnot
    have hdiv := Q.dvd_card_of_dvd_card (Nat.dvd_of_mem_primeFactors hq)
    have hcard_one : Nat.card N = 1 := by rw [hbot, Subgroup.card_bot]
    rw [hn, ← hcard, hcard_one] at hdiv
    exact hqprime.not_dvd_one hdiv
  let P : Sylow p F := default
  have htop : (P : Subgroup F) = ⊤ := by
    apply top_unique
    exact (hF.of_equiv Subgroup.topEquiv.symm).le_sylow_of_normal P
  have heq : F = pCore p G := by
    rw [← sylow_fittingSubgroup_eq_pCore P, htop]
    exact (Subgroup.map_top F.subtype).trans F.range_subtype |>.symm
  refine ⟨heq, fun hsolvable ↦ ?_⟩
  let : Group.IsSolvable G := hsolvable
  rw [← heq]
  exact centralizer_le_fittingSubgroup

/-- quoted result: grp.series.minimal-normal-subgroup-exists, part 1. -/
theorem minimalNormalBelow [Finite G] (N : Subgroup G) (hn : N.Normal) (hne : N ≠ ⊥) :
    ∃ M : Subgroup G, M ≤ N ∧ M.Normal ∧ M ≠ ⊥ ∧
      ∀ K : Subgroup G, K.Normal → K ≤ M → K = ⊥ ∨ K = M := by
  let S := {M : Subgroup G | M ≤ N ∧ M.Normal ∧ M ≠ ⊥}
  obtain ⟨M, ⟨hle, hnorm, hne'⟩, hmin⟩ :=
    WellFoundedLT.exists_minimal inferInstance S ⟨N, le_rfl, hn, hne⟩
  refine ⟨M, hle, hnorm, hne', fun K hk hkm => or_iff_not_imp_left.mpr fun h => ?_⟩
  exact le_antisymm hkm (hmin ⟨hkm.trans hle, hk, h⟩ hkm)

/-- quoted result: grp.solvable.minimal-normal-elementary-abelian.
Only commutativity and prime-power order are needed here. -/
theorem minimalNormalOfSolvable [Finite G] [Group.IsSolvable G] (M : Subgroup G)
    (hn : M.Normal) (hne : M ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ M → K = ⊥ ∨ K = M) :
    IsMulCommutative M ∧ ∃ q a : ℕ, q.Prime ∧ Nat.card M = q ^ a ∧ 0 < a := by
  have lt := Group.IsSolvable.commutator_lt_of_ne_bot hne
  have comm := (hmin _ inferInstance lt.le).resolve_right lt.ne
  have ab := Subgroup.le_centralizer_iff_isMulCommutative.mp
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp comm)
  have size := M.one_lt_card_iff_ne_bot.mpr hne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt size)
  let : Fact q.Prime := ⟨hq⟩
  let P : Sylow q M := default
  let : (P : Subgroup M).Characteristic := P.characteristic_of_normal inferInstance
  let K := (P : Subgroup M).map M.subtype
  have eq : K = M := by
    rcases hmin K (by unfold K; infer_instance) (by rintro _ ⟨x, _, rfl⟩; exact x.property)
      with hb | he
    · have hcard := Nat.card_congr
        ((P : Subgroup M).equivMapOfInjective M.subtype M.subtype_injective).toEquiv
      change Nat.card P = Nat.card K at hcard
      rw [hb, Subgroup.card_bot] at hcard
      exact (hq.not_dvd_one (hcard ▸ P.dvd_card_of_dvd_card hd)).elim
    exact he
  have pg : IsPGroup q K := P.isPGroup.map _
  rw [eq] at pg
  obtain ⟨a, ha⟩ := pg.exists_card_eq
  exact ⟨ab, q, a, hq, ha, Nat.pos_of_ne_zero fun h => by simp [ha, h] at size⟩

/-- quoted result: grp.nilpotent.fitting-as-product-of-p-cores, order form. -/
private theorem fittingCard [Finite G] :
    Nat.card (fittingSubgroup G) =
      ∏ q : (Nat.card (fittingSubgroup G)).primeFactors, Nat.card (pCore q G) := by
  exact (Nat.card_congr (fittingSubgroup_product_pCores (G := G)).toEquiv).symm.trans Nat.card_pi

/-- grp.sylow.p-core via grp.nilpotent.fitting-as-product-of-p-cores. -/
private theorem coreFacts [Finite G] (q : ℕ) [Fact q.Prime] :
    (pCore q G).Normal ∧ IsPGroup q (pCore q G) ∧ pCore q G ≤ fittingSubgroup G := by
  let F := fittingSubgroup G
  let : F.Characteristic := fittingSubgroup_characteristic
  let : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  let Q : Sylow q F := default
  let : (Q : Subgroup F).Characteristic := Q.characteristic_of_normal inferInstance
  rw [← sylow_fittingSubgroup_eq_pCore Q]
  exact ⟨inferInstance, Q.isPGroup.map _, by rintro _ ⟨x, _, rfl⟩; exact x.property⟩

/-- grp.cosets.lagrange applied inside a subgroup. -/
private theorem dividesInside [Finite G] {M N : Subgroup G} (h : M ≤ N) :
    Nat.card M ∣ Nat.card N := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact (Cosets.Statements.Lagrange.lagrange _).2.2.2.2.1

/-- grp.nilpotent.p-core-self-centralising.proof-only-one-p-core-survives.
Parts 1–3, including the equivalence in the solvable case. -/
theorem onlyOnePCoreSurvives [Finite G] (p : ℕ) [Fact p.Prime] :
    let star := ∀ N : Subgroup G, N.Normal → ¬ p ∣ Nat.card N → N = ⊥
    (star → fittingSubgroup G = pCore p G) ∧
    (star → Group.IsSolvable G → Subgroup.centralizer (pCore p G) ≤ pCore p G) ∧
    (Group.IsSolvable G → IsPGroup p (fittingSubgroup G) → star) ∧
    (Group.IsSolvable G → (star ↔ fittingSubgroup G = pCore p G)) := by
  classical
  intro star
  have hp : p.Prime := Fact.out
  have facts := coreFacts (G := G) p
  -- kill-the-other-cores
  have kill : star → fittingSubgroup G = pCore p G := by
    intro h
    have other (q : ℕ) (hq : q.Prime) (ne : q ≠ p) : pCore q G = ⊥ := by
      let : Fact q.Prime := ⟨hq⟩
      obtain ⟨hn, hg, _⟩ := coreFacts (G := G) q
      obtain ⟨a, ha⟩ := hg.exists_card_eq
      apply h _ hn
      rw [ha]
      exact fun hd => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)).symm
    by_cases hd : p ∣ Nat.card G
    · symm
      apply Subgroup.eq_of_le_of_card_ge facts.2.2
      rw [fittingCard]
      let S := (Nat.card (fittingSubgroup G)).primeFactors
      by_cases hs : p ∈ S
      · rw [Fintype.prod_eq_single (⟨p, hs⟩ : S)]
        intro q hq
        rw [other q (Nat.prime_of_mem_primeFactors q.property)
          (fun e => hq (Subtype.ext e)), Subgroup.card_bot]
      · rw [Finset.prod_eq_one]
        · exact Nat.card_pos
        intro q _
        rw [other q (Nat.prime_of_mem_primeFactors q.property)
          (fun e => hs (e ▸ q.property)), Subgroup.card_bot]
    · have trivial := h ⊤ inferInstance (by rwa [Subgroup.card_top])
      exact le_antisymm (le_top.trans (trivial.le.trans bot_le)) facts.2.2
  -- centraliser
  have central : star → Group.IsSolvable G → Subgroup.centralizer (pCore p G) ≤ pCore p G := by
    intro h hs
    rw [← kill h]
    exact fitting_self_centralising.1
  -- converse
  have converse : Group.IsSolvable G → IsPGroup p (fittingSubgroup G) → star := by
    intro hs hf N hn hnd
    by_contra hne
    obtain ⟨M, hmn, hm, hme, hmin⟩ := minimalNormalBelow N hn hne
    obtain ⟨ab, q, a, hq, ha, pos⟩ := minimalNormalOfSolvable M hm hme hmin
    have hd : q ∣ Nat.card M := ha.symm ▸ dvd_pow_self q pos.ne'
    have ne : q ≠ p := fun e => hnd (e ▸ hd.trans (dividesInside hmn))
    have hmf := le_fittingSubgroup M hm (by infer_instance)
    obtain ⟨b, hb⟩ := hf.exists_card_eq
    have d := hd.trans (dividesInside hmf)
    rw [hb] at d
    exact ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow d))
  exact ⟨kill, central, converse, fun hs => ⟨kill, fun e => converse hs (e.symm ▸ facts.2.1)⟩⟩

/-- Source: grp.nilpotent.quotient-by-fitting-embeds, parts 1 and 2. Conjugation
on the Fitting subgroup is trivial exactly on its centre, and inner exactly on
the Fitting subgroup itself. -/
theorem conjugation_on_fittingSubgroup [Group.IsSolvable G] (g : G) :
    ((∀ x ∈ fittingSubgroup G, g * x * g⁻¹ = x) ↔
      g ∈ (Subgroup.center (fittingSubgroup G)).map (fittingSubgroup G).subtype) ∧
    ((∃ f ∈ fittingSubgroup G, ∀ x ∈ fittingSubgroup G,
      g * x * g⁻¹ = f * x * f⁻¹) ↔ g ∈ fittingSubgroup G) := by
  constructor
  · rw [← (fitting_self_centralising (G := G)).2, Subgroup.mem_centralizer_iff]
    simp only [SetLike.mem_coe, mul_inv_eq_iff_eq_mul]
    exact ⟨fun h x hx ↦ (h x hx).symm, fun h x hx ↦ (h x hx).symm⟩
  · constructor
    · rintro ⟨f, hf, heq⟩
      have hcentral : f⁻¹ * g ∈ Subgroup.centralizer (fittingSubgroup G : Set G) := by
        apply Subgroup.mem_centralizer_iff.mpr
        intro x hx
        have h := heq x hx
        calc
          x * (f⁻¹ * g) = f⁻¹ * (f * x * f⁻¹) * g := by group
          _ = f⁻¹ * (g * x * g⁻¹) * g := by rw [h]
          _ = (f⁻¹ * g) * x := by group
      have hm := (fittingSubgroup G).mul_mem hf (centralizer_le_fittingSubgroup hcentral)
      simpa [← mul_assoc] using hm
    · intro hg
      exact ⟨g, hg, fun _ _ ↦ rfl⟩

/-- Source: grp.nilpotent.fitting-of-frattini-free, part 1. The Fitting subgroup
of a finite group with trivial Frattini subgroup is abelian. -/
theorem fitting_of_frattini_free [Finite G] (hPhi : frattini G = ⊥) :
    IsMulCommutative (fittingSubgroup G) := by
  let F := fittingSubgroup G
  let : F.Characteristic := fittingSubgroup_characteristic
  let : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  have hcomm : commutator F ≤ frattini F := by
    refine le_iInf fun M ↦ le_iInf fun hM ↦ ?_
    let : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
      Group.normalizerCondition_of_isNilpotent hM
    have hprime := (M.isCoatom_iff_index_prime.mp hM)
    rw [Subgroup.index_eq_card] at hprime
    let : Fact (Nat.card (F ⧸ M)).Prime := ⟨hprime⟩
    let : IsCyclic (F ⧸ M) := isCyclic_of_prime_card rfl
    simpa using Group.Abelianization.commutator_le_ker (QuotientGroup.mk' M)
  let A := (frattini F).map F.subtype
  let : A.Normal := by dsimp [A]; infer_instance
  have hA : A ≤ frattini G := by
    refine le_iInf fun M ↦ le_iInf fun hM ↦ ?_
    by_contra hle
    have hs : M ⊔ A = ⊤ := hM.2 _
      (lt_of_le_not_ge le_sup_left fun h ↦ hle (le_sup_right.trans h))
    have hsub : M.comap F.subtype ⊔ frattini F = ⊤ := by
      apply top_unique
      intro x _
      have hx : (x : G) ∈ M ⊔ A := by rw [hs]; exact Subgroup.mem_top _
      obtain ⟨m, hm, a, ha, heq⟩ := Subgroup.mem_sup_of_normal_right.mp hx
      obtain ⟨y, hy, rfl⟩ := ha
      have hmF : m ∈ F := by
        change m * (y : G) = (x : G) at heq
        rw [← mul_inv_cancel_right m (y : G), heq]
        exact F.mul_mem x.property (F.inv_mem y.property)
      exact Subgroup.mem_sup_of_normal_right.mpr
        ⟨⟨m, hmF⟩, hm, y, hy, Subtype.ext heq⟩
    have htop := frattini_nongenerating hsub
    apply hle
    rintro a ⟨y, _, rfl⟩
    change y ∈ M.comap F.subtype
    rw [htop]
    exact Subgroup.mem_top _
  have hbot : commutator F ≤ ⊥ := by
    intro x hx
    have hxG := hA (show (x : G) ∈ A from ⟨x, hcomm hx, rfl⟩)
    rw [hPhi, Subgroup.mem_bot] at hxG
    rw [Subgroup.mem_bot]
    exact Subtype.ext hxG
  exact (commutator_eq_bot_iff F).mp (bot_unique hbot)

/-- Source: grp.nilpotent.fitting-centralises-chief-factors, part 1. The Fitting
subgroup centralizes a minimal normal subgroup, which either meets it trivially
or lies in its centre. -/
theorem fitting_centralises_minimal_normal [Finite G] (N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    fittingSubgroup G ≤ Subgroup.centralizer (N : Set G) ∧
      (N ⊓ fittingSubgroup G = ⊥ ∨
        N ≤ (Subgroup.center (fittingSubgroup G)).map (fittingSubgroup G).subtype) := by
  let F := fittingSubgroup G
  let : F.Characteristic := fittingSubgroup_characteristic
  let : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  change F ≤ Subgroup.centralizer (N : Set G) ∧
    (N ⊓ F = ⊥ ∨ N ≤ (Subgroup.center F).map F.subtype)
  by_cases h : N ⊓ F = ⊥
  · have hd : Disjoint N F := disjoint_iff_inf_le.mpr h.le
    have hc := Subgroup.commutator_eq_bot_of_disjoint hd
    exact ⟨Subgroup.le_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc), Or.inl h⟩
  have hNF : N ≤ F := by
    rcases hmin (N ⊓ F) inferInstance inf_le_left with hbot | heq
    · exact (h hbot).elim
    · rw [← heq]
      exact inf_le_right
  let L := N.subgroupOf F
  have hmap : L.map F.subtype = N := Subgroup.map_subgroupOf_eq_of_le hNF
  have hL : L ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.map_bot] at hmap
    exact h (by rw [← hmap, bot_inf_eq])
  have : L.Normal := Subgroup.normal_subgroupOf
  have hmeet := Group.IsNilpotent.inf_center_ne_bot_of_normal hL
  let Z := (Subgroup.center F).map F.subtype
  let : Z.Normal := by dsimp [Z]; infer_instance
  have hNZ : N ⊓ Z ≠ ⊥ := by
    intro hbot
    apply hmeet
    apply Subgroup.map_subtype_inj.mp
    rw [Subgroup.map_inf _ _ _ F.subtype_injective, hmap, Subgroup.map_bot]
    exact hbot
  have hle : N ≤ Z := by
    rcases hmin (N ⊓ Z) inferInstance inf_le_left with hbot | heq
    · exact (hNZ hbot).elim
    · rw [← heq]
      exact inf_le_right
  refine ⟨Subgroup.le_centralizer_iff.mp (hle.trans ?_), Or.inr hle⟩
  change (Subgroup.center F).map F.subtype ≤ Subgroup.centralizer (F : Set G)
  rw [← centralizer_inf_eq_center_map]
  exact inf_le_left

open scoped Pointwise

/-- grp.nilpotent.fitting-self-centralising.proof-minimal-normal-subgroup-above-f.
Proof A, via an abelian minimal normal subgroup in the quotient. -/
theorem minimalNormalSubgroupAboveF [Finite G] [Group.IsSolvable G] :
    Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G := by
  let F := fittingSubgroup G
  let C := Subgroup.centralizer (F : Set G)
  let : F.Characteristic := fittingSubgroup_characteristic
  -- normal
  let : C.Normal := by
    obtain ⟨hle, hn⟩ :=
      Cosets.Statements.CentraliserNormalInNormaliser.centraliserNormalInNormaliser F
    have h := (Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp hn
    rw [F.normalizer_eq_top, top_le_iff] at h
    exact Subgroup.normalizer_eq_top_iff.mp h
  by_contra outside
  -- choose: Mathlib correspondence via comap_map_eq_self and map_comap_eq_self_of_surjective.
  let π := QuotientGroup.mk' F
  have sur := QuotientGroup.mk'_surjective F
  have ker : π.ker = F := QuotientGroup.ker_mk' F
  have strict : F < F ⊔ C := lt_of_le_not_ge le_sup_left fun h => outside (le_sup_right.trans h)
  have nonzero : (F ⊔ C).map π ≠ ⊥ := by
    rw [ne_eq, Subgroup.map_eq_bot_iff, ker]
    exact strict.not_ge
  obtain ⟨M, hm, hn, ne, minimal⟩ := minimalNormalBelow _
    (Subgroup.Normal.map inferInstance π sur) nonzero
  let L := M.comap π
  have normalL : L.Normal := hn.comap π
  have below : F < L := by
    have h := (Subgroup.comap_lt_comap_of_surjective sur).mpr (bot_lt_iff_ne_bot.mpr ne)
    exact (show (⊥ : Subgroup (G ⧸ F)).comap π = F from ker) ▸ h
  have above : L ≤ F ⊔ C := (Subgroup.comap_mono (f := π) hm).trans
    (Subgroup.comap_map_eq_self (by rw [ker]; exact le_sup_left)).le
  have image : L.map π = M := Subgroup.map_comap_eq_self_of_surjective sur M
  -- Mathlib supplies solvability of quotients.
  have ab := (minimalNormalOfSolvable M hn ne minimal).1
  -- split: Dedekind's law for the product of sets.
  let B := L ⊓ C
  have split : L = F ⊔ B := by
    apply le_antisymm _ (sup_le below.le inf_le_left)
    intro x hx
    obtain ⟨f, hf, c, hc, eq⟩ := Subgroup.mem_sup_of_normal_right.mp (above hx)
    have law := (Cosets.Statements.DedekindLaw.dedekindLaw L F C below.le).1
    obtain ⟨y, hy, z, hz, e⟩ := Set.mem_mul.mp
      (law.symm ▸ (show x ∈ _ from And.intro (Set.mem_mul.mpr ⟨f,hf,c,hc,eq⟩) hx) :
        x ∈ (F : Set G) * ((C : Set G) ∩ (L : Set G)))
    exact Subgroup.mem_sup_of_normal_right.mpr ⟨y,hy,z,⟨hz.2,hz.1⟩,e⟩
  have normalB : B.Normal := by unfold B; infer_instance
  -- class-two: Mathlib map_commutator and the abelian quotient criterion.
  have derivedL : ⁅L,L⁆ ≤ F := by
    rw [← ker, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, image,
      Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact Subgroup.le_centralizer_iff_isMulCommutative.mpr ab
  have derivedB : ⁅B,B⁆ ≤ F :=
    (Subgroup.commutator_mono inf_le_left inf_le_left).trans derivedL
  have central : ⁅B,B⁆ ≤ Subgroup.centralizer (B : Set G) :=
    Subgroup.le_centralizer_iff.mpr ((show B ≤ C from inf_le_right).trans
      (Subgroup.centralizer_le derivedB))
  have classTwo : B.lowerCentralSeries 2 = ⊥ := by
    let D := commutator B
    have quotient : IsMulCommutative (B ⧸ D) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
    have small := Group.IsNilpotent.nilpotencyClass_le_one_iff.mpr quotient
    refine classTwoOfCentralQuotient B D ?_ small
    unfold D commutator
    rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
    exact central
  -- absorb
  have absorb : B ≤ F := le_fittingSubgroup B normalB
    (Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot classTwo)
  exact below.ne (split.trans (sup_eq_left.mpr absorb)).symm

end Arche.Lessons.Nilpotent.FittingSolvable
