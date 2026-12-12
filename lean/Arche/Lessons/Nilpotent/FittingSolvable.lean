import Arche.Lessons.Nilpotent.Fitting
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Solvable

namespace Arche.Lessons.Nilpotent.FittingSolvable

open Fitting
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Source: grp.nilpotent.fitting-self-centralising, Proof B. A solvable centralizer
of the Fitting subgroup lies in the Fitting subgroup, for arbitrary groups. -/
theorem centralizer_le_fittingSubgroup_of_solvable
    [Group.IsSolvable (Subgroup.centralizer (fittingSubgroup G : Set G))] :
    Subgroup.centralizer (fittingSubgroup G : Set G) ≤ fittingSubgroup G := by
  classical
  let F := fittingSubgroup G
  let C := Subgroup.centralizer (F : Set G)
  let : F.Characteristic := fittingSubgroup_characteristic
  let : C.Normal := Subgroup.normal_centralizer
  let D (n : ℕ) := (Subgroup.derivedSeries C n).map C.subtype
  have hD (n : ℕ) : D n ≤ C := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hzero : D 0 = C := by
    change (Subgroup.derivedSeries C 0).map C.subtype = C
    rw [Subgroup.derivedSeries_zero, Subgroup.map_top, C.range_subtype]
  obtain ⟨n, hn⟩ := (Group.isSolvable_def C).mp inferInstance
  have hvanish : ∃ n, D n ≤ F := ⟨n, by simp [D, hn]⟩
  by_contra hC
  have hpos : Nat.find hvanish ≠ 0 := by
    intro heq
    have := Nat.find_spec hvanish
    rw [heq, hzero] at this
    exact hC this
  let k := Nat.find hvanish - 1
  have hnext : D (k + 1) ≤ F := by
    have heq : k + 1 = Nat.find hvanish := by dsimp [k]; omega
    rw [heq]
    exact Nat.find_spec hvanish
  have hcomm : ⁅D k, D k⁆ ≤ F := by
    simpa only [D, Subgroup.derivedSeries_succ, Subgroup.map_commutator] using hnext
  have hclass : (D k).lowerCentralSeries 2 = ⊥ := by
    rw [show (2 : ℕ) = (0 + 1) + 1 by rfl, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
      Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.le_centralizer_iff]
    exact (hD k).trans (Subgroup.centralizer_le hcomm)
  have hnormal : (D k).Normal := by dsimp [D]; infer_instance
  exact Nat.find_min hvanish (by dsimp [k]; omega)
    (le_fittingSubgroup _ hnormal (Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot hclass))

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

end Arche.Lessons.Nilpotent.FittingSolvable
