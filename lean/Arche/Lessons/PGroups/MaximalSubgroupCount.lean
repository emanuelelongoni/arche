import Arche.Drills.Claims.Dimensions
import Arche.Lessons.PGroups.BurnsideBasis
import Arche.Lessons.PGroups.CyclicByMaximalSubgroups
import Arche.Lessons.PGroups.MaximalSubgroupsHaveIndexP
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# The number of maximal subgroups of a finite `p`-group

Maximal subgroups are the preimages of the hyperplanes of `V = G/Φ(G)`. Two counts of all of them,
and the count of those that contain a given subgroup. `d(G)` is `Group.rank G`, the least number of
generators.
-/

namespace Arche.Lessons.PGroups.MaximalSubgroupCount

open Subgroup Module SubgroupCounts

/-! ### The subgroups of index `p` of an elementary abelian group -/

/-- The product of the Gaussian count in codimension one telescopes. -/
theorem telescope (q k : ℕ) :
    (q - 1) * ∏ i ∈ Finset.range k, (q ^ (k + 1) - q ^ i) =
      (q ^ (k + 1) - 1) * ∏ i ∈ Finset.range k, (q ^ k - q ^ i) := by
  rcases k with _ | m
  · simp
  · have e (i : ℕ) : q ^ (m + 1 + 1) - q ^ (i + 1) = q * (q ^ (m + 1) - q ^ i) := by
      rw [Nat.mul_sub, ← pow_succ', ← pow_succ']
    have l : q ^ (m + 1) - q ^ m = q ^ m * (q - 1) := by rw [Nat.mul_sub, pow_succ, mul_one]
    rw [Finset.prod_range_succ', Finset.prod_range_succ]
    simp only [e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, pow_zero]
    rw [l]; ring

/-- The hyperplanes of a space of dimension `e` over the field with `p` elements, as the case of
codimension one of the count of all subspaces: `(p - 1) N = p^e - 1`. -/
theorem card_hyperplanes {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] :
    (p - 1) * Nat.card {W : Submodule (ZMod p) V // finrank (ZMod p) W + 1 = finrank (ZMod p) V} + 1
      = p ^ finrank (ZMod p) V := by
  rcases h : finrank (ZMod p) V with _ | k
  · simp
  · have c := Arche.Drills.Claims.Dimensions.count_subspaces (K := ZMod p) (V := V) (k := k)
      (by omega)
    rw [h, ZMod.card, Fin.prod_univ_eq_prod_range (fun i => p ^ k - p ^ i),
      Fin.prod_univ_eq_prod_range (fun i => p ^ (k + 1) - p ^ i)] at c
    have t := telescope p k
    rw [← c, ← mul_assoc] at t
    have pos : 0 < ∏ i ∈ Finset.range k, (p ^ k - p ^ i) := Finset.prod_pos fun i hi =>
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp.out.one_lt (Finset.mem_range.1 hi))
    have t := Nat.eq_of_mul_eq_mul_right pos t
    simp only [add_left_inj]
    rw [t]
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)

/-- In a finite vector space over the field with `p` elements the subgroups of index `p` are the
hyperplanes. -/
theorem index_iff {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] (W : Submodule (ZMod p) V) :
    W.toAddSubgroup.index = p ↔ finrank (ZMod p) W + 1 = finrank (ZMod p) V := by
  have e := W.toAddSubgroup.card_mul_index
  have c1 : Nat.card W.toAddSubgroup = p ^ finrank (ZMod p) W := by
    have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)
    rwa [Nat.card_zmod] at this
  have c2 : Nat.card V = p ^ finrank (ZMod p) V := by
    have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rwa [Nat.card_zmod] at this
  rw [c1, c2] at e
  constructor
  · intro h
    rw [h, ← pow_succ] at e
    exact Nat.pow_right_injective hp.out.two_le e
  · intro h
    rw [← h, pow_succ] at e
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) e

/-- An elementary abelian group of order `p^e` has `(p^e - 1)/(p - 1)` subgroups of index `p`. -/
theorem card_index {p : ℕ} [hp : Fact p.Prime] {A : Type*} [Group A] [Finite A]
    (hc : ∀ x y : A, x * y = y * x) (h : ∀ a : A, a ^ p = 1) {e : ℕ} (hA : Nat.card A = p ^ e) :
    (p - 1) * Nat.card {U : Subgroup A // U.index = p} + 1 = p ^ e := by
  let _ : CommGroup A := { ‹Group A› with mul_comm := hc }
  let _ : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (n := p) h
  let E : Subgroup A ≃o Submodule (ZMod p) (Additive A) :=
    Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule p)
  have c := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive A)
  rw [Nat.card_zmod] at c
  have dim : finrank (ZMod p) (Additive A) = e :=
    Nat.pow_right_injective hp.out.two_le (c.symm.trans hA)
  have hh := card_hyperplanes (p := p) (V := Additive A)
  rw [dim] at hh
  rw [← hh, Nat.card_congr (E.toEquiv.subtypeEquiv fun U => ?_)]
  rw [← dim]
  exact index_iff (E U)

/-- From `(p - 1) N + 1 = p^e` to the other forms of the count. -/
theorem forms_of_count {p N e : ℕ} (hp : p.Prime) (h : (p - 1) * N + 1 = p ^ e) :
    N = (p ^ e - 1) / (p - 1) ∧ N = ∑ i ∈ Finset.range e, p ^ i ∧ (1 ≤ e → N ≡ 1 [MOD p]) ∧
      (e = 0 → N = 0) := by
  have h1 : N = (p ^ e - 1) / (p - 1) := by
    rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]
  have h2 : N = ∑ i ∈ Finset.range e, p ^ i := h1.trans (Nat.geomSum_eq hp.two_le e).symm
  refine ⟨h1, h2, fun he => ?_, fun he => by rw [h2, he]; simp⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [h2, Finset.sum_range_succ', pow_zero]
  have : p ∣ ∑ i ∈ Finset.range m, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
  exact (Nat.modEq_zero_iff_dvd.2 this).add_right 1

/-! ### The theorem -/

section Claim

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- The theorem on the maximal subgroups of a finite `p`-group. `V = G/Φ(G)` is a vector space over
the field with `p` elements, `π` the projection, and a hyperplane is a subspace of dimension one less
than `V`. -/
def Claim (hG : IsPGroup p G) : Prop :=
  letI := FrattiniQuotient.commGroup hG
  letI := FrattiniQuotient.module hG
  let V := Additive (G ⧸ frattini G)
  let π : G → V := fun g => Additive.ofMul (g : G ⧸ frattini G)
  let d := Group.rank G
  let Hyperplane : Submodule (ZMod p) V → Prop :=
    fun W => finrank (ZMod p) W + 1 = finrank (ZMod p) V
  let N := Nat.card {M : Subgroup G // IsCoatom M}
  finrank (ZMod p) V = d ∧
  (∃ f : {M : Subgroup G // IsCoatom M} ≃ {W : Submodule (ZMod p) V // Hyperplane W},
    (∀ M, ((f M : Submodule (ZMod p) V) : Set V) = π '' M) ∧
    ∀ W, ((f.symm W : Subgroup G) : Set G) = π ⁻¹' W) ∧
  (N = (p ^ d - 1) / (p - 1) ∧ N = ∑ i ∈ Finset.range d, p ^ i) ∧
  (1 ≤ d → N ≡ 1 [MOD p]) ∧ (d = 0 ↔ Subsingleton G) ∧ (d = 0 → N = 0)

theorem frattini_quotient_comm (hG : IsPGroup p G) (x y : G ⧸ frattini G) : x * y = y * x :=
  (FrattiniQuotient.commGroup hG).mul_comm x y

theorem frattini_quotient_pow (hG : IsPGroup p G) (x : G ⧸ frattini G) : x ^ p = 1 := by
  induction x using QuotientGroup.induction_on with | H g =>
  exact (QuotientGroup.eq_one_iff (g ^ p)).2 (FrattiniQuotient.pow_mem_frattini hG g)

/-- `|V| = p^d`. -/
theorem card_quotient (hG : IsPGroup p G) : Nat.card (G ⧸ frattini G) = p ^ Group.rank G := by
  rw [← index_eq_card, AutOnFrattiniQuotient.index_eq hG]

/-- The theorem follows from the correspondence with the subgroups of index `p` of `V` and the
count. -/
theorem claim_of (hG : IsPGroup p G)
    (h1 : ∀ M : Subgroup G, IsCoatom M → (M.map (QuotientGroup.mk' (frattini G))).index = p ∧
      (M.map (QuotientGroup.mk' (frattini G))).comap (QuotientGroup.mk' (frattini G)) = M)
    (h2 : ∀ U : Subgroup (G ⧸ frattini G), U.index = p →
      IsCoatom (U.comap (QuotientGroup.mk' (frattini G))))
    (h3 : (p - 1) * Nat.card {M : Subgroup G // IsCoatom M} + 1 = p ^ Group.rank G) : Claim hG := by
  let _ := FrattiniQuotient.commGroup hG
  let _ := FrattiniQuotient.module hG
  have hs := QuotientGroup.mk'_surjective (frattini G)
  let E : Subgroup (G ⧸ frattini G) ≃o Submodule (ZMod p) (Additive (G ⧸ frattini G)) :=
    Subgroup.toAddSubgroup.trans (AddSubgroup.toZModSubmodule p)
  have ix (U : Subgroup (G ⧸ frattini G)) : U.index = p ↔
      finrank (ZMod p) (E U) + 1 = finrank (ZMod p) (Additive (G ⧸ frattini G)) := index_iff (E U)
  have c := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive (G ⧸ frattini G))
  rw [Nat.card_zmod] at c
  obtain ⟨c1, c2, c3, c4⟩ := forms_of_count hp.out h3
  refine ⟨Nat.pow_right_injective hp.out.two_le (c.symm.trans (card_quotient hG)),
    ⟨{ toFun := fun M => ⟨E (M.1.map (QuotientGroup.mk' (frattini G))), (ix _).1 (h1 _ M.2).1⟩
       invFun := fun W => ⟨(E.symm W.1).comap (QuotientGroup.mk' (frattini G)),
         h2 _ ((ix _).2 (by rw [E.apply_symm_apply]; exact W.2))⟩
       left_inv := fun M => Subtype.ext (by
         change (E.symm (E _)).comap _ = _
         rw [E.symm_apply_apply]; exact (h1 _ M.2).2)
       right_inv := fun W => Subtype.ext (by
         change E ((((E.symm W.1).comap _)).map _) = _
         rw [map_comap_eq_self_of_surjective hs, E.apply_symm_apply]) },
      fun M => rfl, fun W => rfl⟩, ⟨c1, c2⟩, c3, ?_, c4⟩
  rw [Group.rank_eq_zero_iff]

omit [Finite G] in
/-- A maximal subgroup contains `Φ(G)`, so it is the preimage of its image. -/
theorem comap_map {M : Subgroup G} (hM : IsCoatom M) :
    (M.map (QuotientGroup.mk' (frattini G))).comap (QuotientGroup.mk' (frattini G)) = M :=
  comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact frattini_le_coatom hM)

/-- The maximal subgroups are the preimages of the subgroups of index `p` of `V`, by the
correspondence theorem. -/
theorem correspondence (hG : IsPGroup p G) :
    (∀ M : Subgroup G, IsCoatom M → (M.map (QuotientGroup.mk' (frattini G))).index = p) ∧
    ∀ U : Subgroup (G ⧸ frattini G), U.index = p →
      IsCoatom (U.comap (QuotientGroup.mk' (frattini G))) := by
  have hs := QuotientGroup.mk'_surjective (frattini G)
  constructor
  · intro M hM
    -- the index is preserved, and a maximal subgroup has index `p`
    have : Nontrivial G := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hM.1 (Subsingleton.elim _ _)
    rw [index_map_eq M hs (by rw [QuotientGroup.ker_mk']; exact frattini_le_coatom hM)]
    exact ((MaximalSubgroupsHaveIndexP.normaliser_of_a_maximal_subgroup hG).2.1 M).1 hM
  · intro U hU
    exact MaximalSubgroupsHaveIndexP.maximal_of_index hp.out
      (by rw [index_comap_of_surjective _ hs, hU])

/-- `grp.pgroups.maximal-subgroup-count.proof-hyperplanes-of-the-frattini-quotient`. The
correspondence theorem, then the count of the hyperplanes of `V`. -/
theorem hyperplanes_of_the_frattini_quotient (hG : IsPGroup p G) : Claim hG := by
  obtain ⟨h1, h2⟩ := correspondence hG
  have hs := QuotientGroup.mk'_surjective (frattini G)
  refine claim_of hG (fun M hM => ⟨h1 M hM, comap_map hM⟩) h2 ?_
  rw [← card_index (frattini_quotient_comm hG) (frattini_quotient_pow hG) (card_quotient hG)]
  congr 2
  exact Nat.card_congr
    { toFun := fun M => ⟨_, h1 _ M.2⟩
      invFun := fun U => ⟨_, h2 _ U.2⟩
      left_inv := fun M => Subtype.ext (comap_map M.2)
      right_inv := fun U => Subtype.ext (map_comap_eq_self_of_surjective hs _) }

/-! ### The count of the surjections onto `C_p` -/

omit [Finite G] in
/-- If `f : G → C_p` is not trivial, the maps with the same kernel are the `α ∘ f` for the `p - 1`
automorphisms `α` of `C_p`. -/
theorem card_same_kernel {f : G →* Multiplicative (ZMod p)} (hf : f ≠ 1) :
    Nat.card {g : G →* Multiplicative (ZMod p) // g ≠ 1 ∧ g.ker = f.ker} = p - 1 := by
  have cardC : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  -- a map that is not trivial is onto
  have onto {g : G →* Multiplicative (ZMod p)} (hg : g ≠ 1) : Function.Surjective g := by
    have h := Subgroup.index_ker g
    rw [index_ker hg] at h
    exact MonoidHom.range_eq_top.1 (card_eq_iff_eq_top _ |>.1 (h.symm.trans cardC.symm))
  let F (α : MulAut (Multiplicative (ZMod p))) :
      {g : G →* Multiplicative (ZMod p) // g ≠ 1 ∧ g.ker = f.ker} :=
    ⟨α.toMonoidHom.comp f, fun h => hf (MonoidHom.ext fun x =>
      α.injective ((DFunLike.congr_fun h x).trans (map_one α).symm)), by
      ext x; exact map_eq_one_iff α α.injective⟩
  have hF : Function.Bijective F := by
    constructor
    · intro α β h
      refine MulEquiv.ext fun c => ?_
      obtain ⟨x, rfl⟩ := onto hf c
      exact DFunLike.congr_fun (congrArg Subtype.val h) x
    · rintro ⟨g, hg, e⟩
      -- the isomorphisms `G/M ≃ C_p` that `f` and `g` induce
      let α : MulAut (Multiplicative (ZMod p)) :=
        (QuotientGroup.quotientKerEquivOfSurjective f (onto hf)).symm.trans
          ((QuotientGroup.quotientMulEquivOfEq e.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective g (onto hg)))
      refine ⟨α, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
      have : (QuotientGroup.quotientKerEquivOfSurjective f (onto hf)).symm (f x) =
          (x : G ⧸ f.ker) := (MulEquiv.symm_apply_eq _).2 rfl
      change (QuotientGroup.quotientKerEquivOfSurjective g (onto hg))
        ((QuotientGroup.quotientMulEquivOfEq e.symm)
          ((QuotientGroup.quotientKerEquivOfSurjective f (onto hf)).symm (f x))) = g x
      rw [this]; rfl
  rw [← Nat.card_congr (Equiv.ofBijective F hF), IsCyclic.card_mulAut, cardC,
    Nat.totient_prime hp.out]

/-- `grp.pgroups.maximal-subgroup-count.proof-count-surjections-onto-c-p`. The maximal subgroups are
the kernels of the `p^d - 1` surjections onto `C_p`, and each is the kernel of `p - 1` of them. -/
theorem count_surjections_onto_c_p (hG : IsPGroup p G) : Claim hG := by
  have hs := QuotientGroup.mk'_surjective (frattini G)
  have hV : IsPGroup p (G ⧸ frattini G) := hG.to_quotient _
  refine claim_of hG (fun M hM => ⟨?_, comap_map hM⟩) (fun U hU => ?_) ?_
  · -- `M` is the kernel of `f = f' ∘ π`, and `M/Φ(G)` that of the form `f'`
    obtain ⟨f, hf, rfl⟩ := exists_ker hG hM
    have le : frattini G ≤ f.ker := frattini_le_coatom hM
    let f' : G ⧸ frattini G →* Multiplicative (ZMod p) := QuotientGroup.lift _ f le
    have hf' : f' ≠ 1 := fun h => hf (MonoidHom.ext fun x => DFunLike.congr_fun h (x : G ⧸ _))
    have e : f.ker.map (QuotientGroup.mk' (frattini G)) = f'.ker := by
      rw [← map_comap_eq_self_of_surjective hs f'.ker]; rfl
    rw [e, index_ker hf']
  · -- a hyperplane is the kernel of a form `f'`, and its preimage that of `f' ∘ π`
    obtain ⟨f', hf', rfl⟩ := exists_ker hV (MaximalSubgroupsHaveIndexP.maximal_of_index hp.out hU)
    exact isCoatom_ker (f := f'.comp (QuotientGroup.mk' (frattini G))) fun h => hf'
      (MonoidHom.ext fun v => by obtain ⟨g, rfl⟩ := hs v; exact DFunLike.congr_fun h g)
  · -- sort the surjections by their kernel
    have := Fintype.ofFinite {M : Subgroup G // IsCoatom M}
    let e : {f : G →* Multiplicative (ZMod p) // f ≠ 1} ≃
        Σ M : {M : Subgroup G // IsCoatom M},
          {f : G →* Multiplicative (ZMod p) // f ≠ 1 ∧ f.ker = M} :=
      { toFun := fun f => ⟨⟨f.1.ker, isCoatom_ker f.2⟩, f.1, f.2, rfl⟩
        invFun := fun z => ⟨z.2.1, z.2.2.1⟩
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨M, hM⟩, f, hf, h⟩
          have h' : f.ker = M := h
          subst h'
          rfl }
    have fib (M : {M : Subgroup G // IsCoatom M}) :
        Nat.card {f : G →* Multiplicative (ZMod p) // f ≠ 1 ∧ f.ker = M} = p - 1 := by
      obtain ⟨f, hf, e⟩ := exists_ker hG M.2
      rw [← e, card_same_kernel hf]
    have total := Nat.card_congr e
    rw [Nat.card_sigma, Finset.sum_congr rfl fun M _ => fib M, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm] at total
    -- there are `p^d` homomorphisms, one of them trivial
    have all := Set.ncard_add_ncard_compl ({1} : Set (G →* Multiplicative (ZMod p)))
    rw [Set.ncard_singleton, CyclicByMaximalSubgroups.card_forms hG] at all
    have : Nat.card {f : G →* Multiplicative (ZMod p) // f ≠ 1} =
      ({1}ᶜ : Set (G →* Multiplicative (ZMod p))).ncard := rfl
    rw [← total, this, ← all, add_comm]

/-! ### The maximal subgroups that contain a given subgroup -/

/-- `grp.pgroups.maximal-subgroups-containing-a-subgroup.proof-hyperplanes-containing-the-image`. The
image of `H` in `V = G/Φ(G)` is `W = HΦ/Φ`, of order `p^w`. -/
theorem hyperplanes_containing_the_image (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) :
    let Φ := frattini G
    let W : Subgroup (G ⧸ Φ) := (H ⊔ Φ).map (QuotientGroup.mk' Φ)
    let d := Group.rank G
    let N := Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M}
    ((H ⊔ Φ : Subgroup G) : Set G) = {g | ∃ h ∈ H, ∃ z ∈ Φ, h * z = g} ∧
    ∃ w, Nat.card W = p ^ w ∧ w < d ∧
      (N = (p ^ (d - w) - 1) / (p - 1) ∧ N = ∑ i ∈ Finset.range (d - w), p ^ i ∧ N ≡ 1 [MOD p]) ∧
      (∀ M : Subgroup G, IsCoatom M ∧ H ≤ M ↔
        ∃ U : Subgroup (G ⧸ Φ), U.index = p ∧ W ≤ U ∧ M = U.comap (QuotientGroup.mk' Φ)) ∧
      (H = ⊥ → w = 0) := by
  intro Φ W d N
  have hs := QuotientGroup.mk'_surjective Φ
  have hk : (QuotientGroup.mk' Φ).ker = Φ := QuotientGroup.ker_mk' Φ
  obtain ⟨c1, c2⟩ := correspondence hG
  have cV : Nat.card (G ⧸ Φ) = p ^ d := card_quotient hG
  obtain ⟨w, hwd, hw⟩ := (Nat.dvd_prime_pow hp.out).1 (cV ▸ card_subgroup_dvd_card W)
  -- Step 1
  have lt : w < d := by
    refine lt_of_le_of_ne hwd fun e => hH ?_
    have top : W = ⊤ := (card_eq_iff_eq_top W).1 (by rw [hw, e, cV])
    have : H ⊔ Φ = ⊤ := by
      rw [← comap_map_eq_self (f := QuotientGroup.mk' Φ) (H := H ⊔ Φ) (hk.trans_le le_sup_right)]
      change W.comap _ = ⊤
      rw [top, comap_top]
    exact frattini_nongenerating this
  -- Step 2
  have two (M : Subgroup G) : IsCoatom M ∧ H ≤ M ↔
      ∃ U : Subgroup (G ⧸ Φ), U.index = p ∧ W ≤ U ∧ M = U.comap (QuotientGroup.mk' Φ) := by
    constructor
    · rintro ⟨hM, hHM⟩
      exact ⟨M.map (QuotientGroup.mk' Φ), c1 M hM,
        map_mono (sup_le hHM (frattini_le_coatom hM)), (comap_map hM).symm⟩
    · rintro ⟨U, hU, hWU, rfl⟩
      exact ⟨c2 U hU, le_sup_left.trans (map_le_iff_le_comap.1 hWU)⟩
  have e2 : N = Nat.card {U : Subgroup (G ⧸ Φ) // U.index = p ∧ W ≤ U} := by
    refine (Nat.card_congr (Equiv.ofBijective (fun U : {U : Subgroup (G ⧸ Φ) // U.index = p ∧ W ≤ U}
      => (⟨U.1.comap (QuotientGroup.mk' Φ), (two _).2 ⟨U.1, U.2.1, U.2.2, rfl⟩⟩ :
        {M : Subgroup G // IsCoatom M ∧ H ≤ M})) ⟨fun U U' h => ?_, fun M => ?_⟩)).symm
    · exact Subtype.ext (comap_injective hs (congrArg Subtype.val h))
    · obtain ⟨U, h1, h2, h3⟩ := (two M.1).1 M.2
      exact ⟨⟨U, h1, h2⟩, Subtype.ext h3.symm⟩
  -- Step 3: the correspondence for `V → V/W`
  have comm := frattini_quotient_comm hG
  have nW : W.Normal := ⟨fun a ha g => by rw [comm g a, mul_inv_cancel_right]; exact ha⟩
  have ht := QuotientGroup.mk'_surjective W
  have hl : (QuotientGroup.mk' W).ker = W := QuotientGroup.ker_mk' W
  have e3 : Nat.card {U : Subgroup (G ⧸ Φ) // U.index = p ∧ W ≤ U} =
      Nat.card {U : Subgroup ((G ⧸ Φ) ⧸ W) // U.index = p} := Nat.card_congr
    { toFun := fun U => ⟨U.1.map (QuotientGroup.mk' W), by
        rw [index_map_eq _ ht (hl.trans_le U.2.2), U.2.1]⟩
      invFun := fun U => ⟨U.1.comap (QuotientGroup.mk' W), by
        rw [index_comap_of_surjective _ ht, U.2], hl.symm.trans_le (ker_le_comap _ _)⟩
      left_inv := fun U => Subtype.ext (comap_map_eq_self (hl.trans_le U.2.2))
      right_inv := fun U => Subtype.ext (map_comap_eq_self_of_surjective ht _) }
  have cQ : Nat.card ((G ⧸ Φ) ⧸ W) = p ^ (d - w) := by
    have h := W.card_eq_card_quotient_mul_card_subgroup
    rw [cV, hw, ← Nat.sub_add_cancel lt.le, pow_add] at h
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) h).symm
  have count := card_index (A := (G ⧸ Φ) ⧸ W) (p := p)
    (fun a b => by
      obtain ⟨a, rfl⟩ := ht a
      obtain ⟨b, rfl⟩ := ht b
      rw [← map_mul, comm, map_mul])
    (fun a => by
      obtain ⟨a, rfl⟩ := ht a
      rw [← map_pow, frattini_quotient_pow hG, map_one]) cQ
  rw [← e3, ← e2] at count
  obtain ⟨f1, f2, f3, -⟩ := forms_of_count hp.out count
  refine ⟨?_, w, hw, lt, ⟨f1, f2, f3 (by omega)⟩, two, fun h => ?_⟩
  · rw [mul_normal]; ext g; simp [Set.mem_mul]
  · have : W = ⊥ := by
      change (H ⊔ Φ).map _ = ⊥
      rw [h, bot_sup_eq, Subgroup.map_eq_bot_iff, hk]
    rw [this, card_bot] at hw
    exact (Nat.pow_eq_one.1 hw.symm).resolve_left hp.out.one_lt.ne'

end Claim

end Arche.Lessons.PGroups.MaximalSubgroupCount
