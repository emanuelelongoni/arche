import Arche.Lessons.SolvableGrowth.Factors
import Arche.Lessons.Cosets.Poincare

/-!
Steps 6 and 7 of the proof of `grp.geometric.polynomial-growth`, and the parts (a) and (b).
-/

noncomputable section

namespace Arche.Lessons.SolvableGrowth.MilnorWolf

open Shared Kernels Factors Subgroup
open Arche.Lessons.LieRings.Filtration
open scoped commutatorElement

universe u
variable {G : Type u} [Group G]

/-! ### Step 6 -/

/-- A finitely generated virtually nilpotent group `N` has a nilpotent subgroup of finite index that
all automorphisms preserve: the intersection of the finitely many subgroups of index `r`. -/
lemma exists_characteristic {N : Type*} [Group N] [hN : Group.FG N] (h : VirtuallyNilpotent N) :
    ∃ K : Subgroup N, K.Characteristic ∧ K.FiniteIndex ∧ Group.IsNilpotent K := by
  obtain ⟨H, hH, hn⟩ := h
  set r := H.index with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero hH.index_ne_zero
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 hN
  have : Finite S := hSf
  let e := Finite.equivFin S
  have hfin : Finite {K : Subgroup N // K.index = r} :=
    (Cosets.Poincare.exerciseIndexNCount hr0 (fun i => ((e.symm i : S) : N)) (by
      rw [show Set.range (fun i => ((e.symm i : S) : N)) = S by
        rw [Set.range_comp' (Subtype.val) e.symm, e.symm.range_eq_univ, Set.image_univ,
          Subtype.range_coe]]
      exact hS)).1
  let K : Subgroup N := ⨅ K : {K : Subgroup N // K.index = r}, (K : Subgroup N)
  refine ⟨K, characteristic_iff_le_comap.2 fun φ x hx => ?_, ⟨?_⟩, ?_⟩
  · refine mem_iInf.2 fun L => ?_
    have hL : ((L : Subgroup N).comap φ.toMonoidHom).index = r := by
      rw [index_comap_of_surjective _ φ.surjective]; exact L.2
    exact mem_iInf.1 hx ⟨_, hL⟩
  · exact index_iInf_ne_zero fun L => by rw [L.2]; exact hr0.ne'
  · have hle : K ≤ H := iInf_le (fun K : {K : Subgroup N // K.index = r} => (K : Subgroup N)) ⟨H, rfl⟩
    exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe hle)

section
variable (M : Subgroup G) [M.Normal] (u : G)

/-- `M` acts trivially on the factors. -/
lemma ρ_trivial (i : ℕ+) {x : G} (hx : x ∈ M) : ρ M i x = 1 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨y, rfl⟩ := Series.cls_surj v
  rw [ρ_cls]
  refine Series.cls_eq.2 ?_
  have h : ⁅(⟨x, hx⟩ : M), ((y : M))⁻¹⁆ ∈ F M (1 + i) :=
    (lower M).mem_comm (by rw [(lower M).one]; trivial) (inv_mem y.2)
  rw [add_comm] at h
  convert h using 1
  apply Subtype.ext
  simp [commutatorElement_def, MulAut.conjNormal_apply, mul_assoc]

/-- The subgroup of `γ_i(M)` that corresponds to `(τ - 1)^k B_i`, where `τ` is the action of `u`. -/
def X (i : ℕ+) (k : ℕ) : Subgroup G where
  carrier := {x | ∃ (h : x ∈ M) (h' : (⟨x, h⟩ : M) ∈ F M i) (w : B M i),
    (lower M).cls i ⟨⟨x, h⟩, h'⟩ = ((ρ M i u - 1) ^ k) w}
  one_mem' := ⟨one_mem _, one_mem _, 0, by rw [map_zero]; rfl⟩
  mul_mem' := by
    rintro x y ⟨a, a', v, hv⟩ ⟨b, b', w, hw⟩
    exact ⟨mul_mem a b, mul_mem a' b', v + w, by rw [map_add, ← hv, ← hw]; rfl⟩
  inv_mem' := by
    rintro x ⟨a, a', v, hv⟩
    exact ⟨inv_mem a, inv_mem a', -v, by rw [map_neg, ← hv]; rfl⟩

/-- `1 - τ^j` is a multiple of `τ - 1`, for all integers `j`. -/
lemma factor_out (i : ℕ+) (j : ℤ) : ∃ a : Module.End ℤ (B M i),
    1 - ρ M i (u ^ j) = (ρ M i u - 1) * a := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · refine ⟨-∑ k ∈ Finset.range n, ρ M i u ^ k, ?_⟩
    rw [mul_neg, mul_geom_sum, neg_sub, zpow_natCast, map_pow]
  · refine ⟨(∑ k ∈ Finset.range n, ρ M i u ^ k) * ρ M i (u ^ (-(n : ℤ))), ?_⟩
    rw [← mul_assoc, mul_geom_sum, sub_mul, one_mul, ← map_pow, ← map_mul, ← zpow_natCast,
      ← zpow_add, add_neg_cancel, zpow_zero, map_one]

/-- The commutators of `⟨M, u⟩` with one term of the chain lie in the next term. -/
lemma commutator_X (i : ℕ+) (k : ℕ) : ⁅X M u i k, M ⊔ zpowers u⁆ ≤ X M u i (k + 1) := by
  refine commutator_le.2 ?_
  rintro x ⟨h, h', w, hw⟩ g hg
  obtain ⟨y, hy, _, ⟨j, rfl⟩, rfl⟩ := mem_sup_of_normal_left.1 hg
  change ⁅x, y * u ^ j⁆ ∈ _
  set g := y * u ^ j with hgdef
  have hρ : ρ M i g = ρ M i (u ^ j) := by rw [hgdef, map_mul, ρ_trivial M i hy, one_mul]
  -- the commutator is `x · g x⁻¹ g⁻¹`
  let x' : F M i := ⟨⟨x, h⟩, h'⟩
  let z : F M i := ⟨MulAut.conjNormal g ((x'⁻¹ : F M i) : M), conj_mem M g i (x'⁻¹).2⟩
  have hz : (((x' * z : F M i) : M) : G) = ⁅x, g⁆ := by
    change x * ((MulAut.conjNormal g ((x'⁻¹ : F M i) : M) : M) : G) = _
    rw [MulAut.conjNormal_apply, commutatorElement_def]
    change x * (g * x⁻¹ * g⁻¹) = _
    simp only [mul_assoc]
  have hcls : (lower M).cls i (x' * z) = (1 - ρ M i (u ^ j)) ((lower M).cls i x') := by
    have h1 : (lower M).cls i z = ρ M i g (-(lower M).cls i x') := (ρ_cls M i g x'⁻¹).symm
    rw [Series.cls_mul, h1, map_neg, hρ, ← sub_eq_add_neg]; rfl
  obtain ⟨a, ha⟩ := factor_out M u i j
  have hc : Commute (1 - ρ M i (u ^ j)) (ρ M i u - 1) := by
    have : Commute (ρ M i (u ^ j)) (ρ M i u) := by
      change _ * _ = _ * _
      rw [← map_mul, ← map_mul, ← zpow_add_one, ← zpow_one_add, add_comm]
    exact ((Commute.one_left _).sub_left this).sub_right (Commute.one_right _)
  rw [← hz]
  refine ⟨(x' * z : F M i).1.2, (x' * z : F M i).2, a w, ?_⟩
  change (lower M).cls i (x' * z) = _
  rw [hcls, show (lower M).cls i x' = _ from hw, ← mul_apply_eq_comp, (hc.pow_right k).eq, ha,
    pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]

/-- If `τ - 1` is nilpotent on all factors, the group `⟨M, u⟩` is nilpotent. -/
lemma sup_nilpotent {c : ℕ} (hc : Collection.lcs M c = ⊥)
    (h : ∀ i : ℕ+, ∃ s, (ρ M i u - 1) ^ s = 0) : Group.IsNilpotent (M ⊔ zpowers u : Subgroup G) := by
  set H : Subgroup G := M ⊔ zpowers u with hH
  have key (j : ℕ) : ∃ n, H.lowerCentralSeries n ≤ (Collection.lcs M j).map M.subtype := by
    induction j with
    | zero =>
      -- `H / M` is cyclic
      refine ⟨1, commutator_le.2 fun x hx y hy => ?_⟩
      obtain ⟨a, ha, _, ⟨j, rfl⟩, rfl⟩ := mem_sup_of_normal_left.1 hx
      obtain ⟨b, hb, _, ⟨k, rfl⟩, rfl⟩ := mem_sup_of_normal_left.1 hy
      have hq : ⁅a * u ^ j, b * u ^ k⁆ ∈ M := by
        rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement, map_mul,
          map_mul, (QuotientGroup.eq_one_iff a).2 ha |> fun h => (h : QuotientGroup.mk' M a = 1),
          (QuotientGroup.eq_one_iff b).2 hb |> fun h => (h : QuotientGroup.mk' M b = 1),
          one_mul, one_mul, map_zpow, map_zpow, commutatorElement_eq_one_iff_mul_comm,
          ← zpow_add, ← zpow_add, add_comm]
      exact ⟨⟨_, hq⟩, trivial, rfl⟩
    | succ j ih =>
      obtain ⟨n, hn⟩ := ih
      set i := j.succPNat with hi
      have hij : i.natPred = j := Nat.natPred_succPNat j
      obtain ⟨s, hs⟩ := h i
      have hk (k : ℕ) : H.lowerCentralSeries (n + k) ≤ X M u i k := by
        induction k with
        | zero =>
          intro x hx
          obtain ⟨y, hy, rfl⟩ := hn hx
          have hy' : y ∈ F M i := by
            change y ∈ (⊤ : Subgroup M).lowerCentralSeries i.natPred
            rw [hij]; exact hy
          exact ⟨y.2, hy', _, rfl⟩
        | succ k ih => exact (commutator_mono ih le_rfl).trans (commutator_X M u i k)
      refine ⟨n + s, (hk s).trans ?_⟩
      rintro x ⟨h1, h2, w, hw⟩
      rw [hs] at hw
      have h3 := Series.cls_eq_zero.1 hw
      refine ⟨⟨x, h1⟩, ?_, rfl⟩
      have : (i + 1).natPred = j + 1 := by
        have := i.pos
        rw [← hij]; simp only [PNat.natPred, PNat.add_coe, PNat.one_coe]; omega
      change (⟨x, h1⟩ : M) ∈ (⊤ : Subgroup M).lowerCentralSeries (i + 1).natPred at h3
      rw [this] at h3; exact h3
  obtain ⟨n, hn⟩ := key c
  rw [hc, Subgroup.map_bot] at hn
  exact isNilpotent_of_lowerCentralSeries_eq_bot (le_bot_iff.1 hn)

end

/-- Step 6: a finitely generated virtually nilpotent group extended by the integers. -/
theorem step6 (h : NoExp G) (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    [Group.FG φ.ker] (hN : VirtuallyNilpotent φ.ker) : VirtuallyNilpotent G := by
  obtain ⟨K, hK, hKf, hKn⟩ := exists_characteristic hN
  set M : Subgroup G := K.map φ.ker.subtype with hM
  have hMn : M.Normal := inferInstance
  let e : K ≃* M := K.equivMapOfInjective _ φ.ker.subtype_injective
  have hMnil : Group.IsNilpotent M := Group.nilpotent_of_mulEquiv e
  have : Group.FG K := inferInstance
  have hMfg : Group.FG M := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨t, ht⟩ := hφ (.ofAdd 1)
  have hpow (k : ℤ) : φ (t ^ k) = .ofAdd k := by
    rw [map_zpow, ht, ← ofAdd_zsmul]; simp
  obtain ⟨c, hc⟩ := nilpotent_iff_lowerCentralSeries.1 hMnil
  -- one power of `t` for all factors
  have hq (n : ℕ) : ∃ q, 1 ≤ q ∧ ∀ i : ℕ+, i.natPred < n → ∃ s, (ρ M i t ^ q - 1) ^ s = 0 := by
    induction n with
    | zero => exact ⟨1, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨q, hq, h1⟩ := ih
      obtain ⟨q', s', hq', h2⟩ := step5 M h t n.succPNat
      have mult {i : ℕ+} {a b s : ℕ} (h : (ρ M i t ^ a - 1) ^ s = 0) :
          (ρ M i t ^ (a * b) - 1) ^ s = 0 := by
        rw [pow_mul, ← mul_geom_sum, Commute.mul_pow, h, zero_mul]
        exact Commute.sum_right _ _ _ fun k _ =>
          ((Commute.refl _).pow_right k).sub_left (Commute.one_left _)
      refine ⟨q * q', Nat.mul_pos hq hq', fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · obtain ⟨s, hs⟩ := h1 i hi; exact ⟨s, mult hs⟩
      · have : i = n.succPNat := by rw [← hi, PNat.succPNat_natPred]
        rw [this, mul_comm]; exact ⟨s', mult h2⟩
  obtain ⟨q, hq1, hq2⟩ := hq c
  have hnil : Group.IsNilpotent (M ⊔ zpowers (t ^ q) : Subgroup G) := by
    refine sup_nilpotent M (t ^ q) hc fun i => ?_
    rw [map_pow]
    by_cases hi : i.natPred < c
    · exact hq2 i hi
    · -- the later factors are trivial
      refine ⟨1, LinearMap.ext fun v => ?_⟩
      have hsub (v : B M i) : v = 0 := by
        obtain ⟨x, rfl⟩ := Series.cls_surj v
        have hx : (x : M) ∈ Collection.lcs M c :=
          lowerCentralSeries_antitone _ (not_lt.1 hi) x.2
        rw [show Collection.lcs M c = ⊥ from hc, mem_bot] at hx
        exact Series.cls_eq_zero.2 (hx ▸ one_mem _)
      exact (hsub _).trans (hsub _).symm
  refine ⟨_, ?_, hnil⟩
  -- the index is finite
  have : Finite (φ.ker ⧸ K) := finite_quotient_of_finiteIndex
  let f : Fin q × (φ.ker ⧸ K) → G ⧸ (M ⊔ zpowers (t ^ q)) :=
    fun p => ((t ^ (p.1 : ℕ) * (p.2.out : G) : G) : G ⧸ (M ⊔ zpowers (t ^ q)))
  have hf : Function.Surjective f := by
    intro g
    induction g using QuotientGroup.induction_on with | H g =>
    set k := (φ g).toAdd with hk
    have hq0 : (0 : ℤ) < q := by exact_mod_cast hq1
    have hr0 := Int.emod_nonneg k hq0.ne'
    have hr1 := Int.emod_lt_of_pos k hq0
    let r : Fin q := ⟨(k % q).toNat, by omega⟩
    have hr : ((r : ℕ) : ℤ) = k % q := Int.toNat_of_nonneg hr0
    have hu : (t ^ q) ^ (k / q) = t ^ (q * (k / q)) := by rw [← zpow_natCast, ← zpow_mul]
    have hn : (t ^ (r : ℕ))⁻¹ * g * ((t ^ q) ^ (k / q))⁻¹ ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_inv, hu, hpow, ← zpow_natCast, hpow, hr]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one, ← hk]
      have := Int.emod_add_mul_ediv k q
      omega
    set n : φ.ker := ⟨_, hn⟩ with hndef
    refine ⟨(r, (n : φ.ker ⧸ K)), QuotientGroup.eq.2 ?_⟩
    have hm : (n : φ.ker ⧸ K).out⁻¹ * n ∈ K := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have hm' : ((n : φ.ker ⧸ K).out : G)⁻¹ * (n : G) ∈ M := ⟨_, hm, rfl⟩
    have e1 : (t ^ (r : ℕ) * ((n : φ.ker ⧸ K).out : G))⁻¹ * g
        = ((n : φ.ker ⧸ K).out : G)⁻¹ * (n : G) * (t ^ q) ^ (k / q) := by
      have : (n : G) = (t ^ (r : ℕ))⁻¹ * g * ((t ^ q) ^ (k / q))⁻¹ := rfl
      rw [this]; group
    change (t ^ (r : ℕ) * ((n : φ.ker ⧸ K).out : G))⁻¹ * g ∈ _
    rw [e1]
    exact mul_mem_sup hm' (zpow_mem (mem_zpowers _) _)
  have : Finite (G ⧸ (M ⊔ zpowers (t ^ q))) := Finite.of_surjective f hf
  exact finiteIndex_of_finite_quotient

/-! ### Step 7 -/

/-- One cyclic quotient of the chain between `G` and `G'`. -/
lemma cyclic_step (h : NoExp G) [hG : Group.FG G] (N : Subgroup G) [N.Normal]
    [hc : IsCyclic (G ⧸ N)] :
    Group.FG N ∧ (VirtuallyNilpotent N → VirtuallyNilpotent G) := by
  rcases finite_or_infinite (G ⧸ N) with hfin | hinf
  · have : N.FiniteIndex := finiteIndex_of_finite_quotient
    exact ⟨inferInstance, VirtuallyNilpotent.of_finiteIndex this⟩
  · let e : G ⧸ N ≃* Multiplicative ℤ := mulEquivOfCyclicCardEq (by
      rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite])
    let φ : G →* Multiplicative ℤ := e.toMonoidHom.comp (QuotientGroup.mk' N)
    have hφ : Function.Surjective φ := e.surjective.comp (QuotientGroup.mk'_surjective N)
    have hker : φ.ker = N := by
      ext x
      rw [MonoidHom.mem_ker]
      change e (x : G ⧸ N) = 1 ↔ _
      rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
    have h1 := kernel_fg h φ hφ
    refine ⟨hker ▸ h1, fun hN => step6 h φ hφ (hker.symm ▸ hN)⟩

/-- The chain between `G` and a normal subgroup `K` with an abelian quotient that is generated by
`r` elements. -/
lemma abelian_step (r : ℕ) : ∀ (G : Type u) [Group G], NoExp G → Group.FG G →
    ∀ (K : Subgroup G), _root_.commutator G ≤ K → ∀ f : Fin r → G,
      closure ((K : Set G) ∪ Set.range f) = ⊤ →
      Group.FG K ∧ (VirtuallyNilpotent K → VirtuallyNilpotent G) := by
  induction r with
  | zero =>
    intro G _ _ hG K _ f hf
    have hK : K = ⊤ := by
      rw [Set.range_eq_empty, Set.union_empty, closure_eq] at hf; exact hf
    subst hK
    exact ⟨Group.fg_of_surjective (f := (topEquiv (G := G)).symm.toMonoidHom)
      topEquiv.symm.surjective, fun h => h.equiv topEquiv⟩
  | succ r ih =>
    intro G _ h hG K hK f hf
    -- the next term of the chain
    set N : Subgroup G := closure ((K : Set G) ∪ Set.range (Fin.tail f)) with hN
    have hKN : K ≤ N := fun x hx => subset_closure (Or.inl hx)
    have hNn : N.Normal := ⟨fun n hn g => by
      have h1 : ⁅g, n⁆ ∈ N := hKN (hK (commutator_mem_commutator trivial trivial))
      have : g * n * g⁻¹ = ⁅g, n⁆ * n := by rw [commutatorElement_def]; group
      rw [this]; exact mul_mem h1 hn⟩
    have hcyc : IsCyclic (G ⧸ N) := by
      refine ⟨(f 0 : G ⧸ N), fun x => ?_⟩
      induction x using QuotientGroup.induction_on with | H x =>
      have hx : x ∈ closure ((K : Set G) ∪ Set.range f) := by rw [hf]; trivial
      have hle : closure ((K : Set G) ∪ Set.range f)
          ≤ (zpowers (f 0 : G ⧸ N)).comap (QuotientGroup.mk' N) := by
        rw [closure_le]
        have hN1 (y : G) (hy : y ∈ N) : (y : G ⧸ N) ∈ zpowers (f 0 : G ⧸ N) := by
          rw [(QuotientGroup.eq_one_iff y).2 hy]; exact one_mem _
        rintro y (hy | ⟨i, rfl⟩)
        · exact hN1 y (hKN hy)
        · refine Fin.cases ?_ (fun i => ?_) i
          · exact mem_zpowers _
          · exact hN1 _ (subset_closure (Or.inr ⟨i, rfl⟩))
      exact hle hx
    obtain ⟨h1, h2⟩ := cyclic_step h N
    -- the rest of the chain lies in `N`
    let f' : Fin r → N := fun i => ⟨Fin.tail f i, subset_closure (Or.inr ⟨i, rfl⟩)⟩
    have hgen : closure ((K.subgroupOf N : Set N) ∪ Set.range f') = ⊤ := by
      rw [eq_top_iff, ← closure_closure_coe_preimage]
      refine closure_mono ?_
      rintro ⟨y, hy⟩ (hy' | ⟨i, hi⟩)
      · exact Or.inl hy'
      · exact Or.inr ⟨i, Subtype.ext hi⟩
    have hcomm : _root_.commutator N ≤ K.subgroupOf N := by
      refine commutator_le.2 fun x _ y _ => ?_
      exact hK (commutator_mem_commutator (trivial : (x : G) ∈ ⊤) (trivial : (y : G) ∈ ⊤))
    obtain ⟨h3, h4⟩ := ih N (h.subgroup N) h1 (K.subgroupOf N) hcomm f' hgen
    let e := subgroupOfEquivOfLe hKN
    exact ⟨Group.fg_of_surjective (f := e.toMonoidHom) e.surjective,
      fun hv => h2 (h4 (hv.equiv e.symm))⟩

/-- Step 7: a finitely generated solvable group without exponential growth is virtually nilpotent,
by induction on the derived length. -/
lemma step7 (n : ℕ) : ∀ (G : Type u) [Group G], Subgroup.derivedSeries G n = ⊥ → NoExp G → Group.FG G →
    VirtuallyNilpotent G := by
  induction n with
  | zero =>
    intro G _ hn _ _
    have : Subsingleton G := subsingleton_iff.1 (subsingleton_of_bot_eq_top hn.symm)
    exact ⟨⊤, inferInstance, inferInstance⟩
  | succ n ih =>
    intro G _ hn h hG
    have hle (k : ℕ) : (Subgroup.derivedSeries (_root_.commutator G) k).map (_root_.commutator G).subtype
        ≤ Subgroup.derivedSeries G (k + 1) := by
      induction k with
      | zero =>
        rw [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, range_subtype, Subgroup.derivedSeries_one]
      | succ k ih =>
        rw [Subgroup.derivedSeries_succ, map_commutator, Subgroup.derivedSeries_succ G (k + 1)]
        exact commutator_mono ih ih
    have h1 : Subgroup.derivedSeries (_root_.commutator G) n = ⊥ := by
      have := hle n
      rw [hn, le_bot_iff, Subgroup.map_eq_bot_iff, ker_subtype, le_bot_iff] at this
      exact this
    obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 hG
    have : Finite S := hSf
    let e := Finite.equivFin S
    have hrange : Set.range (fun i => ((e.symm i : S) : G)) = S := by
      rw [Set.range_comp' (Subtype.val) e.symm, e.symm.range_eq_univ, Set.image_univ,
        Subtype.range_coe]
    obtain ⟨h2, h3⟩ := abelian_step _ G h hG (_root_.commutator G) le_rfl
      (fun i => ((e.symm i : S) : G)) (by
        rw [hrange]; exact top_le_iff.1 (hS ▸ closure_mono Set.subset_union_right))
    exact h3 (ih _ h1 (h.subgroup _) h2)

/-- grp.geometric.polynomial-growth.proof, the parts (a) and (b). Let `S` be a finite generating
set of `G`.
(a) If `G` is virtually nilpotent, it has polynomial growth.
(b) If `G` is solvable, it is virtually nilpotent or has exponential growth.
Both kinds of growth do not depend on `S`. -/
theorem milnorWolf {G : Type u} [Group G] {S : Set G} (hSf : S.Finite) (hS : closure S = ⊤) :
    (VirtuallyNilpotent G → Polynomial S) ∧
    (Group.IsSolvable G → VirtuallyNilpotent G ∨ Exponential S) ∧
    ∀ S' : Set G, S'.Finite → closure S' = ⊤ →
      ((Polynomial S ↔ Polynomial S') ∧ (Exponential S ↔ Exponential S')) := by
  refine ⟨Collection.partA hSf hS, fun ⟨n, hn⟩ => ?_, fun S' hS'f hS' =>
    ⟨⟨(growth_indep hSf hS'f hS).1, (growth_indep hS'f hSf hS').1⟩,
      ⟨(growth_indep hS'f hSf hS').2, (growth_indep hSf hS'f hS).2⟩⟩⟩
  by_cases hE : Exponential S
  · exact Or.inr hE
  · exact Or.inl (step7 n G hn (noExp_of hSf hS hE) (Group.fg_iff.2 ⟨S, hS, hSf⟩))

end Arche.Lessons.SolvableGrowth.MilnorWolf
