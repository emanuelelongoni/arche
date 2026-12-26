import Arche.Lessons.PGroups.ExtraspecialTools
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Classes, centralisers and abelian subgroups of an extraspecial group
-/

namespace Arche.Lessons.PGroups.ExtraspecialClasses

open Subgroup CentralProducts ExtraspecialTools
open scoped commutatorElement

/-- The dimension of `W^⊥` for a non-degenerate form, from the map `V → W*`, `v ↦ f(v, ·)`, which
is onto and has the kernel `W^⊥`. -/
theorem finrank_orthogonal {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (f : LinearMap.BilinForm K U) (nd : ∀ u, (∀ v, f u v = 0) → u = 0)
    (W P : Submodule K U) (hP : ∀ v, v ∈ P ↔ ∀ w ∈ W, f v w = 0) :
    Module.finrank K P + Module.finrank K W = Module.finrank K U := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : U →ₗ[K] Module.Dual K W, ρ = W.dualRestrict ∘ₗ f := ⟨_, rfl⟩
  have val (v : U) (w : W) : ρ v w = f v w := by rw [hρ]; rfl
  have ker : LinearMap.ker ρ = P := by
    ext v
    rw [hP, LinearMap.mem_ker]
    constructor
    · intro e w hw
      rw [← val v ⟨w, hw⟩, e]; rfl
    · intro H
      ext w
      rw [val, H w w.2]; rfl
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun u hu =>
    nd u fun v => by rw [hu]; rfl
  have surj : Function.Surjective f := by
    refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_)
    rw [LinearMap.finrank_range_of_inj inj]
    exact Subspace.dual_finrank_eq.symm
  have onto : Function.Surjective ρ := by
    rw [hρ]; exact Subspace.dualRestrict_surjective.comp surj
  have := ρ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 onto, finrank_top, Subspace.dual_finrank_eq, ker] at this
  exact (add_comm _ _).trans this

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] (h : IsExtraspecial p G)

/-! ### Proof B: the average order of a centraliser -/

/-- The number of classes times `|G|` is the sum of the orders of the centralisers. -/
theorem orbit_count [Finite G] :
    ∑ᶠ x : G, Nat.card (centralizer {x}) = Nat.card (ConjClasses G) * Nat.card G := by
  classical
  have := Fintype.ofFinite G
  rw [← card_comm_eq_card_conjClasses_mul_card, finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun a => ⟨(a.1, a.2.1), (mem_centralizer_singleton_iff.1 a.2.2).symm⟩
      invFun := fun a => ⟨a.1.1, a.1.2, mem_centralizer_singleton_iff.2 a.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include h in
/-- For `x ∉ Z` the centraliser is the preimage of the kernel of `f(x̄, ·)`, a hyperplane. -/
theorem card_centralizer_hyperplane {n : ℕ} (hG : Nat.card G = p ^ (1 + 2 * n)) {x : G}
    (hx : x ∉ center G) : Nat.card (centralizer {x}) = p ^ (2 * n) := by
  obtain ⟨z, hz⟩ := exists_z h
  obtain ⟨f, hf⟩ := exists_form h hz
  have hZ : center G ≤ centralizer {x} := center_le_centralizer _
  have e : sub h (centralizer {x}) = LinearMap.ker (f (bar h x)) := by
    ext v
    obtain ⟨g, rfl⟩ := bar_surj h v
    rw [bar_mem_sub h hZ, LinearMap.mem_ker, form_eq_zero h hz hf, mem_centralizer_singleton_iff]
    exact eq_comm
  have ne : f (bar h x) ≠ 0 := fun h0 => hx ((bar_eq_zero h).1
    (form_nondeg h hz hf fun v => by rw [h0]; rfl))
  have onto : LinearMap.range (f (bar h x)) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective ne)
  have r := (f (bar h x)).finrank_range_add_finrank_ker
  rw [onto, finrank_top, Module.finrank_self, finrank_V h hG] at r
  rw [card_sub_pow h hZ, e, r]

/-- `grp.pgroups.extraspecial-classes.proof-average-the-centraliser-orders`, which proves
`grp.pgroups.extraspecial-class-count`. -/
theorem average_the_centraliser_orders {n : ℕ} (h : IsExtraspecial p G)
    (hG : Nat.card G = p ^ (1 + 2 * n)) : Nat.card (ConjClasses G) = p ^ (2 * n) + p - 1 := by
  classical
  have := h.finite
  have := Fintype.ofFinite G
  have b := orbit_count (G := G)
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter_add_sum_filter_not _ (· ∈ center G),
    Finset.sum_congr rfl (g := fun _ => p ^ (1 + 2 * n)), Finset.sum_const,
    Finset.sum_congr rfl (g := fun _ => p ^ (2 * n)), Finset.sum_const] at b
  · have c1 : (Finset.univ.filter (· ∈ center G)).card = p := by
      rw [← h.card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have c2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) (· ∈ center G)
    rw [c1, Finset.card_univ, ← Nat.card_eq_fintype_card, hG] at c2
    rw [c1, hG] at b
    have pos : 0 < p ^ (2 * n) := pow_pos hp.out.pos _
    have p1 := hp.out.pos
    obtain ⟨m, hm⟩ : ∃ m, p ^ (2 * n) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
    generalize (Finset.univ.filter (¬ · ∈ center G)).card = c at b c2
    have e : p ^ (1 + 2 * n) = p * (m + 1) := by rw [pow_add, pow_one, hm]
    rw [e] at b c2
    rw [hm] at b ⊢
    have hc : c = p * m := by rw [mul_add, mul_one] at c2; omega
    subst hc
    simp only [smul_eq_mul] at b
    refine Nat.eq_of_mul_eq_mul_right (show 0 < p * (m + 1) by positivity) ?_
    rw [← b, show m + 1 + p - 1 = m + p by omega]; ring
  · intro x hx
    exact card_centralizer_hyperplane h hG (Finset.mem_filter.1 hx).2
  · intro x hx
    rw [← hG]
    have : centralizer {x} = ⊤ := centralizer_eq_top_iff_subset.2
      (Set.singleton_subset_iff.2 (Finset.mem_filter.1 hx).2)
    rw [this, card_top]

/-! ### Proof A: commutators with a fixed element fill the centre -/

include h

/-- Every element of `Z` is a commutator `[g, x]`, if `x ∉ Z`. -/
theorem fill {x : G} (hx : x ∉ center G) {c : G} (hc : c ∈ center G) : ∃ g, ⁅x, g⁆ = c := by
  let γ : G →* center G := (ClassTwoCommutators.rightHom (le h) x).codRestrict _ (comm_mem h x)
  have : Fact (Nat.card (center G)).Prime := ⟨h.card.symm ▸ hp.out⟩
  rcases γ.range.eq_bot_or_eq_top_of_prime_card with e | e
  · refine absurd (mem_center_iff.2 fun g => ?_) hx
    have : γ g = 1 := (mem_bot).1 (e ▸ ⟨g, rfl⟩)
    exact (commutatorElement_eq_one_iff_mul_comm.1 (congrArg Subtype.val this)).symm
  · obtain ⟨g, hg⟩ := MonoidHom.range_eq_top.1 e ⟨c, hc⟩
    exact ⟨g, congrArg Subtype.val hg⟩

/-- The centraliser of `x ∉ Z` is the kernel of a map onto `Z`, so it has index `p`. -/
theorem index_centralizer {x : G} (hx : x ∉ center G) : (centralizer {x}).index = p := by
  let γ : G →* center G := (ClassTwoCommutators.rightHom (le h) x).codRestrict _ (comm_mem h x)
  have hγ : Function.Surjective γ := fun c => by
    obtain ⟨g, hg⟩ := fill h hx c.2
    exact ⟨g, Subtype.ext hg⟩
  have : centralizer {x} = γ.ker := by
    ext g
    rw [mem_centralizer_singleton_iff, MonoidHom.mem_ker, ← Subtype.coe_inj]
    exact eq_comm.trans commutatorElement_eq_one_iff_mul_comm.symm
  rw [this, index_ker, MonoidHom.range_eq_top.2 hγ, card_top, h.card]

/-- The class of `x ∉ Z` is `xZ`. -/
theorem isConj_iff_bar {x y : G} (hx : x ∉ center G) : IsConj x y ↔ bar h x = bar h y := by
  rw [bar_eq, isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    have := comm_mem h x⁻¹ g
    rwa [commutatorElement_def, inv_inv, mul_assoc, mul_assoc, ← mul_assoc g] at this
  · intro hc
    obtain ⟨g, hg⟩ := fill h hx (inv_mem hc)
    refine ⟨g, ?_⟩
    have e : g * x * g⁻¹ = ⁅x, g⁆⁻¹ * x := by rw [commutatorElement_def]; group
    rw [e, hg, inv_inv, ← mem_center_iff.1 hc x, mul_inv_cancel_left]

theorem card_classes {n : ℕ} (hG : Nat.card G = p ^ (1 + 2 * n)) :
    Nat.card (ConjClasses G) = p ^ (2 * n) + p - 1 := by
  classical
  have := h.finite
  have rep (v : V h) : bar h (bar_surj h v).choose = v := (bar_surj h v).choose_spec
  -- the classes are the elements of `Z` and the nonzero vectors of `V`
  let F : center G ⊕ {v : V h // v ≠ 0} → ConjClasses G :=
    Sum.elim (fun c => ConjClasses.mk (c : G)) fun v => ConjClasses.mk (bar_surj h v.1).choose
  have out (v : {v : V h // v ≠ 0}) : (bar_surj h v.1).choose ∉ center G := fun hc =>
    v.2 ((rep v.1).symm.trans ((bar_eq_zero h).2 hc))
  have cen {c y : G} (hc : c ∈ center G) (e : IsConj c y) : c = y := by
    obtain ⟨g, rfl⟩ := isConj_iff.1 e
    rw [mem_center_iff.1 hc g, mul_inv_cancel_right]
  have bij : Function.Bijective F := by
    constructor
    · rintro (a | a) (b | b) e
      · exact congrArg _ (Subtype.ext (cen a.2 (ConjClasses.mk_eq_mk_iff_isConj.1 e)))
      · refine absurd ?_ (out b)
        rw [← cen a.2 (ConjClasses.mk_eq_mk_iff_isConj.1 e)]; exact a.2
      · refine absurd ?_ (out a)
        rw [← cen b.2 (ConjClasses.mk_eq_mk_iff_isConj.1 e).symm]; exact b.2
      · have := (isConj_iff_bar h (out a)).1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
        rw [rep, rep] at this
        exact congrArg _ (Subtype.ext this)
    · intro c
      obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
      by_cases hx : x ∈ center G
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · refine ⟨.inr ⟨bar h x, fun e => hx ((bar_eq_zero h).1 e)⟩, ?_⟩
        exact ConjClasses.mk_eq_mk_iff_isConj.2 ((isConj_iff_bar h (out _)).2 (rep _))
  have cV : Nat.card (V h) = p ^ (2 * n) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, finrank_V h hG]
  have c0 : Nat.card {v : V h // v ≠ 0} = p ^ (2 * n) - 1 := by
    have := Fintype.ofFinite (V h)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, cV]
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_sum, h.card, c0]
  have : 0 < p ^ (2 * n) := pow_pos hp.out.pos _
  omega

section Subgroups

variable {z : G} (hz : zpowers z = center G) {f : LinearMap.BilinForm (ZMod p) (V h)}
  (hf : ∀ x y, ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val)
include hz hf

theorem abelian_iff (A : Subgroup G) :
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ↔ ∀ u ∈ sub h A, ∀ v ∈ sub h A, f u v = 0 := by
  constructor
  · rintro H _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (form_eq_zero h hz hf).2 (H a ha b hb)
  · intro H a ha b hb
    exact (form_eq_zero h hz hf).1 (H _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩)

theorem mem_perp (A : Subgroup G) (v : V h) :
    v ∈ sub h (centralizer (A : Set G)) ↔ ∀ w ∈ sub h A, f v w = 0 := by
  obtain ⟨g, rfl⟩ := bar_surj h v
  rw [bar_mem_sub h (center_le_centralizer _), mem_centralizer_iff]
  constructor
  · rintro H _ ⟨a, ha, rfl⟩
    exact (form_eq_zero h hz hf).2 (H a ha).symm
  · intro H a ha
    exact ((form_eq_zero h hz hf).1 (H _ ⟨a, ha, rfl⟩)).symm

/-- `dim W^⊥ = 2n - dim W`. -/
theorem finrank_perp (A : Subgroup G) :
    Module.finrank (ZMod p) (sub h (centralizer (A : Set G))) + Module.finrank (ZMod p) (sub h A) =
      Module.finrank (ZMod p) (V h) :=
  finrank_orthogonal f (fun _ => form_nondeg h hz hf) _ _ (mem_perp h hz hf A)

end Subgroups

omit hp h in
/-- `BZ` is abelian if `B` is. -/
theorem sup_center_abelian {B : Subgroup G} (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) :
    ∀ a ∈ B ⊔ center G, ∀ b ∈ B ⊔ center G, a * b = b * a := by
  intro a ha b hb
  obtain ⟨a, ha', c, hc, rfl⟩ := mem_sup_of_normal_right.1 ha
  obtain ⟨b, hb', d, hd, rfl⟩ := mem_sup_of_normal_right.1 hb
  have hc := mem_center_iff.1 hc
  have hd := mem_center_iff.1 hd
  calc a * c * (b * d) = a * b * (c * d) := by rw [mul_assoc, ← mul_assoc c, ← hc b]; group
    _ = b * a * (d * c) := by rw [hB a ha' b hb', hd c]
    _ = _ := by rw [mul_assoc b a, ← mul_assoc a d, hd a]; group

/-- An abelian subgroup that contains `Z` has order at most `p^(n+1)`. -/
theorem abelian_bound {n : ℕ} (hG : Nat.card G = p ^ (1 + 2 * n)) {A : Subgroup G}
    (hZ : center G ≤ A) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : Nat.card A ≤ p ^ (n + 1) := by
  obtain ⟨z, hz⟩ := exists_z h
  obtain ⟨f, hf⟩ := exists_form h hz
  have le : sub h A ≤ sub h (centralizer (A : Set G)) := fun v hv =>
    (mem_perp h hz hf A v).2 ((abelian_iff h hz hf A).1 hA v hv)
  have d1 := Submodule.finrank_mono le
  have d2 := finrank_perp h hz hf A
  rw [finrank_V h hG] at d2
  rw [card_sub_pow h hZ]
  exact Nat.pow_le_pow_right hp.out.pos (by omega)

omit h in
/-- `grp.pgroups.extraspecial-classes.proof-commutators-with-a-fixed-element-fill-the-centre`, which
proves `grp.pgroups.extraspecial-classes`. Here `V h` is `G/Z`, written additively, as a vector space
over the field with `p` elements, `bar h x` is the coset of `x`, and `sub h A` is the image of `A`. -/
theorem commutators_fill_the_centre {n : ℕ} (h : IsExtraspecial p G)
    (hG : Nat.card G = p ^ (1 + 2 * n)) :
    -- part 1
    ((∀ x : G, x ∉ center G → (centralizer {x}).index = p ∧
        {y | IsConj x y} = {y | ∃ c ∈ center G, y = x * c}) ∧
      (∀ x : G, x ∈ center G → {y | IsConj x y} = {x}) ∧
      Nat.card (center G) = p ∧ Nat.card {q : G ⧸ center G // q ≠ 1} = p ^ (2 * n) - 1 ∧
      Nat.card (ConjClasses G) = p ^ (2 * n) + p - 1) ∧
    -- part 2
    (∀ z : G, zpowers z = center G → ∀ f : LinearMap.BilinForm (ZMod p) (V h),
      (∀ x y, ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val) → ∀ A : Subgroup G, center G ≤ A →
        ((∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ↔ ∀ u ∈ sub h A, ∀ v ∈ sub h A, f u v = 0) ∧
        (∀ v, v ∈ sub h (centralizer (A : Set G)) ↔ ∀ w ∈ sub h A, f v w = 0) ∧
        Module.finrank (ZMod p) (sub h (centralizer (A : Set G))) =
          2 * n - Module.finrank (ZMod p) (sub h A) ∧
        Nat.card (centralizer (A : Set G)) = p ^ (2 * n + 1) * p / Nat.card A) ∧
    (∀ z : G, zpowers z = center G → ∃ f : LinearMap.BilinForm (ZMod p) (V h),
      ∀ x y, ⁅x, y⁆ = z ^ (f (bar h x) (bar h y)).val) ∧
    -- part 3
    (∀ B : Subgroup G, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → Nat.card B ≤ p ^ (n + 1)) ∧
    ∀ A : Subgroup G, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      (∀ B : Subgroup G, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → A ≤ B → B = A) →
      center G ≤ A ∧ Nat.card A = p ^ (n + 1) ∧ centralizer (A : Set G) = A := by
  have := h.finite
  refine ⟨⟨fun x hx => ⟨index_centralizer h hx, ?_⟩, fun x hx => ?_, h.card, ?_,
    card_classes h hG⟩, fun z hz f hf A hA => ⟨abelian_iff h hz hf A, mem_perp h hz hf A, ?_, ?_⟩,
    fun z hz => exists_form h hz, fun B hB => ?_, fun A hA hmax => ?_⟩
  · ext y
    rw [Set.mem_ofPred_eq, isConj_iff_bar h hx, bar_eq]
    exact ⟨fun hc => ⟨_, hc, by group⟩, by rintro ⟨c, hc, rfl⟩; rwa [inv_mul_cancel_left]⟩
  · ext y
    constructor
    · intro e
      obtain ⟨g, rfl⟩ := isConj_iff.1 (show IsConj x y from e)
      rw [mem_center_iff.1 hx g, mul_inv_cancel_right]; rfl
    · rintro rfl; exact IsConj.refl _
  · have := Fintype.ofFinite (G ⧸ center G)
    have c := card_eq_card_quotient_mul_card_subgroup (center G)
    rw [hG, h.card, pow_add, pow_one, mul_comm] at c
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, ← Nat.eq_of_mul_eq_mul_right hp.out.pos c]
  · have := finrank_perp h hz hf A
    rw [finrank_V h hG] at this
    omega
  · have := finrank_perp h hz hf A
    rw [finrank_V h hG] at this
    refine (Nat.div_eq_of_eq_mul_left Nat.card_pos ?_).symm
    rw [card_sub_pow h hA, card_sub_pow h (center_le_centralizer _), ← pow_succ, ← pow_add]
    congr 1; omega
  · exact (card_le_of_le le_sup_left).trans
      (abelian_bound h hG le_sup_right (sup_center_abelian hB))
  · have hZ : center G ≤ A :=
      le_sup_right.trans (hmax _ (sup_center_abelian hA) le_sup_left).le
    have self : centralizer (A : Set G) = A := by
      refine le_antisymm (fun g hg => ?_) fun a ha => mem_centralizer_iff.2 fun b hb => hA b hb a ha
      -- `g` and `A` generate an abelian subgroup
      have hg := mem_centralizer_iff.1 hg
      have comm : ∀ a ∈ insert g (A : Set G), ∀ b ∈ insert g (A : Set G), a * b = b * a := by
        rintro a (rfl | ha) b (rfl | hb)
        · rfl
        · exact (hg b hb).symm
        · exact hg a ha
        · exact hA a ha b hb
      have ab := isMulCommutative_closure fun a ha b hb _ => comm a ha b hb
      have := hmax (closure (insert g (A : Set G)))
        (fun a ha b hb => congrArg Subtype.val (ab.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩))
        fun a ha => subset_closure (Or.inr ha)
      rw [← this]; exact subset_closure (Or.inl rfl)
    obtain ⟨z, hz⟩ := exists_z h
    obtain ⟨f, hf⟩ := exists_form h hz
    have := finrank_perp h hz hf A
    rw [finrank_V h hG, self] at this
    refine ⟨hZ, ?_, self⟩
    rw [card_sub_pow h hZ]
    congr 1; omega

end Arche.Lessons.PGroups.ExtraspecialClasses
