import Arche.Lessons.GroupSeries.RemakDecompositionTools
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Order.OrderIsoNat

/-!
Two Remak decompositions of a group with Max-n and Min-n differ by a central automorphism; so the
central automorphisms act transitively on the Remak decompositions, which counts them.
-/

namespace Arche.Lessons.GroupSeries.RemakCentralAutomorphisms

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools

universe u

variable {G : Type u} [Group G]

/-- grp.series.central-automorphism: the group `Aut_c(G)` of the automorphisms `α` such that
`x⁻¹ α(x)` is central for every `x`. -/
def centralAut (G : Type u) [Group G] : Subgroup (MulAut G) where
  carrier := {α | ∀ x, x⁻¹ * α x ∈ Subgroup.center G}
  one_mem' x := by simp [one_mem]
  mul_mem' {α β} hα hβ x := by
    have := mul_mem (hβ x) (hα (β x))
    rwa [mul_assoc, mul_inv_cancel_left] at this
  inv_mem' {α} hα x := by
    have := inv_mem (hα (α⁻¹ x))
    rwa [MulAut.apply_inv_self, mul_inv_rev, inv_inv] at this

/-- grp.series.central-automorphism, part 2: a normal automorphism is central. -/
theorem mem_centralAut_of_normal {α : MulAut G} (h : NormalEnd α.toMonoidHom) :
    α ∈ centralAut G := fun g => by
  refine Subgroup.mem_center_iff.2 fun y => ?_
  obtain ⟨x, rfl⟩ := α.surjective y
  have e : g * α x * g⁻¹ = α g * α x * (α g)⁻¹ := by
    have := h g x
    change α (g * x * g⁻¹) = g * α x * g⁻¹ at this
    rw [← this, map_mul, map_mul, map_inv]
  have := congrArg (fun z => g⁻¹ * z * α g) e
  simpa [mul_assoc] using this

section PartOne

variable {r : ℕ} {H K : Fin r → Subgroup G}

/-- Part 1: `θ = p₁ ∘ π₁ + ⋯ + pᵣ ∘ πᵣ` is defined and is a central automorphism, it is given by
`θ(h₁ ⋯ hᵣ) = p₁(h₁) ⋯ pᵣ(hᵣ)`, and `θ(H i) = K i`. -/
theorem exists_theta (hH : IsRemak H) (hK : IsRemak K) (hN : Numbered H K) :
    ∃ θ : MulAut G, θ ∈ centralAut G ∧
      (∀ x, θ x = (List.ofFn fun i => pr K i (pr H i x)).prod) ∧
      (∀ h : Fin r → G, (∀ i, h i ∈ H i) →
        θ (List.ofFn h).prod = (List.ofFn fun i => pr K i (h i)).prod) ∧
      ∀ i, (H i).map θ.toMonoidHom = K i := by
  obtain ⟨t, ht, htn⟩ := exists_sum (fun i => (pr K i).comp (pr H i)) fun i j hij x y =>
    hK.commute hij (hK.pr_mem i _) (hK.pr_mem j _)
  have ht : ∀ x, t x = (List.ofFn fun i => pr K i (pr H i x)).prod := ht
  have hn : NormalEnd t := htn fun i => NormalEndomorphisms.comp (hK.pr_normal i) (hH.pr_normal i)
  have hi : ∀ i, ∀ x ∈ H i, t x = pr K i x := fun i x hx => by
    rw [ht, prod_ofFn_eq i _ fun j hj => by rw [hH.pr_other hj.symm hx, map_one], hH.pr_self hx]
  have hmap : ∀ i, (H i).map t = K i := fun i => SetLike.coe_injective (by
    rw [Subgroup.coe_map, Set.image_congr (hi i)]; exact (hN.2 i).image_eq)
  have hs : Function.Surjective t := MonoidHom.range_eq_top.1 (eq_top_iff.2 (by
    rw [← hK.generate]
    exact iSup_le fun i => hmap i ▸ Subgroup.map_le_range t _))
  have hinj : Function.Injective t := (injective_iff_map_eq_one t).2 fun x hx => by
    -- the components of `θ(x)` are the `pᵢ(πᵢ(x))`
    have hc : ∀ i, pr H i x = 1 := fun i => by
      have h1 : pr K i (t x) = pr K i (pr H i x) := by
        rw [ht, map_list_prod, List.map_ofFn]
        exact (prod_ofFn_eq i _ fun j hj => hK.pr_other hj (hK.pr_mem j _)).trans
          (hK.pr_self (hK.pr_mem i _))
      rw [hx, map_one] at h1
      exact (hN.2 i).injOn (hH.pr_mem i x) (one_mem _) (h1.symm.trans (map_one _).symm)
    rw [← hH.prod_components x]
    simp [hc]
  let θ : MulAut G := MulEquiv.ofBijective t ⟨hinj, hs⟩
  refine ⟨θ, mem_centralAut_of_normal hn, ht, fun h hh => ?_, hmap⟩
  change t _ = _
  rw [map_list_prod, List.map_ofFn]
  exact congrArg (fun l => (List.ofFn l).prod) (funext fun i => hi i _ (hh i))

end PartOne

section PartTwo

theorem indecomposable_of_equiv {A B : Type u} [Group A] [Group B] (e : A ≃* B)
    (h : Indecomposable A) : Indecomposable B := by
  have := h.1
  refine ⟨e.symm.toEquiv.nontrivial, ?_⟩
  rintro ⟨X, Y, hX, hY, nX, nY, hs, hi⟩
  let f := e.symm.mapSubgroup
  exact h.2 ⟨f X, f Y, fun h => hX ((Subgroup.map_eq_bot_iff_of_injective X e.symm.injective).1 h),
    fun h => hY ((Subgroup.map_eq_bot_iff_of_injective Y e.symm.injective).1 h),
    nX.map _ e.symm.surjective, nY.map _ e.symm.surjective,
    by rw [← map_sup, hs, map_top], by rw [← map_inf, hi, map_bot]⟩

/-- Part 2, first sentence: every automorphism carries a Remak decomposition to one. -/
theorem isRemak_map {ι : Type*} {H : ι → Subgroup G} (hH : IsRemak H) (α : MulAut G) :
    IsRemak fun i => (H i).map α.toMonoidHom where
  normal i := (hH.normal i).map _ α.surjective
  indecomposable i := indecomposable_of_equiv
    ((H i).equivMapOfInjective α.toMonoidHom α.injective) (hH.indecomposable i)
  independent := hH.independent.map_orderIso α.mapSubgroup
  generate := by
    rw [← Subgroup.map_iSup, hH.generate, Subgroup.map_top_of_surjective _ α.surjective]

/-- The set `ℛ(G)` of the Remak decompositions of `G`, taken as sets of subgroups. -/
def RemakSets (G : Type u) [Group G] : Type u :=
  {R : Set (Subgroup G) // ∃ (r : ℕ) (H : Fin r → Subgroup G), IsRemak H ∧ Set.range H = R}

/-- The automorphisms of `G` act on `ℛ(G)` by `α • {H₁, …, Hᵣ} = {α(H₁), …, α(Hᵣ)}`; so its subgroup
`Aut_c(G)` does. -/
instance : MulAction (MulAut G) (RemakSets G) where
  smul α R := ⟨(fun X => X.map α.toMonoidHom) '' R.1, by
    obtain ⟨_, r, H, hH, rfl⟩ := R
    exact ⟨r, _, isRemak_map hH α, Set.range_comp (fun X : Subgroup G => X.map α.toMonoidHom) H⟩⟩
  one_smul R := Subtype.ext ((Set.image_congr fun X _ => Subgroup.map_id X).trans (Set.image_id _))
  mul_smul α β R := Subtype.ext ((Set.image_congr fun X _ =>
    (Subgroup.map_map X α.toMonoidHom β.toMonoidHom).symm).trans (Set.image_comp
      (fun X : Subgroup G => X.map α.toMonoidHom) (fun X : Subgroup G => X.map β.toMonoidHom) R.1))

theorem smul_val (α : centralAut G) (R : RemakSets G) :
    (α • R).1 = (fun X => X.map (α : MulAut G).toMonoidHom) '' R.1 := rfl

/-- Part 2: the action of `Aut_c(G)` on `ℛ(G)` is transitive. -/
theorem transitive (hmax : MaxOn G fun N => N.Normal) (hmin : MinOn G fun N => N.Normal) :
    ∀ R R' : RemakSets G, ∃ α : centralAut G, α • R = R' := by
  rintro ⟨_, r, H, hH, rfl⟩ ⟨_, s, K, hK, rfl⟩
  obtain ⟨e, he⟩ := exchange hmax hmin hH hK
  obtain ⟨θ, hθ, _, _, hm⟩ := exists_theta hH (hK.comp e) he
  refine ⟨⟨θ, hθ⟩, Subtype.ext ?_⟩
  change (fun X => X.map θ.toMonoidHom) '' Set.range H = Set.range K
  rw [← Set.range_comp, show (fun X => X.map θ.toMonoidHom) ∘ H = K ∘ e from funext hm]
  exact e.surjective.range_comp K

end PartTwo

section PartThree

theorem conditions_of_finite [Finite G] (P : Subgroup G → Prop) : MaxOn G P ∧ MinOn G P :=
  ⟨fun H _ hm => let ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition ⟨H, hm⟩
    ⟨n, fun i hi => (hn i hi).symm⟩,
   fun _ _ hm => let ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition hm
    ⟨n, fun i hi => (hn i hi).symm⟩⟩

/-- Part 3: `ℛ(G)` is one orbit, and `S` is the stabiliser of the point `{H₁, …, Hᵣ}`. -/
theorem count [Finite G] {r : ℕ} {H : Fin r → Subgroup G} (hH : IsRemak H) :
    Nat.card {α : centralAut G //
        (fun X => X.map (α : MulAut G).toMonoidHom) '' Set.range H = Set.range H} *
      Nat.card (RemakSets G) = Nat.card (centralAut G) := by
  obtain ⟨hmax, hmin⟩ := conditions_of_finite (G := G) fun N => N.Normal
  have : MulAction.IsPretransitive (centralAut G) (RemakSets G) := ⟨transitive hmax hmin⟩
  let R : RemakSets G := ⟨Set.range H, r, H, hH, rfl⟩
  rw [← Subgroup.card_mul_index (MulAction.stabilizer (centralAut G) R),
    MulAction.index_stabilizer_of_transitive (centralAut G) R]
  exact congrArg (· * _) (Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩))

end PartThree

/-- grp.series.remak-decompositions-and-central-automorphisms.proof-assemble-the-exchange-isomorphisms.
The first clause is part 2 of grp.series.exchange-property, which gives the numbering that part 1
speaks of. -/
theorem remak_decompositions (G : Type u) [Group G] [Nontrivial G]
    (hmax : MaxOn G fun N => N.Normal) (hmin : MinOn G fun N => N.Normal) :
    (∀ (r s : ℕ) (H : Fin r → Subgroup G) (K : Fin s → Subgroup G), IsRemak H → IsRemak K →
      ∃ e : Fin r ≃ Fin s, Numbered H (K ∘ e)) ∧
    (∀ (r : ℕ) (H K : Fin r → Subgroup G), IsRemak H → IsRemak K → Numbered H K →
      ∃ θ : MulAut G, θ ∈ centralAut G ∧
        (∀ x, θ x = (List.ofFn fun i => pr K i (pr H i x)).prod) ∧
        (∀ h : Fin r → G, (∀ i, h i ∈ H i) →
          θ (List.ofFn h).prod = (List.ofFn fun i => pr K i (h i)).prod) ∧
        ∀ i, (H i).map θ.toMonoidHom = K i) ∧
    (∀ (α : MulAut G) (r : ℕ) (H : Fin r → Subgroup G), IsRemak H →
      IsRemak fun i => (H i).map α.toMonoidHom) ∧
    (∀ R R' : RemakSets G, ∃ α : centralAut G, α • R = R') ∧
    (Finite G → ∀ (r : ℕ) (H : Fin r → Subgroup G), IsRemak H →
      Nat.card (RemakSets G) = Nat.card (centralAut G) / Nat.card {α : centralAut G //
        (fun X => X.map (α : MulAut G).toMonoidHom) '' Set.range H = Set.range H}) := by
  refine ⟨fun r s H K => exchange hmax hmin, fun r H K => exists_theta,
    fun α r H hH => isRemak_map hH α, transitive hmax hmin, fun _ r H hH => ?_⟩
  have : Finite (MulAut G) := Finite.of_injective (fun α : MulAut G => (α : G → G))
    DFunLike.coe_injective
  have : Nonempty {α : centralAut G //
      (fun X => X.map (α : MulAut G).toMonoidHom) '' Set.range H = Set.range H} :=
    ⟨1, (Set.image_congr fun X _ => Subgroup.map_id X).trans (Set.image_id _)⟩
  rw [← count hH, Nat.mul_div_cancel_left _ Nat.card_pos]

end Arche.Lessons.GroupSeries.RemakCentralAutomorphisms
