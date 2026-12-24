import Arche.Lessons.LieRepresentations.Casimir
import Arche.Lessons.LieStructure.Serre
import Arche.Lessons.LieStructure.Weights

/-! `ring.lie-structure.weyl-character.proof`, step 3: the Casimir operator of the Killing form acts
on a vector of highest weight `μ` as the number `(μ+ρ, μ+ρ) - (ρ, ρ)`. -/
namespace Arche.Lessons.LieStructure.CasimirValue
open Module LieAlgebra LieModule LieAlgebras.Semisimple Shared Toral RootSpaces Roots Base Weights
open LieRepresentations
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
variable {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}

omit [Fintype ι] in
/-- `ρ` is half the sum of the positive roots. -/
noncomputable def rho (P : Set (Dual ℂ H)) : Dual ℂ H := (1 / 2 : ℂ) • ∑ᶠ α ∈ P, α

/-- The number `c(μ)`. -/
noncomputable def c (P : Set (Dual ℂ H)) (l : Dual ℂ H) : ℂ :=
  form hL hH (l + rho P) (l + rho P) - form hL hH (rho P) (rho P)

lemma form_add' (x y z : Dual ℂ H) : form hL hH z (x + y) = form hL hH z x + form hL hH z y := by
  rw [form_comm, form_add, form_comm hL hH x, form_comm hL hH y]
lemma form_smul' (k : ℂ) (x z : Dual ℂ H) : form hL hH z (k • x) = k * form hL hH z x := by
  rw [form_comm, form_smul, form_comm]
lemma form_sum' {κ : Type*} (s : Finset κ) (f : κ → Dual ℂ H) (z : Dual ℂ H) :
    form hL hH z (∑ i ∈ s, f i) = ∑ i ∈ s, form hL hH z (f i) := by
  simp only [form_eq, map_sum]

lemma c_eq [Fintype P] (l : Dual ℂ H) :
    c hL hH P l = form hL hH l l + ∑ α : P, form hL hH l α := by
  have : (∑ᶠ α ∈ P, α : Dual ℂ H) = ∑ α : P, (α : Dual ℂ H) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite P)]
    exact (Finset.sum_subtype _ (fun x => by simp) _)
  rw [c, rho, this, ← form_sum']
  simp only [form_add, form_add', form_smul, form_smul',
    form_comm hL hH (∑ α : P, (α : Dual ℂ H)) l]
  ring

omit [FiniteDimensional ℂ L] in
lemma dual_independent {κ : Type*} [Fintype κ] [DecidableEq κ] {β : LinearMap.BilinForm ℂ L}
    {x y : κ → L} (h : Casimir.Dual β x y) : LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff]
  intro k hk j
  have := congrArg (fun z => β z (y j)) hk
  simpa [LinearMap.sum_apply, h _ j] using this

include hL hH in
/-- Step 3. -/
theorem exists_casimir (hb : IsBase a P) : ∃ (κ : Type u) (_ : Fintype κ) (x y : κ → L),
    ∀ (V : Type w) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V],
      (∀ (z : L) (v : V), ⁅z, ∑ i, ⁅x i, ⁅y i, v⁆⁆⁆ = ∑ i, ⁅x i, ⁅y i, ⁅z, v⁆⁆⁆) ∧
      ∀ (v : V) (l : Dual ℂ H), IsHighest P v l → ∑ i, ⁅x i, ⁅y i, v⁆⁆ = c hL hH P l • v := by
  classical
  have fP := (roots_finite hH.1).subset hb.sub
  have := fP.fintype
  have kz {α β : Dual ℂ H} (h : α + β ≠ 0) {x y : L} (hx : x ∈ rootSpace H α)
      (hy : y ∈ rootSpace H β) : killingForm ℂ L x y = 0 := killing_zero hH.1 h hx hy
  have ksymm (x y : L) : killingForm ℂ L x y = killingForm ℂ L y x := traceForm_comm ℂ L L x y
  have ex (α : P) : ∃ x ∈ rootSpace H (α : Dual ℂ H), ∃ y ∈ rootSpace H (-(α : Dual ℂ H)),
      killingForm ℂ L x y = 1 := by
    obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hb.sub α.2).2
    obtain ⟨y, hy, no⟩ := pairing hL hH.1 hx nx
    exact ⟨x, hx, (killingForm ℂ L x y)⁻¹ • y, Submodule.smul_mem _ _ hy, by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ no]⟩
  choose X hX Y hY hXY using ex
  let u := finBasis ℂ H
  let u' : Fin (finrank ℂ H) → H := fun i => t hL hH (u.coord i)
  have uu (i j) : killingForm ℂ L (u i : L) (u' j) = if i = j then 1 else 0 := by
    rw [ksymm, t_spec, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  have zs (h : H) : (h : L) ∈ rootSpace H 0 := by rw [zero_space hL hH]; exact h.2
  have p0 (α : P) : (α : Dual ℂ H) ≠ 0 := (hb.sub α.2).1
  have pp (α β : P) : (α : Dual ℂ H) + β ≠ 0 := by
    intro z
    obtain ⟨k, hk⟩ := hb.coord _ α.2
    obtain ⟨m, hm⟩ := hb.coord _ β.2
    have : ∑ i, (k + m) i • a i = ∑ i, (0 : ι → ℕ) i • a i := by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero]
      rw [← hk, ← hm, z]
    have := hb.injective this
    apply p0 α
    rw [hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun this i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rw [show k i = 0 by omega, zero_smul]
  let x : Fin (finrank ℂ H) ⊕ (P ⊕ P) → L := Sum.elim (fun i => u i) (Sum.elim X Y)
  let y : Fin (finrank ℂ H) ⊕ (P ⊕ P) → L := Sum.elim (fun i => u' i) (Sum.elim Y X)
  have dual : Casimir.Dual (killingForm ℂ L) x y := by
    rintro (i | α | α) (j | β | β)
    · simpa [x, y] using uu i j
    · simpa [x, y] using kz (by simpa using p0 β) (zs (u i)) (hY β)
    · simpa [x, y] using kz (by simpa using p0 β) (zs (u i)) (hX β)
    · simpa [x, y] using kz (by simpa using p0 α) (hX α) (zs (u' j))
    · change killingForm ℂ L (X α) (Y β) = _
      by_cases e : α = β
      · subst e; rw [hXY, if_pos rfl]
      · rw [kz (fun h => e (Subtype.ext (add_neg_eq_zero.mp h))) (hX α) (hY β), if_neg (by simpa using e)]
    · simpa [x, y] using kz (pp α β) (hX α) (hX β)
    · simpa [x, y] using kz (by simpa using p0 α) (hY α) (zs (u' j))
    · simpa [x, y] using kz (fun h => pp α β (by
        rw [← neg_add, neg_eq_zero] at h; exact h)) (hY α) (hY β)
    · change killingForm ℂ L (Y α) (X β) = _
      by_cases e : α = β
      · subst e; rw [ksymm, hXY, if_pos rfl]
      · rw [kz (fun h => e (Subtype.ext (neg_add_eq_zero.mp h))) (hY α) (hX β), if_neg (by simpa using e)]
  have dual' : Casimir.Dual (killingForm ℂ L) y x := fun i j => by
    rw [ksymm, dual j i]; simp only [eq_comm]
  have card : Fintype.card (Fin (finrank ℂ H) ⊕ (P ⊕ P)) = finrank ℂ L := by
    rw [Serre.finrank_eq hL hH, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    congr 1
    have un : roots H = P ∪ Neg.neg '' P := by
      ext β
      constructor
      · intro h
        rcases hb.sign β h with h | h
        · exact .inl h
        · exact .inr ⟨-β, h, neg_neg β⟩
      · rintro (h | ⟨α, h, rfl⟩)
        · exact hb.sub h
        · exact neg_root hL hH (hb.sub h)
    rw [un, Set.ncard_union_eq ?_ fP (fP.image _), Set.ncard_image_of_injective _ neg_injective,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [Set.disjoint_left]
    rintro _ h ⟨α, h', rfl⟩
    exact pp ⟨_, h⟩ ⟨_, h'⟩ (neg_add_cancel α)
  let bx : Basis _ ℂ L := Basis.mk (dual_independent dual)
    ((dual_independent dual).span_eq_top_of_card_eq_finrank' card).ge
  let by' : Basis _ ℂ L := Basis.mk (dual_independent dual')
    ((dual_independent dual').span_eq_top_of_card_eq_finrank' card).ge
  have ebx : ⇑bx = x := Basis.coe_mk _ _
  have eby : ⇑by' = y := Basis.coe_mk _ _
  let eq : ULift.{u} (Fin (finrank ℂ H)) ⊕ (P ⊕ P) ≃ Fin (finrank ℂ H) ⊕ (P ⊕ P) :=
    Equiv.sumCongr Equiv.ulift (Equiv.refl _)
  refine ⟨ULift.{u} (Fin (finrank ℂ H)) ⊕ (P ⊕ P), inferInstance, x ∘ eq, y ∘ eq, ?_⟩
  intro V _ _ _ _
  have op (v : V) : ∑ i, ⁅(x ∘ eq) i, ⁅(y ∘ eq) i, v⁆⁆ = ∑ i, ⁅x i, ⁅y i, v⁆⁆ :=
    Equiv.sum_comp eq fun i => ⁅x i, ⁅y i, v⁆⁆
  have op' (v : V) : ∑ i, ⁅x i, ⁅y i, v⁆⁆ = Casimir.operator V bx by' v := by
    rw [Casimir.operator, LinearMap.sum_apply, ebx, eby]; rfl
  constructor
  · intro z v
    rw [op, op, op', op']
    have inv : Casimir.Invariant (killingForm ℂ L) := fun x y z =>
      traceForm_apply_lie_apply ℂ L L x y z
    exact LinearMap.congr_fun (Casimir.commutes (V := V) inv
      (show Casimir.Dual (killingForm ℂ L) bx by' by rw [ebx, eby]; exact dual) z) v
  · intro v l hv
    rw [op, Fintype.sum_sum_type, Fintype.sum_sum_type, c_eq, add_smul]
    congr 1
    · change ∑ i, ⁅(u i : L), ⁅(u' i : L), v⁆⁆ = _
      have t1 : ∑ i, l (u i) • u' i = t hL hH l := by
        have : ∑ i, l (u i) • u.coord i = l := u.ext fun j => by
          simp
        conv_rhs => rw [← this, map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
      rw [form_eq, ← t1, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv.2.1, lie_smul, hv.2.1, smul_smul, map_smul, smul_eq_mul, mul_comm]
    · have r1 (α : P) : ⁅X α, ⁅Y α, v⁆⁆ = form hL hH l α • v := by
        rw [leibniz_lie, hv.2.2 α α.2 _ (hX α), lie_zero, add_zero, lie_opposite hL hH (hX α) (hY α),
          hXY, one_smul, hv.2.1, form_eq]
      have r2 (α : P) : ⁅Y α, ⁅X α, v⁆⁆ = 0 := by rw [hv.2.2 α α.2 _ (hX α), lie_zero]
      change ∑ α, ⁅X α, ⁅Y α, v⁆⁆ + ∑ α, ⁅Y α, ⁅X α, v⁆⁆ = _
      simp only [r1, r2, Finset.sum_const_zero, add_zero, Finset.sum_smul]

end Arche.Lessons.LieStructure.CasimirValue
