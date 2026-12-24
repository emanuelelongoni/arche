import Arche.Lessons.Blocks.Shared
import Arche.Lessons.ModularRepresentations.Relative

namespace Arche.Lessons.Blocks.DefectGroup

open MonoidAlgebra Shared
open scoped Pointwise
noncomputable section

variable {K : Type*} [Field K] {G : Type*} [Group G] [Finite G]

/-- `D` is minimal among the subgroups with `b ∈ A_D^G`. -/
def IsDefect (b : Subalgebra.center K K[G]) (D : Subgroup G) : Prop :=
  b ∈ I K D ∧ ∀ E : Subgroup G, E < D → b ∉ I K E

/-- Step 1. A primitive idempotent in a sum of ideals lies in one of them. -/
theorem idempotent_mem {b : Subalgebra.center K K[G]} (hb : Primitive b) {ι : Type*} (s : Finset ι)
    (J : ι → Ideal (Subalgebra.center K K[G])) (h : b ∈ ⨆ i ∈ s, J i) : ∃ i ∈ s, b ∈ J i :=
  hb.mem_of_mem_sum s J h

/-- Step 2. `A_H^G A_Q^G ⊆ ∑_g A_{H ∩ gQg⁻¹}^G`. -/
theorem mul_mem_sum {H Q : Subgroup G} {x y : Subalgebra.center K K[G]} (hx : x ∈ I K H)
    (hy : y ∈ I K Q) : ∃ s : Finset G, x * y ∈ ⨆ g ∈ s, I K (H ⊓ MulAut.conj g • Q) := by
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨a', ha', ea'⟩ := hy
  have hy : Fixed ⊤ (y : K[G]) := fixed_top.2 y.2
  obtain ⟨s, hs⟩ := tr_mackey H Q ha'
  have f (g : G) : Fixed (H ⊓ MulAut.conj g • Q) (a * cj g a') :=
    (ha.mono inf_le_left).mul ((ha'.conj g).mono inf_le_right)
  have e : ((x * y : Subalgebra.center K K[G]) : K[G]) =
      ∑ g ∈ s, tr (H ⊓ MulAut.conj g • Q) ⊤ (a * cj g a') := by
    change (x : K[G]) * y = _
    rw [← ea, tr_mul le_top hy ha, ← ea', hs, Finset.mul_sum]
    have : tr H ⊤ (∑ g ∈ s, a * tr (H ⊓ MulAut.conj g • Q) H (cj g a')) =
        ∑ g ∈ s, tr H ⊤ (a * tr (H ⊓ MulAut.conj g • Q) H (cj g a')) := by
      simp only [tr, map_sum]; exact Finset.sum_comm
    rw [this]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_tr inf_le_left ha ((ha'.conj g).mono inf_le_right), tr_tr inf_le_left le_top (f g)]
  refine ⟨s, ?_⟩
  let t (g : G) : Subalgebra.center K K[G] :=
    ⟨tr (H ⊓ MulAut.conj g • Q) ⊤ (a * cj g a'), fixed_top.1 (tr_fixed (f g))⟩
  have : x * y = ∑ g ∈ s, t g := Subtype.ext (by rw [e, AddSubmonoidClass.coe_finsetSum])
  rw [this]
  exact Submodule.sum_mem _ fun g hg => Submodule.mem_iSup_of_mem g (Submodule.mem_iSup_of_mem hg ⟨_, f g, rfl⟩)

/-- Step 3. `D` is a `p`-group. -/
theorem isPGroup (p : ℕ) [Fact p.Prime] [CharP K p] {b : Subalgebra.center K K[G]}
    {D : Subgroup G} (hD : IsDefect b D) : IsPGroup p D := by
  let P : Sylow p D := default
  let P' : Subgroup G := (P : Subgroup D).map D.subtype
  have l : P' ≤ D := Subgroup.map_subtype_le _
  obtain ⟨a, ha, ea⟩ := hD.1
  have n : ((P'.relIndex D : ℕ) : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p, Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective D.subtype_injective]
    exact P.not_dvd_index
  have hb : b ∈ I K P' := by
    have ha' : Fixed D (((P'.relIndex D : ℕ) : K)⁻¹ • a) := fun h hh => by rw [map_smul, ha h hh]
    refine ⟨_, ha'.mono l, ?_⟩
    rw [← tr_tr l le_top (ha'.mono l), tr_of_fixed ha' l, card_cosets, smul_inv_smul₀ n, ea]
  have e : P' = D := by
    by_contra h
    exact hD.2 P' (lt_of_le_of_ne l h) hb
  rw [← e]
  exact P.isPGroup.map D.subtype

/-- Step 3. Every `H` with `b ∈ A_H^G` contains a conjugate of `D`. -/
theorem conj_le {b : Subalgebra.center K K[G]} (hb : Primitive b)
    {D H : Subgroup G} (hD : IsDefect b D) (hH : b ∈ I K H) : ∃ g : G, MulAut.conj g • D ≤ H := by
  obtain ⟨s, hs⟩ := mul_mem_sum hD.1 hH
  rw [hb.2.1] at hs
  obtain ⟨g, -, hg⟩ := idempotent_mem hb s _ hs
  have e : D ⊓ MulAut.conj g • H = D := by
    by_contra h
    exact hD.2 _ (lt_of_le_of_ne inf_le_left h) hg
  refine ⟨g⁻¹, fun x hx => ?_⟩
  have := (inf_eq_left.1 e) (mem_conj.1 hx)
  rw [mem_conj] at this
  simpa [mul_assoc] using this

/-- If `H` has the minimal property too, it is a conjugate of `D`. -/
theorem conj_eq {b : Subalgebra.center K K[G]} (hb : Primitive b)
    {D H : Subgroup G} (hD : IsDefect b D) (hH : IsDefect b H) : ∃ g : G, H = MulAut.conj g • D := by
  obtain ⟨g, hg⟩ := conj_le hb hD hH.1
  obtain ⟨g', hg'⟩ := conj_le hb hH hD.1
  have c (g : G) (Q : Subgroup G) : Nat.card (MulAut.conj g • Q : Subgroup G) = Nat.card Q :=
    (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) Q).toEquiv).symm
  refine ⟨g, (Subgroup.eq_of_le_of_card_ge hg ?_).symm⟩
  rw [c, ← c g']
  exact Subgroup.card_le_of_le hg'

/-! ### Modules -/
section Modules
open ModularRepresentations ModularRepresentations.Shared ModularRepresentations.Relative
variable {M : Type*} [AddCommGroup M] [Module K[G] M] {D : Subgroup G} [Module K[D] M]
  [IsScalarTower K[D] K[G] M]

/-- `M` belongs to the block `b`: the idempotent acts as the identity. -/
def Belongs (b : Subalgebra.center K K[G]) (M : Type*) [AddCommGroup M] [Module K[G] M] : Prop :=
  ∀ m : M, (b : K[G]) • m = m

omit [Finite G] in
theorem comm_incl {a : K[G]} (ha : Fixed D a) (x : K[D]) : a * incl K D x = incl K D x * a := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
  | single d c =>
    have e : incl K D (single d c) = c • single (d : G) 1 := by simp [incl]
    have h := ha d d.2
    have e' : (single (d : G)⁻¹ 1 * single (d : G) 1 : K[G]) = 1 := by
      simp [single_mul_single, one_def]
    rw [e, smul_mul_assoc, mul_smul_comm]
    conv_lhs => rw [← h, cj_apply, mul_assoc _ _ (single (d : G) 1), e', mul_one]

/-- Step 4. Multiplication by `a` with `Tr(a) = b` has the trace `1`. -/
theorem isTrace {b : Subalgebra.center K K[G]} (hb : b ∈ I K D) (hM : Belongs b M) :
    IsTrace K D M := by
  obtain ⟨a, ha, ea⟩ := hb
  let θ : M →ₗ[K[D]] M :=
    { toFun m := a • m
      map_add' := smul_add a
      map_smul' x m := by
        rw [res_smul, RingHom.id_apply, res_smul, smul_smul, smul_smul, comm_incl ha] }
  refine ⟨θ, LinearMap.ext fun m => ?_⟩
  rw [Tr_apply Quotient.out (fun c => QuotientGroup.out_eq' c)]
  calc _ = ∑ c : G ⧸ D, cj c.out a • m := by
        refine Finset.sum_congr rfl fun c _ => ?_
        change el K c.out • a • el K c.out⁻¹ • m = _
        rw [smul_smul, smul_smul, cj_apply]
    _ = (b : K[G]) • m := by rw [← Finset.sum_smul, ← ea, tr, cosets_top]
    _ = m := hM m

end Modules

/-- **`grp.modular-representations.defect-group.proof`.** -/
theorem defectGroup (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [IsAlgClosed K] [CharP K p]
    (G : Type*) [Group G] [Finite G] (b : Subalgebra.center K K[G]) (hb : Primitive b) :
    (∃ D, IsDefect b D) ∧ ∀ D : Subgroup G, IsDefect b D →
      -- (a)
      (IsPGroup p D ∧ (∀ H : Subgroup G, b ∈ I K H → ∃ g : G, MulAut.conj g • D ≤ H) ∧
        ∀ H : Subgroup G, IsDefect b H → ∃ g : G, H = MulAut.conj g • D) ∧
      -- (b)
      ∀ (M : Type*) [AddCommGroup M] [Module K[G] M] [Module K[D] M] [IsScalarTower K[D] K[G] M],
        Belongs b M → ModularRepresentations.Relative.IsTrace K D M := by
  refine ⟨?_, fun D hD => ⟨⟨isPGroup p hD, fun H => conj_le hb hD, fun H => conj_eq hb hD⟩,
    fun M _ _ _ _ hM => isTrace hD.1 hM⟩⟩
  have h : b ∈ I K (⊤ : Subgroup G) := by
    refine ⟨b, fixed_top.2 b.2, ?_⟩
    rw [tr_of_fixed (fixed_top.2 b.2) le_rfl, card_cosets]; simp
  obtain ⟨D, hD, m⟩ := (Set.toFinite {D : Subgroup G | b ∈ I K D}).exists_minimal ⟨⊤, h⟩
  exact ⟨D, hD, fun E hE hbE => absurd (m hbE hE.le) (not_le_of_gt hE)⟩

end
end Arche.Lessons.Blocks.DefectGroup
