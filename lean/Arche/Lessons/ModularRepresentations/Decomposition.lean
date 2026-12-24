import Arche.Lessons.ModularRepresentations.BrauerCharacters
import Arche.Lessons.ModularRepresentations.DecompositionTraces

/-! The decomposition matrix `D`, and the Cartan matrix as `DᵀD`. -/

namespace Arche.Lessons.ModularRepresentations.Decomposition

open Module IsLocalRing MonoidAlgebra Shared ProjectiveHead ProjectiveMaps Projective
  ProjectiveCharactersReduction ProjectiveCharactersLift BrauerCharactersLift BrauerCharactersBasic
  ProjectiveCharactersTrace ProjectiveCharacters DecompositionTraces
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
universe u v w

variable (p : ℕ) [Fact p.Prime] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
  [Field K] [IsAlgClosed K] [CharP K p] {res : O →+* K} (hres : Function.Surjective res)
  {G : Type*} [Group G] [Fintype G]
  {F : Type*} [Field F] [IsAlgClosed F] [Algebra O F] (hF : Function.Injective (algebraMap O F))
  -- the simple `K[G]`-modules
  {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, AddCommGroup (S i)]
  [∀ i, Module K[G] (S i)] [∀ i, Module K (S i)] [∀ i, IsScalarTower K K[G] (S i)]
  [∀ i, FiniteDimensional K (S i)] (hS : IsSimpleList K[G] S)
  -- their projective covers
  {P : ι → Type*} [∀ i, AddCommGroup (P i)]
  [∀ i, Module K[G] (P i)] [∀ i, Module K (P i)] [∀ i, IsScalarTower K K[G] (P i)]
  [∀ i, FiniteDimensional K (P i)] (hP : ∀ i, IsCover K[G] (P i) (S i))
  -- the lifts of these
  {Q : ι → Type*} [∀ i, AddCommGroup (Q i)]
  [∀ i, Module O[G] (Q i)] [∀ i, Module O (Q i)] [∀ i, IsScalarTower O O[G] (Q i)]
  [∀ i, Module.Finite O[G] (Q i)] [∀ i, Module.Projective O[G] (Q i)]
  {π : ∀ i, Q i →ₛₗ[res] P i} (hπ : ∀ i, IsReduction G (π i))
  -- the irreducible representations over `F`
  {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module F (V i)] [∀ i, Module F[G] (V i)] [∀ i, IsScalarTower F F[G] (V i)]
  [∀ i, FiniteDimensional F (V i)] (hV : IsSimpleList F[G] V)

variable (O F G V Q) in
/-- The decomposition matrix: `d_{ij} = dim Hom(V_i, F ⊗_O P̂_j)` is the number of times that `V_i`
occurs in `F ⊗_O P̂_j`. -/
def decomp : Matrix κ ι ℕ := fun i j => homDim F F[G] (V i) (Ext O F G (Q j))

variable (O F G) in
/-- `Φ_j`, the character of `F ⊗_O P̂_j`. -/
def Phi (L : Type*) [AddCommGroup L] [Module O L] [Module O[G] L] [IsScalarTower O O[G] L] (g : G) :
    F := LinearMap.trace F (Ext O F G L) (act F (Ext O F G L) g)

include hres in
/-- `Φ_P` is `φ_P` on the `p`-regular elements and `0` elsewhere. -/
theorem Phi_eq {L N : Type*} [AddCommGroup L] [Module O L] [Module O[G] L] [IsScalarTower O O[G] L]
    [Module.Finite O[G] L] [Module.Projective O[G] L] [AddCommGroup N] [Module K N] [Module K[G] N]
    [IsScalarTower K K[G] N] [FiniteDimensional K N] [Module.Projective K[G] N]
    {ρ : L →ₛₗ[res] N} (hρ : IsReduction G ρ) (g : G) :
    Phi O G F L g = if p ∣ orderOf g then 0 else algebraMap O F (phi p res N g) := by
  obtain ⟨h1, h2⟩ := free_of_projective (O := O) (G := G) L
  rw [Phi, trace_ext]
  split_ifs with hg
  · rw [trace_irregular p hres hρ hg, map_zero]
  · rw [trace_regular p hres hρ.toIsRed hg (act_pow O L (pow_orderOf_eq_one g))
      (f' := act K N g) (hρ.equiv g)]; rfl

/-- `⟨α, β⟩`, with the sum over the `p`-regular elements. -/
def form (α β : G → F) : F :=
  (Fintype.card G : F)⁻¹ * ∑ g : G with ¬ p ∣ orderOf g, α g⁻¹ * β g

omit [Fact p.Prime] [IsAlgClosed F] in
theorem form_sum {τ : Type*} [Fintype τ] (α : G → F) (x : τ → F) (β : τ → G → F) :
    form p α (fun g => ∑ l, x l * β l g) = ∑ l, x l * form p α (β l) := by
  simp only [form, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g _ => by ring

omit [Fact p.Prime] [IsAlgClosed F] in
theorem form_congr (α : G → F) {β β' : G → F} (h : ∀ g, ¬ p ∣ orderOf g → β g = β' g) :
    form p α β = form p α β' := by
  rw [form, form]
  exact congrArg _ (Finset.sum_congr rfl fun g hg => by rw [h g (Finset.mem_filter.mp hg).2])

variable (F res G) in
/-- `φ_M` with values in `F`. -/
def phiF (M : Type*) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]
    [FiniteDimensional K M] (g : G) : F := algebraMap O F (phi p res M g)

include hres hF in
/-- `⟨φ_P, φ_M⟩ = dim Hom(P, M)`. -/
theorem form_phi {N M : Type*} [AddCommGroup N] [Module K N] [Module K[G] N]
    [IsScalarTower K K[G] N] [FiniteDimensional K N] [Module.Projective K[G] N] [AddCommGroup M]
    [Module K M] [Module K[G] M] [IsScalarTower K K[G] M] [FiniteDimensional K M] :
    form p (phiF p res G F N) (phiF p res G F M) = homDim K K[G] N M := by
  rw [homDim_eq_pair p hres N M hF, pair, form]
  simp only [phiF, map_mul]

include hres hF hπ hP in
/-- The sum over the `p`-regular elements is a sum over `G`. -/
theorem form_full (j : ι) (β : G → F) : form p (phiF p res G F (P j)) β =
    (Fintype.card G : F)⁻¹ * ∑ g : G, Phi O G F (Q j) g⁻¹ * β g := by
  have := (hP j).projective
  rw [form, Finset.sum_filter]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  rw [Phi_eq p hres (hπ j), orderOf_inv, ite_not]
  split_ifs
  · rw [zero_mul]
  · rfl

/-! ### Step 1 -/
include hF hV in
/-- Step 1. `Φ_j = ∑ d_{ij} χ_i`. -/
theorem Phi_sum (j : ι) (g : G) :
    Phi O G F (Q j) g = ∑ i, (decomp O G F Q V i j : F) * chi F (V i) g := by
  have : CharZero F := charZero_of_injective_algebraMap hF
  have := (free_of_projective (O := O) (G := G) (Q j)).1
  exact chi_decompose F (Ext O F G (Q j)) hV g

include hres hF hP hπ hV in
/-- Step 1. `d_{ij} = ⟨φ_{P_j}, χ_i⟩`. -/
theorem decomp_eq (i : κ) (j : ι) :
    form p (phiF p res G F (P j)) (chi F (V i)) = decomp O G F Q V i j := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap hF
  rw [form_full p hres hF hP hπ]
  have one (l : κ) : (Fintype.card G : F)⁻¹ * ∑ g : G, chi F (V l) g⁻¹ * chi F (V i) g =
      if l = i then 1 else 0 := by
    rw [chi_pairing, homDim_list F hV]; push_cast; rfl
  have : (Fintype.card G : F)⁻¹ * ∑ g : G, Phi O G F (Q j) g⁻¹ * chi F (V i) g =
      ∑ l, (decomp O G F Q V l j : F) *
        ((Fintype.card G : F)⁻¹ * ∑ g : G, chi F (V l) g⁻¹ * chi F (V i) g) := by
    simp only [Phi_sum hF hV, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g _ => by ring
  rw [this]
  simp [one]

/-! ### Step 2 -/
include hres hF hS hP in
/-- The coefficients in a combination of the `φ_l` are found by pairing with `φ_{P_j}`. -/
theorem coefficient {β : G → F} {x : ι → F}
    (h : ∀ g : G, ¬ p ∣ orderOf g → β g = ∑ l, x l * phiF p res G F (S l) g) (j : ι) :
    form p (phiF p res G F (P j)) β = x j := by
  classical
  have := (hP j).projective
  rw [form_congr p _ h, form_sum]
  simp only [form_phi p hres hF, homDim_cover hS hP]
  simp

include hres hF hS hP hπ hV in
/-- Step 2, part (a): the equation. -/
theorem restrict (i : κ) (g : G) (hg : ¬ p ∣ orderOf g) :
    chi F (V i) g = ∑ j, (decomp O G F Q V i j : F) * phiF p res G F (S j) g := by
  have mem : (fun g : BrauerCharacters.Reg p G => chi F (V i) g.1) ∈
      BrauerCharacters.ClassFun p G F := fun g h hgh => chi_conj F (V i) hgh
  rw [← (BrauerCharacters.basis p hres hS hF).2] at mem
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp mem
  have eq (g : G) (hg : ¬ p ∣ orderOf g) :
      chi F (V i) g = ∑ l, x l * phiF p res G F (S l) g := by
    rw [← congrFun hx ⟨g, hg⟩, Finset.sum_apply]; rfl
  rw [eq g hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← decomp_eq p hres hF hP hπ hV, coefficient p hres hF hS hP eq]

/-! ### Step 3 -/
include p hres hF hS hP hπ hV in
/-- Step 3, part (b). -/
theorem reduction (i : κ) {L M : Type*} [AddCommGroup L] [Module O L] [Module O[G] L]
    [IsScalarTower O O[G] L] [Module.Free O L] [Module.Finite O L]
    (e : Ext O F G L ≃ₗ[F[G]] V i) [AddCommGroup M] [Module K M] [Module K[G] M]
    [IsScalarTower K K[G] M] [FiniteDimensional K M] {ρ : L →ₛₗ[res] M} (hρ : IsReduction G ρ)
    {l : ℕ} {Λ : Fin (l + 1) → Submodule K[G] M} (hΛ : IsChain Λ) (j : ι) :
    occurs Λ (S j) = decomp O G F Q V i j := by
  have : CharZero F := charZero_of_injective_algebraMap hF
  have eq (g : G) (hg : ¬ p ∣ orderOf g) :
      chi F (V i) g = ∑ j, (occurs Λ (S j) : F) * phiF p res G F (S j) g := by
    rw [← chi_congr F e, chi, trace_ext,
      trace_regular p hres hρ.toIsRed hg (act_pow O L (pow_orderOf_eq_one g))
        (f' := act K M g) (hρ.equiv g)]
    change algebraMap O F (phi p res M g) = _
    rw [phi_occurs p M hres hS hΛ, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_natCast]; rfl
  have := coefficient p hres hF hS hP eq j
  rw [decomp_eq p hres hF hP hπ hV] at this
  exact_mod_cast this.symm

/-! ### Step 4 -/
include p hres hF hP hπ hV in
/-- Step 4. `C = DᵀD`. -/
theorem cartan_eq : cartan K K[G] P = (decomp O G F Q V)ᵀ * decomp O G F Q V := by
  have : CharZero F := charZero_of_injective_algebraMap hF
  ext j l
  have := (hP j).projective
  have := (hP l).projective
  have h : (homDim K K[G] (P j) (P l) : F) =
      ∑ i, (decomp O G F Q V i l : F) * decomp O G F Q V i j := by
    rw [← form_phi p hres hF, ← Finset.sum_congr rfl fun i _ =>
      congrArg ((decomp O G F Q V i l : F) * ·) (decomp_eq p hres hF hP hπ hV i j), ← form_sum]
    refine form_congr p _ fun g hg => ?_
    rw [← Phi_sum hF hV, Phi_eq p hres (hπ l), ite_eq_right hg]; rfl
  change homDim K K[G] (P j) (P l) = _
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have h' : ((homDim K K[G] (P j) (P l) : ℕ) : F) =
      ((∑ i, decomp O G F Q V i j * decomp O G F Q V i l : ℕ) : F) := by
    rw [h]; push_cast
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact_mod_cast h'

include p hres hF hS hP hπ hV in
/-- Step 4. `det C ≠ 0`. -/
theorem det_ne_zero [DecidableEq ι] : ((cartan K K[G] P).map (Nat.cast : ℕ → ℤ)).det ≠ 0 := by
  have : CharZero F := charZero_of_injective_algebraMap hF
  intro h0
  let D : Matrix κ ι ℚ := (decomp O G F Q V).map (Nat.cast : ℕ → ℚ)
  have hC : (Dᵀ * D).det = 0 := by
    have : Dᵀ * D = ((cartan K K[G] P).map (Nat.cast : ℕ → ℤ)).map (Int.castRingHom ℚ) := by
      rw [cartan_eq p hres hF hP hπ hV]
      ext j l
      simp [D, Matrix.mul_apply]
    have h1 := (Int.castRingHom ℚ).map_det ((cartan K K[G] P).map (Nat.cast : ℕ → ℤ))
    rw [this]
    exact h1.symm.trans (by rw [h0, map_zero])
  obtain ⟨x, hx, hCx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hC
  -- `|Dx|² = xᵀCx = 0`
  have hD : D *ᵥ x = 0 := by
    rw [← dotProduct_self_eq_zero, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      ← Matrix.dotProduct_mulVec]
    rw [hCx]; simp
  -- `∑ x_j Φ_j = 0`
  have rel (g : G) (hg : ¬ p ∣ orderOf g) : (0 : F) = ∑ j, (x j : F) * phiF p res G F (P j) g := by
    have h1 (j) : phiF p res G F (P j) g = ∑ i, (decomp O G F Q V i j : F) * chi F (V i) g := by
      have := (hP j).projective
      rw [← Phi_sum hF hV, Phi_eq p hres (hπ j), ite_eq_right hg]; rfl
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    have h2 : ((∑ j, (decomp O G F Q V i j : ℚ) * x j : ℚ) : F) = 0 := by
      rw [show ∑ j, (decomp O G F Q V i j : ℚ) * x j = 0 from congrFun hD i, Rat.cast_zero]
    push_cast at h2
    rw [← zero_mul (chi F (V i) g), ← h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- pair with `φ_l`
  refine hx (funext fun l => ?_)
  classical
  have h3 : ∑ j, (x j : F) * form p (phiF p res G F (P j)) (phiF p res G F (S l)) = 0 := by
    simp only [form, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g hg => ?_
    have := rel g⁻¹ (by rw [orderOf_inv]; exact (Finset.mem_filter.mp hg).2)
    rw [← mul_zero ((Fintype.card G : F)⁻¹ * phiF p res G F (S l) g), this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 (j) : form p (phiF p res G F (P j)) (phiF p res G F (S l)) = if j = l then 1 else 0 := by
    have := (hP j).projective
    rw [form_phi p hres hF, homDim_cover hS hP]; push_cast; rfl
  simp only [h4, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3
  exact_mod_cast h3

include hres hF hS hP hπ hV in
/-- **grp.modular-representations.decomposition.proof** — `D = decomp O G F Q V` for the complete
lists `S` and `V` of the simple modules over `K` and over `F`, the projective covers `P` of the `S_j`
and lifts `Q` of these. -/
theorem decomposition :
    -- (a)
    (∀ i (g : G), ¬ p ∣ orderOf g → LinearMap.trace F (V i) (act F (V i) g) =
      ∑ j, (decomp O G F Q V i j : F) * algebraMap O F (phi p res (S j) g)) ∧
    (∀ D' : Matrix κ ι F, (∀ i (g : G), ¬ p ∣ orderOf g → LinearMap.trace F (V i) (act F (V i) g) =
      ∑ j, D' i j * algebraMap O F (phi p res (S j) g)) →
      D' = (decomp O G F Q V).map (Nat.cast : ℕ → F)) ∧
    -- (b)
    (∀ i (L : Type u) [AddCommGroup L] [Module O L] [Module O[G] L] [IsScalarTower O O[G] L]
      [Module.Free O L] [Module.Finite O L], Nonempty (Ext O F G L ≃ₗ[F[G]] V i) →
      ∀ (M : Type v) [AddCommGroup M] [Module K M] [Module K[G] M] [IsScalarTower K K[G] M]
        [FiniteDimensional K M] (ρ : L →ₛₗ[res] M), IsReduction G ρ →
      ∀ (l : ℕ) (Λ : Fin (l + 1) → Submodule K[G] M), IsChain Λ →
      ∀ j, occurs Λ (S j) = decomp O G F Q V i j) ∧
    -- (c)
    cartan K K[G] P = (decomp O G F Q V)ᵀ * decomp O G F Q V ∧
    (cartan K K[G] P).IsSymm ∧
    (∀ [DecidableEq ι], ((cartan K K[G] P).map (Nat.cast : ℕ → ℤ)).det ≠ 0) := by
  have hC := cartan_eq p hres hF hP hπ hV
  refine ⟨restrict p hres hF hS hP hπ hV, fun D' h => ?_,
    fun i L _ _ _ _ _ _ ⟨e⟩ M _ _ _ _ _ ρ hρ l Λ hΛ j => reduction p hres hF hS hP hπ hV i e hρ hΛ j,
    hC, ?_, det_ne_zero p hres hF hS hP hπ hV⟩
  · ext i j
    rw [← coefficient p hres hF hS hP (h i) j]
    exact decomp_eq p hres hF hP hπ hV i j
  · rw [Matrix.IsSymm, hC, Matrix.transpose_mul, Matrix.transpose_transpose]

end
end Arche.Lessons.ModularRepresentations.Decomposition
