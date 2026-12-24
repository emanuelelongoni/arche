import Arche.Lessons.GroupCovers.Hopf
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
Hopf's formula for a cyclic group and for the free abelian group with two generators.
-/

namespace Arche.Lessons.GroupCovers.Torus

open Subgroup Hopf Presentations
open scoped commutatorElement

/-! ### Cyclic groups -/

/-- The free group with one generator is abelian, so Hopf's quotient is trivial. -/
lemma cyclic (G : Type*) [Group G] [IsCyclic G] : Subsingleton (H2 G) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  let π : FreeGroup Unit →* G := FreeGroup.lift fun _ => g
  have hπ : Function.Surjective π := fun x => by
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp (hg x)
    exact ⟨FreeGroup.of () ^ n, by simp [π]⟩
  have com (x y : FreeGroup Unit) : x * y = y * x :=
    FreeGroup.mulEquivIntOfUnique.injective (by rw [map_mul, map_mul, mul_comm])
  have triv : commutator (FreeGroup Unit) = ⊥ := by
    rw [eq_bot_iff, commutator_def, commutator_le]
    intro x _ y _
    exact commutatorElement_eq_one_iff_mul_comm.mpr (com x y)
  obtain ⟨e⟩ := formula π hπ
  have one (x : FreeGroup Unit) (hx : x ∈ commutator (FreeGroup Unit)) : x = 1 := by
    rwa [triv, mem_bot] at hx
  have : Subsingleton ↥(π.ker ⊓ commutator (FreeGroup Unit)) :=
    ⟨fun x y => Subtype.ext ((one _ x.2.2).trans (one _ y.2.2).symm)⟩
  have : Subsingleton (Hopf π) := QuotientGroup.mk_surjective.subsingleton
  exact e.injective.subsingleton

/-! ### Commutators that are central -/

section
variable {B : Type*} [Group B] (cen : ∀ x y : B, ⁅x, y⁆ ∈ center B)
include cen

lemma mul_left (x y z : B) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  have h := mem_center_iff.mp (cen y z) x
  calc ⁅x * y, z⁆ = (x * ⁅y, z⁆) * z * x⁻¹ * z⁻¹ := by simp only [commutatorElement_def]; group
    _ = ⁅y, z⁆ * ⁅x, z⁆ := by rw [h]; simp only [commutatorElement_def]; group
    _ = _ := (mem_center_iff.mp (cen y z) _).symm

lemma mul_right (x y z : B) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  have h := mem_center_iff.mp (cen x z) y
  calc ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆) * y⁻¹ := by simp only [commutatorElement_def]; group
    _ = _ := by rw [h]; group

/-- If `a` and `b` generate the group, every commutator is a power of `[a,b]`. -/
lemma powers {a b : B} (gen : closure {a, b} = ⊤) (x y : B) : ⁅x, y⁆ ∈ zpowers ⁅a, b⁆ := by
  let L (z : B) : B →* B := MonoidHom.mk' (fun x => ⁅x, z⁆) fun x y => mul_left cen x y z
  let R (x : B) : B →* B := MonoidHom.mk' (fun z => ⁅x, z⁆) fun y z => mul_right cen x y z
  have base (u : B) (hu : u ∈ ({a, b} : Set B)) (x : B) : ⁅x, u⁆ ∈ zpowers ⁅a, b⁆ := by
    have : closure {a, b} ≤ (zpowers ⁅a, b⁆).comap (L u) := by
      rw [closure_le]
      rintro v hv
      show ⁅v, u⁆ ∈ zpowers ⁅a, b⁆
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rw [commutatorElement_self]; exact one_mem _
      · rw [← inv_mem_iff, commutatorElement_inv]; exact mem_zpowers _
      · exact mem_zpowers _
      · rw [commutatorElement_self]; exact one_mem _
    exact this (gen ▸ mem_top x)
  have : closure {a, b} ≤ (zpowers ⁅a, b⁆).comap (R x) := by
    rw [closure_le]
    exact fun u hu => base u hu x
  exact this (gen ▸ mem_top y)
end

/-! ### The matrices -/

/-- The upper triangular matrix with ones on the diagonal and the entries `x`, `y` and `z`. -/
def h (x y z : ℤ) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨!![1, x, z; 0, 1, y; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

lemma h_mul (x y z x' y' z' : ℤ) :
    h x y z * h x' y' z' = h (x + x') (y + y') (z + z' + x * y') := by
  apply Subtype.ext
  show !![1, x, z; 0, 1, y; 0, 0, 1] * !![1, x', z'; 0, 1, y'; 0, 0, 1] =
    !![1, x + x', z + z' + x * y'; 0, 1, y + y'; 0, 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma h_one : h 0 0 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h]

lemma h_inv (x y z : ℤ) : (h x y z)⁻¹ = h (-x) (-y) (x * y - z) := by
  apply inv_eq_of_mul_eq_one_right
  rw [h_mul, ← h_one]
  congr 1 <;> ring

lemma h_inj {x y z x' y' z' : ℤ} (e : h x y z = h x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  have (i j : Fin 3) := congrFun (congrFun (congrArg Subtype.val e) i) j
  exact ⟨by simpa [h] using this 0 1, by simpa [h] using this 1 2, by simpa [h] using this 0 2⟩

/-- The group of these matrices. -/
def U : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) where
  carrier := {m | ∃ x y z, m = h x y z}
  one_mem' := ⟨0, 0, 0, h_one.symm⟩
  mul_mem' := by rintro _ _ ⟨x, y, z, rfl⟩ ⟨x', y', z', rfl⟩; exact ⟨_, _, _, h_mul ..⟩
  inv_mem' := by rintro _ ⟨x, y, z, rfl⟩; exact ⟨_, _, _, h_inv ..⟩

def u (x y z : ℤ) : U := ⟨h x y z, x, y, z, rfl⟩

lemma u_mul (x y z x' y' z' : ℤ) :
    u x y z * u x' y' z' = u (x + x') (y + y') (z + z' + x * y') := Subtype.ext (h_mul ..)

lemma u_comm (x y z x' y' z' : ℤ) : ⁅u x y z, u x' y' z'⁆ = u 0 0 (x * y' - x' * y) := by
  apply Subtype.ext
  show h x y z * h x' y' z' * (h x y z)⁻¹ * (h x' y' z')⁻¹ = h _ _ _
  rw [h_inv, h_inv, h_mul, h_mul, h_mul]
  congr 1 <;> ring

lemma u_center (z : ℤ) : u 0 0 z ∈ center U := by
  rw [mem_center_iff]
  rintro ⟨_, x', y', z', rfl⟩
  show u x' y' z' * u 0 0 z = u 0 0 z * u x' y' z'
  rw [u_mul, u_mul]
  congr 1 <;> ring

lemma U_comm_central (v w : U) : ⁅v, w⁆ ∈ center U := by
  obtain ⟨_, x, y, z, rfl⟩ := v
  obtain ⟨_, x', y', z', rfl⟩ := w
  exact (u_comm x y z x' y' z') ▸ u_center _

lemma u_pow (k : ℤ) : u 0 0 1 ^ k = u 0 0 k := by
  let f : Multiplicative ℤ →* U := MonoidHom.mk' (fun k => u 0 0 k.toAdd) fun k l => by
    rw [u_mul]; congr 1; simp
  have := map_zpow f (.ofAdd 1) k
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at this
  exact this.symm

/-! ### Two commuting generators -/

/-- The free group with the generators `a` and `b`. -/
abbrev F := FreeGroup Bool
abbrev a : F := .of false
abbrev b : F := .of true

/-- The group `ℤ²`. -/
abbrev Z2 := Multiplicative ℤ × Multiplicative ℤ

/-- The presentation of `ℤ²`. -/
def π : F →* Z2 := FreeGroup.lift fun i => bif i then (1, .ofAdd 1) else (.ofAdd 1, 1)

lemma π_a : π a = (.ofAdd 1, 1) := FreeGroup.lift_apply_of
lemma π_b : π b = (1, .ofAdd 1) := FreeGroup.lift_apply_of

lemma π_word (m n : ℤ) : π (a ^ m * b ^ n) = (.ofAdd m, .ofAdd n) := by
  rw [map_mul, map_zpow, map_zpow, π_a, π_b]
  ext <;> simp [← ofAdd_zsmul]

lemma π_surj : Function.Surjective π := fun x => ⟨_, π_word x.1.toAdd x.2.toAdd⟩

lemma gen : closure {a, b} = (⊤ : Subgroup F) := by
  rw [← FreeGroup.closure_range_of]
  congr 1
  ext x
  simp

/-- `R = [F,F]`. -/
lemma π_ker : π.ker = commutator F := by
  refine le_antisymm ?_ (Group.Abelianization.commutator_le_ker _)
  let ab : F →* Group.Abelianization F := Group.Abelianization.of
  -- in the abelian quotient every element is `a^m b^n`
  have form (x : F) : ab x = ab (a ^ (π x).1.toAdd * b ^ (π x).2.toAdd) := by
    let g : F →* Group.Abelianization F :=
      ((zpowersHom _ (ab a)).comp (MonoidHom.fst _ _) * (zpowersHom _ (ab b)).comp (MonoidHom.snd _ _)).comp π
    have : ab = g := FreeGroup.ext_hom _ _ fun i => by
      cases i
      · show ab a = ab a ^ (π a).1.toAdd * ab b ^ (π a).2.toAdd
        simp [π_a]
      · show ab b = ab a ^ (π b).1.toAdd * ab b ^ (π b).2.toAdd
        simp [π_b]
    rw [map_mul, map_zpow, map_zpow]
    exact DFunLike.congr_fun this x
  intro x hx
  have hx : π x = 1 := hx
  rw [← Group.Abelianization.ker_of]
  have := form x
  rw [hx] at this
  simp only [Prod.fst_one, Prod.snd_one, toAdd_one, zpow_zero, mul_one, map_one] at this
  exact this

/-- `[F,F] / [F,[F,F]]`. -/
abbrev D : Type := commutator F ⧸ (⁅(⊤ : Subgroup F), commutator F⁆).subgroupOf (commutator F)

/-- Hopf's formula for `ℤ²`. -/
lemma hopf_D : Nonempty (H2 Z2 ≃+ Additive D) := by
  obtain ⟨e⟩ := formula π π_surj
  have i : π.ker ⊓ commutator F = commutator F := by rw [π_ker, inf_idem]
  refine ⟨e.trans (MulEquiv.toAdditive (QuotientGroup.congr _ _ (MulEquiv.subgroupCongr i) ?_))⟩
  have k : FR π = ⁅(⊤ : Subgroup F), commutator F⁆ := by
    apply le_antisymm
    · exact commutator_mono le_rfl π_ker.le
    · exact commutator_mono le_rfl π_ker.ge
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (k ▸ hy : y.1 ∈ ⁅(⊤ : Subgroup F), commutator F⁆)
  · intro hx
    exact ⟨⟨x.1, i.symm ▸ x.2⟩, (k ▸ hx : x.1 ∈ FR π), rfl⟩

lemma ab_mem : ⁅a, b⁆ ∈ commutator F := commutator_mem_commutator (mem_top a) (mem_top b)

/-- The class of `[a,b]`. -/
def cl : D := ((⟨⁅a, b⁆, ab_mem⟩ : commutator F) : D)

/-- The rules for commutators modulo `[F,[F,F]]`, and every commutator is a power of `[a,b]`. -/
lemma modulo : (∀ x y : F ⧸ ⁅(⊤ : Subgroup F), commutator F⁆, ⁅x, y⁆ ∈ center _) := by
  intro x y
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  rw [mem_center_iff]
  intro z
  induction z using QuotientGroup.induction_on with | H z =>
  rw [← commutatorElement_eq_one_iff_mul_comm]
  exact (QuotientGroup.eq_one_iff (⁅z, ⁅x, y⁆⁆ : F)).mpr (commutator_mem_commutator (mem_top z)
    (commutator_mem_commutator (mem_top x) (mem_top y)))

/-- The class of `[a,b]` generates. -/
lemma cl_generates (d : D) : ∃ k : ℤ, cl ^ k = d := by
  let mk := QuotientGroup.mk' ⁅(⊤ : Subgroup F), commutator F⁆
  have g : closure {mk a, mk b} = ⊤ := by
    have := MonoidHom.map_closure mk {a, b}
    rw [gen, map_top_of_surjective _ (QuotientGroup.mk'_surjective _), Set.image_pair] at this
    exact this.symm
  have le : commutator F ≤ (zpowers ⁅mk a, mk b⁆).comap mk := commutator_le.mpr fun x _ y _ => by
    show mk ⁅x, y⁆ ∈ zpowers ⁅mk a, mk b⁆
    rw [map_commutatorElement]
    exact powers modulo g _ _
  induction d using QuotientGroup.induction_on with | H x =>
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (le x.2)
  rw [← map_commutatorElement, ← map_zpow] at hk
  exact ⟨k, QuotientGroup.eq.mpr (QuotientGroup.eq.mp hk : (⁅a, b⁆ ^ k)⁻¹ * x.1 ∈ _)⟩

/-- The homomorphism to the matrices. -/
def μ : F →* U := FreeGroup.lift fun i => bif i then u 0 1 0 else u 1 0 0

/-- `[a,b]^k` goes to the matrix with the entry `k` in the corner. -/
lemma μ_pow (k : ℤ) : μ (⁅a, b⁆ ^ k) = u 0 0 k := by
  have ha : μ a = u 1 0 0 := FreeGroup.lift_apply_of
  have hb : μ b = u 0 1 0 := FreeGroup.lift_apply_of
  rw [map_zpow, map_commutatorElement, ha, hb, u_comm, ← u_pow k]
  norm_num

/-- The matrices show that `[a,b]` has infinite order modulo `[F,[F,F]]`. -/
lemma infinite_order {k : ℤ} (hk : ⁅a, b⁆ ^ k ∈ ⁅(⊤ : Subgroup F), commutator F⁆) : k = 0 := by
  have cen : (commutator F).map μ ≤ center U := by
    rw [commutator_def, map_commutator, commutator_le]
    exact fun v _ w _ => U_comm_central v w
  have kill : ⁅(⊤ : Subgroup F), commutator F⁆ ≤ μ.ker := by
    rw [commutator_le]
    intro x _ y hy
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp (cen (mem_map_of_mem μ hy)) _
  have : u 0 0 k = u 0 0 0 := by
    rw [← μ_pow, ← μ_pow, zpow_zero, map_one]; exact kill hk
  exact (h_inj (congrArg Subtype.val this)).2.2

/-- The matrix group maps to `ℤ²` by the entries next to the diagonal. -/
def ρ : U →* Z2 := MonoidHom.mk' (fun m => (.ofAdd (m.1.1 0 1), .ofAdd (m.1.1 1 2))) (by
  rintro ⟨_, x, y, z, rfl⟩ ⟨_, x', y', z', rfl⟩
  show ((Multiplicative.ofAdd ((h x y z * h x' y' z').1 0 1),
    Multiplicative.ofAdd ((h x y z * h x' y' z').1 1 2)) : Z2) = _
  rw [h_mul]
  rfl)

/-- grp.covers.eg-torus. `H₂` of a cyclic group is trivial. For `ℤ²` it is `[F,F]/[F,[F,F]]`, which is
infinite cyclic, generated by the class of `[a,b]`. The matrix group is a central extension of `ℤ²`
by `ℤ` in which the images of `a` and `b` do not commute. -/
theorem torus :
    (∀ (G : Type*) [Group G] [IsCyclic G], Subsingleton (H2 G)) ∧
    (Function.Surjective π ∧ π.ker = commutator F ∧ Nonempty (H2 Z2 ≃+ Additive D)) ∧
    (∀ x y z : F ⧸ ⁅(⊤ : Subgroup F), commutator F⁆,
      ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ ∧ ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆) ∧
    (∀ d : D, ∃ k : ℤ, cl ^ k = d) ∧
    (∀ k : ℤ, (μ (⁅a, b⁆ ^ k) : Matrix.SpecialLinearGroup (Fin 3) ℤ).1 =
      !![1, 0, k; 0, 1, 0; 0, 0, 1]) ∧
    (∀ k : ℤ, ⁅a, b⁆ ^ k ∈ ⁅(⊤ : Subgroup F), commutator F⁆ ↔ k = 0) ∧
    Nonempty (H2 Z2 ≃+ ℤ) ∧
    (IsCentralExt ρ ∧ ρ.comp μ = π ∧ Nonempty (ρ.ker ≃* Multiplicative ℤ) ∧ ⁅μ a, μ b⁆ ≠ 1) := by
  refine ⟨fun G _ _ => cyclic G, ⟨π_surj, π_ker, hopf_D⟩,
    fun x y z => ⟨mul_left modulo x y z, mul_right modulo x y z⟩, cl_generates,
    fun k => by rw [μ_pow]; rfl,
    fun k => ⟨infinite_order, fun e => by rw [e, zpow_zero]; exact one_mem _⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨e⟩ := hopf_D
    let f : Multiplicative ℤ →* D := zpowersHom D cl
    have inj : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      intro k hk
      have hk : cl ^ k.toAdd = 1 := hk
      exact Multiplicative.toAdd.injective (infinite_order
        ((QuotientGroup.eq_one_iff ((⟨⁅a, b⁆, ab_mem⟩ : commutator F) ^ k.toAdd)).mp hk))
    have sur : Function.Surjective f := fun d =>
      let ⟨k, hk⟩ := cl_generates d; ⟨.ofAdd k, hk⟩
    let i : Multiplicative ℤ ≃* D := MulEquiv.ofBijective f ⟨inj, sur⟩
    exact ⟨e.trans ((MulEquiv.toAdditive i).symm.trans (AddEquiv.additiveMultiplicative ℤ))⟩
  · exact fun x => ⟨u x.1.toAdd x.2.toAdd 0, rfl⟩
  · rintro ⟨_, x, y, z, rfl⟩ hm
    have hx : x = 0 := congrArg (fun p : Z2 => p.1.toAdd) hm
    have hy : y = 0 := congrArg (fun p : Z2 => p.2.toAdd) hm
    subst hx hy
    exact u_center z
  · refine FreeGroup.ext_hom _ _ fun i => ?_
    cases i
    · show ρ (μ a) = π a
      rw [π_a, show μ a = u 1 0 0 from FreeGroup.lift_apply_of]; rfl
    · show ρ (μ b) = π b
      rw [π_b, show μ b = u 0 1 0 from FreeGroup.lift_apply_of]; rfl
  · let f : Multiplicative ℤ →* ρ.ker := MonoidHom.mk' (fun k => ⟨u 0 0 k.toAdd, rfl⟩) fun k l =>
      Subtype.ext (by
        show u 0 0 (k.toAdd + l.toAdd) = u 0 0 k.toAdd * u 0 0 l.toAdd
        rw [u_mul]; congr 1; simp)
    refine ⟨(MulEquiv.ofBijective f ⟨fun k l e => ?_, ?_⟩).symm⟩
    · exact Multiplicative.toAdd.injective
        (h_inj (congrArg (fun m : ρ.ker => m.1.1) e)).2.2
    · rintro ⟨⟨_, x, y, z, rfl⟩, hm⟩
      have hx : x = 0 := congrArg (fun p : Z2 => p.1.toAdd) hm
      have hy : y = 0 := congrArg (fun p : Z2 => p.2.toAdd) hm
      subst hx hy
      exact ⟨.ofAdd z, rfl⟩
  · rw [← map_commutatorElement]
    intro e
    have := μ_pow 1
    rw [zpow_one, e] at this
    exact absurd (h_inj (h_one.trans (congrArg Subtype.val this))).2.2 (by norm_num)

end Arche.Lessons.GroupCovers.Torus
