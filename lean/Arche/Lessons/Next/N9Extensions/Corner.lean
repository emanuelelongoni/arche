import Arche.Lessons.Homological.BaerSum
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! `mod.glue.corner.proof`: the extensions of `K^n` by `K^m`, on which `t` acts by the matrices `B`
and `A`, are the corners `X` of the block matrices, up to the matrices `AY - YB`. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.Corner

open Function Matrix Polynomial Module
open Arche.Lessons.Homological.BaerSum

universe u

variable {K : Type u} [Field K] {m n : ℕ}

/-- The `K[t]`-module `K^ι`, on which `t` acts by the matrix `M`. -/
abbrev Mod {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) := AEval' (toLin' M)

/-- The vector `v`, as an element of the `K[t]`-module. -/
abbrev vec {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) :
    (ι → K) ≃ₗ[K] Mod M := AEval'.of (toLin' M)

theorem t_smul {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (v : ι → K) :
    (X : K[X]) • vec M v = vec M (M *ᵥ v) := AEval'.X_smul_of _ _

/-- A `K`-linear map that commutes with `t` is `K[t]`-linear. -/
def hom {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) {N : Type*} [AddCommGroup N]
    [Module K N] [Module K[X] N] [IsScalarTower K K[X] N] (f : (ι → K) →ₗ[K] N)
    (hf : ∀ v, f (M *ᵥ v) = (X : K[X]) • f v) : Mod M →ₗ[K[X]] N :=
  LinearMap.ofAEval _ f hf

theorem hom_vec {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) {N : Type*}
    [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N] (f : (ι → K) →ₗ[K] N)
    (hf : ∀ v, f (M *ᵥ v) = (X : K[X]) • f v) (v : ι → K) : hom M f hf (vec M v) = f v := rfl

/-- The same for a map that is defined on a submodule. -/
def homOn {N N' : Type*} [AddCommGroup N] [Module K N] [Module K[X] N] [IsScalarTower K K[X] N]
    [AddCommGroup N'] [Module K N'] [Module K[X] N'] [IsScalarTower K K[X] N']
    (S : Submodule K[X] N) (g : N →ₗ[K] N') (hg : ∀ z ∈ S, g ((X : K[X]) • z) = (X : K[X]) • g z) :
    S →ₗ[K[X]] N' where
  toFun z := g z.1
  map_add' x y := map_add g x.1 y.1
  map_smul' := by
    rintro q ⟨z, hz⟩
    change g (q • z) = q • g z
    induction q using Polynomial.induction_on' generalizing z with
    | add p q hp hq => rw [add_smul, add_smul, map_add, hp z hz, hq z hz]
    | monomial k a =>
      induction k generalizing z with
      | zero => rw [monomial_zero_left, C_eq_algebraMap, algebraMap_smul, algebraMap_smul, map_smul]
      | succ k ih => rw [← monomial_mul_X, mul_smul, mul_smul, ← hg z hz, ih _ (S.smul_mem _ hz)]

/-- The block matrix `M_X`. -/
abbrev block (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)
    (X : Matrix (Fin m) (Fin n) K) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K := fromBlocks A X 0 B

variable (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)

/-- `(a, c)` in coordinates. -/
def join : ((Fin m → K) × (Fin n → K)) ≃ₗ[K] (Fin m ⊕ Fin n → K) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) K K).symm

theorem join_apply (a : Fin m → K) (c : Fin n → K) : join (a, c) = Sum.elim a c := by
  ext (i | i) <;> rfl

/-- `t` sends `(a, c)` to `(A a + X c, B c)`. -/
theorem block_join (X : Matrix (Fin m) (Fin n) K) (a : Fin m → K) (c : Fin n → K) :
    block A B X *ᵥ join (a, c) = join (A *ᵥ a + X *ᵥ c, B *ᵥ c) := by
  rw [join_apply, join_apply, fromBlocks_mulVec]
  simp

/-- The element `(a, c)` of `E_X`. -/
def pt (X : Matrix (Fin m) (Fin n) K) (a : Fin m → K) (c : Fin n → K) : Mod (block A B X) :=
  vec _ (join (a, c))

theorem pt_zero (Z : Matrix (Fin m) (Fin n) K) : pt A B Z 0 0 = 0 :=
  (congrArg _ (map_zero join)).trans (map_zero _)

theorem exists_pt {X : Matrix (Fin m) (Fin n) K} (z : Mod (block A B X)) :
    ∃ a c, z = pt A B X a c := by
  obtain ⟨v, rfl⟩ := (vec _).surjective z
  obtain ⟨⟨a, c⟩, rfl⟩ := join.surjective v
  exact ⟨a, c, rfl⟩

theorem t_pt (Z : Matrix (Fin m) (Fin n) K) (a : Fin m → K) (c : Fin n → K) :
    (X : K[X]) • pt A B Z a c = pt A B Z (A *ᵥ a + Z *ᵥ c) (B *ᵥ c) := by
  rw [pt, t_smul, block_join, pt]

/-- `a ↦ (a, 0)`. -/
def incl (Z : Matrix (Fin m) (Fin n) K) : Mod A →ₗ[K[X]] Mod (block A B Z) :=
  hom A ((vec _).toLinearMap ∘ₗ join.toLinearMap ∘ₗ LinearMap.inl K _ _) fun a => by
    change pt A B Z (A *ᵥ a) 0 = (X : K[X]) • pt A B Z a 0
    rw [t_pt]; simp

/-- `(a, c) ↦ c`. -/
def proj (Z : Matrix (Fin m) (Fin n) K) : Mod (block A B Z) →ₗ[K[X]] Mod B :=
  hom _ ((vec B).toLinearMap ∘ₗ LinearMap.snd K _ _ ∘ₗ join.symm.toLinearMap) fun v => by
    obtain ⟨⟨a, c⟩, rfl⟩ := join.surjective v
    rw [block_join]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.snd_apply]
    exact (t_smul B c).symm

theorem incl_vec (Z : Matrix (Fin m) (Fin n) K) (a) : incl A B Z (vec A a) = pt A B Z a 0 := rfl

theorem proj_pt (Z : Matrix (Fin m) (Fin n) K) (a c) : proj A B Z (pt A B Z a c) = vec B c := by
  change vec B (join.symm (join (a, c))).2 = _
  rw [LinearEquiv.symm_apply_apply]

theorem pt_inj {Z : Matrix (Fin m) (Fin n) K} {a a' c c'} (h : pt A B Z a c = pt A B Z a' c') :
    a = a' ∧ c = c' := Prod.ext_iff.mp (join.injective ((vec _).injective h))

/-- Step 1, first half: `E_Z` is an extension of `K^n` by `K^m`. -/
def ext (Z : Matrix (Fin m) (Fin n) K) : Extension K[X] (Mod A) (Mod B) where
  E := Mod (block A B Z)
  i := incl A B Z
  p := proj A B Z
  inj := fun a a' h => by
    obtain ⟨a, rfl⟩ := (vec A).surjective a
    obtain ⟨a', rfl⟩ := (vec A).surjective a'
    exact congrArg _ (pt_inj A B h).1
  exact := fun z => by
    obtain ⟨a, c, rfl⟩ := exists_pt A B z
    rw [proj_pt]
    constructor
    · intro h
      obtain rfl : c = 0 := (vec B).injective (h.trans (map_zero _).symm)
      exact ⟨vec A a, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := (vec A).surjective y
      have h0 : 0 = c := (pt_inj A B (a := y) (c := 0) hy).2
      rw [← h0, map_zero]
  surj := fun c => by
    obtain ⟨c, rfl⟩ := (vec B).surjective c
    exact ⟨pt A B Z 0 c, proj_pt ..⟩

/-- A map of extensions that is the identity on both sides is bijective. -/
theorem bijective {R : Type*} [CommRing R] {A' C E F : Type*} [AddCommGroup A'] [Module R A']
    [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    {i : A' →ₗ[R] E} {q : E →ₗ[R] C} {j : A' →ₗ[R] F} {r : F →ₗ[R] C} (ex : Exact i q)
    (sq : Surjective q) (hj : Injective j) (ey : Exact j r) (h : E →ₗ[R] F)
    (l : ∀ a, h (i a) = j a) (t : ∀ x, r (h x) = q x) : Bijective h := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := (ex x).mp (by rw [← t, hx, map_zero])
    rw [l] at hx
    rw [hj (hx.trans (map_zero j).symm), map_zero]
  · obtain ⟨x, hx⟩ := sq (r y)
    obtain ⟨a, ha⟩ := (ey (y - h x)).mp (by rw [map_sub, t, hx, sub_self])
    exact ⟨i a + x, by rw [map_add, l, ha, sub_add_cancel]⟩

/-- Step 1, second half: elements over the standard basis of `K^n` give a basis of `E` in which `t`
acts by a block matrix. -/
theorem exists_corner {E : Type*} [AddCommGroup E] [Module K[X] E] (i : Mod A →ₗ[K[X]] E)
    (p : E →ₗ[K[X]] Mod B) (hi : Injective i) (ex : Exact i p) (sp : Surjective p) :
    ∃ (Z : Matrix (Fin m) (Fin n) K) (h : Mod (block A B Z) ≃ₗ[K[X]] E),
      (∀ a, h (incl A B Z a) = i a) ∧ ∀ x, p (h x) = proj A B Z x := by
  let _ : Module K E := Module.compHom E (algebraMap K K[X])
  have : IsScalarTower K K[X] E := .of_algebraMap_smul fun _ _ => rfl
  -- Elements over the standard basis of `K^n`.
  choose e he using fun j : Fin n => sp (vec B (Pi.single j 1))
  let σ : (Fin n → K) →ₗ[K] E := (Pi.basisFun K (Fin n)).constr K e
  have sj (j) : σ (Pi.single j 1) = e j := by
    have := (Pi.basisFun K (Fin n)).constr_basis K e j
    rwa [Pi.basisFun_apply] at this
  have hσ (c) : p (σ c) = vec B c := by
    have : (p.restrictScalars K) ∘ₗ σ = (vec B).toLinearMap :=
      (Pi.basisFun K (Fin n)).ext fun j => by
        rw [Pi.basisFun_apply]
        change p (σ (Pi.single j 1)) = vec B (Pi.single j 1)
        rw [sj, he]
    exact DFunLike.congr_fun this c
  -- `t e_j` is `∑ B_kj e_k` and a column of `Z`.
  choose x hx using fun j : Fin n => (ex ((X : K[X]) • e j - σ (B *ᵥ Pi.single j 1))).mp (by
    rw [map_sub, map_smul, he, hσ, t_smul, sub_self])
  let Z : Matrix (Fin m) (Fin n) K := .of fun k j => (vec A).symm (x j) k
  have hZ (c) : i (vec A (Z *ᵥ c)) = (X : K[X]) • σ c - σ (B *ᵥ c) := by
    let l : (Fin n → K) →ₗ[K] E :=
      (i.restrictScalars K) ∘ₗ (vec A).toLinearMap ∘ₗ Z.mulVecLin
    let r : (Fin n → K) →ₗ[K] E := (LinearMap.lsmul K[X] E X).restrictScalars K ∘ₗ σ -
      σ ∘ₗ B.mulVecLin
    have : l = r := (Pi.basisFun K (Fin n)).ext fun j => by
      have col : Z *ᵥ Pi.single j 1 = (vec A).symm (x j) := by
        rw [mulVec_single_one]; rfl
      change i (vec A (Z *ᵥ (Pi.basisFun K (Fin n) j))) =
        (X : K[X]) • σ (Pi.basisFun K (Fin n) j) - σ (B *ᵥ (Pi.basisFun K (Fin n) j))
      rw [Pi.basisFun_apply, col, LinearEquiv.apply_symm_apply, hx, sj]
    exact DFunLike.congr_fun this c
  let f : (Fin m ⊕ Fin n → K) →ₗ[K] E :=
    ((i.restrictScalars K ∘ₗ (vec A).toLinearMap).coprod σ) ∘ₗ join.symm.toLinearMap
  have hf (a c) : f (join (a, c)) = i (vec A a) + σ c := by
    change ((i.restrictScalars K ∘ₗ (vec A).toLinearMap).coprod σ) (join.symm (join (a, c))) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  let h : Mod (block A B Z) →ₗ[K[X]] E := hom _ f fun v => by
    obtain ⟨⟨a, c⟩, rfl⟩ := join.surjective v
    rw [block_join, hf, hf, map_add, map_add, hZ, smul_add, ← map_smul i, t_smul]
    abel
  have hh (a c) : h (pt A B Z a c) = i (vec A a) + σ c := hf a c
  have l (a) : h (incl A B Z a) = i a := by
    obtain ⟨a, rfl⟩ := (vec A).surjective a
    rw [incl_vec, hh, map_zero, add_zero]
  have r (z) : p (h z) = proj A B Z z := by
    obtain ⟨a, c, rfl⟩ := exists_pt A B z
    rw [hh, map_add, ex.apply_apply_eq_zero, zero_add, hσ, proj_pt]
  exact ⟨Z, .ofBijective h (bijective (ext A B Z).exact (ext A B Z).surj hi ex h l r), l, r⟩

/-- Step 2: the equivalences are the shears. -/
theorem equivalent_iff (Z Z' : Matrix (Fin m) (Fin n) K) :
    (ext A B Z).Equivalent (ext A B Z') ↔
      ∃ Y : Matrix (Fin m) (Fin n) K, Z - Z' = A * Y - Y * B := by
  constructor
  · intro H
    obtain ⟨h, l, r⟩ : ∃ h : Mod (block A B Z) ≃ₗ[K[X]] Mod (block A B Z'),
      (∀ a, h (incl A B Z a) = incl A B Z' a) ∧ ∀ x, proj A B Z' (h x) = proj A B Z x := H
    -- The corner `Y` of the matrix of `h`.
    let top : (Fin n → K) →ₗ[K] (Fin m → K) := LinearMap.fst K _ _ ∘ₗ join.symm.toLinearMap ∘ₗ
      (vec (block A B Z')).symm.toLinearMap ∘ₗ (h.toLinearMap.restrictScalars K) ∘ₗ
      (vec (block A B Z)).toLinearMap ∘ₗ join.toLinearMap ∘ₗ LinearMap.inr K _ _
    let Y := LinearMap.toMatrix' top
    have hc (c) : h (pt A B Z 0 c) = pt A B Z' (Y *ᵥ c) c := by
      obtain ⟨a, d, hd⟩ := exists_pt A B (h (pt A B Z 0 c))
      have e := r (pt A B Z 0 c)
      rw [hd, proj_pt, proj_pt] at e
      have ha : Y *ᵥ c = a := by
        rw [LinearMap.toMatrix'_mulVec]
        change (join.symm ((vec _).symm (h (pt A B Z 0 c)))).1 = a
        rw [hd, pt, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      rw [hd, ha, (vec B).injective e]
    have shear (a c) : h (pt A B Z a c) = pt A B Z' (a + Y *ᵥ c) c := by
      have s (W : Matrix (Fin m) (Fin n) K) (a b c) :
          pt A B W (a + b) c = pt A B W a 0 + pt A B W b c := by
        rw [pt, pt, pt, ← map_add, ← map_add]; simp
      have := s Z a 0 c
      rw [add_zero] at this
      rw [this, map_add, hc, s, ← incl_vec, l, incl_vec]
    refine ⟨Y, ?_⟩
    -- `h` commutes with `t`: compare the corners `Z + YB` and `AY + Z'`.
    have key (c : Fin n → K) : (Z + Y * B) *ᵥ c = (A * Y + Z') *ᵥ c := by
      have e := map_smul h (X : K[X]) (pt A B Z 0 c)
      rw [t_pt, shear, shear, t_pt] at e
      have := (pt_inj A B e).1
      simpa [add_mulVec, mulVec_mulVec] using this
    have := Matrix.ext_of_mulVec_single fun j => key (Pi.single j 1)
    rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
  · rintro ⟨Y, hY⟩
    have corner : Z + Y * B = A * Y + Z' := by
      rw [← sub_eq_iff_eq_add, add_sub_right_comm, hY, sub_add_cancel]
    let f : (Fin m ⊕ Fin n → K) →ₗ[K] Mod (block A B Z') :=
      (vec _).toLinearMap ∘ₗ (fromBlocks 1 Y 0 1).mulVecLin
    have hf (a c) : f (join (a, c)) = pt A B Z' (a + Y *ᵥ c) c := by
      change vec _ (fromBlocks 1 Y 0 1 *ᵥ join (a, c)) = _
      rw [show fromBlocks 1 Y 0 1 = block 1 1 Y from rfl, block_join, one_mulVec, one_mulVec, pt]
    let h : Mod (block A B Z) →ₗ[K[X]] Mod (block A B Z') := hom _ f fun v => by
      obtain ⟨⟨a, c⟩, rfl⟩ := join.surjective v
      rw [block_join, hf, hf, t_pt]
      congr 1
      have := congrArg (· *ᵥ c) corner
      simp only [add_mulVec, ← mulVec_mulVec] at this
      rw [mulVec_add, add_assoc, this, add_assoc]
    have hh (a c) : h (pt A B Z a c) = pt A B Z' (a + Y *ᵥ c) c := hf a c
    have l (a) : h (incl A B Z a) = incl A B Z' a := by
      obtain ⟨a, rfl⟩ := (vec A).surjective a
      rw [incl_vec, hh, mulVec_zero, add_zero, incl_vec]
    have r (z) : proj A B Z' (h z) = proj A B Z z := by
      obtain ⟨a, c, rfl⟩ := exists_pt A B z
      rw [hh, proj_pt, proj_pt]
    exact ⟨.ofBijective h (bijective (ext A B Z).exact (ext A B Z).surj (ext A B Z').inj
      (ext A B Z').exact h l r), l, r⟩

/-- Step 3: the sum of `E_Z` and `E_Z'` is `E_{Z+Z'}`, by `[(a,c),(a',c)] ↦ (a + a', c)`. -/
theorem sum (Z Z' : Matrix (Fin m) (Fin n) K) :
    ((ext A B Z).add (ext A B Z')).Equivalent (ext A B (Z + Z')) := by
  let S := ext A B Z
  let T := ext A B Z'
  -- The map `((a, c), (a', c')) ↦ (a + a', c)` on all pairs is `K`-linear.
  let g : (Mod (block A B Z) × Mod (block A B Z')) →ₗ[K] Mod (block A B (Z + Z')) :=
    (vec _).toLinearMap ∘ₗ join.toLinearMap ∘ₗ
      ((LinearMap.fst K _ _ ∘ₗ join.symm.toLinearMap ∘ₗ (vec _).symm.toLinearMap ∘ₗ
          LinearMap.fst K _ _ + LinearMap.fst K _ _ ∘ₗ join.symm.toLinearMap ∘ₗ
          (vec _).symm.toLinearMap ∘ₗ LinearMap.snd K _ _).prod
        (LinearMap.snd K _ _ ∘ₗ join.symm.toLinearMap ∘ₗ (vec _).symm.toLinearMap ∘ₗ
          LinearMap.fst K _ _))
  have hg (a c a' c') : g (pt A B Z a c, pt A B Z' a' c') = pt A B (Z + Z') (a + a') c := by
    change vec _ (join ((join.symm ((vec _).symm (pt A B Z a c))).1 +
      (join.symm ((vec _).symm (pt A B Z' a' c'))).1,
      (join.symm ((vec _).symm (pt A B Z a c))).2)) = _
    simp only [pt, LinearEquiv.symm_apply_apply]
  -- The submodule of the pairs over the same `c`.
  let W : Submodule K[X] (Mod (block A B Z) × Mod (block A B Z')) := Extension.pairs S T
  have forms (z) (h : z ∈ W) : ∃ a a' c, z = (pt A B Z a c, pt A B Z' a' c) := by
    obtain ⟨e, e'⟩ := z
    obtain ⟨a, c, rfl⟩ := exists_pt A B e
    obtain ⟨a', c', rfl⟩ := exists_pt A B e'
    have h' : proj A B Z (pt A B Z a c) = proj A B Z' (pt A B Z' a' c') := h
    rw [proj_pt, proj_pt] at h'
    obtain rfl := (vec B).injective h'
    exact ⟨a, a', c, rfl⟩
  let G : W →ₗ[K[X]] Mod (block A B (Z + Z')) := homOn W g fun z hz => by
    obtain ⟨a, a', c, rfl⟩ := forms z hz
    rw [Prod.smul_mk, t_pt, t_pt, hg, hg, t_pt, mulVec_add, add_mulVec]
    congr 1; abel
  have zero : (Extension.anti S T).range ≤ LinearMap.ker G := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := (vec A).surjective y
    change g (incl A B Z (vec A a), -incl A B Z' (vec A a)) = 0
    rw [incl_vec, incl_vec, show -pt A B Z' a 0 = pt A B Z' (-a) 0 by
      rw [pt, pt, ← map_neg, ← map_neg]; simp, hg, add_neg_cancel]
    simp [pt]
  let h := (Extension.anti S T).range.liftQ G zero
  have l (y) : h ((S.add T).i y) = incl A B (Z + Z') y := by
    obtain ⟨a, rfl⟩ := (vec A).surjective y
    change g (incl A B Z (vec A a), 0) = _
    rw [incl_vec, show (0 : Mod (block A B Z')) = pt A B Z' 0 0 from (pt_zero A B Z').symm, hg, add_zero,
      incl_vec]
  have r (z) : proj A B (Z + Z') (h z) = (S.add T).p z := by
    obtain ⟨z, rfl⟩ := (Extension.anti S T).range.mkQ_surjective z
    obtain ⟨a, a', c, e⟩ := forms z.1 z.2
    change proj A B (Z + Z') (g z.1) = proj A B Z z.1.1
    rw [e, hg, proj_pt, proj_pt]
  exact ⟨.ofBijective h (bijective (S.add T).exact (S.add T).surj (ext A B (Z + Z')).inj
    (ext A B (Z + Z')).exact h l r), l, r⟩

/-! ### Steps 4 and 5 -/

/-- The map `Φ : Y ↦ AY - YB`. -/
def Φ : Matrix (Fin m) (Fin n) K →ₗ[K] Matrix (Fin m) (Fin n) K :=
  mulLeftLinearMap (Fin n) K A - mulRightLinearMap (Fin m) K B

theorem Φ_apply (Y : Matrix (Fin m) (Fin n) K) : Φ A B Y = A * Y - Y * B := rfl

/-- Step 4: the cokernel and the kernel of `Φ` have the same dimension. -/
theorem dimension : finrank K (Matrix (Fin m) (Fin n) K ⧸ LinearMap.range (Φ A B)) =
    finrank K (LinearMap.ker (Φ A B)) := by
  have h₁ := (LinearMap.range (Φ A B)).finrank_quotient_add_finrank
  have h₂ := (Φ A B).finrank_range_add_finrank_ker
  omega

/-- `tr(Z(AY - YB)) = tr((ZA - BZ)Y)`. -/
theorem trace_Φ (Z : Matrix (Fin n) (Fin m) K) (Y : Matrix (Fin m) (Fin n) K) :
    trace (Z * (A * Y - Y * B)) = trace ((Z * A - B * Z) * Y) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_mul_comm (Z * Y) B, ← Matrix.mul_assoc]

/-- The matrices with one entry `1` pick out single entries. -/
theorem entry (Z : Matrix (Fin n) (Fin m) K) (i : Fin m) (j : Fin n) :
    trace (Z * single i j (1 : K)) = Z j i := by
  rw [trace_mul_single]; simp

/-- Every linear function of `X` is `tr(ZX)` for some `Z`. -/
theorem functional (f : Matrix (Fin m) (Fin n) K →ₗ[K] K) :
    ∃ Z : Matrix (Fin n) (Fin m) K, ∀ X, f X = trace (Z * X) := by
  let Z : Matrix (Fin n) (Fin m) K := .of fun j i => f (single i j 1)
  refine ⟨Z, fun X => ?_⟩
  have : f = traceLinearMap (Fin n) K K ∘ₗ mulLeftLinearMap (Fin n) K Z := by
    refine (Matrix.stdBasis K (Fin m) (Fin n)).ext fun ⟨i, j⟩ => ?_
    rw [stdBasis_eq_single]
    exact (entry Z i j).symm
  exact DFunLike.congr_fun this X

/-- Step 5. -/
theorem trace_iff (X : Matrix (Fin m) (Fin n) K) : (∃ Y : Matrix (Fin m) (Fin n) K, X = A * Y - Y * B) ↔
    ∀ Z : Matrix (Fin n) (Fin m) K, Z * A = B * Z → trace (Z * X) = 0 := by
  constructor
  · rintro ⟨Y, rfl⟩ Z hZ
    rw [trace_Φ, hZ, sub_self, Matrix.zero_mul, trace_zero]
  · intro h
    by_contra hX
    -- A vector outside a subspace is not orthogonal to its orthogonal space.
    have out : X ∉ LinearMap.range (Φ A B) := fun ⟨Y, hY⟩ => hX ⟨Y, hY.symm⟩
    obtain ⟨f, hf, h0⟩ := Submodule.exists_le_ker_of_notMem out
    obtain ⟨Z, hZ⟩ := functional f
    refine hf ((hZ X).trans (h Z (sub_eq_zero.mp (Matrix.ext fun j i => ?_))))
    refine (entry _ i j).symm.trans ((trace_Φ A B Z _).symm.trans ((hZ _).symm.trans ?_))
    exact h0 ⟨_, rfl⟩

/-- `mod.glue.corner.proof`. Let `A` and `B` be square matrices of the sizes `m` and `n` over a field
`K`, and let `E_X` be `K^{m+n}`, on which `t` acts by the block matrix with the corner `X`.
(a) `E_X` is the extension `ext A B X` of `K^n` by `K^m` with the maps `a ↦ (a,0)` and `(a,c) ↦ c`;
every extension is equivalent to some `E_X`; `E_X` and `E_X'` are equivalent exactly if
`X - X' = AY - YB` for some `Y`; the sum of the two is equivalent to `E_{X+X'}`.
(b) The space of all `X` modulo the `AY - YB` has the dimension of the space of all `Y` with
`AY = YB`. (c) `X` has the form `AY - YB` exactly if `tr(ZX) = 0` for all `Z` with `ZA = BZ`. -/
theorem corner :
    ((∀ Z : Matrix (Fin m) (Fin n) K,
        (∀ a, (ext A B Z).i (vec A a) = vec (fromBlocks A Z 0 B) (Sum.elim a 0)) ∧
        ∀ a c, (ext A B Z).p (vec (fromBlocks A Z 0 B) (Sum.elim a c)) = vec B c) ∧
      (∀ (E : Type*) [AddCommGroup E] [Module K[X] E] (i : Mod A →ₗ[K[X]] E)
        (p : E →ₗ[K[X]] Mod B), Injective i → Exact i p → Surjective p →
        ∃ (Z : Matrix (Fin m) (Fin n) K) (h : E ≃ₗ[K[X]] (ext A B Z).E),
          (∀ a, h (i a) = (ext A B Z).i a) ∧ ∀ x, (ext A B Z).p (h x) = p x) ∧
      (∀ Z Z' : Matrix (Fin m) (Fin n) K, (ext A B Z).Equivalent (ext A B Z') ↔
        ∃ Y : Matrix (Fin m) (Fin n) K, Z - Z' = A * Y - Y * B) ∧
      ∀ Z Z' : Matrix (Fin m) (Fin n) K,
        ((ext A B Z).add (ext A B Z')).Equivalent (ext A B (Z + Z'))) ∧
    (∃ U V : Submodule K (Matrix (Fin m) (Fin n) K),
      (∀ Z, Z ∈ U ↔ ∃ Y : Matrix (Fin m) (Fin n) K, Z = A * Y - Y * B) ∧ (∀ Y, Y ∈ V ↔ A * Y = Y * B) ∧
        finrank K (Matrix (Fin m) (Fin n) K ⧸ U) = finrank K V) ∧
    ∀ Z₀ : Matrix (Fin m) (Fin n) K, (∃ Y : Matrix (Fin m) (Fin n) K, Z₀ = A * Y - Y * B) ↔
      ∀ Z : Matrix (Fin n) (Fin m) K, Z * A = B * Z → trace (Z * Z₀) = 0 := by
  refine ⟨⟨fun Z => ⟨fun a => ?_, fun a c => ?_⟩, fun E _ _ i p hi ex sp => ?_,
    equivalent_iff A B, sum A B⟩, ⟨LinearMap.range (Φ A B), LinearMap.ker (Φ A B),
    fun Z => ⟨fun ⟨Y, h⟩ => ⟨Y, h.symm⟩, fun ⟨Y, h⟩ => ⟨Y, h.symm⟩⟩,
    fun Y => LinearMap.mem_ker.trans sub_eq_zero, dimension A B⟩, trace_iff A B⟩
  · rw [← join_apply]; rfl
  · rw [← join_apply]; exact proj_pt A B Z a c
  · obtain ⟨Z, h, l, r⟩ := exists_corner A B i p hi ex sp
    exact ⟨Z, h.symm, fun a => h.symm_apply_eq.mpr (l a).symm,
      fun x => (r (h.symm x)).symm.trans (congrArg p (h.apply_symm_apply x))⟩

end Arche.Lessons.Next.N9Extensions.Corner
