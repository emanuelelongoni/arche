import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Data.ZMod.Basic
import Arche.Lessons.Next.N9Scalars.Watts

/-!
# Two constructions that are almost tensor products

Certificate for `mod.scalars.eg-near-misses`.  A construction on abelian groups is a `Construction ℤ` of
the file `Watts`, and `KeepsCokernels` and `KeepsSums` are the hypotheses of `mod.scalars.watts`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.NearMisses

open DirectSum TensorProduct
open Arche.Lessons.Next.N9Scalars.Watts

noncomputable section

-- The given structure of a `ℤ`-module is preferred to the one made from the group.
attribute [local instance 10] AddCommGroup.toIntModule

/-! ### Constructions of the form `M ↦ P ⊗ M` -/

/-- `F` is, up to natural isomorphism, `M ↦ P ⊗ M`. -/
def TensorForm (F : Construction.{0, 0} ℤ) (P : Type) [AddCommGroup P] : Prop :=
  ∃ e : ∀ (M : Type) [AddCommGroup M] [Module ℤ M], P ⊗[ℤ] M ≃+ F.obj M,
    ∀ (M N : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N] (f : M →ₗ[ℤ] N)
      (t : P ⊗[ℤ] M), F.map f (e M t) = e N (f.lTensor P t)

/-- `F` is, up to natural isomorphism, `M ↦ P ⊗ M` for some abelian group `P`. -/
def IsTensor (F : Construction.{0, 0} ℤ) : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P), TensorForm F P

/-- If a tensor product is `0` at `ℤ`, all its values are `0`. -/
theorem IsTensor.subsingleton {F : Construction.{0, 0} ℤ} (h : IsTensor F)
    (h0 : Subsingleton (F.obj ℤ)) (M : Type) [AddCommGroup M] [Module ℤ M] :
    Subsingleton (F.obj M) := by
  obtain ⟨P, _, e, -⟩ := h
  have : Subsingleton P := ((TensorProduct.rid ℤ P).symm.toAddEquiv.trans (e ℤ)).injective.subsingleton
  have : Subsingleton (P ⊗[ℤ] M) := ⟨fun a b => by
    have z (t : P ⊗[ℤ] M) : t = 0 := by
      induction t using TensorProduct.inductionOn with
      | tmul p m => rw [Subsingleton.elim p 0, TensorProduct.zero_tmul]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [z a, z b]⟩
  exact (e M).symm.injective.subsingleton

/-- A tensor product keeps cokernels (`mod.scalars.right-exact`). -/
theorem IsTensor.keepsCokernels {F : Construction.{0, 0} ℤ} (h : IsTensor F) :
    F.KeepsCokernels := by
  obtain ⟨P, _, e, he⟩ := h
  intro A B C _ _ _ _ _ _ f g hfg hg
  refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨t, rfl⟩ := (e B).surjective y
    rw [he, map_eq_zero_iff _ (e C).injective] at hy
    obtain ⟨s, rfl⟩ := (lTensor_exact P hfg hg t).1 hy
    exact ⟨e A s, he A B f s⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨s, rfl⟩ := (e A).surjective x
    rw [he, he, (lTensor_exact P hfg hg).apply_apply_eq_zero, map_zero]
  · obtain ⟨t, rfl⟩ := (e C).surjective z
    obtain ⟨s, rfl⟩ := LinearMap.lTensor_surjective P hg t
    exact ⟨e B s, he B C g s⟩

/-- For a tensor product the map `⨁ F(Mᵢ) → F(⨁ Mᵢ)` is surjective (`mod.scalars.right-exact`). -/
theorem IsTensor.sumMap_surjective {F : Construction.{0, 0} ℤ} (h : IsTensor F) {I : Type}
    [DecidableEq I] (M : I → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] :
    Function.Surjective (F.sumMap M) := by
  obtain ⟨P, _, e, he⟩ := h
  intro y
  obtain ⟨t, rfl⟩ := (e _).surjective y
  rw [← AddMonoidHom.mem_range]
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul p m =>
    induction m using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add]; exact add_mem hx hy
    | of i x =>
      refine ⟨DirectSum.of (fun i => F.obj (M i)) i (e (M i) (p ⊗ₜ x)), ?_⟩
      rw [Construction.sumMap, DirectSum.toAddMonoid_of, he, LinearMap.lTensor_tmul]
      rfl

section General
variable (F : Construction.{0, 0} ℤ)

theorem map_zero' {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N] :
    F.map (0 : M →ₗ[ℤ] N) = 0 := by
  have h := F.map_add (0 : M →ₗ[ℤ] N) 0
  rwa [add_zero, left_eq_add] at h

/-- The projection to the `i`-th summand takes the image of `x` in `F(⨁ Mᵢ)` to the entry `xᵢ`. -/
theorem component_sumMap {I : Type} [DecidableEq I] (M : I → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℤ (M i)] (x : ⨁ i, F.obj (M i)) (i : I) :
    F.map (DirectSum.component ℤ I M i) (F.sumMap M x) = x i := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
  | of j y =>
    rw [Construction.sumMap, DirectSum.toAddMonoid_of, ← AddMonoidHom.comp_apply, ← F.map_comp]
    by_cases h : j = i
    · subst h
      have e : (DirectSum.component ℤ I M j).comp (DirectSum.lof ℤ I M j) = LinearMap.id :=
        LinearMap.ext fun x => DirectSum.of_eq_same _ _
      rw [e, F.map_id, DirectSum.of_eq_same]
      rfl
    · have e : (DirectSum.component ℤ I M i).comp (DirectSum.lof ℤ I M j) = 0 :=
        LinearMap.ext fun x => DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)
      rw [e, map_zero', DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      rfl

theorem sumMap_injective {I : Type} [DecidableEq I] (M : I → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℤ (M i)] : Function.Injective (F.sumMap M) := fun x y h =>
  DFinsupp.ext fun i => by rw [← component_sumMap F M x i, h, component_sumMap]

end General

/-! ### The sequence `ℤ → ℤ → ℤ/2 → 0` -/

/-- Multiplication by `2`. -/
def two : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

theorem two_apply (x : ℤ) : two x = 2 * x := rfl

/-- The quotient map `ℤ → ℤ/2`. -/
def mod2 : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

theorem mod2_surjective : Function.Surjective mod2 := ZMod.intCast_surjective

theorem two_mod2_exact : Function.Exact two mod2 := fun y => by
  change ((y : ℤ) : ZMod 2) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

/-! ### Elements that two kills -/

/-- `F(M) = {x ∈ M : 2x = 0}`. -/
def killed (M : Type) [AddCommGroup M] : AddSubgroup M where
  carrier := {x | 2 • x = 0}
  zero_mem' := smul_zero 2
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [smul_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_neg, hx, neg_zero]

/-- The construction `F`, where `F(f)` is the restriction of `f`. -/
def Killed : Construction.{0, 0} ℤ where
  obj M _ _ := killed M
  group _ _ _ := inferInstance
  map f := (f.toAddMonoidHom.comp (killed _).subtype).codRestrict (killed _) fun x => by
    change 2 • f x.1 = 0
    rw [← map_nsmul, show 2 • x.1 = 0 from x.2, map_zero]
  map_id _ _ _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

theorem killed_int : Subsingleton (Killed.obj ℤ) :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (by
    change 2 • x = 0 at hx
    change 2 • y = 0 at hy
    exact (nsmul_right_injective two_ne_zero (hx.trans hy.symm) : x = y))⟩

theorem killed_mod2 (x : ZMod 2) : x ∈ killed (ZMod 2) := by
  change 2 • x = 0
  revert x
  decide

theorem killed_keepsSums : Killed.KeepsSums := fun I _ M _ _ => by
  classical
  refine ⟨sumMap_injective Killed M, fun y => ?_⟩
  have hy (i : I) : y.1 i ∈ killed (M i) := by
    have h : 2 • y.1 = 0 := y.2
    exact (DFunLike.congr_fun h i : (2 • y.1) i = 0)
  let x : ⨁ i, Killed.obj (M i) := DFinsupp.mk (DFinsupp.support y.1) fun i => ⟨y.1 i, hy i⟩
  refine ⟨x, Subtype.ext (DFinsupp.ext fun i => ?_)⟩
  have h := congrArg Subtype.val (component_sumMap Killed M x i)
  refine (h : (Killed.sumMap M x).1 i = _).trans ?_
  by_cases hi : i ∈ DFinsupp.support y.1
  · rw [show x i = ⟨y.1 i, hy i⟩ from DFinsupp.mk_of_mem hi]
  · rw [show x i = 0 from DFinsupp.mk_of_notMem hi, DFinsupp.notMem_support_iff.1 hi]
    rfl

/-- `F` makes from `ℤ → ℤ → ℤ/2 → 0` the sequence `0 → 0 → ℤ/2 → 0`, which is not exact at `ℤ/2`. -/
theorem killed_sequence : ¬ Function.Surjective (Killed.map mod2) := fun h => by
  have : Subsingleton (Killed.obj ℤ) := killed_int
  have : Subsingleton (Killed.obj (ZMod 2)) := h.subsingleton
  have e := this.elim (⟨1, killed_mod2 1⟩ : Killed.obj (ZMod 2)) ⟨0, killed_mod2 0⟩
  exact absurd (congrArg Subtype.val e) (by decide)

theorem killed_not_tensor : ¬ IsTensor Killed := fun h => by
  have e := (h.subsingleton killed_int (ZMod 2)).elim (⟨1, killed_mod2 1⟩ : Killed.obj (ZMod 2)) ⟨0, killed_mod2 0⟩
  exact absurd (congrArg Subtype.val e) (by decide)

/-! ### Sequences -/

/-- `F(M)` is the group of all sequences in `M`, and `F(f)` applies `f` to each entry. -/
def Seq : Construction.{0, 0} ℤ where
  obj M _ _ := ℕ → M
  group _ _ _ := inferInstance
  map f := f.toAddMonoidHom.compLeft ℕ
  map_id _ _ _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

theorem seq_exact {A B C : Type} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    [AddCommGroup C] [Module ℤ C] {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] C} (h : Function.Exact f g) :
    Function.Exact (Seq.map f) (Seq.map g) := fun y => by
  refine ⟨fun hy => ?_, ?_⟩
  · choose x hx using fun k => (h (y k)).1 (congrFun hy k)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun k => h.apply_apply_eq_zero (x k)

theorem seq_surjective {B C : Type} [AddCommGroup B] [Module ℤ B] [AddCommGroup C] [Module ℤ C]
    {g : B →ₗ[ℤ] C} (h : Function.Surjective g) : Function.Surjective (Seq.map g) := fun y => by
  choose x hx using fun k => h (y k)
  exact ⟨x, funext hx⟩

/-- The comparison map `F(ℤ) ⊗ ℚ → F(ℚ)`, `(x_k) ⊗ q ↦ (x_k q)`. -/
def comparison : (ℕ → ℤ) ⊗[ℤ] ℚ →ₗ[ℤ] (ℕ → ℚ) :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun (x : ℕ → ℤ) (q : ℚ) (k : ℕ) => (x k : ℚ) * q)
    (fun x y q => funext fun k => by simp [add_mul])
    (fun c x q => funext fun k => by simp [mul_assoc])
    (fun x q r => funext fun k => by simp [mul_add])
    (fun c x q => funext fun k => by simp [mul_left_comm]))

theorem comparison_tmul (x : ℕ → ℤ) (q : ℚ) (k : ℕ) :
    comparison (x ⊗ₜ[ℤ] q) k = x k * q := rfl

/-- The entries of an element of the image have a common denominator. -/
theorem common_denominator (t : (ℕ → ℤ) ⊗[ℤ] ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ k, ∃ z : ℤ, (d : ℚ) * comparison t k = z := by
  induction t using TensorProduct.inductionOn with
  | tmul x q =>
    refine ⟨q.den, q.den_pos, fun k => ⟨x k * q.num, ?_⟩⟩
    rw [comparison_tmul, mul_left_comm, mul_comm (q.den : ℚ), Rat.mul_den_eq_num]
    push_cast
    rfl
  | add s t hs ht =>
    obtain ⟨d, hd, hs⟩ := hs
    obtain ⟨d', hd', ht⟩ := ht
    refine ⟨d * d', Nat.mul_pos hd hd', fun k => ?_⟩
    obtain ⟨z, hz⟩ := hs k
    obtain ⟨z', hz'⟩ := ht k
    refine ⟨d' * z + d * z', ?_⟩
    rw [map_add, Pi.add_apply]
    push_cast
    rw [← hz, ← hz']
    ring

/-- The sequence `1, 1/2, 1/3, …` is not in the image. -/
theorem harmonic_notMem (t : (ℕ → ℤ) ⊗[ℤ] ℚ) : comparison t ≠ fun k : ℕ => 1 / ((k : ℚ) + 1) := by
  intro h
  obtain ⟨d, hd, hz⟩ := common_denominator t
  obtain ⟨z, hz⟩ := hz d
  rw [h] at hz
  have hp : (0 : ℚ) < (d : ℚ) + 1 := by positivity
  have e : (d : ℚ) = z * (d + 1) := by
    field_simp at hz
    exact hz.trans (mul_comm _ _)
  have e' : (d : ℤ) = z * (d + 1) := by exact_mod_cast e
  have h0 : 0 < z := by
    by_contra hn
    have : z * ((d : ℤ) + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (by positivity)
    omega
  nlinarith

/-- The sequence `e₁, e₂, …` of the basis elements of `⨁ ℤ`. -/
def basis : Seq.obj (⨁ _ : ℕ, ℤ) := fun k => DirectSum.lof ℤ ℕ (fun _ => ℤ) k 1

/-- It does not lie in a sum of finitely many of the groups `F(ℤ e_k)`. -/
theorem basis_notMem (s : Finset ℕ) :
    basis ∉ ⨆ k ∈ s, (Seq.map (DirectSum.lof ℤ ℕ (fun _ => ℤ) k)).range := by
  -- the entries of the sequences in this sum are `0` at every `j ∉ s`
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset s
  have hle : ⨆ k ∈ s, (Seq.map (DirectSum.lof ℤ ℕ (fun _ => ℤ) k)).range ≤
      (Seq.map (DirectSum.component ℤ ℕ (fun _ => ℤ) j)).ker := by
    refine iSup₂_le fun k hk => ?_
    rintro _ ⟨x, rfl⟩
    refine funext fun n => ?_
    exact DirectSum.of_eq_of_ne _ _ _ (fun h : j = k => hj (h ▸ hk))
  intro h
  have h1 : basis j j = 0 := congrFun (hle h) j
  have h2 : basis j j = 1 := DirectSum.of_eq_same _ _
  exact one_ne_zero (h2.symm.trans h1)

theorem seq_sums_fail : ¬ Function.Surjective (Seq.sumMap fun _ : ℕ => ℤ) := fun h => by
  classical
  obtain ⟨x, hx⟩ := h basis
  refine basis_notMem (DFinsupp.support x) (hx ▸ ?_)
  rw [← DirectSum.sum_support_of x, map_sum, DirectSum.sum_support_of x]
  refine sum_mem fun k hk => ?_
  rw [Construction.sumMap, DirectSum.toAddMonoid_of]
  exact (le_iSup₂_of_le (f := fun k (_ : k ∈ DFinsupp.support x) =>
    (Seq.map (DirectSum.lof ℤ ℕ (fun _ => ℤ) k)).range) k hk le_rfl) ⟨x k, rfl⟩

theorem seq_finite_sums (I : Type) [DecidableEq I] [Fintype I] (M : I → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℤ (M i)] : Function.Bijective (Seq.sumMap M) := by
  refine ⟨sumMap_injective Seq M, fun y => ?_⟩
  let x : ⨁ i, Seq.obj (M i) := DFinsupp.equivFunOnFintype.symm fun i k => y k i
  exact ⟨x, funext fun k => DFinsupp.ext fun i => congrFun (component_sumMap Seq M x i) k⟩

/-- **mod.scalars.eg-near-misses.** The two constructions `Killed` and `Seq` on abelian groups, and why
neither is a tensor product. -/
theorem near_misses :
    -- `F(M) = {x : 2x = 0}`: direct sums are kept, `F(ℤ) = 0`, `F(ℤ/2) = ℤ/2`
    ((∀ (M : Type) [AddCommGroup M] [Module ℤ M], Killed.obj M = {x : M // 2 • x = 0}) ∧
      (∀ (M N : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N] (f : M →ₗ[ℤ] N)
        (x : Killed.obj M), (Killed.map f x).1 = f x.1) ∧
      Killed.KeepsSums ∧ Subsingleton (Killed.obj ℤ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧
      (IsTensor Killed → ∀ (M : Type) [AddCommGroup M] [Module ℤ M], Subsingleton (Killed.obj M)) ∧
      ¬ IsTensor Killed ∧
      (Function.Exact two mod2 ∧ Function.Surjective mod2 ∧ ¬ Function.Surjective (Killed.map mod2)) ∧
      ¬ Killed.KeepsCokernels) ∧
    -- `F(M)` = sequences in `M`
    ((∀ (M : Type) [AddCommGroup M] [Module ℤ M], Seq.obj M = (ℕ → M)) ∧
      (∀ (M N : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N] (f : M →ₗ[ℤ] N)
        (x : ℕ → M), Seq.map f x = fun k => f (x k)) ∧
      (∀ (A B C : Type) [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
        [AddCommGroup C] [Module ℤ C] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C), Function.Exact f g →
          Function.Exact (Seq.map f) (Seq.map g)) ∧
      Seq.KeepsCokernels ∧
      -- the comparison map
      (∀ (x : ℕ → ℤ) (q : ℚ), comparison (x ⊗ₜ q) = Seq.map (phi q) x ∧
        comparison (x ⊗ₜ q) = fun k => (x k : ℚ) * q) ∧
      (∀ t, ∃ d : ℕ, 0 < d ∧ ∀ k, ∃ z : ℤ, (d : ℚ) * comparison t k = z) ∧
      (∀ t, comparison t ≠ fun k : ℕ => 1 / ((k : ℚ) + 1)) ∧ ¬ Function.Surjective comparison ∧
      -- direct sums
      (∀ s : Finset ℕ, (fun k => DirectSum.lof ℤ ℕ (fun _ => ℤ) k 1) ∉
        ⨆ k ∈ s, (Seq.map (DirectSum.lof ℤ ℕ (fun _ => ℤ) k)).range) ∧
      ¬ Seq.KeepsSums ∧ ¬ IsTensor Seq ∧
      ∀ (I : Type) [DecidableEq I] [Fintype I] (M : I → Type) [∀ i, AddCommGroup (M i)]
        [∀ i, Module ℤ (M i)], Function.Bijective (Seq.sumMap M)) :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, killed_keepsSums, killed_int, killed_mod2,
      fun h => h.subsingleton killed_int, killed_not_tensor,
      ⟨two_mod2_exact, mod2_surjective, killed_sequence⟩,
      fun h => killed_sequence (h _ _ _ two mod2 two_mod2_exact mod2_surjective).2⟩,
    fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => seq_exact,
    fun _ _ _ _ _ _ _ _ _ _ _ h h' => ⟨seq_exact h, seq_surjective h'⟩,
    fun x q => ⟨funext fun k => (zsmul_eq_mul q (x k)).symm, rfl⟩, common_denominator,
    harmonic_notMem, fun h => (h _).elim harmonic_notMem, basis_notMem,
    fun h => seq_sums_fail (h ℕ _).2, fun h => seq_sums_fail (h.sumMap_surjective _),
    seq_finite_sums⟩

end

end Arche.Lessons.Next.N9Scalars.NearMisses
