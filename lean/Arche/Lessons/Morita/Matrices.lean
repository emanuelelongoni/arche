import Arche.Lessons.Morita.Theorem

/-! The right modules over the ring of `n × n` matrices over `R` are the rows of length `n` with
entries in a right `R`-module. -/

namespace Arche.Lessons.Morita.Matrices

open CategoryTheory MulOpposite Matrix
open Arche.Lessons.Modules.TensorHom Arche.Lessons.Morita.Shared Arche.Lessons.Morita.Theorem

universe u w

/-- The ring `M_n(R)`. -/
abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

/-- The matrix with `r` at the place `(i, j)`. -/
abbrev E {n : ℕ} {R : Type*} [Ring R] (i j : Fin n) (r : R) : Mat n R := Matrix.single i j r

/-- The set `M^n` of rows with entries in `M`. -/
def Rows (n : ℕ) (M : Type*) := Fin n → M

section Rows
variable {n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

instance : AddCommGroup (Rows n M) := inferInstanceAs (AddCommGroup (Fin n → M))

/-- Matrices act on rows by the usual product from the right. -/
instance : SMul (Mat n R)ᵐᵒᵖ (Rows n M) where
  smul s m := fun j => ∑ i, op (s.unop i j) • m i

lemma smul_rows (s : Mat n R) (m : Rows n M) (j : Fin n) :
    (op s • m) j = ∑ i, op (s i j) • m i := rfl

lemma add_rows (x y : Rows n M) (j : Fin n) : (x + y) j = x j + y j := rfl

instance : Module (Mat n R)ᵐᵒᵖ (Rows n M) where
  one_smul m := funext fun j => by
    rw [← op_one, smul_rows, Finset.sum_eq_single j]
    · rw [Matrix.one_apply_eq, op_one, one_smul]
    · intro i _ hi; rw [Matrix.one_apply_ne hi, op_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ j) h
  mul_smul s t m := funext fun j => by
    induction s using MulOpposite.rec' with | h s => ?_
    induction t using MulOpposite.rec' with | h t => ?_
    have h (i : Fin n) : op ((t * s) i j) • m i = ∑ a, op (s a j) • op (t i a) • m i := by
      rw [Matrix.mul_apply, Finset.op_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => by rw [op_mul, mul_smul]
    exact (Finset.sum_congr rfl fun i _ => h i).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.smul_sum.symm))
  smul_zero s := funext fun j => Finset.sum_eq_zero fun i _ => smul_zero _
  smul_add s x y := funext fun j => by
    refine Eq.trans ?_ (Finset.sum_add_distrib (f := fun i => op (s.unop i j) • x i)
      (g := fun i => op (s.unop i j) • y i))
    exact Finset.sum_congr rfl fun i _ => smul_add _ _ _
  add_smul s t x := funext fun j => by
    refine Eq.trans ?_ (Finset.sum_add_distrib (f := fun i => op (s.unop i j) • x i)
      (g := fun i => op (t.unop i j) • x i))
    exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
  zero_smul x := funext fun j => Finset.sum_eq_zero fun i _ => zero_smul _ _

/-- A linear map applied to each entry of a row. -/
def mapRows {N : Type*} [AddCommGroup N] [Module Rᵐᵒᵖ N] (f : M →ₗ[Rᵐᵒᵖ] N) :
    Rows n M →ₗ[(Mat n R)ᵐᵒᵖ] Rows n N where
  toFun m j := f (m j)
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' _ _ := funext fun _ => (map_sum f _ _).trans
    (Finset.sum_congr rfl fun _ _ => map_smul f _ _)

end Rows

/-! ### The equivalence -/

noncomputable section

section Equivalence
variable (n : ℕ) (R : Type u) [Ring R]

/-- The progenerator `P = R^n` of columns. -/
abbrev Col := Fin n → R

/-- `R^n` is a progenerator for `n ≥ 1`. -/
theorem col_progenerator [NeZero n] : IsProgenerator R (Col n R) := by
  have hR : Module.Projective Rᵐᵒᵖ R := Module.Projective.of_equiv
    ({ (opAddEquiv (α := R)).symm with
        map_smul' := fun _ _ => rfl } : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] R)
  have hF : Module.Finite Rᵐᵒᵖ R := ⟨⟨{(1 : R)}, top_unique fun x _ => by
    rw [Finset.coe_singleton]
    exact Submodule.mem_span_singleton.2 ⟨op x, one_mul x⟩⟩⟩
  refine ⟨inferInstance, inferInstance, 1, le_rfl,
    (LinearMap.proj (R := Rᵐᵒᵖ) (φ := fun _ : Fin n => R) 0).comp
      (LinearMap.proj (R := Rᵐᵒᵖ) (φ := fun _ : Fin 1 => Col n R) 0), fun r => ⟨fun _ _ => r, rfl⟩⟩

lemma col_expand (v : Col n R) : v = ∑ i, op (v i) • (Pi.single i 1 : Col n R) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- `End_R(P) = M_n(R)`: matrices act on columns from the left. -/
def matEnd : Mat n R ≃+* S R (Col n R) where
  toFun s :=
    { toFun := fun v => s *ᵥ v
      map_add' := mulVec_add s
      map_smul' := fun r v => mulVec_smul s r v }
  invFun f := Matrix.of fun i j => f (Pi.single j 1) i
  left_inv s := by ext i j; simp
  right_inv f := by
    refine LinearMap.ext fun v => ?_
    conv_rhs => rw [col_expand n R v, map_sum]
    ext i
    simp [mulVec, dotProduct, Finset.sum_apply]
  map_mul' s t := LinearMap.ext fun v => (mulVec_mulVec v s t).symm
  map_add' s t := LinearMap.ext fun v => add_mulVec s t v

/-- A linear map `R^n → M` is the row of the images of the basis. -/
def rowEquiv (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    RightHom R (Col n R) M ≃+ Rows n M where
  toFun v i := val v (Pi.single i 1)
  invFun m := show Col n R →ₗ[Rᵐᵒᵖ] M from
    { toFun := fun x => ∑ i, op (x i) • m i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [Finset.smul_sum, mul_smul] }
  left_inv v := right_ext fun x =>
    ((congrArg (val v) (col_expand n R x)).trans ((map_sum (val v) _ _).trans
      (Finset.sum_congr rfl fun i _ => map_smul (val v) _ _))).symm
  right_inv m := funext fun j => by
    change ∑ i, op ((Pi.single j 1 : Col n R) i) • m i = m j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  map_add' _ _ := rfl

/-- The action of `End_R(P)` on `Hom(P, M)` becomes the product of a row and a matrix. -/
lemma row_smul (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M] (v : RightHom R (Col n R) M)
    (s : Mat n R) : rowEquiv n R M (op (matEnd n R s) • v) = op s • rowEquiv n R M v := by
  funext j
  change val v (s *ᵥ Pi.single j 1) = ∑ i, op (s i j) • val v (Pi.single i 1)
  rw [col_expand n R (s *ᵥ Pi.single j 1), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; simp

/-- The functor `M ↦ M^n`. -/
def rowF : RightMod R ⥤ RightMod (Mat n R) where
  obj M := ModuleCat.of _ (Rows n M)
  map f := ModuleCat.ofHom (mapRows f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Hom_R(P, M)` as a module over `M_n(R) = End_R(P)`. -/
@[instance_reducible] def matHom (M : RightMod R) : Module (Mat n R)ᵐᵒᵖ (RightHom R (Col n R) M) :=
  Module.compHom _ (RingEquiv.op (matEnd n R)).toRingHom

/-- The rows as an isomorphism over `M_n(R)`. -/
def rowLin (M : RightMod R) : @LinearEquiv _ _ _ _ (RingHom.id (Mat n R)ᵐᵒᵖ) (RingHom.id _) _ _
    (RightHom R (Col n R) M) (Rows n M) _ _ (matHom n R M) _ :=
  letI := matHom n R M
  { rowEquiv n R M with map_smul' := fun s v => row_smul n R M v s.unop }

/-- `M ↦ M^n` is the functor `Hom_R(P, -)`, read over `M_n(R) = End_R(P)`. -/
def rowIso : F R (Col n R) ⋙
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.op (matEnd n R))).functor ≅
      rowF n R :=
  NatIso.ofComponents (fun M => letI := matHom n R M; (rowLin n R M).toModuleIso)
    fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- By Morita's theorem `M ↦ M^n` is an equivalence. -/
theorem rowF_equivalence [NeZero n] : (rowF n R).IsEquivalence := by
  have : (F R (Col n R)).IsEquivalence :=
    (equivalence R (Col n R) (col_progenerator n R)).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (rowIso n R)

end Equivalence

/-! ### Back again -/

section Back
variable (n : ℕ) [NeZero n] (R : Type*) [Ring R] (N : Type*) [AddCommGroup N]
  [Module (Mat n R)ᵐᵒᵖ N]

/-- The group `N E₁₁`; the first index is `0` here. -/
def Corner : AddSubgroup N where
  carrier := {x | op (E 0 0 1 : Mat n R) • x = x}
  add_mem' {x y} hx hy := by
    change op (E 0 0 1 : Mat n R) • _ = _ at hx hy ⊢; rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  neg_mem' {x} hx := by change op (E 0 0 1 : Mat n R) • _ = _ at hx ⊢; rw [smul_neg, hx]

variable {n R N}

omit [NeZero n] in
/-- `x s t = x (s t)`. -/
lemma act (s t : Mat n R) (x : N) : op t • op s • x = op (s * t) • x := by
  rw [op_mul, mul_smul]

omit [NeZero n] in
lemma E_mul (i j l : Fin n) (a b : R) : E i j a * E j l b = E i l (a * b) :=
  Matrix.single_mul_single_same ..

lemma mem_corner (x : N) (i : Fin n) (r : R) : op (E i 0 r) • x ∈ Corner n R N := by
  change op (E 0 0 1 : Mat n R) • op (E i 0 r) • x = op (E i 0 r) • x
  rw [act, E_mul, mul_one]

lemma corner_eq (x : N) : x ∈ Corner n R N ↔ ∃ y : N, x = op (E 0 0 1 : Mat n R) • y :=
  ⟨fun h => ⟨x, h.symm⟩, fun ⟨y, hy⟩ => hy ▸ mem_corner y 0 1⟩

/-- `N E₁₁` is a right `R`-module by the action of the matrices `r E₁₁`. -/
instance : Module Rᵐᵒᵖ (Corner n R N) where
  smul r x := ⟨op (E 0 0 r.unop : Mat n R) • (x : N), mem_corner _ _ _⟩
  one_smul x := Subtype.ext x.2
  mul_smul r s x := Subtype.ext (by
    change op (E 0 0 (s.unop * r.unop) : Mat n R) • (x : N) =
      op (E 0 0 r.unop : Mat n R) • op (E 0 0 s.unop : Mat n R) • (x : N)
    rw [act, E_mul])
  smul_zero r := Subtype.ext (smul_zero _)
  smul_add r x y := Subtype.ext (smul_add _ _ _)
  add_smul r s x := Subtype.ext (by
    change op (E 0 0 (r.unop + s.unop) : Mat n R) • (x : N) =
      op (E 0 0 r.unop : Mat n R) • (x : N) + op (E 0 0 s.unop : Mat n R) • (x : N)
    rw [← add_smul, ← MulOpposite.op_add, E, E, E, Matrix.single_add])
  zero_smul x := Subtype.ext (by
    change op (E 0 0 0 : Mat n R) • (x : N) = 0
    rw [E, Matrix.single_zero, op_zero, zero_smul])

lemma coe_smul (r : R) (x : Corner n R N) :
    ((op r • x : Corner n R N) : N) = op (E 0 0 r : Mat n R) • (x : N) := rfl

omit [NeZero n] in
/-- `∑ E_jj = 1`. -/
lemma sum_E : ∑ j : Fin n, E j j (1 : R) = (1 : Mat n R) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · exact Matrix.single_apply_same _ _ _
    · intro a _ ha; exact Matrix.single_apply_of_ne _ _ _ _ _ (fun h => ha h.1)
    · exact fun h => absurd (Finset.mem_univ i) h
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun a _ => Matrix.single_apply_of_ne _ _ _ _ _
      (fun h' => h (h'.1.symm.trans h'.2))

lemma E_sandwich (s : Mat n R) (i j : Fin n) :
    E 0 i 1 * s * E j 0 1 = E 0 0 (s i j) := by
  rw [Matrix.single_mul_mul_single, one_mul, mul_one]

/-- `x ↦ (x E₁₁, x E₂₁, …, x E_n1)` is an isomorphism `N → (N E₁₁)^n` of `M_n(R)`-modules, with the
inverse `(x_j) ↦ ∑ x_j E_1j`. -/
def back : N ≃ₗ[(Mat n R)ᵐᵒᵖ] Rows n (Corner n R N) where
  toFun x j := ⟨op (E j 0 1 : Mat n R) • x, mem_corner x j 1⟩
  invFun y := ∑ j, op (E 0 j 1 : Mat n R) • (y j : N)
  map_add' x y := funext fun j => Subtype.ext (smul_add _ _ _)
  map_smul' s x := funext fun j => Subtype.ext (by
    induction s using MulOpposite.rec' with | h s => ?_
    refine Eq.trans ?_ (map_sum (Corner n R N).subtype _ _).symm
    change op (E j 0 1 : Mat n R) • op s • x =
      ∑ i, op (E 0 0 (s i j) : Mat n R) • op (E i 0 1 : Mat n R) • x
    have h (i : Fin n) : E i 0 (1 : R) * E 0 0 (s i j) = E i i 1 * s * E j 0 1 := by
      rw [← E_sandwich, ← mul_assoc, ← mul_assoc, E_mul, one_mul]
    simp only [act, h]
    rw [← Finset.sum_smul, ← Finset.op_sum, ← Finset.sum_mul, ← Finset.sum_mul, sum_E, one_mul])
  left_inv x := by
    simp only [act, E_mul, one_mul]
    rw [← Finset.sum_smul, ← Finset.op_sum, sum_E, op_one, one_smul]
  right_inv y := funext fun i => Subtype.ext (by
    change op (E i 0 1 : Mat n R) • ∑ j, op (E 0 j 1 : Mat n R) • (y j : N) = y i
    rw [Finset.smul_sum, Finset.sum_eq_single i]
    · rw [act, E_mul, one_mul]; exact show op (E 0 0 1 : Mat n R) • (y i : N) = y i from (y i).2
    · intro j _ hj
      rw [act, Matrix.single_mul_single_of_ne (h := hj), op_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h)

end Back

/-! ### What follows -/

section Field
variable (n : ℕ) [NeZero n] (k : Type*) [Field k]

/-- Rows of finite sums are finite sums of rows. -/
def swap (ι : Type*) : (ι →₀ Rows n k) ≃ₗ[(Mat n k)ᵐᵒᵖ] Rows n (ι →₀ k) where
  toFun x j := x.mapRange (fun m => m j) rfl
  invFun y := Finsupp.ofSupportFinite (fun a j => y j a) (by
    refine (Set.finite_iUnion fun j => (y j).hasFiniteSupport).subset fun a ha => ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    exact Set.mem_iUnion.2 ⟨j, hj⟩)
  left_inv x := by ext a : 1; rfl
  right_inv y := funext fun j => by ext a; rfl
  map_add' x y := funext fun j => by ext a; rfl
  map_smul' s x := funext fun j => by
    ext a
    let g (i : Fin n) : ι →₀ k := op (s.unop i j) • x.mapRange (fun m : Rows n k => m i) rfl
    exact (map_sum (FunLike.evalAddMonoidHom (ι →₀ k) a) g Finset.univ).symm

/-- Every right module over `M_n(k)` is a direct sum of copies of the module of rows. -/
theorem sum_of_rows (N : Type w) [AddCommGroup N] [Module (Mat n k)ᵐᵒᵖ N] :
    ∃ ι : Type w, Nonempty (N ≃ₗ[(Mat n k)ᵐᵒᵖ] (ι →₀ Rows n k)) := by
  let V := Corner n k N
  let ι := Module.Free.ChooseBasisIndex kᵐᵒᵖ V
  let b : Module.Basis ι kᵐᵒᵖ V := Module.Free.chooseBasis kᵐᵒᵖ V
  let ek : kᵐᵒᵖ ≃ₗ[kᵐᵒᵖ] k :=
    { (opAddEquiv (α := k)).symm with map_smul' := fun _ _ => rfl }
  let e : V ≃ₗ[kᵐᵒᵖ] (ι →₀ k) := b.repr.trans (Finsupp.mapRange.linearEquiv ek)
  let e' : Rows n V ≃ₗ[(Mat n k)ᵐᵒᵖ] Rows n (ι →₀ k) :=
    LinearEquiv.ofLinearMap (mapRows e.toLinearMap) (mapRows e.symm.toLinearMap)
      (LinearMap.ext fun x => funext fun j => e.apply_symm_apply _)
      (LinearMap.ext fun x => funext fun j => e.symm_apply_apply _)
  exact ⟨ι, ⟨back.trans (e'.trans (swap n k ι).symm)⟩⟩

instance : Nontrivial (Rows n k) := inferInstanceAs (Nontrivial (Fin n → k))

/-- The module of rows is simple. -/
theorem rows_simple : IsSimpleModule (Mat n k)ᵐᵒᵖ (Rows n k) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun x hx y => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine ⟨op (Matrix.of fun a j => if a = i then (x i)⁻¹ * y j else 0), funext fun j => ?_⟩
  change ∑ a, x a * (if a = i then (x i)⁻¹ * y j else 0) = y j
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]; exact mul_inv_cancel_left₀ hi _
  · intro a _ ha; rw [ite_eq_right ha, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Every simple right module is isomorphic to the module of rows. -/
theorem simple_unique (N : Type*) [AddCommGroup N] [Module (Mat n k)ᵐᵒᵖ N]
    [IsSimpleModule (Mat n k)ᵐᵒᵖ N] : Nonempty (Rows n k ≃ₗ[(Mat n k)ᵐᵒᵖ] N) := by
  have := rows_simple n k
  obtain ⟨ι, ⟨e⟩⟩ := sum_of_rows n k N
  have : Nontrivial N := IsSimpleModule.nontrivial (Mat n k)ᵐᵒᵖ N
  obtain ⟨x, hx⟩ := exists_ne (0 : N)
  obtain ⟨a, -⟩ := Finsupp.ne_iff.1 (mt e.map_eq_zero_iff.1 hx)
  let f : Rows n k →ₗ[(Mat n k)ᵐᵒᵖ] N := e.symm.toLinearMap.comp (Finsupp.lsingle a)
  have hf : f ≠ 0 := fun h => by
    obtain ⟨y, hy⟩ := exists_ne (0 : Rows n k)
    have h1 : e.symm (Finsupp.single a y) = 0 := LinearMap.congr_fun h y
    rw [e.symm.map_eq_zero_iff, Finsupp.single_eq_zero] at h1
    exact hy h1
  exact ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf)⟩

end Field

section Centre
variable (n : ℕ) [NeZero n] (R : Type*) [Ring R]

/-- The centre of `M_n(R)` consists of the matrices `z I` with `z` in the centre of `R`. -/
theorem centre_iff (s : Mat n R) :
    s ∈ Subring.center (Mat n R) ↔ ∃ z ∈ Subring.center R, s = Matrix.scalar (Fin n) z := by
  constructor
  · intro h
    have hc (t : Mat n R) : t * s = s * t := Subring.mem_center_iff.1 h t
    obtain ⟨z, hz⟩ := Matrix.mem_range_scalar_of_commute_single (M := s) fun i j _ => hc _
    refine ⟨z, Subring.mem_center_iff.2 fun r => ?_, hz.symm⟩
    have := congrFun (congrFun (hc (Matrix.scalar (Fin n) r)) 0) 0
    rw [← hz, ← map_mul, ← map_mul] at this
    simpa using this
  · rintro ⟨z, hz, rfl⟩
    refine Subring.mem_center_iff.2 fun t => ?_
    exact (Matrix.scalar_commute z (fun r => (Subring.mem_center_iff.1 hz r).symm) t).symm.eq

/-- So the centres of `R` and of `M_n(R)` are isomorphic. -/
def centreIso : Subring.center R ≃+* Subring.center (Mat n R) :=
  RingEquiv.ofBijective
    (((Matrix.scalar (Fin n)).comp (Subring.center R).subtype).codRestrict (Subring.center (Mat n R))
      fun z => (centre_iff n R _).2 ⟨z, z.2, rfl⟩)
    ⟨fun z z' h => Subtype.ext (Matrix.scalar_inj.1 (congrArg Subtype.val h)), fun ⟨s, hs⟩ => by
      obtain ⟨z, hz, rfl⟩ := (centre_iff n R s).1 hs
      exact ⟨⟨z, hz⟩, rfl⟩⟩

end Centre

section Two
variable (k : Type u) [Field k]

/-- `E₁₂ ≠ 0` has the square `0`. -/
lemma nilpotent : (E 0 1 1 : Mat 2 k) ≠ 0 ∧ (E 0 1 1 : Mat 2 k) * E 0 1 1 = 0 := by
  refine ⟨fun h => ?_, Matrix.single_mul_single_of_ne (h := by decide) ..⟩
  simpa using congrFun (congrFun h 0) 1

/-- `M_2(k)` and `k` are not isomorphic. -/
lemma not_iso : IsEmpty (Mat 2 k ≃+* k) := ⟨fun e => by
  obtain ⟨h1, h2⟩ := nilpotent k
  have h := congrArg e h2
  rw [map_mul, map_zero, mul_self_eq_zero, e.map_eq_zero_iff] at h
  exact h1 h⟩

/-- The module `k` goes to one row, and this is not the free module `M_2(k)`. -/
lemma not_free : IsEmpty (Rows 2 k ≃ₗ[(Mat 2 k)ᵐᵒᵖ] Mat 2 k) := ⟨fun e => by
  have := rows_simple 2 k
  have hs : IsSimpleModule (Mat 2 k)ᵐᵒᵖ (Mat 2 k) := IsSimpleModule.congr e.symm
  let U : Submodule (Mat 2 k)ᵐᵒᵖ (Mat 2 k) :=
    { carrier := {s | ∀ j, s 1 j = 0}
      add_mem' := fun hs ht j => by rw [Matrix.add_apply, hs j, ht j, add_zero]
      zero_mem' := fun _ => rfl
      smul_mem' := fun t s hs j => by
        change (s * t.unop) 1 j = 0
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [hs i, zero_mul] }
  rcases eq_bot_or_eq_top U with h | h
  · have : (E 0 1 1 : Mat 2 k) ∈ U := fun j => by simp
    rw [h] at this
    exact (nilpotent k).1 this
  · have : (1 : Mat 2 k) ∈ U := h ▸ Submodule.mem_top
    exact one_ne_zero ((Matrix.one_apply_eq (1 : Fin 2)).symm.trans (this 1))⟩

end Two

/-- `ring.morita.eg-matrices`. -/
theorem matrices :
    -- the equivalence `M ↦ M^n`
    (∀ (n : ℕ) [NeZero n] (R : Type u) [Ring R],
      IsProgenerator R (Col n R) ∧
      (∃ e : Mat n R ≃+* S R (Col n R), ∀ s v, e s v = s *ᵥ v) ∧
      (∀ M : RightMod R, ∃ e : RightHom R (Col n R) M ≃+ Rows n M,
        (∀ v i, e v i = val v (Pi.single i 1)) ∧
        ∀ v s, e (op (matEnd n R s) • v) = op s • e v) ∧
      (rowF n R).IsEquivalence) ∧
    -- back again
    (∀ (n : ℕ) [NeZero n] (R : Type u) [Ring R] (N : RightMod (Mat n R)),
      ∃ e : N ≃ₗ[(Mat n R)ᵐᵒᵖ] Rows n (Corner n R N),
        (∀ x j, ((e x j : Corner n R N) : N) = op (E j 0 1 : Mat n R) • x) ∧
        ∀ y, e.symm y = ∑ j : Fin n, op (E 0 j 1 : Mat n R) • (y j : N)) ∧
    -- modules over `M_n(k)`
    (∀ (n : ℕ) [NeZero n] (k : Type u) [Field k],
      (∀ N : RightMod (Mat n k), ∃ ι : Type u, Nonempty (N ≃ₗ[(Mat n k)ᵐᵒᵖ] (ι →₀ Rows n k))) ∧
      IsSimpleModule (Mat n k)ᵐᵒᵖ (Rows n k) ∧
      ∀ N : RightMod (Mat n k), IsSimpleModule (Mat n k)ᵐᵒᵖ N →
        Nonempty (Rows n k ≃ₗ[(Mat n k)ᵐᵒᵖ] N)) ∧
    -- the centre
    (∀ (n : ℕ) [NeZero n] (R : Type u) [Ring R],
      (∀ s : Mat n R, s ∈ Subring.center (Mat n R) ↔
        ∃ z ∈ Subring.center R, s = Matrix.scalar (Fin n) z) ∧
      Nonempty (Subring.center R ≃+* Subring.center (Mat n R))) ∧
    -- `M_2(k)` and `k`, and what is not preserved
    ∀ (k : Type u) [Field k],
      Nonempty (RightMod k ≌ RightMod (Mat 2 k)) ∧ IsEmpty (Mat 2 k ≃+* k) ∧
      (Finite k → Nat.card (Mat 2 k) ≠ Nat.card k) ∧
      Module.finrank k (Mat 2 k) ≠ Module.finrank k k ∧
      NoZeroDivisors k ∧ ¬ NoZeroDivisors (Mat 2 k) ∧
      IsEmpty ((rowF 2 k).obj (ModuleCat.of kᵐᵒᵖ k) ≃ₗ[(Mat 2 k)ᵐᵒᵖ] Mat 2 k) := by
  refine ⟨fun n _ R _ => ⟨col_progenerator n R, ⟨matEnd n R, fun _ _ => rfl⟩,
      fun M => ⟨rowEquiv n R M, fun _ _ => rfl, row_smul n R M⟩, rowF_equivalence n R⟩,
    fun n _ R _ N => ⟨back, fun _ _ => rfl, fun _ => rfl⟩,
    fun n _ k _ => ⟨fun N => sum_of_rows n k N, rows_simple n k, fun N _ => simple_unique n k N⟩,
    fun n _ R _ => ⟨centre_iff n R, ⟨centreIso n R⟩⟩,
    fun k _ => ⟨?_, not_iso k, fun _ => ?_, ?_, inferInstance, fun h => ?_, not_free k⟩⟩
  · have := rowF_equivalence 2 k
    exact ⟨(rowF 2 k).asEquivalence⟩
  · have h1 : 1 < Nat.card k := Finite.one_lt_card
    have h : Nat.card (Mat 2 k) = (Nat.card k ^ 2) ^ 2 := by
      change Nat.card (Fin 2 → Fin 2 → k) = _
      simp [Nat.card_fun]
    rw [h, ← pow_mul]
    exact (lt_self_pow₀ h1 (by norm_num)).ne'
  · rw [Module.finrank_matrix, Module.finrank_self]; simp
  · exact (nilpotent k).1 (mul_self_eq_zero.1 (nilpotent k).2)

end

end Arche.Lessons.Morita.Matrices
