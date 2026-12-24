import Mathlib

/-! Definitions and auxiliary lemmas for the certificates on representations in characteristic p.

* `IsSimpleList A S`: the family `S` is a complete list of the simple `A`-modules without repetition.
  "Up to isomorphism" is expressed by such lists in all files of the folder.
* `RegularClasses p G`: the conjugacy classes of the elements of order not divisible by `p`.
* `IsSummand A M Y`: `M` is isomorphic to a direct summand of `Y`.
* `Ind k H N`: the induced module `k[G] ⊗_{k[H]} N`. Mathlib's tensor product needs a commutative
  ring, so this is `k[G] ⊗_ℤ N` modulo the relations `x h ⊗ n = x ⊗ h n`, which is the definition of
  the tensor product over `k[H]`. -/

namespace Arche.Lessons.ModularRepresentations.Shared

open MonoidAlgebra
open scoped TensorProduct
noncomputable section

/-! ### Lists of simple modules -/
section Lists
universe u v w w'
variable (A : Type u) [Ring A]

/-- Simple modules, no two of them isomorphic, such that every simple module is isomorphic to one of
them. Every simple module is isomorphic to `A ⧸ m` for a maximal left ideal `m`, so completeness is
asked for these; `IsSimpleList.complete` gives it for modules in every universe. -/
structure IsSimpleList {ι : Type w} (S : ι → Type v) [∀ i, AddCommGroup (S i)]
    [∀ i, Module A (S i)] : Prop where
  simple : ∀ i, IsSimpleModule A (S i)
  distinct : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j
  cover : ∀ m : Submodule A A, IsCoatom m → ∃ i, Nonempty (S i ≃ₗ[A] (A ⧸ m))

variable {A} {ι : Type w} {S : ι → Type v} [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)]

theorem IsSimpleList.complete (h : IsSimpleList A S) (M : Type*) [AddCommGroup M] [Module A M]
    [IsSimpleModule A M] : ∃ i, Nonempty (S i ≃ₗ[A] M) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (inferInstance : IsSimpleModule A M)
  obtain ⟨i, ⟨f⟩⟩ := h.cover m (Ideal.isMaximal_def.mp hm)
  exact ⟨i, ⟨f.trans e.symm⟩⟩

/-- Two complete lists have the same number of members. -/
theorem IsSimpleList.equiv (h : IsSimpleList A S) {κ : Type*} {T : κ → Type*}
    [∀ i, AddCommGroup (T i)] [∀ i, Module A (T i)] (h' : IsSimpleList A T) :
    ∃ f : ι ≃ κ, ∀ i, Nonempty (S i ≃ₗ[A] T (f i)) := by
  have a (i : ι) : ∃ j, Nonempty (S i ≃ₗ[A] T j) := by
    have := h.simple i
    obtain ⟨j, ⟨e⟩⟩ := h'.complete (S i)
    exact ⟨j, ⟨e.symm⟩⟩
  choose f hf using a
  refine ⟨Equiv.ofBijective f ⟨fun i j e => ?_, fun j => ?_⟩, hf⟩
  · obtain ⟨x⟩ := hf i
    rw [e] at x
    exact h.distinct i j ⟨x.trans (hf j).some.symm⟩
  · have := h'.simple j
    obtain ⟨i, ⟨e⟩⟩ := h.complete (T j)
    exact ⟨i, h'.distinct _ _ ⟨(hf i).some.symm.trans e⟩⟩

end Lists

/-! ### p-regular classes -/

/-- The conjugacy classes of the elements whose order is not divisible by `p`. -/
def RegularClasses (p : ℕ) (G : Type*) [Group G] :=
  {c : ConjClasses G // ∃ g, ConjClasses.mk g = c ∧ ¬ p ∣ orderOf g}

/-! ### Direct summands -/
section Summands
variable (A : Type*) [Ring A] (M Y : Type*) [AddCommGroup M] [Module A M] [AddCommGroup Y] [Module A Y]

/-- `M` is isomorphic to a direct summand of `Y`. -/
def IsSummand : Prop := ∃ S T : Submodule A Y, IsCompl S T ∧ Nonempty (M ≃ₗ[A] S)

variable {A M Y}

theorem isCompl_range_ker {i : M →ₗ[A] Y} {q : Y →ₗ[A] M}
    (h : q ∘ₗ i = LinearMap.id) : IsCompl (LinearMap.range i) (LinearMap.ker q) := by
  have e (m : M) : q (i m) = m := LinearMap.congr_fun h m
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique fun y _ => ?_)⟩
  · rintro _ ⟨m, rfl⟩ hm
    rw [LinearMap.mem_ker, e] at hm
    rw [hm, map_zero]
  · exact Submodule.mem_sup.mpr ⟨i (q y), ⟨q y, rfl⟩, y - i (q y), by simp [e], by simp⟩

theorem isSummand_iff : IsSummand A M Y ↔
    ∃ (i : M →ₗ[A] Y) (q : Y →ₗ[A] M), q ∘ₗ i = LinearMap.id := by
  constructor
  · rintro ⟨S, T, h, ⟨e⟩⟩
    refine ⟨S.subtype ∘ₗ e, e.symm ∘ₗ S.projectionOnto T h, ?_⟩
    ext m
    simp
  · rintro ⟨i, q, h⟩
    have inj : Function.Injective i := fun a b e => by
      simpa using (LinearMap.congr_fun h a).symm.trans ((congrArg q e).trans (LinearMap.congr_fun h b))
    exact ⟨LinearMap.range i, LinearMap.ker q, isCompl_range_ker h,
      ⟨LinearEquiv.ofInjective i inj⟩⟩

variable (A M) in
/-- `M` is not `0` and not a direct sum of two nonzero submodules. -/
def Indecomposable : Prop := Nontrivial M ∧ ∀ S T : Submodule A M, IsCompl S T → S = ⊥ ∨ T = ⊥

end Summands

/-! ### Restriction and induction -/
section Induction
variable (k : Type*) [CommRing k] {G : Type*} [Group G] (H : Subgroup G)

/-- The inclusion `k[H] → k[G]`. -/
abbrev incl : k[H] →+* k[G] := MonoidAlgebra.mapDomainRingHom k H.subtype

/-- `k[G]` as a left `k[H]`-module. A `k[G]`-module `M` with `[Module k[H] M]` and
`[IsScalarTower k[H] k[G] M]` is `M` with its restriction to `H`. -/
instance resModule : Module k[H] k[G] := Module.compHom k[G] (incl k H)

theorem res_smul_def (a : k[H]) (x : k[G]) : a • x = incl k H a * x := rfl

instance : IsScalarTower k[H] k[G] k[G] := ⟨fun a x y => mul_assoc (incl k H a) x y⟩

variable {k H} in
theorem res_smul {M : Type*} [AddCommGroup M] [Module k[G] M] [Module k[H] M]
    [IsScalarTower k[H] k[G] M] (a : k[H]) (m : M) : a • m = incl k H a • m := by
  rw [← one_smul k[G] m, ← smul_assoc, res_smul_def, mul_one, one_smul]

theorem isScalarTower_res (M : Type*) [AddCommGroup M] [Module k[G] M] :
    letI := Module.compHom M (incl k H)
    IsScalarTower k[H] k[G] M :=
  letI := Module.compHom M (incl k H)
  ⟨fun a x m => mul_smul (incl k H a) x m⟩

/-- The restriction of a `k[G]`-module to `H` keeps the scalars of `k`. -/
theorem isScalarTower_base (M : Type*) [AddCommGroup M] [Module k[G] M] [Module k M]
    [IsScalarTower k k[G] M] :
    letI := Module.compHom M (incl k H)
    IsScalarTower k k[H] M :=
  letI := Module.compHom M (incl k H)
  ⟨fun c x y => by
    change incl k H (c • x) • y = c • (incl k H x • y)
    rw [← smul_assoc c]
    congr 1
    exact map_smul (MonoidAlgebra.mapDomainAlgHom k k H.subtype) c x⟩

variable (N : Type*) [AddCommGroup N] [Module k[H] N]

/-- The relations `x h ⊗ n = x ⊗ h n`. -/
def indRel : Submodule k[G] (k[G] ⊗[ℤ] N) :=
  Submodule.span _ {z | ∃ (x : k[G]) (a : k[H]) (n : N),
    z = (x * incl k H a) ⊗ₜ[ℤ] n - x ⊗ₜ[ℤ] (a • n)}

/-- The induced module `k[G] ⊗_{k[H]} N`. -/
def Ind := (k[G] ⊗[ℤ] N) ⧸ indRel k H N

instance : AddCommGroup (Ind k H N) := inferInstanceAs (AddCommGroup (_ ⧸ indRel k H N))
instance : Module k[G] (Ind k H N) := inferInstanceAs (Module k[G] (_ ⧸ indRel k H N))

namespace Ind
variable {N}
/-- The projection of `k[G] ⊗_ℤ N` to the induced module. -/
def mk : (k[G] ⊗[ℤ] N) →ₗ[k[G]] Ind k H N := (indRel k H N).mkQ

/-- `x ⊗ n` in the induced module. -/
def tmul (x : k[G]) (n : N) : Ind k H N := mk k H (x ⊗ₜ[ℤ] n)

theorem tmul_add (x : k[G]) (n n' : N) : tmul k H x (n + n') = tmul k H x n + tmul k H x n' := by
  simp only [tmul, TensorProduct.tmul_add, map_add]
theorem add_tmul (x y : k[G]) (n : N) : tmul k H (x + y) n = tmul k H x n + tmul k H y n := by
  simp only [tmul, TensorProduct.add_tmul, map_add]
theorem tmul_zero (x : k[G]) : tmul k H x (0 : N) = 0 := by
  simpa using tmul_add k H x (0 : N) 0
theorem zero_tmul (n : N) : tmul k H 0 n = 0 := by
  simpa using add_tmul k H (0 : k[G]) 0 n
theorem smul_tmul (x y : k[G]) (n : N) : x • tmul k H y n = tmul k H (x * y) n := by
  simp only [tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul]
theorem balanced (x : k[G]) (a : k[H]) (n : N) :
    tmul k H (x * incl k H a) n = tmul k H x (a • n) := by
  rw [← sub_eq_zero, tmul, tmul, ← map_sub (mk k H)]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨x, a, n, rfl⟩)

theorem induction {C : Ind k H N → Prop} (z : Ind k H N)
    (t : ∀ x n, C (tmul k H x n)) (add : ∀ a b, C a → C b → C (a + b)) : C z := by
  obtain ⟨z, rfl⟩ : ∃ y, mk k H y = z := (indRel k H N).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul x n => exact t x n
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- An additive map out of the induced module, from a balanced biadditive map. -/
def liftAdd {Y : Type*} [AddCommGroup Y] (f : k[G] →+ N →+ Y)
    (hf : ∀ x a n, f (x * incl k H a) n = f x (a • n)) : Ind k H N →+ Y := by
  refine QuotientAddGroup.lift (indRel k H N).toAddSubgroup
    (TensorProduct.liftAddHom f (fun r x n => by rw [map_zsmul, map_zsmul]; rfl)) ?_
  intro z hz
  change z ∈ indRel k H N at hz
  rw [indRel] at hz
  refine Submodule.closure_induction (p := fun z _ => TensorProduct.liftAddHom f _ z = 0)
    (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero]) ?_ hz
  rintro r _ ⟨x, a, n, rfl⟩
  rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_sub, sub_eq_zero]
  simpa [mul_assoc] using hf (r * x) a n

@[simp] theorem liftAdd_tmul {Y : Type*} [AddCommGroup Y] (f : k[G] →+ N →+ Y)
    (hf : ∀ x a n, f (x * incl k H a) n = f x (a • n)) (x : k[G]) (n : N) :
    liftAdd k H f hf (tmul k H x n) = f x n := rfl

/-- The universal property of the induced module: a `k[H]`-linear map `f : N → Y` into a
`k[G]`-module extends to `x ⊗ n ↦ x f(n)`. -/
def lift {Y : Type*} [AddCommGroup Y] [Module k[G] Y] [Module k[H] Y] [IsScalarTower k[H] k[G] Y]
    (f : N →ₗ[k[H]] Y) : Ind k H N →ₗ[k[G]] Y :=
  let F := liftAdd k H (N := N) (Y := Y)
    { toFun := fun x => (smulAddHom k[G] Y x).comp f.toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
    (fun x a n => by simp [mul_smul, res_smul])
  { F with
    map_smul' := fun r z => by
      change F (r • z) = r • F z
      induction z using Ind.induction with

      | t x n => rw [smul_tmul]; exact mul_smul r x (f n)
      | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb] }

@[simp] theorem lift_tmul {Y : Type*} [AddCommGroup Y] [Module k[G] Y] [Module k[H] Y]
    [IsScalarTower k[H] k[G] Y] (f : N →ₗ[k[H]] Y) (x : k[G]) (n : N) :
    lift k H f (tmul k H x n) = x • f n := rfl

end Ind
end Induction

end
end Arche.Lessons.ModularRepresentations.Shared
