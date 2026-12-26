import Arche.Lessons.First.W6Modules.Presented
import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Pi

/-! Linear maps out of a module with given generators and relations are the solutions of equations
(`mod.lost.solutions`). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.Solutions

open Function
open Arche.Lessons.First.W6Modules.Presented (relations presented)
open Arche.Lessons.Modules.FreeCoordinates (combination Generates)

noncomputable section

universe u v w

variable {R : Type u} [Ring R] {n : ℕ} {I : Type*}

/-- `S(A)`: the solutions in `A` of the equations `r_{i1} a_1 + … + r_{in} a_n = 0`, `i ∈ I`. -/
def S (r : I → Fin n → R) (A : Type*) [AddCommGroup A] [Module R A] : AddSubgroup (Fin n → A) where
  carrier := {a | ∀ i, ∑ j, r i j • a j = 0}
  zero_mem' i := by simp
  add_mem' ha hb i := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]
  neg_mem' ha i := by
    simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, ha i, neg_zero]

theorem mem_S {r : I → Fin n → R} {A : Type*} [AddCommGroup A] [Module R A] {a : Fin n → A} :
    a ∈ S r A ↔ ∀ i, ∑ j, r i j • a j = 0 := Iff.rfl

/-- The `x_j` generate `M`, and the rows `r_i` generate the module of the relations between them. -/
structure Presents {M : Type v} [AddCommGroup M] [Module R M] (x : Fin n → M)
    (r : I → Fin n → R) : Prop where
  generate : Submodule.span R (Set.range x) = ⊤
  relate : ∀ c : Fin n → R, c ∈ Submodule.span R (Set.range r) ↔ ∑ j, c j • x j = 0

variable {M : Type v} [AddCommGroup M] [Module R M] {x : Fin n → M} {r : I → Fin n → R}

theorem combination_eq {A : Type*} [AddCommGroup A] [Module R A] (a : Fin n → A)
    (c : Fin n → R) :
    combination a ((Finsupp.linearEquivFunOnFinite R R (Fin n)).symm c) = ∑ j, c j • a j := by
  rw [combination, Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem Presents.generates (h : Presents x r) : Generates R x := fun m => by
  have hm : m ∈ Submodule.span R (Set.range x) := h.generate ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hm
  exact ⟨_, (combination_eq x c).trans hc⟩

/-- Step 1: there is a linear map with the values `a_j` exactly if `(a_1, …, a_n)` is a solution.
This is `mod.first.presented`, part (c). -/
theorem exists_iff (h : Presents x r) {A : Type w} [AddCommGroup A] [Module R A]
    (a : Fin n → A) : (∃ u : M →ₗ[R] A, ∀ j, u (x j) = a j) ↔ a ∈ S r A := by
  let e := (Finsupp.linearEquivFunOnFinite R R (Fin n)).symm
  have rows : Submodule.span R (Set.range fun i => e (r i)) = relations R x := by
    have : (Set.range fun i => e (r i)) = e.toLinearMap '' Set.range r := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image]
    ext c
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact (combination_eq x d).trans ((h.relate d).mp hd)
    · intro hc
      refine ⟨e.symm c, (h.relate _).mpr ?_, e.apply_symm_apply c⟩
      rw [← combination_eq]
      exact (congrArg (combination x) (e.apply_symm_apply c)).trans hc
  rw [(((presented R M).1 x h.generates).2 A a).2.2 _ rows, Set.forall_mem_range]
  exact forall_congr' fun i => by rw [combination_eq]

/-- Step 1: there is only one. -/
theorem unique (h : Presents x r) {A : Type w} [AddCommGroup A] [Module R A]
    (u u' : M →ₗ[R] A) (hu : ∀ j, u (x j) = u' (x j)) : u = u' :=
  (((presented.{u, v, w, 0} R M).1 x h.generates).2 A fun j => u' (x j)).2.1 u u' hu fun _ => rfl

/-- Part (a): the map `Hom(M, A) → S(A)`, `u ↦ (u(x_1), …, u(x_n))`. -/
def values (h : Presents x r) (A : Type w) [AddCommGroup A] [Module R A] :
    (M →ₗ[R] A) →+ S r A where
  toFun u := ⟨fun j => u (x j), (exists_iff h _).mp ⟨u, fun _ => rfl⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem values_bijective (h : Presents x r) (A : Type w) [AddCommGroup A] [Module R A] :
    Bijective (values h A) :=
  ⟨fun u u' e => unique h u u' fun j => congrFun (congrArg Subtype.val e) j, fun a =>
    let ⟨u, hu⟩ := (exists_iff h a.1).mpr a.2
    ⟨u, Subtype.ext (funext hu)⟩⟩

/-- Step 2, on the tuples: `f` carries solutions to solutions. -/
theorem along (h : Presents x r) {A B : Type w} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (f : A →ₗ[R] B) (a : Fin n → A) (ha : a ∈ S r A) : (fun j => f (a j)) ∈ S r B := by
  obtain ⟨u, hu⟩ := (exists_iff h a).mpr ha
  exact (exists_iff h _).mp ⟨f ∘ₗ u, fun j => congrArg f (hu j)⟩

/-- Step 3, first claim. -/
theorem back {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (hf : Injective f) (a : Fin n → A) (ha : (fun j => f (a j)) ∈ S r B) :
    a ∈ S r A := fun i => by
  apply hf
  rw [map_zero, ← ha i, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul f _ _

/-- Step 3, second claim. -/
theorem comes {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Injective f)
    (hfg : Exact f g) (b : Fin n → B) (hb : b ∈ S r B) (hg : ∀ j, g (b j) = 0) :
    ∃! a : Fin n → A, a ∈ S r A ∧ ∀ j, f (a j) = b j := by
  choose a ha using fun j => (hfg (b j)).mp (hg j)
  refine ⟨a, ⟨back f hf a ?_, ha⟩, fun a' ha' => funext fun j => hf ((ha'.2 j).trans (ha j).symm)⟩
  rwa [show (fun j => f (a j)) = b from funext ha]

/-- `ℤ/m` has one generator `1`, and the row `(m)` generates the relations. -/
theorem cyclic_presents (m : ℕ) :
    Presents (R := ℤ) (fun _ : Fin 1 => (1 : ZMod m)) (fun _ : Unit => fun _ : Fin 1 => (m : ℤ)) where
  generate := by
    refine Submodule.eq_top_iff'.mpr fun y => ?_
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨fun _ => k, ?_⟩
    simp
  relate c := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    simp only [Finset.univ_unique, Finset.sum_singleton, zsmul_eq_mul, mul_one]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d (), by simp [mul_comm]⟩
    · rintro ⟨k, hk⟩
      refine ⟨fun _ => k, funext fun j => ?_⟩
      rw [Subsingleton.elim j default, hk]
      simp [mul_comm]

/-- The example of the statement: `Hom(ℤ/m, A)` corresponds to the `a ∈ A` with `m a = 0`. -/
theorem cyclic (m : ℕ) (A : Type w) [AddCommGroup A] :
    ∃ e : (ZMod m →+ A) ≃+ (nsmulAddMonoidHom (α := A) m).ker, ∀ u, (e u : A) = u 1 := by
  let ev : (ZMod m →+ A) →+ (nsmulAddMonoidHom (α := A) m).ker :=
    { toFun := fun u => ⟨u 1, by
        have := (values (cyclic_presents m) A u.toIntLinearMap).2 ()
        simpa [values] using this⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨AddEquiv.ofBijective ev ⟨fun u u' h => ?_, fun a => ?_⟩, fun _ => rfl⟩
  · have := unique (cyclic_presents m) u.toIntLinearMap u'.toIntLinearMap
      fun _ => congrArg Subtype.val h
    exact AddMonoidHom.ext fun y => DFunLike.congr_fun this y
  · have ha : m • (a : A) = 0 := a.2
    obtain ⟨u, hu⟩ := (exists_iff (cyclic_presents m) (fun _ => (a : A))).mpr
      fun _ => by simpa using ha
    exact ⟨u.toAddMonoidHom, Subtype.ext (hu 0)⟩

/-- Certifies `mod.lost.solutions.proof`: parts (a), (b), (c) and the example of
`mod.lost.solutions`. -/
theorem solutions :
    (∀ {R : Type u} [Ring R] {n : ℕ} {I : Type*} {M : Type v} [AddCommGroup M] [Module R M]
      (x : Fin n → M) (r : I → Fin n → R), Presents x r →
      -- (a) for every module `A` a bijection that carries sums to sums
      ∃ ev : ∀ (A : Type w) [AddCommGroup A] [Module R A], (M →ₗ[R] A) →+ S r A,
        (∀ (A : Type w) [AddCommGroup A] [Module R A],
          Bijective (ev A) ∧ ∀ u j, (ev A u : Fin n → A) j = u (x j)) ∧
        -- (b)
        (∀ (A B : Type w) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
          (f : A →ₗ[R] B),
          (∀ (u : M →ₗ[R] A) (a : S r A), ev A u = a →
            ∀ j, (ev B (f ∘ₗ u) : Fin n → B) j = f (a.1 j)) ∧
          ∀ a ∈ S r A, (fun j => f (a j)) ∈ S r B) ∧
        -- (c)
        (∀ (A B C : Type w) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
          [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
          Injective f → Exact f g →
          (∀ a : Fin n → A, (fun j => f (a j)) ∈ S r B → a ∈ S r A) ∧
          ∀ b ∈ S r B, (∀ j, g (b j) = 0) →
            ∃! a : Fin n → A, a ∈ S r A ∧ ∀ j, f (a j) = b j)) ∧
    -- the example
    (∀ (m : ℕ) (A : Type w) [AddCommGroup A],
      ∃ e : (ZMod m →+ A) ≃+ (nsmulAddMonoidHom (α := A) m).ker, ∀ u, (e u : A) = u 1) := by
  refine ⟨fun x r h => ⟨fun A _ _ => values h A, fun A _ _ => ⟨values_bijective h A, fun _ _ => rfl⟩,
    fun A B _ _ _ _ f => ⟨?_, along h f⟩,
    fun A B C _ _ _ _ _ _ f g hf hfg => ⟨back f hf, comes f g hf hfg⟩⟩, fun m A _ => cyclic m A⟩
  rintro u _ rfl j
  rfl

end

end Arche.Lessons.Next.N9Lost.Solutions
