import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

/-!
Certificate for `cat.partners.free-without-words.proof`. The group is the one of the prose: a
subgroup of the product of all groups of natural numbers with two generators.
Mathlib's free groups and presentations are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Partners.Free

open Subgroup

universe u v

/-- A triple `(M, a, b)`: a group whose elements are natural numbers, with two generators. -/
structure Triple : Type where
  M : Set ℕ
  [group : Group M]
  a : M
  b : M
  gen : Subgroup.closure {a, b} = ⊤

attribute [instance] Triple.group

/-- Step 1. `S 0 = {e, g, h}`, and `S (n + 1)` is the set of all `u v⁻¹` with `u`, `v` in `S n`. -/
def S {N : Type u} [Group N] (g h : N) : ℕ → Set N
  | 0 => {1, g, h}
  | n + 1 => Set.image2 (fun u v => u * v⁻¹) (S g h n) (S g h n)

/-- Step 1. Each `S n` is finite. -/
theorem S_finite {N : Type u} [Group N] (g h : N) : ∀ n, (S g h n).Finite
  | 0 => ((Set.finite_singleton h).insert g).insert 1
  | n + 1 => (S_finite g h n).image2 _ (S_finite g h n)

theorem one_mem_S {N : Type u} [Group N] (g h : N) : ∀ n, (1 : N) ∈ S g h n
  | 0 => Or.inl rfl
  | n + 1 => ⟨1, one_mem_S g h n, 1, one_mem_S g h n, by simp⟩

/-- Step 1. `S n ⊆ S (n + 1)`, because `e ∈ S n`. -/
theorem S_mono {N : Type u} [Group N] (g h : N) : Monotone (S g h) :=
  monotone_nat_of_le_succ fun n u hu => ⟨u, hu, 1, one_mem_S g h n, by simp⟩

/-- Step 1. The union of all `S n` is a subgroup. -/
def union {N : Type u} [Group N] (g h : N) : Subgroup N :=
  Subgroup.ofDiv (⋃ n, S g h n) ⟨1, Set.mem_iUnion.mpr ⟨0, one_mem_S g h 0⟩⟩ fun u hu v hv => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hu
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨max m n + 1, u, S_mono g h (le_max_left m n) hm, v,
      S_mono g h (le_max_right m n) hn, rfl⟩

/-- Step 1. The union contains `g` and `h`, so it is `N`, and `N` is countable. -/
theorem countable_of_gen {N : Type u} [Group N] {g h : N} (gen : Subgroup.closure {g, h} = ⊤) :
    Countable N := by
  have all : union g h = ⊤ := by
    rw [eq_top_iff, ← gen, closure_le]
    rintro z (rfl | rfl)
    · exact Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
    · exact Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
  have cover : (⋃ n, S g h n) = Set.univ := congrArg (fun U : Subgroup N => (U : Set N)) all
  rw [← Set.countable_univ_iff, ← cover]
  exact Set.countable_iUnion fun n => (S_finite g h n).countable

/-- Step 1. Each pair that generates a group is, up to isomorphism, one of the triples. -/
theorem copy {N : Type u} [Group N] {g h : N} (gen : Subgroup.closure {g, h} = ⊤) :
    ∃ (i : Triple) (e : N ≃* i.M), e g = i.a ∧ e h = i.b := by
  have countable : Countable N := countable_of_gen gen
  obtain ⟨j, inj⟩ := exists_injective_nat N
  -- Carry the operation over to the image.
  let t : N ≃ Set.range j := Equiv.ofInjective j inj
  let _ : Group (Set.range j) := t.symm.group
  let e : N ≃* Set.range j := (t.symm.mulEquiv).symm
  refine ⟨⟨Set.range j, e g, e h, ?_⟩, e, rfl, rfl⟩
  have := e.toMonoidHom.map_closure {g, h}
  rw [gen, map_top_of_surjective _ e.surjective, Set.image_pair] at this
  exact this.symm

/-- The two generators, as elements of the subgroup that they generate. -/
def left {G : Type u} [Group G] (g h : G) : Subgroup.closure {g, h} := ⟨g, subset_closure (Or.inl rfl)⟩

def right {G : Type u} [Group G] (g h : G) : Subgroup.closure {g, h} := ⟨h, subset_closure (Or.inr rfl)⟩

theorem generate {G : Type u} [Group G] (g h : G) : Subgroup.closure {left g h, right g h} = ⊤ := by
  have same : ({left g h, right g h} : Set (Subgroup.closure {g, h})) = (↑) ⁻¹' ({g, h} : Set G) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff]
    rfl
  rw [same]
  exact closure_closure_coe_preimage

/-- Step 3. Two homomorphisms that agree on `x` and `y` agree on the subgroup that they generate. -/
theorem onlyOne {G : Type u} {H : Type v} [Group G] [Group H] {x y : G} (gen : Subgroup.closure {x, y} = ⊤)
    (f f' : G →* H) (hx : f x = f' x) (hy : f y = f' y) : f = f' := by
  refine MonoidHom.eq_of_eqOn_dense gen ?_
  rintro z (rfl | rfl)
  · exact hx
  · exact hy

/-- The product of all groups `M_i`. -/
abbrev P : Type := ∀ i : Triple, i.M

def x : P := fun i => i.a

def y : P := fun i => i.b

/-- The subgroup that `x` and `y` generate. -/
abbrev F : Subgroup P := Subgroup.closure {x, y}

/-- `cat.partners.free-without-words.proof`. For every group `H`, in any universe, and all `g`, `h` in
`H` there is exactly one homomorphism `f : F → H` with `f(x) = g` and `f(y) = h`. -/
theorem freeWithoutWords (H : Type u) [Group H] (g h : H) :
    ∃! f : F →* H, f (left x y) = g ∧ f (right x y) = h := by
  -- Step 2. The triple of the subgroup `N` that `g` and `h` generate.
  obtain ⟨i, e, hg, hh⟩ := copy (generate g h)
  let f : F →* H :=
    ((Subgroup.closure {g, h}).subtype.comp e.symm.toMonoidHom).comp ((Pi.evalMonoidHom _ i).comp F.subtype)
  have fx : f (left x y) = g := by
    change ((e.symm i.a : Subgroup.closure {g, h}) : H) = g
    rw [← hg, e.symm_apply_apply]
    rfl
  have fy : f (right x y) = h := by
    change ((e.symm i.b : Subgroup.closure {g, h}) : H) = h
    rw [← hh, e.symm_apply_apply]
    rfl
  refine ⟨f, ⟨fx, fy⟩, fun f' hf' => ?_⟩
  exact onlyOne (generate x y) f' f (hf'.1.trans fx.symm) (hf'.2.trans fy.symm)

end Arche.Lessons.Next.N6Partners.Free
