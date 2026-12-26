import Arche.Lessons.ExactSequences.Extensions
import Arche.Lessons.ExactSequences.Hom
import Arche.Lessons.ExactSequences.Snake

/-!
# The sequence of `Hom` goes on with extensions

Certificate for `mod.glue.six.proof`. As in `mod.exact.extensions`, for an exact sequence
`0 → K → P → M → 0` with `P` projective, `Ext(M,X)` is `Hom(K,X)` modulo the restrictions of the
maps from `P`, and the class of an extension of `M` by `X` is that of a map `u : K → X` which is the
restriction of a lift of `P → M` to the middle module (`represents`).
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Extensions.Six

open Function
open Arche.Lessons.ExactSequences
open Arche.Lessons.ExactSequences.Extensions (restrictions represents)

variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {B : Type*} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {K : Type*} [AddCommGroup K] [Module R K]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- `v ↦ g v`, a homomorphism `Hom(M,B) → Hom(M,C)` of abelian groups. -/
def after (M : Type*) [AddCommGroup M] [Module R M] (g : B →ₗ[R] C) :
    (M →ₗ[R] B) →ₗ[ℤ] (M →ₗ[R] C) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun v => g.comp v, map_zero' := g.comp_zero, map_add' := fun v w => LinearMap.comp_add v w g }

/-- `v ↦ v k`, a homomorphism `Hom(P,X) → Hom(K,X)` of abelian groups. -/
def before (k : K →ₗ[R] P) (X : Type*) [AddCommGroup X] [Module R X] :
    (P →ₗ[R] X) →ₗ[ℤ] (K →ₗ[R] X) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun v => v.comp k, map_zero' := k.zero_comp, map_add' := fun v w => LinearMap.add_comp k w v }

/-- `Ext(M,X) = Hom(K,X) / {v|_K : v ∈ Hom(P,X)}`. -/
abbrev Ext (k : K →ₗ[R] P) (X : Type*) [AddCommGroup X] [Module R X] :=
  (K →ₗ[R] X) ⧸ restrictions k X

/-- The class of `u : K → X` in `Ext(M,X)`. -/
abbrev cls (k : K →ₗ[R] P) {X : Type*} [AddCommGroup X] [Module R X] (u : K →ₗ[R] X) : Ext k X :=
  (restrictions k X).mkQ u

theorem range_before (k : K →ₗ[R] P) : (before k A).range = restrictions k A := rfl

/-- The map `Ext(M,B) → Ext(M,C)` given by `g`: the class of `u` goes to the class of `g u`. -/
def extMap (k : K →ₗ[R] P) (g : B →ₗ[R] C) : Ext k B →ₗ[ℤ] Ext k C :=
  (restrictions k B).mapQ (restrictions k C) (after K g) (by
    rintro _ ⟨v, rfl⟩
    exact ⟨g.comp v, rfl⟩)

theorem extMap_cls (k : K →ₗ[R] P) (g : B →ₗ[R] C) (u : K →ₗ[R] B) :
    extMap k g (cls k u) = cls k (g.comp u) := rfl

/-! ### The extension `Bf` of the pairs -/

/-- `Bf = {(b,x) ∈ B ⊕ M : g b = f x}`. -/
abbrev pairs (g : B →ₗ[R] C) (f : M →ₗ[R] C) : Submodule R (B × M) :=
  LinearMap.eqLocus (g ∘ₗ LinearMap.fst R B M) (f ∘ₗ LinearMap.snd R B M)

theorem mem_pairs (g : B →ₗ[R] C) (f : M →ₗ[R] C) (z : B × M) :
    z ∈ pairs g f ↔ g z.1 = f z.2 := Iff.rfl

/-- The inclusion `a ↦ (a,0)` of `A` in `Bf`. -/
def inl (i : A →ₗ[R] B) (g : B →ₗ[R] C) (ex : Exact i g) (f : M →ₗ[R] C) : A →ₗ[R] pairs g f :=
  (i.prod 0).codRestrict _ fun a => by
    change g (i a) = f 0
    rw [ex.apply_apply_eq_zero, map_zero]

/-- The projection `(b,x) ↦ x` of `Bf` to `M`. -/
def snd (g : B →ₗ[R] C) (f : M →ₗ[R] C) : pairs g f →ₗ[R] M :=
  LinearMap.snd R B M ∘ₗ (pairs g f).subtype

/-- `Bf` is an extension of `M` by `A`. -/
theorem pairs_extension (i : A →ₗ[R] B) (g : B →ₗ[R] C) (hi : Injective i) (ex : Exact i g)
    (sg : Surjective g) (f : M →ₗ[R] C) :
    Injective (inl i g ex f) ∧ Exact (inl i g ex f) (snd g f) ∧ Surjective (snd g f) := by
  refine ⟨fun a b h => hi (congrArg (fun z => z.val.1) h), fun z => ⟨fun h => ?_, ?_⟩, fun x => ?_⟩
  · obtain ⟨⟨b, x⟩, hz⟩ := z
    obtain rfl : x = 0 := h
    obtain ⟨a, rfl⟩ := (ex b).mp (((mem_pairs g f _).mp hz).trans (map_zero f))
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    rfl
  · obtain ⟨b, hb⟩ := sg (f x)
    exact ⟨⟨(b, x), hb⟩, rfl⟩

/-! ### Step 1: two rows, and the snake -/

variable (k : K →ₗ[R] P) (π : P →ₗ[R] M) (i : A →ₗ[R] B) (g : B →ₗ[R] C)

/-- The row of the maps from any module is exact by `mod.exact.hom`. -/
theorem row (N : Type*) [AddCommGroup N] [Module R N] (hi : Injective i) (ex : Exact i g) :
    Injective (after N i) ∧ Exact (after N i) (after N g) :=
  (Hom.homExact (M := N) i g ex).1 hi

/-- The row of the maps from a projective module ends in a surjection. -/
theorem row_surjective (N : Type*) [AddCommGroup N] [Module R N] [Module.Projective R N]
    (sg : Surjective g) : Surjective (after N g) :=
  fun v => Module.projective_lifting_property g v sg

/-- The maps from `M` are the kernel of the restriction from `P` to `K`. -/
theorem kernel (ep : Exact k π) (sp : Surjective π) (X : Type*) [AddCommGroup X] [Module R X] :
    Injective (before π X) ∧ Exact (before π X) (before k X) :=
  (Hom.homExact (M := X) k π ep).2 sp

/-- The snake for the two rows. The connecting map has the rule: if `w : P → B` lifts `f π` and
`u : K → A` is the restriction of `w`, then `δ f` is the class of `u`. -/
theorem snake [Module.Projective R P] (ep : Exact k π) (sp : Surjective π)
    (hi : Injective i) (ex : Exact i g) (sg : Surjective g) :
    ∃ δ : (M →ₗ[R] C) →ₗ[ℤ] Ext k A,
      (∀ (f : M →ₗ[R] C) (w : P →ₗ[R] B) (u : K →ₗ[R] A),
        g.comp w = f.comp π → i.comp u = w.comp k → δ f = cls k u) ∧
      Exact (after M i) (after M g) ∧ Exact (after M g) δ ∧ Exact δ (extMap k i) ∧
      Exact (extMap k i) (extMap k g) ∧
      (Injective (after P i) → Injective (after M i)) ∧
      (Surjective (after K g) → Surjective (extMap k g)) :=
  Snake.snake (after P i) (after P g) (after K i) (after K g)
    (before k A) (before k B) (before k C)
    (row i g P hi ex).2 (row_surjective g P sg) (row i g K hi ex).1 (row i g K hi ex).2
    (fun _ => rfl) (fun _ => rfl)
    (before π A) (before π B) (before π C)
    (kernel k π ep sp A).1 (kernel k π ep sp B).1 (kernel k π ep sp C).1
    (kernel k π ep sp A).2 (kernel k π ep sp B).2 (kernel k π ep sp C).2
    (restrictions k A).mkQ (restrictions k B).mkQ (restrictions k C).mkQ
    (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range (before k A)) (LinearMap.exact_map_mkQ_range (before k B))
    (LinearMap.exact_map_mkQ_range (before k C))
    (after M i) (after M g) (extMap k i) (extMap k g)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-! ### Step 2: the value of the connecting map -/

/-- If `w` lifts `f π` and `u` is its restriction, then `x ↦ (w x, π x)` lifts `π` to `Bf`, and it is
`x ↦ (w x, 0)` on `K`. So `u` gives the class of `Bf`. -/
theorem pairs_represents (ep : Exact k π) (ex : Exact i g) (f : M →ₗ[R] C) (w : P →ₗ[R] B)
    (u : K →ₗ[R] A) (hw : g.comp w = f.comp π) (hu : i.comp u = w.comp k) :
    represents k π (inl i g ex f) (snd g f) u := by
  refine ⟨(w.prod π).codRestrict _ fun x => DFunLike.congr_fun hw x, fun _ => rfl, fun z => ?_⟩
  refine Subtype.ext (Prod.ext (DFunLike.congr_fun hu z).symm ?_)
  exact ep.apply_apply_eq_zero z

/-- `mod.glue.six.proof`. Let `0 → A → B → C → 0` (maps `i`, `g`) and `0 → K → P → M → 0` (maps `k`,
`π`) be exact with `P` projective. For every `f : M → C` the pairs `Bf` form an extension of `M` by
`A`.
(a) There is a homomorphism `δ : Hom(M,C) → Ext(M,A)` whose value at `f` is the class of `Bf`, and
`0 → Hom(M,A) → Hom(M,B) → Hom(M,C) → Ext(M,A) → Ext(M,B) → Ext(M,C)` is exact.
(b) If `K` is projective, the last map is surjective. -/
theorem six [Module.Projective R P] (ik : Injective k) (ep : Exact k π) (sp : Surjective π)
    (hi : Injective i) (ex : Exact i g) (sg : Surjective g) :
    (∀ f : M →ₗ[R] C, Injective (inl i g ex f) ∧ Exact (inl i g ex f) (snd g f) ∧
      Surjective (snd g f)) ∧
    (∃ δ : (M →ₗ[R] C) →ₗ[ℤ] Ext k A,
      (∀ f, ∃ u, represents k π (inl i g ex f) (snd g f) u) ∧
      (∀ f u, represents k π (inl i g ex f) (snd g f) u → δ f = cls k u) ∧
      Injective (after M i) ∧ Exact (after M i) (after M g) ∧ Exact (after M g) δ ∧
      Exact δ (extMap k i) ∧ Exact (extMap k i) (extMap k g)) ∧
    (Module.Projective R K → Surjective (extMap k g)) := by
  have ext := pairs_extension (M := M) i g hi ex sg
  -- Step 1.
  obtain ⟨δ, rule, e₁, e₂, e₃, e₄, inj, sur⟩ := snake k π i g ep sp hi ex sg
  refine ⟨ext, ⟨δ, ?_, ?_, inj (row i g P hi ex).1, e₁, e₂, e₃, e₄⟩, ?_⟩
  · exact fun f => Extensions.lift k π ep _ _ (ext f).1 (ext f).2.1 (ext f).2.2
  · -- Step 2. Lift `f π` to `w`; then `w` sends `K` into `A`.
    intro f u hu
    obtain ⟨w, hw⟩ := row_surjective g P sg (f.comp π)
    have hw : g.comp w = f.comp π := hw
    obtain ⟨v, hv⟩ := ((row i g K hi ex).2 (w.comp k)).mp (LinearMap.ext fun z => by
      change g (w (k z)) = 0
      rw [show g (w (k z)) = f (π (k z)) from DFunLike.congr_fun hw (k z),
        ep.apply_apply_eq_zero, map_zero])
    rw [rule f w v hw hv]
    -- Both `v` and `u` give the class of `Bf`.
    exact (Extensions.classify k π ik ep sp _ _ _ _ (ext f).1 (ext f).2.1 (ext f).1 (ext f).2.1
      (pairs_represents k π i g ep ex f w v hw hv) hu).mp
        ⟨LinearEquiv.refl R _, fun _ => rfl, fun _ => rfl⟩
  · -- Step 3. Every map `K → C` can be lifted to `B`.
    intro _
    exact sur (row_surjective g K sg)

end Arche.Lessons.Next.N9Extensions.Six
