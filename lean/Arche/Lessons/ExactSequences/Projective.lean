import Mathlib

namespace Arche.Lessons.ExactSequences.Projective

open Function
universe u
variable (R P : Type u) [Ring R] [AddCommGroup P] [Module R P]

def Lifts := ∀ {B C : Type u} [AddCommGroup B] [AddCommGroup C] [Module R B] [Module R C]
  (g : B →ₗ[R] C), Surjective g → ∀ v : P →ₗ[R] C, ∃ t : P →ₗ[R] B, g.comp t = v

def Preserves := ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C),
  Injective f → Exact f g → Surjective g →
    Injective (fun t : P →ₗ[R] A => f.comp t) ∧
    Exact (fun t : P →ₗ[R] A => f.comp t) (fun u => g.comp u) ∧
    Surjective (fun t : P →ₗ[R] B => g.comp t)

def Splits := ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
  (f : A →ₗ[R] B) (g : B →ₗ[R] P), Injective f → Exact f g → Surjective g →
    ∃ s : P →ₗ[R] B, g.comp s = LinearMap.id

def Summand := ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q), Module.Free R (P × Q)

private theorem freeSplit {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] [Module.Free R B] (f : A →ₗ[R] B) (g : B →ₗ[R] P)
    (i : Injective f) (e : Exact f g) (s : P →ₗ[R] B) (hs : g.comp s = LinearMap.id) :
    Module.Free R (P × A) := by
  let d := (e.splitSurjectiveEquiv i ⟨s,hs⟩).val
  exact Module.Free.of_equiv (d.trans (LinearEquiv.prodComm R _ _))

/-- mod.exact.projective.proof. Hom exactness and the cycle of implications. -/
theorem certificate : (Lifts R P ↔ Preserves R P) ∧ (Lifts R P → Splits R P) ∧
    (Splits R P → Summand R P) ∧ (Summand R P → Lifts R P) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro lift A B C _ _ _ _ _ _ f g i e s
    refine ⟨fun _ _ h => LinearMap.ext fun x => i (DFunLike.congr_fun h x), ?_, lift g s⟩
    intro v
    constructor
    · intro hv
      have pre (x : P) : ∃ a, f a = v x := (e _).mp (DFunLike.congr_fun hv x)
      choose u hu using pre
      let t : P →ₗ[R] A := {
        toFun := u
        map_add' := by intros; apply i; simp [hu]
        map_smul' := by intros; apply i; simp [hu] }
      exact ⟨t, LinearMap.ext hu⟩
    · rintro ⟨u,rfl⟩
      exact LinearMap.ext fun x => e.apply_apply_eq_zero (u x)
  · intro hom B C _ _ _ _ g s
    exact (hom g.ker.subtype g g.ker.subtype_injective
      (LinearMap.exact_subtype_ker_map g) s).2.2
  · intro lift A B _ _ _ _ f g _ _ s
    exact lift g s LinearMap.id
  · intro split
    let π := Finsupp.linearCombination R (id : P → P)
    have onto : Surjective π := Finsupp.linearCombination_surjective _ surjective_id
    have e := LinearMap.exact_subtype_ker_map π
    obtain ⟨s,hs⟩ := @split ↥π.ker (P →₀ R) _ _ _ _ π.ker.subtype π π.ker.subtype_injective e onto
    exact ⟨π.ker, inferInstance, inferInstance,
      @freeSplit R P _ _ _ ↥π.ker (P →₀ R) _ _ _ _ _ π.ker.subtype π
        π.ker.subtype_injective e s hs⟩
  · rintro ⟨Q,add,modQ,free⟩ B C _ _ _ _ g s v
    let w := v.comp (LinearMap.fst R P Q)
    let b := Module.Free.chooseBasis R (P × Q)
    choose m hm using fun i => s (w (b i))
    have lifts : g.comp (b.constr ℤ m) = w := by
      apply b.ext
      intro i
      simp [hm]
    exact ⟨(b.constr ℤ m).comp (LinearMap.inl R P Q),
      LinearMap.ext fun x => DFunLike.congr_fun lifts (x,0)⟩
end Arche.Lessons.ExactSequences.Projective
