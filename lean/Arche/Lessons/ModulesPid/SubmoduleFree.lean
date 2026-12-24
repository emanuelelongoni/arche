import Mathlib

open Module Submodule Set
namespace Arche.Lessons.ModulesPid.SubmoduleFree
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

open Submodule.IsPrincipal

omit [IsPrincipalIdealRing R] in
private theorem split (p : M →ₗ[R] R) (y : M) (hy : p y ≠ 0)
    (div : ∀ x, p y ∣ p x) : Nonempty ((LinearMap.ker p × R) ≃ₗ[R] M) := by
  let f : (LinearMap.ker p × R) →ₗ[R] M :=
    { toFun := fun z => z.1.val + z.2 • y
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add, mul_smul] }
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨x, r⟩ h
    change x.val + r • y = 0 at h
    have hr := congrArg p h
    have hx : p x.val = 0 := x.property
    simp [hx, hy] at hr
    subst r
    simp at h
    exact Prod.ext h rfl
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨r, hr⟩ := div x
    have hk : x - r • y ∈ LinearMap.ker p := by
      simp [hr, mul_comm]
    exact ⟨(⟨_, hk⟩, r), sub_add_cancel _ _⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj, sur⟩⟩

universe u

private theorem inductionBasis {S : Type u} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S]
    (n : ℕ) (X : Type u) [AddCommGroup X] [Module S X]
    (e : X →ₗ[S] (Fin n → S)) (he : Function.Injective e) :
    ∃ k ≤ n, Nonempty (Basis (Fin k) S X) := by
  induction n generalizing X with
  | zero =>
    let : Subsingleton X := ⟨fun x y => he (funext fun i => Fin.elim0 i)⟩
    exact ⟨0, le_rfl, ⟨Basis.empty _⟩⟩
  | succ n ih =>
    let p : X →ₗ[S] S := (LinearMap.proj (Fin.last n)).comp e
    let drop : X →ₗ[S] (Fin n → S) :=
      LinearMap.pi fun i => (LinearMap.proj i.castSucc).comp e
    have separate (x y : X) (h : drop x = drop y) (l : p x = p y) : x = y := by
      apply he
      funext i
      exact Fin.lastCases (motive := fun j => e x j = e y j) l (fun j => congrFun h j) i
    let K := LinearMap.ker p
    have inj : Function.Injective (drop.comp K.subtype) := by
      intro x y h
      exact Subtype.ext (separate _ _ h ((show p x.val = 0 from x.property).trans
        (show p y.val = 0 from y.property).symm))
    obtain ⟨k, hk, ⟨b⟩⟩ := ih K _ inj
    let I : Ideal S := LinearMap.range p
    obtain ⟨y, hy⟩ := (show generator I ∈ LinearMap.range p from generator_mem I)
    have div (x : X) : p y ∣ p x := by
      rw [hy, ← mem_iff_generator_dvd]
      exact ⟨x, rfl⟩
    by_cases h : p y = 0
    · have hp (x : X) : p x = 0 := zero_dvd_iff.mp (h ▸ div x : (0 : S) ∣ p x)
      have sur : Function.Surjective K.subtype := fun x => ⟨⟨x, hp x⟩, rfl⟩
      exact ⟨k, hk.trans n.le_succ, ⟨b.map (LinearEquiv.ofBijective K.subtype
        ⟨K.subtype_injective, sur⟩)⟩⟩
    obtain ⟨iso⟩ := split p y h div
    exact ⟨k+1, Nat.succ_le_succ hk,
      ⟨((b.prod (Basis.singleton (Fin 1) S)).reindex finSumFinEquiv).map iso⟩⟩

/-- mod.pid.submodule-free.proof. Induct on the number of ambient coordinates. -/
theorem submoduleBasis {n : ℕ} (N : Submodule R (Fin n → R)) :
    ∃ k ≤ n, Nonempty (Basis (Fin k) R N) :=
  inductionBasis n N N.subtype N.subtype_injective
end Arche.Lessons.ModulesPid.SubmoduleFree
