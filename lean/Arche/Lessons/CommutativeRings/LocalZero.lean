import Mathlib

namespace Arche.Lessons.CommutativeRings.LocalZero

open LocalizedModule
variable {R : Type*} [CommRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- ring.comm.local-zero.proof (a), for an element. -/
theorem element (R : Type*) [CommRing R] [Module R M] (x : M) :
    x = 0 ↔ ∀ (P : Ideal R) [P.IsMaximal], mk x (1 : P.primeCompl) = 0 := by
  refine ⟨by intro h P _; rw [h, zero_mk], fun h => ?_⟩
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M x)
  have full : I = ⊤ := by
    by_contra hn
    obtain ⟨P, hp, le⟩ := Ideal.exists_le_maximal I hn
    obtain ⟨u, hu, e⟩ := mem_ker_mkLinearMap_iff.mp
      (show x ∈ LinearMap.ker (mkLinearMap P.primeCompl M) from h P)
    exact hu (le (show u ∈ I from e))
  have one : (1 : R) ∈ I := full.symm ▸ (Submodule.mem_top)
  change (1 : R) • x = 0 at one
  simpa using one

/-- ring.comm.local-zero.proof (a), for the module. -/
theorem vanishes (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Subsingleton M ↔ ∀ (P : Ideal R) [P.IsMaximal],
      Subsingleton (LocalizedModule P.primeCompl M) := by
  refine ⟨fun _ _ _ => inferInstance, fun h => ?_⟩
  have zero (x : M) := (element R x).mpr fun P _ => (h P).elim _ _
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

/-- ring.comm.local-zero.proof (b). -/
theorem maps (f : M →ₗ[R] N) :
    (Function.Injective f ↔ ∀ (P : Ideal R) [P.IsMaximal],
      Function.Injective (LocalizedModule.map P.primeCompl f)) ∧
    (Function.Surjective f ↔ ∀ (P : Ideal R) [P.IsMaximal],
      Function.Surjective (LocalizedModule.map P.primeCompl f)) := by
  constructor
  · refine ⟨fun h P _ => LocalizedModule.map_injective _ _ h, fun h => ?_⟩
    rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot, vanishes R]
    intro P _
    let S := P.primeCompl
    have ex : Function.Exact (LocalizedModule.map S f.ker.subtype) (LocalizedModule.map S f) :=
      LocalizedModule.map_exact S _ _ f.exact_subtype_ker_map
    have inj := LocalizedModule.map_injective S _ f.ker.subtype_injective
    have hz := (LinearMap.injective_iff_eq_zero_of_exact ex).mp (h P)
    exact ⟨fun x y => inj (by rw [hz]; rfl)⟩
  · refine ⟨fun h P _ => LocalizedModule.map_surjective _ _ h, fun h => ?_⟩
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff, vanishes R]
    exact fun P _ => (LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker
      P.primeCompl f).mp (h P)

private lemma inclusion (U V : Submodule R M)
    (h : ∀ (P : Ideal R) [P.IsMaximal], (LocalizedModule.map P.primeCompl U.subtype).range =
      (LocalizedModule.map P.primeCompl V.subtype).range) : V ≤ U := by
  -- Realize (U + V)/U as its image in M/U.
  let Q := (U ⊔ V).map U.mkQ
  have small : Subsingleton Q := by
    apply (vanishes R Q).mpr
    intro P _
    let S := P.primeCompl
    apply LocalizedModule.subsingleton_iff.mpr
    rintro ⟨z, x, hx, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    have mem : mk v (1 : S) ∈ (LocalizedModule.map S U.subtype).range := by
      rw [h P]
      exact ⟨mk (⟨v, hv⟩ : V) 1, by rw [map_mk]; rfl⟩
    have ex : Function.Exact (LocalizedModule.map S U.subtype) (LocalizedModule.map S U.mkQ) :=
      LocalizedModule.map_exact S _ _ (LinearMap.exact_subtype_mkQ U)
    have zero := (ex _).mpr mem
    rw [map_mk] at zero
    obtain ⟨r, hr, kill⟩ := mem_ker_mkLinearMap_iff.mp
      (show U.mkQ v ∈ LinearMap.ker (mkLinearMap S _) from zero)
    refine ⟨r, hr, Subtype.ext ?_⟩
    change r • U.mkQ (u + v) = 0
    rw [map_add, show U.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hu,
      zero_add, kill]
  intro v hv
  have q : U.mkQ v ∈ Q := ⟨v, (show V ≤ U ⊔ V from le_sup_right) hv, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero U).mp
    (congrArg Subtype.val (small.elim (⟨_, q⟩ : Q) 0))

/-- ring.comm.local-zero.proof (c). -/
theorem equal (U V : Submodule R M) :
    U = V ↔ ∀ (P : Ideal R) [P.IsMaximal], (LocalizedModule.map P.primeCompl U.subtype).range =
      (LocalizedModule.map P.primeCompl V.subtype).range := by
  refine ⟨by rintro rfl P _; rfl, fun h => ?_⟩
  exact le_antisymm (inclusion V U fun P _ => (h P).symm) (inclusion U V h)

/-- ring.comm.local-zero.proof, detection at all maximal ideals. -/
theorem detection (f : M →ₗ[R] N) :
    (∀ x : M, x = 0 ↔ ∀ (P : Ideal R) [P.IsMaximal], mk x (1 : P.primeCompl) = 0) ∧
    (Subsingleton M ↔ ∀ (P : Ideal R) [P.IsMaximal],
      Subsingleton (LocalizedModule P.primeCompl M)) ∧
    (Function.Injective f ↔ ∀ (P : Ideal R) [P.IsMaximal],
      Function.Injective (LocalizedModule.map P.primeCompl f)) ∧
    (Function.Surjective f ↔ ∀ (P : Ideal R) [P.IsMaximal],
      Function.Surjective (LocalizedModule.map P.primeCompl f)) ∧
    ∀ U V : Submodule R M, U = V ↔ ∀ (P : Ideal R) [P.IsMaximal],
      (LocalizedModule.map P.primeCompl U.subtype).range =
      (LocalizedModule.map P.primeCompl V.subtype).range :=
  ⟨element R, vanishes R M, (maps f).1, (maps f).2, equal⟩

end Arche.Lessons.CommutativeRings.LocalZero
