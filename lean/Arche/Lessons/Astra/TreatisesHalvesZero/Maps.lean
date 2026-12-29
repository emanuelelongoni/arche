import Mathlib

namespace Arche.Lessons.Astra.TreatisesHalvesZero.Maps

open Ideal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The first isomorphism, the universal property for every ideal, and
finite generation of ideals in finitely many variables. -/
theorem zero_map (f : R →+* S) (N : Ideal R) (K ι : Type*) [Field K] [Finite ι] :
    (∀ a b, f a = f b ↔ a-b ∈ RingHom.ker f) ∧
    (∃ e : (R ⧸ RingHom.ker f) ≃+* f.range,
      ∀ a, (e (Ideal.Quotient.mk _ a) : S) = f a) ∧
    ((∀ a ∈ N, f a = 0) ↔
      ∃! g : (R ⧸ N) →+* S, g.comp (Ideal.Quotient.mk N) = f) ∧
    (∀ I : Ideal (MvPolynomial ι K), I.FG) := by
  refine ⟨fun a b => by rw [RingHom.mem_ker, map_sub,sub_eq_zero],
    ⟨RingHom.quotientKerEquivRange f,fun _ => rfl⟩,?_,fun I => IsNoetherian.noetherian I⟩
  constructor
  · intro hn
    refine ⟨Ideal.Quotient.lift N f hn,rfl,?_⟩
    intro g hg
    apply RingHom.ext
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun hg x
  · rintro ⟨g,hg,_⟩ a ha
    rw [← hg,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]

end Arche.Lessons.Astra.TreatisesHalvesZero.Maps
