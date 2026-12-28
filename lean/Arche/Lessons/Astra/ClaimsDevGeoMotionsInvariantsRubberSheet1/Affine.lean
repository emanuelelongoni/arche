import Arche.Developments.ThreePoints.Claim6

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Affine

open Arche.Developments.PointsWithoutOrigin.Claim4 (OnOneLine line)
open Arche.Developments.ThreePoints.Shared (onOneLine_iff)
open Arche.Developments.ThreePoints.Claim6 (unique_map)
open Arche.Lessons.First.G1Affine.Frames (IsAffine)

variable {K α : Type*} [Field K]

private theorem extendPair {P Q : K × K} (h : P ≠ Q) : ∃ R, ¬ OnOneLine K P Q R := by
  by_cases hx : Q.1 = P.1
  · refine ⟨(P.1 + 1, P.2), ?_⟩
    rw [onOneLine_iff h]
    rintro ⟨t, ht⟩
    simpa [hx] using congrArg Prod.fst ht
  · refine ⟨(P.1, P.2 + 1), ?_⟩
    rw [onOneLine_iff h]
    rintro ⟨t, ht⟩
    have e := congrArg Prod.fst ht
    simp [sub_ne_zero.mpr hx] at e
    simpa [e] using congrArg Prod.snd ht

theorem pairs {P Q S T : K × K} (h : P ≠ Q) (k : S ≠ T) :
    ∃ f : K × K → K × K, IsAffine K f ∧ Function.Bijective f ∧ f P = S ∧ f Q = T := by
  obtain ⟨R, hr⟩ := extendPair h
  obtain ⟨U, hu⟩ := extendPair k
  obtain ⟨f, ⟨⟨hf, hb⟩, hp, hq, -⟩, -⟩ := unique_map (by simp) hr hu
  exact ⟨f, hf, hb, hp, hq⟩

/-- m1, with the function defined only on distinct pairs. -/
theorem constant (F : ∀ P Q : K × K, P ≠ Q → α)
    (inv : ∀ f : K × K → K × K, IsAffine K f → ∀ hb : Function.Bijective f,
      ∀ P Q (h : P ≠ Q), F (f P) (f Q) (hb.1.ne h) = F P Q h)
    (P Q S T : K × K) (h : P ≠ Q) (k : S ≠ T) : F P Q h = F S T k := by
  obtain ⟨f, hf, hb, rfl, rfl⟩ := pairs h k
  exact (inv f hf hb P Q h).symm

private theorem mapParam {f : K × K → K × K} (hf : IsAffine K f)
    (P Q : K × K) (t : K) :
    f (t • (Q - P) + P) = t • (f Q - f P) + f P := by
  obtain ⟨L, hL⟩ := hf
  change ∀ P v, f (v + P) = L v + f P at hL
  have e := hL P (Q - P)
  rw [sub_add_cancel] at e
  rw [hL, map_smul, e, add_sub_cancel_right]

/-- m2, for functions on collinear triples with distinct first two entries.
The second clause characterizes the preserved parameter uniquely. -/
theorem parameter (F : ∀ P Q R : K × K, P ≠ Q → R ∈ line K P Q → α)
    (inv : ∀ f : K × K → K × K, IsAffine K f → ∀ hb : Function.Bijective f,
      ∀ P Q R (h : P ≠ Q) (l : R ∈ line K P Q) (l' : f R ∈ line K (f P) (f Q)),
        F (f P) (f Q) (f R) (hb.1.ne h) l' = F P Q R h l)
    (P Q R S T U : K × K) (h : P ≠ Q) (k : S ≠ T) (t : K)
    (r : R = t • (Q - P) + P) (u : U = t • (T - S) + S) :
    F P Q R h ⟨t, r⟩ = F S T U k ⟨t, u⟩ ∧
    ∀ f : K × K → K × K, IsAffine K f → Function.Bijective f →
      ∀ s : K, f R = s • (f Q - f P) + f P ↔ s = t := by
  subst R
  constructor
  · obtain ⟨f, hf, hb, rfl, rfl⟩ := pairs h k
    have he : f (t • (Q - P) + P) = U := (mapParam hf P Q t).trans u.symm
    cases he
    exact (inv f hf hb P Q _ h ⟨t, rfl⟩ ⟨t, mapParam hf P Q t⟩).symm
  · intro f hf hb s
    rw [mapParam hf, add_left_inj]
    exact ⟨fun e => smul_left_injective K (sub_ne_zero.mpr (hb.1.ne h.symm)) e.symm,
      fun e => by rw [e]⟩

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet1.Affine
