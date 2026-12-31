import Mathlib

namespace Trial

open Subgroup

/-- A Sylow `p`-subgroup is self-normalising: `N_G(N_G(P)) = N_G(P)`. -/
lemma sylow_normalizer_self {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) :
    normalizer (normalizer (P : Set G)) = normalizer (P : Set G) :=
  Sylow.normalizer_normalizer P

/-- If `N_G(P)` is normal in `G`, then it equals `G`. -/
lemma sylow_normalizer_eq_top_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (hM : (normalizer (P : Set G)).Normal) :
    normalizer (P : Set G) = ⊤ := by
  have hself := sylow_normalizer_self P
  have hNG : normalizer (normalizer (P : Set G)) = ⊤ :=
    (normalizer_eq_top_iff).2 hM
  exact hself.symm.trans hNG

/-- If `N_G(P)` is normal then every element of `G` normalises `P`, so `P` is normal. -/
lemma sylow_normal_of_normalizer_normal {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (hM : (normalizer (P : Set G)).Normal) :
    (P : Subgroup G).Normal := by
  have htop := sylow_normalizer_eq_top_of_normal P hM
  exact (normalizer_eq_top_iff).1 htop

/-- Conversely, if `P` is normal then `N_G(P) = G`, which is normal. -/
lemma sylow_normalizer_normal_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (hP : (P : Subgroup G).Normal) :
    (normalizer (P : Set G)).Normal := by
  have htop : normalizer (P : Set G) = ⊤ := (normalizer_eq_top_iff).2 hP
  rw [htop]
  infer_instance

/-- True: if `P` is a Sylow `p`-subgroup of the finite group `G` and `N_G(P)` is
normal in `G`, then `P` is normal in `G`. Also the self-normalising property of
`N_G(P)`, and the converse that `P` normal implies `N_G(P)` normal. -/
theorem main :
    (∀ {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G),
      normalizer (normalizer (P : Set G)) = normalizer (P : Set G)) ∧
    (∀ {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G),
      (normalizer (P : Set G)).Normal → normalizer (P : Set G) = ⊤) ∧
    (∀ {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G),
      (normalizer (P : Set G)).Normal → (P : Subgroup G).Normal) ∧
    (∀ {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G),
      (P : Subgroup G).Normal → (normalizer (P : Set G)).Normal) ∧
    (∀ {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G),
      (normalizer (P : Set G)).Normal ↔ (P : Subgroup G).Normal) := by
  refine ⟨?self, ?eqtop, ?fwd, ?bwd, ?iff⟩
  · intro G _ _ p _ P; exact sylow_normalizer_self P
  · intro G _ _ p _ P h; exact sylow_normalizer_eq_top_of_normal P h
  · intro G _ _ p _ P h; exact sylow_normal_of_normalizer_normal P h
  · intro G _ _ p _ P h; exact sylow_normalizer_normal_of_normal P h
  · intro G _ _ p _ P
    exact ⟨sylow_normal_of_normalizer_normal P, sylow_normalizer_normal_of_normal P⟩

end Trial
