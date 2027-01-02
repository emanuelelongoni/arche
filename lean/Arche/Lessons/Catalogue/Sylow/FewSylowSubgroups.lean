import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic

/-!
# Few Sylow subgroups give a normal subgroup

A finite group with `k > 1` Sylow `p`-subgroups acts on them by conjugation. The kernel of the
action is the intersection of their normalisers, and it is not trivial when `|G|` does not divide `k!`.
-/

namespace Arche.Lessons.Catalogue.Sylow.FewSylowSubgroups

open MulAction Subgroup

variable {G : Type*} [Group G] {p : ℕ}

/-- The homomorphism `G → S_k` given by conjugation and a numbering of the Sylow `p`-subgroups. -/
def numbered {k : ℕ} (e : Sylow p G ≃ Fin k) : G →* Equiv.Perm (Fin k) :=
  e.permCongrHom.toMonoidHom.comp (toPermHom G (Sylow p G))

theorem numbered_apply {k : ℕ} (e : Sylow p G ≃ Fin k) (g : G) (P : Sylow p G) :
    numbered e g (e P) = e (g • P) := by
  simp [numbered, Equiv.permCongrHom, Equiv.permCongr_apply]

/-- `g` lies in the kernel exactly when it normalises every Sylow `p`-subgroup. -/
theorem ker_numbered {k : ℕ} (e : Sylow p G ≃ Fin k) :
    (numbered e).ker = ⨅ P : Sylow p G, normalizer ((P : Subgroup G) : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_iInf]
  constructor
  · intro h P
    have h1 := numbered_apply e g P
    rw [h, Equiv.Perm.one_apply] at h1
    exact Sylow.smul_eq_iff_mem_normalizer.1 (e.injective h1).symm
  · intro h
    ext i
    obtain ⟨P, rfl⟩ := e.surjective i
    rw [numbered_apply, Sylow.smul_eq_iff_mem_normalizer.2 (h P), Equiv.Perm.one_apply]

/-- Atom: `grp.sylow.sylow-count-factorial.proof-conjugation-on-sylows`.
The numbering `e` of the Sylow `p`-subgroups by `k` points says that there are `k` of them. -/
theorem few_sylow_subgroups [Finite G] [Fact p.Prime] {k : ℕ} (hk : 1 < k)
    (e : Sylow p G ≃ Fin k) :
    ∃ ψ : G →* Equiv.Perm (Fin k),
      (∀ (g : G) (P Q : Sylow p G),
        ψ g (e P) = e Q ↔ (Q : Subgroup G) = (P : Subgroup G).map (MulAut.conj g).toMonoidHom) ∧
      (∀ i j, ∃ g, ψ g i = j) ∧
      ψ ≠ 1 ∧
      ψ.ker = ⨅ P : Sylow p G, normalizer ((P : Subgroup G) : Set G) ∧
      ψ.ker.Normal ∧
      ψ.ker ≠ ⊤ ∧
      (∀ P : Sylow p G, ψ.ker ≤ normalizer ((P : Subgroup G) : Set G)) ∧
      (¬ Nat.card G ∣ k.factorial → ψ.ker ≠ ⊥ ∧ ¬ IsSimpleGroup G) := by
  have htrans : ∀ i j, ∃ g, numbered e g i = j := by
    intro i j
    obtain ⟨P, rfl⟩ := e.surjective i
    obtain ⟨Q, rfl⟩ := e.surjective j
    obtain ⟨g, hg⟩ := exists_smul_eq G P Q
    exact ⟨g, by rw [numbered_apply, hg]⟩
  have hne : numbered e ≠ 1 := by
    intro h
    obtain ⟨g, hg⟩ := htrans ⟨0, by omega⟩ ⟨1, hk⟩
    rw [h] at hg
    simp at hg
  have htop : (numbered e).ker ≠ ⊤ := fun h => hne ((MonoidHom.ker_eq_top_iff).1 h)
  -- `G / K` embeds in `S_k`, so its order divides `k!`.
  have hdvd : (numbered e).ker.index ∣ k.factorial := by
    rw [Subgroup.index_ker]
    have := Subgroup.card_subgroup_dvd_card (numbered e).range
    rwa [Nat.card_perm, Nat.card_fin] at this
  refine ⟨numbered e, fun g P Q => ?_, htrans, hne, ker_numbered e, inferInstance, htop,
    fun P => ?_, fun h => ?_⟩
  · rw [numbered_apply, e.apply_eq_iff_eq]
    exact ⟨fun h => h ▸ rfl, fun h => (Sylow.ext h).symm⟩
  · rw [ker_numbered]
    exact iInf_le _ P
  · have hbot : (numbered e).ker ≠ ⊥ := by
      intro h0
      rw [h0, Subgroup.index_bot] at hdvd
      exact h hdvd
    refine ⟨hbot, fun hs => ?_⟩
    rcases hs.eq_bot_or_eq_top_of_normal (H := (numbered e).ker) with h1 | h1
    exacts [hbot h1, htop h1]

end Arche.Lessons.Catalogue.Sylow.FewSylowSubgroups
