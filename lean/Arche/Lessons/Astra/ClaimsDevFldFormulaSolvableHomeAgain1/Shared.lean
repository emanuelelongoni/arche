import Arche.Lessons.Next.N3Radicals.Star
import Arche.Lessons.MissingAlgebra.Parameters.NoFormula

/-! Continuation of the quintic roots. Products of permutations act from right to left,
while concatenation of paths is in chronological order. -/

namespace Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared

open Set Arche.Lessons.Next.N3Radicals.Star
open Arche.Lessons.MissingAlgebra.Parameters.NoFormula (comm cyc)

noncomputable section

def Acts (γ : Path (0 : ℂ) 0) (σ : Equiv.Perm ℂ) : Prop :=
  (∀ s, γ s ∈ B 5) ∧ ∀ x, (fam 5 0).IsRoot x → Moves 5 γ x (σ x)

variable {α β : Path (0 : ℂ) 0} {σ τ : Equiv.Perm ℂ}

lemma Acts.dest (h : Acts α σ) {x : ℂ} (hx : (fam 5 0).IsRoot x) (y : ℂ) :
    Moves 5 α x y ↔ y = σ x :=
  ⟨fun m => moves_unique (by decide) h.1 m (h.2 x hx), fun e => e.symm ▸ h.2 x hx⟩

lemma Acts.trans (h : Acts α σ) (k : Acts β τ) : Acts (α.trans β) (τ * σ) := by
  refine ⟨trans_mem h.1 k.1, fun x hx => ?_⟩
  have hm := h.2 x hx
  obtain ⟨p, _, hp, hf⟩ := hm
  have hy : (fam 5 0).IsRoot (σ x) := by simpa [hp] using hf 1
  exact moves_trans id (h.2 x hx) (k.2 _ hy)

lemma Acts.symm (h : Acts α σ) : Acts α.symm σ⁻¹ := by
  have hv : ∀ s, α.symm s ∈ B 5 := fun s => h.1 _
  refine ⟨hv, fun y hy => ?_⟩
  obtain ⟨x, m, hx⟩ := moves_exists (by decide) hv hy
  have r : Moves 5 α.symm.symm x y := moves_symm id (α := α.symm) m
  rw [Path.symm_symm] at r
  have e := (h.dest hx _).mp r
  rw [show σ⁻¹ y = x by simp [e]]
  exact m

lemma Acts.comm (h : Acts α σ) (k : Acts β τ) :
    Acts (comm α β) (τ⁻¹ * (σ⁻¹ * (τ * σ))) :=
  ((h.trans k).trans h.symm).trans k.symm

lemma swap_comm {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h : Acts α (Equiv.swap 0 a)) (k : Acts β (Equiv.swap 0 b)) :
    Acts (comm α β) (cyc 0 b a) := by
  have e : (Equiv.swap (0 : ℂ) b)⁻¹ * ((Equiv.swap (0 : ℂ) a)⁻¹ *
      (Equiv.swap 0 b * Equiv.swap 0 a)) = cyc 0 b a := by
    ext x
    by_cases h0 : x = 0
    · simp [cyc, h0, ha, ha.symm, hb.symm, hab, Equiv.swap_apply_def]
    by_cases h1 : x = a
    · simp [cyc, h1, hb, hab.symm, Equiv.swap_apply_def]
    by_cases h2 : x = b
    · simp [cyc, h2, ha, hb, hab, hab.symm, Equiv.swap_apply_def]
    simp [cyc, Equiv.swap_apply_def, h0, h1, h2]
  rw [← e]
  exact h.comm k

/-- All the stated exchanges hold on a common interval of radii. -/
lemma exchanges : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ ω : ℂ, ω^4 = 1 →
    Acts (loop 5 ω ε) (Equiv.swap 0 (ω * rad 5)) := by
  obtain ⟨d, hd, H⟩ := exchange (n := 5) (by decide)
  refine ⟨d, hd, fun ε he he' ω hw => ?_⟩
  obtain ⟨ok, p, q, r⟩ := H ε he he' ω hw
  refine ⟨ok, fun x hx => ?_⟩
  by_cases h : x = 0
  · rw [h, Equiv.swap_apply_left]; exact p
  by_cases k : x = ω * rad 5
  · rw [k, Equiv.swap_apply_right]; exact q
  rw [Equiv.swap_apply_of_ne_of_ne h k]
  exact r x hx h k

lemma rad_ne : (rad 5 : ℂ) ≠ 0 := by
  exact_mod_cast (zero_lt_one.trans (one_lt_rad (n := 5) (by decide))).ne'

end
end Arche.Lessons.Astra.ClaimsDevFldFormulaSolvableHomeAgain1.Shared
