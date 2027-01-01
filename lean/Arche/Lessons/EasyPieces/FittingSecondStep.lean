import Mathlib

/-! Certificate of `x.grp.series.fitting-lemma.02.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.FittingSecondStep

theorem main (G : Type*) [Group G] (f : Monoid.End G) (n : ℕ)
    (hker : (f ^ n).ker = (f ^ (2 * n)).ker) :
    let F : G →* G := f ^ n
    let res : F.range →* G := F.comp F.range.subtype
    -- Step 2: f^{2n} = f^n ∘ f^n
    (∀ x : G, (f ^ (2 * n)) x = F (F x)) ∧
    -- the restriction of f^n to im f^n is a homomorphism with underlying map F
    (∀ x : F.range, res x = F (x : G)) ∧
    -- Steps 1–3: kernel of the restriction is trivial
    (∀ z ∈ F.range, F z = 1 → z = 1) ∧
    res.ker = ⊥ ∧
    -- hence the restriction is injective, i.e. f^n is injective on im f^n
    Function.Injective res ∧
    (∀ z ∈ F.range, ∀ w ∈ F.range, F z = F w → z = w) := by
  let F : G →* G := f ^ n
  let F2 : G →* G := f ^ (2 * n)
  let res : F.range →* G := F.comp F.range.subtype
  have hker' : F.ker = F2.ker := hker
  have h2 : ∀ x : G, F2 x = F (F x) := by
    intro x
    have h2n : 2 * n = n + n := by omega
    change (f ^ (2 * n)) x = (f ^ n) ((f ^ n) x)
    rw [h2n, pow_add]
    rfl
  have hres : ∀ x : F.range, res x = F (x : G) := by
    intro x
    rfl
  have hker_triv : ∀ z ∈ F.range, F z = 1 → z = 1 := by
    intro z hz hz1
    rw [MonoidHom.mem_range] at hz
    obtain ⟨x, rfl⟩ := hz
    have hx2 : x ∈ F2.ker := by
      rw [MonoidHom.mem_ker, h2 x]
      exact hz1
    have hx1 : x ∈ F.ker := by
      rw [hker']
      exact hx2
    rw [MonoidHom.mem_ker] at hx1
    exact hx1
  have hkerbot : res.ker = ⊥ := by
    ext x
    constructor
    · intro hx
      rw [MonoidHom.mem_ker] at hx
      have hx' : F (x : G) = 1 := by
        rw [← hres x]
        exact hx
      have hx1 : (x : G) = 1 := hker_triv (x : G) x.2 hx'
      rw [Subgroup.mem_bot]
      exact Subtype.ext hx1
    · intro hx
      rw [Subgroup.mem_bot] at hx
      rw [hx, MonoidHom.mem_ker, hres]
      simp
  have hinj : Function.Injective res :=
    (MonoidHom.ker_eq_bot_iff res).mp hkerbot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact h2 x
  · exact hres
  · exact hker_triv
  · exact hkerbot
  · exact hinj
  · intro z hz w hw hzw
    have h : (⟨z, hz⟩ : F.range) = ⟨w, hw⟩ := by
      apply hinj
      rw [hres ⟨z, hz⟩, hres ⟨w, hw⟩]
      exact hzw
    exact congrArg Subtype.val h

end Arche.Lessons.EasyPieces.FittingSecondStep
