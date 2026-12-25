import Arche.Developments.OneNumber.Claim1

set_option autoImplicit false

namespace Arche.Developments.OneNumber.Claim9

/-!
Certificate for the claim `m9` of `dev.cat.pairing.cantor.one-number-two-answers`, stated in the answer to "Is
it the only way?". `Equiv.Perm ℕ` is the set of the bijections from the natural numbers to themselves. A
bijection `c` from the pairs to the numbers is the same as a pairing scheme in which every number is a code.
-/

open Arche.Lessons.Category.PairingSchemes

/-- The set of all bijections from the pairs of natural numbers to the natural numbers. -/
abbrev Codings : Type := {c : ℕ × ℕ → ℕ // Function.Bijective c}

/-- The coding `σ ∘ c`: rename the codes by `σ`. -/
def rename (c : Codings) (σ : Equiv.Perm ℕ) : Codings := ⟨σ ∘ c.1, σ.bijective.comp c.2⟩

/-- `m, n ↦ c(m, n)` belongs to a pairing scheme with the set of all numbers as codes exactly if `c` is a
bijection from the pairs, and then the projections are determined. -/
theorem scheme_iff (c : ℕ × ℕ → ℕ) :
    Function.Bijective c ↔ ∃! π : (ℕ → ℕ) × (ℕ → ℕ), IsScheme (fun m n => c (m, n)) π.1 π.2 := by
  constructor
  · intro h
    let e := Equiv.ofBijective c h
    have s : IsScheme (fun m n => c (m, n)) (fun o => (e.symm o).1) (fun o => (e.symm o).2) :=
      ⟨fun m n => congrArg Prod.fst (e.symm_apply_apply (m, n)),
        fun m n => congrArg Prod.snd (e.symm_apply_apply (m, n)), fun o => e.apply_symm_apply o⟩
    refine ⟨(_, _), s, fun ρ hρ => ?_⟩
    obtain ⟨a, b⟩ := projectionsForced s hρ
    exact Prod.ext a b
  · rintro ⟨π, h, _⟩
    refine ⟨?_, fun o => ⟨(π.1 o, π.2 o), h.code o⟩⟩
    rintro ⟨m, n⟩ ⟨m', n'⟩ e
    exact Prod.ext_iff.2 ((codesDiffer h m m' n n').1 e)

/-- The claim `m9`. -/
theorem certificate :
    (∀ c : Codings, Function.Bijective (rename c)) ∧ Infinite Codings ∧ Infinite (Equiv.Perm ℕ) ∧
    -- such bijections are the pairing schemes in which every number is a code
    (∀ c : ℕ × ℕ → ℕ, Function.Bijective c ↔
      ∃! π : (ℕ → ℕ) × (ℕ → ℕ), IsScheme (fun m n => c (m, n)) π.1 π.2) := by
  have bij (c : Codings) : Function.Bijective (rename c) := by
    refine ⟨fun σ τ h => Equiv.ext fun o => ?_, fun c' => ?_⟩
    · obtain ⟨p, rfl⟩ := c.2.2 o
      exact congrFun (congrArg Subtype.val h) p
    · refine ⟨(Equiv.ofBijective c.1 c.2).symm.trans (Equiv.ofBijective c'.1 c'.2), ?_⟩
      refine Subtype.ext (funext fun p => ?_)
      change c'.1 ((Equiv.ofBijective c.1 c.2).symm (c.1 p)) = c'.1 p
      exact congrArg c'.1 ((Equiv.ofBijective c.1 c.2).symm_apply_apply p)
  -- exchange 0 with 1, or with 2, or with 3, and so on
  have many : Infinite (Equiv.Perm ℕ) :=
    Infinite.of_injective (fun n : ℕ => Equiv.swap 0 n) fun m n h => by
      have := congrArg (fun σ : Equiv.Perm ℕ => σ 0) h
      simpa using this
  have start : Function.Bijective fun p : ℕ × ℕ => cantor p.1 p.2 :=
    (Function.bijective_iff_existsUnique _).2 cantorScheme.2.2.1
  exact ⟨bij, Infinite.of_injective _ (bij ⟨_, start⟩).1, many, scheme_iff⟩

end Arche.Developments.OneNumber.Claim9
