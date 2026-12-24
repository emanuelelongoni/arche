import Arche.Lessons.LieStructure.SlWeyl

/-! `ring.lie-structure.weyl-character.proof`. Step 1 is in `FormalSums`, step 2 in `VermaCharacter`
and `FormalSums`, step 3 in `CasimirValue`, step 4 in `Pieces`, `Composition` and `Linked`, step 5 in
`Alternating` and `CharacterFormula`, step 6 in `CharacterFormula`, step 7 in `SlModel`,
`SchurQuotient` and `SlWeyl`. Here is the theorem. -/
namespace Arche.Lessons.LieStructure.WeylCharacter
open Module LieAlgebra LieModule LieAlgebras.Semisimple Shared Toral RootSpaces Roots Base Weights
  Reflections CasimirValue HighestWeight FormalSums Alternating CharacterFormula SlModel SlWeyl
attribute [local instance 100] LieRing.ofAssociativeRing
universe u w

/-- ring.lie-structure.weyl-character.proof. `a` numbers the simple roots `α_i`, `P` is the set of the
positive roots, `h_i` is `cow hL hH (a i)`, `form` is the form `( , )` on `H*`, `ex μ` is the symbol
`e^μ` in the group algebra of `H*`, `sgn w` is `det w`, and `character H V` is `∑ (dim V_μ) e^μ`. In
part (c), `Sl n`, `Hd n` and `ε i` are `𝔰𝔩_n(ℂ)`, its diagonal matrices and their entries; the
indices run from 0, so that the exponent `n - j` of the text is `n - 1 - j`. -/
theorem weylCharacter :
    (∀ (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L)
      (hL : NoSolvable L) (hH : IsMaxToral H) (ι : Type) [Fintype ι] (a : ι → Dual ℂ H)
      (P : Set (Dual ℂ H)), IsSimpleSystem hL hH a P →
      (∀ i, rho P (cow hL hH (a i)) = 1) ∧ P.Finite ∧ Finite (weyl hL hH) ∧
      (∑ᶠ w : weyl hL hH, sgn w.1 • ex (w.1 (rho P)) = ex (rho P) * ∏ᶠ α ∈ P, (1 - ex (-α))) ∧
      ∀ (l : Dual ℂ H), (∀ i, ∃ m : ℕ, l (cow hL hH (a i)) = m) →
        ∀ (V : Type w) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
          [IsIrreducible ℂ L V] (v : V), IsHighest P v l →
          FiniteDimensional ℂ V ∧ (∀ μ, (character H V).coeff μ = finrank ℂ (wt H V μ)) ∧
          -- (a)
          (character H V * ∑ᶠ w : weyl hL hH, sgn w.1 • ex (w.1 (rho P)) =
            ∑ᶠ w : weyl hL hH, sgn w.1 • ex (w.1 (l + rho P))) ∧
          -- (b)
          (∀ α ∈ P, form hL hH (rho P) α ≠ 0) ∧
          (finrank ℂ V : ℂ) = ∏ᶠ α ∈ P, form hL hH (l + rho P) α / form hL hH (rho P) α) ∧
    -- (c)
    ∀ (n : ℕ) (hn : 2 ≤ n), ∃ (hL : NoSolvable (Sl n)) (hH : IsMaxToral (Hd n)),
      IsSimpleSystem hL hH (fun i : Fin (n - 1) => ε (⟨i, by omega⟩ : Fin n) - ε ⟨i + 1, by omega⟩)
        {α | ∃ i j : Fin n, i < j ∧ α = ε i - ε j} ∧
      ∏ i : Fin n, ex (ε i) = 1 ∧
      (∀ l : Dual ℂ (Hd n), (∀ i : Fin (n - 1), ∃ m : ℕ,
          l (cow hL hH (ε (⟨i, by omega⟩ : Fin n) - ε ⟨i + 1, by omega⟩)) = m) ↔
        ∃! lam : Fin n → ℕ, Antitone lam ∧ lam ⟨n - 1, by omega⟩ = 0 ∧
          l = ∑ i, (lam i : ℂ) • ε i) ∧
      ∀ lam : Fin n → ℕ, Antitone lam → lam ⟨n - 1, by omega⟩ = 0 →
        ∃ μ : YoungDiagram, μ.colLen 0 ≤ n ∧ (∀ i : Fin n, μ.rowLen i = lam i) ∧
        ∀ (V : Type w) [AddCommGroup V] [Module ℂ V] [LieRingModule (Sl n) V]
          [LieModule ℂ (Sl n) V] [IsIrreducible ℂ (Sl n) V] (v : V),
          IsHighest {α | ∃ i j : Fin n, i < j ∧ α = ε i - ε j} v (∑ i, (lam i : ℂ) • ε i) →
          (Matrix.of fun i j : Fin n => ex (ε i) ^ (n - 1 - j : ℕ)).det ≠ 0 ∧
          character (Hd n) V * (Matrix.of fun i j : Fin n => ex (ε i) ^ (n - 1 - j : ℕ)).det =
            (Matrix.of fun i j : Fin n => ex (ε i) ^ (lam j + (n - 1 - j))).det ∧
          character (Hd n) V =
            MvPolynomial.aeval (fun i => ex (ε i)) (TauCeti.diagramSchurPoly n ℂ μ) ∧
          ∀ ν, finrank ℂ (wt (Hd n) V ν) =
            Nat.card {Y : TauCeti.BoundedSSYT n μ // ∑ i, (Y.weight i : ℂ) • ε i = ν} := by
  classical
  constructor
  · intro L _ _ _ H hL hH ι _ a P hs
    have hb := isBase hs
    obtain ⟨e, f, g⟩ := exists_gen hL hH hb
    refine ⟨rho_cow hL hH hb, (roots_finite hH.1).subset hb.sub, weyl_finite hL hH, denominator hs,
      fun l dom V _ _ _ _ _ v hv => ?_⟩
    have fd := finite_dimension hL hH hb g hv dom
    refine ⟨fd, character_coeff H V hH, ?_, fun α hα => rho_pos hb hα,
      CharacterFormula.dimension hs hv⟩
    have den : ∑ᶠ w : weyl hL hH, sgn w.1 • ex (w.1 (rho P)) = D P := denominator hs
    rw [den]
    exact product hs hv
  · intro n hn
    have n0 : 0 < n := by omega
    refine ⟨noSolvable, maxToral, isSimple, prod_x, dominant_iff n0, fun lam anti last => ?_⟩
    obtain ⟨μ, col, row⟩ := exists_diagram lam anti
    refine ⟨μ, col, row, fun V _ _ _ _ _ v hv => ?_⟩
    have hb := isBase (isSimple (n := n))
    obtain ⟨e, f, g⟩ := exists_gen noSolvable maxToral hb
    have fd : FiniteDimensional ℂ V := finite_dimension noSolvable maxToral hb g hv
      ((dominant_iff n0 _).mpr ⟨lam, ⟨anti, last, rfl⟩, fun lam' h => by
        obtain ⟨x, hx, un⟩ := (dominant_iff n0 _).mp (fun k =>
          ⟨lam ⟨k, by omega⟩ - lam ⟨k + 1, by omega⟩, by
            rw [cow_al, at_T, Nat.cast_sub (anti (Fin.le_def.mpr (Nat.le_succ _)))]⟩)
        rw [un lam' h, un lam ⟨anti, last, rfl⟩]⟩)
    exact schur hv μ col row

end Arche.Lessons.LieStructure.WeylCharacter
