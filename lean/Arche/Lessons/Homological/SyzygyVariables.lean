import Arche.Lessons.Homological.SharedB
import Arche.Lessons.Homological.Polynomial

/-! # Hilbert's syzygy theorem, one variable at a time -/

noncomputable section

namespace Arche.Lessons.Homological.SyzygyVariables

open Function MvPolynomial SharedA SharedB Koszul Dimension

universe u v

variable {k : Type u} [Field k] {n : ℕ}

/-! ### Step 1. Projective graded modules -/

/-- Step 1. A graded projective module with finitely many generators has a finite basis of
homogeneous elements: the kernel `N` of `F → P` is a direct summand of `F`, and `F/𝔪F → P/𝔪P` is
bijective, so `N = 𝔪N` and `N = 0`. -/
theorem free_of_projective {P : Type*} [AddCommGroup P] [Module (Poly k n) P]
    [Module.Finite (Poly k n) P] [Module.Projective (Poly k n) P] (G : Grading k n P) :
    ∃ (r : ℕ) (e : Fin r → ℕ) (ε : (Fin r → Poly k n) →ₗ[Poly k n] P), Bijective ε ∧
      ∀ a v, ε ((free k n e).P a v) = G.P a (ε v) := by
  obtain ⟨r, e, ε, hε, hP, hker⟩ := cover G
  refine ⟨r, e, ε, ⟨?_, hε⟩, hP⟩
  -- `F = N ⊕ P`: the projection to `N`
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ε LinearMap.id hε
  have hs' : ∀ y, ε (s y) = y := fun y => LinearMap.congr_fun hs y
  let ρ : (Fin r → Poly k n) →ₗ[Poly k n] LinearMap.ker ε :=
    (LinearMap.id - s ∘ₗ ε).codRestrict _ fun v => by simp [hs']
  have hρ : ∀ v : LinearMap.ker ε, ρ v.1 = v := fun v => Subtype.ext (by
    have : ε v.1 = 0 := v.2
    simp [ρ, this])
  -- so `N = 𝔪N`
  have all : ∀ v : LinearMap.ker ε, v ∈ mM k n (LinearMap.ker ε) := by
    intro v
    obtain ⟨f, hf⟩ := mem_part.mp (hker v.1 v.2)
    rw [mem_part]
    refine ⟨fun i => ρ (f i), ?_⟩
    rw [← hρ v, ← hf, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul ρ _ _).symm
  have zero := ((free k n e).sub (LinearMap.ker ε) (ker_stable _ _ _ hP)).nakayama_zero all
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  exact fun v hv => congrArg Subtype.val (zero ⟨v, hv⟩)

/-! ### Step 2. The last kernel -/

/-- The numbers `r, f 0, f 1, …`. -/
def consRank (r : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => r
  | i + 1 => f i

/-- A free graded module that is isomorphic to `M` is a resolution of length `0`. -/
theorem raw_zero {M : Type*} [AddCommGroup M] [Module (Poly k n) M] (G : Grading k n M) {r : ℕ}
    (e : Fin r → ℕ) (ε : (Fin r → Poly k n) →ₗ[Poly k n] M) (hε : Bijective ε)
    (hP : ∀ a v, ε ((free k n e).P a v) = G.P a (ε v)) : Nonempty (Raw G 0) :=
  ⟨{ rank := consRank r fun _ => 0
     deg := fun
       | 0 => e
       | _ + 1 => fun _ => 0
     d := fun _ => 0
     ε := ε
     surj := hε.2
     exact₀ := fun x => ⟨fun h => ⟨0, (hε.1 (h.trans (map_zero ε).symm)).symm⟩,
       fun ⟨_, h⟩ => h ▸ map_zero ε⟩
     exact := fun i x => ⟨fun _ => ⟨0, funext fun j => j.elim0⟩, fun _ => rfl⟩
     bounded := fun i hi => by
       obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
       rfl
     ε_P := hP
     d_P := fun i a v => (map_zero _).symm }⟩

/-- A resolution of the kernel of `F_0 → M` is continued by `F_0`. -/
theorem raw_cons {M : Type*} [AddCommGroup M] [Module (Poly k n) M] (G : Grading k n M) {r : ℕ}
    (e : Fin r → ℕ) (ε : (Fin r → Poly k n) →ₗ[Poly k n] M) (hε : Surjective ε)
    (hP : ∀ a v, ε ((free k n e).P a v) = G.P a (ε v)) {l : ℕ}
    (T : Raw ((free k n e).sub (LinearMap.ker ε) (ker_stable _ _ _ hP)) l) :
    Nonempty (Raw G (l + 1)) :=
  ⟨{ rank := consRank r T.rank
     deg := fun
       | 0 => e
       | i + 1 => T.deg i
     d := fun
       | 0 => (LinearMap.ker ε).subtype ∘ₗ T.ε
       | i + 1 => T.d i
     ε := ε
     surj := hε
     exact₀ := fun x => ⟨fun h => (T.surj ⟨x, h⟩).imp fun _ hy => congrArg Subtype.val hy,
       fun ⟨y, hy⟩ => hy ▸ (T.ε y).2⟩
     exact := fun
       | 0 => fun x => ⟨fun h => (T.exact₀ x).mp (Subtype.ext h),
           fun h => congrArg Subtype.val ((T.exact₀ x).mpr h)⟩
       | i + 1 => T.exact i
     bounded := fun
       | 0 => fun hi => absurd hi (Nat.not_lt_zero _)
       | i + 1 => fun hi => T.bounded i (Nat.lt_of_succ_lt_succ hi)
     ε_P := hP
     d_P := fun
       | 0 => fun a v => congrArg Subtype.val (T.ε_P a v)
       | i + 1 => T.d_P i }⟩

/-- Condition (c) of the statement on the projective dimension passes to the kernel of a surjection
from a projective module. -/
theorem last_ker {M F : Type u} [AddCommGroup M] [Module (Poly k n) M] [AddCommGroup F]
    [Module (Poly k n) F] [hF : Module.Projective (Poly k n) F] (ε : F →ₗ[Poly k n] M)
    (hε : Surjective ε) (l : ℕ) (h : LastProjective.{u, u} (Poly k n) M (l + 1)) :
    LastProjective.{u, u} (Poly k n) (LinearMap.ker ε) l := by
  intro T zero proj
  refine h (T.cons ε hε) (fun i hi => ?_) fun i hi => ?_
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi)
    exact zero j (Nat.lt_of_succ_lt_succ hi)
  · cases i with
    | zero => exact hF
    | succ j => exact proj j (Nat.lt_of_succ_lt_succ hi)

/-- Step 2. Choose free graded modules `F_0, …, F_{l-1}` one after the other. If the last kernel is
projective, it is free by the first step. -/
theorem raw (l : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module (Poly k n) M]
    [Module.Finite (Poly k n) M] (G : Grading k n M),
    LastProjective.{u, u} (Poly k n) M l → Nonempty (Raw G l) := by
  induction l with
  | zero =>
    intro M _ _ _ G h
    have := (last_zero_iff.{u, u} M).mp h
    obtain ⟨r, e, ε, hε, hP⟩ := free_of_projective G
    exact raw_zero G e ε hε hP
  | succ l ih =>
    intro M _ _ _ G h
    obtain ⟨r, e, ε, hε, hP, -⟩ := cover G
    -- the kernel is graded and, by Hilbert's basis theorem, has finitely many generators
    obtain ⟨T⟩ := ih (LinearMap.ker ε) ((free k n e).sub (LinearMap.ker ε) (ker_stable _ _ _ hP))
      (last_ker ε hε l h)
    exact raw_cons G e ε hε hP T

/-- The theorem in terms of the projections to the degrees. -/
theorem graded_resolution {M : Type v} [AddCommGroup M] [Module (Poly k n) M]
    [Module.Finite (Poly k n) M] (G : Grading k n M) : Nonempty (Raw G n) := by
  refine small (fun M _ _ _ G => raw n M G ?_) G
  -- `pd M ≤ n`, so (c) holds
  have dim := (Dimension.certificate.{u, u} (Poly k n) M).1 n
  exact dim.2.1.mp (dim.1.mp (Polynomial.variables_length.{u, u} k n M))

/-- mod.homological.syzygy.proof-by-variables. A graded module `M = ⨁ M_d` with finitely many
generators over `S = k[x₁, …, xₙ]` has an exact sequence `0 → F_n → ⋯ → F_0 → M → 0`, where the
`F_i` are free with finite homogeneous bases and all maps preserve degrees. The proof stops an
arbitrary graded free resolution after `n` steps: `pd M ≤ n`, so the last kernel is projective, and
graded projective modules are free. -/
theorem certificate (k : Type u) [Field k] (n : ℕ) (M : Type v) [AddCommGroup M] [Module k M]
    [Module (MvPolynomial (Fin n) k) M] [IsScalarTower k (MvPolynomial (Fin n) k) M]
    [Module.Finite (MvPolynomial (Fin n) k) M] (𝓜 : ℕ → Submodule k M)
    (h𝓜 : DirectSum.IsInternal 𝓜)
    (hX : ∀ (i : Fin n) d, ∀ m ∈ 𝓜 d, (X i : MvPolynomial (Fin n) k) • m ∈ 𝓜 (d + 1)) :
    Nonempty (GradedFreeResolution (n := n) 𝓜 n) :=
  Raw.final 𝓜 h𝓜 hX fun G => graded_resolution G

end Arche.Lessons.Homological.SyzygyVariables

