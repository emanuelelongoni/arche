import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Tactic

/-! The definition ring.completion.adic in the words of Mathlib: complete modules, and elements of
a completion represented by sequences. -/

namespace Arche.Lessons.Completion.Adic

variable {R : Type*} [CommRing R] (I : Ideal R)
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A sequence that represents an element of the completion. -/
def Represents (y : ℕ → M) : Prop := ∀ n, y (n + 1) - y n ∈ (I ^ n • ⊤ : Submodule R M)

variable {I}

theorem pow_anti {m n : ℕ} (h : m ≤ n) :
    (I ^ n • ⊤ : Submodule R M) ≤ I ^ m • ⊤ :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right h)

theorem Represents.far {y : ℕ → M} (hy : Represents I y) {m n : ℕ} (h : m ≤ n) :
    y n - y m ∈ (I ^ m • ⊤ : Submodule R M) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have := add_mem (pow_anti h (hy n)) ih
    rwa [sub_add_sub_cancel] at this

/-- The element of the completion that a sequence represents. -/
def elt (y : ℕ → M) (hy : Represents I y) : AdicCompletion I M :=
  ⟨fun n => Submodule.Quotient.mk (y n), fun {m n} h => by
    change Submodule.Quotient.mk (y n) = Submodule.Quotient.mk (y m)
    exact (Submodule.Quotient.eq _).2 (hy.far h)⟩

@[simp] theorem elt_val (y : ℕ → M) (hy : Represents I y) (n : ℕ) :
    (elt y hy).val n = Submodule.Quotient.mk (y n) := rfl

/-- Every element of the completion is represented by a sequence. -/
theorem exists_elt (x : AdicCompletion I M) : ∃ y hy, x = elt (I := I) y hy := by
  choose y hy using fun n => Submodule.Quotient.mk_surjective _ (x.val n)
  refine ⟨y, fun n => ?_, AdicCompletion.ext fun n => (hy n).symm⟩
  rw [← Submodule.Quotient.eq, hy n, ← x.property n.le_succ, ← hy (n + 1)]
  rfl

/-- Two sequences represent the same element if and only if their `n`-th members differ by an
element of `IⁿM` for every `n`. -/
theorem elt_eq_iff {y z : ℕ → M} {hy : Represents I y} {hz : Represents I z} :
    elt y hy = elt z hz ↔ ∀ n, y n - z n ∈ (I ^ n • ⊤ : Submodule R M) := by
  constructor
  · intro h n
    rw [← Submodule.Quotient.eq]
    exact congrArg (fun x : AdicCompletion I M => x.val n) h
  · exact fun h => AdicCompletion.ext fun n => (Submodule.Quotient.eq _).2 (h n)

theorem elt_eq_zero_iff {y : ℕ → M} {hy : Represents I y} :
    elt y hy = 0 ↔ ∀ n, y n ∈ (I ^ n • ⊤ : Submodule R M) := by
  constructor
  · intro h n
    rw [← Submodule.Quotient.mk_eq_zero]
    exact congrArg (fun x : AdicCompletion I M => x.val n) h
  · exact fun h => AdicCompletion.ext fun n => (Submodule.Quotient.mk_eq_zero _).2 (h n)

/-- A linear map sends `IⁿM` into `IⁿN`. -/
theorem map_mem (f : M →ₗ[R] N) {n : ℕ} {x : M} (hx : x ∈ (I ^ n • ⊤ : Submodule R M)) :
    f x ∈ (I ^ n • ⊤ : Submodule R N) := by
  have h : Submodule.map f (I ^ n • ⊤) ≤ I ^ n • ⊤ := by
    rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top
  exact h (Submodule.mem_map_of_mem hx)

theorem Represents.map {y : ℕ → M} (hy : Represents I y) (f : M →ₗ[R] N) :
    Represents I fun n => f (y n) := fun n => by
  rw [← map_sub]; exact map_mem f (hy n)

/-- The completed map acts on representing sequences in each place. -/
theorem map_elt (f : M →ₗ[R] N) {y : ℕ → M} (hy : Represents I y) :
    AdicCompletion.map I f (elt y hy) = elt (fun n => f (y n)) (hy.map f) := rfl

variable (I M)

/-- Mathlib's notion of a complete module is given by the two conditions of the definition. -/
theorem complete_iff : IsAdicComplete I M ↔
    (∀ x : M, (∀ n, x ∈ (I ^ n • ⊤ : Submodule R M)) → x = 0) ∧
    (∀ y : ℕ → M, (∀ n, y (n + 1) - y n ∈ (I ^ n • ⊤ : Submodule R M)) →
      ∃ l : M, ∀ n, l - y n ∈ (I ^ n • ⊤ : Submodule R M)) := by
  constructor
  · intro h
    refine ⟨fun x hx => IsHausdorff.haus h.toIsHausdorff x fun n => SModEq.zero.2 (hx n),
      fun y hy => ?_⟩
    obtain ⟨l, hl⟩ := IsPrecomplete.prec h.toIsPrecomplete (f := y) (by
      intro m n hmn
      rw [SModEq.comm, SModEq.sub_mem]
      exact Represents.far (I := I) hy hmn)
    exact ⟨l, fun n => SModEq.sub_mem.1 (hl n).symm⟩
  · rintro ⟨h1, h2⟩
    refine { haus' := fun x hx => h1 x fun n => SModEq.zero.1 (hx n), prec' := fun y hy => ?_ }
    obtain ⟨l, hl⟩ := h2 y fun n => SModEq.sub_mem.1 (hy n.le_succ).symm
    exact ⟨l, fun n => (SModEq.sub_mem.2 (hl n)).symm⟩

end Arche.Lessons.Completion.Adic
