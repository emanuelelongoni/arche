import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.geo.projective.moulton.half-of-glass`, stated in the exercise
"A product, read in two orders" and in the pause after it.

`K` is a division ring, and the points are the pairs in `K × K`, multiplied by numbers from the left.
The direction of the line through two different points `P`, `Q` is the set of all multiples of
`Q - P`, and two lines are parallel if they have the same direction. A line through `0` is a subspace
of dimension 1.
-/

namespace Arche.Developments.HalfOfGlass.Claim4

open scoped Quaternion
open Module

section
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The direction of the line `PQ`: all multiples of `Q - P`. -/
def dir (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] (P Q : V) :
    Submodule K V := Submodule.span K {Q - P}

/-- The lines `PQ` and `RS` are parallel. -/
def Parallel (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (P Q R S : V) : Prop := dir K P Q = dir K R S

/-- Let `A`, `B` be on one line through `0` and `A'`, `B'` on another one, with `B` not `0`. Then
`AB'` is parallel to `BA'` exactly if `B = λA` and `A' = λB'` for some `λ`. -/
theorem parallel_iff {L M : Submodule K V} (hLM : L ⊓ M = ⊥) {A B A' B' : V} (hA : A ∈ L)
    (hB : B ∈ L) (hA' : A' ∈ M) (hB' : B' ∈ M) (h0 : B ≠ 0) :
    Parallel K A B' B A' ↔ ∃ l : K, B = l • A ∧ A' = l • B' := by
  unfold Parallel dir
  constructor
  · intro h
    have h1 : A' - B ∈ Submodule.span K {B' - A} := h ▸ Submodule.mem_span_singleton_self _
    obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 h1
    rw [smul_sub] at hl
    have e : A' - l • B' = B - l • A := by
      rw [sub_eq_sub_iff_add_eq_add] at hl ⊢
      rw [add_comm B, hl]
    have h2 : A' - l • B' ∈ L ⊓ M :=
      ⟨e ▸ L.sub_mem hB (L.smul_mem l hA), M.sub_mem hA' (M.smul_mem l hB')⟩
    rw [hLM, Submodule.mem_bot] at h2
    exact ⟨l, sub_eq_zero.1 (e ▸ h2), sub_eq_zero.1 h2⟩
  · rintro ⟨l, rfl, rfl⟩
    have hl : l ≠ 0 := by rintro rfl; exact h0 (zero_smul K A)
    rw [← smul_sub, Submodule.span_singleton_smul_eq (IsUnit.mk0 l hl)]

/-- Given the factors `λ` and `μ` of the first two pairs, the third pair is parallel exactly if
`μλ = λμ`. -/
theorem third_iff {L M : Submodule K V} (hLM : L ⊓ M = ⊥) {A B C A' B' C' : V} (hA : A ∈ L)
    (hC : C ∈ L) (hA' : A' ∈ M) (hC' : C' ∈ M) (h0 : A ≠ 0) (h1 : C ≠ 0) (h2 : C' ≠ 0) {l m : K}
    (e1 : B = l • A) (e2 : A' = l • B') (e3 : C = m • B) (e4 : B' = m • C') :
    C = (m * l) • A ∧ A' = (l * m) • C' ∧ (Parallel K A C' C A' ↔ m * l = l * m) := by
  have f1 : C = (m * l) • A := by rw [e3, e1, smul_smul]
  have f2 : A' = (l * m) • C' := by rw [e2, e4, smul_smul]
  refine ⟨f1, f2, ?_⟩
  rw [parallel_iff hLM hA hC hA' hC' h1]
  constructor
  · rintro ⟨n, g1, g2⟩
    exact (smul_left_injective K h0 (f1.symm.trans g1)).trans
      (smul_left_injective K h2 (f2.symm.trans g2)).symm
  · intro h
    exact ⟨m * l, f1, by rw [h, f2]⟩

/-- The figure closes for all points `A, B, C` of `L` and `A', B', C'` of `M` that are not `0`: if
`AB'` is parallel to `BA'` and `BC'` to `CB'`, then `AC'` is parallel to `CA'`. -/
def Closes (L M : Submodule K V) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, ∀ C ∈ L, ∀ A' ∈ M, ∀ B' ∈ M, ∀ C' ∈ M,
    A ≠ 0 → B ≠ 0 → C ≠ 0 → A' ≠ 0 → B' ≠ 0 → C' ≠ 0 →
    Parallel K A B' B A' → Parallel K B C' C B' → Parallel K A C' C A'

/-- On two lines through `0` that have only `0` in common, the figure always closes exactly if `K`
is commutative. -/
theorem closes_iff {L M : Submodule K V} (hLM : L ⊓ M = ⊥) (hL : L ≠ ⊥) (hM : M ≠ ⊥) :
    Closes L M ↔ ∀ l m : K, l * m = m * l := by
  constructor
  · intro h l m
    by_cases hl : l = 0
    · rw [hl, zero_mul, mul_zero]
    by_cases hm : m = 0
    · rw [hm, zero_mul, mul_zero]
    obtain ⟨p, hp, hp0⟩ := L.ne_bot_iff.1 hL
    obtain ⟨q, hq, hq0⟩ := M.ne_bot_iff.1 hM
    -- `a = c' = 1`, `b = λ`, `c = μλ`, `b' = μ`, `a' = λμ`
    have hB := L.smul_mem l hp
    have hC := L.smul_mem m hB
    have hB' := M.smul_mem m hq
    have hA' := M.smul_mem l hB'
    have nB := smul_ne_zero hl hp0
    have nC := smul_ne_zero hm nB
    have nB' := smul_ne_zero hm hq0
    have h3 := h p hp _ hB _ hC _ hA' _ hB' q hq hp0 nB nC (smul_ne_zero hl nB') nB' hq0
      ((parallel_iff hLM hp hB hA' hB' nB).2 ⟨l, rfl, rfl⟩)
      ((parallel_iff hLM hB hC hB' hq nC).2 ⟨m, rfl, rfl⟩)
    exact ((third_iff hLM hp hC hA' hq hp0 nC hq0 rfl rfl rfl rfl).2.2.1 h3).symm
  · intro h A hA B hB C hC A' hA' B' hB' C' hC' nA nB nC _ _ nC' h1 h2
    obtain ⟨l, e1, e2⟩ := (parallel_iff hLM hA hB hA' hB' nB).1 h1
    obtain ⟨m, e3, e4⟩ := (parallel_iff hLM hB hC hB' hC' nC).1 h2
    exact (third_iff hLM hA hC hA' hC' nA nC nC' e1 e2 e3 e4).2.2.2 (h m l)

/-- Two different lines through `0` have only `0` in common. -/
theorem inf_eq_bot {L M : Submodule K V} (hL : finrank K L = 1) (hM : finrank K M = 1)
    (hLM : L ≠ M) : L ⊓ M = ⊥ := by
  have : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional K M := FiniteDimensional.of_finrank_pos (by omega)
  by_contra h
  have h1 : 1 ≤ finrank K ↥(L ⊓ M) := Submodule.one_le_finrank_iff.2 h
  exact hLM ((Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)).symm.trans
    (Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)))

theorem ne_bot {L : Submodule K V} (hL : finrank K L = 1) : L ≠ ⊥ := by
  rintro rfl
  simp at hL

end

section
variable (K : Type*) [DivisionRing K]

/-- The first axis, all points `(x, 0)`. -/
def axis₁ : Submodule K (K × K) := Submodule.span K {(1, 0)}
/-- The second axis, all points `(0, y)`. -/
def axis₂ : Submodule K (K × K) := Submodule.span K {(0, 1)}

variable {K}

theorem mem_axis₁ {p : K × K} : p ∈ axis₁ K ↔ p.2 = 0 := by
  rw [axis₁, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    simp
  · intro h
    exact ⟨p.1, Prod.ext (by simp) (by simp [h])⟩

theorem mem_axis₂ {p : K × K} : p ∈ axis₂ K ↔ p.1 = 0 := by
  rw [axis₂, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    simp
  · intro h
    exact ⟨p.2, Prod.ext (by simp [h]) (by simp)⟩

theorem finrank_axis₁ : finrank K (axis₁ K) = 1 := finrank_span_singleton (by simp)

theorem finrank_axis₂ : finrank K (axis₂ K) = 1 := finrank_span_singleton (by simp)

theorem axes_ne : axis₁ K ≠ axis₂ K := by
  intro h
  have h1 : ((1, 0) : K × K) ∈ axis₂ K := h ▸ mem_axis₁.2 rfl
  exact one_ne_zero (mem_axis₂.1 h1)

theorem axes_inf : axis₁ K ⊓ axis₂ K = ⊥ := inf_eq_bot finrank_axis₁ finrank_axis₂ axes_ne

/-- `parallel_iff` in coordinates. -/
theorem parallel_axes {a b a' b' : K} (hb : b ≠ 0) :
    Parallel K ((a, 0) : K × K) (0, b') (b, 0) (0, a') ↔ ∃ l, b = l * a ∧ a' = l * b' := by
  rw [parallel_iff axes_inf (mem_axis₁.2 rfl) (mem_axis₁.2 rfl) (mem_axis₂.2 rfl)
    (mem_axis₂.2 rfl) (by simpa using hb)]
  simp

end

/-- The quaternion `i`. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
/-- The quaternion `j`. -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
/-- The quaternion `k`. -/
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

theorem mul_ij : qi * qj = qk := by ext <;> simp [qi, qj, qk]

theorem mul_ji : qj * qi = -qk := by ext <;> simp [qi, qj, qk]

theorem qk_ne : qk ≠ 0 := fun h => by simpa [qk] using congrArg QuaternionAlgebra.imK h

/-- The claim `m4`. -/
theorem certificate (K : Type*) [DivisionRing K] :
    -- `A = (a, 0)`, `B = (b, 0)`, `C = (c, 0)` and `A' = (0, a')`, `B' = (0, b')`, `C' = (0, c')`
    (∀ a b c a' b' c' : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → a' ≠ 0 → b' ≠ 0 → c' ≠ 0 →
      (Parallel K ((a, 0) : K × K) (0, b') (b, 0) (0, a') ↔ ∃ l, b = l * a ∧ a' = l * b') ∧
      (Parallel K ((b, 0) : K × K) (0, c') (c, 0) (0, b') ↔ ∃ m, c = m * b ∧ b' = m * c') ∧
      ∀ l m : K, b = l * a → a' = l * b' → c = m * b → b' = m * c' →
        c = m * l * a ∧ a' = l * m * c' ∧
        (Parallel K ((a, 0) : K × K) (0, c') (c, 0) (0, a') ↔ m * l = l * m)) ∧
    -- on the two axes the figure closes for all such points exactly if `K` is commutative
    ((∀ p : K × K, p ∈ axis₁ K ↔ p.2 = 0) ∧ (∀ p : K × K, p ∈ axis₂ K ↔ p.1 = 0) ∧
      (Closes (axis₁ K) (axis₂ K) ↔ ∀ l m : K, l * m = m * l)) ∧
    -- the same for any two different lines through `0`
    (∀ L M : Submodule K (K × K), finrank K L = 1 → finrank K M = 1 → L ≠ M →
      (Closes L M ↔ ∀ l m : K, l * m = m * l)) ∧
    -- the quaternions with `λ = i`, `μ = j`: from `A = (1, 0)` and `C' = (0, 1)` one gets
    -- `B = (i, 0)`, `C = (ji, 0) = (-k, 0)`, `B' = (0, j)`, `A' = (0, ij) = (0, k)`
    (qj * qi = -qk ∧ qi * qj = qk ∧
      Parallel ℍ[ℝ] ((1, 0) : ℍ[ℝ] × ℍ[ℝ]) (0, qj) (qi, 0) (0, qk) ∧
      Parallel ℍ[ℝ] ((qi, 0) : ℍ[ℝ] × ℍ[ℝ]) (0, 1) (-qk, 0) (0, qj) ∧
      -- the directions of `AC'` and `CA'`
      dir ℍ[ℝ] ((1, 0) : ℍ[ℝ] × ℍ[ℝ]) (0, 1) = Submodule.span ℍ[ℝ] {(1, -1)} ∧
      ((-qk, 0) - (0, qk) : ℍ[ℝ] × ℍ[ℝ]) = (-qk) • (1, 1) ∧
      dir ℍ[ℝ] ((-qk, 0) : ℍ[ℝ] × ℍ[ℝ]) (0, qk) = Submodule.span ℍ[ℝ] {(1, 1)} ∧
      ¬ Parallel ℍ[ℝ] ((1, 0) : ℍ[ℝ] × ℍ[ℝ]) (0, 1) (-qk, 0) (0, qk)) := by
  refine ⟨fun a b c a' b' c' ha hb hc _ _ hc' => ⟨parallel_axes hb, parallel_axes hc,
      fun l m e1 e2 e3 e4 => ?_⟩, ⟨fun _ => mem_axis₁, fun _ => mem_axis₂,
      closes_iff axes_inf (ne_bot finrank_axis₁) (ne_bot finrank_axis₂)⟩,
    fun L M hL hM h => closes_iff (inf_eq_bot hL hM h) (ne_bot hL) (ne_bot hM), mul_ji, mul_ij,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have f1 : c = m * l * a := by rw [e3, e1, mul_assoc]
    have f2 : a' = l * m * c' := by rw [e2, e4, mul_assoc]
    refine ⟨f1, f2, ?_⟩
    rw [parallel_axes hc]
    constructor
    · rintro ⟨n, g1, g2⟩
      exact (mul_right_cancel₀ ha (f1.symm.trans g1)).trans
        (mul_right_cancel₀ hc' (f2.symm.trans g2)).symm
    · intro h
      exact ⟨m * l, f1, by rw [h, f2]⟩
  · have hi : qi ≠ 0 := fun h => by simpa [qi] using congrArg QuaternionAlgebra.imI h
    exact (parallel_axes hi).2 ⟨qi, (mul_one _).symm, mul_ij.symm⟩
  · exact (parallel_axes (neg_ne_zero.2 qk_ne)).2 ⟨qj, mul_ji.symm, (mul_one _).symm⟩
  · have e : ((0, 1) - (1, 0) : ℍ[ℝ] × ℍ[ℝ]) = (-1 : ℍ[ℝ]) • (1, -1) := by simp
    rw [dir, e, Submodule.span_singleton_smul_eq (isUnit_one.neg)]
  · simp
  · have e : ((0, qk) - (-qk, 0) : ℍ[ℝ] × ℍ[ℝ]) = qk • (1, 1) := by simp
    rw [dir, e, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ qk_ne)]
  · rw [parallel_axes (neg_ne_zero.2 qk_ne)]
    rintro ⟨n, g1, g2⟩
    rw [mul_one] at g1 g2
    have h := congrArg QuaternionAlgebra.imK (g1.trans g2.symm)
    norm_num [qk] at h

end Arche.Developments.HalfOfGlass.Claim4
