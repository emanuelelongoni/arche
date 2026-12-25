import Arche.Lessons.First.W2Sequences.Short
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity

/-! A sequence `0 → M₁ → ⋯ → Mₙ → 0` of modules, cut into short exact sequences.

The modules are the terms `M 1, …, M n` of a family indexed by `ℕ`, with `M 0 = 0` and
`M (n + 1) = 0`; the map `f i` goes from `M i` to `M (i + 1)`. So `f 0` is `0 → M₁` and `f n` is
`Mₙ → 0`. Nothing is assumed or said about the terms after `M (n + 1)`. -/

namespace Arche.Lessons.First.W2Sequences.Splice

open Function Ends Finset

section Joining

variable {R : Type*} [Ring R]
variable {K : Type*} [AddCommGroup K] [Module R K]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {Z : Type*} [AddCommGroup Z] [Module R Z]
variable {M' : Type*} [AddCommGroup M'] [Module R M']
variable {L : Type*} [AddCommGroup L] [Module R L]

/-- Step 2: the joined sequence is exact at `K`, `M`, `M'` and `L`. -/
theorem joining (u : K →ₗ[R] M) (p : M →ₗ[R] Z) (v : Z →ₗ[R] M') (q : M' →ₗ[R] L)
    (h : ShortExact u p) (h' : ShortExact v q) :
    ExactAt (fromZero R K) u ∧ ExactAt u (v ∘ₗ p) ∧ ExactAt (v ∘ₗ p) q ∧
      ExactAt q (toZero R L) := by
  have hv : LinearMap.ker v = ⊥ := LinearMap.ker_eq_bot.mpr ((exact_left v).mp h'.1)
  have hp : LinearMap.range p = ⊤ := LinearMap.range_eq_top.mpr ((exact_right p).mp h.2.2)
  refine ⟨h.1, ?_, ?_, h'.2.2⟩
  · exact h.2.1.trans (LinearMap.ker_comp_of_ker_eq_bot p hv).symm
  · exact (LinearMap.range_comp_of_range_eq_top v hp).trans h'.2.1

end Joining

section Cutting

variable {R : Type*} [Ring R]
variable (M : ℕ → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
variable (f : ∀ i, M i →ₗ[R] M (i + 1))

/-- The sequence `0 → M₁ → ⋯ → Mₙ → 0` is exact: it is exact at `M 1, …, M n`. -/
def ExactSeq (n : ℕ) : Prop := ∀ i < n, ExactAt (f i) (f (i + 1))

/-- The kernel `Zᵢ` of `fᵢ`. -/
abbrev Z (i : ℕ) : Submodule R (M i) := LinearMap.ker (f i)

/-- Step 1, first claim: exactness says `f_{i-1}(M_{i-1}) = Z_i` for `i = 1, …, n`. -/
theorem exact_iff (n : ℕ) :
    ExactSeq M f n ↔ ∀ i < n, f i '' Set.univ = (Z M f (i + 1) : Set (M (i + 1))) := by
  refine forall₂_congr fun i _ => ?_
  rw [Set.image_univ, ← LinearMap.coe_range, SetLike.coe_set_eq]
  exact Iff.rfl

/-- `Z₁ = 0`. -/
theorem first_zero (n : ℕ) (hn : 2 ≤ n) [Subsingleton (M 0)] (h : ExactSeq M f n) :
    Z M f 1 = ⊥ := by
  have e : LinearMap.range (f 0) = Z M f 1 := h 0 (by omega)
  rw [← e, Submodule.eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x 0, map_zero]

/-- `Zₙ = Mₙ`. -/
theorem last_all (n : ℕ) [Subsingleton (M (n + 1))] : Z M f n = ⊤ :=
  Submodule.eq_top_iff'.mpr fun _ => Subsingleton.elim _ _

/-- Step 1: `fᵢ`, with values in `Zᵢ₊₁`, gives `0 → Zᵢ → Mᵢ → Zᵢ₊₁ → 0`. -/
theorem cutting (n : ℕ) (h : ExactSeq M f n) (i : ℕ) (hi : i < n) :
    ∃ p : M i →ₗ[R] Z M f (i + 1), (∀ x, (p x : M (i + 1)) = f i x) ∧
      ShortExact (Z M f i).subtype p := by
  have e : LinearMap.range (f i) = Z M f (i + 1) := h i hi
  have mem : ∀ x, f i x ∈ Z M f (i + 1) := fun x => e ▸ LinearMap.mem_range_self (f i) x
  refine ⟨(f i).codRestrict _ mem, fun _ => rfl, (exact_left _).mpr Subtype.val_injective, ?_,
    (exact_right _).mpr ?_⟩
  · exact (Submodule.range_subtype _).trans (LinearMap.ker_codRestrict _ (f i) mem).symm
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (e ▸ hy : y ∈ LinearMap.range (f i))
    exact ⟨x, Subtype.ext hx⟩

/-- If `m i = z i * z (i+1)` for `1 ≤ i ≤ n` and `z 1 = 1`, the products of the `m i` with `i` odd
and with `i` even are `z₁z₂z₃⋯` and `z₂z₃⋯`, up to `z n` or `z (n+1)`. -/
theorem products (m z : ℕ → ℕ) (z1 : z 1 = 1) (n : ℕ)
    (hm : ∀ i, 1 ≤ i → i ≤ n → m i = z i * z (i + 1)) :
    ∏ i ∈ Icc 1 n with Odd i, m i = ∏ i ∈ Icc 1 (if Odd n then n + 1 else n), z i ∧
    ∏ i ∈ Icc 1 n with Even i, m i = ∏ i ∈ Icc 1 (if Odd n then n else n + 1), z i := by
  induction n with
  | zero => simp [z1]
  | succ n ih =>
    obtain ⟨o, e⟩ := ih fun i h1 h2 => hm i h1 (by omega)
    have last := hm (n + 1) (by omega) le_rfl
    have step : ∀ k, ∏ i ∈ Icc 1 (k + 1), z i = (∏ i ∈ Icc 1 k, z i) * z (k + 1) := fun k =>
      prod_Icc_succ_top (by omega) z
    have ins : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) :=
      (insert_Icc_right_eq_Icc_add_one (by omega)).symm
    have new : n + 1 ∉ Icc 1 n := by simp
    rw [ins, filter_insert, filter_insert]
    by_cases h : Odd n
    · have h1 : ¬ Odd (n + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr h
      have h2 : Even (n + 1) := Nat.not_odd_iff_even.mp h1
      simp only [h, h1, h2, ite_true, ite_false] at o e ⊢
      refine ⟨o, ?_⟩
      rw [prod_insert (fun k => new (mem_filter.mp k).1), e, last, step, step]
      ring
    · have h1 : Odd (n + 1) := Nat.odd_add_one.mpr h
      have h2 : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr h1
      simp only [h, h1, h2, ite_true, ite_false] at o e ⊢
      refine ⟨?_, e⟩
      rw [prod_insert (fun k => new (mem_filter.mp k).1), o, last, step, step]
      ring

/-- Step 3: sizes. Both products are `z₁z₂⋯zₙ`, where `z₁ = 1`. -/
theorem sizes (n : ℕ) (hn : 2 ≤ n) [Subsingleton (M 0)] [Subsingleton (M (n + 1))]
    (h : ExactSeq M f n) (fin : ∀ i, 1 ≤ i → i ≤ n → Finite (M i)) :
    ∏ i ∈ Icc 1 n with Odd i, Nat.card (M i) = ∏ i ∈ Icc 2 n, Nat.card (Z M f i) ∧
    ∏ i ∈ Icc 1 n with Even i, Nat.card (M i) = ∏ i ∈ Icc 2 n, Nat.card (Z M f i) := by
  let z : ℕ → ℕ := fun i => if i ≤ n then Nat.card (Z M f i) else 1
  have zle : ∀ i, i ≤ n → z i = Nat.card (Z M f i) := fun i hi => by simp [z, hi]
  have ztop : z (n + 1) = 1 := by simp [z]
  have z1 : z 1 = 1 := by
    rw [zle 1 (by omega), first_zero M f n hn h]
    exact Nat.card_unique
  have hm : ∀ i, 1 ≤ i → i ≤ n → Nat.card (M i) = z i * z (i + 1) := by
    intro i h1 h2
    rcases Nat.lt_or_ge i n with lt | ge
    · obtain ⟨p, -, hp⟩ := cutting M f n h i lt
      rw [zle i h2, zle (i + 1) lt]
      exact (((Short.counting _ p hp).1 (fin i h1 h2)).2.2)
    · obtain rfl : i = n := by omega
      rw [ztop, zle i le_rfl, last_all M f i, mul_one]
      exact (Nat.card_congr Submodule.topEquiv.toEquiv).symm
  have both : ∀ k, k = n ∨ k = n + 1 → ∏ i ∈ Icc 1 k, z i = ∏ i ∈ Icc 2 n, Nat.card (Z M f i) := by
    have low : ∏ i ∈ Icc 1 n, z i = ∏ i ∈ Icc 2 n, Nat.card (Z M f i) := by
      rw [← insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n), prod_insert (by simp), z1, one_mul]
      exact prod_congr rfl fun i hi => zle i (mem_Icc.mp hi).2
    rintro k (rfl | rfl)
    · exact low
    · rw [prod_Icc_succ_top (by omega), ztop, mul_one, low]
  obtain ⟨o, e⟩ := products (fun i => Nat.card (M i)) z z1 n hm
  exact ⟨o.trans (both _ (by split_ifs <;> simp)), e.trans (both _ (by split_ifs <;> simp))⟩

end Cutting

/-- Certifies `mod.sequences.splice.proof`: parts (a), (b) and (c), for every `n ≥ 2`. -/
theorem splice {R : Type*} [Ring R] :
    -- (a) and (c)
    (∀ (M : ℕ → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
      (f : ∀ i, M i →ₗ[R] M (i + 1)) (n : ℕ), 2 ≤ n → Subsingleton (M 0) →
      Subsingleton (M (n + 1)) →
      (ExactSeq M f n ↔ ∀ i < n, f i '' Set.univ = (Z M f (i + 1) : Set (M (i + 1)))) ∧
      (ExactSeq M f n →
        (∀ i, 1 ≤ i → i < n → ∃ p : M i →ₗ[R] Z M f (i + 1),
          (∀ x, (p x : M (i + 1)) = f i x) ∧ ShortExact (Z M f i).subtype p) ∧
        Z M f 1 = ⊥ ∧ Z M f n = ⊤ ∧
        ((∀ i, 1 ≤ i → i ≤ n → Finite (M i)) →
          ∏ i ∈ Icc 1 n with Odd i, Nat.card (M i) =
            ∏ i ∈ Icc 1 n with Even i, Nat.card (M i)))) ∧
    -- (b)
    (∀ (K M Z M' L : Type*) [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M]
      [AddCommGroup Z] [Module R Z] [AddCommGroup M'] [Module R M'] [AddCommGroup L] [Module R L]
      (u : K →ₗ[R] M) (p : M →ₗ[R] Z) (v : Z →ₗ[R] M') (q : M' →ₗ[R] L),
      ShortExact u p → ShortExact v q →
      ExactAt (fromZero R K) u ∧ ExactAt u (v ∘ₗ p) ∧ ExactAt (v ∘ₗ p) q ∧
        ExactAt q (toZero R L)) := by
  refine ⟨?_, fun K M Z M' L _ _ _ _ _ _ _ _ _ _ u p v q => joining u p v q⟩
  intro M _ _ f n hn _ _
  refine ⟨exact_iff M f n, fun h => ⟨fun i _ hi => cutting M f n h i hi, first_zero M f n hn h,
    last_all M f n, fun fin => ?_⟩⟩
  obtain ⟨o, e⟩ := sizes M f n hn h fin
  exact o.trans e.symm

end Arche.Lessons.First.W2Sequences.Splice
