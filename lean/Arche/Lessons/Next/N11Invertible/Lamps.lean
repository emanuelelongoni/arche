import Arche.Lessons.Next.N11Invertible.Commuting

/-! # Three lamps that show every pattern

Certificate for `x.grp.invertible.lamps.solution`: a matrix that runs through all non-zero vectors
commutes with no invertible matrices but its own powers. -/

namespace Arche.Lessons.Next.N11Invertible.Lamps

open Matrix Commuting

variable {n : ℕ}

/-- The rule for the three lamps. -/
def rule (p : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := ![p 1, p 2, p 0 + p 1]

/-- The matrix of the rule. -/
def lamps : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 1, 0; 0, 0, 1; 1, 1, 0]

theorem lamps_rule (p : Fin 3 → ZMod 2) : lamps *ᵥ p = rule p := by
  revert p; decide

/-- The new lamp is on exactly if one and only one of the first two was on. -/
theorem rule_new (p : Fin 3 → ZMod 2) : rule p 2 = 1 ↔ ¬(p 0 = 1 ↔ p 1 = 1) := by
  revert p; decide

/-- Part (a): the patterns after `0, 1, …, 7` ticks, and all patterns but the dark one appear. -/
theorem partA :
    (List.range 8).map (fun i => rule^[i] ![0, 0, 1]) =
      [![0, 0, 1], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1], ![1, 1, 0], ![1, 0, 0],
        ![0, 0, 1]] ∧
    ∀ p : Fin 3 → ZMod 2, p ≠ 0 ↔ ∃ i < 7, rule^[i] ![0, 0, 1] = p := by
  constructor <;> decide

/-- Applied again and again to `v`, the matrix `g` returns to `v` for the first time after `N`
steps, and before that it has run through all non-zero vectors. -/
structure RunsThrough (g : Matrix (Fin n) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) (N : ℕ) : Prop where
  ne : v ≠ 0
  pos : 0 < N
  back : (g ^ N) *ᵥ v = v
  first : ∀ i, 0 < i → i < N → (g ^ i) *ᵥ v ≠ v
  all : ∀ w, w ≠ 0 → ∃ i < N, (g ^ i) *ᵥ v = w

variable {g : Matrix (Fin n) (Fin n) (ZMod 2)} {v : Fin n → ZMod 2} {N : ℕ}

/-- The images before the return are different. -/
theorem RunsThrough.distinct (H : RunsThrough g v N) {i j : ℕ} (hij : i < j) (hj : j < N) :
    (g ^ i) *ᵥ v ≠ (g ^ j) *ᵥ v := by
  intro e
  have e := congrArg ((g ^ (N - j)) *ᵥ ·) e
  simp only [mulVec_mulVec, ← pow_add] at e
  rw [Nat.sub_add_cancel hj.le, H.back] at e
  exact H.first _ (by omega) (by omega) e

/-- No image before the return is `0`. -/
theorem RunsThrough.nonzero (H : RunsThrough g v N) {i : ℕ} (hi : i < N) : (g ^ i) *ᵥ v ≠ 0 := by
  intro e
  have e := congrArg ((g ^ (N - i)) *ᵥ ·) e
  simp only [mulVec_mulVec, ← pow_add, mulVec_zero] at e
  rw [Nat.sub_add_cancel hi.le, H.back] at e
  exact H.ne e

/-- So the return comes after `2 ^ n - 1` steps. -/
theorem RunsThrough.length (H : RunsThrough g v N) : N = 2 ^ n - 1 := by
  have h : (Finset.range N).image (fun i => (g ^ i) *ᵥ v) = Finset.univ.erase 0 := by
    ext w
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ H.nonzero hi, H.all w⟩
  have c := congrArg Finset.card h
  rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at c
  · exact c
  · intro i hi j hj e
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (H.distinct h hj)
    · exact h
    · exact absurd e.symm (H.distinct h hi)

/-- The non-zero vectors span the space, so `v` is a cyclic vector. -/
theorem RunsThrough.cyclic (H : RunsThrough g v N) : Cyclic g v := by
  unfold Cyclic
  rw [eq_top_iff]
  intro w _
  by_cases hw : w = 0
  · rw [hw]; exact Submodule.zero_mem _
  · obtain ⟨i, -, hi⟩ := H.all w hw
    exact Submodule.subset_span ⟨i, hi⟩

/-- `g` permutes the non-zero vectors, so it is invertible. -/
theorem RunsThrough.isUnit (H : RunsThrough g v N) : IsUnit g := by
  apply Matrix.mulVec_surjective_iff_isUnit.1
  intro w
  by_cases hw : w = 0
  · exact ⟨0, by rw [hw, mulVec_zero]⟩
  · obtain ⟨i, -, hi⟩ := H.all w hw
    rcases i with _ | i
    · refine ⟨(g ^ (N - 1)) *ᵥ v, ?_⟩
      rw [mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel H.pos, H.back, ← hi, pow_zero, one_mulVec]
    · exact ⟨(g ^ i) *ᵥ v, by rw [mulVec_mulVec, ← pow_succ', hi]⟩

/-- Part (c): the invertible matrices that commute with `g` are the `2 ^ n - 1` different powers
`1, g, …, g ^ (2 ^ n - 2)`. -/
theorem partC (H : RunsThrough g v N) :
    (∀ h : GL (Fin n) (ZMod 2), h.1 * g = g * h.1 ↔ ∃ i < 2 ^ n - 1, h.1 = g ^ i) ∧
    (∀ i < 2 ^ n - 1, IsUnit (g ^ i)) ∧
    ∀ i < 2 ^ n - 1, ∀ j < 2 ^ n - 1, g ^ i = g ^ j → i = j := by
  rw [← H.length]
  refine ⟨fun h => ⟨fun hg => ?_, ?_⟩, fun i _ => H.isUnit.pow i, ?_⟩
  · have hv : h.1 *ᵥ v ≠ 0 := by
      intro e
      have e := congrArg ((h⁻¹).1 *ᵥ ·) e
      simp only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, mulVec_zero, Units.val_one,
        one_mulVec] at e
      exact H.ne e
    obtain ⟨i, hi, e⟩ := H.all _ hv
    exact ⟨i, hi, unique H.cyclic hg (pow_mul_comm' g i) e.symm⟩
  · rintro ⟨i, -, e⟩
    rw [e]; exact pow_mul_comm' g i
  · intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (by rw [e]) (H.distinct h hj)
    · exact h
    · exact absurd (by rw [e]) (H.distinct h hi)

theorem lamps_pow (i : ℕ) (p : Fin 3 → ZMod 2) : (lamps ^ i) *ᵥ p = rule^[i] p := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', ← mulVec_mulVec, ih, lamps_rule, Function.iterate_succ_apply']

/-- The list of part (a) shows that the lamps run through all patterns but the dark one. -/
theorem lamps_run : RunsThrough lamps ![0, 0, 1] 7 where
  ne := by decide
  pos := by decide
  back := by rw [lamps_pow]; decide
  first := by
    intro i h0 h7
    rw [lamps_pow]
    interval_cases i <;> decide
  all := by
    intro w hw
    obtain ⟨i, hi, e⟩ := (partA.2 w).1 hw
    exact ⟨i, hi, by rw [lamps_pow, e]⟩

/-- `x.grp.invertible.lamps.solution`: parts (a), (b) and (c). -/
theorem solution :
    ((List.range 8).map (fun i => rule^[i] ![0, 0, 1]) =
        [![0, 0, 1], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1], ![1, 1, 0], ![1, 0, 0],
          ![0, 0, 1]] ∧
      ∀ p : Fin 3 → ZMod 2, p ≠ 0 ↔ ∃ i < 7, rule^[i] ![0, 0, 1] = p) ∧
    ((∀ p, lamps *ᵥ p = rule p) ∧
      (∀ h : GL (Fin 3) (ZMod 2), h.1 * lamps = lamps * h.1 ↔ ∃ i < 7, h.1 = lamps ^ i) ∧
      (∀ i < 7, IsUnit (lamps ^ i)) ∧
      ∀ i < 7, ∀ j < 7, lamps ^ i = lamps ^ j → i = j) ∧
    ∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) (N : ℕ),
      RunsThrough g v N →
      (∀ h : GL (Fin n) (ZMod 2), h.1 * g = g * h.1 ↔ ∃ i < 2 ^ n - 1, h.1 = g ^ i) ∧
      (∀ i < 2 ^ n - 1, IsUnit (g ^ i)) ∧
      ∀ i < 2 ^ n - 1, ∀ j < 2 ^ n - 1, g ^ i = g ^ j → i = j :=
  ⟨partA, ⟨lamps_rule, partC lamps_run⟩, fun _ _ _ _ H => partC H⟩

end Arche.Lessons.Next.N11Invertible.Lamps
