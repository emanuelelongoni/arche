import Arche.Lessons.Quivers.Forbidden
import Mathlib.Data.Fin.Tuple.Sort

/-! The connected graphs with a positive form: completed squares for three paths with a common end,
and the list. -/

namespace Arche.Lessons.Quivers.Dynkin

open Finset Graphs Forbidden

variable {I A : Type} [Fintype I] [Fintype A] {Γ : Quiv I A}

/-! ### Step 3: completed squares -/

/-- The identity of step 3 for a path with `p = m + 1` vertices and the values `x 1, …, x p`. The
index `i` of the text is `j + 1`. -/
lemma squares (x : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range m, (x (j + 1) ^ 2 - x (j + 1) * x (j + 2)) =
      ∑ j ∈ range m, ((j + 2 : ℝ) / (2 * (j + 1))) *
        (x (j + 1) - (j + 1 : ℝ) / (j + 2) * x (j + 2)) ^ 2 -
      (m : ℝ) / (2 * (m + 1)) * x (m + 1) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    have : (m : ℝ) + 2 ≠ 0 := by positivity
    have : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- The square with the number `j` for the path `k`. The path has the vertices `x 1, …, x p` with
`x i = line y k (p - i)`. -/
noncomputable def sq (n : Fin 3 → ℕ) (y : Option (Arm n) → ℝ) (k : Fin 3) (j : ℕ) : ℝ :=
  line y k (n k - j) - (j + 1 : ℝ) / (j + 2) * line y k (n k - (j + 1))

/-- The whole form is a sum of squares plus `(1/p + 1/q + 1/r - 1) z² / 2`. -/
lemma form_squares (n : Fin 3 → ℕ) (y : Option (Arm n) → ℝ) : form (starG n) y =
    ∑ k, ∑ j ∈ range (n k), ((j + 2 : ℝ) / (2 * (j + 1))) * sq n y k j ^ 2 +
      1 / 2 * (∑ k, 1 / ((n k : ℝ) + 1) - 1) * y none ^ 2 := by
  have h (k : Fin 3) : ∑ t ∈ range (n k), (line y k (t + 1) ^ 2 - line y k t * line y k (t + 1)) =
      ∑ j ∈ range (n k), ((j + 2 : ℝ) / (2 * (j + 1))) * sq n y k j ^ 2 -
        (n k : ℝ) / (2 * (n k + 1)) * y none ^ 2 := by
    have h1 := squares (fun i => line y k (n k + 1 - i)) (n k)
    have h2 : line y k (n k + 1 - (n k + 1)) = y none := by rw [Nat.sub_self]; rfl
    rw [h2] at h1
    rw [← sum_range_reflect]
    refine Eq.trans (sum_congr rfl fun j hj => ?_) (h1.trans ?_)
    · have := mem_range.1 hj
      rw [show n k - 1 - j + 1 = n k + 1 - (j + 1) by omega,
        show n k - 1 - j = n k + 1 - (j + 2) by omega]
      ring
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [sq, show n k + 1 - (j + 1) = n k - j by omega,
        show n k + 1 - (j + 2) = n k - (j + 1) by omega]
  rw [form_star, sum_congr rfl fun k _ => h k, sum_sub_distrib, ← sum_mul]
  have h3 : ∑ k, (n k : ℝ) / (2 * (n k + 1)) = 3 / 2 - 1 / 2 * ∑ k, 1 / ((n k : ℝ) + 1) := by
    rw [mul_sum, eq_sub_iff_add_eq, ← sum_add_distrib]
    have : ∀ k ∈ (univ : Finset (Fin 3)),
        (n k : ℝ) / (2 * (n k + 1)) + 1 / 2 * (1 / ((n k : ℝ) + 1)) = 1 / 2 := by
      intro k _
      have : (n k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [sum_congr rfl this]
    norm_num
  rw [h3]
  ring

/-- If `1/p + 1/q + 1/r > 1`, the form is positive on the real vectors. -/
lemma pos_of_lt (n : Fin 3 → ℕ) (h : 1 < ∑ k, 1 / ((n k : ℝ) + 1)) (y : Option (Arm n) → ℝ)
    (hy : y ≠ 0) : 0 < form (starG n) y := by
  have hs : ∀ k, ∀ j ∈ range (n k), 0 ≤ ((j + 2 : ℝ) / (2 * (j + 1))) * sq n y k j ^ 2 :=
    fun k j _ => by positivity
  have hs' : 0 ≤ ∑ k, ∑ j ∈ range (n k), ((j + 2 : ℝ) / (2 * (j + 1))) * sq n y k j ^ 2 :=
    sum_nonneg fun k _ => sum_nonneg (hs k)
  have hz : 0 ≤ 1 / 2 * (∑ k, 1 / ((n k : ℝ) + 1) - 1) * y none ^ 2 := by
    have : 0 < ∑ k, 1 / ((n k : ℝ) + 1) - 1 := by linarith
    positivity
  rw [form_squares]
  refine lt_of_le_of_ne (add_nonneg hs' hz) fun h0 => hy ?_
  -- all squares are `0`, and so is the value at the common vertex
  have h1 : 1 / 2 * (∑ k, 1 / ((n k : ℝ) + 1) - 1) * y none ^ 2 = 0 := by linarith
  have h2 : y none = 0 := by
    have : 1 / 2 * (∑ k, 1 / ((n k : ℝ) + 1) - 1) ≠ 0 := by
      have : 0 < ∑ k, 1 / ((n k : ℝ) + 1) - 1 := by linarith
      positivity
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_left this)
  have h3 : ∑ k, ∑ j ∈ range (n k), ((j + 2 : ℝ) / (2 * (j + 1))) * sq n y k j ^ 2 = 0 := by linarith
  have h4 k j (hj : j < n k) : sq n y k j = 0 := by
    have h5 := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg (hs k)).1 h3 k (mem_univ _)
    have h6 := (sum_eq_zero_iff_of_nonneg (hs k)).1 h5 j (mem_range.2 hj)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_left (by positivity))
  have h7 k : ∀ t ≤ n k, line y k t = 0 := by
    intro t
    induction t with
    | zero => exact fun _ => h2
    | succ t ih =>
      intro ht
      have := h4 k (n k - (t + 1)) (by omega)
      rw [sq, show n k - (n k - (t + 1)) = t + 1 by omega,
        show n k - (n k - (t + 1) + 1) = t by omega, ih (by omega), mul_zero, sub_zero] at this
      exact this
  funext i
  rcases i with _ | ⟨k, t⟩
  · exact h2
  · rw [← line_succ y]; exact h7 k _ t.2

/-- If `1/p + 1/q + 1/r ≤ 1`, one chooses the values such that the squares are `0`. With the value
`p q r` at the common vertex they are integers. -/
lemma nonpos_of_le (n : Fin 3 → ℕ) (h : ∑ k, 1 / ((n k : ℝ) + 1) ≤ 1) :
    ∃ y : Option (Arm n) → ℤ, y ≠ 0 ∧ form (starG n) y ≤ 0 := by
  let P : ℤ := (n 0 + 1) * (n 1 + 1) * (n 2 + 1)
  let o : Fin 3 → ℤ := ![(n 1 + 1) * (n 2 + 1), (n 0 + 1) * (n 2 + 1), (n 0 + 1) * (n 1 + 1)]
  have ho : ∀ k, o k * (n k + 1) = P := by
    intro k
    fin_cases k <;> simp [o, P] <;> ring
  let y : Option (Arm n) → ℤ
    | none => P
    | some a => o a.1 * (n a.1 - a.2)
  have hl k t (ht : t ≤ n k) : line (fun i => (y i : ℝ)) k t = o k * (n k + 1 - t) := by
    rcases t with _ | t
    · have := ho k
      simp only [line, y, Nat.cast_zero, sub_zero]
      exact_mod_cast this.symm
    · have : t < n k := ht
      simp only [line, y, this, dite_true]
      push_cast; ring
  refine ⟨y, fun h0 => ?_, ?_⟩
  · have : P = 0 := congrFun h0 none
    have : 0 < P := by positivity
    omega
  · have h1 : ((form (starG n) y : ℤ) : ℝ) = form (starG n) fun i => (y i : ℝ) := by
      unfold form; push_cast; rfl
    have h2 : form (starG n) (fun i => (y i : ℝ)) ≤ 0 := by
      rw [form_squares, sum_eq_zero, zero_add]
      · have := sq_nonneg (y none : ℝ)
        nlinarith
      · intro k _
        refine sum_eq_zero fun j hj => ?_
        have hj := mem_range.1 hj
        have : sq n (fun i => (y i : ℝ)) k j = 0 := by
          rw [sq, hl k _ (Nat.sub_le _ _), hl k _ (Nat.sub_le _ _), Nat.cast_sub hj.le,
            Nat.cast_sub hj]
          push_cast
          field_simp
          ring
        rw [this]; ring
    rw [← h1] at h2
    exact_mod_cast h2

/-- The solutions of `1/p + 1/q + 1/r > 1` with `p ≤ q ≤ r`. Here `a = p - 1` and so on. -/
lemma solve {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c)
    (h : 1 < 1 / ((a : ℝ) + 1) + 1 / ((b : ℝ) + 1) + 1 / ((c : ℝ) + 1)) :
    a = 0 ∨ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2 ∧ (c = 2 ∨ c = 3 ∨ c = 4)) := by
  have le {m l : ℕ} (hl : l ≤ m) : 1 / ((m : ℝ) + 1) ≤ 1 / ((l : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hl)
  by_contra hc
  by_cases ha : 2 ≤ a
  · have := le ha; have := le (ha.trans h1); have := le (ha.trans (h1.trans h2))
    norm_num at *; linarith
  obtain rfl : a = 1 := by omega
  by_cases hb : 3 ≤ b
  · have := le hb; have := le (hb.trans h2)
    norm_num at *; linarith
  obtain rfl : b = 2 := by omega
  have hc : 5 ≤ c := by omega
  have := le hc
  norm_num at *; linarith

/-! ### The theorem -/

/-- `Γ` is one of the graphs `A_n`, `D_n`, `E_6`, `E_7`, `E_8`. -/
def OnList {I A : Type} (Γ : Quiv I A) : Prop :=
  (∃ n, 1 ≤ n ∧ GIso Γ (path n)) ∨ (∃ n, 4 ≤ n ∧ GIso Γ (tri 2 2 (n - 2))) ∨
    GIso Γ (tri 2 3 3) ∨ GIso Γ (tri 2 3 4) ∨ GIso Γ (tri 2 3 5)

/-- A connected graph whose form is positive on the integer vectors is on the list. -/
theorem onList_of_pos (hc : Γ.Connected) (hp : ∀ x : I → ℤ, x ≠ 0 → 0 < form Γ x) : OnList Γ := by
  obtain ⟨m, hm⟩ := exists_star hc hp
  -- order the three paths by their lengths
  let σ := Tuple.sort m
  have hs := (star_perm m σ).trans hm
  have hmono : Monotone (m ∘ σ) := Tuple.monotone_sort m
  set n := m ∘ σ
  have h1 : 1 < ∑ k, 1 / ((n k : ℝ) + 1) := by
    by_contra h
    obtain ⟨y, hy, h'⟩ := nonpos_of_le n (not_lt.1 h)
    exact absurd (hs.symm.pos hp y hy) (not_lt.2 h')
  rw [Fin.sum_univ_three] at h1
  have h01 : n 0 ≤ n 1 := hmono (by decide)
  have h12 : n 1 ≤ n 2 := hmono (by decide)
  have hn : n = ![n 0, n 1, n 2] := by funext k; fin_cases k <;> rfl
  rcases solve h01 h12 h1 with h | ⟨h, h'⟩ | ⟨h, h', h''⟩
  · exact .inl ⟨_, by omega, hs.symm.trans (star_path n h)⟩
  · by_cases h2 : n 2 = 0
    · omega
    refine .inr (.inl ⟨n 2 + 3, by omega, ?_⟩)
    rw [hn, h, h'] at hs
    exact hs.symm
  · rw [hn, h, h'] at hs
    rcases h'' with h2 | h2 | h2 <;> rw [h2] at hs
    · exact .inr (.inr (.inl hs.symm))
    · exact .inr (.inr (.inr (.inl hs.symm)))
    · exact .inr (.inr (.inr (.inr hs.symm)))

omit [Fintype I] [Fintype A] in
lemma OnList.exists_star (h : OnList Γ) :
    ∃ n : Fin 3 → ℕ, GIso (starG n) Γ ∧ 1 < ∑ k, 1 / ((n k : ℝ) + 1) := by
  rcases h with ⟨n, hn, h⟩ | ⟨n, hn, h⟩ | h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 0 + m + 1 := ⟨n - 1, by omega⟩
    refine ⟨_, (star_path ![0, 0, m] rfl).trans h.symm, ?_⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val, Nat.cast_zero, zero_add, div_one]
    have : (0 : ℝ) < 1 / (m + 1) := by positivity
    linarith
  · refine ⟨_, h.symm, ?_⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    have : (0 : ℝ) < 1 / (((n - 2 - 1 : ℕ) : ℝ) + 1) := by positivity
    norm_num at *; linarith
  all_goals
    refine ⟨_, h.symm, ?_⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    norm_num

/-- The form of a graph on the list is positive on the real vectors. -/
theorem pos_of_onList (h : OnList Γ) (x : I → ℝ) (hx : x ≠ 0) : 0 < form Γ x := by
  obtain ⟨n, h1, h2⟩ := h.exists_star
  exact h1.pos (pos_of_lt n h2) x hx

/-- Certifies `ring.quivers.dynkin.proof`: for a connected finite graph, where loops and several
edges are admitted, the form is positive on the real vectors different from `0` if and only if the
graph is one of `A_n`, `D_n`, `E_6`, `E_7`, `E_8`. -/
theorem dynkin (hc : Γ.Connected) : (∀ x : I → ℝ, x ≠ 0 → 0 < form Γ x) ↔ OnList Γ := by
  refine ⟨fun h => onList_of_pos hc fun x hx => ?_, pos_of_onList⟩
  have h1 : ((form Γ x : ℤ) : ℝ) = form Γ fun i => (x i : ℝ) := by
    unfold form; push_cast; rfl
  have h2 := h (fun i => (x i : ℝ)) fun h0 => hx (funext fun i => by
    have := congrFun h0 i
    simpa using this)
  rw [← h1] at h2
  exact_mod_cast h2

end Arche.Lessons.Quivers.Dynkin
