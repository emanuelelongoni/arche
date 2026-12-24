import Arche.Lessons.Incidence.Plunnecke
import Arche.Lessons.Sumsets.Bogolyubov
import Arche.Lessons.Sumsets.Bohr
import Arche.Lessons.Sumsets.Model

/-! Long progressions in 2A-2A for a set A of integers with few sums. -/

noncomputable section
open Finset
open scoped Pointwise
namespace Arche.Lessons.Sumsets.Progressions

/-- The property of the map φ for sums with eight members. -/
def Respects {p : ℕ} (A' : Finset ℤ) (φ : ℤ → ZMod p) : Prop :=
  ∀ a a' : Fin 8 → ℤ, (∀ i, a i ∈ A') → (∀ i, a' i ∈ A') →
    (∑ i, a i = ∑ i, a' i ↔ ∑ i, φ (a i) = ∑ i, φ (a' i))

/-- Step 1. A dense model modulo a prime. -/
lemma dense_model (A : Finset ℤ) (ne : A.Nonempty) (K : ℝ) (hK : 1 ≤ K)
    (h : (#(A + A) : ℝ) ≤ K * #A) :
    ∃ p : ℕ, p.Prime ∧ #A ≤ p ∧ ∃ A' ⊆ A, A'.Nonempty ∧ ∃ φ : ℤ → ZMod p,
      Respects A' φ ∧ (p : ℝ) / (16 * K ^ 16) ≤ #(A'.image φ) := by
  have pA : (0 : ℝ) < #A := by exact_mod_cast ne.card_pos
  have pK : 0 < K := by linarith
  let M := #(8 • A - 8 • A)
  have up : (M : ℝ) ≤ K ^ 16 * #A := Incidence.Plunnecke.bound A A ne ne h 8 8
  have low : #A ≤ M := by
    have e : #A ≤ #(8 • A) := by
      rw [succ_nsmul]; exact card_le_card_add_left (ne.nsmul)
    exact e.trans (card_le_card_sub_right ne.nsmul)
  have M0 : M ≠ 0 := by have := ne.card_pos; omega
  obtain ⟨p, pr, p1, p2⟩ := Nat.exists_prime_lt_and_le_two_mul M M0
  obtain ⟨A', sub, size, φ, main, inj⟩ := Model.model 8 (by norm_num) A ne p p1.le
  have ps : (0 : ℝ) < #A' := lt_of_lt_of_le (by positivity) size
  refine ⟨p, pr, by omega, A', sub, card_pos.mp (by exact_mod_cast ps), φ, main, ?_⟩
  rw [card_image_of_injOn inj, div_le_iff₀ (by positivity)]
  have p2' : (p : ℝ) ≤ 2 * M := by exact_mod_cast p2
  push_cast at size
  have : (#A : ℝ) ≤ 8 * #A' := by linarith
  calc (p : ℝ) ≤ 2 * (K ^ 16 * #A) := by linarith
    _ ≤ 2 * (K ^ 16 * (8 * #A')) := by gcongr
    _ = _ := by ring

/-- Step 2. A progression in the model. -/
lemma model_progression (p : ℕ) (pr : p.Prime) (T : Finset (ZMod p)) (n : ℕ) (n1 : 1 ≤ n)
    (np : n ≤ p) (K : ℝ) (hK : 1 ≤ K) (dense : (p : ℝ) / (16 * K ^ 16) ≤ #T) :
    ∃ q₀ : ZMod p, q₀ ≠ 0 ∧ ∃ l : ℕ,
      1 / 4 * ((n : ℝ) ^ (1 / (256 * K ^ 32)) - 1) ≤ 2 * l + 1 ∧
      ∀ j : ℤ, -l ≤ j → j ≤ l →
        ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T, (j : ZMod p) * q₀ = a + b - c - d := by
  have : NeZero p := ⟨pr.ne_zero⟩
  have pp : (0 : ℝ) < p := by exact_mod_cast pr.pos
  have pK : 0 < K := by linarith
  have pT : (0 : ℝ) < #T := lt_of_lt_of_le (by positivity) dense
  obtain ⟨Γ, one, le, hΓ⟩ := Bogolyubov.bogolyubov.{0}.2 p T (card_pos.mp (by exact_mod_cast pT))
  obtain ⟨-, -, b⟩ := Bohr.bohr_sets p Γ (card_pos.mp one) (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨q₀, nz, l, -, mem, long⟩ := b pr
  refine ⟨q₀, nz, l, le_trans ?_ long, fun j j0 j1 => hΓ _ (mem j j0 j1)⟩
  have pk : (0 : ℝ) < #Γ := by exact_mod_cast one
  have k : (#Γ : ℝ) ≤ 256 * K ^ 32 := by
    refine le.trans ?_
    have α : 1 / (16 * K ^ 16) ≤ (#T : ℝ) / p := by
      rw [le_div_iff₀ pp]; convert dense using 1; ring
    calc 1 / ((#T : ℝ) / p) ^ 2 ≤ 1 / (1 / (16 * K ^ 16)) ^ 2 := by gcongr
      _ = _ := by field_simp; norm_num
  have β : 1 / (256 * K ^ 32) ≤ 1 / (#Γ : ℝ) := one_div_le_one_div_of_le pk k
  have pow : (n : ℝ) ^ (1 / (256 * K ^ 32)) ≤ (p : ℝ) ^ (1 / (#Γ : ℝ)) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast n1) β).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast np) (by positivity))
  linarith

/-- Adding six times one element: φ also respects sums with two members. -/
lemma two {p : ℕ} {A' : Finset ℤ} {φ : ℤ → ZMod p} (h : Respects A' φ) {a b c d : ℤ}
    (ha : a ∈ A') (hb : b ∈ A') (hc : c ∈ A') (hd : d ∈ A') :
    a + b = c + d ↔ φ a + φ b = φ c + φ d := by
  have := h ![a, b, a, a, a, a, a, a] ![c, d, a, a, a, a, a, a]
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_succ, ← add_assoc] using this

/-- A sequence with z(j+1)+z(j-1)=2z(j) and z(0)=0 is z(j)=jz(1). -/
lemma linear (z : ℤ → ℤ) (l : ℕ) (hz : z 0 = 0)
    (step : ∀ j : ℤ, -l < j → j < l → z (j + 1) + z (j - 1) = 2 * z j) (j : ℤ)
    (j0 : -l ≤ j) (j1 : j ≤ l) (l1 : 1 ≤ l) : z j = j * z 1 := by
  have up : ∀ n : ℕ, n + 1 ≤ l → z n = n * z 1 ∧ z (n + 1) = (n + 1) * z 1 := by
    intro n
    induction n with
    | zero => intro _; simp [hz]
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have := step (n + 1) (by omega) (by omega)
      rw [add_sub_cancel_right, h1, h2] at this
      push_cast
      exact ⟨h2, by linarith⟩
  have down : ∀ n : ℕ, n + 1 ≤ l → z (-n) = -n * z 1 ∧ z (-n - 1) = (-n - 1) * z 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      have := step 0 (by omega) (by omega)
      norm_num [hz] at this ⊢
      linarith
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have := step (-n - 1) (by omega) (by omega)
      rw [sub_add_cancel, h1, h2] at this
      push_cast
      rw [show -((n : ℤ) + 1) = -n - 1 by ring]
      exact ⟨h2, by linarith⟩
  rcases le_total 0 j with s | s
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le s
    rcases n with _ | n
    · simp [hz]
    · have := (up n (by omega)).2
      push_cast; exact this
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr s)
    obtain rfl : j = -n := by omega
    rcases n with _ | n
    · simp [hz]
    · have := (down n (by omega)).2
      rw [show -(((n + 1 : ℕ)) : ℤ) = -n - 1 by push_cast; ring]; exact this

/-- Step 3. The progression is carried back to the integers. -/
lemma carry_back (p : ℕ) (A' : Finset ℤ) (ne : A'.Nonempty) (φ : ℤ → ZMod p) (h : Respects A' φ)
    (q₀ : ZMod p) (nz : q₀ ≠ 0) (l : ℕ)
    (prog : ∀ j : ℤ, -l ≤ j → j ≤ l → ∃ a ∈ A'.image φ, ∃ b ∈ A'.image φ, ∃ c ∈ A'.image φ,
      ∃ d ∈ A'.image φ, (j : ZMod p) * q₀ = a + b - c - d) :
    ∃ q : ℤ, 1 ≤ q ∧ ∀ j : ℤ, -l ≤ j → j ≤ l →
      ∃ a ∈ A', ∃ b ∈ A', ∃ c ∈ A', ∃ d ∈ A', j * q = a + b - c - d := by
  rcases Nat.eq_zero_or_pos l with rfl | l1
  · obtain ⟨x, hx⟩ := ne
    exact ⟨1, le_rfl, fun j j0 j1 => ⟨x, hx, x, hx, x, hx, x, hx, by
      have : j = 0 := by omega
      rw [this]; ring⟩⟩
  have lift : ∀ j : ℤ, ∃ a b c d : ℤ, -l ≤ j → j ≤ l →
      a ∈ A' ∧ b ∈ A' ∧ c ∈ A' ∧ d ∈ A' ∧ (j : ZMod p) * q₀ = φ a + φ b - φ c - φ d := by
    intro j
    by_cases r : -(l : ℤ) ≤ j ∧ j ≤ l
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, e⟩ := prog j r.1 r.2
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      obtain ⟨c, hc', rfl⟩ := mem_image.mp hc
      obtain ⟨d, hd', rfl⟩ := mem_image.mp hd
      exact ⟨a, b, c, d, fun _ _ => ⟨ha', hb', hc', hd', e⟩⟩
    · exact ⟨0, 0, 0, 0, fun u v => absurd ⟨u, v⟩ r⟩
  choose a b c d H using lift
  let z (j : ℤ) := a j + b j - c j - d j
  have z0 : z 0 = 0 := by
    obtain ⟨ha, hb, hc, hd, e⟩ := H 0 (by omega) (by omega)
    have := (two h ha hb hc hd).mpr (by
      rw [Int.cast_zero, zero_mul] at e
      linear_combination -e)
    simp only [z]; linarith
  have step : ∀ j : ℤ, -l < j → j < l → z (j + 1) + z (j - 1) = 2 * z j := by
    intro j j0 j1
    obtain ⟨ha, hb, hc, hd, e⟩ := H j (by omega) (by omega)
    obtain ⟨ha1, hb1, hc1, hd1, e1⟩ := H (j + 1) (by omega) (by omega)
    obtain ⟨ha2, hb2, hc2, hd2, e2⟩ := H (j - 1) (by omega) (by omega)
    have := h ![a (j + 1), b (j + 1), a (j - 1), b (j - 1), c j, c j, d j, d j]
      ![c (j + 1), d (j + 1), c (j - 1), d (j - 1), a j, a j, b j, b j]
      (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
    simp only [Fin.sum_univ_eight, Matrix.cons_val] at this
    have eq := this.mpr (by
      push_cast at e1 e2
      linear_combination 2 * e - e1 - e2)
    simp only [z]; linarith
  have lin (j : ℤ) (j0 : -l ≤ j) (j1 : j ≤ l) := linear z l z0 step j j0 j1 l1
  have z1 : z 1 ≠ 0 := by
    intro e
    obtain ⟨ha, hb, hc, hd, e1⟩ := H 1 (by omega) (by omega)
    have := (two h ha hb hc hd).mp (by simp only [z] at e; linarith)
    refine nz ?_
    rw [Int.cast_one, one_mul] at e1
    rw [e1]; linear_combination this
  refine ⟨|z 1|, Int.one_le_abs z1, fun j j0 j1 => ?_⟩
  obtain ⟨i, i0, i1, e⟩ : ∃ i : ℤ, -l ≤ i ∧ i ≤ l ∧ j * |z 1| = z i := by
    rcases abs_choice (z 1) with s | s
    · exact ⟨j, j0, j1, by rw [s, lin j j0 j1]⟩
    · exact ⟨-j, by omega, by omega, by rw [s, lin (-j) (by omega) (by omega)]; ring⟩
  obtain ⟨ha, hb, hc, hd, -⟩ := H i i0 i1
  exact ⟨_, ha, _, hb, _, hc, _, hd, e⟩

/-- nt.sumsets.progressions.proof -/
theorem progressions (K : ℝ) (hK : 1 ≤ K) (A : Finset ℤ) (ne : A.Nonempty)
    (h : (#(A + A) : ℝ) ≤ K * #A) :
    ∃ q : ℤ, 1 ≤ q ∧ ∃ l : ℕ,
      (∀ j : ℤ, -l ≤ j → j ≤ l →
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, j * q = a + b - c - d) ∧
      1 / 4 * ((#A : ℝ) ^ (1 / (256 * K ^ 32)) - 1) ≤ 2 * l + 1 := by
  obtain ⟨p, pr, Ap, A', sub, ne', φ, resp, dense⟩ := dense_model A ne K hK h
  obtain ⟨q₀, nz, l, long, prog⟩ :=
    model_progression p pr (A'.image φ) #A ne.card_pos Ap K hK dense
  obtain ⟨q, q1, hq⟩ := carry_back p A' ne' φ resp q₀ nz l prog
  refine ⟨q, q1, l, fun j j0 j1 => ?_, long⟩
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e⟩ := hq j j0 j1
  exact ⟨a, sub ha, b, sub hb, c, sub hc, d, sub hd, e⟩
end Arche.Lessons.Sumsets.Progressions
