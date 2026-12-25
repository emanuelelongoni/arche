import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.GCD

set_option autoImplicit false

namespace Arche.Developments.ForcedToShare.Claim6

open Module Submodule

/-!
Certificate for the claim `m6` of `dev.lin.dimension.meeting.forced-to-share`, stated in the problem
"Two drummers".

The sum `Per p ⊔ Per q` has dimension `p + q - gcd p q`. That one entry less is not enough follows by
counting dimensions. That `p + q - gcd p q` entries are enough follows from a chain of subspaces: let
`Van E m` be the sequences of `E` whose first `m` entries are 0. As `E` is closed under leaving out
the first entry, `Van E m` gets strictly smaller with `m` until it is `{0}`.
-/

/-- The space of the real sequences with `a (n + p) = a n` for all `n`. -/
def Per (p : ℕ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {a | ∀ n, a (n + p) = a n}
  add_mem' ha hb n := by simp [ha n, hb n]
  zero_mem' _ := rfl
  smul_mem' c a ha n := by simp [ha n]

theorem mem_per {p : ℕ} {a : ℕ → ℝ} : a ∈ Per p ↔ ∀ n, a (n + p) = a n := Iff.rfl

theorem add_mul_period {α : Type*} {p : ℕ} {a : ℕ → α} (h : ∀ n, a (n + p) = a n) (n k : ℕ) :
    a (n + p * k) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

/-- A sequence of period `p` is decided by its first `p` entries, and these are arbitrary. -/
noncomputable def perEquiv (p : ℕ) (hp : 1 ≤ p) : Per p ≃ₗ[ℝ] (Fin p → ℝ) where
  toFun a i := a.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun n => c ⟨n % p, Nat.mod_lt _ hp⟩, fun n => by simp⟩
  left_inv a := by
    ext n
    change a.1 (n % p) = a.1 n
    conv_rhs => rw [← Nat.mod_add_div n p]
    exact (add_mul_period a.2 _ _).symm
  right_inv c := by
    ext i
    simp [Nat.mod_eq_of_lt i.2]

theorem finrank_per (p : ℕ) (hp : 1 ≤ p) : finrank ℝ (Per p) = p := by
  rw [(perEquiv p hp).finrank_eq, finrank_fin_fun]

theorem finite_per (p : ℕ) (hp : 1 ≤ p) : FiniteDimensional ℝ (Per p) :=
  (perEquiv p hp).symm.finiteDimensional

/-- The sequences with the periods `p` and `q` are those with the period `gcd p q`. -/
theorem per_inf_per (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : Per p ⊓ Per q = Per (p.gcd q) := by
  apply le_antisymm
  · rintro a ⟨ha, hb⟩ n
    obtain ⟨k, l, h⟩ : ∃ k l : ℕ, p.gcd q + p * k = q * l := by
      -- Bézout, with the coefficients moved to the right signs
      have hbz := Nat.gcd_eq_gcd_ab p q
      set u := p.gcdA q
      set v := p.gcdB q
      refine ⟨(q * |u| + q * |v| - u).toNat, (p * |u| + p * |v| + v).toNat, ?_⟩
      have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
      have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
      have h1 : 0 ≤ (q : ℤ) * |u| + q * |v| - u := by
        nlinarith [le_abs_self u, abs_nonneg u, abs_nonneg v]
      have h2 : 0 ≤ (p : ℤ) * |u| + p * |v| + v := by
        nlinarith [neg_abs_le v, abs_nonneg u, abs_nonneg v]
      zify
      rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, hbz]
      ring
    calc a (n + p.gcd q) = a (n + p.gcd q + p * k) := (add_mul_period ha _ _).symm
      _ = a (n + q * l) := by rw [Nat.add_assoc, h]
      _ = a n := add_mul_period hb _ _
  · intro a ha
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left p q
    obtain ⟨l, hl⟩ := Nat.gcd_dvd_right p q
    refine ⟨fun n => ?_, fun n => ?_⟩
    · conv_lhs => rw [hk]
      exact add_mul_period ha n k
    · conv_lhs => rw [hl]
      exact add_mul_period ha n l

theorem finrank_sum (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    finrank ℝ (Per p ⊔ Per q : Submodule ℝ (ℕ → ℝ)) = p + q - p.gcd q := by
  have := finite_per p hp
  have := finite_per q hq
  have h := finrank_sup_add_finrank_inf_eq (Per p) (Per q)
  rw [per_inf_per p q hp hq, finrank_per p hp, finrank_per q hq,
    finrank_per _ (Nat.gcd_pos_of_pos_left q hp)] at h
  omega

/-- The sequences of `E` whose first `m` entries are 0. -/
def Van (E : Submodule ℝ (ℕ → ℝ)) (m : ℕ) : Submodule ℝ (ℕ → ℝ) where
  carrier := {s | s ∈ E ∧ ∀ i < m, s i = 0}
  add_mem' ha hb := ⟨E.add_mem ha.1 hb.1, fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨E.zero_mem, fun _ _ => rfl⟩
  smul_mem' c a ha := ⟨E.smul_mem c ha.1, fun i hi => by simp [ha.2 i hi]⟩

/-- If `E` is closed under leaving out the first entry and has finite dimension `N`, then a sequence
of `E` whose first `N` entries are 0 is 0. -/
theorem van_eq_bot (E : Submodule ℝ (ℕ → ℝ)) [FiniteDimensional ℝ E]
    (hE : ∀ s ∈ E, (fun n => s (n + 1)) ∈ E) : Van E (finrank ℝ E) = ⊥ := by
  have hle : ∀ m, Van E (m + 1) ≤ Van E m := fun m s hs => ⟨hs.1, fun i hi => hs.2 i (by omega)⟩
  have hfin : ∀ m, FiniteDimensional ℝ (Van E m) := fun m =>
    finiteDimensional_of_le (fun s hs => hs.1 : Van E m ≤ E)
  -- if nothing is lost in one step, then nothing is left
  have stop : ∀ m, Van E (m + 1) = Van E m → Van E m = ⊥ := by
    intro m h
    have hs : ∀ n, ∀ s ∈ Van E m, s n = 0 := by
      intro n
      induction n with
      | zero =>
        intro s hs
        rw [← h] at hs
        exact hs.2 0 (by omega)
      | succ n ih =>
        intro s hs
        rw [← h] at hs
        exact ih (fun n => s (n + 1)) ⟨hE s hs.1, fun i hi => hs.2 (i + 1) (by omega)⟩
    rw [eq_bot_iff]
    intro s hs'
    rw [mem_bot]
    funext n
    exact hs n s hs'
  have key : ∀ m, Van E m = ⊥ ∨ finrank ℝ (Van E m) + m ≤ finrank ℝ E := by
    intro m
    induction m with
    | zero => exact Or.inr (finrank_mono (fun s hs => hs.1 : Van E 0 ≤ E))
    | succ m ih =>
      by_cases h : Van E (m + 1) = Van E m
      · exact Or.inl (h.trans (stop m h))
      · have hlt := finrank_lt_finrank_of_lt (lt_of_le_of_ne (hle m) h)
        rcases ih with h0 | h1
        · exact Or.inl (eq_bot_iff.2 (h0 ▸ hle m))
        · exact Or.inr (by omega)
  rcases key (finrank ℝ E) with h | h
  · exact h
  · exact finrank_eq_zero.1 (by omega)

/-- Real sequences of the periods `p` and `q` that agree in the first `p + q - gcd p q` entries are
equal. -/
theorem enough_real {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a b : ℕ → ℝ} (ha : a ∈ Per p)
    (hb : b ∈ Per q) (h : ∀ i < p + q - p.gcd q, a i = b i) : a = b := by
  have := finite_per p hp
  have := finite_per q hq
  have hE : ∀ s ∈ Per p ⊔ Per q, (fun n => s (n + 1)) ∈ Per p ⊔ Per q := by
    intro s hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.1 hs
    refine mem_sup.2 ⟨fun n => x (n + 1), fun n => ?_, fun n => y (n + 1), fun n => ?_, rfl⟩
    · change x (n + p + 1) = x (n + 1)
      rw [Nat.add_right_comm]; exact hx _
    · change y (n + q + 1) = y (n + 1)
      rw [Nat.add_right_comm]; exact hy _
  have hm : a - b ∈ Van (Per p ⊔ Per q) (finrank ℝ (Per p ⊔ Per q : Submodule ℝ (ℕ → ℝ))) := by
    refine ⟨sub_mem (mem_sup_left ha) (mem_sup_right hb), fun i hi => ?_⟩
    rw [finrank_sum p q hp hq] at hi
    simp [h i hi]
  rw [van_eq_bot _ hE, mem_bot] at hm
  exact sub_eq_zero.1 hm

/-- The same for sequences with values in any set. -/
theorem enough {α : Type*} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a b : ℕ → α}
    (ha : ∀ n, a (n + p) = a n) (hb : ∀ n, b (n + q) = b n)
    (h : ∀ i < p + q - p.gcd q, a i = b i) : a = b := by
  classical
  funext n
  let f : α → ℝ := fun x => if x = a n then 1 else 0
  have := congrFun (enough_real hp hq (a := fun i => f (a i)) (b := fun i => f (b i))
    (fun i => congrArg f (ha i)) (fun i => congrArg f (hb i)) fun i hi => congrArg f (h i hi)) n
  by_contra hne
  simp [f, Ne.symm hne] at this

/-- With fewer than `p + q - gcd p q` entries there are different sequences that agree. -/
theorem not_enough {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {m : ℕ} (hm : m < p + q - p.gcd q) :
    ∃ a ∈ Per p, ∃ b ∈ Per q, a ≠ b ∧ ∀ i < m, a i = b i := by
  have := finite_per p hp
  have := finite_per q hq
  let r : (Per p ⊔ Per q : Submodule ℝ (ℕ → ℝ)) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun s i => s.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨s, hs, h0⟩ := exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := r) (by
      rw [finrank_fin_fun, finrank_sum p q hp hq]; exact hm))
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_sup.1 s.2
  refine ⟨x, hx, -y, neg_mem hy, fun e => h0 (Subtype.ext ?_), fun i hi => ?_⟩
  · rw [← hxy, e]; simp
  · have h1 : s.1 i = 0 := congrFun (LinearMap.mem_ker.1 hs) ⟨i, hi⟩
    rw [← hxy] at h1
    exact eq_neg_of_add_eq_zero_left h1

/-- The claim `m6`. -/
theorem certificate :
    -- the periods 4 and 6: the four dimensions
    (finrank ℝ (Per 4) = 4 ∧ finrank ℝ (Per 6) = 6 ∧ Per 4 ⊓ Per 6 = Per 2 ∧
      finrank ℝ (Per 4 ⊓ Per 6 : Submodule ℝ (ℕ → ℝ)) = 2 ∧
      finrank ℝ (Per 4 ⊔ Per 6 : Submodule ℝ (ℕ → ℝ)) = 8) ∧
    -- 7 entries are not enough
    (∃ a ∈ Per 4, ∃ b ∈ Per 6, a ≠ b ∧ ∀ i < 7, a i = b i) ∧
    -- 8 entries are enough
    (∀ a ∈ Per 4, ∀ b ∈ Per 6, (∀ i < 8, a i = b i) → a = b) ∧
    -- in general `p + q - d` entries are enough, for sequences with values in any set
    (∀ (α : Type*) (p q : ℕ), 1 ≤ p → 1 ≤ q → ∀ a b : ℕ → α, (∀ n, a (n + p) = a n) →
      (∀ n, b (n + q) = b n) → (∀ i < p + q - p.gcd q, a i = b i) → a = b) ∧
    -- and `p + q - d - 1` entries are not enough, for any `p` and `q`
    (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → ∃ a b : ℕ → ℝ, (∀ n, a (n + p) = a n) ∧
      (∀ n, b (n + q) = b n) ∧ a ≠ b ∧ ∀ i < p + q - p.gcd q - 1, a i = b i) := by
  have h2 : Per 4 ⊓ Per 6 = Per 2 := per_inf_per 4 6 (by omega) (by omega)
  refine ⟨⟨finrank_per 4 (by omega), finrank_per 6 (by omega), h2, ?_,
    finrank_sum 4 6 (by omega) (by omega)⟩, not_enough (by omega) (by omega) (by decide),
    fun a ha b hb h => enough_real (by omega) (by omega) ha hb h,
    fun α p q hp hq a b ha hb h => enough hp hq ha hb h, fun p q hp hq => ?_⟩
  · rw [h2, finrank_per 2 (by omega)]
  · have hd : p.gcd q ≤ p := Nat.gcd_le_left q hp
    obtain ⟨a, ha, b, hb, hne, h⟩ := not_enough hp hq (m := p + q - p.gcd q - 1) (by omega)
    exact ⟨a, b, ha, hb, hne, h⟩

end Arche.Developments.ForcedToShare.Claim6
