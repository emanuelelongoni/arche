import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! Circuits as lists of binary gates, and Shannon's two bounds. -/

namespace Arche.Lessons.LowerBounds.Shannon

/-- An input: `n` bits. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- A gate that is put behind `s` gates: a function of two bits and two entries of the list
`x_1, …, x_n, g_1, …, g_s`, which may be equal. -/
abbrev Gate (n s : ℕ) := (Bool → Bool → Bool) × (Fin n ⊕ Fin s) × (Fin n ⊕ Fin s)

/-- A circuit is a list of gates, each of which refers to variables and to earlier gates. The
index is the number of the gates. An earlier gate may be used any number of times. -/
inductive Circuit (n : ℕ) : ℕ → Type
  | nil : Circuit n 0
  | snoc {s : ℕ} (c : Circuit n s) (g : Gate n s) : Circuit n (s + 1)

variable {n : ℕ}

/-- The values of all gates at the input `x`. -/
def Circuit.val : {s : ℕ} → Circuit n s → Cube n → Fin s → Bool
  | _, .nil, _ => Fin.elim0
  | _, .snoc c g, x =>
      Fin.snoc (α := fun _ => Bool) (c.val x)
        (g.1 (Sum.elim x (c.val x) g.2.1) (Sum.elim x (c.val x) g.2.2))

/-- The circuit computes the function given by its last gate. -/
def Circuit.Computes {s : ℕ} (c : Circuit n (s + 1)) (f : Cube n → Bool) : Prop :=
  ∀ x, c.val x (Fin.last s) = f x

/-- `f` is computed by a circuit with exactly `s` gates, `s ≥ 1`. -/
def HasCircuit (f : Cube n → Bool) (s : ℕ) : Prop :=
  ∃ r, s = r + 1 ∧ ∃ c : Circuit n (r + 1), c.Computes f

/-! ### Two circuits one after the other -/

def Gate.shift (a : ℕ) {s : ℕ} (g : Gate n s) : Gate n (a + s) :=
  (g.1, g.2.1.map id (Fin.natAdd a), g.2.2.map id (Fin.natAdd a))

def Circuit.append {a : ℕ} (d : Circuit n a) : {b : ℕ} → Circuit n b → Circuit n (a + b)
  | _, .nil => d
  | _, .snoc c g => .snoc (d.append c) (g.shift a)

theorem elim_shift {a b : ℕ} (x : Cube n) (v : Fin (a + b) → Bool) (w : Fin b → Bool)
    (h : ∀ j, v (Fin.natAdd a j) = w j) (u : Fin n ⊕ Fin b) :
    Sum.elim x v (u.map id (Fin.natAdd a)) = Sum.elim x w u := by
  cases u <;> simp [h]

theorem val_append_right {a b : ℕ} (d : Circuit n a) (c : Circuit n b) (x : Cube n) (j : Fin b) :
    (d.append c).val x (Fin.natAdd a j) = c.val x j := by
  induction c with
  | nil => exact j.elim0
  | @snoc s c g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change Fin.snoc (α := fun _ => Bool) _ _ (Fin.last (a + s)) = Fin.snoc (α := fun _ => Bool) _ _ (Fin.last s)
      rw [Fin.snoc_last, Fin.snoc_last]
      simp only [Gate.shift]
      rw [elim_shift x _ _ ih, elim_shift x _ _ ih]
    · change Fin.snoc (α := fun _ => Bool) _ _ (Fin.castSucc (Fin.natAdd a j)) = Fin.snoc (α := fun _ => Bool) _ _ (Fin.castSucc j)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ih]

theorem val_append_left {a b : ℕ} (d : Circuit n a) (c : Circuit n b) (x : Cube n) (j : Fin a) :
    (d.append c).val x (Fin.castAdd b j) = d.val x j := by
  induction c with
  | nil => rfl
  | @snoc s c g ih =>
    change Fin.snoc (α := fun _ => Bool) _ _ (Fin.castSucc (Fin.castAdd s j)) = _
    rw [Fin.snoc_castSucc, ih]

/-! ### Step 1: the number of circuits -/

def snocEquiv (n s : ℕ) : Circuit n (s + 1) ≃ Circuit n s × Gate n s where
  toFun c := match c with | .snoc c g => (c, g)
  invFun p := .snoc p.1 p.2
  left_inv c := by cases c; rfl
  right_inv _ := rfl

def nilEquiv (n : ℕ) : Circuit n 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .nil
  left_inv c := by cases c; rfl
  right_inv _ := rfl

instance circuitFintype (n : ℕ) : (s : ℕ) → Fintype (Circuit n s)
  | 0 => Fintype.ofEquiv _ (nilEquiv n).symm
  | s + 1 => letI := circuitFintype n s; Fintype.ofEquiv _ (snocEquiv n s).symm

theorem card_circuit_le (n S s : ℕ) (h : s ≤ S) :
    Fintype.card (Circuit n s) ≤ (16 * (n + S) ^ 2) ^ s := by
  induction s with
  | zero => rw [Fintype.card_congr (nilEquiv n)]; simp
  | succ s ih =>
    rw [Fintype.card_congr (snocEquiv n s), Fintype.card_prod, pow_succ]
    refine Nat.mul_le_mul (ih (by omega)) ?_
    have : Fintype.card (Gate n s) = 16 * (n + s) ^ 2 := by
      simp only [Gate, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      have : Fintype.card (Bool → Bool → Bool) = 16 := by simp
      rw [this]; ring
    rw [this]
    gcongr
    omega

/-- A circuit with unused gates, to be put in front. -/
def dummy (i : Fin n) : (k : ℕ) → Circuit n k
  | 0 => .nil
  | k + 1 => .snoc (dummy i k) (fun u _ => u, .inl i, .inl i)

theorem pad (hn : 1 ≤ n) {f : Cube n → Bool} {s S : ℕ} (h : HasCircuit f s) (hs : s ≤ S) :
    HasCircuit f S := by
  obtain ⟨r, rfl, c, hc⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact ⟨k + r, by omega, (dummy ⟨0, hn⟩ k).append c, fun x =>
    (val_append_right (dummy ⟨0, hn⟩ k) c x (Fin.last r)).trans (hc x)⟩

theorem count (hn : 1 ≤ n) (S : ℕ) :
    {f : Cube n → Bool | ∃ s ≤ S, HasCircuit f s}.ncard ≤ (16 * (n + S) ^ 2) ^ S := by
  obtain _ | S := S
  · have : {f : Cube n → Bool | ∃ s ≤ 0, HasCircuit f s} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨s, hs, r, hr, -⟩
      omega
    rw [this]; simp
  · let F : Circuit n (S + 1) → Cube n → Bool := fun c x => c.val x (Fin.last S)
    have hsub : {f : Cube n → Bool | ∃ s ≤ S + 1, HasCircuit f s} ⊆ F '' Set.univ := by
      rintro f ⟨s, hs, h⟩
      obtain ⟨r, hr, c, hc⟩ := pad hn h hs
      obtain rfl : S = r := by omega
      exact ⟨c, trivial, funext hc⟩
    calc _ ≤ (F '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set (Circuit n (S + 1))).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card (Circuit n (S + 1)) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ ≤ _ := card_circuit_le n (S + 1) (S + 1) le_rfl

/-! ### Step 2: part (a) -/

/-- `n ≤ 2^(n-2) (1 - 1/n)`, by induction from `n = 5`. -/
theorem growth (n : ℕ) (hn : 5 ≤ n) : (n : ℝ) ≤ 2 ^ (n - 2) * (1 - 1 / n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have e : n + 1 - 2 = (n - 2) + 1 := by omega
    have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 : ℝ) / (n + 1 : ℕ) ≤ 1 / n := by
      apply one_div_le_one_div_of_le (by linarith); push_cast; linarith
    rw [e, pow_succ]
    have hp : (0 : ℝ) < 2 ^ (n - 2) := by positivity
    have := mul_le_mul_of_nonneg_left h1 hp.le
    push_cast at *
    nlinarith

theorem partA (hn : 5 ≤ n) :
    {f : Cube n → Bool | ∃ s : ℕ, (s : ℝ) ≤ 2 ^ n / (4 * n) ∧ HasCircuit f s}.ncard
      ≤ 2 ^ 2 ^ (n - 1) := by
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set S := ⌊(2 : ℝ) ^ n / (4 * n)⌋₊ with hS
  have hpos : (0 : ℝ) ≤ 2 ^ n / (4 * n) := by positivity
  have hset : {f : Cube n → Bool | ∃ s : ℕ, (s : ℝ) ≤ 2 ^ n / (4 * n) ∧ HasCircuit f s}
      = {f | ∃ s ≤ S, HasCircuit f s} := by
    ext f; simp only [Set.mem_ofPred_eq, hS, Nat.le_floor_iff hpos]
  have hSle : (S : ℝ) ≤ 2 ^ (n - 2) / n := by
    refine (Nat.floor_le hpos).trans (le_of_eq ?_)
    have : (2 : ℝ) ^ n = 2 ^ (n - 2) * 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [this]; field_simp
  have hsum : n + S ≤ 2 ^ (n - 2) := by
    have h := growth n hn
    have : ((n + S : ℕ) : ℝ) ≤ ((2 ^ (n - 2) : ℕ) : ℝ) := by
      push_cast
      have : (2 : ℝ) ^ (n - 2) * (1 - 1 / n) = 2 ^ (n - 2) - 2 ^ (n - 2) / n := by ring
      linarith
    exact_mod_cast this
  have hnS : n * S ≤ 2 ^ (n - 2) := by
    have : ((n * S : ℕ) : ℝ) ≤ ((2 ^ (n - 2) : ℕ) : ℝ) := by
      push_cast
      rw [le_div_iff₀ hn0] at hSle
      linarith
    exact_mod_cast this
  rw [hset]
  calc _ ≤ (16 * (n + S) ^ 2) ^ S := count (by omega) S
    _ ≤ (16 * (2 ^ (n - 2)) ^ 2) ^ S := by gcongr
    _ = 2 ^ (2 * (n * S)) := by
        rw [show 16 = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]
        congr 1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [show 5 + m - 2 = 3 + m by omega]; ring
    _ ≤ 2 ^ (2 * 2 ^ (n - 2)) := by gcongr
    _ = 2 ^ 2 ^ (n - 1) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]

/-! ### Step 3: part (b) -/

/-- A circuit for the first `n` variables, read as a circuit for `n + 1` variables. -/
def Circuit.lift : {s : ℕ} → Circuit n s → Circuit (n + 1) s
  | _, .nil => .nil
  | _, .snoc c g => .snoc c.lift (g.1, g.2.1.map Fin.castSucc id, g.2.2.map Fin.castSucc id)

theorem val_lift {s : ℕ} (c : Circuit n s) (x : Cube (n + 1)) :
    c.lift.val x = c.val (fun i => x i.castSucc) := by
  induction c with
  | nil => rfl
  | snoc c g ih =>
    obtain ⟨b, u, v⟩ := g
    simp only [Circuit.lift, Circuit.val, ih]
    cases u <;> cases v <;> rfl

theorem partB (n : ℕ) (hn : 1 ≤ n) (f : Cube n → Bool) :
    ∃ s ≤ 2 ^ (n + 1) - 3, HasCircuit f s := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, by norm_num, 0, rfl, .snoc .nil (fun b _ => f fun _ => b, .inl 0, .inl 0), ?_⟩
    intro x
    change Fin.snoc (α := fun _ => Bool) _ _ (Fin.last 0) = _
    rw [Fin.snoc_last]
    change f _ = f x
    congr 1; ext i; rw [Subsingleton.elim i 0]; rfl
  | succ n hn ih =>
    obtain ⟨s₀, h₀, r₀, rfl, c₀, hc₀⟩ := ih fun y => f (Fin.snoc (α := fun _ => Bool) y false)
    obtain ⟨s₁, h₁, r₁, rfl, c₁, hc₁⟩ := ih fun y => f (Fin.snoc (α := fun _ => Bool) y true)
    let c := c₀.lift.append c₁.lift
    let p₀ : Fin ((r₀ + 1) + (r₁ + 1)) := Fin.castAdd _ (Fin.last r₀)
    let p₁ : Fin ((r₀ + 1) + (r₁ + 1)) := Fin.natAdd _ (Fin.last r₁)
    let t := (r₀ + 1) + (r₁ + 1)
    -- the three gates `h₁ = x_n ∧ f₁`, `h₀ = ¬x_n ∧ f₀`, `h₁ ∨ h₀`
    let e₁ : Circuit (n + 1) (t + 1) := .snoc c (fun a b => a && b, .inl (Fin.last n), .inr p₁)
    let e₂ : Circuit (n + 1) (t + 2) :=
      .snoc e₁ (fun a b => !a && b, .inl (Fin.last n), .inr p₀.castSucc)
    let e₃ : Circuit (n + 1) (t + 3) :=
      .snoc e₂ (fun a b => a || b, .inr (Fin.last t).castSucc, .inr (Fin.last (t + 1)))
    refine ⟨t + 3, ?_, t + 2, rfl, e₃, fun x => ?_⟩
    · have : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
      omega
    · have v₀ : c.val x p₀ = f (Fin.snoc (α := fun _ => Bool) (fun i => x i.castSucc) false) := by
        rw [val_append_left, val_lift]; exact hc₀ _
      have v₁ : c.val x p₁ = f (Fin.snoc (α := fun _ => Bool) (fun i => x i.castSucc) true) := by
        rw [val_append_right, val_lift]; exact hc₁ _
      have hx : Fin.snoc (α := fun _ => Bool) (fun i => x i.castSucc) (x (Fin.last n)) = x :=
        Fin.snoc_init_self (α := fun _ => Bool) x
      simp only [e₃, e₂, e₁, Circuit.val, Fin.snoc_last, Fin.snoc_castSucc, Sum.elim_inl,
        Sum.elim_inr, v₀, v₁]
      cases hb : x (Fin.last n) <;> rw [hb] at hx <;> simp [hx]

/-- `logic.lower-bounds.shannon.proof`. (a) For `n ≥ 5`, of the `2^(2^n)` functions of `n` bits at
most `2^(2^(n-1))` are computed by a circuit with at most `2^n/(4n)` gates. (b) For `n ≥ 1` every
function is computed by a circuit with at most `2^(n+1) - 3` gates. -/
theorem certificate :
    (∀ n : ℕ, 5 ≤ n →
      Fintype.card (Cube n → Bool) = 2 ^ 2 ^ n ∧
      {f : Cube n → Bool | ∃ s : ℕ, (s : ℝ) ≤ 2 ^ n / (4 * n) ∧ HasCircuit f s}.ncard
        ≤ 2 ^ 2 ^ (n - 1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ f : Cube n → Bool, ∃ s ≤ 2 ^ (n + 1) - 3, HasCircuit f s) :=
  ⟨fun n hn => ⟨by simp [Cube], partA hn⟩, partB⟩

end Arche.Lessons.LowerBounds.Shannon
