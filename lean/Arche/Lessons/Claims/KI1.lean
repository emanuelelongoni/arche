import Mathlib

/-!
# Certificates for claims of the inquiry "kill" (batch KI1)

The penny game: a position is `ℕ →₀ ℕ`; a split at `n ≥ 1` takes one penny from place `n` and adds one
each to `n - 1` and `n + 1`; a merger is the reverse.
-/

namespace Arche.Lessons.Claims.KI1

open Polynomial

/-- The position before a split (the position after a merger). -/
noncomputable def lo (n : ℕ) : ℕ →₀ ℕ := Finsupp.single n 1
/-- The position after a split (the position before a merger). -/
noncomputable def hi (n : ℕ) : ℕ →₀ ℕ := Finsupp.single (n - 1) 1 + Finsupp.single (n + 1) 1

/-- One move on place `n`: `true` is a split, `false` a merger. -/
def Step (m : Bool × ℕ) (p q : ℕ →₀ ℕ) : Prop :=
  1 ≤ m.2 ∧ ∃ s : ℕ →₀ ℕ,
    (m.1 = true ∧ p = s + lo m.2 ∧ q = s + hi m.2) ∨ (m.1 = false ∧ p = s + hi m.2 ∧ q = s + lo m.2)

/-- A sequence of moves, listed in order. -/
inductive Path : (ℕ →₀ ℕ) → List (Bool × ℕ) → (ℕ →₀ ℕ) → Prop
  | nil (p) : Path p [] p
  | cons {p q r m l} : Step m p q → Path q l r → Path p (m :: l) r

/-- `q` can be reached from `p`. -/
def Reach (p q : ℕ →₀ ℕ) : Prop := ∃ l, Path p l q

lemma Path.append {p q r l l'} (h : Path p l q) (h' : Path q l' r) : Path p (l ++ l') r := by
  induction h with
  | nil => simpa using h'
  | cons s _ ih => exact .cons s (ih h')

lemma Reach.refl (p) : Reach p p := ⟨_, .nil p⟩
lemma Reach.trans {p q r} : Reach p q → Reach q r → Reach p r :=
  fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.append h'⟩
lemma Reach.single {m p q} (h : Step m p q) : Reach p q := ⟨_, .cons h (.nil q)⟩

lemma Step.add {m p q} (h : Step m p q) (t : ℕ →₀ ℕ) : Step m (p + t) (q + t) := by
  obtain ⟨hn, s, h⟩ := h
  refine ⟨hn, s + t, ?_⟩
  rcases h with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
  · exact Or.inl ⟨hb, by abel, by abel⟩
  · exact Or.inr ⟨hb, by abel, by abel⟩

lemma Path.add {p q l} (h : Path p l q) (t : ℕ →₀ ℕ) : Path (p + t) l (q + t) := by
  induction h with
  | nil => exact .nil _
  | cons s _ ih => exact .cons (s.add t) ih

lemma Reach.add {p q} (h : Reach p q) (t : ℕ →₀ ℕ) : Reach (p + t) (q + t) :=
  let ⟨_, h⟩ := h; ⟨_, h.add t⟩

/-! ### Explicit paths, checked by computation -/

/-- A position given as the list of the places of its pennies. -/
noncomputable def pos (l : List ℕ) : ℕ →₀ ℕ := Multiset.toFinsupp (l : Multiset ℕ)

lemma pos_cons (a : ℕ) (l : List ℕ) : pos (a :: l) = Finsupp.single a 1 + pos l := by
  unfold pos
  rw [← Multiset.cons_coe, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]

lemma pos_nil : pos [] = 0 := by simp [pos]

lemma pos_perm {l l' : List ℕ} (h : l.Perm l') : pos l = pos l' := by
  unfold pos; rw [Multiset.coe_eq_coe.2 h]

/-- Do one move on a list of pennies, if it is allowed. -/
def act (m : Bool × ℕ) (l : List ℕ) : Option (List ℕ) :=
  if 1 ≤ m.2 then
    bif m.1 then
      if m.2 ∈ l then some ((m.2 - 1) :: (m.2 + 1) :: l.erase m.2) else none
    else
      if m.2 - 1 ∈ l ∧ m.2 + 1 ∈ l.erase (m.2 - 1) then
        some (m.2 :: (l.erase (m.2 - 1)).erase (m.2 + 1)) else none
  else none

def run : List (Bool × ℕ) → List ℕ → Option (List ℕ)
  | [], l => some l
  | m :: ms, l => (act m l).bind (run ms)

lemma act_step {m l l'} (h : act m l = some l') : Step m (pos l) (pos l') := by
  obtain ⟨b, n⟩ := m
  unfold act at h
  split at h
  swap
  · simp at h
  rename_i hn
  cases b
  · simp only [Bool.cond_false] at h
    split at h
    swap
    · simp at h
    rename_i hm
    obtain ⟨h1, h2⟩ := hm
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨hn, pos ((l.erase (n - 1)).erase (n + 1)), Or.inr ⟨rfl, ?_, ?_⟩⟩
    · have : l.Perm ((n - 1) :: (n + 1) :: (l.erase (n - 1)).erase (n + 1)) :=
        (List.perm_cons_erase h1).trans (List.Perm.cons _ (List.perm_cons_erase h2))
      rw [pos_perm this, pos_cons, pos_cons]
      simp only [hi]; abel
    · rw [pos_cons]; simp only [lo]; abel
  · simp only [Bool.cond_true] at h
    split at h
    swap
    · simp at h
    rename_i hm
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨hn, pos (l.erase n), Or.inl ⟨rfl, ?_, ?_⟩⟩
    · rw [pos_perm (List.perm_cons_erase hm), pos_cons]; simp only [lo]; abel
    · rw [pos_cons, pos_cons]; simp only [hi]; abel

lemma run_path : ∀ (ms : List (Bool × ℕ)) (l l' : List ℕ), run ms l = some l' → Path (pos l) ms (pos l')
  | [], l, l', h => by
      simp only [run, Option.some.injEq] at h
      subst h; exact .nil _
  | m :: ms, l, l', h => by
      simp only [run, Option.bind_eq_some_iff] at h
      obtain ⟨l1, h1, h2⟩ := h
      exact .cons (act_step h1) (run_path ms l1 l' h2)

/-- Eighteen moves from a penny on place `1` to a penny on place `7`. -/
def sol : List (Bool × ℕ) :=
  [(true,1), (true,2), (true,3), (true,4), (true,5), (true,6), (false,1), (true,5), (false,2),
   (true,6), (false,3), (true,7), (false,2), (false,3), (false,4), (false,5), (false,6), (false,7)]

lemma pos_one (a : ℕ) : pos [a] = lo a := by rw [pos_cons, pos_nil, add_zero]; rfl

lemma sol_path : Path (lo 1) sol (lo 7) := by
  rw [← pos_one, ← pos_one]
  exact run_path _ _ _ (by decide)

/-! ### Which places can be reached -/

/-- The weight of a place. -/
def wt (n : ℕ) : ℤ := if n % 6 = 0 ∨ n % 6 = 1 then 1 else if n % 6 = 2 ∨ n % 6 = 5 then 0 else -1

lemma wt_rec (n : ℕ) : wt (n + 1) = wt n + wt (n + 2) := by
  have h1 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
  have h2 : (n + 2) % 6 = (n % 6 + 2) % 6 := by omega
  have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  unfold wt
  rw [h1, h2]
  generalize n % 6 = r at *
  interval_cases r <;> decide

/-- The total weight of a position, the list of weights begun `k` places later. -/
noncomputable def val (k : ℕ) : (ℕ →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom (fun n => (smulAddHom ℕ ℤ).flip (wt (n + k)))

lemma val_single (k n : ℕ) : val k (Finsupp.single n 1) = wt (n + k) := by
  simp [val]

lemma val_step {m p q} (k : ℕ) (h : Step m p q) : val k p = val k q := by
  obtain ⟨hn, s, h⟩ := h
  have key : val k (lo m.2) = val k (hi m.2) := by
    obtain ⟨j, hj⟩ : ∃ j, m.2 = j + 1 := ⟨m.2 - 1, by omega⟩
    simp only [lo, hi, map_add, val_single, hj, Nat.add_sub_cancel]
    have := wt_rec (j + k)
    rwa [show j + k + 1 = j + 1 + k by omega, show j + k + 2 = j + 1 + 1 + k by omega] at this
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp only [map_add, key]

lemma val_path {p q l} (k : ℕ) (h : Path p l q) : val k p = val k q := by
  induction h with
  | nil => rfl
  | cons s _ ih => exact (val_step k s).trans ih

noncomputable def shift (k : ℕ) : (ℕ →₀ ℕ) →+ (ℕ →₀ ℕ) := Finsupp.mapDomain.addMonoidHom (· + k)

lemma shift_lo (k n : ℕ) : shift k (lo n) = lo (n + k) := by
  simp [shift, lo, Finsupp.mapDomain_single]

lemma shift_step {m p q} (k : ℕ) (h : Step m p q) : Step (m.1, m.2 + k) (shift k p) (shift k q) := by
  obtain ⟨hn, s, h⟩ := h
  have e : shift k (hi m.2) = hi (m.2 + k) := by
    simp only [hi, shift, map_add, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    rw [show m.2 - 1 + k = m.2 + k - 1 by omega, show m.2 + 1 + k = m.2 + k + 1 by omega]
  refine ⟨le_trans hn (Nat.le_add_right _ _), shift k s, ?_⟩
  rcases h with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
  · exact Or.inl ⟨hb, by rw [map_add, shift_lo], by rw [map_add, e]⟩
  · exact Or.inr ⟨hb, by rw [map_add, e], by rw [map_add, shift_lo]⟩

lemma shift_reach {p q} (k : ℕ) (h : Reach p q) : Reach (shift k p) (shift k q) := by
  obtain ⟨l, h⟩ := h
  induction h with
  | nil => exact Reach.refl _
  | cons s _ ih => exact (Reach.single (shift_step k s)).trans ih

/-- `penny-reach`: from one penny on place `1` one can reach the position of one penny on place `m`
if and only if `m % 6 = 1`. -/
theorem penny_reach (m : ℕ) :
    Reach (Finsupp.single 1 1) (Finsupp.single m 1) ↔ m % 6 = 1 := by
  constructor
  · rintro ⟨l, h⟩
    have h0 := val_path 0 h
    have h1 := val_path 1 h
    simp only [val_single, add_zero] at h0 h1
    have e1 : (m + 1) % 6 = (m % 6 + 1) % 6 := by omega
    have : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
    unfold wt at h0 h1
    rw [e1] at h1
    generalize m % 6 = r at *
    interval_cases r <;> simp_all
  · intro hm
    have main : ∀ k, Reach (lo 1) (lo (6 * k + 1)) := by
      intro k
      induction k with
      | zero => exact Reach.refl _
      | succ k ih =>
        refine ih.trans ?_
        have := shift_reach (6 * k) ⟨_, sol_path⟩
        rw [shift_lo, shift_lo] at this
        rwa [show 1 + 6 * k = 6 * k + 1 by omega,
          show 7 + 6 * k = 6 * (k + 1) + 1 by omega] at this
    have := main (m / 6)
    rwa [show 6 * (m / 6) + 1 = m by omega] at this

/-! ### The balance of splits and mergers -/

/-- Splits minus mergers on place `n`. -/
def bal (l : List (Bool × ℕ)) (n : ℕ) : ℤ := (l.count (true, n) : ℤ) - l.count (false, n)

/-- A position as a polynomial. -/
noncomputable def P : (ℕ →₀ ℕ) →+ ℤ[X] :=
  Finsupp.liftAddHom (fun n => (smulAddHom ℕ ℤ[X]).flip (X ^ n))

lemma P_single (n c : ℕ) : P (Finsupp.single n c) = (c : ℤ[X]) * X ^ n := by
  simp [P]

lemma P_coeff (p : ℕ →₀ ℕ) (n : ℕ) : (P p).coeff n = p n := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single a b =>
    rw [P_single, ← C_eq_natCast, coeff_C_mul_X_pow, Finsupp.single_apply]
    by_cases h : a = n
    · simp [h]
    · simp [Ne.symm h]

lemma P_inj : Function.Injective P := by
  intro a b h
  ext n
  have := congrArg (fun f : ℤ[X] => f.coeff n) h
  simpa [P_coeff] using this

noncomputable def term (m : Bool × ℕ) : ℤ[X] := bif m.1 then X ^ (m.2 - 1) else -X ^ (m.2 - 1)

lemma P_hi_lo (n : ℕ) (hn : 1 ≤ n) : P (hi n) = P (lo n) + X ^ (n - 1) * (X ^ 2 - X + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp only [hi, lo, map_add, P_single, Nat.add_sub_cancel, Nat.cast_one, one_mul]
  ring

lemma P_step {m p q} (h : Step m p q) : P q = P p + term m * (X ^ 2 - X + 1) := by
  obtain ⟨hn, s, h⟩ := h
  rcases h with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
  · simp only [term, hb, Bool.cond_true, map_add, P_hi_lo _ hn]; ring
  · simp only [term, hb, Bool.cond_false, map_add, P_hi_lo _ hn]; ring

lemma P_path {p q l} (h : Path p l q) : P q = P p + (l.map term).sum * (X ^ 2 - X + 1) := by
  induction h with
  | nil => simp
  | cons s _ ih =>
    rw [ih, P_step s, List.map_cons, List.sum_cons]; ring

lemma path_pos {p q l} (h : Path p l q) : ∀ m ∈ l, 1 ≤ m.2 := by
  induction h with
  | nil => simp
  | cons s _ ih => exact List.forall_mem_cons.2 ⟨s.1, ih⟩

lemma coeff_terms (l : List (Bool × ℕ)) (hl : ∀ m ∈ l, 1 ≤ m.2) (n : ℕ) (hn : 1 ≤ n) :
    ((l.map term).sum).coeff (n - 1) = bal l n := by
  induction l with
  | nil => simp [bal]
  | cons m l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨b, k⟩ := m
    have hk : 1 ≤ k := hl.1
    rw [List.map_cons, List.sum_cons, coeff_add, ih hl.2]
    have e : (n - 1 = k - 1) ↔ k = n := by omega
    cases b <;> by_cases h : k = n <;>
      simp [term, bal, coeff_X_pow, e, h] <;> ring

lemma factor : (X : ℤ[X]) ^ 7 - X = (X ^ 5 + X ^ 4 - X ^ 2 - X) * (X ^ 2 - X + 1) := by ring

lemma bal_sol_path {l} (h : Path (lo 1) l (lo 7)) (n : ℕ) :
    bal l n = if n = 2 ∨ n = 3 then -1 else if n = 5 ∨ n = 6 then 1 else 0 := by
  have hl := path_pos h
  have hQ : (l.map term).sum = (X ^ 5 + X ^ 4 - X ^ 2 - X : ℤ[X]) := by
    have h1 := P_path h
    simp only [lo, P_single, Nat.cast_one, one_mul, pow_one] at h1
    have h2 : (X : ℤ[X]) ^ 2 - X + 1 ≠ 0 := by
      intro h0
      have := congrArg (fun f : ℤ[X] => f.coeff 0) h0
      simp [coeff_X] at this
    apply mul_right_cancel₀ h2
    rw [← factor, h1]; ring
  by_cases hn : 1 ≤ n
  · rw [← coeff_terms l hl n hn, hQ]
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X]
    by_cases h7 : n ≤ 6
    · interval_cases n <;> simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  · have h0 : n = 0 := by omega
    subst h0
    have : ∀ b, l.count (b, 0) = 0 := fun b => List.count_eq_zero.2 fun hm => by
      have := hl _ hm; simp at this
    simp [bal, this]

/-- `penny-balance`: in every sequence of moves from one penny on place `1` to one penny on place `7`
the number of splits minus the number of mergers is `-1` on places `2, 3`, `1` on places `5, 6` and
`0` elsewhere; and the factorisation of `x^7 - x`. -/
theorem penny_balance :
    (∀ l, Path (Finsupp.single 1 1) l (Finsupp.single 7 1) → ∀ n,
      bal l n = if n = 2 ∨ n = 3 then -1 else if n = 5 ∨ n = 6 then 1 else 0) ∧
    (X : ℤ[X]) ^ 7 - X = (X ^ 5 + X ^ 4 - X ^ 2 - X) * (X ^ 2 - X + 1) :=
  ⟨fun _ h n => bal_sol_path h n, factor⟩

/-! ### Eighteen -/

lemma lo_apply (a j : ℕ) : lo a j = if a = j then 1 else 0 := by
  rw [lo, Finsupp.single_apply]; split_ifs <;> first | rfl | omega
lemma hi_apply (a j : ℕ) :
    hi a j = (if a - 1 = j then 1 else 0) + (if a + 1 = j then 1 else 0) := by
  rw [hi, add_apply, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> first | rfl | omega

/-- A penny gets to a place `≥ k` for the first time only by a split on place `k - 1`. -/
lemma up {p q l} (h : Path p l q) (k : ℕ) (hk : 2 ≤ k) (hp : ∀ j, k ≤ j → p j = 0)
    (hq : ¬ ∀ j, k ≤ j → q j = 0) : (true, k - 1) ∈ l := by
  induction h with
  | nil => exact absurd hp hq
  | @cons p p1 r m l s _ ih =>
    by_cases h1 : ∀ j, k ≤ j → p1 j = 0
    · exact List.mem_cons_of_mem _ (ih h1 hq)
    · obtain ⟨b, n⟩ := m
      obtain ⟨hn, t, h⟩ := s
      simp only at hn h
      have : b = true ∧ n = k - 1 := by
        rcases h with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
        · refine ⟨hb, ?_⟩
          have hnk : n < k := by
            by_contra hc
            have := hp n (by omega)
            simp [add_apply, lo_apply] at this
          by_contra hne
          apply h1
          intro j hj
          have := hp j hj
          simp only [add_apply, lo_apply, Nat.add_eq_zero_iff] at this
          simp only [add_apply, hi_apply, this.1]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · exfalso
          have hnk : n + 1 < k := by
            by_contra hc
            have := hp (n + 1) (by omega)
            simp [add_apply, hi_apply] at this
          apply h1
          intro j hj
          have := hp j hj
          simp only [add_apply, Nat.add_eq_zero_iff] at this
          simp only [add_apply, lo_apply, this.1]
          rw [ite_eq_right (by omega)]
      rw [this.1, this.2]
      exact List.mem_cons_self

/-- The places `≤ k` are emptied for the last time only by a merger on place `k + 1`. -/
lemma down {p q l} (h : Path p l q) (k : ℕ) (hq : ∀ j, j ≤ k → q j = 0)
    (hp : ¬ ∀ j, j ≤ k → p j = 0) : (false, k + 1) ∈ l := by
  induction h with
  | nil => exact absurd hq hp
  | @cons p p1 r m l s _ ih =>
    by_cases h1 : ∀ j, j ≤ k → p1 j = 0
    · obtain ⟨b, n⟩ := m
      obtain ⟨hn, t, h⟩ := s
      simp only at hn h
      have : b = false ∧ n = k + 1 := by
        rcases h with ⟨hb, rfl, rfl⟩ | ⟨hb, rfl, rfl⟩
        · exfalso
          have hnk : k < n - 1 := by
            by_contra hc
            have := h1 (n - 1) (by omega)
            simp [add_apply, hi_apply] at this
          apply hp
          intro j hj
          have := h1 j hj
          simp only [add_apply, Nat.add_eq_zero_iff] at this
          simp only [add_apply, lo_apply, this.1]
          rw [ite_eq_right (by omega)]
        · refine ⟨hb, ?_⟩
          have hnk : k < n := by
            by_contra hc
            have := h1 n (by omega)
            simp [add_apply, lo_apply] at this
          by_contra hne
          apply hp
          intro j hj
          have := h1 j hj
          simp only [add_apply, Nat.add_eq_zero_iff] at this
          simp only [add_apply, hi_apply, this.1]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this.1, this.2]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hq h1)

lemma eighteen_le (l : List (Bool × ℕ)) (h : Path (lo 1) l (lo 7)) : 18 ≤ l.length := by
  have U : ∀ k, 2 ≤ k → k ≤ 7 → 1 ≤ l.count (true, k - 1) := by
    intro k hk hk7
    refine List.count_pos_iff.2 (up h k hk (fun j hj => ?_) (fun hc => ?_))
    · rw [lo_apply, ite_eq_right (by omega)]
    · have := hc 7 hk7
      simp [lo_apply] at this
  have D : ∀ k, 1 ≤ k → k ≤ 6 → 1 ≤ l.count (false, k + 1) := by
    intro k hk hk6
    refine List.count_pos_iff.2 (down h k (fun j hj => ?_) (fun hc => ?_))
    · rw [lo_apply, ite_eq_right (by omega)]
    · have := hc 1 hk
      simp [lo_apply] at this
  have B := bal_sol_path h
  have B1 := B 1
  have B2 := B 2
  have B3 := B 3
  have B4 := B 4
  have B5 := B 5
  have B6 := B 6
  have B7 := B 7
  simp [bal] at B1 B2 B3 B4 B5 B6 B7
  have u1 : 1 ≤ l.count (true, 1) := U 2 (by norm_num) (by norm_num)
  have u2 : 1 ≤ l.count (true, 2) := U 3 (by norm_num) (by norm_num)
  have u3 : 1 ≤ l.count (true, 3) := U 4 (by norm_num) (by norm_num)
  have u4 : 1 ≤ l.count (true, 4) := U 5 (by norm_num) (by norm_num)
  have u5 : 1 ≤ l.count (true, 5) := U 6 (by norm_num) (by norm_num)
  have u6 : 1 ≤ l.count (true, 6) := U 7 (by norm_num) (by norm_num)
  have d2 : 1 ≤ l.count (false, 2) := D 1 (by norm_num) (by norm_num)
  have d3 : 1 ≤ l.count (false, 3) := D 2 (by norm_num) (by norm_num)
  have d4 : 1 ≤ l.count (false, 4) := D 3 (by norm_num) (by norm_num)
  have d5 : 1 ≤ l.count (false, 5) := D 4 (by norm_num) (by norm_num)
  have d6 : 1 ≤ l.count (false, 6) := D 5 (by norm_num) (by norm_num)
  have d7 : 1 ≤ l.count (false, 7) := D 6 (by norm_num) (by norm_num)
  let S : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 7
  have total : ∑ m ∈ S, l.count m ≤ l.length := by
    have h1 : ∑ m ∈ S ∪ l.toFinset, l.count m = l.length := by
      have := Multiset.sum_count_eq_card (s := S ∪ l.toFinset) (m := (l : Multiset (Bool × ℕ)))
        (fun a ha => Finset.mem_union_right _ (List.mem_toFinset.2 ha))
      simpa using this
    rw [← h1]
    exact Finset.sum_le_sum_of_subset Finset.subset_union_left
  have expand : ∑ m ∈ S, l.count m =
      (l.count (true, 1) + l.count (true, 2) + l.count (true, 3) + l.count (true, 4) +
        l.count (true, 5) + l.count (true, 6) + l.count (true, 7)) +
      (l.count (false, 1) + l.count (false, 2) + l.count (false, 3) + l.count (false, 4) +
        l.count (false, 5) + l.count (false, 6) + l.count (false, 7)) := by
    simp only [S, Finset.sum_product, Fintype.sum_bool]
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ 7 by norm_num),
      Finset.sum_Icc_succ_top (show 1 ≤ 6 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 5 by norm_num),
      Finset.sum_Icc_succ_top (show 1 ≤ 4 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 3 by norm_num),
      Finset.sum_Icc_succ_top (show 1 ≤ 2 by norm_num), Finset.Icc_self, Finset.sum_singleton]
  omega

/-- `eighteen`: the smallest number of moves from one penny on place `1` to one penny on place `7`
is `18`. -/
theorem eighteen :
    IsLeast {k | ∃ l : List (Bool × ℕ), l.length = k ∧ Path (Finsupp.single 1 1) l (Finsupp.single 7 1)}
      18 :=
  ⟨⟨sol, rfl, sol_path⟩, fun _ ⟨l, hl, h⟩ => hl ▸ eighteen_le l h⟩

/-! ### A friend is enough -/

lemma Step.symm {m p q} (h : Step m p q) : Step (!m.1, m.2) q p := by
  obtain ⟨hn, s, h⟩ := h
  refine ⟨hn, s, ?_⟩
  rcases h with ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩
  · exact Or.inr ⟨by simp [hb], h2, h1⟩
  · exact Or.inl ⟨by simp [hb], h2, h1⟩

lemma Reach.symm {p q} (h : Reach p q) : Reach q p := by
  obtain ⟨l, h⟩ := h
  induction h with
  | nil => exact Reach.refl _
  | cons s _ ih => exact ih.trans (Reach.single s.symm)

/-- Reachable with the help of a friend. -/
def R (a b : ℕ →₀ ℕ) : Prop := ∃ s, Reach (a + s) (b + s)

lemma R.symm {a b} : R a b → R b a := fun ⟨s, h⟩ => ⟨s, h.symm⟩

lemma R.of_add {a b t u : ℕ →₀ ℕ} {c : ℕ →₀ ℕ} (h1 : R (a + t) c) (h2 : R c (b + u)) (e : t = u) :
    R a b := by
  subst e
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨s2, h2⟩ := h2
  refine ⟨t + s1 + s2, ?_⟩
  have x := h1.add s2
  have y := h2.add s1
  rw [show c + s2 + s1 = c + s1 + s2 by abel] at y
  have := x.trans y
  rwa [show a + t + s1 + s2 = a + (t + s1 + s2) by abel,
    show b + t + s2 + s1 = b + (t + s1 + s2) by abel] at this

lemma exists_friend (f : ℤ[X]) : ∃ (t c : ℕ →₀ ℕ), P c = P t + f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨t1, c1, h1⟩ := hp
    obtain ⟨t2, c2, h2⟩ := hq
    exact ⟨t1 + t2, c1 + c2, by rw [map_add, map_add, h1, h2]; ring⟩
  | monomial n z =>
    refine ⟨Finsupp.single n (-z).toNat, Finsupp.single n z.toNat, ?_⟩
    rw [P_single, P_single, ← C_mul_X_pow_eq_monomial]
    have : (z.toNat : ℤ[X]) = ((-z).toNat : ℤ[X]) + C z := by
      have h : (z.toNat : ℤ) = ((-z).toNat : ℤ) + z := by omega
      have := congrArg (Int.castRingHom ℤ[X]) h
      rwa [map_add, map_natCast, map_natCast, eq_intCast, ← C_eq_intCast] at this
    rw [this]; ring

/-- The statement for the multiplier `q`. -/
def Good (q : ℤ[X]) : Prop := ∀ a b : ℕ →₀ ℕ, P b = P a + q * (X ^ 2 - X + 1) → R a b

lemma good_add {q1 q2} (h1 : Good q1) (h2 : Good q2) : Good (q1 + q2) := by
  intro a b h
  obtain ⟨t, c, hc⟩ := exists_friend (P a + q1 * (X ^ 2 - X + 1))
  have r1 : R (a + t) c := h1 _ _ (by rw [hc, map_add]; ring)
  have r2 : R c (b + t) := h2 _ _ (by rw [map_add, h, hc]; ring)
  exact R.of_add r1 r2 rfl

lemma good_neg {q} (h : Good q) : Good (-q) := by
  intro a b hab
  exact (h b a (by rw [hab]; ring)).symm

lemma good_zero : Good 0 := by
  intro a b h
  rw [zero_mul, add_zero] at h
  rw [P_inj h]
  exact ⟨0, Reach.refl _⟩

lemma good_X (n : ℕ) : Good (X ^ n) := by
  intro a b h
  have e : b + lo (n + 1) = a + hi (n + 1) := by
    apply P_inj
    rw [map_add, map_add, P_hi_lo (n + 1) (by omega), h, Nat.add_sub_cancel]; ring
  refine ⟨lo (n + 1), ?_⟩
  rw [e]
  exact Reach.single (m := (true, n + 1)) ⟨(by simp), a, Or.inl ⟨rfl, rfl, rfl⟩⟩

lemma good_all (q : ℤ[X]) : Good q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => exact good_add hp hq
  | monomial n z =>
    rw [← C_mul_X_pow_eq_monomial]
    induction z using Int.induction_on with
    | zero => simpa using good_zero
    | succ i ih =>
      have := good_add ih (good_X n)
      rwa [map_add, map_one, add_mul, one_mul]
    | pred i ih =>
      have := good_add ih (good_neg (good_X n))
      rwa [map_sub, map_one, sub_mul, one_mul, sub_eq_add_neg]

lemma exists_pos (p : ℤ[X]) (hp : ∀ n, 0 ≤ p.coeff n) : ∃ a : ℕ →₀ ℕ, P a = p := by
  refine ⟨Finsupp.onFinset p.support (fun n => (p.coeff n).toNat) (fun n h => ?_), ?_⟩
  · rw [mem_support_iff]; intro h0; simp [h0] at h
  · ext n
    rw [P_coeff, Finsupp.onFinset_apply, Int.toNat_of_nonneg (hp n)]

/-- `friend`: if `p, p'` have no negative coefficient and `x^2 - x + 1` divides `p - p'`, there is `s`
without negative coefficients such that one can come from `p + s` to `p' + s` by moves. -/
theorem friend (p p' : ℤ[X]) (hp : ∀ n, 0 ≤ p.coeff n) (hp' : ∀ n, 0 ≤ p'.coeff n)
    (hd : (X ^ 2 - X + 1 : ℤ[X]) ∣ p - p') :
    ∃ s : ℤ[X], (∀ n, 0 ≤ s.coeff n) ∧
      ∃ a b : ℕ →₀ ℕ, P a = p + s ∧ P b = p' + s ∧ Reach a b := by
  obtain ⟨a, ha⟩ := exists_pos p hp
  obtain ⟨b, hb⟩ := exists_pos p' hp'
  obtain ⟨q, hq⟩ := hd
  obtain ⟨s, hs⟩ := good_all (-q) a b (by
    rw [ha, hb]; linear_combination -hq)
  refine ⟨P s, fun n => by rw [P_coeff]; positivity, a + s, b + s, ?_, ?_, hs⟩
  · rw [map_add, ha]
  · rw [map_add, hb]

/-! ### From place zero to place six -/

/-- `zero-to-six`: from one penny on place `0` no move is possible; from one penny on place `0` and one
on place `2` one can reach one on place `6` and one on place `2`. -/
theorem zero_to_six :
    (∀ m q, ¬ Step m (Finsupp.single 0 1) q) ∧
    Reach (Finsupp.single 0 1 + Finsupp.single 2 1) (Finsupp.single 6 1 + Finsupp.single 2 1) := by
  constructor
  · rintro ⟨b, n⟩ q ⟨hn, s, h⟩
    simp only at hn h
    rcases h with ⟨_, h, _⟩ | ⟨_, h, _⟩
    · have := DFunLike.congr_fun h n
      rw [add_apply, lo_apply, Finsupp.single_apply, ite_eq_right (by omega), ite_eq_left rfl] at this
      omega
    · have := DFunLike.congr_fun h (n + 1)
      rw [add_apply, hi_apply, Finsupp.single_apply, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl] at this
      omega
  · have two : ∀ a b : ℕ, pos [a, b] = Finsupp.single a 1 + Finsupp.single b 1 := by
      intro a b; rw [pos_cons, pos_one]; rfl
    rw [← two, ← two, pos_perm (List.Perm.swap 2 6 [])]
    exact ⟨_, run_path [(true,2), (true,3), (true,4), (true,5), (false,1), (false,2), (false,3),
      (false,2)] [0, 2] [2, 6] (by decide)⟩

/-! ### All that follows -/

universe u

/-- `consequences`: the ideal generated by the `a i` consists of the sums `∑ r i * a i`, and `f` is in it
if and only if every ring map to a commutative ring that sends all `a i` to `0` sends `f` to `0`. -/
theorem consequences {R : Type u} [CommRing R] {k : ℕ} (a : Fin k → R) (f : R) :
    (Ideal.span (Set.range a) : Set R) = {x | ∃ r : Fin k → R, ∑ i, r i * a i = x} ∧
    (f ∈ Ideal.span (Set.range a) ↔
      ∀ (S : Type u) [CommRing S] (φ : R →+* S), (∀ i, φ (a i) = 0) → φ f = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact Ideal.mem_span_range_iff_exists_fun
  · intro hf S _ φ hφ
    have : Ideal.span (Set.range a) ≤ RingHom.ker φ := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hφ i
    exact this hf
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h _ (Ideal.Quotient.mk _)
      fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))

/-! ### Altitudes -/

/-- `altitudes`: the three altitude expressions add to zero. -/
theorem altitudes (a b c h : Fin 2 → ℝ) :
    dotProduct (h - a) (b - c) + dotProduct (h - b) (c - a) + dotProduct (h - c) (a - b) = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
  ring

end Arche.Lessons.Claims.KI1
