import Arche.Lessons.Next.N8Compact.Signs

namespace Arche.Lessons.Next.N8Compact.Commutative

open Signs
universe u
variable {G : Type u} [AddCommGroup G]

/-- All sums of one or more of the elements `h_i`, with repetitions allowed. -/
def Sums {k : ℕ} (h : Fin k → G) : Set G := {p | ∃ l : List (Fin k), l ≠ [] ∧ (l.map h).sum = p}

/-- Only `0` has finite order. -/
def OnlyZero (G : Type u) [AddCommGroup G] : Prop := ∀ (x : G) (n : ℕ), 1 ≤ n → n • x = 0 → x = 0

/-- A sum of elements of `h_1, …, h_k, g` is a sum `s` of elements `h_i`, possibly without any
summand, plus a multiple `n g`. -/
theorem split {k : ℕ} (h : Fin k → G) (g : G) (l : List (Fin (k + 1))) :
    ∃ (l' : List (Fin k)) (n : ℕ), l'.length + n = l.length ∧
      (l.map (Fin.snoc h g : Fin (k + 1) → G)).sum = (l'.map h).sum + n • g := by
  induction l with
  | nil => exact ⟨[], 0, rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨l', n, hn, e⟩ := ih
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine ⟨l', n + 1, by simp; omega, ?_⟩
      rw [List.map_cons, List.sum_cons, e, Fin.snoc_last, succ_nsmul]; abel
    · refine ⟨i :: l', n, by simp; omega, ?_⟩
      rw [List.map_cons, List.sum_cons, e, Fin.snoc_castSucc, List.map_cons, List.sum_cons]; abel

/-- If `0` is a sum for `h_1, …, h_k, g`, but not for `h_1, …, h_k`, then `s + n g = 0` with
`n ≥ 1`. -/
theorem equation {k : ℕ} {h : Fin k → G} {g : G} (h0 : 0 ∉ Sums h)
    (hg : 0 ∈ Sums (Fin.snoc h g : Fin (k + 1) → G)) :
    ∃ (l : List (Fin k)) (n : ℕ), 1 ≤ n ∧ (l.map h).sum + n • g = 0 := by
  obtain ⟨l, hl, e⟩ := hg
  obtain ⟨l', n, hn, e'⟩ := split h g l
  refine ⟨l', n, Nat.one_le_iff_ne_zero.mpr ?_, e'.symm.trans e⟩
  rintro rfl
  refine h0 ⟨l', ?_, by simpa using e'.symm.trans e⟩
  rintro rfl
  exact hl (List.length_eq_zero_iff.mp hn.symm)

/-- The sum of the elements of a list taken `m` times. -/
theorem repeat_sum {k : ℕ} (h : Fin k → G) (m : ℕ) (l : List (Fin k)) :
    (((List.replicate m l).flatten).map h).sum = m • (l.map h).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih, succ_nsmul,
      add_comm]

/-- Step 1, part (a). -/
theorem continue_choice (tf : OnlyZero G) {k : ℕ} (h : Fin k → G) (h0 : 0 ∉ Sums h) (g : G)
    (hg : g ≠ 0) : 0 ∉ Sums (Fin.snoc h g : Fin (k + 1) → G) ∨
      0 ∉ Sums (Fin.snoc h (-g) : Fin (k + 1) → G) := by
  by_contra! both
  obtain ⟨s, n, hn, hs⟩ := equation h0 both.1
  obtain ⟨t, m, hm, ht⟩ := equation h0 both.2
  -- the first equation `m` times and the second one `n` times
  have sum : m • (s.map h).sum + n • (t.map h).sum = 0 := by
    have : m • ((s.map h).sum + n • g) + n • ((t.map h).sum + m • -g) = 0 := by
      rw [hs, ht, smul_zero, smul_zero, add_zero]
    rw [← this, smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul, mul_comm n m]
    abel
  -- so this sum of elements `h_i` has no summand
  have empty : (List.replicate m s).flatten ++ (List.replicate n t).flatten = [] := by
    by_contra ne
    exact h0 ⟨_, ne, by rw [List.map_append, List.sum_append, repeat_sum, repeat_sum, sum]⟩
  have s0 : s = [] := by
    have := (List.append_eq_nil_iff.mp empty).1
    rw [List.flatten_eq_nil_iff] at this
    exact this s (List.mem_replicate.mpr ⟨by omega, rfl⟩)
  rw [s0, List.map_nil, List.sum_nil, zero_add] at hs
  exact hg (tf g n hn hs)

/-- Step 2: the signs are chosen one after another. -/
theorem choose_signs (tf : OnlyZero G) : ∀ (k : ℕ) (g : Fin k → G), (∀ i, g i ≠ 0) →
    ∃ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ 0 ∉ Sums fun i => e i • g i
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun ⟨l, hl, _⟩ => by
      cases l with
      | nil => exact hl rfl
      | cons i _ => exact i.elim0⟩
  | k + 1, g, hg => by
    obtain ⟨e, he, h0⟩ := choose_signs tf k (fun i => g i.castSucc) fun i => hg _
    have step (c : ℤ) (hc : c = 1 ∨ c = -1)
        (h : 0 ∉ Sums (Fin.snoc (fun i => e i • g i.castSucc) (c • g (Fin.last k)) :
          Fin (k + 1) → G)) :
        ∃ e : Fin (k + 1) → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧ 0 ∉ Sums fun i => e i • g i := by
      refine ⟨Fin.snoc e c, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using hc
        · simpa using he i
      · convert h using 3
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rcases continue_choice tf _ h0 _ (hg (Fin.last k)) with h | h
    · exact step 1 (.inl rfl) (by simpa using h)
    · exact step (-1) (.inr rfl) (by simpa using h)

/-- Step 2: conjugates are the elements themselves, so these are the signs of
`logic.compact.signs`. -/
theorem sign_condition (tf : OnlyZero G) : SignCondition (Multiplicative G) := by
  intro k g hg
  obtain ⟨e, he, h0⟩ := choose_signs tf k (fun i => (g i).toAdd) hg
  refine ⟨e, he, ?_⟩
  rintro ⟨l, hl, h1⟩
  refine h0 ⟨l.map Prod.snd, by simpa using hl, ?_⟩
  have : word (fun i => g i ^ e i) l = ((l.map Prod.snd).map fun i => g i ^ e i).prod := by
    simp only [word, mul_inv_cancel_comm, List.map_map, Function.comp_def]
  rw [this] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_list_sum, List.map_map] at h2
  exact h2

/-- logic.compact.commutative.proof, parts (a) and (b). -/
theorem commutative (G : Type u) [AddCommGroup G]
    (tf : ∀ (x : G) (n : ℕ), 1 ≤ n → n • x = 0 → x = 0) :
    (∀ (k : ℕ) (h : Fin k → G), 0 ∉ Sums h → ∀ g : G, g ≠ 0 →
      0 ∉ Sums (Fin.snoc h g : Fin (k + 1) → G) ∨
      0 ∉ Sums (Fin.snoc h (-g) : Fin (k + 1) → G)) ∧
    ∃ _ : LinearOrder G, ∀ g x y : G, x < y → g + x < g + y := by
  refine ⟨fun k h => continue_choice tf h, ?_⟩
  obtain ⟨lo, hG⟩ := (signs (Multiplicative G)).mpr (sign_condition tf)
  exact ⟨LinearOrder.lift' Multiplicative.ofAdd Multiplicative.ofAdd.injective,
    fun g x y h => (hG (.ofAdd g) (.ofAdd x) (.ofAdd y) h).1⟩

end Arche.Lessons.Next.N8Compact.Commutative
