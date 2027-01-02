import Arche.Lessons.FiniteChance.SourceCoding
import Arche.Lessons.CodesAndInformation.McMillan

/-!
# Few words can be shortened, and words that can be read without a comma

The letter `0` is `false` and the letter `1` is `true`. The finite words, and the set `words n` of
the words of length `n`, are those of `Arche.Lessons.FiniteChance.SourceCoding`; a row of code words
is `joinWords`, from `Arche.Lessons.CodesAndInformation.McMillan`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Entropy.FewShorter
open FiniteChance.SourceCoding Finset
open CodesAndInformation.McMillan (joinWords mcmillan)

/-! ## Few messages can be made much shorter -/

/-- The words of length at most `m`. -/
def short (m : ℕ) : Finset Word := (range (m + 1)).biUnion words

lemma mem_short (m : ℕ) (v : Word) : v ∈ short m ↔ v.length ≤ m := by
  simp [short, mem]

/-- `1 + 2 + ⋯ + 2 ^ m = 2 ^ (m + 1) - 1`. -/
lemma powers (m : ℕ) : ∑ j ∈ range (m + 1), 2 ^ j = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ, ih]
    have := Nat.one_le_two_pow (n := m + 1)
    omega

lemma card_short (m : ℕ) : #(short m) = 2 ^ (m + 1) - 1 := by
  rw [short, card_biUnion, sum_congr rfl fun j _ => count j, powers]
  intro i _ j _ ne
  exact disjoint_left.mpr fun v a b => ne (((mem v i).mp a).symm.trans ((mem v j).mp b))

variable {k n : ℕ}

/-- The words of length `n` whose image is at least `k` letters shorter. -/
def shortened (k : ℕ) (f : List.Vector Bool n → Word) : Finset (List.Vector Bool n) :=
  univ.filter fun x => (f x).length + k ≤ n

/-- Step 1. Different words have different images, and the images are short words. -/
lemma card_shortened (hk : k ≤ n) (f : List.Vector Bool n → Word) (hf : Function.Injective f) :
    #(shortened k f) ≤ 2 ^ (n - k + 1) - 1 := by
  rw [← card_short]
  refine card_le_card_of_injOn f (fun x hx => ?_) hf.injOn
  have := (mem_filter.mp hx).2
  exact (mem_short _ _).mpr (by omega)

/-- Certifies `prob.codes.few-shorter.proof`: (a) with the count and the share, and (b). -/
theorem few_shorter (hk : 1 ≤ k) (hkn : k ≤ n) (f : List.Vector Bool n → Word)
    (hf : Function.Injective f) :
    (#(shortened k f) ≤ 2 ^ (n - k + 1) - 1 ∧
      (#(shortened k f) : ℝ) / Fintype.card (List.Vector Bool n) < (2 : ℝ) ^ (1 - k : ℤ)) ∧
    ∃ x, n ≤ (f x).length := by
  have total : Fintype.card (List.Vector Bool n) = 2 ^ n := by simp
  refine ⟨⟨card_shortened hkn f hf, ?_⟩, ?_⟩
  · have a : #(shortened k f) < 2 ^ (n - k + 1) := by
      have := card_shortened hkn f hf
      have := Nat.one_le_two_pow (n := n - k + 1)
      omega
    have b : (#(shortened k f) : ℝ) < 2 ^ (n - k + 1) := by exact_mod_cast a
    rw [total, Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ (by positivity)]
    refine b.trans_eq ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  · -- the case `k = 1` of (a)
    by_contra! h
    have a := card_shortened (hk.trans hkn) f hf
    have all : shortened 1 f = univ := filter_true_of_mem fun x _ => h x
    rw [all, card_univ, total, Nat.sub_add_cancel (hk.trans hkn)] at a
    have := Nat.one_le_two_pow (n := n)
    omega

/-! ## Words that can be read without a comma -/

/-- The words `0`, `01`, `011`. -/
def comma : Fin 3 → Word := ![[false], [false, true], [false, true, true]]

/-- The prefix code `0`, `10`, `110`. -/
def plain : Fin 3 → Word := ![[false], [true, false], [true, true, false]]

/-- The words `0`, `1`, `00`, `01`. -/
def four : Fin 4 → Word := ![[false], [true], [false, false], [false, true]]

/-- Each word contains the letter `0` only at its beginning. -/
lemma comma_shape (i : Fin 3) : ∃ t : Word, comma i = false :: t ∧ ∀ b ∈ t, b = true := by
  fin_cases i
  · exact ⟨[], rfl, by simp⟩
  · exact ⟨[true], rfl, by simp⟩
  · exact ⟨[true, true], rfl, by simp⟩

/-- A row of these words is empty or begins with `0`. -/
lemma row_start (s : List (Fin 3)) : joinWords comma s = [] ∨ ∃ r, joinWords comma s = false :: r := by
  cases s with
  | nil => exact Or.inl rfl
  | cons i s =>
    obtain ⟨t, h, _⟩ := comma_shape i
    exact Or.inr ⟨t ++ joinWords comma s, by simp [joinWords, h]⟩

/-- The first word of a row ends before the second `0`. -/
lemma first_piece (t r : Word) (ht : ∀ b ∈ t, b = true) (hr : r = [] ∨ ∃ r', r = false :: r') :
    (t ++ r).takeWhile id = t := by
  induction t with
  | nil => rcases hr with rfl | ⟨r', rfl⟩ <;> simp
  | cons b t ih =>
    obtain rfl := ht b (by simp)
    simp [ih fun c hc => ht c (by simp [hc])]

/-- Cutting before each `0` is the only way to read a row. -/
lemma comma_readable : Function.Injective (joinWords comma) := by
  intro s
  induction s with
  | nil =>
    rintro (_ | ⟨j, s'⟩) h
    · rfl
    · obtain ⟨t, e, _⟩ := comma_shape j
      simp [joinWords, e] at h
  | cons i s ih =>
    rintro (_ | ⟨j, s'⟩) h
    · obtain ⟨t, e, _⟩ := comma_shape i
      simp [joinWords, e] at h
    · obtain ⟨t, e, ht⟩ := comma_shape i
      obtain ⟨t', e', ht'⟩ := comma_shape j
      have c (k : Fin 3) (s : List (Fin 3)) : joinWords comma (k :: s) =
          comma k ++ joinWords comma s := by simp [joinWords]
      rw [c, c, e, e', List.cons_append, List.cons_append, List.cons.injEq] at h
      have tt : t = t' := by
        rw [← first_piece t _ ht (row_start s), h.2, first_piece t' _ ht' (row_start s')]
      subst tt
      have ij : i = j := by
        have : Function.Injective comma := by unfold comma; decide
        exact this (e.trans e'.symm)
      rw [ij, ih (List.append_cancel_left h.2)]

/-- Certifies `prob.codes.eg-comma-first`. The words `0`, `01`, `011` begin each other, but each row
of them can be read in one way only, for example `0010110`; the prefix code `0`, `10`, `110` has the
same lengths. The words `0`, `1`, `00`, `01` are different, `0100` can be read in two ways, and no
four words of the lengths `1, 1, 2, 2` can always be read. -/
theorem comma_first :
    (comma 0 <+: comma 1 ∧ comma 1 <+: comma 2 ∧ ¬ code univ (fun i => (comma i).length) comma ∧
      (∀ i, ∃ t : Word, comma i = false :: t ∧ ∀ b ∈ t, b = true) ∧
      Function.Injective (joinWords comma) ∧
      (∀ s, joinWords comma s = [false, false, true, false, true, true, false] ↔
        s = [0, 1, 2, 0]) ∧
      (fun i => (comma i).length) = ![1, 2, 3] ∧ ∑ i, cost (comma i).length = 7 / 8 ∧
      code univ (fun i => (comma i).length) plain) ∧
    (Function.Injective four ∧
      joinWords four [3, 2] = [false, true, false, false] ∧
      joinWords four [0, 1, 2] = [false, true, false, false] ∧
      ¬ Function.Injective (joinWords four) ∧
      (fun i => (four i).length) = ![1, 1, 2, 2] ∧ ∑ i, cost (four i).length = 3 / 2 ∧
      ∀ w : Fin 4 → Word, (fun i => (w i).length) = ![1, 1, 2, 2] →
        ¬ Function.Injective (joinWords w)) := by
  have p01 : comma 0 <+: comma 1 := by unfold comma; decide
  refine ⟨⟨p01, by unfold comma; decide,
    fun c => absurd (c.2 0 (mem_univ _) 1 (mem_univ _) p01) (by decide), comma_shape,
    comma_readable, fun s => ⟨fun h => comma_readable (h.trans (by rfl)), ?_⟩, ?_, ?_, ?_, ?_⟩,
    ?_, rfl, rfl, fun h => ?_, ?_, ?_, fun w h inj => ?_⟩
  · rintro rfl; rfl
  · funext i; fin_cases i <;> rfl
  · simp [Fin.sum_univ_three, comma, cost]; norm_num
  · intro i _; fin_cases i <;> rfl
  · unfold plain; decide
  · unfold four; decide
  · exact absurd (h (show joinWords four [3, 2] = joinWords four [0, 1, 2] from rfl)) (by decide)
  · funext i; fin_cases i <;> rfl
  · simp [Fin.sum_univ_four, four, cost]; norm_num
  · have m := (mcmillan w inj (by simp)).1
    have l (i : Fin 4) : (w i).length = (![1, 1, 2, 2] : Fin 4 → ℕ) i := congrFun h i
    simp only [l, Fin.sum_univ_four, Fintype.card_bool] at m
    norm_num at m

end Arche.Lessons.Next.N12Entropy.FewShorter
