import Arche.Lessons.First.W9Counting.Words
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Cast

/-!
# Multinomial coefficients

The multinomial coefficient is the number of words with prescribed letter counts. Its formula is
proved twice: by giving equal letters different names, and by choosing the places of one letter
after another (`comb.tally.multinomial`).
-/

namespace Arche.Lessons.First.W9Counting.Multinomial

open Function Words

/-- Words of length `n` in which each letter `i` occurs exactly `k i` times. -/
abbrev Word {α : Type*} (n : ℕ) (k : α → ℕ) :=
  {w : Fin n → α // ∀ i, Nat.card {p // w p = i} = k i}

/-- `comb.tally.multinomial-coefficient`: the number of words of length `n` in which each letter
`i` occurs exactly `k i` times. -/
noncomputable def multinom {α : Type*} (n : ℕ) (k : α → ℕ) : ℕ := Nat.card (Word n k)

/-! ### First proof: names -/

section Names

variable {α : Type*} [Fintype α] {n : ℕ} {k : α → ℕ}

/-- The letters with names: pairs `(i, j)` with `j` among the first `k i` numbers. -/
abbrev Named (k : α → ℕ) := Σ i, Fin (k i)

theorem card_named (hn : n = ∑ i, k i) : Nat.card (Named k) = n := by
  rw [Nat.card_sigma, hn]
  simp

/-- Forget the names. Letter `i` then occurs `k i` times, since each pair `(i, j)` occurs once. -/
def forget (hn : n = ∑ i, k i) (a : Arrangement n (Named k)) : Word n k :=
  ⟨fun p => (a.1 p).1, fun i => by
    have ha := bijective_of_arrangement (card_named hn) a
    have h : Nat.card (Fin (k i)) = Nat.card {p // (a.1 p).1 = i} := by
      refine Nat.card_eq_of_bijective
        (fun j => ⟨(Equiv.ofBijective _ ha).symm ⟨i, j⟩, ?_⟩) ⟨fun j j' h => ?_, ?_⟩
      · rw [Equiv.ofBijective_apply_symm_apply _ ha]
      · have h' := congrArg Subtype.val h
        have := (Equiv.ofBijective _ ha).symm.injective h'
        simpa using this
      · rintro ⟨p, rfl⟩
        exact ⟨(a.1 p).2, Subtype.ext ((Equiv.ofBijective _ ha).symm_apply_apply p)⟩
    simpa using h.symm⟩

/-- To give names to a word is to choose, for each letter `i`, a bijection from its places to the
`k i` names. -/
theorem card_names (hn : n = ∑ i, k i) (w : Word n k) :
    Nat.card {a : Arrangement n (Named k) // forget hn a = w} =
      Nat.card (∀ i, {p // w.1 p = i} ≃ Fin (k i)) := by
  symm
  let g (e : ∀ i, {p // w.1 p = i} ≃ Fin (k i)) (p : Fin n) : Named k :=
    ⟨w.1 p, e (w.1 p) ⟨p, rfl⟩⟩
  have hg (e : ∀ i, {p // w.1 p = i} ≃ Fin (k i)) (i : α) (p : Fin n) (h : w.1 p = i) :
      g e p = ⟨i, e i ⟨p, h⟩⟩ := by subst h; rfl
  have g_inj (e) : Injective (g e) := by
    intro p q h
    have h1 : w.1 p = w.1 q := congrArg Sigma.fst h
    rw [hg e _ p h1, hg e _ q rfl] at h
    simpa using h
  refine Nat.card_eq_of_bijective (fun e => ⟨⟨g e, g_inj e⟩, Subtype.ext rfl⟩)
    ⟨fun e e' h => ?_, ?_⟩
  · have h' : g e = g e' := congrArg (fun a => a.1.1) h
    ext i ⟨p, hp⟩ : 2
    have := congrFun h' p
    rw [hg e i p hp, hg e' i p hp] at this
    simpa using this
  · rintro ⟨a, ha⟩
    have hfst (p : Fin n) : (a.1 p).1 = w.1 p := congrFun (congrArg Subtype.val ha) p
    have hex (i : α) (p : {p // w.1 p = i}) : ∃ j : Fin (k i), a.1 p = ⟨i, j⟩ := by
      obtain ⟨p, rfl⟩ := p
      change ∃ j : Fin (k (w.1 p)), a.1 p = ⟨w.1 p, j⟩
      have := hfst p
      generalize w.1 p = i at this ⊢
      subst this
      exact ⟨_, rfl⟩
    choose f hf using hex
    have hbij (i : α) : Bijective (f i) := by
      have hinj : Injective (f i) := fun p q h =>
        Subtype.ext (a.2 (by rw [hf i p, hf i q, h]))
      exact hinj.bijective_of_nat_card_le (by rw [w.2 i, Nat.card_fin])
    refine ⟨fun i => Equiv.ofBijective (f i) (hbij i), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext p : 1
    exact (hf (w.1 p) ⟨p, rfl⟩).symm

/-- There are `k₁! ⋯ kᵣ!` ways to give the names: the choices for the letters are independent. -/
theorem card_name_choices (w : Word n k) :
    Nat.card (∀ i, {p // w.1 p = i} ≃ Fin (k i)) = ∏ i, (k i).factorial := by
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← card_bijections (w.2 i)]
  exact Nat.card_congr ⟨Equiv.symm, Equiv.symm, fun _ => rfl, fun _ => rfl⟩

/-- Step 2: `n! = k₁! ⋯ kᵣ! · (number of words)`, for an arbitrary finite alphabet. -/
theorem factorial_eq (hn : n = ∑ i, k i) :
    n.factorial = (∏ i, (k i).factorial) * multinom n k := by
  rw [← card_full_arrangements (card_named hn)]
  exact card_of_fibres (forget hn) _ fun w => (card_names hn w).trans (card_name_choices w)

/-- `comb.tally.multinomial.proof-by-names`: the number of words of length `n = k₁ + ⋯ + kᵣ` in
which each letter `i` occurs `kᵢ` times is `n! / (k₁! ⋯ kᵣ!)`. The alphabet may be any finite
set; for `{1, …, r}` take `α = Fin r`. -/
theorem formula_by_names (hn : n = ∑ i, k i) :
    (multinom n k : ℚ) = n.factorial / ∏ i, ((k i).factorial : ℚ) := by
  have h0 : ∏ i, ((k i).factorial : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (k i).factorial_ne_zero
  rw [eq_div_iff h0, factorial_eq hn]
  push_cast
  ring

end Names

/-! ### Second proof: places -/

section Places

variable {r n : ℕ} {k : Fin (r + 1) → ℕ}

/-- The set of the places of the last letter. -/
def lastPlaces (w : Fin n → Fin (r + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun p => w p = Fin.last r

theorem card_lastPlaces (w : Word n k) : (lastPlaces w.1).card = k (Fin.last r) := by
  rw [← w.2 (Fin.last r), Nat.card_eq_fintype_card, Fintype.card_subtype, lastPlaces]

/-- The places outside `s`, read from left to right. -/
noncomputable def otherPlaces (s : Finset (Fin n)) {m : ℕ} (h : sᶜ.card = m) :
    Fin m ≃o {p // p ∈ sᶜ} := sᶜ.orderIsoOfFin h

/-- Fill the places outside `s` from left to right with the word `v`, and those in `s` with the
last letter. -/
noncomputable def fill (s : Finset (Fin n)) {m : ℕ} (h : sᶜ.card = m) (v : Fin m → Fin r)
    (p : Fin n) : Fin (r + 1) :=
  if hp : p ∈ sᶜ then (v ((otherPlaces s h).symm ⟨p, hp⟩)).castSucc else Fin.last r

theorem fill_other (s : Finset (Fin n)) {m : ℕ} (h : sᶜ.card = m) (v : Fin m → Fin r)
    (q : Fin m) : fill s h v (otherPlaces s h q) = (v q).castSucc := by
  simp [fill, (otherPlaces s h q).2]

theorem fill_eq_last (s : Finset (Fin n)) {m : ℕ} (h : sᶜ.card = m) (v : Fin m → Fin r)
    (p : Fin n) : fill s h v p = Fin.last r ↔ p ∈ s := by
  unfold fill
  split_ifs with hp
  · simpa [(Fin.castSucc_lt_last _).ne] using hp
  · simpa using hp

/-- The other letters occur in `w` as often as in the word that is read off outside `s`. -/
theorem card_read (s : Finset (Fin n)) {m : ℕ} (h : sᶜ.card = m) (w : Fin n → Fin (r + 1))
    (v : Fin m → Fin r) (hs : ∀ p, w p = Fin.last r ↔ p ∈ s)
    (hv : ∀ q, w (otherPlaces s h q) = (v q).castSucc) (i : Fin r) :
    Nat.card {q // v q = i} = Nat.card {p // w p = i.castSucc} := by
  refine Nat.card_eq_of_bijective (fun q => ⟨otherPlaces s h q.1, by rw [hv, q.2]⟩) ⟨?_, ?_⟩
  · intro q q' hq
    have h' := congrArg Subtype.val hq
    exact Subtype.ext ((otherPlaces s h).injective (Subtype.ext h'))
  · rintro ⟨p, hp⟩
    have hps : p ∈ sᶜ := by
      rw [Finset.mem_compl, ← hs, hp]
      exact (Fin.castSucc_lt_last _).ne
    refine ⟨⟨(otherPlaces s h).symm ⟨p, hps⟩, ?_⟩, by simp⟩
    apply Fin.castSucc_injective
    rw [← hv, ← hp]
    simp

/-- Step 1. The words with a given set `s` of places of the last letter correspond to the words of
length `n - kᵣ` in the other letters. -/
theorem card_fibre (s : Finset (Fin n)) (hs : s.card = k (Fin.last r)) :
    Nat.card {w : Word n k // lastPlaces w.1 = s} =
      multinom (n - k (Fin.last r)) fun i : Fin r => k i.castSucc := by
  have h : sᶜ.card = n - k (Fin.last r) := by rw [Finset.card_compl, hs, Fintype.card_fin]
  symm
  refine Nat.card_eq_of_bijective (fun v => ⟨⟨fill s h v.1, fun i => ?_⟩, ?_⟩) ⟨?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · refine (Nat.card_congr (Equiv.subtypeEquivRight (fill_eq_last s h v.1))).trans ?_
      simpa using hs
    · rw [← card_read s h _ v.1 (fill_eq_last s h v.1) (fill_other s h v.1), v.2]
  · ext p
    simp [lastPlaces, fill_eq_last]
  · intro v v' hv
    apply Subtype.ext
    ext q : 1
    apply Fin.castSucc_injective
    rw [← fill_other s h, ← fill_other s h]
    exact congrFun (congrArg (fun a => a.1.1) hv) _
  · rintro ⟨w, hw⟩
    have hw' (p) : w.1 p = Fin.last r ↔ p ∈ s := by simp [← hw, lastPlaces]
    have hne (q) : w.1 (otherPlaces s h q) ≠ Fin.last r := by
      rw [Ne, hw']
      exact Finset.mem_compl.1 (otherPlaces s h q).2
    let v (q) : Fin r := (w.1 (otherPlaces s h q)).castPred (hne q)
    have hv (q) : w.1 (otherPlaces s h q) = (v q).castSucc := by simp [v]
    refine ⟨⟨v, fun i => (card_read s h w.1 v hw' hv i).trans (w.2 _)⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    ext p : 1
    change fill s h v p = w.1 p
    by_cases hp : p ∈ s
    · rw [(fill_eq_last s h v p).2 hp, (hw' p).2 hp]
    · have := fill_other s h v ((otherPlaces s h).symm ⟨p, Finset.mem_compl.2 hp⟩)
      rw [← hv] at this
      simpa using this

/-- Step 1. Split off the last letter. -/
theorem split_last (n : ℕ) (k : Fin (r + 1) → ℕ) :
    multinom n k = n.choose (k (Fin.last r)) *
      multinom (n - k (Fin.last r)) fun i : Fin r => k i.castSucc := by
  have hsub : Nat.card {s : Finset (Fin n) // s.card = k (Fin.last r)} =
      n.choose (k (Fin.last r)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]
  rw [← hsub, mul_comm]
  refine card_of_fibres (fun w : Word n k =>
    (⟨lastPlaces w.1, card_lastPlaces w⟩ : {s : Finset (Fin n) // s.card = k (Fin.last r)})) _ ?_
  rintro ⟨s, hs⟩
  rw [← card_fibre s hs]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w => Subtype.ext_iff)

/-- With one letter there is one word. -/
theorem one_letter (k : Fin 1 → ℕ) : multinom (k 0) k = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun v w => Subtype.ext (Subsingleton.elim _ _)⟩,
    ⟨⟨fun _ => 0, fun i => ?_⟩⟩⟩
  rw [Subsingleton.elim i 0, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl), Nat.card_fin]

/-- `comb.tally.multinomial.proof-by-choosing-places`: the same formula for the letters
`1, …, r + 1`, by induction on the number of letters. -/
theorem formula_by_places (r n : ℕ) (k : Fin (r + 1) → ℕ) (hn : n = ∑ i, k i) :
    (multinom n k : ℚ) = n.factorial / ∏ i, ((k i).factorial : ℚ) := by
  induction r generalizing n with
  | zero =>
    obtain rfl : n = k 0 := by simpa using hn
    have : ((k 0).factorial : ℚ) ≠ 0 := by exact_mod_cast (k 0).factorial_ne_zero
    simp [one_letter, this]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc] at hn
    have hle : k (Fin.last (r + 1)) ≤ n := by omega
    rw [split_last, Nat.cast_mul, ih _ (fun i => k i.castSucc) (by omega), Nat.cast_choose ℚ hle,
      Fin.prod_univ_castSucc (n := r + 1)]
    have h1 : ((n - k (Fin.last (r + 1))).factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have h2 : ((k (Fin.last (r + 1))).factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have h3 : ∏ i : Fin (r + 1), ((k i.castSucc).factorial : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast Nat.factorial_ne_zero _
    field_simp

end Places

end Arche.Lessons.First.W9Counting.Multinomial
