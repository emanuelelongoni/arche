import Arche.Lessons.Tilings.AztecFollow
import Arche.Lessons.Tilings.AztecRecursion

/-!
# The tilings of the Aztec diamond

The end of step 1 of `comb.tilings.aztec.proof`: the first steps up and the last steps down of the
paths are forced, and the rest lies in the diamond.
-/

namespace Arche.Lessons.Tilings.Aztec

open Schroeder Schroeder.Step Shared Counts
open scoped Classical

/-- The Aztec diamond: the rows `0, …, 2n - 1`, where row `y` consists of the squares `(x, y)`
with `-m ≤ x < m` for the smaller number `m` of `y + 1` and `2n - y`. -/
def diamond (n : ℕ) : Finset Cell :=
  (Finset.Ico (-(n : ℤ)) n ×ˢ Finset.Ico 0 (2 * n : ℤ)).filter fun c =>
    -(min (c.2 + 1) (2 * n - c.2)) ≤ c.1 ∧ c.1 < min (c.2 + 1) (2 * n - c.2)

/-- The rows have `2, 4, …, 2n, 2n, …, 4, 2` squares, and lie symmetrically to the line `x = 0`. -/
lemma diamond_rows (n : ℕ) :
    (∀ c ∈ diamond n, 0 ≤ c.2 ∧ c.2 < 2 * n) ∧
    (∀ x y : ℤ, (x, y) ∈ diamond n ↔ (-1 - x, y) ∈ diamond n) ∧
    (∀ j < n, ((diamond n).filter fun c => c.2 = (j : ℤ)).card = 2 * (j + 1)) ∧
    (∀ j < n, ((diamond n).filter fun c => c.2 = 2 * (n : ℤ) - 1 - j).card = 2 * (j + 1)) := by
  have row : ∀ (j : ℕ) (y : ℤ), j < n → (y = j ∨ y = 2 * n - 1 - j) →
      ((diamond n).filter fun c => c.2 = y).card = 2 * (j + 1) := by
    intro j y hj hy
    have : (diamond n).filter (fun c => c.2 = y) =
        Finset.Ico (-(j + 1 : ℤ)) (j + 1) ×ˢ {y} := by
      ext ⟨u, v⟩
      simp only [diamond, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_singleton]
      omega
    rw [this, Finset.card_product, Int.card_Ico, Finset.card_singleton]
    omega
  refine ⟨fun c hc => ?_, fun x y => ?_, fun j hj => row j _ hj (Or.inl rfl),
    fun j hj => row j _ hj (Or.inr rfl)⟩
  · simp only [diamond, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hc
    exact hc.1.2
  · simp only [diamond, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    omega

lemma mem_diamond {n : ℕ} {c : Cell} : c ∈ diamond n ↔ 0 ≤ c.2 ∧ c.2 < 2 * n ∧
    -(c.2 + 1) ≤ c.1 ∧ c.1 < c.2 + 1 ∧ -(2 * n - c.2) ≤ c.1 ∧ c.1 < 2 * n - c.2 := by
  simp only [diamond, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  omega

lemma diamond_subset (n : ℕ) : diamond n ⊆ big n := by
  intro c hc
  have := mem_diamond.1 hc
  exact mem_big.2 ⟨by omega, by omega, by omega, fun _ => by omega⟩

/-! ### The forced steps -/

lemma go_ups (p : Pt) (t : ℕ) : go p (List.replicate t U) = (p.1 + t, p.2 + t) := by
  simp [go, wd, ht, dx, dy]

section
variable {n : ℕ} {π : Fin n → List Step} (hπ : π ∈ Family False n)
include hπ

/-- By induction on `i`: the path from `src i` begins with `i` steps up. -/
lemma ups : ∀ i : ℕ, ∀ hi : i < n, ∀ t ≤ i, ∃ r, π ⟨i, hi⟩ = List.replicate t U ++ r := by
  intro i
  induction i with
  | zero => intro hi t ht; obtain rfl : t = 0 := by omega
            exact ⟨_, rfl⟩
  | succ i ihi =>
    intro hi t
    induction t with
    | zero => intro _; exact ⟨_, rfl⟩
    | succ t iht =>
      intro ht
      obtain ⟨r, e⟩ := iht (by omega)
      have lower : ∀ k ≤ i, ¬ On (src (i + 1)) (π ⟨i + 1, hi⟩) (-(2 * (i : ℤ) + 1) + k, k) := by
        intro k hk h
        obtain ⟨r', e'⟩ := ihi (by omega) k hk
        have := same_path hπ h (j := ⟨i, by omega⟩)
          ⟨_, _, e', by rw [go_ups]; ext <;> simp [src]⟩
        simp at this
      cases r with
      | nil =>
        have g := go_end hπ ⟨i + 1, hi⟩
        rw [e, List.append_nil, go_ups] at g
        simp only [src, snk, Prod.mk.injEq] at g; push_cast at g; omega
      | cons s r =>
        have e' : π ⟨i + 1, hi⟩ = (List.replicate t U ++ [s]) ++ r := by simp [e]
        have on : On (src (i + 1)) (π ⟨i + 1, hi⟩) (go (src (i + 1)) (List.replicate t U ++ [s])) :=
          ⟨_, _, e', rfl⟩
        have b := (bounds hπ e').1
        simp only at b
        rw [go_append, go_ups] at on b
        cases s with
        | U => exact ⟨r, by rw [e', List.replicate_succ']⟩
        | D =>
          have b' := b
          simp only [go, src, wd_cons, ht_cons, wd_nil, ht_nil, dx, dy] at b'
          have q : go ((src (i + 1)).1 + (t : ℤ), (src (i + 1)).2 + (t : ℤ)) [D] =
              (-(2 * (i : ℤ) + 1) + ((t - 1 : ℕ) : ℤ), ((t - 1 : ℕ) : ℤ)) := by
            ext <;> simp only [go, src, wd_cons, ht_cons, wd_nil, ht_nil, dx, dy] <;> omega
          exact absurd (q ▸ on) (lower (t - 1) (by omega))
        | F =>
          have q : go ((src (i + 1)).1 + (t : ℤ), (src (i + 1)).2 + (t : ℤ)) [F] =
              (-(2 * (i : ℤ) + 1) + (t : ℤ), (t : ℤ)) := by
            ext <;> simp only [go, src, wd_cons, ht_cons, wd_nil, ht_nil, dx, dy] <;> omega
          exact absurd (q ▸ on) (lower t (by omega))

/-- In the same way it ends with `i` steps down. -/
lemma downs : ∀ i : ℕ, ∀ hi : i < n, ∀ t ≤ i, ∃ r, π ⟨i, hi⟩ = r ++ List.replicate t D ∧
    go (src i) r = (2 * (i : ℤ) + 1 - t, (t : ℤ)) := by
  have reach : ∀ i : ℕ, ∀ hi : i < n, ∀ t r, π ⟨i, hi⟩ = r ++ List.replicate t D →
      go (src i) r = (2 * (i : ℤ) + 1 - t, (t : ℤ)) := by
    intro i hi t r e
    have g := go_end hπ ⟨i, hi⟩
    rw [e, go_append] at g
    have g1 := congrArg Prod.fst g
    have g2 := congrArg Prod.snd g
    simp [go, wd, ht, dx, dy, snk] at g1 g2
    ext <;> simp only [go, wd, ht] <;> omega
  suffices h : ∀ i : ℕ, ∀ hi : i < n, ∀ t ≤ i, ∃ r, π ⟨i, hi⟩ = r ++ List.replicate t D from
    fun i hi t ht => (h i hi t ht).imp fun r e => ⟨e, reach i hi t r e⟩
  intro i
  induction i with
  | zero => intro hi t ht; obtain rfl : t = 0 := by omega
            exact ⟨π ⟨0, hi⟩, by simp⟩
  | succ i ihi =>
    intro hi t
    induction t with
    | zero => intro _; exact ⟨π ⟨i + 1, hi⟩, by simp⟩
    | succ t iht =>
      intro ht
      obtain ⟨r, e⟩ := iht (by omega)
      have g := reach _ hi t r e
      have lower : ∀ k ≤ i, ¬ On (src (i + 1)) (π ⟨i + 1, hi⟩) (2 * (i : ℤ) + 1 - k, k) := by
        intro k hk h
        obtain ⟨r', e'⟩ := ihi (by omega) k hk
        have := same_path hπ h (j := ⟨i, by omega⟩) ⟨_, _, e', reach i _ k r' e'⟩
        simp at this
      rcases List.eq_nil_or_concat r with rfl | ⟨r, s, rfl⟩
      · simp only [go_nil, src, Prod.mk.injEq] at g; push_cast at g; omega
      · rw [List.concat_eq_append] at e g
        have e' : π ⟨i + 1, hi⟩ = r ++ ([s] ++ List.replicate t D) := by simp [e]
        have on : On (src (i + 1)) (π ⟨i + 1, hi⟩) (go (src (i + 1)) r) := ⟨_, _, e', rfl⟩
        have b := (bounds hπ e').1
        simp only at b
        rw [go_append] at g
        have g1 := congrArg Prod.fst g
        have g2 := congrArg Prod.snd g
        generalize go (src (i + 1)) r = q at on b g1 g2
        obtain ⟨x, y⟩ := q
        push_cast at g1
        cases s with
        | D => exact ⟨r, by rw [e', List.replicate_succ]; rfl⟩
        | U =>
          simp only [go, wd_cons, ht_cons, wd_nil, ht_nil, dx, dy] at g1 g2 b
          refine absurd ?_ (lower (t - 1) (by omega))
          convert on using 2 <;> push_cast [Nat.cast_sub (show 1 ≤ t by omega)] <;> omega
        | F =>
          simp only [go, wd_cons, ht_cons, wd_nil, ht_nil, dx, dy] at g1 g2
          refine absurd ?_ (lower t (by omega))
          convert on using 2 <;> omega

end

/-- The dominoes of the forced steps: upwards at the left and downwards at the right of the
diamond. -/
noncomputable def ramps (n : ℕ) : Finset (Finset Cell) :=
  (big n).powerset.filter fun d => ∃ p ∈ big n, (p.1 + p.2) % 2 = 1 ∧
    (p.1 < -(p.2 + 1) ∧ d = {p, (p.1, p.2 + 1)} ∨ p.2 < p.1 ∧ d = {p, (p.1, p.2 - 1)})

lemma dom_U (p : Cell) : dom p U = {p, (p.1, p.2 + 1)} := by
  rw [dom, white_val]; simp [dx, dy]
lemma dom_D (p : Cell) : dom p D = {p, (p.1, p.2 - 1)} := by
  rw [dom, white_val]; simp [dx, dy, sub_eq_add_neg]

/-- They tile the part of the region that is not in the diamond. -/
lemma ramps_tiling (n : ℕ) : IsTiling (big n \ diamond n) (ramps n) := by
  have key : ∀ d ∈ ramps n, ∃ p ∈ big n, (p.1 + p.2) % 2 = 1 ∧
      (p.1 < -(p.2 + 1) ∧ d = {p, (p.1, p.2 + 1)} ∨ p.2 < p.1 ∧ d = {p, (p.1, p.2 - 1)}) :=
    fun d hd => (Finset.mem_filter.1 hd).2
  refine ⟨fun d hd => ?_, fun d hd c cd => ?_, fun c hc => ?_⟩
  · obtain ⟨p, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := key d hd
    · exact ⟨_, _, by simp [Adj, RowAdj, ColAdj], rfl⟩
    · exact ⟨_, _, by simp [Adj, RowAdj, ColAdj], rfl⟩
  · refine Finset.mem_sdiff.2 ⟨Finset.mem_powerset.1 (Finset.mem_filter.1 hd).1 cd, fun h => ?_⟩
    have h := mem_diamond.1 h
    obtain ⟨p, -, o, ⟨l, rfl⟩ | ⟨l, rfl⟩⟩ := key d hd <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at cd <;>
      rcases cd with rfl | rfl <;> (try simp only at h) <;> omega
  · obtain ⟨cb, cd⟩ := Finset.mem_sdiff.1 hc
    rw [mem_diamond] at cd
    have b := mem_big.1 cb
    -- the black square of the domino
    have ex : ∃ p ∈ big n, (p.1 + p.2) % 2 = 1 ∧
        (p.1 < -(p.2 + 1) ∧ (c = p ∨ c = (p.1, p.2 + 1)) ∨
          p.2 < p.1 ∧ (c = p ∨ c = (p.1, p.2 - 1))) := by
      by_cases o : (c.1 + c.2) % 2 = 1
      · refine ⟨c, cb, o, ?_⟩
        rcases lt_or_ge c.1 0 with h | h
        · exact Or.inl ⟨by omega, Or.inl rfl⟩
        · exact Or.inr ⟨by omega, Or.inl rfl⟩
      · rcases lt_or_ge c.1 0 with h | h
        · have c0 : c.2 ≠ 0 := fun z => by have := b.2.2.2 z; omega
          exact ⟨(c.1, c.2 - 1), mem_big.2 ⟨by simp only; omega, by simp only; omega,
            by simp only; omega, fun _ => by simp only at *; omega⟩, by simp only; omega,
            Or.inl ⟨by simp only; omega, Or.inr (by simp)⟩⟩
        · exact ⟨(c.1, c.2 + 1), mem_big.2 ⟨by simp only; omega, by simp only; omega,
            by simp only; omega, fun _ => by simp only at *; omega⟩, by simp only; omega,
            Or.inr ⟨by simp only; omega, Or.inr (by simp)⟩⟩
    obtain ⟨p, hp, o, h⟩ := ex
    have bp := mem_big.1 hp
    have uniq : ∀ q ∈ big n, (q.1 + q.2) % 2 = 1 →
        (q.1 < -(q.2 + 1) ∧ (c = q ∨ c = (q.1, q.2 + 1)) ∨
          q.2 < q.1 ∧ (c = q ∨ c = (q.1, q.2 - 1))) → q = p := by
      intro q hq oq h'
      have bq := mem_big.1 hq
      simp only [Prod.ext_iff] at h h' ⊢
      omega
    rcases h with ⟨l, h⟩ | ⟨l, h⟩
    · have in' : ({p, (p.1, p.2 + 1)} : Finset Cell) ∈ ramps n := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, p, hp, o, Or.inl ⟨l, rfl⟩⟩
        refine Finset.insert_subset hp (Finset.singleton_subset_iff.2 (mem_big.2 ?_))
        exact ⟨by simp only; omega, by simp only; omega, by simp only; omega,
          fun z => by simp only at z; omega⟩
      refine ⟨_, ⟨in', by simpa using h⟩, ?_⟩
      rintro d ⟨hd, cd'⟩
      obtain ⟨q, hq, oq, ⟨l', rfl⟩ | ⟨l', rfl⟩⟩ := key d hd
      · rw [uniq q hq oq (Or.inl ⟨l', by simpa using cd'⟩)]
      · obtain rfl := uniq q hq oq (Or.inr ⟨l', by simpa using cd'⟩)
        omega
    · have p0 : p.2 ≠ 0 := fun z => by have := bp.2.2.2 z; omega
      have in' : ({p, (p.1, p.2 - 1)} : Finset Cell) ∈ ramps n := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, p, hp, o, Or.inr ⟨l, rfl⟩⟩
        refine Finset.insert_subset hp (Finset.singleton_subset_iff.2 (mem_big.2 ?_))
        exact ⟨by simp only; omega, by simp only; omega, by simp only; omega,
          fun z => by simp only at z ⊢; omega⟩
      refine ⟨_, ⟨in', by simpa using h⟩, ?_⟩
      rintro d ⟨hd, cd'⟩
      obtain ⟨q, hq, oq, ⟨l', rfl⟩ | ⟨l', rfl⟩⟩ := key d hd
      · obtain rfl := uniq q hq oq (Or.inl ⟨l', by simpa using cd'⟩)
        omega
      · rw [uniq q hq oq (Or.inr ⟨l', by simpa using cd'⟩)]

/-- Every tiling of the region contains the dominoes of the forced steps. -/
lemma ramps_forced {n : ℕ} {T : Finset (Finset Cell)} (hT : IsTiling (big n) T) : ramps n ⊆ T := by
  obtain ⟨π, hπ, rfl⟩ := exists_family hT
  intro d hd
  obtain ⟨p, hp, o, ⟨l, rfl⟩ | ⟨l, rfl⟩⟩ := (Finset.mem_filter.1 hd).2
  · have b := mem_big.1 hp
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le b.1
    obtain ⟨i, hi⟩ : ∃ i : ℕ, p.1 = -(2 * i + 1) + t :=
      ⟨((t - 1 - p.1) / 2).toNat, by omega⟩
    obtain ⟨r, e⟩ := ups hπ i (by omega) (t + 1) (by omega)
    refine (mem_tilingOf hπ).2 (Or.inl ⟨p, U, ⟨⟨i, by omega⟩, List.replicate t U, r, ?_, ?_⟩,
      (dom_U p).symm⟩)
    · rw [e, List.replicate_succ']; simp
    · rw [go_ups]; ext <;> simp only [src] <;> omega
  · have b := mem_big.1 hp
    have p0 : p.2 ≠ 0 := fun z => by have := b.2.2.2 z; omega
    obtain ⟨t, ht⟩ : ∃ t : ℕ, p.2 = t + 1 := ⟨(p.2 - 1).toNat, by omega⟩
    obtain ⟨i, hi⟩ : ∃ i : ℕ, p.1 = 2 * i + 1 - (t + 1) :=
      ⟨((p.1 + t) / 2).toNat, by omega⟩
    obtain ⟨r, e, g⟩ := downs hπ i (by omega) (t + 1) (by omega)
    refine (mem_tilingOf hπ).2 (Or.inl ⟨p, D, ⟨⟨i, by omega⟩, r, List.replicate t D, ?_, ?_⟩,
      (dom_D p).symm⟩)
    · rw [e, List.replicate_succ]
    · simp only
      rw [g]; ext <;> simp only <;> push_cast <;> omega

/-- Step 1. The number of the tilings of the Aztec diamond is the number of the families. -/
theorem count_diamond (n : ℕ) : count (diamond n) = P n := by
  have h := count_containing Finset.sdiff_subset (ramps_tiling n)
  rw [Finset.sdiff_sdiff_eq_self (diamond_subset n)] at h
  rw [← h, ← count_big, count]
  congr 1
  ext T
  exact ⟨fun h => h.1, fun h => ⟨h, ramps_forced h⟩⟩

/-- comb.tilings.aztec.proof. The Aztec diamond of order `n` has `2 ^ (n (n + 1) / 2)` tilings by
dominoes. -/
theorem certificate (n : ℕ) (_ : 1 ≤ n) :
    {T | IsTiling (diamond n) T}.ncard = 2 ^ (n * (n + 1) / 2) := by
  rw [← P_value, ← count_diamond, count]

end Arche.Lessons.Tilings.Aztec
