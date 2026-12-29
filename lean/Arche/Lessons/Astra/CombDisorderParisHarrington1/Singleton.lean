import Mathlib

namespace Arche.Lessons.Astra.CombDisorderParisHarrington1.Singleton

open Finset

/-- A monochromatic set of size at least `m`. With `large`, its size is also at
least its smallest element. -/
def Good (large : Bool) (m N : ℕ) {c : ℕ} (f : ℕ → Fin c) : Prop :=
  ∃ (Y : Finset ℕ) (b : ℕ) (i : Fin c), Y ⊆ Icc 1 N ∧ b ∈ Y ∧
    m ≤ Y.card ∧ (large = true → b ≤ Y.card) ∧
    ∀ x ∈ Y, b ≤ x ∧ f x = i

private lemma mono {large : Bool} {m M N c : ℕ} {f : ℕ → Fin c} (h : M ≤ N) :
    Good large m M f → Good large m N f := by
  rintro ⟨Y, b, i, hY, hb, hm, hl, hf⟩
  exact ⟨Y, b, i, hY.trans (Icc_subset_Icc_right h), hb, hm, hl, hf⟩

private lemma fibre_bound {large : Bool} {m N c : ℕ} {f : ℕ → Fin c}
    (bad : ¬ Good large m N f) (b : ℕ) (hb : b ∈ Icc 1 N)
    (first : ∀ x ∈ Icc 1 N, f x = f b → b ≤ x) :
    ((Icc 1 N).filter (fun x ↦ f x = f b)).card ≤
      if large then max (m - 1) (b - 1) else m - 1 := by
  classical
  by_contra! h
  let Y := (Icc 1 N).filter (fun x ↦ f x = f b)
  change (if large then max (m - 1) (b - 1) else m - 1) < Y.card at h
  have hbY : b ∈ Y := mem_filter.mpr ⟨hb, rfl⟩
  refine bad ⟨Y, b, f b, filter_subset _ _, hbY, ?_, ?_, ?_⟩
  · have lower : m - 1 < Y.card := by cases large <;> simp_all
    omega
  · intro hl
    have ub : b - 1 < Y.card := by simp only [hl, ite_true, max_lt_iff] at h; exact h.2
    omega
  · intro x hx
    obtain ⟨hs, hc⟩ := mem_filter.mp hx
    exact ⟨first x hs hc, hc⟩

private lemma large_upper {c m N : ℕ} (_hc : 1 ≤ c) {f : ℕ → Fin c}
    (bad : ¬ Good true m N f) : N ≤ 2^(c-1) * (m-1) := by
  classical
  let D := Icc 1 N
  let covered (T : Finset (Fin c)) := D.filter (fun n ↦ f n ∈ T)
  have sizeD : D.card = N := by simp [D]
  have growth (d : ℕ) : ∀ (T : Finset (Fin c)) (B : ℕ),
      c - T.card = d → (covered T).card ≤ B → m - 1 ≤ B → N ≤ 2^d * B := by
    induction d with
    | zero =>
      intro T B diff count _
      have card := T.card_le_univ
      rw [Fintype.card_fin] at card
      have all : T = univ := eq_univ_of_card T (by rw [Fintype.card_fin]; omega)
      simpa [covered, all, sizeD] using count
    | succ d ih =>
      intro T B diff count minBound
      by_cases full : covered T = D
      · have nB : N ≤ B := by rwa [full, sizeD] at count
        exact nB.trans (Nat.le_mul_of_pos_left B (by positivity))
      · have ne : (D \ covered T).Nonempty :=
          sdiff_nonempty.mpr (fun sub ↦ full (Subset.antisymm (filter_subset _ _) sub))
        let b := (D \ covered T).min' ne
        have hb := min'_mem (D \ covered T) ne
        have hbD := (mem_sdiff.mp hb).1
        have unused : f b ∉ T := fun h ↦ (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hbD, h⟩)
        have earlier : Icc 1 (b - 1) ⊆ covered T := by
          intro x hx
          have lt : x < b := by have := (mem_Icc.mp hx).2; have := (mem_Icc.mp hbD).1; omega
          have xD : x ∈ D := mem_Icc.mpr
            ⟨(mem_Icc.mp hx).1, lt.le.trans (mem_Icc.mp hbD).2⟩
          by_contra hn
          exact lt.not_ge (min'_le _ _ (mem_sdiff.mpr ⟨xD, hn⟩))
        have first : ∀ x ∈ Icc 1 N, f x = f b → b ≤ x := by
          intro x hx eq
          exact min'_le _ _ (mem_sdiff.mpr ⟨hx, fun h ↦ unused (eq ▸ (mem_filter.mp h).2)⟩)
        have pre : b - 1 ≤ B := by
          have a := (card_le_card earlier).trans count
          simpa using a
        have fiber : (D.filter (fun x ↦ f x = f b)).card ≤ B := by
          have bound := fibre_bound bad b hbD first
          exact bound.trans (max_le minBound pre)
        have extend : covered (insert (f b) T) =
            covered T ∪ D.filter (fun x ↦ f x = f b) := by
          ext x
          simp [covered, or_comm, and_or_left]
        have bc : (covered (insert (f b) T)).card ≤ 2 * B := by
          rw [extend]
          have := card_union_le (covered T) (D.filter (fun x ↦ f x = f b))
          omega
        have diff' : c - (insert (f b) T).card = d := by rw [card_insert_of_notMem unused]; omega
        have result := ih (insert (f b) T) (2 * B) diff' bc (by omega)
        simpa [pow_succ, Nat.mul_assoc] using result
  rcases Nat.eq_zero_or_pos N with rfl | npos
  · exact Nat.zero_le _
  · have h1 : 1 ∈ D := mem_Icc.mpr ⟨le_rfl, npos⟩
    have first : ∀ x ∈ Icc 1 N, f x = f 1 → 1 ≤ x := fun _ hx _ ↦ (mem_Icc.mp hx).1
    have once : (covered {f 1}).card ≤ m - 1 := by
      simpa [covered, D] using fibre_bound bad 1 h1 first
    exact growth (c-1) {f 1} (m-1) (by simp) once le_rfl

private lemma plain_upper {c m N : ℕ} {f : ℕ → Fin c}
    (bad : ¬ Good false m N f) : N ≤ c * (m-1) := by
  classical
  let D := Icc 1 N
  let F (i : Fin c) := D.filter (fun x ↦ f x = i)
  have cnt (i : Fin c) : (F i).card ≤ m - 1 := by
    by_cases nonempty : (F i).Nonempty
    · let b := (F i).min' nonempty
      obtain ⟨hb, bi⟩ := mem_filter.mp (min'_mem _ nonempty)
      have least : ∀ x ∈ Icc 1 N, f x = f b → b ≤ x :=
        fun x hx hx' ↦ min'_le _ _ (mem_filter.mpr ⟨hx, hx'.trans bi⟩)
      have bi' : f b = i := bi
      simpa [F, D, bi'] using fibre_bound bad b hb least
    · rw [not_nonempty_iff_eq_empty.mp nonempty, card_empty]
      exact Nat.zero_le _
  calc
    N = D.card := by simp [D]
    _ ≤ (univ.biUnion F).card := card_le_card fun x hx ↦
      mem_biUnion.mpr ⟨f x, mem_univ _, mem_filter.mpr ⟨hx, rfl⟩⟩
    _ ≤ c * (m - 1) := by
      simpa using card_biUnion_le_card_mul (univ : Finset (Fin c)) F (m - 1) (fun i _ ↦ cnt i)

private lemma one_colour (large : Bool) (m : ℕ) :
    ∃ f : ℕ → Fin 1, ¬ Good large m (m-1) f := by
  refine ⟨fun _ ↦ 0, ?_⟩
  rintro ⟨Y, b, i, hY, hb, hcard, _, _⟩
  have c := card_le_card hY
  simp at c
  have := card_pos.mpr ⟨b, hb⟩
  omega

private lemma extend {large : Bool} {c m M w : ℕ} {f : ℕ → Fin c}
    (bad : ¬ Good large m M f)
    (width : if large then w ≤ M else w < m) :
    ∃ g : ℕ → Fin (c+1), ¬ Good large m (M+w) g := by
  let g (x : ℕ) := if x ≤ M then (f x).castSucc else Fin.last c
  refine ⟨g, ?_⟩
  rintro ⟨Y, b, i, sub, hb, big, hl, uniform⟩
  by_cases last : i = Fin.last c
  · have region : Y ⊆ Ioc M (M+w) := by
      intro x hx
      have gt : M < x := by
        by_contra! hx'
        have e := (uniform x hx).2
        simp only [last, g, ite_eq_left hx'] at e
        exact Fin.castSucc_ne_last _ e
      exact mem_Ioc.mpr ⟨gt, (mem_Icc.mp (sub hx)).2⟩
    have count : Y.card ≤ w := by simpa using card_le_card region
    have first := (mem_Ioc.mp (region hb)).1
    cases large
    · simp at width
      omega
    · simp at width
      have := hl rfl
      omega
  · have pre : ∀ x ∈ Y, x ≤ M := by
      intro x hx
      by_contra! hn
      have e := (uniform x hx).2
      simp only [g, ite_eq_right (not_le_of_gt hn)] at e
      exact last e.symm
    refine bad ⟨Y, b, f b, fun x hx ↦ mem_Icc.mpr ⟨(mem_Icc.mp (sub hx)).1, pre x hx⟩,
      hb, big, hl, ?_⟩
    intro x hx
    have e := (uniform x hx).2.trans (uniform b hb).2.symm
    simp only [g, ite_eq_left (pre x hx), ite_eq_left (pre b hb)] at e
    exact ⟨(uniform x hx).1, Fin.castSucc_injective _ e⟩

private lemma large_lower (k m : ℕ) : ∃ f : ℕ → Fin (k+1), ¬ Good true m (2^k*(m-1)) f := by
  induction k with
  | zero => simpa using one_colour true m
  | succ k ih =>
    obtain ⟨f, bad⟩ := ih
    obtain ⟨g, hg⟩ := extend (w := 2^k*(m-1)) bad (by simp)
    have e : 2^(k+1)*(m-1) = 2^k*(m-1) + 2^k*(m-1) := by rw [pow_succ]; ring
    exact ⟨g, e.symm ▸ hg⟩

private lemma plain_lower (k m : ℕ) (hm : 1 ≤ m) :
    ∃ f : ℕ → Fin (k+1), ¬ Good false m ((k+1)*(m-1)) f := by
  induction k with
  | zero => simpa using one_colour false m
  | succ k ih =>
    obtain ⟨f, bad⟩ := ih
    obtain ⟨g, hg⟩ := extend (w := m - 1) bad (by simpa using Nat.sub_lt (show 0 < m by omega) (by decide : 0 < 1))
    exact ⟨g, by simpa only [Nat.succ_mul, Nat.succ_eq_add_one] using hg⟩

/-- comb.disorder.large-single.proof. Both least cutoffs, expressed by exact equivalences
for every cutoff `N`. -/
theorem certificate (c m N : ℕ) (hc : 1 ≤ c) (hm : 1 ≤ m) :
    ((∀ f : ℕ → Fin c, Good true m N f) ↔ 2^(c-1)*(m-1) + 1 ≤ N) ∧
    ((∀ f : ℕ → Fin c, Good false m N f) ↔ c*(m-1) + 1 ≤ N) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Nat.add_comm 1 k] at *
  have largeBad := large_lower k m
  have plainBad := plain_lower k m hm
  constructor
  · constructor
    · intro all
      by_contra! low
      have lt : N ≤ 2^k * (m-1) := by simpa using (show N ≤ 2^(k+1-1)*(m-1) by omega)
      obtain ⟨f, bf⟩ := largeBad
      exact bf (mono lt (all f))
    · intro above f
      by_contra bf
      have := large_upper (by omega : 1 ≤ k+1) bf
      omega
  · constructor
    · intro all
      by_contra! low
      obtain ⟨f, bf⟩ := plainBad
      exact bf (mono (by omega) (all f))
    · intro above f
      by_contra bf
      have := plain_upper bf
      omega

end Arche.Lessons.Astra.CombDisorderParisHarrington1.Singleton
