import Mathlib

/-!
Certificates for claims of the inquiry on continuity (`library/inquiries/continuity`): how often a
continuous function takes its values, wobbling tables, cuts in halves, beads, the chord of every
length and the two climbers.
-/

namespace Arche.Lessons.Claims.Cont1

open Set MeasureTheory Filter
open scoped Topology

/-! ### Counting preimages -/

/-- Disjoint open intervals on whose ends `f` lies on both sides of `h` give as many preimages. -/
lemma card_le_preimages {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ContinuousOn f I)
    {n : ℕ} (hn : 0 < n) (count : ∀ v ∈ f '' I, (I ∩ f ⁻¹' {v}).ncard = n)
    {ι : Type*} [Fintype ι] [Nonempty ι] (l r : ι → ℝ) (lr : ∀ i, l i < r i)
    (lI : ∀ i, l i ∈ I) (rI : ∀ i, r i ∈ I)
    (dis : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i) (h : ℝ)
    (mid : ∀ i, h ∈ uIoo (f (l i)) (f (r i))) : Fintype.card ι ≤ n := by
  have sub : ∀ i, Icc (l i) (r i) ⊆ I := fun i => hI.out (lI i) (rI i)
  have ex : ∀ i, ∃ c ∈ Ioo (l i) (r i), f c = h := by
    intro i
    have c : ContinuousOn f (uIcc (l i) (r i)) := by
      rw [uIcc_of_le (lr i).le]; exact hf.mono (sub i)
    have hm := mid i
    have : h ∈ f '' uIcc (l i) (r i) := intermediate_value_uIcc c (Ioo_subset_Icc_self hm)
    rw [uIcc_of_le (lr i).le] at this
    obtain ⟨x, hx, e⟩ := this
    have n1 : x ≠ l i := by
      rintro rfl; rw [e] at hm; unfold uIoo at hm
      rcases le_total h (f (r i)) with q | q
      · rw [min_eq_left q, max_eq_right q] at hm; exact lt_irrefl _ hm.1
      · rw [min_eq_right q, max_eq_left q] at hm; exact lt_irrefl _ hm.2
    have n2 : x ≠ r i := by
      rintro rfl; rw [e] at hm; unfold uIoo at hm
      rcases le_total (f (l i)) h with q | q
      · rw [min_eq_left q, max_eq_right q] at hm; exact lt_irrefl _ hm.2
      · rw [min_eq_right q, max_eq_left q] at hm; exact lt_irrefl _ hm.1
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 n1.symm, lt_of_le_of_ne hx.2 n2⟩, e⟩
  choose c hc e using ex
  have inj : Function.Injective c := by
    intro i j hij
    by_contra ne
    have a := hc i
    have b := hc j
    rw [← hij] at b
    rcases dis i j ne with d | d
    · linarith [a.2, b.1]
    · linarith [a.1, b.2]
  have hcI : ∀ i, c i ∈ I := fun i => sub i (Ioo_subset_Icc_self (hc i))
  have hv : h ∈ f '' I := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨c i, hcI i, e i⟩
  have card := count h hv
  have fin : (I ∩ f ⁻¹' {h}).Finite := finite_of_ncard_pos (by omega)
  have : (range c).ncard ≤ n := by
    rw [← card]
    apply ncard_le_ncard _ fin
    rintro _ ⟨i, rfl⟩
    exact ⟨hcI i, e i⟩
  rwa [← image_univ, ncard_image_of_injective _ inj, ncard_univ, Nat.card_eq_fintype_card] at this

lemma sorted_preimages {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ} (hn : 0 < n) (v : ℝ)
    (card : (I ∩ f ⁻¹' {v}).ncard = n) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ (∀ i, y i ∈ I ∧ f (y i) = v) ∧
      ∀ z ∈ I, f z = v → ∃ i, y i = z := by
  have fin : (I ∩ f ⁻¹' {v}).Finite := finite_of_ncard_pos (by omega)
  have c : fin.toFinset.card = n := by rw [← ncard_eq_toFinset_card _ fin, card]
  refine ⟨fin.toFinset.orderEmbOfFin c, (fin.toFinset.orderEmbOfFin c).strictMono, ?_, ?_⟩
  · intro i
    have := fin.toFinset.orderEmbOfFin_mem c i
    rw [fin.mem_toFinset] at this
    exact this
  · intro z zI zv
    have : z ∈ range (fin.toFinset.orderEmbOfFin c) := by
      rw [Finset.range_orderEmbOfFin]
      simpa using ⟨zI, zv⟩
    exact this

/-- Points separating a strictly increasing family in `[a, b]`. -/
lemma separators {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (mono : StrictMono y) (a b : ℝ)
    (ya : ∀ i, a ≤ y i) (yb : ∀ i, y i ≤ b) :
    ∃ z : ℕ → ℝ, z 0 = a ∧ z n = b ∧ (∀ i : Fin n, z i ≤ y i ∧ y i ≤ z (i + 1)) ∧
      (∀ i : Fin n, (i : ℕ) ≠ 0 → z i < y i) ∧ (∀ i : Fin n, (i : ℕ) + 1 ≠ n → y i < z (i + 1)) ∧
      (∀ k, 0 < k → k < n → (∀ i, y i ≠ z k) ∧ a < z k ∧ z k < b) ∧
      (∀ i j : Fin n, i < j → z (i + 1) ≤ z j) ∧ (∀ k ≤ n, a ≤ z k ∧ z k ≤ b) := by
  let z : ℕ → ℝ := fun k =>
    if h0 : k = 0 then a else if h : k < n then (y ⟨k - 1, by omega⟩ + y ⟨k, h⟩) / 2 else b
  have zmid : ∀ k (h0 : k ≠ 0) (h : k < n), z k = (y ⟨k - 1, by omega⟩ + y ⟨k, h⟩) / 2 := by
    intro k h0 h; simp only [z, dif_neg h0, dif_pos h]
  have lt : ∀ k (h0 : k ≠ 0) (h : k < n), y ⟨k - 1, by omega⟩ < z k ∧ z k < y ⟨k, h⟩ := by
    intro k h0 h
    have : y ⟨k - 1, by omega⟩ < y ⟨k, h⟩ := mono (by rw [Fin.lt_def]; simp only; omega)
    rw [zmid k h0 h]; constructor <;> linarith
  have z0 : z 0 = a := by simp [z]
  have zn : z n = b := by
    have : n ≠ 0 := by omega
    simp [z, this]
  have zl : ∀ i : Fin n, (i : ℕ) ≠ 0 → z i < y i := fun i h => (lt i h i.2).2
  have zr : ∀ i : Fin n, (i : ℕ) + 1 ≠ n → y i < z (i + 1) := by
    intro i h
    have := (lt (i + 1) (by omega) (by omega)).1
    simpa using this
  have zz : ∀ i : Fin n, z i ≤ y i ∧ y i ≤ z (i + 1) := by
    intro i
    constructor
    · by_cases h : (i : ℕ) = 0
      · rw [h, z0]; exact ya i
      · exact (zl i h).le
    · by_cases h : (i : ℕ) + 1 = n
      · rw [h, zn]; exact yb i
      · exact (zr i h).le
  have mid : ∀ k, 0 < k → k < n → (∀ i, y i ≠ z k) ∧ a < z k ∧ z k < b := by
    intro k k0 kn
    have h := lt k (by omega) kn
    refine ⟨fun i e => ?_, (ya _).trans_lt h.1, h.2.trans_le (yb _)⟩
    rw [← e] at h
    have h1 := mono.lt_iff_lt.mp h.1
    have h2 := mono.lt_iff_lt.mp h.2
    rw [Fin.lt_def] at h1 h2; simp only at h1 h2; omega
  refine ⟨z, z0, zn, zz, zl, zr, mid, ?_, ?_⟩
  · intro i j ij
    have ij' : (i : ℕ) < j := ij
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt ij') with e | e
    · rw [← e]
    · have h1 := zz ⟨i + 1, by omega⟩
      have h2 := (zl j (by omega)).le
      have h3 : y ⟨i + 1, by omega⟩ < y j := mono (by rw [Fin.lt_def]; exact e)
      have h4 := (lt j (by omega) j.2).1
      have h5 : y ⟨i + 1, by omega⟩ ≤ y ⟨j - 1, by omega⟩ :=
        mono.monotone (by rw [Fin.le_def]; simp only; omega)
      exact h1.1.trans (h5.trans h4.le)
  · intro k kn
    by_cases h0 : k = 0
    · subst h0; rw [z0]; exact ⟨le_rfl, (ya ⟨0, hn⟩).trans (yb _)⟩
    by_cases h : k = n
    · subst h; rw [zn]; exact ⟨(ya ⟨0, hn⟩).trans (yb _), le_rfl⟩
    have := mid k (by omega) (by omega)
    exact ⟨this.2.1.le, this.2.2.le⟩

/-! ### No even number -/

lemma without_two_aux {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hf : ContinuousOn f I)
    {n : ℕ} (hn : 2 ≤ n) (count : ∀ v ∈ f '' I, (I ∩ f ⁻¹' {v}).ncard = n)
    (v : ℝ) (x : Fin n → ℝ) (mono : StrictMono x) (xv : ∀ i, x i ∈ I ∧ f (x i) = v)
    (all : ∀ z ∈ I, f z = v → ∃ i, x i = z)
    (m : ℕ → ℝ) (hm : ∀ i (h : i + 1 < n), m i ∈ Ioo (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩))
    (P : Finset ℕ) (Pn : ∀ i ∈ P, i + 1 < n) (Pv : ∀ i ∈ P, v < f (m i))
    (Pc : 2 * P.card = n) : False := by
  have n0 : 0 < n := by omega
  have Pne : P.Nonempty := Finset.card_pos.mp (by omega)
  set x0 := x ⟨0, n0⟩ with hx0
  set x1 := x ⟨n - 1, by omega⟩ with hx1
  have mI : ∀ i, i + 1 < n → m i ∈ I := fun i h =>
    hI.out (xv _).1 (xv _).1 (Ioo_subset_Icc_self (hm i h))
  -- the two halves of the parts above `v`
  let L : ℕ → Bool → ℝ := fun i s => if h : i + 1 < n then (bif s then m i else x ⟨i, by omega⟩) else 0
  let R : ℕ → Bool → ℝ := fun i s => if h : i + 1 < n then (bif s then x ⟨i + 1, h⟩ else m i) else 0
  have part : ∀ i (h : i + 1 < n) s, L i s < R i s ∧ L i s ∈ I ∧ R i s ∈ I ∧
      x ⟨i, by omega⟩ ≤ L i s ∧ R i s ≤ x ⟨i + 1, h⟩ := by
    intro i h s
    have := hm i h
    cases s <;> simp only [L, R, dif_pos h, cond_true, cond_false]
    · exact ⟨this.1, (xv _).1, mI i h, le_rfl, this.2.le⟩
    · exact ⟨this.2, mI i h, (xv _).1, this.1.le, le_rfl⟩
  have dis : ∀ p q : {i // i ∈ P} × Bool, p ≠ q →
      R p.1 p.2 ≤ L q.1 q.2 ∨ R q.1 q.2 ≤ L p.1 p.2 := by
    rintro ⟨⟨i, hi⟩, s⟩ ⟨⟨j, hj⟩, t⟩ ne
    have pi := part i (Pn i hi) s
    have pj := part j (Pn j hj) t
    rcases lt_trichotomy i j with h | h | h
    · left
      have : x ⟨i + 1, Pn i hi⟩ ≤ x ⟨j, by have := Pn j hj; omega⟩ :=
        mono.monotone (by rw [Fin.le_def]; simp only; omega)
      exact pi.2.2.2.2.trans (this.trans pj.2.2.2.1)
    · subst h
      cases s <;> cases t
      · exact absurd rfl ne
      · left; simp [L, R, Pn i hi]
      · right; simp [L, R, Pn i hi]
      · exact absurd rfl ne
    · right
      have : x ⟨j + 1, Pn j hj⟩ ≤ x ⟨i, by have := Pn i hi; omega⟩ :=
        mono.monotone (by rw [Fin.le_def]; simp only; omega)
      exact pj.2.2.2.2.trans (this.trans pi.2.2.2.1)
  have between : ∀ h, v < h → (∀ i ∈ P, h < f (m i)) → ∀ p : {i // i ∈ P} × Bool,
      h ∈ uIoo (f (L p.1 p.2)) (f (R p.1 p.2)) := by
    rintro h vh hh ⟨⟨i, hi⟩, s⟩
    have hin := Pn i hi
    have hi' := hh i hi
    cases s <;> simp only [L, R, dif_pos hin, cond_true, cond_false]
    · rw [(xv _).2]; exact Ioo_subset_uIoo ⟨vh, hi'⟩
    · rw [(xv _).2, uIoo_comm]; exact Ioo_subset_uIoo ⟨vh, hi'⟩
  have cardP : Fintype.card ({i // i ∈ P} × Bool) = n := by
    simp [Fintype.card_prod]; omega
  have : Nonempty {i // i ∈ P} := Pne.to_subtype
  -- outside the preimages the function is below `v`
  have outer : ∀ z ∈ I, z < x0 ∨ x1 < z → f z < v := by
    intro z zI zo
    rcases lt_trichotomy (f z) v with h | h | h
    · exact h
    · obtain ⟨i, hi⟩ := all z zI h
      have h0 : x0 ≤ x i := mono.monotone (by rw [Fin.le_def]; simp)
      have h1 : x i ≤ x1 := mono.monotone (by rw [Fin.le_def]; simp only; omega)
      rcases zo with zo | zo <;> linarith
    exfalso
    obtain ⟨e, ve, eb⟩ : ∃ e, v < e ∧ e < (P.image (fun i => f (m i)) ∪ {f z}).min'
        ((Finset.singleton_nonempty _).mono Finset.subset_union_right) := by
      apply exists_between
      rw [Finset.lt_min'_iff]
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        exact Pv i hi
      · rw [Finset.mem_singleton.mp hw]; exact h
    rw [Finset.lt_min'_iff] at eb
    have ez : e < f z := eb _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have em : ∀ i ∈ P, e < f (m i) := fun i hi =>
      eb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
    have lr : ∃ l r : ℝ, l < r ∧ l ∈ I ∧ r ∈ I ∧ (r ≤ x0 ∨ x1 ≤ l) ∧ e ∈ uIoo (f l) (f r) := by
      rcases zo with zo | zo
      · refine ⟨z, x0, zo, zI, (xv _).1, Or.inl le_rfl, ?_⟩
        rw [hx0, (xv _).2, uIoo_comm]; exact Ioo_subset_uIoo ⟨ve, ez⟩
      · refine ⟨x1, z, zo, (xv _).1, zI, Or.inr le_rfl, ?_⟩
        rw [hx1, (xv _).2]; exact Ioo_subset_uIoo ⟨ve, ez⟩
    obtain ⟨l, r, lr, lI, rI, side, he⟩ := lr
    have key := card_le_preimages hI hf n0 count
      (ι := Option ({i // i ∈ P} × Bool))
      (fun o => o.elim l (fun p => L p.1 p.2)) (fun o => o.elim r (fun p => R p.1 p.2))
      (by
        rintro (_ | ⟨⟨i, hi⟩, s⟩)
        · exact lr
        · exact (part i (Pn i hi) s).1)
      (by
        rintro (_ | ⟨⟨i, hi⟩, s⟩)
        · exact lI
        · exact (part i (Pn i hi) s).2.1)
      (by
        rintro (_ | ⟨⟨i, hi⟩, s⟩)
        · exact rI
        · exact (part i (Pn i hi) s).2.2.1)
      (by
        have inside : ∀ p : {i // i ∈ P} × Bool, x0 ≤ L p.1 p.2 ∧ R p.1 p.2 ≤ x1 := by
          rintro ⟨⟨i, hi⟩, s⟩
          have p := part i (Pn i hi) s
          have hin := Pn i hi
          have h0 : x0 ≤ x ⟨i, by omega⟩ := mono.monotone (by rw [Fin.le_def]; simp)
          have h1 : x ⟨i + 1, hin⟩ ≤ x1 := mono.monotone (by rw [Fin.le_def]; simp only; omega)
          exact ⟨h0.trans p.2.2.2.1, p.2.2.2.2.trans h1⟩
        rintro (_ | p) (_ | q) ne
        · exact absurd rfl ne
        · rcases side with h | h
          · exact Or.inl (h.trans (inside q).1)
          · exact Or.inr ((inside q).2.trans h)
        · rcases side with h | h
          · exact Or.inr (h.trans (inside p).1)
          · exact Or.inl ((inside p).2.trans h)
        · exact dis p q (fun e => ne (by rw [e])))
      e
      (by
        rintro (_ | p)
        · exact he
        · exact between e ve em p)
    rw [Fintype.card_option, cardP] at key
    omega
  -- hence there is a greatest value, taken between the preimages of `v`
  have x01 : x0 ≤ x1 := mono.monotone (by rw [Fin.le_def]; simp)
  have sub : Icc x0 x1 ⊆ I := hI.out (xv _).1 (xv _).1
  obtain ⟨p, hp, pmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr x01) (hf.mono sub)
  set M := f p with hM
  have vM : v < M := by
    obtain ⟨i, hi⟩ := Pne
    have hin := Pn i hi
    have h0 : x0 ≤ x ⟨i, by omega⟩ := mono.monotone (by rw [Fin.le_def]; simp)
    have h1 : x ⟨i + 1, hin⟩ ≤ x1 := mono.monotone (by rw [Fin.le_def]; simp only; omega)
    have := hm i hin
    exact (Pv i hi).trans_le (pmax ⟨h0.trans this.1.le, this.2.le.trans h1⟩)
  have top : ∀ z ∈ I, f z ≤ M := by
    intro z zI
    by_cases h : z ∈ Icc x0 x1
    · exact pmax h
    · have : z < x0 ∨ x1 < z := by
        rw [mem_Icc, not_and_or, not_le, not_le] at h; exact h
      exact ((outer z zI this).trans vM).le
  obtain ⟨y, ym, yM, _⟩ := sorted_preimages n0 M (count M ⟨p, sub hp, rfl⟩)
  have yin : ∀ i, x0 < y i ∧ y i < x1 := by
    intro i
    have yI := (yM i).1
    have fy := (yM i).2
    have ne0 : y i ≠ x0 := fun e => by
      rw [e, hx0, (xv _).2] at fy; exact vM.ne fy
    have ne1 : y i ≠ x1 := fun e => by
      rw [e, hx1, (xv _).2] at fy; exact vM.ne fy
    constructor
    · refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) ne0.symm
      have := outer _ yI (Or.inl h)
      linarith
    · refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) ne1
      have := outer _ yI (Or.inr h)
      linarith
  obtain ⟨z, z0, zn, zz, zl, zr, zmid, zord, zin⟩ :=
    separators n0 y ym x0 x1 (fun i => (yin i).1.le) (fun i => (yin i).2.le)
  have zI : ∀ k ≤ n, z k ∈ I := fun k h => sub (zin k h)
  have zlt : ∀ k ≤ n, f (z k) < M := by
    intro k kn
    by_cases h0 : k = 0
    · rw [h0, z0, hx0, (xv _).2]; exact vM
    by_cases h : k = n
    · rw [h, zn, hx1, (xv _).2]; exact vM
    have := zmid k (by omega) (by omega)
    refine lt_of_le_of_ne (top _ (zI k kn)) fun e => ?_
    obtain ⟨y', ym', _, yall'⟩ := sorted_preimages n0 M (count M ⟨p, sub hp, rfl⟩)
    obtain ⟨y'', ym'', yM'', yall''⟩ := sorted_preimages n0 M (count M ⟨p, sub hp, rfl⟩)
    have rng : range y = range y'' := by
      have fin : (I ∩ f ⁻¹' {M}).Finite := finite_of_ncard_pos (by rw [count M ⟨p, sub hp, rfl⟩]; omega)
      have a : range y = I ∩ f ⁻¹' {M} := by
        refine eq_of_subset_of_ncard_le ?_ ?_ fin
        · rintro _ ⟨i, rfl⟩; exact yM i
        · rw [count M ⟨p, sub hp, rfl⟩, ← image_univ, ncard_image_of_injective _ ym.injective,
            ncard_univ, Nat.card_fin]
      have b : I ∩ f ⁻¹' {M} ⊆ range y'' := fun w hw => yall'' w hw.1 hw.2
      rw [a]
      exact Subset.antisymm b (by rintro _ ⟨i, rfl⟩; exact yM'' i)
    have : z k ∈ range y'' := yall'' _ (zI k kn) e
    rw [← rng] at this
    obtain ⟨i, hi⟩ := this
    exact (zmid k (by omega) (by omega)).1 i hi
  obtain ⟨e, eM, ez⟩ : ∃ e, e < M ∧ ∀ k ≤ n, f (z k) < e := by
    obtain ⟨e, h1, h2⟩ := exists_between (show
      ((Finset.range (n + 1)).image (fun k => f (z k))).max'
        ((Finset.nonempty_range_add_one).image _) < M by
        rw [Finset.max'_lt_iff]
        intro w hw
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
        exact zlt k (by rw [Finset.mem_range] at hk; omega))
    refine ⟨e, h2, fun k kn => lt_of_le_of_lt ?_ h1⟩
    exact Finset.le_max' _ (f (z k)) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
  have : Nonempty (Fin n × Bool) := ⟨(⟨0, n0⟩, true)⟩
  have zy : ∀ i : Fin n, z i < y i ∧ y i < z (i + 1) := by
    intro i
    constructor
    · by_cases h : (i : ℕ) = 0
      · rw [h, z0]; exact (yin i).1
      · exact zl i h
    · by_cases h : (i : ℕ) + 1 = n
      · rw [h, zn]; exact (yin i).2
      · exact zr i h
  have key := card_le_preimages hI hf n0 count (ι := Fin n × Bool)
    (fun q => bif q.2 then y q.1 else z q.1) (fun q => bif q.2 then z (q.1 + 1) else y q.1)
    (by rintro ⟨i, _ | _⟩ <;> simp [(zy i).1, (zy i).2])
    (by
      rintro ⟨i, _ | _⟩
      · exact zI i (by omega)
      · exact (yM i).1)
    (by
      rintro ⟨i, _ | _⟩
      · exact (yM i).1
      · exact zI (i + 1) (by omega))
    (by
      have inside : ∀ q : Fin n × Bool, z q.1 ≤ (bif q.2 then y q.1 else z q.1) ∧
          (bif q.2 then z (q.1 + 1) else y q.1) ≤ z (q.1 + 1) := by
        rintro ⟨i, _ | _⟩
        · exact ⟨le_rfl, (zz i).2⟩
        · exact ⟨(zz i).1, le_rfl⟩
      rintro ⟨i, s⟩ ⟨j, t⟩ ne
      rcases lt_trichotomy i j with h | h | h
      · left
        exact (inside (i, s)).2.trans ((zord i j h).trans (inside (j, t)).1)
      · subst h
        cases s <;> cases t
        · exact absurd rfl ne
        · left; exact le_rfl
        · right; exact le_rfl
        · exact absurd rfl ne
      · right
        exact (inside (j, t)).2.trans ((zord j i h).trans (inside (i, s)).1))
    e
    (by
      rintro ⟨i, _ | _⟩
      · simp only [cond_false]
        rw [(yM i).2]; exact Ioo_subset_uIoo ⟨ez i (by omega), eM⟩
      · simp only [cond_true]
        rw [(yM i).2, uIoo_comm]; exact Ioo_subset_uIoo ⟨ez (i + 1) (by omega), eM⟩)
  simp at key
  omega

/-- `without-two`: on an interval with more than one point, no continuous function takes each of its
values exactly `n` times for an even `n ≥ 2`. -/
theorem without_two (I : Set ℝ) (hI : I.OrdConnected) (nt : I.Nontrivial) (n : ℕ) (hn : 2 ≤ n)
    (even : Even n) (f : ℝ → ℝ) (hf : ContinuousOn f I) :
    ¬ ∀ v ∈ f '' I, (I ∩ f ⁻¹' {v}).ncard = n := by
  intro count
  have n0 : 0 < n := by omega
  obtain ⟨a, ha⟩ := nt.nonempty
  set v := f a
  obtain ⟨x, mono, xv, all⟩ := sorted_preimages n0 v (count v ⟨a, ha, rfl⟩)
  let m : ℕ → ℝ := fun i => if h : i + 1 < n then (x ⟨i, by omega⟩ + x ⟨i + 1, h⟩) / 2 else 0
  have hm : ∀ i (h : i + 1 < n), m i ∈ Ioo (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩) := by
    intro i h
    have : x ⟨i, by omega⟩ < x ⟨i + 1, h⟩ := mono (by rw [Fin.lt_def]; simp)
    simp only [m, dif_pos h]
    constructor <;> linarith
  have ne : ∀ i, i + 1 < n → f (m i) ≠ v := by
    intro i h e
    have mI : m i ∈ I := hI.out (xv _).1 (xv _).1 (Ioo_subset_Icc_self (hm i h))
    obtain ⟨j, hj⟩ := all _ mI e
    have h1 := (hm i h).1
    have h2 := (hm i h).2
    rw [← hj] at h1 h2
    have a1 := mono.lt_iff_lt.mp h1
    have a2 := mono.lt_iff_lt.mp h2
    rw [Fin.lt_def] at a1 a2; simp only at a1 a2; omega
  set P := (Finset.range (n - 1)).filter (fun i => v < f (m i)) with hP
  set Q := (Finset.range (n - 1)).filter (fun i => ¬ v < f (m i)) with hQ
  have PQ : P.card + Q.card = n - 1 := by
    rw [hP, hQ, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have Pn : ∀ i ∈ P, i + 1 < n := by
    intro i hi
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  have Qn : ∀ i ∈ Q, i + 1 < n := by
    intro i hi
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  have Pv : ∀ i ∈ P, v < f (m i) := fun i hi => (Finset.mem_filter.mp hi).2
  have Qv : ∀ i ∈ Q, -v < -f (m i) := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    exact neg_lt_neg (lt_of_le_of_ne (not_lt.mp this) (ne i (Qn i hi)))
  -- each side has at most `n / 2` parts
  have half : ∀ (g : ℝ → ℝ), ContinuousOn g I → (∀ w ∈ g '' I, (I ∩ g ⁻¹' {w}).ncard = n) →
      ∀ (w : ℝ), (∀ i, g (x i) = w) → ∀ (S : Finset ℕ), (∀ i ∈ S, i + 1 < n) →
      (∀ i ∈ S, w < g (m i)) → 2 * S.card ≤ n := by
    intro g hg cg w gx S Sn Sv
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨e, we, em⟩ : ∃ e, w < e ∧ ∀ i ∈ S, e < g (m i) := by
      obtain ⟨e, h1, h2⟩ := exists_between (show w < (S.image (fun i => g (m i))).min' (h.image _) by
        rw [Finset.lt_min'_iff]
        intro u hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
        exact Sv i hi)
      exact ⟨e, h1, fun i hi => h2.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi))⟩
    have : Nonempty {i // i ∈ S} := h.to_subtype
    have mI : ∀ i, i + 1 < n → m i ∈ I := fun i h =>
      hI.out (xv _).1 (xv _).1 (Ioo_subset_Icc_self (hm i h))
    let L : ℕ → Bool → ℝ := fun i s => if h : i + 1 < n then (bif s then m i else x ⟨i, by omega⟩) else 0
    let R : ℕ → Bool → ℝ := fun i s => if h : i + 1 < n then (bif s then x ⟨i + 1, h⟩ else m i) else 0
    have part : ∀ i (h : i + 1 < n) s, L i s < R i s ∧ L i s ∈ I ∧ R i s ∈ I ∧
        x ⟨i, by omega⟩ ≤ L i s ∧ R i s ≤ x ⟨i + 1, h⟩ := by
      intro i h s
      have := hm i h
      cases s <;> simp only [L, R, dif_pos h, cond_true, cond_false]
      · exact ⟨this.1, (xv _).1, mI i h, le_rfl, this.2.le⟩
      · exact ⟨this.2, mI i h, (xv _).1, this.1.le, le_rfl⟩
    have key := card_le_preimages hI hg n0 cg (ι := {i // i ∈ S} × Bool)
      (fun p => L p.1 p.2) (fun p => R p.1 p.2)
      (fun p => (part p.1 (Sn _ p.1.2) p.2).1) (fun p => (part p.1 (Sn _ p.1.2) p.2).2.1)
      (fun p => (part p.1 (Sn _ p.1.2) p.2).2.2.1)
      (by
        rintro ⟨⟨i, hi⟩, s⟩ ⟨⟨j, hj⟩, t⟩ ne
        have pi := part i (Sn i hi) s
        have pj := part j (Sn j hj) t
        rcases lt_trichotomy i j with h | h | h
        · left
          have : x ⟨i + 1, Sn i hi⟩ ≤ x ⟨j, by have := Sn j hj; omega⟩ :=
            mono.monotone (by rw [Fin.le_def]; simp only; omega)
          exact pi.2.2.2.2.trans (this.trans pj.2.2.2.1)
        · subst h
          cases s <;> cases t
          · exact absurd rfl ne
          · left; simp [L, R, Sn i hi]
          · right; simp [L, R, Sn i hi]
          · exact absurd rfl ne
        · right
          have : x ⟨j + 1, Sn j hj⟩ ≤ x ⟨i, by have := Sn i hi; omega⟩ :=
            mono.monotone (by rw [Fin.le_def]; simp only; omega)
          exact pj.2.2.2.2.trans (this.trans pi.2.2.2.1))
      e
      (by
        rintro ⟨⟨i, hi⟩, s⟩
        have hin := Sn i hi
        have hi' := em i hi
        cases s <;> simp only [L, R, dif_pos hin, cond_true, cond_false]
        · rw [gx]; exact Ioo_subset_uIoo ⟨we, hi'⟩
        · rw [gx, uIoo_comm]; exact Ioo_subset_uIoo ⟨we, hi'⟩)
    simp [Fintype.card_prod] at key
    omega
  have negcount : ∀ w ∈ (fun t => -f t) '' I, (I ∩ (fun t => -f t) ⁻¹' {w}).ncard = n := by
    rintro w ⟨t, tI, rfl⟩
    have : (fun t => -f t) ⁻¹' {-f t} = f ⁻¹' {f t} := by
      ext s; simp
    rw [this]
    exact count _ ⟨t, tI, rfl⟩
  have hP2 := half f hf count v (fun i => (xv i).2) P Pn Pv
  have hQ2 := half (fun t => -f t) hf.neg negcount (-v) (fun i => by rw [(xv i).2]) Q Qn Qv
  obtain ⟨k, hk⟩ := even
  have : 2 * P.card = n ∨ 2 * Q.card = n := by omega
  rcases this with h | h
  · exact without_two_aux hI hf hn count v x mono xv all m hm P Pn Pv h
  · refine without_two_aux (f := fun t => -f t) hI hf.neg hn negcount (-v) x mono (fun i => ⟨(xv i).1, by rw [(xv i).2]⟩)
      (fun z zI e => all z zI (neg_injective e)) m hm Q Qn Qv h

/-! ### A closed interval -/

/-- `closed-never`: on `[a, b]` with `a < b`, no continuous function takes each of its values exactly
`n` times for `n ≥ 2`. -/
theorem closed_never (a b : ℝ) (ab : a < b) (n : ℕ) (hn : 2 ≤ n) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) :
    ¬ ∀ v ∈ f '' Icc a b, (Icc a b ∩ f ⁻¹' {v}).ncard = n := by
  intro count
  have n0 : 0 < n := by omega
  have ne : (Icc a b).Nonempty := nonempty_Icc.mpr ab.le
  -- a greatest value is taken only at the two ends, and `n = 2`
  have key : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc a b) →
      (∀ v ∈ g '' Icc a b, (Icc a b ∩ g ⁻¹' {v}).ncard = n) →
      ∀ p ∈ Icc a b, (∀ t ∈ Icc a b, g t ≤ g p) → g a = g p ∧ g b = g p := by
    intro g hg cg p hp top
    set M := g p with hM
    have cM := cg M ⟨p, hp, rfl⟩
    obtain ⟨y, ym, yM, yall⟩ := sorted_preimages n0 M cM
    obtain ⟨z, z0, zn, zz, zl, zr, zmid, zord, zin⟩ :=
      separators n0 y ym a b (fun i => (yM i).1.1) (fun i => (yM i).1.2)
    have zI : ∀ k ≤ n, z k ∈ Icc a b := zin
    have zlt : ∀ k, 0 < k → k < n → g (z k) < M := by
      intro k k0 kn
      refine lt_of_le_of_ne (top _ (zI k kn.le)) fun e => ?_
      obtain ⟨i, hi⟩ := yall _ (zI k kn.le) e
      exact (zmid k k0 kn).1 i hi
    let L : Fin n × Bool → ℝ := fun q => bif q.2 then y q.1 else z q.1
    let R : Fin n × Bool → ℝ := fun q => bif q.2 then z (q.1 + 1) else y q.1
    let G := Finset.univ.filter (fun q => L q < R q)
    let B := Finset.univ.filter (fun q => ¬ L q < R q)
    have GB : G.card + B.card = 2 * n := by
      simp only [G, B, Finset.card_filter_add_card_filter_not]
      simp [mul_comm]
    have bad : ∀ q ∈ B, q = (⟨0, n0⟩, false) ∧ y ⟨0, n0⟩ = a ∨
        q = (⟨n - 1, by omega⟩, true) ∧ y ⟨n - 1, by omega⟩ = b := by
      rintro ⟨i, s⟩ hq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      cases s
      · left
        simp only [L, R, cond_false] at hq
        by_cases h : (i : ℕ) = 0
        · have i0 : i = ⟨0, n0⟩ := Fin.ext h
          subst i0
          refine ⟨rfl, ?_⟩
          simp only [z0] at hq
          exact le_antisymm (not_lt.mp hq) (yM _).1.1
        · exact absurd (zl i h) hq
      · right
        simp only [L, R, cond_true] at hq
        by_cases h : (i : ℕ) + 1 = n
        · have i1 : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [h, zn] at hq
          refine ⟨by rw [i1], ?_⟩
          rw [← i1]
          exact le_antisymm (yM _).1.2 (not_lt.mp hq)
        · exact absurd (zr i h) hq
    have Bsub : B ⊆ {(⟨0, n0⟩, false), (⟨n - 1, by omega⟩, true)} := by
      intro q hq
      rcases bad q hq with h | h <;> simp [h.1]
    have Bc : B.card ≤ 2 := (Finset.card_le_card Bsub).trans Finset.card_le_two
    have Gne : G.Nonempty := Finset.card_pos.mp (by omega)
    have : Nonempty {q // q ∈ G} := Gne.to_subtype
    have LR : ∀ q ∈ G, L q < R q := fun q hq => (Finset.mem_filter.mp hq).2
    -- a height just below `M`
    have other : ∀ q ∈ G, (L q = y q.1 ∧ g (R q) < M) ∨ (R q = y q.1 ∧ g (L q) < M) := by
      rintro ⟨i, s⟩ hq
      have lr := LR _ hq
      cases s
      · right
        refine ⟨rfl, ?_⟩
        simp only [L, R, cond_false] at lr ⊢
        by_cases h : (i : ℕ) = 0
        · rw [h, z0] at lr ⊢
          refine lt_of_le_of_ne (top _ ⟨le_rfl, ab.le⟩) fun e => ?_
          obtain ⟨j, hj⟩ := yall a ⟨le_rfl, ab.le⟩ e
          have : y i ≤ y j := ym.monotone (by rw [Fin.le_def]; omega)
          linarith
        · exact zlt i (by omega) i.2
      · left
        refine ⟨rfl, ?_⟩
        simp only [L, R, cond_true] at lr ⊢
        by_cases h : (i : ℕ) + 1 = n
        · rw [h, zn] at lr ⊢
          refine lt_of_le_of_ne (top _ ⟨ab.le, le_rfl⟩) fun e => ?_
          obtain ⟨j, hj⟩ := yall b ⟨ab.le, le_rfl⟩ e
          have : y j ≤ y i := ym.monotone (by rw [Fin.le_def]; omega)
          linarith
        · exact zlt (i + 1) (by omega) (by omega)
    obtain ⟨e, eM, ee⟩ : ∃ e, e < M ∧ ∀ q ∈ G, e ∈ uIoo (g (L q)) (g (R q)) := by
      have : ∀ q ∈ G, min (g (L q)) (g (R q)) < M := by
        intro q hq
        rcases other q hq with h | h
        · exact min_lt_of_right_lt h.2
        · exact min_lt_of_left_lt h.2
      obtain ⟨e, h1, h2⟩ := exists_between (show
        (G.image (fun q => min (g (L q)) (g (R q)))).max' (Gne.image _) < M by
          rw [Finset.max'_lt_iff]
          intro w hw
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
          exact this q hq)
      refine ⟨e, h2, fun q hq => ?_⟩
      have low : min (g (L q)) (g (R q)) < e :=
        lt_of_le_of_lt (Finset.le_max' _ (min (g (L q)) (g (R q)))
          (Finset.mem_image.mpr ⟨q, hq, rfl⟩)) h1
      refine ⟨low, h2.trans_le ?_⟩
      rcases other q hq with h | h
      · rw [h.1, (yM _).2]; exact le_max_left _ _
      · rw [h.1, (yM _).2]; exact le_max_right _ _
    have le := card_le_preimages ordConnected_Icc hg n0 cg (ι := {q // q ∈ G})
      (fun q => L q.1) (fun q => R q.1) (fun q => LR _ q.2)
      (by
        rintro ⟨⟨i, s⟩, _⟩
        cases s
        · exact zI i (by omega)
        · exact (yM i).1)
      (by
        rintro ⟨⟨i, s⟩, _⟩
        cases s
        · exact (yM i).1
        · exact zI (i + 1) (by omega))
      (by
        have inside : ∀ q : Fin n × Bool, z q.1 ≤ L q ∧ R q ≤ z (q.1 + 1) := by
          rintro ⟨i, _ | _⟩
          · exact ⟨le_rfl, (zz i).2⟩
          · exact ⟨(zz i).1, le_rfl⟩
        rintro ⟨⟨i, s⟩, _⟩ ⟨⟨j, t⟩, _⟩ ne
        rcases lt_trichotomy i j with h | h | h
        · left; exact (inside (i, s)).2.trans ((zord i j h).trans (inside (j, t)).1)
        · subst h
          cases s <;> cases t
          · exact absurd rfl ne
          · left; exact le_rfl
          · right; exact le_rfl
          · exact absurd rfl ne
        · right; exact (inside (j, t)).2.trans ((zord j i h).trans (inside (i, s)).1))
      e (fun q => ee _ q.2)
    rw [Fintype.card_coe] at le
    have n2 : n = 2 := by omega
    have B2 : B.card = 2 := by omega
    have Beq : B = {(⟨0, n0⟩, false), (⟨n - 1, by omega⟩, true)} :=
      Finset.eq_of_subset_of_card_le Bsub (Finset.card_le_two.trans B2.ge)
    have m0 : (⟨0, n0⟩, false) ∈ B := by rw [Beq]; simp
    have m1 : (⟨n - 1, by omega⟩, true) ∈ B := by rw [Beq]; simp
    constructor
    · rcases bad _ m0 with h | h
      · rw [← h.2]; exact (yM _).2
      · simp at h
    · rcases bad _ m1 with h | h
      · simp at h
      · rw [← h.2]; exact (yM _).2
  obtain ⟨p, hp, pmax⟩ := isCompact_Icc.exists_isMaxOn ne hf
  obtain ⟨q, hq, qmin⟩ := isCompact_Icc.exists_isMinOn ne hf
  have negcount : ∀ w ∈ (fun t => -f t) '' Icc a b,
      (Icc a b ∩ (fun t => -f t) ⁻¹' {w}).ncard = n := by
    rintro w ⟨t, tI, rfl⟩
    have : (fun t => -f t) ⁻¹' {-f t} = f ⁻¹' {f t} := by
      ext s; simp
    rw [this]
    exact count _ ⟨t, tI, rfl⟩
  have h1 := key f hf count p hp (fun t ht => pmax ht)
  have h2 := key (fun t => -f t) hf.neg negcount q hq (fun t ht => neg_le_neg (qmin ht))
  have pq : f p = f q := by
    have := neg_injective h2.1
    rw [← h1.1, this]
  have const : ∀ t ∈ Icc a b, f t = f p := fun t ht =>
    le_antisymm (pmax ht) (pq ▸ qmin ht)
  have c := count (f p) ⟨p, hp, rfl⟩
  have : Icc a b ∩ f ⁻¹' {f p} = Icc a b :=
    inter_eq_left.mpr (fun t ht => const t ht)
  rw [this, (Icc_infinite ab).ncard] at c
  omega

/-! ### An odd number on the whole line -/

/-- `three-times`: for each odd `n` there is a continuous function on the line that takes every real
value exactly `n` times. -/
theorem three_times (n : ℕ) (odd : Odd n) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ v : ℝ, (f ⁻¹' {v}).ncard = n := by
  obtain ⟨m, rfl⟩ := odd
  set p : ℝ := 2 * (m : ℝ) + 1 with hp
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have p0 : 0 < p := by rw [hp]; linarith
  let f : ℝ → ℝ := fun x =>
    ⌊x / p⌋ + min (x - p * ⌊x / p⌋) (2 * (m : ℝ) + 2 - (x - p * ⌊x / p⌋))
  refine ⟨f, ?_, ?_⟩
  · let h0 : ℝ → ℝ := fun s => min (p * s) (2 * (m : ℝ) + 2 - p * s) - s
    have c0 : Continuous h0 := by simp only [h0]; fun_prop
    have ends : h0 0 = h0 1 := by
      have a : h0 0 = 0 := by
        simp only [h0, mul_zero, sub_zero]; exact min_eq_left (by linarith)
      have b : h0 1 = 0 := by
        have : min p (2 * (m : ℝ) + 2 - p) = 1 := by
          rw [min_eq_right (by rw [hp]; linarith)]; rw [hp]; ring
        simp only [h0, mul_one, this, sub_self]
      rw [a, b]
    have c1 := (c0.continuousOn (s := Icc 0 1)).comp_fract'' ends
    have e : f = fun x => (h0 ∘ Int.fract) (x / p) + x / p := by
      funext x
      have : p * Int.fract (x / p) = x - p * ⌊x / p⌋ := by
        rw [Int.fract, mul_sub, mul_div_cancel₀ _ p0.ne']
      simp only [f, h0, Function.comp, this]
      simp only [Int.fract]
      ring
    rw [e]
    exact (c1.comp (continuous_id.div_const p)).add (continuous_id.div_const p)
  · intro v
    set N : ℤ := ⌊v⌋ with hN
    set r : ℝ := Int.fract v with hr
    have vr : v = N + r := (Int.floor_add_fract v).symm
    have r0 : 0 ≤ r := Int.fract_nonneg v
    have r1 : r < 1 := Int.fract_lt_one v
    set δ : ℤ := if r = 0 then 1 else 0 with hδ
    set s : ℝ := r + δ with hs
    have s0 : 0 < s := by
      by_cases h : r = 0
      · simp [hs, hδ, h]
      · simp only [hs, hδ, if_neg h, Int.cast_zero, add_zero]
        exact lt_of_le_of_ne r0 (Ne.symm h)
    have s1 : s ≤ 1 := by
      by_cases h : r = 0
      · simp [hs, hδ, h]
      · simp only [hs, hδ, if_neg h, Int.cast_zero, add_zero]; exact r1.le
    -- the two kinds of solutions
    let up : ℤ → ℝ := fun j => p * ((N - j : ℤ) : ℝ) + ((j : ℝ) + r)
    let dn : ℤ → ℝ := fun j => p * ((N - j - δ : ℤ) : ℝ) + (2 * (m : ℝ) + 2 - ((j : ℝ) + s))
    have fl : ∀ (k : ℤ) (t : ℝ), 0 ≤ t → t < p → ⌊(p * k + t) / p⌋ = k := by
      intro k t t0 tp
      rw [Int.floor_eq_iff, le_div_iff₀ p0, div_lt_iff₀ p0]
      constructor <;> nlinarith
    have val : ∀ (k : ℤ) (t : ℝ), 0 ≤ t → t < p → f (p * k + t) = k + min t (2 * (m : ℝ) + 2 - t) := by
      intro k t t0 tp
      simp only [f, fl k t t0 tp, add_sub_cancel_left]
    have upr : ∀ j : ℤ, 0 ≤ j → j ≤ m → 0 ≤ (j : ℝ) + r ∧ (j : ℝ) + r < m + 1 := by
      intro j j0 jm
      have a : (0 : ℝ) ≤ j := by exact_mod_cast j0
      have b : (j : ℝ) ≤ m := by exact_mod_cast jm
      constructor <;> linarith
    have dnr : ∀ j : ℤ, 1 ≤ j → j ≤ m → 1 < (j : ℝ) + s ∧ (j : ℝ) + s ≤ m + 1 := by
      intro j j0 jm
      have a : (1 : ℝ) ≤ j := by exact_mod_cast j0
      have b : (j : ℝ) ≤ m := by exact_mod_cast jm
      constructor <;> linarith
    have upt : ∀ j : ℤ, 0 ≤ j → j ≤ m → 0 ≤ (j : ℝ) + r ∧ (j : ℝ) + r < p := by
      intro j j0 jm
      have h := upr j j0 jm
      refine ⟨h.1, ?_⟩
      have a : (0 : ℝ) ≤ j := by exact_mod_cast j0
      have b : (j : ℝ) ≤ m := by exact_mod_cast jm
      rw [hp]
      rcases Nat.eq_zero_or_pos m with h' | h'
      · have : j = 0 := by omega
        subst this; subst h'; simpa using r1
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h'
        linarith [h.2]
    have dnt : ∀ j : ℤ, 1 ≤ j → j ≤ m → (m : ℝ) + 1 ≤ 2 * (m : ℝ) + 2 - ((j : ℝ) + s) ∧
        2 * (m : ℝ) + 2 - ((j : ℝ) + s) < p := by
      intro j j0 jm
      have h := dnr j j0 jm
      constructor
      · linarith [h.2]
      · rw [hp]; linarith [h.1]
    have set_eq : f ⁻¹' {v} = up '' (Icc (0 : ℤ) m) ∪ dn '' (Icc (1 : ℤ) m) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_image, mem_Icc]
      constructor
      · intro hx
        set k := ⌊x / p⌋ with hk
        set t := x - p * k with ht
        have t0 : 0 ≤ t := by
          have := Int.floor_le (x / p)
          rw [le_div_iff₀ p0] at this
          rw [ht, hk]; nlinarith
        have tp : t < p := by
          have := Int.lt_floor_add_one (x / p)
          rw [div_lt_iff₀ p0] at this
          rw [ht, hk]; nlinarith
        have xe : x = p * k + t := by rw [ht]; ring
        rw [xe, val k t t0 tp] at hx
        by_cases tm : t < m + 1
        · left
          rw [min_eq_left (by linarith)] at hx
          refine ⟨N - k, ?_, ?_⟩
          · have e : ((N - k : ℤ) : ℝ) = t - r := by push_cast; linarith
            constructor
            · have : (-1 : ℝ) < ((N - k : ℤ) : ℝ) := by rw [e]; linarith
              have : (-1 : ℤ) < N - k := by exact_mod_cast this
              omega
            · have : ((N - k : ℤ) : ℝ) < (m : ℝ) + 1 := by rw [e]; linarith
              have : N - k < (m : ℤ) + 1 := by exact_mod_cast this
              omega
          · have e : ((N - k : ℤ) : ℝ) = t - r := by push_cast; linarith
            simp only [up]
            rw [e, show N - (N - k) = k by ring, xe]; ring
        · right
          rw [not_lt] at tm
          rw [min_eq_right (by linarith)] at hx
          have e : ((N - k - δ : ℤ) : ℝ) = 2 * (m : ℝ) + 2 - t - s := by
            rw [hs]; push_cast; linarith
          have w1 : 1 < 2 * (m : ℝ) + 2 - t := by rw [hp] at tp; linarith
          refine ⟨N - k - δ, ?_, ?_⟩
          · constructor
            · have : (0 : ℝ) < ((N - k - δ : ℤ) : ℝ) := by rw [e]; linarith
              have : (0 : ℤ) < N - k - δ := by exact_mod_cast this
              omega
            · have : ((N - k - δ : ℤ) : ℝ) < (m : ℝ) + 1 := by rw [e]; linarith
              have : N - k - δ < (m : ℤ) + 1 := by exact_mod_cast this
              omega
          · simp only [dn]
            rw [e, show N - (N - k - δ) - δ = k by ring, xe]; ring
      · rintro (⟨j, ⟨j0, jm⟩, rfl⟩ | ⟨j, ⟨j0, jm⟩, rfl⟩)
        · have h := upt j j0 jm
          have h' := upr j j0 jm
          simp only [up]
          rw [val _ _ h.1 h.2, min_eq_left (by linarith [h'.2]), vr]
          push_cast; ring
        · have h := dnt j j0 jm
          have h' := dnr j j0 jm
          simp only [dn]
          rw [val _ _ (by linarith [h.1]) h.2, min_eq_right (by linarith [h.1]), vr, hs]
          push_cast; ring
    have upfl : ∀ j : ℤ, 0 ≤ j → j ≤ m → ⌊up j / p⌋ = N - j := fun j j0 jm =>
      fl _ _ (upt j j0 jm).1 (upt j j0 jm).2
    have dnfl : ∀ j : ℤ, 1 ≤ j → j ≤ m → ⌊dn j / p⌋ = N - j - δ := fun j j0 jm =>
      fl _ _ (by linarith [(dnt j j0 jm).1]) (dnt j j0 jm).2
    have upinj : InjOn up (Icc (0 : ℤ) m) := by
      intro i hi j hj e
      have := upfl i hi.1 hi.2
      rw [e, upfl j hj.1 hj.2] at this
      omega
    have dninj : InjOn dn (Icc (1 : ℤ) m) := by
      intro i hi j hj e
      have := dnfl i hi.1 hi.2
      rw [e, dnfl j hj.1 hj.2] at this
      omega
    have dis : Disjoint (up '' (Icc (0 : ℤ) m)) (dn '' (Icc (1 : ℤ) m)) := by
      rw [disjoint_left]
      rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
      have a := upfl i hi.1 hi.2
      rw [← e, dnfl j hj.1 hj.2] at a
      simp only [up, dn] at e
      rw [a] at e
      have := (upr i hi.1 hi.2).2
      have := (dnt j hj.1 hj.2).1
      linarith
    have fin : ∀ a b : ℤ, (Icc a b).Finite := fun a b => finite_Icc a b
    rw [set_eq, ncard_union_eq dis ((fin _ _).image _) ((fin _ _).image _),
      upinj.ncard_image, dninj.ncard_image,
      ← Finset.coe_Icc, ← Finset.coe_Icc, ncard_coe_finset, ncard_coe_finset,
      Int.card_Icc, Int.card_Icc]
    omega

/-! ### Tables -/

/-- `square-table`: a continuous `2π`-periodic height has the two opposite sums equal at some angle of
the first quarter. -/
theorem square_table (h : ℝ → ℝ) (c : Continuous h) (per : Function.Periodic h (2 * Real.pi)) :
    ∃ θ ∈ Icc 0 (Real.pi / 2),
      h θ + h (θ + Real.pi) = h (θ + Real.pi / 2) + h (θ + 3 * Real.pi / 2) := by
  set D : ℝ → ℝ := fun θ =>
    h θ + h (θ + Real.pi) - (h (θ + Real.pi / 2) + h (θ + 3 * Real.pi / 2)) with hD
  have cD : Continuous D := by simp only [hD]; fun_prop
  have flip : D (Real.pi / 2) = -D 0 := by
    have a : Real.pi / 2 + Real.pi = 0 + 3 * Real.pi / 2 := by ring
    have b : Real.pi / 2 + Real.pi / 2 = 0 + Real.pi := by ring
    have d : Real.pi / 2 + 3 * Real.pi / 2 = 0 + 2 * Real.pi := by ring
    have e : Real.pi / 2 = 0 + Real.pi / 2 := by ring
    simp only [hD]
    rw [a, b, d, per 0, ← e]; ring
  have zero : (0 : ℝ) ∈ uIcc (D 0) (D (Real.pi / 2)) := by
    rw [flip, mem_uIcc]
    rcases le_total (D 0) 0 with q | q
    · exact Or.inl ⟨q, by linarith⟩
    · exact Or.inr ⟨by linarith, q⟩
  obtain ⟨θ, hθ, e⟩ := intermediate_value_uIcc cD.continuousOn zero
  rw [uIcc_of_le (by positivity)] at hθ
  exact ⟨θ, hθ, sub_eq_zero.mp e⟩

/-- `rectangle-table`: the same for a rectangle with any angle `α` between its diagonals. -/
theorem rectangle_table (h : ℝ → ℝ) (c : Continuous h) (per : Function.Periodic h (2 * Real.pi))
    (α : ℝ) : ∃ θ, h θ + h (θ + Real.pi) = h (θ + α) + h (θ + α + Real.pi) := by
  set g : ℝ → ℝ := fun θ => h θ + h (θ + Real.pi) with hg
  have cg : Continuous g := by simp only [hg]; fun_prop
  have pg : Function.Periodic g (2 * Real.pi) := by
    intro x
    simp only [hg]
    rw [per x, show x + 2 * Real.pi + Real.pi = x + Real.pi + 2 * Real.pi by ring, per]
  have tp : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨μ, _, max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr tp.le) cg.continuousOn
  have top : ∀ x, g x ≤ g μ := by
    intro x
    obtain ⟨y, hy, e⟩ := pg.exists_mem_Ico₀ tp x
    rw [e]; exact max (Ico_subset_Icc_self hy)
  set D : ℝ → ℝ := fun θ => g θ - g (θ + α) with hD
  have cD : Continuous D := by simp only [hD]; fun_prop
  have zero : (0 : ℝ) ∈ uIcc (D (μ - α)) (D μ) := by
    apply Icc_subset_uIcc
    constructor
    · simp only [hD, sub_add_cancel]; linarith [top (μ - α)]
    · simp only [hD]; linarith [top (μ + α)]
  obtain ⟨θ, _, e⟩ := intermediate_value_uIcc cD.continuousOn zero
  exact ⟨θ, sub_eq_zero.mp e⟩

/-! ### Beads and chords -/

/-- `two-cuts`: in a row of `2m` beads with `2r` dark ones, some window of `m` consecutive beads holds
exactly `r`. Beads are numbered from `0`. -/
theorem two_cuts (m r : ℕ) (_hm : 1 ≤ m) (b : ℕ → ℕ) (bit : ∀ i < 2 * m, b i = 0 ∨ b i = 1)
    (sum : ∑ i ∈ Finset.range (2 * m), b i = 2 * r) :
    ∃ i ≤ m, ∑ j ∈ Finset.range m, b (i + j) = r := by
  set W : ℕ → ℕ := fun i => ∑ j ∈ Finset.range m, b (i + j) with hW
  have ends : W 0 + W m = 2 * r := by
    rw [← sum, two_mul, Finset.sum_range_add]
    simp [hW]
  have step : ∀ i < m, W (i + 1) ≤ W i + 1 ∧ W i ≤ W (i + 1) + 1 := by
    intro i im
    have e : W (i + 1) + b i = W i + b (i + m) := by
      have a := Finset.sum_range_succ' (fun j => b (i + j)) m
      have c := Finset.sum_range_succ (fun j => b (i + j)) m
      have d : ∑ j ∈ Finset.range m, b (i + (j + 1)) = W (i + 1) := by
        simp only [hW]
        exact Finset.sum_congr rfl (fun j _ => by rw [show i + (j + 1) = i + 1 + j by ring])
      rw [d] at a
      simp only [Nat.add_zero] at a
      rw [← a, c]
    have h1 := bit i (by omega)
    have h2 := bit (i + m) (by omega)
    omega
  -- a walk with steps of size at most one does not skip `r`
  have cross : (W 0 ≤ r ∧ r ≤ W m) ∨ (W m ≤ r ∧ r ≤ W 0) := by omega
  have ivt : ∀ k ≤ m, (W 0 ≤ r → r ≤ W k → ∃ i ≤ k, W i = r) ∧
      (r ≤ W 0 → W k ≤ r → ∃ i ≤ k, W i = r) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun a c => ⟨0, le_rfl, by omega⟩, fun a c => ⟨0, le_rfl, by omega⟩⟩
    | succ k ih =>
      intro km
      have ih := ih (by omega)
      have s := step k (by omega)
      constructor
      · intro a c
        by_cases h : r ≤ W k
        · obtain ⟨i, ik, e⟩ := ih.1 a h
          exact ⟨i, by omega, e⟩
        · exact ⟨k + 1, le_rfl, by omega⟩
      · intro a c
        by_cases h : W k ≤ r
        · obtain ⟨i, ik, e⟩ := ih.2 a h
          exact ⟨i, by omega, e⟩
        · exact ⟨k + 1, le_rfl, by omega⟩
  rcases cross with h | h
  · exact (ivt m le_rfl).1 h.1 h.2
  · exact (ivt m le_rfl).2 h.2 h.1

/-- `every-length`: a walk that starts and ends at height `0` and never goes below has two places at the
same height at every distance `ℓ`. -/
theorem every_length (f : ℝ → ℝ) (c : ContinuousOn f (Icc 0 1)) (pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (f0 : f 0 = 0) (f1 : f 1 = 0) (l : ℝ) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    ∃ x ∈ Icc (0 : ℝ) (1 - l), f x = f (x + l) := by
  set D : ℝ → ℝ := fun x => f (x + l) - f x with hD
  have le : (0 : ℝ) ≤ 1 - l := by linarith
  have cD : ContinuousOn D (Icc 0 (1 - l)) := by
    refine ContinuousOn.sub ?_ (c.mono (Icc_subset_Icc le_rfl (by linarith)))
    exact c.comp (continuous_add_const l).continuousOn
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have zero : (0 : ℝ) ∈ uIcc (D 0) (D (1 - l)) := by
    rw [uIcc_comm]
    apply Icc_subset_uIcc
    constructor
    · have := pos (1 - l) ⟨le, by linarith⟩
      simp only [hD, sub_add_cancel, f1]; linarith
    · have := pos l ⟨l0, l1⟩
      simp only [hD, zero_add, f0]; linarith
  rw [← uIcc_of_le le] at cD
  obtain ⟨x, hx, e⟩ := intermediate_value_uIcc cD zero
  rw [uIcc_of_le le] at hx
  exact ⟨x, hx, (sub_eq_zero.mp e).symm⟩

/-! ### The two climbers -/

/-- The handshake lemma in a connected component: two odd vertices reach each other. -/
lemma reachable_of_odd {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (ha : Odd (G.degree a))
    (other : ∀ v, v ≠ a → v ≠ b → Even (G.degree v)) : G.Reachable a b := by
  classical
  by_contra nr
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ G.Reachable a u
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have deg : ∀ v, H.degree v = if G.Reachable a v then G.degree v else 0 := by
    intro v
    split
    · rename_i h
      simp only [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext u
      simp [H, h]
    · rename_i h
      rw [SimpleGraph.degree_eq_zero_iff_notMem_support]
      rintro ⟨u, hu⟩
      exact h hu.2
  have oa : Odd (H.degree a) := by rw [deg, if_pos (SimpleGraph.Reachable.refl a)]; exact ha
  obtain ⟨w, wa, ow⟩ := H.exists_ne_odd_degree_of_exists_odd_degree a oa
  rw [deg] at ow
  split at ow
  · rename_i h
    have wb : w ≠ b := fun e => nr (e ▸ h)
    exact Nat.not_even_iff_odd.mpr ow (other w wa wb)
  · exact absurd ow (by simp)

/-- The neighbouring places of a way of `M` pieces at which the level is `c`. -/
def nb {M : ℕ} (x : Fin (M + 1) → ℕ) (i : Fin (M + 1)) (c : ℕ) : Finset (Fin (M + 1)) :=
  Finset.univ.filter (fun i' => ((i' : ℕ) + 1 = i ∨ (i : ℕ) + 1 = i') ∧ x i' = c)

/-- The two climbers on ways that go through levels in steps of one. -/
lemma discrete_climbers {M K N : ℕ} (hN : 0 < N) (x : Fin (M + 1) → ℕ) (y : Fin (K + 1) → ℕ)
    (x0 : x 0 = 0) (y0 : y 0 = 0) (xM : x (Fin.last M) = N) (yK : y (Fin.last K) = N)
    (xle : ∀ i, x i ≤ N) (yle : ∀ j, y j ≤ N)
    (xs : ∀ i : Fin M, x i.succ = x i.castSucc + 1 ∨ x i.castSucc = x i.succ + 1)
    (ys : ∀ i : Fin K, y i.succ = y i.castSucc + 1 ∨ y i.castSucc = y i.succ + 1)
    (G : SimpleGraph (Fin (M + 1) × Fin (K + 1)))
    (hG : ∀ p q, G.Adj p q ↔ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1) ∧
      ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2) ∧ x p.1 = y p.2 ∧ x q.1 = y q.2) :
    G.Reachable (0, 0) (Fin.last M, Fin.last K) := by
  classical
  -- all steps are of size one
  have step : ∀ {M : ℕ} (x : Fin (M + 1) → ℕ),
      (∀ i : Fin M, x i.succ = x i.castSucc + 1 ∨ x i.castSucc = x i.succ + 1) →
      ∀ i i' : Fin (M + 1), ((i' : ℕ) + 1 = i ∨ (i : ℕ) + 1 = i') →
        x i' = x i + 1 ∨ x i = x i' + 1 := by
    intro M x xs i i' h
    rcases h with h | h
    · have := xs ⟨i', by omega⟩
      have a : (⟨i', by omega⟩ : Fin M).succ = i := Fin.ext (by simpa using h)
      have b : (⟨i', by omega⟩ : Fin M).castSucc = i' := Fin.ext (by simp)
      rw [a, b] at this; omega
    · have := xs ⟨i, by omega⟩
      have a : (⟨i, by omega⟩ : Fin M).succ = i' := Fin.ext (by simpa using h)
      have b : (⟨i, by omega⟩ : Fin M).castSucc = i := Fin.ext (by simp)
      rw [a, b] at this; omega
  have inner : ∀ {M : ℕ} (x : Fin (M + 1) → ℕ),
      (∀ i : Fin M, x i.succ = x i.castSucc + 1 ∨ x i.castSucc = x i.succ + 1) →
      x 0 = 0 → x (Fin.last M) = N → (∀ i, x i ≤ N) → ∀ i, i ≠ 0 → i ≠ Fin.last M →
      (nb x i (x i + 1)).card + (nb x i (x i - 1)).card = 2 ∧
      (x i = 0 → (nb x i (x i + 1)).card = 2) ∧
      (x i = N → (nb x i (x i + 1)).card = 0 ∧ (nb x i (x i - 1)).card = 2) := by
    intro M x xs x0 xM xle i i0 iM
    have i0' : (i : ℕ) ≠ 0 := fun h => i0 (Fin.ext (by simpa using h))
    have iM' : (i : ℕ) ≠ M := fun h => iM (Fin.ext (by simpa using h))
    set a : Fin (M + 1) := ⟨i - 1, by omega⟩ with ha
    set b : Fin (M + 1) := ⟨i + 1, by omega⟩ with hb
    have av : (a : ℕ) = i - 1 := rfl
    have bv : (b : ℕ) = i + 1 := rfl
    have ab : a ≠ b := fun h => by
      have := congrArg Fin.val h; omega
    have sa := step x xs i a (Or.inl (by omega))
    have sb := step x xs i b (Or.inr (by omega))
    have mem : ∀ c i', i' ∈ nb x i c ↔ (i' = a ∨ i' = b) ∧ x i' = c := by
      intro c i'
      simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, av, bv]
      constructor
      · rintro ⟨h, e⟩; exact ⟨by omega, e⟩
      · rintro ⟨h, e⟩; exact ⟨by omega, e⟩
    have filt : ∀ c, nb x i c = ({a, b} : Finset _).filter (fun i' => x i' = c) := by
      intro c; ext i'; rw [mem, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    have al := xle a
    have bl := xle b
    have il := xle i
    refine ⟨?_, ?_, ?_⟩
    · rw [filt, filt, ← Finset.card_union_of_disjoint, ← Finset.filter_or,
        Finset.filter_true_of_mem, Finset.card_pair ab]
      · intro i' hi'
        rw [Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with rfl | rfl <;> omega
      · rw [Finset.disjoint_filter]; intro i' _ h; omega
    · intro h
      rw [filt, Finset.filter_true_of_mem, Finset.card_pair ab]
      intro i' hi'
      rw [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl <;> omega
    · intro h
      constructor
      · rw [filt, Finset.filter_false_of_mem, Finset.card_empty]
        intro i' hi'
        rw [Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with rfl | rfl <;> omega
      · rw [filt, Finset.filter_true_of_mem, Finset.card_pair ab]
        intro i' hi'
        rw [Finset.mem_insert, Finset.mem_singleton] at hi'
        rcases hi' with rfl | rfl <;> omega
  have degree : ∀ i j, x i = y j →
      G.degree (i, j) = (nb x i (x i + 1)).card * (nb y j (x i + 1)).card +
        (if x i = 0 then 0 else (nb x i (x i - 1)).card * (nb y j (x i - 1)).card) := by
    intro i j e
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : G.neighborFinset (i, j) = nb x i (x i + 1) ×ˢ nb y j (x i + 1) ∪
        (if x i = 0 then ∅ else nb x i (x i - 1) ×ˢ nb y j (x i - 1)) := by
      ext ⟨i', j'⟩
      rw [SimpleGraph.mem_neighborFinset, hG, Finset.mem_union]
      have mx : ∀ c, i' ∈ nb x i c ↔ ((i' : ℕ) + 1 = i ∨ (i : ℕ) + 1 = i') ∧ x i' = c := by
        intro c; simp [nb]
      have my : ∀ c, j' ∈ nb y j c ↔ ((j' : ℕ) + 1 = j ∨ (j : ℕ) + 1 = j') ∧ y j' = c := by
        intro c; simp [nb]
      have low : (i', j') ∈ (if x i = 0 then ∅ else nb x i (x i - 1) ×ˢ nb y j (x i - 1)) ↔
          x i ≠ 0 ∧ i' ∈ nb x i (x i - 1) ∧ j' ∈ nb y j (x i - 1) := by
        split
        · rename_i h; simp [h]
        · rename_i h; simp [h, Finset.mem_product]
      rw [low, Finset.mem_product, mx, my, mx, my]
      constructor
      · rintro ⟨h1, h2, _, h4⟩
        dsimp only at h1 h2 h4
        have h1' : (i' : ℕ) + 1 = i ∨ (i : ℕ) + 1 = i' := by omega
        have h2' : (j' : ℕ) + 1 = j ∨ (j : ℕ) + 1 = j' := by omega
        rcases step x xs i i' h1' with h | h
        · exact Or.inl ⟨⟨h1', h⟩, h2', by omega⟩
        · exact Or.inr ⟨by omega, ⟨h1', by omega⟩, h2', by omega⟩
      · rintro (⟨⟨a, b⟩, c, d⟩ | ⟨_, ⟨a, b⟩, c, d⟩)
        all_goals dsimp only
        · exact ⟨by omega, by omega, e, by omega⟩
        · exact ⟨by omega, by omega, e, by omega⟩
    rw [this, Finset.card_union_of_disjoint]
    · split <;> simp [Finset.card_product]
    · split
      · simp
      · rw [Finset.disjoint_left]
        rintro ⟨i', j'⟩ h h'
        rw [Finset.mem_product] at h h'
        have a := (Finset.mem_filter.mp h.1).2.2
        have b := (Finset.mem_filter.mp h'.1).2.2
        omega
  -- the neighbours of an end
  have start : ∀ {M : ℕ} (x : Fin (M + 1) → ℕ),
      (∀ i : Fin M, x i.succ = x i.castSucc + 1 ∨ x i.castSucc = x i.succ + 1) →
      x 0 = 0 → x (Fin.last M) = N → (nb x 0 (x 0 + 1)).card = 1 := by
    intro M x xs x0 xM
    have M0 : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h
        rw [show Fin.last 0 = (0 : Fin 1) from rfl, x0] at xM; omega
      · exact h
    have : nb x 0 (x 0 + 1) = {⟨1, by omega⟩} := by
      ext i'
      rw [nb, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
      simp only [Finset.mem_univ, true_and, Fin.val_zero]
      constructor
      · rintro ⟨h, _⟩; omega
      · intro h
        refine ⟨by omega, ?_⟩
        have := step x xs 0 i' (Or.inr (by simp [h]))
        omega
    rw [this, Finset.card_singleton]
  have finish : ∀ {M : ℕ} (x : Fin (M + 1) → ℕ),
      (∀ i : Fin M, x i.succ = x i.castSucc + 1 ∨ x i.castSucc = x i.succ + 1) →
      x 0 = 0 → x (Fin.last M) = N → (∀ i, x i ≤ N) →
      (nb x (Fin.last M) (N + 1)).card = 0 ∧ (nb x (Fin.last M) (N - 1)).card = 1 := by
    intro M x xs x0 xM xle
    have M0 : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h
        rw [show Fin.last 0 = (0 : Fin 1) from rfl, x0] at xM; omega
      · exact h
    constructor
    · rw [Finset.card_eq_zero]
      refine Finset.filter_false_of_mem (fun i' _ h => ?_)
      have := xle i'; omega
    · have : nb x (Fin.last M) (N - 1) = {⟨M - 1, by omega⟩} := by
        ext i'
        rw [nb, Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
        simp only [Finset.mem_univ, true_and, Fin.val_last]
        have := i'.2
        constructor
        · rintro ⟨h, _⟩; omega
        · intro h
          refine ⟨by omega, ?_⟩
          have := step x xs (Fin.last M) i' (Or.inl (by simp [h]; omega))
          have := xle i'
          omega
      rw [this, Finset.card_singleton]
  refine reachable_of_odd G _ _ ?_ ?_
  · rw [degree 0 0 (by rw [x0, y0]), if_pos x0]
    have b : x 0 + 1 = y 0 + 1 := by rw [x0, y0]
    rw [start x xs x0 xM, b, start y ys y0 yK]
    exact odd_one
  · rintro ⟨i, j⟩ h0 h1
    by_cases e : x i = y j
    swap
    · have : G.degree (i, j) = 0 := by
        rw [SimpleGraph.degree_eq_zero_iff_notMem_support]
        rintro ⟨q, hq⟩
        exact e ((hG _ _).mp hq).2.2.1
      rw [this]; exact Even.zero
    rw [degree i j e]
    by_cases hx0 : x i = 0
    · have hy0 : y j = 0 := by omega
      have iM : i ≠ Fin.last M := fun h => by rw [h, xM] at hx0; omega
      have jK : j ≠ Fin.last K := fun h => by rw [h, yK] at hy0; omega
      rw [if_pos hx0, add_zero]
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun h => h0 (by rw [hi, h])
        have := (inner y ys y0 yK yle j hj jK).2.1 hy0
        rw [e, this]
        exact Even.mul_left even_two _
      · rw [(inner x xs x0 xM xle i hi iM).2.1 hx0]
        exact Even.mul_right even_two _
    rw [if_neg hx0]
    have i0 : i ≠ 0 := fun h => hx0 (by rw [h, x0])
    have j0 : j ≠ 0 := fun h => hx0 (by rw [e, h, y0])
    by_cases hxN : x i = N
    · have hyN : y j = N := by omega
      by_cases hi : i = Fin.last M
      · have jK : j ≠ Fin.last K := fun h => h1 (by rw [hi, h])
        have q := (inner y ys y0 yK yle j j0 jK).2.2 hyN
        rw [← e] at q
        have f := finish x xs x0 xM xle
        rw [q.1, q.2, hi, xM, f.1]
        simp
      · have q := (inner x xs x0 xM xle i i0 hi).2.2 hxN
        rw [q.1, q.2]
        simp
    · have iM : i ≠ Fin.last M := fun h => hxN (by rw [h, xM])
      have jK : j ≠ Fin.last K := fun h => hxN (by rw [e, h, yK])
      have a := (inner x xs x0 xM xle i i0 iM).1
      have b := (inner y ys y0 yK yle j j0 jK).1
      rw [← e] at b
      generalize (nb x i (x i + 1)).card = p at a ⊢
      generalize (nb x i (x i - 1)).card = q at a ⊢
      generalize (nb y j (x i + 1)).card = r at b ⊢
      generalize (nb y j (x i - 1)).card = s at b ⊢
      have : p ≤ 2 := by omega
      have : r ≤ 2 := by omega
      obtain rfl : q = 2 - p := by omega
      obtain rfl : s = 2 - r := by omega
      interval_cases p <;> interval_cases r <;> decide

/-- A way of finitely many affine pieces, none of them constant. -/
def PiecewiseAffine (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (a : Fin (m + 1) → ℝ), StrictMono a ∧ a 0 = 0 ∧ a (Fin.last m) = 1 ∧
    ∀ i : Fin m, ∃ α β : ℝ, α ≠ 0 ∧ ∀ t ∈ Icc (a i.castSucc) (a i.succ), f t = α * t + β

lemma consecutive {m : ℕ} (a : Fin (m + 1) → ℝ) (a0 : a 0 = 0) (a1 : a (Fin.last m) = 1)
    (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) (hm : 0 < m) :
    ∃ i : Fin m, a i.castSucc ≤ t ∧ t ≤ a i.succ := by
  classical
  set S := Finset.univ.filter (fun i : Fin m => a i.castSucc ≤ t) with hS
  have ne : S.Nonempty := ⟨⟨0, hm⟩, by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (⟨0, hm⟩ : Fin m).castSucc = 0 from rfl, a0]; exact t0⟩
  set i := S.max' ne with hi
  have iS := Finset.mem_filter.mp (S.max'_mem ne)
  refine ⟨i, iS.2, ?_⟩
  by_cases h : (i : ℕ) + 1 = m
  · rw [show i.succ = Fin.last m from Fin.ext (by simpa using h), a1]; exact t1
  · by_contra c
    have j : (i : ℕ) + 1 < m := by omega
    have : (⟨i + 1, j⟩ : Fin m) ∈ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show (⟨i + 1, j⟩ : Fin m).castSucc = i.succ from Fin.ext (by simp)]
      exact (not_le.mp c).le
    have := S.le_max' _ this
    rw [← hi, Fin.le_def] at this
    simp at this

/-- A piecewise affine way, cut so that each piece goes from one level of `V` to a neighbouring one. -/
lemma refine_way {m N : ℕ} (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (f0 : f 0 = 0) (f1 : f 1 = 1)
    (a : Fin (m + 1) → ℝ) (am : StrictMono a) (a0 : a 0 = 0) (a1 : a (Fin.last m) = 1)
    (aff : ∀ i : Fin m, ∃ α β : ℝ, α ≠ 0 ∧ ∀ t ∈ Icc (a i.castSucc) (a i.succ), f t = α * t + β)
    (e : Fin (N + 1) → ℝ) (em : StrictMono e) (e0 : e 0 = 0) (eN : e (Fin.last N) = 1)
    (ev : ∀ i, f (a i) ∈ range e) :
    ∃ (M : ℕ) (c : Fin (M + 1) → ℝ) (x : Fin (M + 1) → Fin (N + 1)),
      c 0 = 0 ∧ c (Fin.last M) = 1 ∧ (∀ i, c i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, f (c i) = e (x i)) ∧
      x 0 = 0 ∧ x (Fin.last M) = Fin.last N ∧
      (∀ i : Fin M, ((x i.succ : ℕ) = x i.castSucc + 1 ∨ (x i.castSucc : ℕ) = x i.succ + 1)) ∧
      (∀ i : Fin M, ∃ α β : ℝ, ∀ t ∈ uIcc (c i.castSucc) (c i.succ), f t = α * t + β) := by
  have m0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      rw [show Fin.last 0 = (0 : Fin 1) from rfl, a0] at a1; exact absurd a1 zero_ne_one
    · exact h
  have arange : ∀ i, a i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨a0 ▸ am.monotone (Fin.zero_le i), a1 ▸ am.monotone (Fin.le_last i)⟩
  set S : Set ℝ := Icc 0 1 ∩ f ⁻¹' range e with hS
  have Sf : S.Finite := by
    have : S ⊆ ⋃ i : Fin m, Icc (a i.castSucc) (a i.succ) ∩ f ⁻¹' range e := by
      intro t ht
      obtain ⟨i, h1, h2⟩ := consecutive a a0 a1 t ht.1.1 ht.1.2 m0
      exact mem_iUnion.mpr ⟨i, ⟨h1, h2⟩, ht.2⟩
    refine (finite_iUnion fun i => ?_).subset this
    obtain ⟨α, β, α0, h⟩ := aff i
    refine Finite.of_finite_image (f := f) ((finite_range e).subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact ht.2
    · intro s hs t ht est
      rw [h s hs.1, h t ht.1] at est
      exact mul_left_cancel₀ α0 (by linarith)
  have aS : ∀ i, a i ∈ S := fun i => ⟨arange i, ev i⟩
  have S0 : (0 : ℝ) ∈ S := a0 ▸ aS 0
  have S1 : (1 : ℝ) ∈ S := a1 ▸ aS (Fin.last m)
  set T := Sf.toFinset with hT
  have memT : ∀ t, t ∈ T ↔ t ∈ S := fun t => Sf.mem_toFinset
  have Tc : 1 < T.card := Finset.one_lt_card.mpr ⟨0, (memT _).mpr S0, 1, (memT _).mpr S1, zero_ne_one⟩
  obtain ⟨M, hM⟩ : ∃ M, T.card = M + 1 := ⟨T.card - 1, by omega⟩
  set c := T.orderEmbOfFin hM with hc
  have cS : ∀ i, c i ∈ S := fun i => (memT _).mp (T.orderEmbOfFin_mem hM i)
  have Sc : ∀ t ∈ S, ∃ i, c i = t := by
    intro t ht
    have : t ∈ range c := by
      rw [hc, Finset.range_orderEmbOfFin]; exact (memT t).mpr ht
    exact this
  have c0 : c 0 = 0 := by
    obtain ⟨i, hi⟩ := Sc 0 S0
    exact le_antisymm (hi ▸ c.monotone (Fin.zero_le i)) (cS 0).1.1
  have c1 : c (Fin.last M) = 1 := by
    obtain ⟨i, hi⟩ := Sc 1 S1
    exact le_antisymm (cS _).1.2 (hi ▸ c.monotone (Fin.le_last i))
  choose x hx using fun i => (cS i).2
  have fx : ∀ i, f (c i) = e (x i) := fun i => (hx i).symm
  have gap : ∀ (i : Fin M) (t : ℝ), c i.castSucc < t → t < c i.succ → t ∉ S := by
    intro i t h1 h2 ht
    obtain ⟨j, rfl⟩ := Sc t ht
    rw [c.lt_iff_lt] at h1 h2
    rw [Fin.lt_def] at h1 h2
    simp at h1 h2; omega
  have piece : ∀ i : Fin M, ∃ α β : ℝ, α ≠ 0 ∧ ∀ t ∈ Icc (c i.castSucc) (c i.succ),
      f t = α * t + β := by
    intro i
    have lt : c i.castSucc < c i.succ := c.strictMono Fin.castSucc_lt_succ
    obtain ⟨j, h1, h2⟩ := consecutive a a0 a1 ((c i.castSucc + c i.succ) / 2)
      (by linarith [(cS i.castSucc).1.1, (cS i.succ).1.1])
      (by linarith [(cS i.castSucc).1.2, (cS i.succ).1.2]) m0
    obtain ⟨α, β, α0, h⟩ := aff j
    have l : a j.castSucc ≤ c i.castSucc := by
      by_contra q
      exact gap i _ (not_le.mp q) (by linarith) (aS _)
    have r : c i.succ ≤ a j.succ := by
      by_contra q
      exact gap i _ (by linarith) (not_le.mp q) (aS _)
    exact ⟨α, β, α0, fun t ht => h t ⟨l.trans ht.1, ht.2.trans r⟩⟩
  refine ⟨M, c, x, c0, c1, fun i => (cS i).1, fx, ?_, ?_, ?_, ?_⟩
  · apply em.injective; rw [← fx, c0, f0, e0]
  · apply em.injective; rw [← fx, c1, f1, eN]
  · intro i
    have lt : c i.castSucc < c i.succ := c.strictMono Fin.castSucc_lt_succ
    obtain ⟨α, β, α0, h⟩ := piece i
    have ne : x i.castSucc ≠ x i.succ := by
      intro q
      have : f (c i.castSucc) = f (c i.succ) := by rw [fx, fx, q]
      rw [h _ ⟨le_rfl, lt.le⟩, h _ ⟨lt.le, le_rfl⟩] at this
      exact lt.ne (mul_left_cancel₀ α0 (by linarith))
    have none : ∀ k : Fin (N + 1), ¬ (e k ∈ uIoo (f (c i.castSucc)) (f (c i.succ))) := by
      intro k hk
      have cont : ContinuousOn f (uIcc (c i.castSucc) (c i.succ)) := by
        rw [uIcc_of_le lt.le]
        exact hf.mono (Icc_subset_Icc (cS _).1.1 (cS _).1.2)
      have : e k ∈ f '' uIcc (c i.castSucc) (c i.succ) :=
        intermediate_value_uIcc cont (Ioo_subset_Icc_self hk)
      rw [uIcc_of_le lt.le] at this
      obtain ⟨t, ht, q⟩ := this
      have n1 : t ≠ c i.castSucc := by
        rintro rfl
        rw [q] at hk
        rcases le_total (e k) (f (c i.succ)) with z | z
        · rw [uIoo_of_le z] at hk; exact lt_irrefl _ hk.1
        · rw [uIoo_of_ge z] at hk; exact lt_irrefl _ hk.2
      have n2 : t ≠ c i.succ := by
        rintro rfl
        rw [q] at hk
        rcases le_total (f (c i.castSucc)) (e k) with z | z
        · rw [uIoo_of_le z] at hk; exact lt_irrefl _ hk.2
        · rw [uIoo_of_ge z] at hk; exact lt_irrefl _ hk.1
      exact gap i t (lt_of_le_of_ne ht.1 n1.symm) (lt_of_le_of_ne ht.2 n2)
        ⟨⟨(cS _).1.1.trans ht.1, ht.2.trans (cS _).1.2⟩, ⟨k, q.symm⟩⟩
    have ne' : (x i.castSucc : ℕ) ≠ x i.succ := fun q => ne (Fin.ext q)
    by_contra q
    rw [not_or] at q
    rcases lt_or_gt_of_ne ne' with h' | h'
    · have hk : (x i.castSucc : ℕ) + 1 < N + 1 := by have := (x i.succ).2; omega
      apply none ⟨_, hk⟩
      rw [fx, fx]
      apply Ioo_subset_uIoo
      constructor <;> apply em <;> rw [Fin.lt_def] <;> simp only <;> omega
    · have hk : (x i.succ : ℕ) + 1 < N + 1 := by have := (x i.castSucc).2; omega
      apply none ⟨_, hk⟩
      rw [fx, fx, uIoo_comm]
      apply Ioo_subset_uIoo
      constructor <;> apply em <;> rw [Fin.lt_def] <;> simp only <;> omega
  · intro i
    have lt : c i.castSucc < c i.succ := c.strictMono Fin.castSucc_lt_succ
    obtain ⟨α, β, _, h⟩ := piece i
    exact ⟨α, β, by rwa [uIcc_of_le lt.le]⟩

/-- `climbers`: two ways of finitely many affine pieces, none of them level, from height `0` to height
`1`, can be walked from the feet to the summit at equal heights. -/
theorem climbers (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (rf : MapsTo f (Icc 0 1) (Icc 0 1)) (rg : MapsTo g (Icc 0 1) (Icc 0 1))
    (f0 : f 0 = 0) (g0 : g 0 = 0) (f1 : f 1 = 1) (g1 : g 1 = 1)
    (pf : PiecewiseAffine f) (pg : PiecewiseAffine g) :
    ∃ s t : ℝ → ℝ, ContinuousOn s (Icc 0 1) ∧ ContinuousOn t (Icc 0 1) ∧
      MapsTo s (Icc 0 1) (Icc 0 1) ∧ MapsTo t (Icc 0 1) (Icc 0 1) ∧
      s 0 = 0 ∧ t 0 = 0 ∧ s 1 = 1 ∧ t 1 = 1 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, f (s τ) = g (t τ) := by
  classical
  obtain ⟨m, a, am, a0, a1, aff⟩ := pf
  obtain ⟨k, b, bm, b0, b1, bff⟩ := pg
  set V := Finset.univ.image (fun i => f (a i)) ∪ Finset.univ.image (fun j => g (b j)) with hV
  have fa : ∀ i, f (a i) ∈ V := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have gb : ∀ j, g (b j) ∈ V := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => g (b j)) (Finset.mem_univ _))
  have V0 : (0 : ℝ) ∈ V := by have := fa 0; rwa [a0, f0] at this
  have V1 : (1 : ℝ) ∈ V := by have := fa (Fin.last m); rwa [a1, f1] at this
  have Vr : ∀ v ∈ V, v ∈ Icc (0 : ℝ) 1 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact rf ⟨a0 ▸ am.monotone (Fin.zero_le i), a1 ▸ am.monotone (Fin.le_last i)⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact rg ⟨b0 ▸ bm.monotone (Fin.zero_le i), b1 ▸ bm.monotone (Fin.le_last i)⟩
  have Vc : 1 < V.card := Finset.one_lt_card.mpr ⟨0, V0, 1, V1, zero_ne_one⟩
  obtain ⟨N, hN⟩ : ∃ N, V.card = N + 1 := ⟨V.card - 1, by omega⟩
  have N0 : 0 < N := by omega
  set e := V.orderEmbOfFin hN with he
  have re : ∀ v ∈ V, v ∈ range e := fun v hv => by
    rw [he, Finset.range_orderEmbOfFin]; exact hv
  have e0 : e 0 = 0 := by
    obtain ⟨i, hi⟩ := re 0 V0
    exact le_antisymm (hi ▸ e.monotone (Fin.zero_le i)) (Vr _ (V.orderEmbOfFin_mem hN 0)).1
  have eN : e (Fin.last N) = 1 := by
    obtain ⟨i, hi⟩ := re 1 V1
    exact le_antisymm (Vr _ (V.orderEmbOfFin_mem hN _)).2 (hi ▸ e.monotone (Fin.le_last i))
  obtain ⟨M, c, x, c0, c1, cr, fx, x0, xM, xs, caff⟩ :=
    refine_way f hf f0 f1 a am a0 a1 aff e e.strictMono e0 eN (fun i => re _ (fa i))
  obtain ⟨K, d, y, d0, d1, dr, gy, y0, yK, ys, daff⟩ :=
    refine_way g hg g0 g1 b bm b0 b1 bff e e.strictMono e0 eN (fun j => re _ (gb j))
  let G : SimpleGraph (Fin (M + 1) × Fin (K + 1)) :=
    { Adj := fun p q => ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1) ∧
        ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2) ∧ (x p.1 : ℕ) = y p.2 ∧ (x q.1 : ℕ) = y q.2
      symm := ⟨fun p q h => ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩⟩
      loopless := ⟨fun p h => by rcases h.1 with h | h <;> omega⟩ }
  have reach := discrete_climbers (N := N) N0 (fun i => (x i : ℕ)) (fun j => (y j : ℕ))
    (by simp [x0]) (by simp [y0]) (by simp [xM]) (by simp [yK])
    (fun i => Nat.le_of_lt_succ (x i).2) (fun j => Nat.le_of_lt_succ (y j).2) xs ys G
    (fun _ _ => Iff.rfl)
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ f p.1 = g p.2} with hS
  -- an affine piece keeps convex combinations
  have piece : ∀ {M : ℕ} (c : Fin (M + 1) → ℝ) (f : ℝ → ℝ),
      (∀ i : Fin M, ∃ α β : ℝ, ∀ t ∈ uIcc (c i.castSucc) (c i.succ), f t = α * t + β) →
      ∀ i i' : Fin (M + 1), ((i : ℕ) + 1 = i' ∨ (i' : ℕ) + 1 = i) → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u + v = 1 → f (u * c i + v * c i') = u * f (c i) + v * f (c i') := by
    intro M c f aff i i' h u v u0 v0 uv
    have : ∃ α β : ℝ, ∀ t ∈ uIcc (c i) (c i'), f t = α * t + β := by
      rcases h with h | h
      · have q := aff ⟨i, by omega⟩
        rwa [show (⟨i, by omega⟩ : Fin M).castSucc = i from Fin.ext (by simp),
          show (⟨i, by omega⟩ : Fin M).succ = i' from Fin.ext (by simpa using h)] at q
      · have q := aff ⟨i', by omega⟩
        rw [show (⟨i', by omega⟩ : Fin M).castSucc = i' from Fin.ext (by simp),
          show (⟨i', by omega⟩ : Fin M).succ = i from Fin.ext (by simpa using h), uIcc_comm] at q
        exact q
    obtain ⟨α, β, q⟩ := this
    have mem : u * c i + v * c i' ∈ uIcc (c i) (c i') := by
      rw [← segment_eq_uIcc]
      exact ⟨u, v, u0, v0, uv, rfl⟩
    rw [q _ mem, q _ left_mem_uIcc, q _ right_mem_uIcc]
    have : v = 1 - u := by linarith
    subst this; ring
  have join : ∀ p q, G.Adj p q → JoinedIn S (c p.1, d p.2) (c q.1, d q.2) := by
    rintro p q ⟨h1, h2, e1, e2⟩
    have sub : segment ℝ (c p.1, d p.2) (c q.1, d q.2) ⊆ S := by
      rintro z ⟨u, v, u0, v0, uv, rfl⟩
      simp only [hS, mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      refine ⟨convex_Icc (0 : ℝ) 1 (cr _) (cr _) u0 v0 uv,
        convex_Icc (0 : ℝ) 1 (dr _) (dr _) u0 v0 uv, ?_⟩
      rw [piece c f caff _ _ h1 u v u0 v0 uv, piece d g daff _ _ h2 u v u0 v0 uv,
        fx, fx, gy, gy, Fin.ext e1, Fin.ext e2]
    have := (convex_segment (𝕜 := ℝ) (c p.1, d p.2) (c q.1, d q.2)).isPathConnected
      ⟨_, left_mem_segment ℝ _ _⟩
    exact (this.joinedIn _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)).mono sub
  have start : (c 0, d 0) ∈ S := by
    refine ⟨cr _, dr _, ?_⟩
    change f (c 0) = g (d 0)
    rw [c0, d0, f0, g0]
  have all : ∀ q, Relation.ReflTransGen G.Adj (0, 0) q → JoinedIn S (c 0, d 0) (c q.1, d q.2) := by
    intro q h
    induction h with
    | refl => exact JoinedIn.refl start
    | tail _ adj ih => exact ih.trans (join _ _ adj)
  have J := all _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp reach)
  simp only [c1, d1, c0, d0] at J
  obtain ⟨γ, hγ⟩ := J
  have mem : ∀ τ, γ.extend τ ∈ S := fun τ => hγ _
  refine ⟨fun τ => (γ.extend τ).1, fun τ => (γ.extend τ).2,
    (continuous_fst.comp γ.continuous_extend).continuousOn,
    (continuous_snd.comp γ.continuous_extend).continuousOn,
    fun τ _ => (mem τ).1, fun τ _ => (mem τ).2.1, by simp, by simp, by simp, by simp,
    fun τ _ => (mem τ).2.2⟩

/-! ### Four quarters -/

/-- The coordinate of a point of the plane in the direction `θ`. -/
noncomputable def along (θ : ℝ) (p : ℝ × ℝ) : ℝ := Real.cos θ * p.1 + Real.sin θ * p.2

lemma line_null (θ c : ℝ) : volume {p : ℝ × ℝ | along θ p = c} = 0 := by
  set L : ℝ × ℝ →ₗ[ℝ] ℝ :=
    Real.cos θ • LinearMap.fst ℝ ℝ ℝ + Real.sin θ • LinearMap.snd ℝ ℝ ℝ with hL
  have La : ∀ p, L p = along θ p := fun p => by simp [hL, along]
  set p0 : ℝ × ℝ := (c * Real.cos θ, c * Real.sin θ) with hp0
  have L0 : L p0 = c := by
    rw [La]; simp only [along, hp0]
    linear_combination c * Real.cos_sq_add_sin_sq θ
  have e : {p : ℝ × ℝ | along θ p = c} = (fun p => p + (-p0)) ⁻¹' (LinearMap.ker L : Set (ℝ × ℝ)) := by
    ext p
    simp [← La, map_add, L0, add_neg_eq_zero]
  rw [e, measure_preimage_add_right]
  apply Measure.addHaar_submodule
  intro top
  have : (Real.cos θ, Real.sin θ) ∈ LinearMap.ker L := top ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, La] at this
  simp only [along] at this
  nlinarith [Real.cos_sq_add_sin_sq θ]

lemma continuous_along (p : ℝ × ℝ) : Continuous (fun θ => along θ p) := by
  unfold along; fun_prop

lemma continuous_along' (θ : ℝ) : Continuous (along θ) := by
  unfold along; fun_prop

/-- The area of the part of `K` on one side of two lines depends continuously on them. -/
lemma continuous_area {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (θ φ c d : X → ℝ) (cθ : Continuous θ) (cφ : Continuous φ)
    (cc : Continuous c) (cd : Continuous d) :
    Continuous (fun x => volume.real (K ∩ {p | along (θ x) p ≤ c x ∧ along (φ x) p ≤ d x})) := by
  have meas : ∀ x, MeasurableSet {p : ℝ × ℝ | along (θ x) p ≤ c x ∧ along (φ x) p ≤ d x} := fun x =>
    ((isClosed_le (continuous_along' _) continuous_const).inter
      (isClosed_le (continuous_along' _) continuous_const)).measurableSet
  have eq : (fun x => volume.real (K ∩ {p | along (θ x) p ≤ c x ∧ along (φ x) p ≤ d x})) =
      fun x => ∫ p in K, {p | along (θ x) p ≤ c x ∧ along (φ x) p ≤ d x}.indicator
        (fun _ => (1 : ℝ)) p := by
    funext x
    rw [setIntegral_indicator (meas x), setIntegral_const, smul_eq_mul, mul_one]
  rw [eq, continuous_iff_continuousAt]
  intro x0
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  refine continuousAt_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun x =>
      (measurable_const.indicator (meas x)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => Eventually.of_forall fun p => ?_
    refine (norm_indicator_le_norm_self (fun _ => (1 : ℝ)) p).trans ?_
    simp
  · have n1 : ∀ᵐ p ∂volume.restrict K, along (θ x0) p ≠ c x0 := by
      apply ae_restrict_of_ae
      rw [ae_iff]; simpa using line_null (θ x0) (c x0)
    have n2 : ∀ᵐ p ∂volume.restrict K, along (φ x0) p ≠ d x0 := by
      apply ae_restrict_of_ae
      rw [ae_iff]; simpa using line_null (φ x0) (d x0)
    filter_upwards [n1, n2] with p h1 h2
    have c1 : ContinuousAt (fun x => along (θ x) p) x0 :=
      ((continuous_along p).comp cθ).continuousAt
    have c2 : ContinuousAt (fun x => along (φ x) p) x0 :=
      ((continuous_along p).comp cφ).continuousAt
    have side : ∀ (u v : X → ℝ), ContinuousAt u x0 → ContinuousAt v x0 → u x0 ≠ v x0 →
        ∀ᶠ x in 𝓝 x0, (u x ≤ v x ↔ u x0 ≤ v x0) := by
      intro u v hu hv ne
      rcases lt_or_gt_of_ne ne with h | h
      · filter_upwards [hu.eventually_lt hv h] with x hx
        exact iff_of_true hx.le h.le
      · filter_upwards [hv.eventually_lt hu h] with x hx
        exact iff_of_false (not_le.mpr hx) (not_le.mpr h)
    refine (continuousAt_const (y := {p | along (θ x0) p ≤ c x0 ∧ along (φ x0) p ≤ d x0}.indicator
      (fun _ => (1 : ℝ)) p)).congr ?_
    filter_upwards [side _ _ c1 cc.continuousAt h1, side _ _ c2 cd.continuousAt h2] with x a b
    simp only [indicator, mem_setOf_eq, a, b]

/-- `four-quarters`: a compact convex set of the plane with interior points is cut into four parts of
equal area by two lines at right angles. -/
theorem four_quarters (K : Set (ℝ × ℝ)) (hK : IsCompact K) (conv : Convex ℝ K)
    (int : (interior K).Nonempty) :
    ∃ θ c d : ℝ,
      let u := fun p : ℝ × ℝ => Real.cos θ * p.1 + Real.sin θ * p.2;
      let v := fun p : ℝ × ℝ => -Real.sin θ * p.1 + Real.cos θ * p.2;
      volume.real (K ∩ {p | u p ≤ c ∧ v p ≤ d}) = volume.real K / 4 ∧
      volume.real (K ∩ {p | c ≤ u p ∧ v p ≤ d}) = volume.real K / 4 ∧
      volume.real (K ∩ {p | u p ≤ c ∧ d ≤ v p}) = volume.real K / 4 ∧
      volume.real (K ∩ {p | c ≤ u p ∧ d ≤ v p}) = volume.real K / 4 := by
  have Kfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have KN : K.Nonempty := int.mono interior_subset
  set A := volume.real K with hA
  have A0 : 0 < A := by
    have : 0 < volume K :=
      lt_of_lt_of_le (isOpen_interior.measure_pos volume int) (measure_mono interior_subset)
    exact ENNReal.toReal_pos this.ne' Kfin
  -- a line cuts `K` into two parts whose areas add up
  have split : ∀ (θ c : ℝ) (S : Set (ℝ × ℝ)), MeasurableSet S →
      volume.real (K ∩ S ∩ {p | along θ p ≤ c}) + volume.real (K ∩ S ∩ {p | c ≤ along θ p}) =
        volume.real (K ∩ S) := by
    intro θ c S mS
    have mle : MeasurableSet {p : ℝ × ℝ | along θ p ≤ c} :=
      (isClosed_le (continuous_along' _) continuous_const).measurableSet
    have fin : volume (K ∩ S) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left Kfin
    have e : volume.real (K ∩ S ∩ {p | c ≤ along θ p}) =
        volume.real ((K ∩ S) \ {p | along θ p ≤ c}) := by
      apply measureReal_congr
      have : ∀ᵐ p : ℝ × ℝ, along θ p ≠ c := by
        rw [ae_iff]; simpa using line_null θ c
      filter_upwards [this] with p hp
      change (p ∈ K ∩ S ∧ c ≤ along θ p) ↔ (p ∈ K ∩ S ∧ ¬ along θ p ≤ c)
      rw [not_le]
      exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h hp.symm, le_of_lt⟩
    rw [e]
    exact measureReal_inter_add_diff mle fin
  set F : ℝ → ℝ → ℝ := fun θ c => volume.real (K ∩ {p | along θ p ≤ c}) with hF
  have mono : ∀ θ, Monotone (F θ) := fun θ c c' h =>
    measureReal_mono (inter_subset_inter_right _ fun p (hp : along θ p ≤ c) => hp.trans h)
      (measure_ne_top_of_subset inter_subset_left Kfin)
  have contF : ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X] (θ c : X → ℝ),
      Continuous θ → Continuous c → Continuous (fun x => F (θ x) (c x)) := by
    intro X _ _ θ c cθ cc
    have := continuous_area K hK θ θ c c cθ cθ cc cc
    simpa only [and_self] using this
  have ex : ∀ θ, ∃ c, F θ c = A / 2 := by
    intro θ
    obtain ⟨p, _, pmin⟩ := hK.exists_isMinOn KN (continuous_along' θ).continuousOn
    obtain ⟨q, _, qmax⟩ := hK.exists_isMaxOn KN (continuous_along' θ).continuousOn
    have lo : F θ (along θ p - 1) = 0 := by
      have : K ∩ {r | along θ r ≤ along θ p - 1} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro r ⟨rK, h⟩
        have h1 : along θ p ≤ along θ r := pmin rK
        have h2 : along θ r ≤ along θ p - 1 := h
        linarith
      simp only [hF, this, measureReal_empty]
    have hi : F θ (along θ q) = A := by
      have : K ∩ {r | along θ r ≤ along θ q} = K := inter_eq_left.mpr fun r rK => qmax rK
      simp only [hF, this, hA]
    have mem : A / 2 ∈ uIcc (F θ (along θ p - 1)) (F θ (along θ q)) := by
      rw [lo, hi]; exact Icc_subset_uIcc ⟨by linarith, by linarith⟩
    obtain ⟨c, _, e⟩ := intermediate_value_uIcc
      (contF (fun _ => θ) id continuous_const continuous_id).continuousOn mem
    exact ⟨c, e⟩
  choose c hc using ex
  -- the halving line is the only one
  have strict : ∀ θ c₁ c₂, F θ c₁ = A / 2 → F θ c₂ = A / 2 → ¬ c₁ < c₂ := by
    intro θ c₁ c₂ h1 h2 lt
    have inner : ∀ S : Set (ℝ × ℝ), IsOpen S → (∀ p ∈ interior K, p ∉ S) → volume (K ∩ S) = 0 := by
      intro S oS h
      refine measure_mono_null ?_ (conv.addHaar_frontier volume)
      intro p hp
      exact ⟨subset_closure hp.1, fun q => h p q hp.2⟩
    have left : ∃ p ∈ interior K, along θ p < c₁ := by
      by_contra q
      push Not at q
      have z := inner {p | along θ p < c₁} (isOpen_lt (continuous_along' θ) continuous_const)
        (fun p hp h => not_lt.mpr (q p hp) h)
      have : F θ c₁ = 0 := by
        have : volume (K ∩ {p | along θ p ≤ c₁}) = 0 := by
          refine measure_mono_null (t := K ∩ {p | along θ p < c₁} ∪ {p | along θ p = c₁}) ?_
            (measure_union_null z (line_null θ c₁))
          rintro p ⟨pK, (h : along θ p ≤ c₁)⟩
          rcases h.lt_or_eq with h | h
          · exact Or.inl ⟨pK, h⟩
          · exact Or.inr h
        simp only [hF, measureReal_def, this, ENNReal.toReal_zero]
      linarith
    have right : ∃ p ∈ interior K, c₂ < along θ p := by
      by_contra q
      push Not at q
      have z := inner {p | c₂ < along θ p} (isOpen_lt continuous_const (continuous_along' θ))
        (fun p hp h => not_lt.mpr (q p hp) h)
      have : volume.real (K ∩ {p | c₂ ≤ along θ p}) = 0 := by
        have : volume (K ∩ {p | c₂ ≤ along θ p}) = 0 := by
          refine measure_mono_null (t := K ∩ {p | c₂ < along θ p} ∪ {p | along θ p = c₂}) ?_
            (measure_union_null z (line_null θ c₂))
          rintro p ⟨pK, (h : c₂ ≤ along θ p)⟩
          rcases h.lt_or_eq with h | h
          · exact Or.inl ⟨pK, h⟩
          · exact Or.inr h.symm
        simp only [measureReal_def, this, ENNReal.toReal_zero]
      have s := split θ c₂ univ MeasurableSet.univ
      rw [inter_univ, this, add_zero] at s
      change F θ c₂ = A at s
      linarith
    obtain ⟨p, pi, pl⟩ := left
    obtain ⟨q, qi, qr⟩ := right
    have slab : ∃ r ∈ interior K, c₁ < along θ r ∧ along θ r < c₂ := by
      have pc : IsPreconnected (along θ '' interior K) :=
        (conv.interior.isPreconnected).image _ (continuous_along' θ).continuousOn
      have : (c₁ + c₂) / 2 ∈ along θ '' interior K :=
        pc.Icc_subset (mem_image_of_mem _ pi) (mem_image_of_mem _ qi) ⟨by linarith, by linarith⟩
      obtain ⟨r, ri, e⟩ := this
      exact ⟨r, ri, by rw [e]; linarith, by rw [e]; linarith⟩
    obtain ⟨r, ri, r1, r2⟩ := slab
    set U := interior K ∩ ({p | c₁ < along θ p} ∩ {p | along θ p < c₂}) with hU
    have Uo : IsOpen U := isOpen_interior.inter
      ((isOpen_lt continuous_const (continuous_along' θ)).inter
        (isOpen_lt (continuous_along' θ) continuous_const))
    have Up : 0 < volume U := Uo.measure_pos volume ⟨r, ri, r1, r2⟩
    have le : F θ c₁ + volume.real U ≤ F θ c₂ := by
      have dis : Disjoint (K ∩ {p | along θ p ≤ c₁}) U := by
        rw [disjoint_left]
        rintro z ⟨_, (h : along θ z ≤ c₁)⟩ ⟨_, (h' : c₁ < along θ z), _⟩
        linarith
      have fu : volume U ≠ ⊤ :=
        measure_ne_top_of_subset (inter_subset_left.trans interior_subset) Kfin
      simp only [hF]
      rw [← measureReal_union dis Uo.measurableSet
        (measure_ne_top_of_subset inter_subset_left Kfin) fu]
      refine measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_left Kfin)
      rintro z (⟨zK, (h : along θ z ≤ c₁)⟩ | ⟨zi, _, (h : along θ z < c₂)⟩)
      · exact ⟨zK, h.trans lt.le⟩
      · exact ⟨interior_subset zi, h.le⟩
    have : 0 < volume.real U :=
      ENNReal.toReal_pos Up.ne' (measure_ne_top_of_subset (inter_subset_left.trans interior_subset) Kfin)
    linarith
  have uniq : ∀ θ c', F θ c' = A / 2 → c' = c θ := by
    intro θ c' h
    rcases lt_trichotomy c' (c θ) with q | q | q
    · exact absurd q (strict θ _ _ h (hc θ))
    · exact q
    · exact absurd q (strict θ _ _ (hc θ) h)
  have cc : Continuous c := by
    rw [continuous_iff_continuousAt]
    intro θ0
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε ε0
    have lo : F θ0 (c θ0 - ε / 2) < A / 2 := by
      refine lt_of_le_of_ne (hc θ0 ▸ mono θ0 (by linarith)) fun e => ?_
      have := uniq θ0 _ e; linarith
    have hi : A / 2 < F θ0 (c θ0 + ε / 2) := by
      refine lt_of_le_of_ne (hc θ0 ▸ mono θ0 (by linarith)) fun e => ?_
      have := uniq θ0 _ e.symm; linarith
    have e1 := (contF id (fun _ => c θ0 - ε / 2) continuous_id continuous_const).continuousAt
      (x := θ0) |>.eventually_lt_const lo
    have e2 := (contF id (fun _ => c θ0 + ε / 2) continuous_id continuous_const).continuousAt
      (x := θ0) |>.eventually_const_lt hi
    filter_upwards [e1, e2] with θ h1 h2
    simp only [id] at h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor
    · by_contra q
      have := mono θ (show c θ ≤ c θ0 - ε / 2 by linarith)
      rw [hc θ] at this; linarith
    · by_contra q
      have := mono θ (show c θ0 + ε / 2 ≤ c θ by linarith)
      rw [hc θ] at this; linarith
  -- turning by a right angle
  have turn : ∀ θ p, along (θ + Real.pi / 2) p = -Real.sin θ * p.1 + Real.cos θ * p.2 := by
    intro θ p
    simp only [along, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have opp : ∀ θ p, along (θ + Real.pi / 2 + Real.pi / 2) p = -along θ p := by
    intro θ p
    simp only [along, show θ + Real.pi / 2 + Real.pi / 2 = θ + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi]
    ring
  have copp : ∀ θ, c (θ + Real.pi / 2 + Real.pi / 2) = -c θ := by
    intro θ
    symm
    apply uniq
    have s := split θ (c θ) univ MeasurableSet.univ
    rw [inter_univ] at s
    change F θ (c θ) + _ = A at s
    rw [hc θ] at s
    have e : {p | along (θ + Real.pi / 2 + Real.pi / 2) p ≤ -c θ} = {p | c θ ≤ along θ p} := by
      ext p; simp only [mem_setOf_eq, opp, neg_le_neg_iff]
    simp only [hF, e]
    linarith
  set Q : ℝ → ℝ := fun θ => volume.real
    (K ∩ {p | along θ p ≤ c θ ∧ along (θ + Real.pi / 2) p ≤ c (θ + Real.pi / 2)}) with hQ
  have cQ : Continuous Q :=
    continuous_area K hK id (fun θ => θ + Real.pi / 2) c (fun θ => c (θ + Real.pi / 2))
      continuous_id (by fun_prop) cc (cc.comp (by fun_prop))
  have mset : ∀ θ d, MeasurableSet {p : ℝ × ℝ | along θ p ≤ d} := fun θ d =>
    (isClosed_le (continuous_along' _) continuous_const).measurableSet
  have mset' : ∀ θ d, MeasurableSet {p : ℝ × ℝ | d ≤ along θ p} := fun θ d =>
    (isClosed_le continuous_const (continuous_along' _)).measurableSet
  have parts : ∀ θ,
      let a := c θ;
      let b := c (θ + Real.pi / 2);
      let φ := θ + Real.pi / 2;
      volume.real (K ∩ {p | a ≤ along θ p ∧ along φ p ≤ b}) = A / 2 - Q θ ∧
      volume.real (K ∩ {p | along θ p ≤ a ∧ b ≤ along φ p}) = A / 2 - Q θ ∧
      volume.real (K ∩ {p | a ≤ along θ p ∧ b ≤ along φ p}) = Q θ := by
    intro θ a b φ
    have s1 := split θ a _ (mset φ b)
    have s2 := split φ b _ (mset θ a)
    have s3 := split φ b _ (mset' θ a)
    have s4 := split θ a univ MeasurableSet.univ
    have hb : volume.real (K ∩ {p | along φ p ≤ b}) = A / 2 := hc φ
    have ha : volume.real (K ∩ {p | along θ p ≤ a}) = A / 2 := hc θ
    rw [inter_univ] at s4
    rw [hb] at s1
    rw [ha] at s2
    have q : Q θ = volume.real (K ∩ {p | along θ p ≤ a ∧ along φ p ≤ b}) := rfl
    have r : ∀ (S T : Set (ℝ × ℝ)), K ∩ S ∩ T = K ∩ (S ∩ T) := fun S T => inter_assoc _ _ _
    have e1 : K ∩ {p | along φ p ≤ b} ∩ {p | along θ p ≤ a} =
        K ∩ {p | along θ p ≤ a ∧ along φ p ≤ b} := by
      rw [r, inter_comm {p | along φ p ≤ b}]; rfl
    have e2 : K ∩ {p | along φ p ≤ b} ∩ {p | a ≤ along θ p} =
        K ∩ {p | a ≤ along θ p ∧ along φ p ≤ b} := by
      rw [r, inter_comm {p | along φ p ≤ b}]; rfl
    rw [e1, e2, ← q] at s1
    rw [r, r] at s2 s3
    change volume.real (K ∩ {p | along θ p ≤ a ∧ along φ p ≤ b}) +
      volume.real (K ∩ {p | along θ p ≤ a ∧ b ≤ along φ p}) = _ at s2
    change volume.real (K ∩ {p | a ≤ along θ p ∧ along φ p ≤ b}) +
      volume.real (K ∩ {p | a ≤ along θ p ∧ b ≤ along φ p}) =
        volume.real (K ∩ {p | a ≤ along θ p}) at s3
    change volume.real (K ∩ {p | along θ p ≤ a}) + volume.real (K ∩ {p | a ≤ along θ p}) = A at s4
    rw [← q] at s2
    exact ⟨by linarith, by linarith, by linarith⟩
  have flip : ∀ θ, Q (θ + Real.pi / 2) = A / 2 - Q θ := by
    intro θ
    have h : volume.real (K ∩ {p | c θ ≤ along θ p ∧ along (θ + Real.pi / 2) p ≤ c (θ + Real.pi / 2)})
        = A / 2 - Q θ := (parts θ).1
    have e : {p | along (θ + Real.pi / 2) p ≤ c (θ + Real.pi / 2) ∧
          along (θ + Real.pi / 2 + Real.pi / 2) p ≤ c (θ + Real.pi / 2 + Real.pi / 2)} =
        {p | c θ ≤ along θ p ∧ along (θ + Real.pi / 2) p ≤ c (θ + Real.pi / 2)} := by
      ext p
      simp only [mem_setOf_eq, copp, opp, neg_le_neg_iff]
      exact and_comm
    rw [← h, ← e]
  have mid : A / 4 ∈ uIcc (Q 0) (Q (0 + Real.pi / 2)) := by
    rw [flip, mem_uIcc]
    rcases le_total (Q 0) (A / 4) with q | q
    · exact Or.inl ⟨q, by linarith⟩
    · exact Or.inr ⟨by linarith, q⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_uIcc cQ.continuousOn mid
  have P := parts θ
  refine ⟨θ, c θ, c (θ + Real.pi / 2), ?_⟩
  intro u v
  have hu : u = along θ := rfl
  have hv : v = along (θ + Real.pi / 2) := funext fun p => (turn θ p).symm
  rw [hu, hv]
  exact ⟨hθ, by rw [P.1, hθ]; ring, by rw [P.2.1, hθ]; ring, by rw [P.2.2, hθ]⟩

end Arche.Lessons.Claims.Cont1
