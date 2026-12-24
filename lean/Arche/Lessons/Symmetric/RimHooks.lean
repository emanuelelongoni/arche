import Arche.Lessons.Symmetric.Shared

/-!
# Rim hooks

A rim hook of `l` is described by the diagram `u` that remains. It is compared with the change of
one of the decreasing numbers `l_j + m - 1 - j` (step 2 of
`grp.symmetric.murnaghan-nakayama.proof`). Rows are numbered from `0`.
-/
namespace Arche.Lessons.Symmetric.RimHooks
open Finset
open Arche.Lessons.TableauxAndPaths.Tableaux (Y byRows sz)

/-- Two boxes with a common side. -/
def Next (c d : ℕ × ℕ) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

/-- A set of boxes is connected if one gets from each of its boxes to each other one through boxes
of the set with a common side. -/
def Connected (H : Finset (ℕ × ℕ)) : Prop := H.Nonempty ∧ ∀ c ∈ H, ∀ d ∈ H,
  Relation.ReflTransGen (fun x y => x ∈ H ∧ y ∈ H ∧ Next x y) c d

/-- The boxes of `l` outside of `u` form a rim hook of `l`: a connected set without a `2` by `2`
square whose removal leaves the diagram `u`. -/
structure RimHook (u l : Y) : Prop where
  le : u ≤ l
  connected : Connected (l.cells \ u.cells)
  noSquare : ∀ i j, ¬ ((i, j) ∈ l.cells \ u.cells ∧ (i, j + 1) ∈ l.cells \ u.cells ∧
    (i + 1, j) ∈ l.cells \ u.cells ∧ (i + 1, j + 1) ∈ l.cells \ u.cells)

/-- The number of the rows of the rim hook minus `1`. -/
def height (u l : Y) : ℕ := #((l.cells \ u.cells).image Prod.fst) - 1

/-- The rows of a rim hook that begins in row `i` and ends in row `i + h`. -/
structure Strip (i h : ℕ) (u l : ℕ → ℕ) : Prop where
  before : ∀ j < i, u j = l j
  inside : ∀ j, i ≤ j → j < i + h → u j + 1 = l (j + 1)
  last : u (i + h) < l (i + h)
  after : ∀ j, i + h < j → u j = l j

lemma mem_diff {u l : Y} {a b : ℕ} :
    (a, b) ∈ l.cells \ u.cells ↔ u.rowLen a ≤ b ∧ b < l.rowLen a := by
  rw [mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  omega

lemma strip_lt {i h : ℕ} {u l : ℕ → ℕ} (anti : Antitone l) (s : Strip i h u l) {j : ℕ}
    (hi : i ≤ j) (hj : j ≤ i + h) : u j < l j := by
  rcases hj.eq_or_lt with rfl | lt
  · exact s.last
  · have := s.inside j hi lt
    have := anti (Nat.le_succ j)
    simp only [Nat.succ_eq_add_one] at this
    omega

lemma strip_eq {i h : ℕ} {u l : ℕ → ℕ} (s : Strip i h u l) {j : ℕ}
    (hj : ¬ (i ≤ j ∧ j ≤ i + h)) : u j = l j := by
  by_cases h1 : j < i
  · exact s.before j h1
  · exact s.after j (by omega)

/-- The first row of the strip is determined. -/
lemma strip_first {i h i' h' : ℕ} {u l : ℕ → ℕ} (anti : Antitone l) (s : Strip i h u l)
    (s' : Strip i' h' u l) : i = i' := by
  have a := strip_lt anti s le_rfl (Nat.le_add_right _ _)
  have b := strip_lt anti s' le_rfl (Nat.le_add_right _ _)
  rcases lt_trichotomy i i' with g | g | g
  · exact absurd (s'.before i g) a.ne
  · exact g
  · exact absurd (s.before i' g) b.ne

/-- A rim hook has the rows of a strip. -/
theorem strip_of_hook {u l : Y} (s : RimHook u l) : ∃ i h, Strip i h u.rowLen l.rowLen := by
  have le (j : ℕ) : u.rowLen j ≤ l.rowLen j := by
    by_contra! g
    have := YoungDiagram.mem_iff_lt_rowLen.mp (s.le (YoungDiagram.mem_iff_lt_rowLen.mpr g))
    exact lt_irrefl _ this
  let R := (l.cells \ u.cells).image Prod.fst
  have memR (j : ℕ) : j ∈ R ↔ u.rowLen j < l.rowLen j := by
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, hc, rfl⟩ := mem_image.mp h
      have := mem_diff.mp hc
      exact this.1.trans_lt this.2
    · exact fun h => mem_image.mpr ⟨(j, u.rowLen j), mem_diff.mpr ⟨le_rfl, h⟩, rfl⟩
  have ne : R.Nonempty := s.connected.1.image _
  -- a path from the rows up to `a` to the rows below uses a common column of the rows `a`, `a+1`
  have cross (a : ℕ) (c d : ℕ × ℕ) (path : Relation.ReflTransGen
      (fun x y => x ∈ l.cells \ u.cells ∧ y ∈ l.cells \ u.cells ∧ Next x y) c d)
      (hc : c.1 ≤ a) : a < d.1 → u.rowLen a < l.rowLen (a + 1) := by
    induction path with
    | refl => intro h; omega
    | @tail x y _ step ih =>
      intro hy
      by_cases hx : a < x.1
      · exact ih hx
      obtain ⟨mx, my, nx⟩ := step
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only [Next] at nx hx hy
      have mx := mem_diff.mp mx
      have my := mem_diff.mp my
      obtain ⟨rfl, rfl, rfl⟩ : x1 = a ∧ y1 = a + 1 ∧ x2 = y2 := by omega
      omega
  let i := R.min' ne
  let e := R.max' ne
  have ie : i ≤ e := min'_le_max' _ _
  have hi : u.rowLen i < l.rowLen i := (memR i).mp (min'_mem _ _)
  have he : u.rowLen e < l.rowLen e := (memR e).mp (max'_mem _ _)
  refine ⟨i, e - i, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    have := le j
    by_contra g
    exact hj.not_ge (min'_le _ _ ((memR j).mpr (by omega)))
  · intro j h1 h2
    have h3 : u.rowLen j < l.rowLen (j + 1) :=
      cross j (i, u.rowLen i) (e, u.rowLen e) (s.connected.2 _ (mem_diff.mpr ⟨le_rfl, hi⟩) _
        (mem_diff.mpr ⟨le_rfl, he⟩)) h1 (by simp only; omega)
    by_contra g
    have h4 := l.rowLen_anti j (j + 1) (Nat.le_succ j)
    have h5 := u.rowLen_anti j (j + 1) (Nat.le_succ j)
    refine s.noSquare j (u.rowLen j) ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem_diff] <;> omega
  · rw [Nat.add_sub_cancel' ie]
    exact he
  · intro j hj
    have := le j
    by_contra g
    have := le_max' _ _ ((memR j).mpr (by omega))
    change j ≤ e at this
    omega

/-- Conversely the boxes of a strip form a rim hook. -/
theorem hook_of_strip {u l : Y} {i h : ℕ} (s : Strip i h u.rowLen l.rowLen) : RimHook u l := by
  have anti : Antitone l.rowLen := fun a b => l.rowLen_anti a b
  have rows {a : ℕ} (g : u.rowLen a < l.rowLen a) : i ≤ a ∧ a ≤ i + h :=
    by_contra fun no => g.ne (strip_eq s no)
  have sym {c d : ℕ × ℕ} (p : Relation.ReflTransGen
      (fun x y => x ∈ l.cells \ u.cells ∧ y ∈ l.cells \ u.cells ∧ Next x y) c d) :
      Relation.ReflTransGen
        (fun x y => x ∈ l.cells \ u.cells ∧ y ∈ l.cells \ u.cells ∧ Next x y) d c := by
    induction p with
    | refl => exact .refl
    | @tail x y _ step ih =>
      refine .head ⟨step.2.1, step.1, ?_⟩ ih
      have n := step.2.2
      unfold Next at *
      omega
  have left (a k : ℕ) (hk : u.rowLen a + k < l.rowLen a) : Relation.ReflTransGen
      (fun x y => x ∈ l.cells \ u.cells ∧ y ∈ l.cells \ u.cells ∧ Next x y)
      (a, u.rowLen a + k) (a, u.rowLen a) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      refine .head ⟨mem_diff.mpr ⟨by omega, hk⟩, mem_diff.mpr ⟨?_, ?_⟩, ?_⟩ (ih (by omega))
      · omega
      · omega
      · exact Or.inl ⟨rfl, Or.inr rfl⟩
  have down (k : ℕ) : ∀ a, i ≤ a → a + k = i + h → Relation.ReflTransGen
      (fun x y => x ∈ l.cells \ u.cells ∧ y ∈ l.cells \ u.cells ∧ Next x y)
      (a, u.rowLen a) (i + h, u.rowLen (i + h)) := by
    induction k with
    | zero => intro a _ e; rw [show a = i + h by omega]
    | succ k ih =>
      intro a ha e
      have h1 := s.inside a ha (by omega)
      have h2 := strip_lt anti s ha (by omega)
      have h3 := u.rowLen_anti a (a + 1) (Nat.le_succ a)
      refine .head ⟨mem_diff.mpr ⟨le_rfl, h2⟩, mem_diff.mpr ⟨h3, by omega⟩, ?_⟩
        (.trans ?_ (ih (a + 1) (by omega) (by omega)))
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · have := left (a + 1) (u.rowLen a - u.rowLen (a + 1)) (by omega)
        rwa [Nat.add_sub_cancel' h3] at this
  have base (c : ℕ × ℕ) (hc : c ∈ l.cells \ u.cells) : Relation.ReflTransGen
      (fun x y => x ∈ l.cells \ u.cells ∧ y ∈ l.cells \ u.cells ∧ Next x y)
      c (i + h, u.rowLen (i + h)) := by
    obtain ⟨a, b⟩ := c
    have hb := mem_diff.mp hc
    have ha := rows (hb.1.trans_lt hb.2)
    have := left a (b - u.rowLen a) (by omega)
    rw [Nat.add_sub_cancel' hb.1] at this
    exact this.trans (down (i + h - a) a ha.1 (by omega))
  refine ⟨?_, ⟨⟨(i + h, u.rowLen (i + h)), mem_diff.mpr ⟨le_rfl, s.last⟩⟩, fun c hc d hd =>
    (base c hc).trans (sym (base d hd))⟩, ?_⟩
  · rintro ⟨a, b⟩ hc
    rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
    by_cases g : i ≤ a ∧ a ≤ i + h
    · exact hc.trans (strip_lt anti s g.1 g.2)
    · rwa [← strip_eq s g]
  · rintro a b ⟨h1, _, _, h4⟩
    have h1 := mem_diff.mp h1
    have h4 := mem_diff.mp h4
    have g1 := rows (h1.1.trans_lt h1.2)
    have g4 := rows (h4.1.trans_lt h4.2)
    have := s.inside a g1.1 (by omega)
    omega

/-- The height of a strip. -/
lemma height_strip {u l : Y} {i h : ℕ} (s : Strip i h u.rowLen l.rowLen) : height u l = h := by
  have anti : Antitone l.rowLen := fun a b => l.rowLen_anti a b
  have e : (l.cells \ u.cells).image Prod.fst = Icc i (i + h) := by
    ext a
    rw [mem_Icc]
    constructor
    · intro ha
      obtain ⟨⟨a, b⟩, hc, rfl⟩ := mem_image.mp ha
      have := mem_diff.mp hc
      exact by_contra fun no => (this.1.trans_lt this.2).ne (strip_eq s no)
    · intro ha
      exact mem_image.mpr ⟨(a, u.rowLen a),
        mem_diff.mpr ⟨le_rfl, strip_lt anti s ha.1 ha.2⟩, rfl⟩
  rw [height, e, Nat.card_Icc]
  omega

/-! ### One of the numbers `l_j + m - 1 - j` is changed -/

/-- The decreasing numbers of a sequence of rows. -/
def level (m : ℕ) (l : ℕ → ℕ) (j : Fin m) : ℕ := l j + (m - 1 - j.val)

lemma level_anti {m : ℕ} {l : ℕ → ℕ} (anti : Antitone l) : StrictAnti (level m l) := by
  intro i j h
  have h1 : i.val < j.val := h
  have := anti h1.le
  have := j.isLt
  simp only [level]
  omega

/-- Apart from the changed number the numbers of `u` are those of `l`, moved by a cycle with
`h` exchanges. -/
lemma strip_cycle {m : ℕ} {i h : ℕ} {u l : ℕ → ℕ} (s : Strip i h u l) (hm : i + h < m) :
    ∃ c : Equiv.Perm (Fin m), Equiv.Perm.sign c = (-1) ^ h ∧ c ⟨i + h, hm⟩ = ⟨i, by omega⟩ ∧
      ∀ j ≠ ⟨i + h, hm⟩, level m l (c j) = level m u j := by
  have : NeZero m := ⟨by omega⟩
  let a : Fin m := ⟨i, by omega⟩
  let b : Fin m := ⟨i + h, hm⟩
  have ab : a ≤ b := Fin.le_def.mpr (Nat.le_add_right _ _)
  refine ⟨Fin.cycleIcc a b, ?_, Fin.cycleIcc_of_last ab, fun j hj => ?_⟩
  · rw [Fin.sign_cycleIcc_of_le ab]
    congr 1
    exact Nat.add_sub_cancel_left _ _
  · have hj : j.val ≠ i + h := fun e => hj (Fin.ext e)
    have := j.isLt
    by_cases h1 : j.val < i
    · rw [Fin.cycleIcc_of_lt (Fin.lt_def.mpr h1)]
      simp only [level, s.before j h1]
    by_cases h2 : i + h < j.val
    · rw [Fin.cycleIcc_of_gt (Fin.lt_def.mpr h2)]
      simp only [level, s.after j h2]
    have lt : j < b := Fin.lt_def.mpr (show j.val < i + h by omega)
    rw [Fin.cycleIcc_of_ge_of_lt (Fin.le_def.mpr (not_lt.mp h1)) lt]
    have v : (j + 1 : Fin m).val = j.val + 1 := Fin.val_add_one_of_lt' (by omega)
    have := s.inside j (not_lt.mp h1) lt
    simp only [level, v]
    omega

/-- If a number is lowered to a value `≥ 0` that is different from the others, a strip arises. -/
lemma strip_ex {m : ℕ} {l : ℕ → ℕ} (anti : Antitone l) (zero : ∀ j, m ≤ j → l j = 0) {i v : ℕ}
    (hi : i < m) (hv : v < l i + (m - 1 - i)) (other : ∀ j < m, j ≠ i → v ≠ l j + (m - 1 - j)) :
    ∃ h u, i + h < m ∧ Antitone u ∧ (∀ j, m ≤ j → u j = 0) ∧ Strip i h u l ∧
      u (i + h) + (m - 1 - (i + h)) = v := by
  classical
  let P := fun j => j < m ∧ v < l j + (m - 1 - j)
  let q := Nat.findGreatest P m
  have hq : P q := Nat.findGreatest_spec (P := P) hi.le ⟨hi, hv⟩
  have iq : i ≤ q := Nat.le_findGreatest hi.le ⟨hi, hv⟩
  have big (j) (h1 : q < j) (h2 : j < m) : l j + (m - 1 - j) < v := by
    have := Nat.findGreatest_is_greatest (P := P) h1 h2.le
    have h3 : ¬ v < l j + (m - 1 - j) := fun h => this ⟨h2, h⟩
    have := other j h2 (by omega)
    omega
  obtain ⟨qm, hq⟩ := hq
  have next : q + 1 < m → l (q + 1) + (m - 1 - (q + 1)) < v := big (q + 1) (by omega)
  have down (j) : l (j + 1) ≤ l j := anti (Nat.le_succ j)
  have pos : 1 ≤ l q := by
    by_contra g
    by_cases h : q + 1 < m
    · have := next h; omega
    · omega
  have low : m - 1 - q ≤ v := by
    by_cases h : q + 1 < m
    · have := next h; omega
    · omega
  let u : ℕ → ℕ := fun j =>
    if j < i then l j else if j < q then l (j + 1) - 1 else if j = q then v - (m - 1 - q) else l j
  have u1 {j} (h : j < i) : u j = l j := ite_eq_left h
  have u2 {j} (h : i ≤ j) (g : j < q) : u j = l (j + 1) - 1 := by
    simp only [u]; rw [ite_eq_right (by omega), ite_eq_left g]
  have u3 : u q = v - (m - 1 - q) := by
    simp only [u]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial]
  have u4 {j} (h : q < j) : u j = l j := by
    simp only [u]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have e : i + (q - i) = q := by omega
  refine ⟨q - i, u, by omega, ?_, ?_, ⟨fun j hj => u1 hj, ?_, ?_, ?_⟩, ?_⟩
  · refine antitone_nat_of_succ_le fun j => ?_
    have d0 := down j
    have d1 := down (j + 1)
    rcases lt_trichotomy j q with g | g | g
    · have lq : l q ≤ l (j + 1) := anti g
      by_cases g1 : j < i
      · rw [u1 g1]
        by_cases g2 : j + 1 < i
        · rw [u1 g2]; exact d0
        by_cases g3 : j + 1 < q
        · rw [u2 (by omega) g3]; omega
        · have : j + 1 = q := by omega
          rw [this, u3]; rw [this] at d0; omega
      · rw [u2 (by omega) g]
        by_cases g3 : j + 1 < q
        · rw [u2 (by omega) g3]; omega
        · have : j + 1 = q := by omega
          rw [this, u3]; omega
    · rw [g, show u (q + 1) = l (q + 1) from u4 (Nat.lt_succ_self _), u3]
      by_cases h : q + 1 < m
      · have := next h; omega
      · rw [zero _ (by omega)]; exact Nat.zero_le _
    · rw [u4 g, u4 (by omega)]; exact d0
  · intro j hj
    rw [u4 (show q < j by omega), zero j hj]
  · intro j h1 h2
    rw [e] at h2
    rw [u2 h1 h2]
    have : l q ≤ l (j + 1) := anti h2
    omega
  · rw [e, u3]; omega
  · intro j hj
    exact u4 (by omega)
  · rw [e, u3]; omega

/-- The diagram with given lengths of rows. -/
def ofRows (u : ℕ → ℕ) (anti : Antitone u) (m : ℕ) : Y where
  cells := (range m ×ˢ range (u 0)).filter fun c => c.2 < u c.1
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h1, h2⟩ h
    simp only [Finset.mem_coe, mem_filter, mem_product, mem_range] at h ⊢
    change c ≤ a at h1
    change d ≤ b at h2
    have := anti h1
    omega

lemma ofRows_len {u : ℕ → ℕ} (anti : Antitone u) {m : ℕ} (zero : ∀ j, m ≤ j → u j = 0) (j : ℕ) :
    (ofRows u anti m).rowLen j = u j := by
  apply Arche.Lessons.TableauxAndPaths.Tableaux.lenEq
  intro k
  rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
  change (j, k) ∈ (range m ×ˢ range (u 0)).filter (fun c => c.2 < u c.1) ↔ _
  simp only [mem_filter, mem_product, mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have := anti (Nat.zero_le j)
    refine ⟨⟨?_, by omega⟩, h⟩
    by_contra g
    rw [zero j (by omega)] at h
    omega

end Arche.Lessons.Symmetric.RimHooks
