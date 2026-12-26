import Arche.Developments.Treatises.Bells2

namespace Arche.Developments.Treatises.Bells3
open Equiv Equiv.Perm Arche.Developments.Treatises.Bells2

/-! ### The composition -/

private abbrev p := Call.plain
private abbrev b := Call.bob
private abbrev s := Call.single

/-- The 360 calls of the peal on the page, in order: `p` plain, `b` bob, `s` single. -/
def peal : List Call :=
  [p, b, b, p, p, p, p, b, b, p, p, p, b, p, p, p, p, b, b, p, b, b, p, p, b, p, p, b, b, p, p,
   p, p, b, b, p, p, b, b, p, p, p, p, b, p, b, p, p, p, p, b, p, p, p, p, b, p, b, p, b, b, p,
   p, p, p, b, b, p, b, p, p, p, b, p, p, b, p, b, b, p, p, p, b, p, b, p, p, b, p, p, p, p, b,
   p, p, p, p, b, p, p, p, b, p, p, b, p, p, p, p, b, b, p, p, p, b, b, p, p, b, b, p, p, p, b,
   p, p, b, p, b, b, p, p, p, b, p, p, p, p, b, p, b, b, p, b, p, b, b, p, p, p, b, p, p, p, b,
   p, p, b, p, b, b, p, p, p, p, b, b, p, b, b, p, b, p, b, p, b, b, p, p, p, p, b, p, p, p, p,
   b, p, b, p, b, b, p, b, p, b, p, p, p, b, p, p, b, b, p, p, b, b, p, p, p, p, b, p, b, p, b,
   p, p, p, p, b, p, b, b, p, p, b, b, p, b, b, p, b, p, p, p, p, b, p, p, p, b, p, p, p, p, b,
   b, p, p, p, p, b, b, p, p, p, p, b, p, b, p, p, p, p, b, p, p, p, p, b, p, p, p, b, p, p, b,
   p, p, p, p, b, p, p, b, p, p, b, p, p, p, p, b, p, p, p, p, b, p, p, p, p, b, p, b, b, p, p,
   p, p, b, p, p, p, p, b, b, p, p, p, b, p, b, b, p, p, b, p, p, p, p, b, b, p, b, p, p, p, p,
   b, p, p, b, p, p, b, b, p, p, b, b, p, p, p, s, b, b, s]

/-- The same calls up to the lead 357, with a bob there in place of the single. -/
def largeCircle : List Call := peal.take 356 ++ [b]

/-- Ten leads that go from rounds to a lead which the large circle leaves out. -/
def way : List Call := [b, p, b, b, p, b, p, p, b, p]

/-! ### The checker

A row is carried as seven numbers and the rows already met as one large number, in which the row with
the number `n` has the binary digit `n`. The theorem `goRow_sound` says what an answer `true` proves. -/

/-- Names for the four changes. -/
inductive Ch | c3 | c1 | c7 | c123

/-- The change with a given name. -/
def Ch.row : Ch → Row
  | .c3 => change3 | .c1 => change1 | .c7 => change7 | .c123 => change123

/-- The names of the changes of a lead. -/
def chs : Call → List Ch
  | .plain => [.c3, .c1, .c7, .c1, .c7, .c1, .c7, .c1, .c7, .c1, .c7, .c1, .c7, .c1]
  | .bob => [.c3, .c1, .c7, .c1, .c7, .c1, .c7, .c1, .c7, .c1, .c7, .c1, .c3, .c1]
  | .single => [.c3, .c1, .c7, .c1, .c7, .c1, .c7, .c1, .c7, .c1, .c7, .c1, .c3, .c123]

theorem chs_row (L : List Call) : (L.flatMap chs).map Ch.row = L.flatMap lead := by
  rw [List.map_flatMap]
  congr 1
  funext c; cases c <;> rfl

/-- A number for a row. The last bell is not needed. -/
def num (x0 x1 x2 x3 x4 x5 : ℕ) : ℕ := x0 + 7 * (x1 + 7 * (x2 + 7 * (x3 + 7 * (x4 + 7 * x5))))

/-- Rings the changes of the list. It answers `false` if a row comes that is marked in `m`, and marks
each row that it leaves. At the end it compares the row with `t` and hands the marks to `next`. -/
def go (t : List ℕ) (next : ℕ → Bool) : List Ch → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], x0, x1, x2, x3, x4, x5, x6, m => decide ([x0, x1, x2, x3, x4, x5, x6] = t) && next m
  | c :: l, x0, x1, x2, x3, x4, x5, x6, m =>
    !(Nat.testBit m (num x0 x1 x2 x3 x4 x5)) &&
    match c with
    | .c3 => go t next l x1 x0 x2 x4 x3 x6 x5 (Nat.lor m (2 ^ num x0 x1 x2 x3 x4 x5))
    | .c1 => go t next l x0 x2 x1 x4 x3 x6 x5 (Nat.lor m (2 ^ num x0 x1 x2 x3 x4 x5))
    | .c7 => go t next l x1 x0 x3 x2 x5 x4 x6 (Nat.lor m (2 ^ num x0 x1 x2 x3 x4 x5))
    | .c123 => go t next l x0 x1 x2 x4 x3 x6 x5 (Nat.lor m (2 ^ num x0 x1 x2 x3 x4 x5))

/-- The bells of a row, from the first place to the last, numbered from 0. -/
def bells (r : Row) : List ℕ := List.ofFn fun i => (r i : ℕ)

/-- The number of a row. -/
def code (r : Row) : ℕ := num (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)

theorem code_injective : Function.Injective code := by
  intro r r' h
  have a0 := (r 0).2; have a1 := (r 1).2; have a2 := (r 2).2; have a3 := (r 3).2
  have a4 := (r 4).2; have a5 := (r 5).2
  have b0 := (r' 0).2; have b1 := (r' 1).2; have b2 := (r' 2).2; have b3 := (r' 3).2
  have b4 := (r' 4).2; have b5 := (r' 5).2
  simp only [code, num] at h
  have h6 : ∀ i, i ≠ 6 → r i = r' i := by
    intro i hi
    have e0 : r 0 = r' 0 := Fin.ext (by omega)
    have e1 : r 1 = r' 1 := Fin.ext (by omega)
    have e2 : r 2 = r' 2 := Fin.ext (by omega)
    have e3 : r 3 = r' 3 := Fin.ext (by omega)
    have e4 : r 4 = r' 4 := Fin.ext (by omega)
    have e5 : r 5 = r' 5 := Fin.ext (by omega)
    fin_cases i
    exacts [e0, e1, e2, e3, e4, e5, absurd rfl hi]
  ext1 i
  by_cases hi : i = 6
  · subst hi
    obtain ⟨j, hj⟩ := r.surjective (r' 6)
    by_cases hj6 : j = 6
    · rw [← hj, hj6]
    · exact absurd (r'.injective ((h6 j hj6).symm.trans hj)) hj6
  · exact h6 i hi

theorem bells_injective : Function.Injective bells := fun _ _ h =>
  Equiv.ext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)

/-- The checker, begun at a row. -/
def goRow (t : List ℕ) (next : ℕ → Bool) (l : List Ch) (r : Row) (m : ℕ) : Bool :=
  go t next l (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) m

theorem goRow_cons (t : List ℕ) (next : ℕ → Bool) (c : Ch) (l : List Ch) (r : Row) (m : ℕ) :
    goRow t next (c :: l) r m
      = (!(Nat.testBit m (code r)) && goRow t next l (r * c.row) (m ||| 2 ^ code r)) := by
  have e3 : change3 0 = 1 ∧ change3 1 = 0 ∧ change3 2 = 2 ∧ change3 3 = 4 ∧ change3 4 = 3 ∧
    change3 5 = 6 ∧ change3 6 = 5 := by decide +kernel
  have e1 : change1 0 = 0 ∧ change1 1 = 2 ∧ change1 2 = 1 ∧ change1 3 = 4 ∧ change1 4 = 3 ∧
    change1 5 = 6 ∧ change1 6 = 5 := by decide +kernel
  have e7 : change7 0 = 1 ∧ change7 1 = 0 ∧ change7 2 = 3 ∧ change7 3 = 2 ∧ change7 4 = 5 ∧
    change7 5 = 4 ∧ change7 6 = 6 := by decide +kernel
  have e123 : change123 0 = 0 ∧ change123 1 = 1 ∧ change123 2 = 2 ∧ change123 3 = 4 ∧
    change123 4 = 3 ∧ change123 5 = 6 ∧ change123 6 = 5 := by decide +kernel
  cases c
  · simp only [goRow, Ch.row, Perm.mul_apply, e3]; rfl
  · simp only [goRow, Ch.row, Perm.mul_apply, e1]; rfl
  · simp only [goRow, Ch.row, Perm.mul_apply, e7]; rfl
  · simp only [goRow, Ch.row, Perm.mul_apply, e123]; rfl

/-- If the checker answers `true`, the rows are pairwise different, none of them was marked before,
the last row is `t`, and `next` answered `true` on marks that contain all these rows. -/
theorem goRow_sound (t : List ℕ) (next : ℕ → Bool) (l : List Ch) (r : Row) (m : ℕ)
    (h : goRow t next l r m = true) :
    (((l.map Ch.row).scanl (· * ·) r).dropLast).Nodup ∧
    (∀ x ∈ ((l.map Ch.row).scanl (· * ·) r).dropLast, m.testBit (code x) = false) ∧
    bells ((l.map Ch.row).foldl (· * ·) r) = t ∧
    ∃ m', next m' = true ∧ (∀ n, m.testBit n = true → m'.testBit n = true) ∧
      ∀ x ∈ ((l.map Ch.row).scanl (· * ·) r).dropLast, m'.testBit (code x) = true := by
  induction l generalizing r m with
  | nil =>
    simp only [goRow, go, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨by simp, by simp, ?_, m, h.2, fun _ h => h, by simp⟩
    rw [← h.1]; rfl
  | cons c l ih =>
    rw [goRow_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2, h3, m', h4, h5, h6⟩ := ih _ _ h.2
    rw [List.map_cons, List.scanl_cons, List.dropLast_cons_of_ne_nil (by simp)]
    have hm : ∀ n, (m ||| 2 ^ code r).testBit n = (m.testBit n || decide (code r = n)) := by
      intro n; rw [Nat.testBit_or, Nat.testBit_two_pow]
    refine ⟨List.nodup_cons.2 ⟨fun hr => ?_, h1⟩, ?_, h3, m', h4, fun n hn => ?_, ?_⟩
    · have := h2 _ hr
      rw [hm] at this; simp at this
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1
      · have := h2 _ hx
        rw [hm, Bool.or_eq_false_iff] at this
        exact this.1
    · exact h5 n (by rw [hm, hn, Bool.true_or])
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h5 _ (by rw [hm]; simp)
      · exact h6 x hx

/-- What the checker shows for the leads `L` begun at the row `r`. -/
theorem goRow_touch (t : List ℕ) (next : ℕ → Bool) (L : List Call) (r : Row) (m : ℕ)
    (h : goRow t next (L.flatMap chs) r m = true) :
    (rung L r).Nodup ∧ (∀ x ∈ rung L r, m.testBit (code x) = false) ∧ bells (finish L r) = t ∧
    ∃ m', next m' = true ∧ ∀ x ∈ rung L r, m'.testBit (code x) = true := by
  obtain ⟨h1, h2, h3, m', h4, -, h6⟩ := goRow_sound t next _ r m h
  rw [chs_row] at h1 h2 h3 h6
  exact ⟨h1, h2, h3, m', h4, h6⟩

theorem length_rung (L : List Call) (g : Row) : (rung L g).length = 14 * L.length := by
  induction L generalizing g with
  | nil => rfl
  | cons c L ih => rw [rung_cons, List.length_append, ih]; simp; ring

/-! ### The peal -/

theorem peal_length : peal.length = 360 := by decide +kernel

/-- "His two singles, it is recorded, stand at the end of the 357th lead and of the 360th", and so do
those of the peal on the page: these two calls are singles, and no other call is one. -/
theorem singles : ∀ i : Fin 360,
    peal[(i : ℕ)]? = some Call.single ↔ (i : ℕ) + 1 = 357 ∨ (i : ℕ) + 1 = 360 := by
  decide +kernel

/-- "All 5040 rows have been rung, each once, and the bells are at home." The peal is begun in rounds.
Its 360 leads have 5040 rows, no two of them are equal, every row of seven bells is there, and the row
at which it arrives is rounds. -/
theorem holt : (rung peal 1).length = 5040 ∧ (rung peal 1).Nodup ∧ (∀ r, r ∈ rung peal 1) ∧
    finish peal 1 = 1 := by
  have h : go [0, 1, 2, 3, 4, 5, 6] (fun _ => true) (peal.flatMap chs) 0 1 2 3 4 5 6 0 = true := by
    decide +kernel
  obtain ⟨h1, -, h3, -⟩ := goRow_touch _ _ peal 1 0 h
  have hl : (rung peal 1).length = 5040 := by rw [length_rung, peal_length]
  refine ⟨hl, h1, fun r => ?_, bells_injective h3⟩
  have : (rung peal 1).toFinset = Finset.univ := by
    rw [← Finset.card_eq_iff_eq_univ, List.toFinset_card_of_nodup h1, hl, Fintype.card_perm]; rfl
  exact List.mem_toFinset.1 (this ▸ Finset.mem_univ r)

/-- "The search reaches that: one circle of 357 leads and one of three bobs. That is 4998 rows, and 42
are missing." Without singles, 357 leads begun in rounds come back to rounds after 4998 rows, and three
bobs begun at another row come back to it after 42 rows. All these rows are different. -/
theorem two_circles : largeCircle.length = 357 ∧ Call.single ∉ largeCircle ∧
    finish largeCircle 1 = 1 ∧ finish [b, b, b] (finish way 1) = finish way 1 ∧
    (rung largeCircle 1 ++ rung [b, b, b] (finish way 1)).Nodup ∧
    (rung largeCircle 1).length = 4998 ∧ (rung [b, b, b] (finish way 1)).length = 42 := by
  have w : ((finish way 1 0 : ℕ) = 0 ∧ (finish way 1 1 : ℕ) = 4 ∧ (finish way 1 2 : ℕ) = 6 ∧
      (finish way 1 3 : ℕ) = 5 ∧ (finish way 1 4 : ℕ) = 2 ∧ (finish way 1 5 : ℕ) = 3 ∧
      (finish way 1 6 : ℕ) = 1) := by decide +kernel
  have hl : largeCircle.length = 357 := by decide +kernel
  have h : go [0, 1, 2, 3, 4, 5, 6] (fun m => go [0, 4, 6, 5, 2, 3, 1] (fun _ => true)
      ([b, b, b].flatMap chs) 0 4 6 5 2 3 1 m) (largeCircle.flatMap chs) 0 1 2 3 4 5 6 0 = true := by
    decide +kernel
  obtain ⟨h1, -, h3, m', h4, h5⟩ := goRow_touch _ _ largeCircle 1 0 h
  have h4' : goRow [0, 4, 6, 5, 2, 3, 1] (fun _ => true) ([b, b, b].flatMap chs) (finish way 1) m' = true := by
    rw [goRow, w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2]; exact h4
  obtain ⟨k1, k2, k3, -⟩ := goRow_touch _ _ _ _ _ h4'
  refine ⟨hl, by decide +kernel, bells_injective h3, bells_injective (k3.trans ?_), ?_, ?_, ?_⟩
  · decide +kernel
  · refine List.nodup_append'.2 ⟨h1, k1, fun x hx hx' => ?_⟩
    have := h5 x hx
    rw [k2 x hx'] at this
    exact Bool.noConfusion this
  · rw [length_rung, hl]
  · rw [length_rung]; rfl

/-! ### How many singles -/

/-- "At a single ... it leads from an even row ... to an odd one", and a plain lead or a bob keeps the
parity: so the parity of the last row counts the singles. -/
theorem sign_finish (L : List Call) (g : Row) :
    sign (finish L g) = sign g * (-1) ^ L.count Call.single := by
  rw [finish_eq, map_mul]
  congr 1
  have h : ∀ c : Call, sign (leadEnd c) = if c = .single then -1 else 1 := by decide +kernel
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, h, List.count_cons]
    cases c <;> simp [pow_succ]

/-- "With only one the last row would be odd, so the bells would not be at home." -/
theorem one_single (L : List Call) (h : L.count Call.single = 1) :
    sign (finish L 1) = -1 ∧ finish L 1 ≠ 1 := by
  have e : sign (finish L 1) = -1 := by rw [sign_finish, h]; simp
  refine ⟨e, fun hh => ?_⟩
  rw [hh] at e
  exact absurd e (by decide)

/-- "He could not know that two singles were necessary." Leads of the three kinds that ring every row
once and come home have at least two singles among them. -/
theorem two_singles_needed (L : List Call) (hf : finish L 1 = 1)
    (hr : ∀ r, (rung L 1).count r = 1) : 2 ≤ L.count Call.single := by
  by_contra hn
  have : L.count Call.single = 0 ∨ L.count Call.single = 1 := by omega
  rcases this with h | h
  · exact thompson 1 ⟨L, List.count_eq_zero.1 h, hf, hr⟩
  · exact (one_single L h).2 hf

/-! ### Leads run backwards -/

/-- A bob lead run backwards is a bob lead: it is the one that begins at the last row of the first. -/
theorem bob_backwards (g : Row) (k : ℕ) (hk : k < 14) :
    leadRow .bob (leadRow .bob g 13) k = leadRow .bob g (13 - k) := by
  have h : ∀ k : Fin 14, ((lead .bob).take 13).prod * ((lead .bob).take k).prod
      = ((lead .bob).take (13 - k)).prod := by decide +kernel
  simp only [leadRow, mul_assoc]
  exact congrArg (g * ·) (h ⟨k, hk⟩)

/-- A plain lead is never a lead of any kind run backwards. -/
theorem plain_not_backwards (c : Call) (g g' : Row) :
    ¬ ∀ k < 14, leadRow .plain g' k = leadRow c g (13 - k) := by
  intro h
  have key : ∀ c : Call, ¬ ∀ k : Fin 14, ((lead .plain).take k).prod
      = (((lead c).take 13).prod)⁻¹ * ((lead c).take (13 - k)).prod := by decide +kernel
  refine key c fun k => ?_
  have h0 := h 0 (by norm_num)
  have hk := h k k.2
  simp only [leadRow, List.take_zero, List.prod_nil, mul_one] at h0 hk
  rw [h0, mul_assoc] at hk
  exact eq_inv_mul_of_mul_eq (mul_left_cancel hk)

end Arche.Developments.Treatises.Bells3
