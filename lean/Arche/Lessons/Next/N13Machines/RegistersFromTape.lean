import Arche.Lessons.Next.N13Machines.Tape

/-! A tape in three registers: two numbers in base `b` that touch at the head. -/
namespace Arche.Lessons.Next.N13Machines.RegistersFromTape
open Shared Tape Function
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line Machine)

/-! ### Step 2: a tape as two numbers -/

/-- The symbols are read as digits `0, …, b - 1` with `b ≥ 2`, and the blank is `0`. -/
structure Digits (M : TapeMachine) where
  b : ℕ
  two_le : 2 ≤ b
  dig : M.A → ℕ
  lt : ∀ a, dig a < b
  blank : dig M.blank = 0
  inj : Injective dig

/-- Every finite set of symbols can be read in this way. -/
lemma digits_exist (M : TapeMachine) : Nonempty (Digits M) := by
  classical
  have := M.finA
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M.A
  refine ⟨⟨n + 2, by omega, fun a => if a = M.blank then 0 else (e a).val + 1, fun a => ?_,
    by simp, fun x y h => ?_⟩⟩
  · split_ifs <;> omega
  · dsimp only at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact e.injective (Fin.ext (by omega))

/-- The number with the digits `f 0, f 1, …` in base `b`, the last digit first. -/
noncomputable def num (b : ℕ) (f : ℕ → ℕ) : ℕ := ∑ᶠ i, f i * b ^ i

lemma num_succ (b : ℕ) {f : ℕ → ℕ} (hf : (support f).Finite) :
    num b f = f 0 + b * num b (fun i => f (i + 1)) := by
  obtain ⟨N, hN⟩ := hf.bddAbove
  have h1 : num b f = ∑ i ∈ Finset.range (N + 1 + 1), f i * b ^ i := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    have : i ≤ N := hN (left_ne_zero_of_mul hi)
    simp; omega
  have h2 : num b (fun i => f (i + 1)) = ∑ i ∈ Finset.range (N + 1), f (i + 1) * b ^ i := by
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    have : i + 1 ≤ N := hN (left_ne_zero_of_mul hi)
    simp; omega
  rw [h1, h2, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma fin_shift {f : ℕ → ℕ} (hf : (support f).Finite) : (support fun i => f (i + 1)).Finite :=
  hf.preimage (f := fun i : ℕ => i + 1) (fun _ _ _ _ h => by simpa using h)

/-- The digits are determined by the number. -/
lemma num_inj {b : ℕ} : ∀ (n : ℕ) {f g : ℕ → ℕ}, (support f).Finite → (support g).Finite →
    (∀ i, f i < b) → (∀ i, g i < b) → num b f = num b g → f n = g n := by
  have key : ∀ {f g : ℕ → ℕ}, (support f).Finite → (support g).Finite →
      (∀ i, f i < b) → (∀ i, g i < b) → num b f = num b g →
      f 0 = g 0 ∧ num b (fun i => f (i + 1)) = num b (fun i => g (i + 1)) := by
    intro f g hf hg lf lg h
    rw [num_succ b hf, num_succ b hg] at h
    have m := congrArg (· % b) h
    have d := congrArg (· / b) h
    have hb : 0 < b := (Nat.zero_le _).trans_lt (lf 0)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lf 0), Nat.mod_eq_of_lt (lg 0)] at m
    simp only [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (lf 0), Nat.div_eq_of_lt (lg 0),
      zero_add] at d
    exact ⟨m, d⟩
  intro n
  induction n with
  | zero => intro f g hf hg lf lg h; exact (key hf hg lf lg h).1
  | succ n ih =>
    intro f g hf hg lf lg h
    exact ih (fin_shift hf) (fin_shift hg) (fun i => lf _) (fun i => lg _) (key hf hg lf lg h).2

section
variable {M : TapeMachine} (D : Digits M)

/-- The digits in the cells on the side `d` of the head, beginning next to the head. -/
def row (c : Cfg M) (d : Bool) (i : ℕ) : ℕ := D.dig (c.tape (c.head + dir d * (i + 1)))

/-- The number on the side `d` of the head. -/
noncomputable def half (c : Cfg M) (d : Bool) : ℕ := num D.b (row D c d)

lemma row_fin (c : Cfg M) (d : Bool) : (support (row D c d)).Finite := by
  have inj : Injective fun i : ℕ => c.head + dir d * ((i : ℤ) + 1) := by
    intro i j h; cases d <;> simp at h <;> omega
  refine (c.fin.preimage inj.injOn).subset fun i hi h => hi ?_
  simp only [row]
  rw [h, D.blank]

/-- Step 2. The state, the symbol under the head and the two numbers determine the
configuration up to the numbering of the cells. -/
theorem determined (c c' : Cfg M) (hs : c.sym = c'.sym)
    (hh : ∀ d, half D c d = half D c' d) (n : ℤ) :
    c.tape (c.head + n) = c'.tape (c'.head + n) := by
  have key : ∀ d (i : ℕ), c.tape (c.head + dir d * (i + 1)) = c'.tape (c'.head + dir d * (i + 1)) :=
    fun d i => D.inj (num_inj i (row_fin D c d) (row_fin D c' d) (fun _ => D.lt _)
      (fun _ => D.lt _) (hh d))
  obtain h | rfl | h := lt_trichotomy n 0
  · have := key false (-n - 1).toNat
    rwa [show dir false * (((-n - 1).toNat : ℤ) + 1) = n by simp; omega] at this
  · simpa [Cfg.sym] using hs
  · have := key true (n - 1).toNat
    rwa [show dir true * (((n - 1).toNat : ℤ) + 1) = n by simp; omega] at this

/-- Step 2. Two configurations that differ only by a shift go on in the same way. -/
theorem shift (c c' : Cfg M) (hq : c.state = c'.state)
    (h : ∀ n, c.tape (c.head + n) = c'.tape (c'.head + n)) :
    (step M c = none ∧ step M c' = none) ∨ ∃ e e', step M c = some e ∧ step M c' = some e' ∧
      e.state = e'.state ∧ ∀ n, e.tape (e.head + n) = e'.tape (e'.head + n) := by
  have hs : c.sym = c'.sym := by simpa [Cfg.sym] using h 0
  unfold step
  rw [← hq, ← hs]
  cases M.table c.state c.sym with
  | none => exact .inl ⟨rfl, rfl⟩
  | some t =>
    refine .inr ⟨_, _, rfl, rfl, rfl, fun n => ?_⟩
    have := h (dir t.2.1 + n)
    simp only [update_apply, add_assoc, add_eq_left]
    split_ifs
    · rfl
    · exact this

/-- The side from which the head comes: a digit is appended. -/
lemma half_push {c e : Cfg M} {a : M.A} {d : Bool} (hT : e.tape = update c.tape c.head a)
    (hp : e.head = c.head + dir d) : half D e (!d) = D.b * half D c (!d) + D.dig a := by
  rw [half, num_succ _ (row_fin D e _), add_comm]
  congr 1
  · congr 2
    funext i
    simp only [row, hT, hp, dir_not]
    rw [update_of_ne (by cases d <;> simp <;> omega)]
    congr 2; push_cast; ring
  · simp only [row, hT, hp, dir_not]
    rw [show c.head + dir d + -dir d * (((0 : ℕ) : ℤ) + 1) = c.head by push_cast; ring, update_self]

/-- The side to which the head goes: the last digit comes under the head. -/
lemma half_pop {c e : Cfg M} {a : M.A} {d : Bool} (hT : e.tape = update c.tape c.head a)
    (hp : e.head = c.head + dir d) : half D c d = D.dig e.sym + D.b * half D e d := by
  have ne : ∀ i : ℕ, c.head + dir d + dir d * i ≠ c.head := by
    intro i; cases d <;> simp <;> omega
  rw [half, num_succ _ (row_fin D c _)]
  congr 1
  · simp only [row, Cfg.sym, hT, hp]
    rw [update_of_ne (by simpa using ne 0)]
    congr 2; push_cast; ring
  · congr 2
    funext i
    simp only [row, hT, hp]
    rw [update_of_ne (by simpa using ne (i + 1))]
    congr 2; push_cast; ring
end

/-! ### Programs whose lines have names -/

inductive Op (L : Type)
  | inc (j : ℕ) (a : L)
  | dec (j : ℕ) (a b : L)

/-- The step of a program with named lines. `none` is a line that says stop. -/
def named {L : Type} (P : L → Option (Op L)) : Sys (L × (ℕ → ℕ)) := fun c =>
  match P c.1 with
  | none => none
  | some (.inc j a) => some (a, update c.2 j (c.2 j + 1))
  | some (.dec j a b) => if c.2 j = 0 then some (b, c.2) else some (a, update c.2 j (c.2 j - 1))

/-- The entry uses only the registers below `k`, and in `R_j - 1 → a ∣ b` the lines `a` and `b`
are different, and `a` does not say stop. -/
def Good {L : Type} (P : L → Option (Op L)) (k : ℕ) : Option (Op L) → Prop
  | none => True
  | some (.inc j _) => j < k
  | some (.dec j a b) => j < k ∧ a ≠ b ∧ (P a).isSome

/-- Finitely many names can be replaced by numbers. All lines that say stop become the last one. -/
lemma numbered {L : Type} [Finite L] (P : L → Option (Op L)) (k : ℕ)
    (wf : ∀ l, Good P k (P l)) :
    ∃ (prog : Prog) (nr : L → ℕ), Machine k prog ∧
      ∀ c, reg prog (nr c.1, c.2) = (named P c).map fun c => (nr c.1, c.2) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {l // (P l).isSome}
  let nr : L → ℕ := fun l => if h : (P l).isSome then e ⟨l, h⟩ else n
  let tr : Op L → Line := fun o => match o with
    | .inc j a => .inc j (nr a)
    | .dec j a b => .dec j (nr a) (nr b)
  let prog : Prog := List.ofFn fun i => tr ((P (e.symm i)).get (e.symm i).2)
  have len : prog.length = n := by simp [prog]
  have le : ∀ l, nr l ≤ n := by
    intro l; simp only [nr]; split_ifs
    · exact (Fin.is_lt _).le
    · exact le_rfl
  have ne : ∀ a b, a ≠ b → (P a).isSome → nr a ≠ nr b := by
    intro a b hab ha h
    simp only [nr, dite_eq_left ha] at h
    split_ifs at h with hb
    · exact hab (congrArg Subtype.val (e.injective (Fin.ext h)))
    · have := (e ⟨a, ha⟩).is_lt; omega
  have get : ∀ l, prog[nr l]? = (P l).map tr := by
    intro l
    by_cases h : (P l).isSome
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
      have : nr l = e ⟨l, h⟩ := dite_eq_left h
      rw [this, List.getElem?_ofFn, dite_eq_left (Fin.is_lt _)]
      simp [ho]
    · have : nr l = n := dite_eq_right h
      rw [this, List.getElem?_eq_none (by omega)]
      simp [Option.not_isSome_iff_eq_none.mp h]
  refine ⟨prog, nr, ?_, ?_⟩
  · intro i hi
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp hi
    rw [len]
    have w := wf (e.symm m)
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (e.symm m).2
    simp only [ho, Option.get_some, Good] at w ⊢
    cases o with
    | inc j a => exact ⟨w, le a⟩
    | dec j a b => exact ⟨w.1, le a, le b, ne a b w.2.1 w.2.2⟩
  · rintro ⟨l, s⟩
    simp only [reg, named, get]
    rcases P l with _ | ⟨j, a⟩ | ⟨j, a, b⟩
    · rfl
    · rfl
    · simp only [Option.map_some, tr]
      split_ifs <;> rfl

lemma map_steps {C C' : Type*} {s : Sys C} {s' : Sys C'} {f : C → C'}
    (h : ∀ c, s' (f c) = (s c).map f) {t : ℕ} {c d : C} (k : Steps s t c d) :
    Steps s' t (f c) (f d) := by
  induction k with
  | zero => exact .zero _
  | succ _ e ih => exact ih.succ (by rw [h, e]; rfl)

/-! ### Step 3: multiply and divide by the base -/

/-- The register to which a digit is appended if the head moves to the side `d`. The left number
is in the register `0`, the right one in the register `1`. -/
def px (d : Bool) : ℕ := if d then 0 else 1
/-- The register from which the last digit is taken. -/
def py (d : Bool) : ℕ := if d then 1 else 0

/-- The contents `u` in `px d`, `v` in `py d`, `z` in the additional register `2`. -/
def st (d : Bool) (u v z : ℕ) (j : ℕ) : ℕ :=
  if j = 2 then z else if j = px d then u else if j = py d then v else 0

section
variable (d : Bool) (u v z n : ℕ)
@[simp] lemma st_x : st d u v z (px d) = u := by cases d <;> simp [st, px]
@[simp] lemma st_y : st d u v z (py d) = v := by cases d <;> simp [st, px, py]
@[simp] lemma st_z : st d u v z 2 = z := by simp [st]
@[simp] lemma up_x : update (st d u v z) (px d) n = st d n v z := by
  funext j; cases d <;> simp only [st, px, py, update_apply] <;> split_ifs <;> simp_all
@[simp] lemma up_y : update (st d u v z) (py d) n = st d u n z := by
  funext j; cases d <;> simp only [st, px, py, update_apply] <;> split_ifs <;> simp_all
@[simp] lemma up_z : update (st d u v z) 2 n = st d u v n := by
  funext j; cases d <;> simp only [st, px, py, update_apply] <;> split_ifs <;> simp_all
end

/-- The lines of the piece for one pair `(q, a)`. -/
inductive Sub (b : ℕ)
  /-- while `u > 0`: subtract `1` from `u` … -/
  | start
  /-- … and add `b` units to the additional register; `i` of them are done. -/
  | mul (i : Fin b)
  /-- move the result back -/
  | back | back'
  /-- add `1` for each unit of the new digit; `i` of them are done -/
  | app (i : Fin b)
  /-- subtract `b` units from `v`; `i` of them are done -/
  | div (i : Fin b)
  /-- a round is complete -/
  | full
  /-- the remainder is `i`; move the count back -/
  | cnt (i : Fin b) | cnt' (i : Fin b)
  deriving DecidableEq, Fintype

section
variable {M : TapeMachine} (D : Digits M)

/-- The names of the lines. -/
abbrev Lab := M.Q × M.A × Sub D.b

/-- The first line of the division. -/
def div0 : Sub D.b := .div ⟨0, by have := D.two_le; omega⟩

/-- The line after `n` units of the digit `c` have been added. -/
def app (c n : ℕ) : Sub D.b := if h : n < D.b ∧ n < c then .app ⟨n, h.1⟩ else div0 D

/-- The symbol with a given digit. -/
noncomputable def symb (i : ℕ) : M.A := @invFun _ _ ⟨M.blank⟩ D.dig i

lemma symb_dig (a : M.A) : symb D (D.dig a) = a := @leftInverse_invFun _ _ ⟨M.blank⟩ _ D.inj a

/-- The program. If the entry for `(q, a)` is empty, all lines of the piece say stop. -/
noncomputable def P : Lab D → Option (Op (Lab D)) := fun (q, a, k) =>
  match M.table q a with
  | none => none
  | some (a', d, q') => some (match k with
    | .start => .dec (px d) (q, a, .mul ⟨0, by have := D.two_le; omega⟩) (q, a, .back)
    | .mul i => .inc 2 (q, a, if h : i.val + 1 < D.b then .mul ⟨i + 1, h⟩ else .start)
    | .back => .dec 2 (q, a, .back') (q, a, app D (D.dig a') 0)
    | .back' => .inc (px d) (q, a, .back)
    | .app i => .inc (px d) (q, a, app D (D.dig a') (i + 1))
    | .div i => .dec (py d) (q, a, if h : i.val + 1 < D.b then .div ⟨i + 1, h⟩ else .full)
        (q, a, .cnt i)
    | .full => .inc 2 (q, a, div0 D)
    | .cnt i => .dec 2 (q, a, .cnt' i) (q', symb D i, .start)
    | .cnt' i => .inc (py d) (q, a, .cnt i))

lemma wf (l : Lab D) : Good (P D) 3 (P D l) := by
  obtain ⟨q, a, k⟩ := l
  rcases ht : M.table q a with _ | ⟨a', d, q'⟩
  · simp [P, ht, Good]
  have hx : px d < 3 := by cases d <;> simp [px]
  have hy : py d < 3 := by cases d <;> simp [py]
  cases k <;> simp only [P, ht, Good] <;> try first | exact hx | exact hy | omega
  · exact ⟨hx, by simp, rfl⟩
  · refine ⟨by omega, ?_, rfl⟩
    simp only [app, div0]; split_ifs <;> simp
  · refine ⟨hy, ?_, rfl⟩
    split_ifs <;> simp
  · exact ⟨by omega, by simp, rfl⟩

variable {D} {q : M.Q} {a a' : M.A} {d : Bool} {q' : M.Q} (ht : M.table q a = some (a', d, q'))
include ht

/-- Add `b` units to the additional register. -/
lemma mul_round (u v : ℕ) : ∀ (m i : ℕ) (hi : i < D.b) (z : ℕ), i + (m + 1) = D.b →
    Star (named (P D)) ((q, a, .mul ⟨i, hi⟩), st d u v z) ((q, a, .start), st d u v (z + (m + 1))) := by
  intro m
  induction m with
  | zero =>
    intro i hi z h
    exact .head (by simp [named, P, ht, show ¬ i + 1 < D.b by omega]) (.refl _)
  | succ m ih =>
    intro i hi z h
    have := ih (i + 1) (by omega) (z + 1) (by omega)
    rw [show z + 1 + (m + 1) = z + (m + 1 + 1) by ring] at this
    exact .head (by simp [named, P, ht, show i + 1 < D.b by omega]) this

/-- Move `u` to the additional register, `b` units for each. -/
lemma mul_all (v : ℕ) : ∀ u z : ℕ,
    Plus (named (P D)) ((q, a, .start), st d u v z) ((q, a, .back), st d 0 v (z + D.b * u)) := by
  intro u
  have hb := D.two_le
  induction u with
  | zero => intro z; exact .head (by simp [named, P, ht]) (.refl _)
  | succ u ih =>
    intro z
    refine .head (d := ((q, a, .mul ⟨0, by omega⟩), st d u v z)) (by simp [named, P, ht]) ?_
    have r := mul_round (D := D) ht u v (D.b - 1) 0 (by omega) z (by omega)
    rw [show D.b - 1 + 1 = D.b by omega] at r
    obtain ⟨t, -, k⟩ := ih (z + D.b)
    rw [show z + D.b + D.b * u = z + D.b * (u + 1) by ring] at k
    exact r.trans ⟨t, k⟩

/-- Move the result back. -/
lemma back_all (v : ℕ) : ∀ z u : ℕ, Star (named (P D)) ((q, a, .back), st d u v z)
    ((q, a, app D (D.dig a') 0), st d (u + z) v 0) := by
  intro z
  induction z with
  | zero => intro u; exact .head (by simp [named, P, ht]) (.refl _)
  | succ z ih =>
    intro u
    have := ih (u + 1)
    rw [show u + 1 + z = u + (z + 1) by ring] at this
    exact .head (d := ((q, a, .back'), st d u v z)) (by simp [named, P, ht])
      (.head (by simp [named, P, ht]) this)

/-- Add the digit. -/
lemma app_all (v : ℕ) : ∀ m n u : ℕ, n + m = D.dig a' →
    Star (named (P D)) ((q, a, app D (D.dig a') n), st d u v 0) ((q, a, div0 D), st d (u + m) v 0) := by
  intro m
  induction m with
  | zero =>
    intro n u h
    rw [app, dite_eq_right (by omega)]; exact .refl _
  | succ m ih =>
    intro n u h
    have hb := D.lt a'
    have := ih (n + 1) (u + 1) (by omega)
    rw [show u + 1 + m = u + (m + 1) by ring] at this
    rw [app, dite_eq_left (by omega)]
    exact .head (by simp [named, P, ht]) this

/-- A round that is complete. -/
lemma div_round (u v z : ℕ) : ∀ (m i : ℕ) (hi : i < D.b), i + (m + 1) = D.b →
    Star (named (P D)) ((q, a, .div ⟨i, hi⟩), st d u (v + (m + 1)) z)
      ((q, a, div0 D), st d u v (z + 1)) := by
  intro m
  induction m with
  | zero =>
    intro i hi h
    exact .head (d := ((q, a, .full), st d u v z))
      (by simp [named, P, ht, show ¬ i + 1 < D.b by omega])
      (.head (by simp [named, P, ht]) (.refl _))
  | succ m ih =>
    intro i hi h
    exact .head (by simp [named, P, ht, show i + 1 < D.b by omega, ← add_assoc])
      (ih (i + 1) (by omega) (by omega))

/-- The last round, in which the content is used up after `r` units. -/
lemma div_rest (u z : ℕ) : ∀ (r i : ℕ) (hi : i < D.b) (h : i + r < D.b),
    Star (named (P D)) ((q, a, .div ⟨i, hi⟩), st d u r z) ((q, a, .cnt ⟨i + r, h⟩), st d u 0 z) := by
  intro r
  induction r with
  | zero => intro i hi h; exact .head (by simp [named, P, ht]) (.refl _)
  | succ r ih =>
    intro i hi h
    have := ih (i + 1) (by omega) (by omega)
    simp only [show i + 1 + r = i + (r + 1) by ring] at this
    exact .head (by simp [named, P, ht, show i + 1 < D.b by omega]) this

lemma div_all (u : ℕ) (r : ℕ) (hr : r < D.b) : ∀ n z : ℕ,
    Star (named (P D)) ((q, a, div0 D), st d u (r + D.b * n) z)
      ((q, a, .cnt ⟨r, hr⟩), st d u 0 (z + n)) := by
  intro n
  have hb := D.two_le
  induction n with
  | zero =>
    intro z
    have := div_rest (D := D) ht u z r 0 (by omega) (by omega)
    simpa only [zero_add, mul_zero, add_zero, div0] using this
  | succ n ih =>
    intro z
    have r1 := div_round (D := D) ht u (r + D.b * n) z (D.b - 1) 0 (by omega) (by omega)
    rw [show r + D.b * n + (D.b - 1 + 1) = r + D.b * (n + 1) by
      rw [show D.b - 1 + 1 = D.b by omega]; ring] at r1
    have r2 := ih (z + 1)
    rw [show z + 1 + n = z + (n + 1) by ring] at r2
    exact r1.trans r2

/-- Move the count back, and go on with the next piece. -/
lemma cnt_all (u : ℕ) (i : Fin D.b) : ∀ z v : ℕ, Star (named (P D)) ((q, a, .cnt i), st d u v z)
    ((q', symb D i, .start), st d u (v + z) 0) := by
  intro z
  induction z with
  | zero => intro v; exact .head (by simp [named, P, ht]) (.refl _)
  | succ z ih =>
    intro v
    have := ih (v + 1)
    rw [show v + 1 + z = v + (z + 1) by ring] at this
    exact .head (d := ((q, a, .cnt' i), st d u v z)) (by simp [named, P, ht])
      (.head (by simp [named, P, ht]) this)

/-- Step 3 for the whole piece: `u` becomes `b u + a'`, and `v = r + b n` becomes the quotient `n`.
The remainder `r` is known by the line that is reached. -/
lemma piece (u n r : ℕ) (hr : r < D.b) :
    Plus (named (P D)) ((q, a, .start), st d u (r + D.b * n) 0)
      ((q', symb D r, .start), st d (D.b * u + D.dig a') n 0) := by
  obtain ⟨t, h, k⟩ := mul_all (D := D) ht (r + D.b * n) u 0
  have k2 := back_all (D := D) ht (r + D.b * n) (0 + D.b * u) 0
  have k3 := app_all (D := D) ht (r + D.b * n) (D.dig a') 0 (0 + (0 + D.b * u)) (by omega)
  have k4 := div_all (D := D) ht (0 + (0 + D.b * u) + D.dig a') r hr n 0
  have k5 := cnt_all (D := D) ht (0 + (0 + D.b * u) + D.dig a') ⟨r, hr⟩ (0 + n) 0
  obtain ⟨t', k'⟩ := ((k2.trans k3).trans k4).trans k5
  simp only [zero_add] at k k'
  exact ⟨t + t', by omega, k.trans k'⟩
end

/-! ### Step 4: one step of the tape -/

/-- The contents of the registers: the number on the left, the number on the right, and `0`. -/
noncomputable def contents {M : TapeMachine} (D : Digits M) (c : Cfg M) (j : ℕ) : ℕ :=
  if j = 0 then half D c false else if j = 1 then half D c true else 0

lemma contents_eq {M : TapeMachine} (D : Digits M) (c : Cfg M) (d : Bool) :
    contents D c = st d (half D c !d) (half D c d) 0 := by
  funext j
  cases d <;> simp only [contents, st, px, py] <;> split_ifs <;> simp_all

/-- logic.machines.tape-and-registers.proof, Step 4, part (b). A machine with one tape is
simulated by a register machine with three registers. The configuration goes to the first line of
the piece for the state and the symbol under the head, and to the contents `u`, `v`, `0`. -/
theorem simulates (M : TapeMachine) (D : Digits M) :
    ∃ (prog : Prog) (line : M.Q → M.A → ℕ), Machine 3 prog ∧
      Simulates (step M) (reg prog) fun c => (line c.state c.sym, contents D c) := by
  have := M.finA
  have := M.finQ
  obtain ⟨prog, nr, hm, hn⟩ := numbered (P D) 3 (wf D)
  refine ⟨prog, fun q a => nr (q, a, .start), hm, fun c e h => ?_, fun c h => ?_⟩
  · rcases ht : M.table c.state c.sym with _ | ⟨a', d, q'⟩
    · simp [step, ht] at h
    simp only [step, ht, Option.map_some, Option.some.injEq] at h
    have hq : e.state = q' := by rw [← h]
    have hT : e.tape = update c.tape c.head a' := by rw [← h]
    have hp : e.head = c.head + dir d := by rw [← h]
    obtain ⟨t, h1, k⟩ := piece (D := D) ht (half D c !d) (half D e d) (D.dig e.sym) (D.lt _)
    rw [← half_pop D hT hp, ← half_push D hT hp, symb_dig, ← contents_eq, ← contents_eq,
      ← hq] at k
    exact ⟨t, h1, map_steps (f := fun c => (nr c.1, c.2)) hn k⟩
  · have ht : M.table c.state c.sym = none := by simpa [step] using h
    refine Halts.final ?_
    have := hn ((c.state, c.sym, .start), contents D c)
    simpa [named, P, ht] using this

end Arche.Lessons.Next.N13Machines.RegistersFromTape
