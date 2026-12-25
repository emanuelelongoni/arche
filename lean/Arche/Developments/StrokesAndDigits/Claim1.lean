import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Common

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.logic.objects.univalence.strokes-and-digits`, stated in the
opening and in the section "By hand". The rows of strokes are the lists over a type with one element,
and the binary numbers are rows of digits that are added by a function that goes from column to column
with a carry.
-/

namespace Arche.Developments.StrokesAndDigits.Claim1

universe u v

/-! ### Carrying an operation along a dictionary -/

section Carry
variable {A : Type u} {B : Type v} {f : A → B} {g h : B → A}

/-- `g b = g (f (h b)) = h b` -/
theorem same (gf : ∀ a, g (f a) = a) (fh : ∀ b, f (h b) = b) : g = h :=
  funext fun b => by rw [← gf (h b), fh]

/-- `m'` is the operation `m`, carried along `f`. -/
def Carried (f : A → B) (m : A → A → A) (m' : B → B → B) : Prop :=
  ∀ a a', m' (f a) (f a') = f (m a a')

/-- There is exactly one such operation: translate, use `m`, translate back. -/
theorem carried_iff (gf : ∀ a, g (f a) = a) (fh : ∀ b, f (h b) = b) (m : A → A → A)
    (m' : B → B → B) : Carried f m m' ↔ m' = fun b b' => f (m (g b) (g b')) := by
  constructor
  · intro c
    funext b b'
    rw [same gf fh, ← c, fh, fh]
  · rintro rfl a a'
    simp only [gf]

variable {m : A → A → A} {m' : B → B → B}

/-- The calculation of the page -/
theorem carry_assoc (fh : ∀ b, f (h b) = b) (c : Carried f m m')
    (hm : ∀ a a' a'', m (m a a') a'' = m a (m a' a'')) (b b' b'' : B) :
    m' (m' b b') b'' = m' b (m' b' b'') := by
  rw [← fh b, ← fh b', ← fh b'', c, c, hm, ← c, ← c]

theorem carry_comm (fh : ∀ b, f (h b) = b) (c : Carried f m m')
    (hm : ∀ a a', m a a' = m a' a) (b b' : B) : m' b b' = m' b' b := by
  rw [← fh b, ← fh b', c, hm, ← c]

end Carry

/-! ### Rows of digits

A row is a list of digits (`true` for `1`) that begins with the units, as one goes when one adds in
columns: `1000` is `[0, 0, 0, 1]`. The number zero is the empty row. -/

/-- Adding in columns. The first argument is what has been carried from the column before. A digit of
the sum is `1` if one or three of the digits above it are `1`, and `1` is carried if at least two
are. -/
def columns : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, a :: l, [] => (a ^^ c) :: columns (a && c) l []
  | c, [], b :: l' => (b ^^ c) :: columns (b && c) [] l'
  | c, a :: l, b :: l' => (a ^^ b ^^ c) :: columns (a && b || a && c || b && c) l l'

/-- There is no needless `0`: the highest digit is not `0`. -/
def Clean : List Bool → Prop
  | [] => True
  | a :: l => Clean l ∧ (l = [] → a = true)

/-- The number that a row of digits stands for -/
def value : List Bool → ℕ
  | [] => 0
  | a :: l => a.toNat + 2 * value l

theorem value_columns (c : Bool) (l l' : List Bool) :
    value (columns c l l') = c.toNat + value l + value l' := by
  fun_induction columns c l l' with
  | case1 => rfl
  | case2 => rfl
  | case3 c a l ih => simp only [value, ih]; cases a <;> cases c <;> grind
  | case4 c b l' ih => simp only [value, ih]; cases b <;> cases c <;> grind
  | case5 c a l b l' ih =>
    simp only [value, ih]; cases a <;> cases b <;> cases c <;> simp <;> omega

/-- The sum is empty only if nothing was added. -/
theorem columns_nil {c : Bool} {l l' : List Bool} (h : columns c l l' = []) :
    c = false ∧ l = [] ∧ l' = [] := by
  cases c <;> cases l <;> cases l' <;> simp_all [columns]

theorem clean_columns (c : Bool) (l l' : List Bool) (hl : Clean l) (hl' : Clean l') :
    Clean (columns c l l') := by
  fun_induction columns c l l' with
  | case1 => trivial
  | case2 => exact ⟨trivial, fun _ => rfl⟩
  | case3 c a l ih =>
    refine ⟨ih hl.1 trivial, fun h => ?_⟩
    obtain ⟨h1, h2, _⟩ := columns_nil h
    have := hl.2 h2
    subst this
    simp_all
  | case4 c b l' ih =>
    refine ⟨ih trivial hl'.1, fun h => ?_⟩
    obtain ⟨h1, _, h2⟩ := columns_nil h
    have := hl'.2 h2
    subst this
    simp_all
  | case5 c a l b l' ih =>
    refine ⟨ih hl.1 hl'.1, fun h => ?_⟩
    obtain ⟨h1, h2, h3⟩ := columns_nil h
    have := hl.2 h2
    have := hl'.2 h3
    simp_all

theorem value_pos {l : List Bool} (h : Clean l) (hl : l ≠ []) : 0 < value l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases e : l = []
    · rw [h.2 e]; simp only [value, Bool.toNat_true]; omega
    · have := ih h.1 e
      simp only [value]; omega

/-- Two rows without a needless `0` that stand for the same number are the same. -/
theorem value_inj {l l' : List Bool} (hl : Clean l) (hl' : Clean l') (h : value l = value l') :
    l = l' := by
  induction l generalizing l' with
  | nil =>
    by_contra e
    have := value_pos hl' (Ne.symm e)
    simp only [value] at h; omega
  | cons a l ih =>
    cases l' with
    | nil => have := value_pos hl (by simp); simp only [value] at h this; omega
    | cons b l' =>
      simp only [value] at h
      have hab : a = b := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      subst hab
      rw [ih hl.1 hl'.1 (by omega)]

/-- The friend's numbers: rows of digits without a needless `0` -/
abbrev Digits : Type := {l : List Bool // Clean l}

/-- The friend's addition, in columns -/
def add (b b' : Digits) : Digits := ⟨columns false b.1 b'.1, clean_columns _ _ _ b.2 b'.2⟩

/-- A number as it is written on the page, with the highest digit first -/
def row (l : List Bool) (h : Clean l.reverse) : Digits := ⟨l.reverse, h⟩

/-! ### Strokes -/

/-- The rows of strokes -/
abbrev Strokes : Type := List Unit

/-- From strokes to digits: begin with the empty row and add `1` for each stroke. -/
def toDigits : Strokes → Digits
  | [] => ⟨[], trivial⟩
  | _ :: s => add ⟨[true], trivial, fun _ => rfl⟩ (toDigits s)

/-- From digits to strokes -/
def toStrokes (b : Digits) : Strokes := List.replicate (value b.1) ()

theorem value_toDigits (s : Strokes) : value (toDigits s).1 = s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [toDigits, add, value_columns, ih, value, List.length_cons, Bool.toNat_true,
      Bool.toNat_false]
    omega

theorem toStrokes_toDigits (s : Strokes) : toStrokes (toDigits s) = s := by
  rw [toStrokes, value_toDigits]
  exact (List.eq_replicate_of_mem fun _ _ => rfl).symm

theorem toDigits_toStrokes (b : Digits) : toDigits (toStrokes b) = b :=
  Subtype.ext (value_inj (toDigits _).2 b.2 (by rw [value_toDigits, toStrokes, List.length_replicate]))

/-- What is left for the friend to prove: pushing together and then translating gives what one gets by
translating first and then adding in columns. -/
theorem add_carried : Carried toDigits (fun s t => s ++ t) add := fun s t =>
  Subtype.ext (value_inj (add _ _).2 (toDigits _).2 (by
    simp only [add, value_columns, value_toDigits, List.length_append, Bool.toNat_false]
    omega))

theorem strokes_comm (s t : Strokes) : s ++ t = t ++ s :=
  List.ext_getElem (by simp [Nat.add_comm]) fun _ _ _ => rfl

/-- The claim `m1`. -/
theorem certificate :
    -- the two calculations of the opening: `101 + 11 = 1000`, `1000 + 110 = 1110`, and
    -- `11 + 110 = 1001`, `101 + 1001 = 1110`; the numbers are five, three and six strokes
    (let five := row [true, false, true] (by simp [Clean])
     let three := row [true, true] (by simp [Clean])
     let six := row [true, true, false] (by simp [Clean])
     add five three = row [true, false, false, false] (by simp [Clean]) ∧
      add (add five three) six = row [true, true, true, false] (by simp [Clean]) ∧
      add three six = row [true, false, false, true] (by simp [Clean]) ∧
      add five (add three six) = row [true, true, true, false] (by simp [Clean]) ∧
      add five three ≠ add three six ∧
      toDigits (List.replicate 5 ()) = five ∧ toDigits (List.replicate 3 ()) = three ∧
      toDigits (List.replicate 6 ()) = six) ∧
    -- a dictionary `f` with `g` and `h`
    (∀ (A : Type u) (B : Type v) (f : A → B) (g h : B → A), (∀ a, g (f a) = a) →
      (∀ b, f (h b) = b) →
      g = h ∧ ∀ m : A → A → A,
        -- there is exactly one operation `m'` with `m' (f a) (f a') = f (m a a')`
        (∃! m' : B → B → B, ∀ a a', m' (f a) (f a') = f (m a a')) ∧
        ∀ m' : B → B → B, (∀ a a', m' (f a) (f a') = f (m a a')) →
          ((∀ a a' a'', m (m a a') a'' = m a (m a' a'')) →
            ∀ b b' b'', m' (m' b b') b'' = m' b (m' b' b'')) ∧
          ((∀ a a', m a a' = m a' a) → ∀ b b', m' b b' = m' b' b)) ∧
    -- strokes and digits: the dictionary
    ((∀ s, toStrokes (toDigits s) = s) ∧ ∀ b, toDigits (toStrokes b) = b) ∧
    -- the laws for strokes
    ((∀ s t r : Strokes, (s ++ t) ++ r = s ++ (t ++ r)) ∧ ∀ s t : Strokes, s ++ t = t ++ s) ∧
    -- adding in columns is the addition that is carried over, and so the laws hold for it
    (∀ s t : Strokes, add (toDigits s) (toDigits t) = toDigits (s ++ t)) ∧
    (∀ b b' b'' : Digits, add (add b b') b'' = add b (add b' b'')) ∧
    ∀ b b' : Digits, add b b' = add b' b := by
  refine ⟨?_, fun A B f g h gf fh => ⟨same gf fh, fun m => ⟨?_, fun m' c =>
    ⟨carry_assoc fh c, carry_comm fh c⟩⟩⟩, ⟨toStrokes_toDigits, toDigits_toStrokes⟩,
    ⟨fun _ _ _ => List.append_assoc _ _ _, strokes_comm⟩, add_carried,
    carry_assoc toDigits_toStrokes add_carried fun _ _ _ => List.append_assoc _ _ _,
    carry_comm toDigits_toStrokes add_carried strokes_comm⟩
  · refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_,
      fun h => absurd (congrArg Subtype.val h) ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
      simp [add, row, columns, toDigits, List.replicate]
  · exact ⟨_, (carried_iff gf fh m _).2 rfl, fun m' c => (carried_iff gf fh m m').1 c⟩

end Arche.Developments.StrokesAndDigits.Claim1
