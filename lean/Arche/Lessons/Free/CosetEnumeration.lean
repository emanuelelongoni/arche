import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Index

/-! Coset enumeration. True denotes a positive letter, as in FreeGroup.mk. -/
noncomputable section
namespace Arche.Lessons.Free.CosetEnumeration

universe u v
variable {X : Type u} {Ω : Type v}

/-- grp.free.coset-enumeration: signed symbol. -/
abbrev Letter (X : Type u) := X × Bool

/-- grp.free.coset-enumeration: formal inverse. -/
def rev (a : Letter X) : Letter X := (a.1, !a.2)

/-- grp.free.coset-enumeration: unreduced word. -/
abbrev Word (X : Type u) := List (Letter X)

/-- grp.free.coset-enumeration: grp.free.presentation via PresentedGroup. -/
abbrev G (R : Set (Word X)) := PresentedGroup (FreeGroup.mk '' R)

/-- grp.free.coset-enumeration: value in the presentation. -/
def val (R : Set (Word X)) (w : Word X) : G R :=
  PresentedGroup.mk _ (FreeGroup.mk w)

/-- grp.free.coset-enumeration: generated subgroup. -/
def H (R Y : Set (Word X)) : Subgroup (G R) := Subgroup.closure (val R '' Y)

/-- grp.free.coset-enumeration: right cosets, with equality given by rightRel_apply. -/
abbrev Cos (R Y : Set (Word X)) := Quotient (QuotientGroup.rightRel (H R Y))

variable {R Y : Set (Word X)}

/-- grp.free.coset-enumeration: coset of a representative. -/
def cos (R Y : Set (Word X)) (g : G R) : Cos R Y := Quotient.mk _ g

/-- grp.free.coset-enumeration: right multiplication is independent of the representative. -/
def shift (K : Cos R Y) (g : G R) : Cos R Y :=
  Quotient.liftOn K (fun x => cos R Y (x * g)) fun x y h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h

/-- grp.free.coset-enumeration: action law. -/
theorem shifts (K : Cos R Y) (g h : G R) :
    shift (shift K g) h = shift K (g * h) := by
  refine Quotient.inductionOn K fun x => ?_
  exact congrArg (cos R Y) (mul_assoc x g h)

/-- grp.free.coset-enumeration: identity law. -/
@[simp] theorem shift_one (K : Cos R Y) : shift K 1 = K := by
  refine Quotient.inductionOn K fun x => ?_
  exact congrArg (cos R Y) (mul_one x)

/-- grp.free.coset-enumeration: starting from H. -/
@[simp] theorem shift_base (g : G R) : shift (cos R Y 1) g = cos R Y g :=
  congrArg (cos R Y) (one_mul g)

/-- grp.free.coset-enumeration: value of the empty word. -/
@[simp] theorem val_nil (R : Set (Word X)) : val R [] = 1 := rfl

/-- grp.free.coset-enumeration: product of words. -/
theorem val_append (R : Set (Word X)) (w z : Word X) :
    val R (w ++ z) = val R w * val R z := rfl

/-- grp.free.coset-enumeration: value of an inverse letter. -/
theorem val_rev (R : Set (Word X)) (a : Letter X) :
    val R [rev a] = (val R [a])⁻¹ := by
  unfold val
  rw [← map_inv, FreeGroup.inv_mk]
  rfl

/-- grp.free.sound-closed-coset-table: left-to-right reading. -/
def readWord (d : Ω → Letter X → Ω) (o : Ω) (w : Word X) := w.foldl d o

/-- grp.free.sound-closed-coset-table: table-acts. Rule (T) supplies both inverses.
PresentedGroup.toGroup is von Dyck, evaluated on words by FreeGroup.lift_mk. -/
theorem tableActs (d : Ω → Letter X → Ω)
    (t : ∀ o a b, d o a = b ↔ d b (rev a) = o)
    (rel : ∀ o, ∀ w ∈ R, readWord d o w = o) :
    ∃ f : G R →* Equiv.Perm Ω, ∀ w o, (f (val R w))⁻¹ o = readWord d o w := by
  let π : Letter X → Equiv.Perm Ω := fun a =>
    ⟨fun o => d o a, fun o => d o (rev a),
      fun o => (t o a _).mp rfl, fun o => (t _ a o).mpr rfl⟩
  let φ : X → Equiv.Perm Ω := fun x => (π (x, true))⁻¹
  have act : ∀ (w : Word X) o, (FreeGroup.lift φ (FreeGroup.mk w))⁻¹ o =
      readWord d o w := by
    intro w
    induction w with
    | nil => simp [FreeGroup.lift_mk, readWord]
    | cons a w ih =>
      intro o
      have ha : (FreeGroup.lift φ (FreeGroup.mk [a]))⁻¹ o = d o a := by
        rcases a with ⟨x, b⟩
        cases b <;> simp [FreeGroup.lift_mk, φ, π, rev]
      change (FreeGroup.lift φ (FreeGroup.mk [a] * FreeGroup.mk w))⁻¹ o = _
      rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply, ha, ih]
      rfl
  have kills : ∀ r ∈ FreeGroup.mk '' R, FreeGroup.lift φ r = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    apply inv_eq_one.mp
    ext o
    exact (act w o).trans (rel o w hw)
  exact ⟨PresentedGroup.toGroup kills, act⟩

/-- grp.free.sound-closed-coset-table: cosets-to-rows. The point stabiliser is
constructed directly, then Subgroup.closure_le puts H inside it. -/
theorem cosetsToRows (p : Ω) (d : Ω → Letter X → Ω)
    (f : G R →* Equiv.Perm Ω) (act : ∀ w o, (f (val R w))⁻¹ o = readWord d o w)
    (sub : ∀ w ∈ Y, readWord d p w = p)
    (conn : ∀ o, ∃ w, readWord d p w = o) :
    ∃ ψ : Cos R Y → Ω, Function.Surjective ψ ∧
      ∀ w, ψ (cos R Y (val R w)) = readWord d p w := by
  let move (o : Ω) (g : G R) := (f g)⁻¹ o
  have unit (o) : move o 1 = o := by simp only [move, map_one, inv_one, Equiv.Perm.one_apply]
  have mul (o) (g h : G R) : move o (g * h) = move (move o g) h := by
    simp only [move, map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
  let S : Subgroup (G R) :=
    { carrier := {g | move p g = p}
      one_mem' := unit p
      mul_mem' := fun {g h} (hg : move p g = p) (hh : move p h = p) => by
        show move p (g * h) = p
        rw [mul, hg, hh]
      inv_mem' := fun {g} (hg : move p g = p) => by
        show move p g⁻¹ = p
        calc
          _ = move (move p g) g⁻¹ := by rw [hg]
          _ = p := by rw [← mul, mul_inv_cancel, unit] }
  have incl : H R Y ≤ S := by
    unfold H
    rw [Subgroup.closure_le]
    rintro _ ⟨w, hw, rfl⟩
    exact (act w p).trans (sub w hw)
  let ψ : Cos R Y → Ω := Quotient.lift (move p) fun g h e => by
    have fix : move p (h * g⁻¹) = p := incl (QuotientGroup.rightRel_apply.mp e)
    calc
      move p g = move (move p (h * g⁻¹)) g := by rw [fix]
      _ = move p h := by rw [← mul, inv_mul_cancel_right]
  refine ⟨ψ, ?_, fun w => act w p⟩
  intro o
  obtain ⟨w, rfl⟩ := conn o
  exact ⟨cos R Y (val R w), act w p⟩


/-- grp.free.sound-closed-coset-table: every representative is a word
(PresentedGroup.mk_surjective followed by induction on the free-group quotient). -/
theorem word_rep (g : G R) : ∃ w, val R w = g := by
  obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ g
  exact Quot.inductionOn z fun w => ⟨w, rfl⟩

/-- grp.free.sound-closed-coset-table and
grp.free.sound-closed-coset-table.proof-two-maps-inverse-to-each-other.
No finiteness assumption. Nat.card uses zero for infinite types, while the
inverse maps give the full cardinal comparison. -/
theorem soundClosed (p : Ω) (d : Ω → Letter X → Ω)
    (t : ∀ o a b, d o a = b ↔ d b (rev a) = o)
    (rel : ∀ o, ∀ w ∈ R, readWord d o w = o)
    (sub : ∀ w ∈ Y, readWord d p w = p)
    (conn : ∀ o, ∃ w, readWord d p w = o)
    (c : Ω → Cos R Y) (base : c p = cos R Y 1)
    (edge : ∀ o a, c (d o a) = shift (c o) (val R [a])) :
    Function.Bijective c ∧
    (∀ o w, c (readWord d o w) = shift (c o) (val R w)) ∧
    (∃ ψ : Cos R Y → Ω, Function.LeftInverse ψ c ∧ Function.RightInverse ψ c ∧
      ∀ w, ψ (cos R Y (val R w)) = readWord d p w) ∧
    Nat.card Ω = (H R Y).index := by
  -- table-acts
  obtain ⟨f, act⟩ := tableActs d t rel
  -- cosets-to-rows
  obtain ⟨ψ, onto, formula⟩ := cosetsToRows p d f act sub conn
  -- rows-to-cosets
  have walks (o) (w : Word X) : c (readWord d o w) = shift (c o) (val R w) := by
    induction w using List.reverseRecOn with
    | nil => simp [readWord]
    | append_singleton w a ih =>
      change c (List.foldl d o (w ++ [a])) = _
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, edge,
        show c (List.foldl d o w) = _ from ih, shifts, val_append]
  have undo : Function.LeftInverse c ψ := by
    intro K
    refine Quotient.inductionOn K fun g => ?_
    obtain ⟨w, rfl⟩ := word_rep g
    change c (ψ (cos R Y (val R w))) = _
    rw [formula, walks, base, shift_base]
    rfl
  -- inverse-maps. Mathlib defines index by left cosets, so convert by inversion.
  have bij : Function.Bijective ψ := ⟨undo.injective, onto⟩
  have back : Function.LeftInverse ψ c := by
    intro o
    obtain ⟨K, rfl⟩ := bij.2 o
    rw [undo K]
  have bc : Function.Bijective c := ⟨back.injective, undo.surjective⟩
  refine ⟨bc, walks, ⟨ψ, back, undo, formula⟩, ?_⟩
  exact Nat.card_congr ((Equiv.ofBijective c bc).trans
    (QuotientGroup.quotientRightRelEquivQuotientLeftRel (H R Y)))


/-- grp.free.coset-enumeration: represent the partial map by its functional graph.
The counter last records the greatest number ever allocated, including deleted rows. -/
structure Table (X : Type u) where
  rows : Finset ℕ
  one : 1 ∈ rows
  last : ℕ
  bounds : ∀ i ∈ rows, 1 ≤ i ∧ i ≤ last
  entry : ℕ → Letter X → ℕ → Prop
  ends : ∀ {i a j}, entry i a j → i ∈ rows ∧ j ∈ rows
  unique : ∀ {i a j k}, entry i a j → entry i a k → j = k
  inverse : ∀ i a j, entry i a j ↔ entry j (rev a) i



/-- grp.free.coset-enumeration: initial table. -/
def start (X : Type u) : Table X where
  rows := {1}
  one := by simp
  last := 1
  bounds := by simp
  entry := fun _ _ _ => False
  ends := by simp
  unique := by simp
  inverse := by simp

/-- grp.free.coset-enumeration: a defined walk, extending at the last letter. -/
inductive Walk (T : Table X) : ℕ → Word X → ℕ → Prop
  | nil {i} : i ∈ T.rows → Walk T i [] i
  | snoc {i w j a k} : Walk T i w j → T.entry j a k → Walk T i (w ++ [a]) k

/-- grp.free.coset-enumeration: connectedness. -/
def Connected (T : Table X) := ∀ i ∈ T.rows, ∃ w, Walk T 1 w i

/-- grp.free.coset-enumeration: labellings are extended arbitrarily off the rows.
Uniqueness is consequently stated pointwise on the rows. -/
def Labels (T : Table X) (c : ℕ → Cos R Y) :=
  c 1 = cos R Y 1 ∧ ∀ {i a j}, T.entry i a j → shift (c i) (val R [a]) = c j

/-- grp.free.coset-enumeration: existence of a labelling. -/
def Sound (R Y : Set (Word X)) (T : Table X) := ∃ c : ℕ → Cos R Y, Labels T c

/-- grp.free.coset-enumeration: an empty pair. -/
def EmptyAt (T : Table X) (i : ℕ) (a : Letter X) := ∀ j, ¬ T.entry i a j

/-- grp.free.coset-enumeration: scan data. Write w = u ++ m ++ v, with indices
length u and length u + length m. The first obstruction concerns m ++ v even
when m is empty. The second concerns m alone, so the two readings never cross.
By (T) reading v backwards is equivalent to the forward walk from β. -/
structure Scan (T : Table X) (i : ℕ) (w m : Word X) (α β : ℕ) : Prop where
  split : ∃ u v, w = u ++ m ++ v ∧ Walk T i u α ∧ Walk T β v i ∧
    (∀ a z, m ++ v = a :: z → EmptyAt T α a) ∧
    (∀ z a, m = z ++ [a] → EmptyAt T β (rev a))

/-- grp.free.coset-enumeration: closing outcome. -/
def Closes (T : Table X) (i : ℕ) (w : Word X) := ∃ α, Scan T i w [] α α

/-- grp.free.coset-enumeration: incomplete outcome. -/
def Incomplete (T : Table X) (i : ℕ) (w : Word X) :=
  ∃ α β a b z, Scan T i w (a :: b :: z) α β

/-- grp.free.coset-enumeration: admissible scan sites. -/
def Allowed (R Y : Set (Word X)) (i : ℕ) (w : Word X) := w ∈ R ∨ i = 1 ∧ w ∈ Y

/-- grp.free.coset-enumeration: completeness. -/
def Complete (T : Table X) := ∀ i ∈ T.rows, ∀ a, ∃ j, T.entry i a j

/-- grp.free.coset-enumeration: closed table. -/
def Closed (R Y : Set (Word X)) (T : Table X) :=
  Complete T ∧ (∀ i ∈ T.rows, ∀ w ∈ R, Closes T i w) ∧ ∀ w ∈ Y, Closes T 1 w

/-- grp.free.coset-enumeration: the two entries written by a definition or deduction. -/
def Adds (T U : Table X) (i : ℕ) (a : Letter X) (j : ℕ) :=
  ∀ x b y, U.entry x b y ↔ T.entry x b y ∨
    (x = i ∧ b = a ∧ y = j) ∨ (x = j ∧ b = rev a ∧ y = i)

/-- grp.free.coset-enumeration: rule (C). -/
def Compatible (T : Table X) (E : ℕ → ℕ → Prop) :=
  ∀ {x y a b c}, E x y → T.entry x a b → T.entry y a c → E b c

/-- grp.free.coset-enumeration: intersection of all eligible equivalences.
Working on ℕ gives exactly the same relation on rows: any row equivalence
extends by singleton classes outside the rows, where no entries exist. -/
def Coin (T : Table X) (α β x y : ℕ) :=
  ∀ E : ℕ → ℕ → Prop, Equivalence E → E α β → Compatible T E → E x y

/-- grp.free.coset-enumeration: the intersection is an equivalence. -/
theorem coinEquiv (T : Table X) (α β : ℕ) : Equivalence (Coin T α β) where
  refl x _ e _ _ := e.refl x
  symm h E e p c := e.symm (h E e p c)
  trans h k E e p c := e.trans (h E e p c) (k E e p c)

/-- grp.free.coset-enumeration: the intersection satisfies (C). -/
theorem coinCompatible (T : Table X) (α β : ℕ) : Compatible T (Coin T α β) :=
  fun h left right E e p c => c (h E e p c) left right

/-- grp.free.coset-enumeration: the survivor graph specifies the least row of
each class. The quotient entry graph is the image of all old entries. -/
structure Merge (T U : Table X) (α β : ℕ) (ρ : ℕ → ℕ) : Prop where
  last : U.last = T.last
  mem : ∀ x ∈ T.rows, ρ x ∈ T.rows
  related : ∀ x ∈ T.rows, Coin T α β x (ρ x)
  least : ∀ x ∈ T.rows, ∀ y ∈ T.rows, Coin T α β x y → ρ x ≤ y
  rows : U.rows = T.rows.image ρ
  graph : ∀ i a j, U.entry i a j ↔ ∃ x y, T.entry x a y ∧ ρ x = i ∧ ρ y = j

/-- grp.free.coset-enumeration: one move, indexed by its survivor function.
Deduction and coincidence are the singleton and unequal empty-middle scans.
A closing or incomplete scan gives an unchanged table. -/
inductive Step (R Y : Set (Word X)) (T : Table X) : Table X → (ℕ → ℕ) → Prop
  | define {U i a} : i ∈ T.rows → EmptyAt T i a →
      U.last = T.last + 1 → U.rows = insert (T.last + 1) T.rows →
      Adds T U i a (T.last + 1) → Step R Y T U id
  | deduce {U i w a α β} : Allowed R Y i w → Scan T i w [a] α β →
      U.last = T.last → U.rows = T.rows → Adds T U α a β → Step R Y T U id
  | coincide {U i w α β ρ} : Allowed R Y i w → Scan T i w [] α β → α ≠ β →
      Merge T U α β ρ → Step R Y T U ρ
  | unchanged {i w} : Allowed R Y i w → Closes T i w ∨ Incomplete T i w →
      Step R Y T T id

/-- grp.free.coset-enumeration: finite run prefixes. No step past closure. -/
inductive Reachable (R Y : Set (Word X)) : Table X → Prop
  | initial : Reachable R Y (start X)
  | next {T U ρ} : Reachable R Y T → ¬ Closed R Y T → Step R Y T U ρ → Reachable R Y U


variable {T U : Table X} {i j k : ℕ} {a : Letter X} {w : Word X} {ρ : ℕ → ℕ}

/-- grp.free.coset-enumeration: endpoints belong to the table. -/
theorem Walk.ends (h : Walk T i w j) : i ∈ T.rows ∧ j ∈ T.rows := by
  induction h with
  | nil hi => exact ⟨hi, hi⟩
  | snoc _ e ih => exact ⟨ih.1, (T.ends e).2⟩

/-- grp.free.coset-enumeration: each old row has a survivor, no larger
than itself, and a row still present is its own survivor. -/
theorem Step.row (s : Step R Y T U ρ) (hi : i ∈ T.rows) :
    ρ i ∈ U.rows ∧ ρ i ≤ i ∧ (i ∈ U.rows → ρ i = i) := by
  cases s with
  | define _ _ _ rows _ => exact ⟨rows.symm ▸ Finset.mem_insert_of_mem hi, le_rfl, fun _ => rfl⟩
  | deduce _ _ _ rows _ => exact ⟨rows.symm ▸ hi, le_rfl, fun _ => rfl⟩
  | unchanged => exact ⟨hi, le_rfl, fun _ => rfl⟩
  | @coincide _ _ _ α β _ _ _ _ m =>
    have e := coinEquiv T α β
    rw [m.rows]
    refine ⟨Finset.mem_image_of_mem _ hi, m.least i hi i hi (e.refl i), ?_⟩
    intro h
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.mp h
    apply le_antisymm (m.least i hi i hi (e.refl i))
    have xi := m.related x hx
    rw [ex] at xi
    have le := m.least x hx _ (m.mem i hi) (e.trans xi (m.related i hi))
    rwa [ex] at le

/-- grp.free.coset-enumeration: each step fixes the base. -/
theorem Step.one (s : Step R Y T U ρ) : ρ 1 = 1 := (s.row T.one).2.2 U.one

/-- grp.free.coset-enumeration: old entries pass to survivors. -/
theorem Step.entry (s : Step R Y T U ρ) (e : T.entry i a j) : U.entry (ρ i) a (ρ j) := by
  cases s with
  | define _ _ _ _ add | deduce _ _ _ _ add => exact (add _ _ _).mpr (.inl e)
  | coincide _ _ _ m => exact (m.graph _ _ _).mpr ⟨i, j, e, rfl, rfl⟩
  | unchanged => exact e

/-- grp.free.coset-enumeration-tables-are-sound: coincidence, and the same
transport for every other step. This is (M2) for the later termination argument. -/
theorem Step.walk (s : Step R Y T U ρ) (h : Walk T i w j) : Walk U (ρ i) w (ρ j) := by
  induction h with
  | nil hi => exact .nil (s.row hi).1
  | snoc _ e ih => exact .snoc ih (s.entry e)

/-- grp.free.coset-enumeration-tables-are-sound: start. -/
theorem start_ok (R Y : Set (Word X)) : Connected (start X) ∧ Sound R Y (start X) := by
  constructor
  · intro i hi
    have eq : i = 1 := Finset.mem_singleton.mp hi
    subst i
    exact ⟨[], .nil (start X).one⟩
  · exact ⟨fun _ => cos R Y 1, rfl, fun e => False.elim e⟩

variable {c : ℕ → Cos R Y}

/-- grp.free.coset-enumeration-tables-are-sound: scan-identity (i). -/
theorem Labels.walk (lab : Labels T c) (h : Walk T i w j) :
    shift (c i) (val R w) = c j := by
  induction h with
  | nil => simp
  | snoc _ e ih => rw [val_append, ← shifts, ih, lab.2 e]

/-- grp.free.coset-enumeration-tables-are-sound: scan-identity (ii).
PresentedGroup.one_of_mem and Subgroup.subset_closure give the two cases. -/
theorem Labels.fixes (lab : Labels T c) (ok : Allowed R Y i w) :
    shift (c i) (val R w) = c i := by
  rcases ok with r | ⟨rfl, y⟩
  · have eq : val R w = 1 := PresentedGroup.one_of_mem (Set.mem_image_of_mem _ r)
    rw [eq, shift_one]
  · rw [lab.1, shift_base]
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    rw [one_mul]
    exact (H R Y).inv_mem (Subgroup.subset_closure (Set.mem_image_of_mem _ y))

/-- grp.free.coset-enumeration-tables-are-sound: scan-identity (iii).
Cancel the suffix by multiplying by the inverse of its value. -/
theorem Labels.scan (lab : Labels T c) (ok : Allowed R Y i w)
    {m : Word X} (s : Scan T i w m j k) : shift (c j) (val R m) = c k := by
  obtain ⟨u, v, rfl, left, right, _, _⟩ := s.split
  have eq : shift (shift (c j) (val R m)) (val R v) = shift (c k) (val R v) := by
    rw [← lab.walk left, shifts, shifts, ← val_append, ← val_append, ← List.append_assoc,
      lab.fixes ok, lab.walk right]
  have cancel := congrArg (fun K => shift K (val R v)⁻¹) eq
  simpa only [shifts, mul_inv_cancel, shift_one, mul_assoc, mul_one] using cancel

/-- grp.free.coset-enumeration-tables-are-sound: definition-and-deduction,
checking the inverse entry as well as the forward one. -/
theorem Adds.labels (h : Adds T U i a j) (lab : Labels T c)
    (eq : shift (c i) (val R [a]) = c j) : Labels U c := by
  refine ⟨lab.1, ?_⟩
  intro x b y e
  rcases (h x b y).mp e with old | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact lab.2 old
  · exact eq
  · rw [← eq, val_rev, shifts, mul_inv_cancel, shift_one]

/-- grp.free.coset-enumeration-tables-are-sound: coincidence.
Equal labels give an equivalence closed under (C), hence contain Coin. -/
theorem Merge.labels {α β : ℕ} (h : Merge T U α β ρ) (lab : Labels T c)
    (eq : c α = c β) : Labels U c := by
  let E := fun x y => c x = c y
  have equiv : Equivalence E := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  have comp : Compatible T E := by
    intro x y b l r same el er
    change c x = c y at same
    show c l = c r
    rw [← lab.2 el, ← lab.2 er, same]
  have keep (x) (hx : x ∈ T.rows) : c x = c (ρ x) := h.related x hx E equiv eq comp
  refine ⟨lab.1, ?_⟩
  intro x b y e
  obtain ⟨l, r, old, rfl, rfl⟩ := (h.graph x b y).mp e
  rw [← keep l (T.ends old).1, ← keep r (T.ends old).2, lab.2 old]

/-- grp.free.coset-enumeration-tables-are-sound: the three moves preserve soundness. -/
theorem Step.sound (s : Step R Y T U ρ) (h : Sound R Y T) : Sound R Y U := by
  obtain ⟨c, lab⟩ := h
  cases s with
  | unchanged => exact ⟨c, lab⟩
  | deduce ok scan _ _ add => exact ⟨c, add.labels lab (lab.scan ok scan)⟩
  | coincide ok scan _ m =>
    exact ⟨c, m.labels lab (by simpa using lab.scan ok scan)⟩
  | @define _ x b hx _ _ _ add =>
    let d (n : ℕ) := if n = T.last + 1 then shift (c x) (val R [b]) else c n
    have old (n) (hn : n ∈ T.rows) : d n = c n := by
      exact ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le (T.bounds n hn).2))
    have ext : Labels T d := by
      refine ⟨(old 1 T.one).trans lab.1, ?_⟩
      intro i a j e
      rw [old i (T.ends e).1, old j (T.ends e).2, lab.2 e]
    exact ⟨d, add.labels ext (by rw [old x hx]; exact (ite_eq_left rfl).symm)⟩

/-- grp.free.coset-enumeration-tables-are-sound: connectedness in
definition-and-deduction and coincidence. Only a fresh row needs a longer word. -/
theorem Step.connected (s : Step R Y T U ρ) (h : Connected T) : Connected U := by
  have carry (x) (hx : x ∈ T.rows) : ∃ w, Walk U 1 w (ρ x) := by
    obtain ⟨u, hu⟩ := h x hx
    exact ⟨u, by simpa only [s.one] using s.walk hu⟩
  intro n hn
  cases s with
  | unchanged => exact h n hn
  | deduce _ _ _ rows _ => exact carry n (rows ▸ hn)
  | coincide _ _ _ m =>
    rw [m.rows] at hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact carry x hx
  | @define _ x b hx _ _ rows add =>
    rw [rows, Finset.mem_insert] at hn
    rcases hn with rfl | old
    · obtain ⟨u, hu⟩ := carry x hx
      exact ⟨u ++ [b], hu.snoc ((add x b _).mpr (.inr (.inl ⟨rfl, rfl, rfl⟩)))⟩
    · exact carry n old

/-- grp.free.coset-enumeration-tables-are-sound and
grp.free.coset-enumeration-tables-are-sound.proof-check-the-three-moves.
Induct along the run, then use (i) for the formula and uniqueness on all rows. -/
theorem tablesAreSound (run : Reachable R Y T) :
    Connected T ∧ Sound R Y T ∧
    (∀ c : ℕ → Cos R Y, Labels T c → ∀ i w, Walk T 1 w i → c i = cos R Y (val R w)) ∧
    (∀ c d : ℕ → Cos R Y, Labels T c → Labels T d → ∀ i ∈ T.rows, c i = d i) := by
  have inv : Connected T ∧ Sound R Y T := by
    induction run with
    | initial => exact start_ok R Y
    | next _ _ s ih => exact ⟨s.connected ih.1, s.sound ih.2⟩
  have formula (c : ℕ → Cos R Y) (lab : Labels T c) (i w) (h : Walk T 1 w i) :
      c i = cos R Y (val R w) := by rw [← lab.walk h, lab.1, shift_base]
  refine ⟨inv.1, inv.2, formula, ?_⟩
  intro c d lc ld i hi
  obtain ⟨u, hu⟩ := inv.1 i hi
  exact (formula c lc i u hu).trans (formula d ld i u hu).symm


/-- grp.free.coset-enumeration-correct: the actual finite row type. -/
abbrev Row (T : Table X) := {i // i ∈ T.rows}

/-- grp.free.coset-enumeration-correct: the chosen point. -/
def point (T : Table X) : Row T := ⟨1, T.one⟩

/-- grp.free.coset-enumeration-correct: closed-table-meets-the-four-hypotheses.
Use completeness to read off the total letter maps. -/
def total (h : Complete T) (x : Row T) (a : Letter X) : Row T :=
  ⟨(h x x.property a).choose, (T.ends (h x x.property a).choose_spec).2⟩

/-- grp.free.coset-enumeration-correct: total maps have exactly the table graph. -/
theorem total_iff (h : Complete T) (x : Row T) (a : Letter X) (y : Row T) :
    total h x a = y ↔ T.entry x a y := by
  constructor
  · rintro rfl
    exact (h x x.property a).choose_spec
  · exact fun e => Subtype.ext (T.unique (h x x.property a).choose_spec e)

/-- grp.free.coset-enumeration-correct: defined walks agree with total maps. -/
theorem read_walk (h : Complete T) (hw : Walk T i w j) :
    ∀ x : Row T, x.val = i → (readWord (total h) x w).val = j := by
  induction hw with
  | nil => exact fun _ e => e
  | @snoc w j a k _ e ih =>
    intro x hx
    have old := ih x hx
    have edge : T.entry (readWord (total h) x w).val a k := by rwa [old]
    have eq := (total_iff h (readWord (total h) x w) a ⟨k, (T.ends e).2⟩).mpr edge
    rw [readWord, List.foldl_append]
    exact congrArg Subtype.val eq

/-- grp.free.coset-enumeration-correct: in a complete table the forward
reading cannot stop early, so both indices equal the word length. -/
theorem closed_read (h : Complete T) (x : Row T) (s : Closes T x w) :
    readWord (total h) x w = x := by
  obtain ⟨α, scan⟩ := s
  obtain ⟨u, v, rfl, left, right, blocked, _⟩ := scan.split
  cases v with
  | cons a z =>
    obtain ⟨j, e⟩ := h α left.ends.2 a
    exact False.elim (blocked a z rfl j e)
  | nil =>
    have eq : α = x.val := by
      have r := read_walk h right ⟨α, left.ends.2⟩ rfl
      exact r
    simp only [List.append_nil]
    exact Subtype.ext ((read_walk h left x rfl).trans eq)

/-- grp.free.coset-enumeration-correct and
grp.free.coset-enumeration-correct.proof-a-closed-table-is-a-transitive-action.
The row count k is written directly as T.rows.card. Finiteness of X, R, Y
is unnecessary even here, since the table itself is finite. -/
theorem correct (run : Reachable R Y T) (closed : Closed R Y T) :
    (H R Y).index = T.rows.card ∧ Connected T ∧
    ∃ c : Row T → Cos R Y, Function.Bijective c ∧ c (point T) = cos R Y 1 ∧
      (∀ x a, c (total closed.1 x a) = shift (c x) (val R [a])) ∧
      ∀ x : Row T, ∀ w, Walk T 1 w x → c x = cos R Y (val R w) := by
  -- rows-carry-cosets
  obtain ⟨conn, ⟨b, lab⟩, formula, _⟩ := tablesAreSound run
  let c : Row T → Cos R Y := fun x => b x
  -- closed-table-meets-the-four-hypotheses
  let d := total closed.1
  have rule (x : Row T) (a) (y : Row T) : d x a = y ↔ d y (rev a) = x := by
    unfold d
    rw [total_iff, total_iff, T.inverse]
  have rel (x : Row T) (w) (hw : w ∈ R) : readWord d x w = x :=
    closed_read closed.1 x (closed.2.1 x x.property w hw)
  have sub (w) (hw : w ∈ Y) : readWord d (point T) w = point T :=
    closed_read closed.1 (point T) (closed.2.2 w hw)
  have reaches (x : Row T) : ∃ w, readWord d (point T) w = x := by
    obtain ⟨w, hw⟩ := conn x x.property
    exact ⟨w, Subtype.ext (read_walk closed.1 hw (point T) rfl)⟩
  have edge (x : Row T) (a) : c (d x a) = shift (c x) (val R [a]) :=
    (lab.2 ((total_iff closed.1 x a (d x a)).mp rfl)).symm
  -- conclude
  obtain ⟨bij, _, _, card⟩ := soundClosed (point T) d rule rel sub reaches c lab.1 edge
  refine ⟨card.symm.trans ?_, conn, c, bij, lab.1, edge, fun x w hw => formula b lab x w hw⟩
  simp [Row, Nat.card_eq_fintype_card]

#print axioms soundClosed
#print axioms tablesAreSound
#print axioms correct

end Arche.Lessons.Free.CosetEnumeration
