import Arche.Lessons.Free.CosetEnumeration

/-! Termination by the closed table on permanent rows. Only the alphabet
needs to be finite, and only for the last common settling time. -/

noncomputable section
namespace Arche.Lessons.Free.CosetEnumerationTerminates
open Arche.Lessons.Free.CosetEnumeration

universe u
variable {X : Type u}

/-- grp.free.coset-enumeration-terminates: an infinite run with its survivor maps. -/
structure Run (R Y : Set (Word X)) (T : ℕ → Table X) (ρ : ℕ → ℕ → ℕ) : Prop where
  initial : T 0 = start X
  step : ∀ n, Step R Y (T n) (T (n+1)) (ρ n)
  unclosed : ∀ n, ¬ Closed R Y (T n)

/-- grp.free.coset-enumeration-terminates: the three non-incomplete scan
transitions. Step forgets the chosen instruction, so this witnesses that the
transition can be realised by the specified scan, with the same survivors.
Each actual fair scan witnesses this predicate. Different words may witness
the same transition, which suffices since each gives its own loop. -/
inductive Scanned (A : Table X) (i : ℕ) (w : Word X) : Table X → (ℕ → ℕ) → Prop
  | closes : Closes A i w → Scanned A i w A id
  | deduce {B a α β} : Scan A i w [a] α β → B.last = A.last →
      B.rows = A.rows → Adds A B α a β → Scanned A i w B id
  | coincide {B α β σ} : Scan A i w [] α β → α ≠ β →
      Merge A B α β σ → Scanned A i w B σ

/-- grp.free.coset-enumeration-terminates: eventual truth on natural times. -/
def Later (p : ℕ → Prop) := ∃ m, ∀ n ≥ m, p n

/-- grp.free.coset-enumeration-terminates: present from some time onwards. -/
def Permanent (T : ℕ → Table X) (i : ℕ) := Later fun n => i ∈ (T n).rows

/-- grp.free.coset-enumeration-terminates: rows of the table at infinity. -/
abbrev P (T : ℕ → Table X) := {i // Permanent T i}

/-- grp.free.coset-enumeration-terminates: F1 and F2, only at permanent rows. -/
structure Fair (R Y : Set (Word X)) (T : ℕ → Table X) (ρ : ℕ → ℕ → ℕ) : Prop where
  f1 : ∀ i, Permanent T i → ∀ a, ∃ n j, (T n).entry i a j
  f2 : ∀ i, Permanent T i → ∀ w, Allowed R Y i w →
    ∃ n, Scanned (T n) i w (T (n+1)) (ρ n)

variable {R Y : Set (Word X)} {T : ℕ → Table X} {ρ : ℕ → ℕ → ℕ}
  {A B : Table X} {σ : ℕ → ℕ} {i j k m n : ℕ} {a : Letter X} {w : Word X}

-- survivor-maps. M1 and M2 are Step.row and Step.walk in the imported model.

/-- grp.free.coset-enumeration-terminates: the allocation counter never drops,
and a previously allocated absent number cannot be introduced by a step. -/
theorem absentStep (s : Step R Y A B σ) (bound : i ≤ A.last) :
    i ≤ B.last ∧ (i ∉ A.rows → i ∉ B.rows) := by
  cases s with
  | define _ _ last rows _ =>
    rw [last, rows, Finset.mem_insert]
    exact ⟨Nat.le_succ_of_le bound, fun absent => not_or.mpr ⟨Nat.ne_of_lt (Nat.lt_succ_of_le bound), absent⟩⟩
  | deduce _ _ last rows _ => rw [last, rows]; exact ⟨bound, id⟩
  | unchanged => exact ⟨bound, id⟩
  | coincide _ _ _ merge =>
    rw [merge.last, merge.rows]
    refine ⟨bound, fun absent hi => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact absent (merge.mem x hx)

/-- grp.free.coset-enumeration-terminates: M3, a deleted row never returns. -/
theorem Run.deleted (r : Run R Y T ρ) (hi : i ∈ (T m).rows)
    (gone : i ∉ (T (m+1)).rows) (later : m+1 ≤ n) : i ∉ (T n).rows := by
  have bound := ((T m).bounds i hi).2
  have b := (absentStep (r.step m) bound).1
  suffices i ≤ (T n).last ∧ i ∉ (T n).rows from this.2
  induction n, later using Nat.le_induction with
  | base => exact ⟨b, gone⟩
  | succ l _ ih =>
    have next := absentStep (r.step l) ih.1
    exact ⟨next.1, next.2 ih.2⟩

/-- grp.free.coset-enumeration-terminates: permanence prevents even a temporary gap. -/
theorem Run.stays (r : Run R Y T ρ) (p : Permanent T i) (hi : i ∈ (T m).rows) :
    i ∈ (T (m+1)).rows := by
  obtain ⟨N, hN⟩ := p
  by_contra gone
  exact r.deleted hi gone (le_max_left _ N) (hN _ (le_max_right _ _))

/-- grp.free.coset-enumeration-terminates: M1 fixes a permanent row whenever present. -/
theorem Run.fixed (r : Run R Y T ρ) (p : Permanent T i) (hi : i ∈ (T m).rows) :
    ρ m i = i := ((r.step m).row hi).2.2 (r.stays p hi)

/-- grp.free.coset-enumeration-terminates: row 1 is permanent. -/
def base (T : ℕ → Table X) : P T := ⟨1, 0, fun n _ => (T n).one⟩

/-- grp.free.coset-enumeration-terminates: M2 iterated with permanent endpoints. -/
theorem Run.persist (r : Run R Y T ρ) (pi : Permanent T i) (pj : Permanent T j)
    (h : Walk (T m) i w j) (later : m ≤ n) : Walk (T n) i w j := by
  induction n, later using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    have next := (r.step l).walk ih
    rwa [r.fixed pi ih.ends.1, r.fixed pj ih.ends.2] at next

-- entries-settle

/-- grp.free.coset-enumeration-terminates: the entry persists and its values
form a non-increasing sequence, expressed by comparing any two times. -/
theorem Run.decreases (r : Run R Y T ρ) (p : Permanent T i)
    (e : (T m).entry i a j) (later : m ≤ n) : ∃ k ≤ j, (T n).entry i a k := by
  induction n, later using Nat.le_induction with
  | base => exact ⟨j, le_rfl, e⟩
  | succ l _ ih =>
    obtain ⟨b, le, old⟩ := ih
    have next := (r.step l).entry old
    rw [r.fixed p ((T l).ends old).1] at next
    exact ⟨ρ l b, le_trans (((r.step l).row ((T l).ends old).2).2.1) le, next⟩

/-- grp.free.coset-enumeration-terminates: F1 supplies a first value.
A non-increasing natural sequence is constant once its least value is attained. -/
theorem settles (r : Run R Y T ρ) (f : Fair R Y T ρ) (x : P T) (a : Letter X) :
    ∃ y : P T, Later fun n => (T n).entry x a y := by
  classical
  obtain ⟨m, j, e⟩ := f.f1 x x.property a
  have occurs : ∃ b, ∃ n ≥ m, (T n).entry x a b := ⟨j, m, le_rfl, e⟩
  obtain ⟨N, hm, first⟩ := Nat.find_spec occurs
  have stable (n) (hn : N ≤ n) : (T n).entry x a (Nat.find occurs) := by
    obtain ⟨k, le, edge⟩ := r.decreases x.property first hn
    have eq := le_antisymm le (Nat.find_min' occurs ⟨n, hm.trans hn, edge⟩)
    rwa [eq] at edge
  exact ⟨⟨Nat.find occurs, N, fun n hn => ((T n).ends (stable n hn)).2⟩, N, stable⟩

/-- grp.free.coset-enumeration-terminates: total table at infinity. -/
def limit (r : Run R Y T ρ) (f : Fair R Y T ρ) (x : P T) (a : Letter X) : P T :=
  (settles r f x a).choose

/-- grp.free.coset-enumeration-terminates: settled entries agree eventually. -/
theorem settled (r : Run R Y T ρ) (f : Fair R Y T ρ) (x : P T) (a : Letter X) :
    Later fun n => (T n).entry x a (limit r f x a) := (settles r f x a).choose_spec


/-- grp.free.coset-enumeration-terminates: combine two eventual assertions. -/
theorem Later.both {p q : ℕ → Prop} (hp : Later p) (hq : Later q) :
    Later fun n => p n ∧ q n := by
  obtain ⟨m, hm⟩ := hp
  obtain ⟨n, hn⟩ := hq
  exact ⟨max m n, fun k le => ⟨hm k ((le_max_left _ _).trans le),
    hn k ((le_max_right _ _).trans le)⟩⟩

/-- grp.free.coset-enumeration-terminates: walks have unique endpoints.
Extend the functional graph arbitrarily at missing pairs for this calculation. -/
theorem walkUnique (h : Walk A i w j) (g : Walk A i w k) : j = k := by
  classical
  let d (x : ℕ) (b : Letter X) := if e : ∃ y, A.entry x b y then e.choose else 0
  have eval {x y : ℕ} {u : Word X} (path : Walk A x u y) : u.foldl d x = y := by
    induction path with
    | nil => rfl
    | @snoc u z b t _ e ih =>
      rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      have ex : ∃ y, A.entry z b y := ⟨t, e⟩
      unfold d
      rw [dite_eq_left ex]
      exact A.unique ex.choose_spec e
  exact (eval h).symm.trans (eval g)

/-- grp.free.coset-enumeration-terminates: a limiting walk is present in
every sufficiently late table, by taking a maximum at each last letter. -/
theorem eventualWalk (r : Run R Y T ρ) (f : Fair R Y T ρ) (x : P T) (w : Word X) :
    Later fun n => Walk (T n) x w (readWord (limit r f) x w).val := by
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨N, hN⟩ := x.property
    exact ⟨N, fun n hn => Walk.nil (hN n hn)⟩
  | append_singleton w a ih =>
    obtain ⟨N, hN⟩ := ih.both (settled r f (readWord (limit r f) x w) a)
    refine ⟨N, fun n hn => ?_⟩
    rw [readWord, List.foldl_append]
    exact (hN n hn).1.snoc (hN n hn).2

/-- grp.free.coset-enumeration-terminates: converse by comparing the two
walks at one sufficiently late time, as in the table-at-infinity remark. -/
theorem limitWalk (r : Run R Y T ρ) (f : Fair R Y T ρ) (x y : P T)
    (h : Later fun n => Walk (T n) x w y) : readWord (limit r f) x w = y := by
  obtain ⟨N, hN⟩ := (eventualWalk r f x w).both h
  exact Subtype.ext (walkUnique (hN N le_rfl).1 (hN N le_rfl).2)

/-- grp.free.coset-enumeration-terminates: transfer rule (T) at a time
when both the forward and the inverse entry have settled. -/
theorem limitRule (r : Run R Y T ρ) (f : Fair R Y T ρ) (x : P T) (a : Letter X) (y : P T) :
    limit r f x a = y ↔ limit r f y (rev a) = x := by
  obtain ⟨N, hN⟩ := (settled r f x a).both (settled r f y (rev a))
  obtain ⟨e, g⟩ := hN N le_rfl
  constructor
  · intro eq
    rw [eq] at e
    exact Subtype.ext ((T N).unique g (((T N).inverse _ _ _).mp e))
  · intro eq
    rw [eq] at g
    exact Subtype.ext ((T N).unique e (((T N).inverse _ _ _).mpr g))

-- table-at-infinity-is-closed

/-- grp.free.coset-enumeration-terminates: concatenate the two scanned walks. -/
theorem joinWalk {u v : Word X} (left : Walk A i u j) (right : Walk A j v k) :
    Walk A i (u ++ v) k := by
  induction right with
  | nil => simpa using left
  | snoc _ e ih => rw [← List.append_assoc]; exact ih.snoc e

/-- grp.free.coset-enumeration-terminates: both ends of a coincidence have
the same least representative. -/
theorem sameSurvivor (merge : Merge A B i j σ) (hi : i ∈ A.rows) (hj : j ∈ A.rows) :
    σ i = σ j := by
  have eq := coinEquiv A i j
  have pair : Coin A i j i j := fun _ _ h _ => h
  exact le_antisymm
    (merge.least i hi _ (merge.mem j hj) (eq.trans pair (merge.related j hj)))
    (merge.least j hj _ (merge.mem i hi) (eq.trans (eq.symm pair) (merge.related i hi)))

/-- grp.free.coset-enumeration-terminates: each of the three outcomes
creates a loop at the survivor in the very next table. -/
theorem Scanned.loop (s : Scanned A i w B σ) (step : Step R Y A B σ) :
    i ∈ A.rows ∧ Walk B (σ i) w (σ i) := by
  cases s with
  | closes close =>
    obtain ⟨α, scan⟩ := close
    obtain ⟨u, v, rfl, l, g, _, _⟩ := scan.split
    exact ⟨l.ends.1, by simpa using joinWalk l g⟩
  | @deduce _ a α β scan _ _ add =>
    obtain ⟨u, v, rfl, l, g, _, _⟩ := scan.split
    have e := (add α a β).mpr (.inr (.inl ⟨rfl, rfl, rfl⟩))
    exact ⟨l.ends.1, joinWalk ((step.walk l).snoc e) (step.walk g)⟩
  | coincide scan _ merge =>
    obtain ⟨u, v, rfl, l, g, _, _⟩ := scan.split
    have left := step.walk l
    rw [sameSurvivor merge l.ends.2 g.ends.1] at left
    exact ⟨l.ends.1, by simpa using joinWalk left (step.walk g)⟩

/-- grp.free.coset-enumeration-terminates: F2 gives a scan. Its loop persists
at the permanent row and therefore also holds at infinity. -/
theorem limitClosed (r : Run R Y T ρ) (f : Fair R Y T ρ) (x : P T)
    (ok : Allowed R Y x w) : readWord (limit r f) x w = x := by
  obtain ⟨s, scan⟩ := f.f2 x x.property w ok
  obtain ⟨hx, loop⟩ := scan.loop (r.step s)
  rw [r.fixed x.property hx] at loop
  exact limitWalk r f x x ⟨s+1, fun _ le => r.persist x.property x.property loop le⟩


-- table-at-infinity-is-sound-and-connected

/-- grp.free.coset-enumeration-terminates: every finite prefix is reachable. -/
theorem Run.reachable (r : Run R Y T ρ) (n : ℕ) : Reachable R Y (T n) := by
  induction n with
  | zero => rw [r.initial]; exact .initial
  | succ n ih => exact .next ih (r.unclosed n) (r.step n)

/-- grp.free.coset-enumeration-terminates: a word reaching a permanent row
from 1 in one table reaches it in all later tables. -/
theorem reaches (r : Run R Y T ρ) (x : P T) :
    ∃ u, Later fun n => Walk (T n) 1 u x := by
  obtain ⟨m, hm⟩ := x.property
  obtain ⟨u, h⟩ := (tablesAreSound (r.reachable m)).1 x (hm m le_rfl)
  refine ⟨u, m, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have next := (r.step n).walk ih
    rwa [(r.step n).one, r.fixed x.property ih.ends.2] at next

/-- grp.free.coset-enumeration-terminates: connectedness, and a label defined
by a chosen reaching word. Every such word gives the same label since its
coset agrees with every sufficiently late finite-table labelling. -/
theorem limitSound (r : Run R Y T ρ) (f : Fair R Y T ρ) :
    (∀ x : P T, ∃ w, readWord (limit r f) (base T) w = x) ∧
    ∃ c : P T → Cos R Y, c (base T) = cos R Y 1 ∧
      ∀ x a, c (limit r f x a) = shift (c x) (val R [a]) := by
  let u := fun x : P T => (reaches r x).choose
  have path (x : P T) : Later fun n => Walk (T n) 1 (u x) x := (reaches r x).choose_spec
  refine ⟨fun x => ⟨u x, limitWalk r f (base T) x (path x)⟩, ?_⟩
  let c (x : P T) := cos R Y (val R (u x))
  have agree (x : P T) : Later fun n => ∀ b : ℕ → Cos R Y, Labels (T n) b → c x = b x := by
    obtain ⟨N, hN⟩ := path x
    exact ⟨N, fun n hn b lab =>
      ((tablesAreSound (r.reachable n)).2.2.1 b lab x (u x) (hN n hn)).symm⟩
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := agree (base T)
    obtain ⟨b, lab⟩ := (tablesAreSound (r.reachable N)).2.1
    exact (hN N le_rfl b lab).trans lab.1
  · intro x a
    obtain ⟨N, hN⟩ := (settled r f x a).both ((agree x).both (agree (limit r f x a)))
    obtain ⟨edge, hx, hy⟩ := hN N le_rfl
    obtain ⟨b, lab⟩ := (tablesAreSound (r.reachable N)).2.1
    rw [hx b lab, hy b lab, lab.2 edge]

-- finitely-many-permanent-rows

/-- grp.free.coset-enumeration-terminates: apply soundClosed before assuming
any finiteness of the row type. A nonzero Nat.card implies finiteness. -/
theorem permanentCount (r : Run R Y T ρ) (f : Fair R Y T ρ)
    (index : (H R Y).index ≠ 0) : Nat.card (P T) = (H R Y).index ∧ Finite (P T) := by
  have rel (x : P T) (w) (hw : w ∈ R) := limitClosed r f x (w := w) (.inl hw)
  have sub (w) (hw : w ∈ Y) := limitClosed r f (base T) (w := w) (.inr ⟨rfl, hw⟩)
  obtain ⟨conn, c, atOne, edge⟩ := limitSound r f
  obtain ⟨_, _, _, count⟩ :=
    soundClosed (base T) (limit r f) (limitRule r f) rel sub conn c atOne edge
  exact ⟨count, Nat.finite_of_card_ne_zero (count.trans_ne index)⟩

-- the-run-reaches-the-table-at-infinity

/-- grp.free.coset-enumeration-terminates: take a common time for a finite
family of eventual assertions, also allowing the empty family. -/
theorem uniform {I : Type*} [Finite I] {p : I → ℕ → Prop} (h : ∀ i, Later (p i)) :
    Later fun n => ∀ i, p i n := by
  classical
  let _ := Fintype.ofFinite I
  let time (i) := (h i).choose
  refine ⟨Finset.univ.sup time, fun n hn i => (h i).choose_spec n ?_⟩
  exact le_trans (Finset.le_sup (f := time) (Finset.mem_univ i)) hn

/-- grp.free.coset-enumeration-terminates: once all settled entries are
present the walk from any permanent row stays in the permanent rows. -/
theorem realised (d : P T → Letter X → P T) (present : ∀ x : P T, x.val ∈ A.rows)
    (edges : ∀ x a, A.entry x.val a (d x a).val) (x : P T) (w : Word X) :
    Walk A x w (readWord d x w).val := by
  induction w using List.reverseRecOn with
  | nil => exact .nil (present x)
  | append_singleton w a ih =>
    rw [readWord, List.foldl_append]
    exact ih.snoc (edges (readWord d x w) a)

/-- grp.free.coset-enumeration-terminates: a defined loop gives a closing
scan, with both indices at the full word length. -/
theorem closesOfWalk (h : Walk A i w i) : Closes A i w := by
  refine ⟨i, ⟨w, [], by simp, h, .nil h.ends.1, ?_, ?_⟩⟩
  · simp
  · simp

/-- grp.free.coset-enumeration-terminates: simultaneous settling and
connectedness identify a finite stage with the entire limiting table. -/
theorem reachesLimit [Finite X] (r : Run R Y T ρ) (f : Fair R Y T ρ)
    [Finite (P T)] : ∃ N, Closed R Y (T N) := by
  have rows : Later fun n => ∀ x : P T, x.val ∈ (T n).rows :=
    uniform (p := fun x : P T => fun n => x.val ∈ (T n).rows) fun x => x.property
  have entries : Later fun n => ∀ x : P T, ∀ a, (T n).entry x a (limit r f x a) :=
    uniform (p := fun x : P T => fun n => ∀ a, (T n).entry x a (limit r f x a))
      fun x => uniform (p := fun a n => (T n).entry x a (limit r f x a)) (settled r f x)
  obtain ⟨N, hN⟩ := rows.both entries
  obtain ⟨present, edges⟩ := hN N le_rfl
  have walks := realised (limit r f) present edges
  have allPermanent (i) (hi : i ∈ (T N).rows) : Permanent T i := by
    obtain ⟨u, path⟩ := (tablesAreSound (r.reachable N)).1 i hi
    have eq := walkUnique path (walks (base T) u)
    exact eq.symm ▸ (readWord (limit r f) (base T) u).property
  have closes (x : P T) (w) (ok : Allowed R Y x w) : Closes (T N) x w := by
    have loop := walks x w
    rw [limitClosed r f x ok] at loop
    exact closesOfWalk loop
  refine ⟨N, ?_, ?_, ?_⟩
  · intro i hi a
    exact ⟨_, edges ⟨i, allPermanent i hi⟩ a⟩
  · intro i hi w hw
    exact closes ⟨i, allPermanent i hi⟩ w (.inl hw)
  · intro w hw
    exact closes (base T) w (.inr ⟨rfl, hw⟩)

/-- grp.free.coset-enumeration-terminates and
grp.free.coset-enumeration-terminates.proof-the-surviving-rows-form-a-closed-table:
no infinite fair run at finite index. R and Y need not be finite. -/
theorem terminates [Finite X] (r : Run R Y T ρ) (f : Fair R Y T ρ)
    (index : (H R Y).index ≠ 0) : False := by
  have : Finite (P T) := (permanentCount r f index).2
  obtain ⟨N, closed⟩ := reachesLimit r f
  exact r.unclosed N closed

#print axioms terminates

end Arche.Lessons.Free.CosetEnumerationTerminates
