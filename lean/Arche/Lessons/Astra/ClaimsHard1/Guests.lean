import Mathlib

/-! A row on a finite set is represented by its consecutive pairs. There
is a unique next guest except at the end, and a unique previous guest
except at the start. Strictly increasing labels exclude extra cycles.
Following predecessors must therefore end at the first guest. -/
namespace Arche.Lessons.Astra.ClaimsHard1.Guests

variable {A : Type}

structure Path (E : A → A → Prop) (s t : A) where
  step : A → A → Prop
  rank : A → ℤ
  sub : ∀ {x y}, step x y → E x y
  up : ∀ {x y}, step x y → rank x < rank y
  nxt : ∀ x, x ≠ t → ∃ y, step x y
  pre : ∀ x, x ≠ s → ∃ y, step y x
  nj : ∀ {x y z}, step x y → step x z → y = z
  pj : ∀ {x y z}, step y x → step z x → y = z
  first : ∀ x, ¬step x s
  last : ∀ x, ¬step t x

def Row (E : A → A → Prop) := ∃ s t, Nonempty (Path E s t)

inductive Guest (A : Type) where
| enter (a : A)
| middle (a : A)
| leave (a : A)
open Guest

def expanded (E : A → A → Prop) : Guest A → Guest A → Prop
| enter x, middle y => x = y
| middle x, leave y => x = y
| leave x, enter y => E x y
| _,_ => False

def know (E : A → A → Prop) (x y : Guest A) := expanded E x y ∨ expanded E y x

variable {E : A → A → Prop} {s t : A}

def label (r : A → ℤ) : Guest A → ℤ
| enter x => 3 * r x
| middle x => 3 * r x + 1
| leave x => 3 * r x + 2

lemma pack (p : Path E s t) : Row (know E) := by
  refine ⟨enter s,leave t,⟨⟨expanded p.step,label p.rank,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro x y h
    left
    cases x <;> cases y <;> simp only [expanded] at * <;> first | exact h | exact p.sub h | contradiction
  · intro x y h
    cases x <;> cases y <;> simp only [expanded,label] at * <;> try contradiction
    · rw [h]; omega
    · rw [h]; omega
    · have := p.up h; omega
  · intro x h
    cases x with
    | enter a => exact ⟨middle a,rfl⟩
    | middle a => exact ⟨leave a,rfl⟩
    | leave a =>
      obtain ⟨b,hb⟩ := p.nxt a (fun e => h (congrArg leave e))
      exact ⟨enter b,hb⟩
  · intro x h
    cases x with
    | enter a =>
      obtain ⟨b,hb⟩ := p.pre a (fun e => h (congrArg enter e))
      exact ⟨leave b,hb⟩
    | middle a => exact ⟨enter a,rfl⟩
    | leave a => exact ⟨middle a,rfl⟩
  · intro x y z h k
    cases x <;> cases y <;> cases z <;> simp only [expanded] at * <;> try contradiction
    · exact congrArg _ (h.symm.trans k)
    · exact congrArg _ (h.symm.trans k)
    · exact congrArg _ (p.nj h k)
  · intro x y z h k
    cases x <;> cases y <;> cases z <;> simp only [expanded] at * <;> try contradiction
    · exact congrArg _ (p.pj h k)
    · exact congrArg _ (h.trans k.symm)
    · exact congrArg _ (h.trans k.symm)
  · rintro (_|_|x) <;> simp [expanded,p.first]
  · rintro (x|_|_) <;> simp [expanded,p.last]

def reverse {a b : Guest A} (p : Path (know E) a b) : Path (know E) b a :=
  ⟨fun x y => p.step y x,fun x => -p.rank x,fun h => (p.sub h).symm,
    fun h => neg_lt_neg (p.up h),p.pre,p.nxt,p.pj,p.nj,p.last,p.first⟩

lemma ends {a b : Guest A} (p : Path (know E) a b) (x u : Guest A)
    (one : ∀ y, know E x y → y = u) : x = a ∨ x = b := by
  by_contra! h
  obtain ⟨y,hy⟩ := p.pre x h.1
  obtain ⟨z,hz⟩ := p.nxt x h.2
  have eq := (one y (p.sub hy).symm).trans (one z (p.sub hz)).symm
  exact (lt_irrefl _) (eq ▸ (p.up hy).trans (p.up hz))

variable (p : Path (know E) (enter s) (leave t))

lemma block (x : A) :
    (p.step (enter x) (middle x) ∧ p.step (middle x) (leave x)) ∨
    (p.step (leave x) (middle x) ∧ p.step (middle x) (enter x)) := by
  obtain ⟨y,hy⟩ := p.pre (middle x) (by simp)
  obtain ⟨z,hz⟩ := p.nxt (middle x) (by simp)
  have ne : y ≠ z := ne_of_lt_rank (p.up hy) (p.up hz)
  have b (v) (hv : know E (middle x) v) : v = enter x ∨ v = leave x := by
    cases v <;> simp [know,expanded] at hv ⊢ <;> grind
  rcases b y (p.sub hy).symm with rfl|rfl <;> rcases b z (p.sub hz) with rfl|rfl <;> tauto
where
  ne_of_lt_rank {x y z} (h : p.rank x < p.rank y) (k : p.rank y < p.rank z) :
      x ≠ z := fun e => (h.trans k).ne (congrArg p.rank e)

lemma blocks [Finite A] (x : A) :
    p.step (enter x) (middle x) ∧ p.step (middle x) (leave x) := by
  let bad := {a | p.step (leave a) (middle a)}
  by_contra hx
  have xb : x ∈ bad := ((block p x).resolve_left hx).1
  obtain ⟨a,ha,hmin⟩ := bad.toFinite.exists_min_image (fun a => p.rank (leave a)) ⟨x,xb⟩
  obtain ⟨z,hz⟩ := p.pre (leave a) (by simp)
  have ha' : p.step (leave a) (middle a) := ha
  have ne : z ≠ middle a := fun e => (p.up hz).not_ge (by rw [e]; exact (p.up ha').le)
  have hu := p.sub hz
  cases z with
  | enter b =>
    rcases block p b with h|h
    · exact Guest.noConfusion (p.nj hz h.1)
    · have hi := hmin b h.1
      exact (not_lt_of_ge hi) (((p.up h.1).trans (p.up h.2)).trans (p.up hz))
  | middle b => simp [know,expanded] at hu; exact ne (by rw [hu])
  | leave b => simp [know,expanded] at hu

