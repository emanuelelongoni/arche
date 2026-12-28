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
    cases x <;> cases y <;> simp only [expanded] at * <;> first | exact h | exact p.sub h
  · intro x y h
    cases x <;> cases y <;> simp only [expanded,label] at *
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
    cases x <;> cases y <;> cases z <;> simp only [expanded] at *
    · exact congrArg _ (h.symm.trans k)
    · exact congrArg _ (h.symm.trans k)
    · exact congrArg _ (p.nj h k)
  · intro x y z h k
    cases x <;> cases y <;> cases z <;> simp only [expanded] at *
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
  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image bad (fun a => p.rank (leave a)) bad.toFinite ⟨x,xb⟩
  obtain ⟨z,hz⟩ := p.pre (leave a) (by simp)
  have ha' : p.step (leave a) (middle a) := ha
  have ne : z ≠ middle a := fun e => (p.up hz).not_ge (by rw [e]; exact (p.up ha').le)
  have hu := p.sub hz
  cases z with
  | enter b =>
    rcases block p b with h|h
    · cases p.nj hz h.1
    · have hi := hmin b h.1
      exact (not_lt_of_ge hi) (((p.up h.1).trans (p.up h.2)).trans (p.up hz))
  | middle b => simp [know,expanded] at hu; exact ne (by rw [hu])
  | leave b => simp [know,expanded] at hu

lemma contract [Finite A] (hs : ∀ x, ¬ E x s) (ht : ∀ x, ¬ E t x)
    (r : Path (know E) (enter s) (leave t)) : Nonempty (Path E s t) := by
  have sub {x y} (h : r.step (leave x) (enter y)) : E x y := (r.sub h).resolve_right id
  refine ⟨⟨fun x y => r.step (leave x) (enter y),fun x => r.rank (enter x),
    fun h => sub h,?_,?_,?_,fun h k => enter.inj (r.nj h k),fun h k => leave.inj (r.pj h k),
    fun x h => hs x (sub h),fun x h => ht x (sub h)⟩⟩
  · intro x y h
    exact ((r.up (blocks r x).1).trans (r.up (blocks r x).2)).trans (r.up h)
  · intro x hx
    obtain ⟨v,hv⟩ := r.nxt (leave x) (by simp [hx])
    have hl := r.sub hv
    cases v with
    | enter b => exact ⟨b,hv⟩
    | leave b => simp [know,expanded] at hl
    | middle b =>
      simp [know,expanded] at hl
      subst b
      exact False.elim ((r.up hv).not_ge (r.up (blocks r x).2).le)
  · intro x hx
    obtain ⟨v,hv⟩ := r.pre (enter x) (by simp [hx])
    have hl := r.sub hv
    cases v with
    | leave b => exact ⟨b,hv⟩
    | enter b => simp [know,expanded] at hl
    | middle b =>
      simp [know,expanded] at hl
      subst b
      exact False.elim ((r.up hv).not_ge (r.up (blocks r x).1).le)

lemma unpack [Finite A] (hs : ∀ x, ¬ E x s) (ht : ∀ x, ¬ E t x) (row : Row (know E)) :
    Nonempty (Path E s t) := by
  obtain ⟨a,b,⟨r⟩⟩ := row
  have ha := ends r (enter s) (middle s) (by
    intro y h
    cases y <;> simp [know,expanded,hs] at *; grind)
  have hb := ends r (leave t) (middle t) (by
    intro y h
    cases y <;> simp [know,expanded,ht] at *; grind)
  rcases ha with rfl|rfl <;> rcases hb with e|e <;> try contradiction
  · subst b; exact contract hs ht r
  · subst a; exact contract hs ht (reverse r)

inductive V (n m : ℕ) where
| S (g : Fin (n+1))
| L (g : Fin n)
| R (g : Fin n)
| sep (g : Fin n) (i : Fin (m+1))
| P (g : Fin n) (j : Fin m)
| Q (g : Fin n) (j : Fin m)
| K (j : Fin m)
deriving Fintype

open V

variable {n m : ℕ}
abbrev Wishes (n m : ℕ) := Fin m → Fin n → Bool → Prop
def Sat (W : Wishes n m) := ∃ f : Fin n → Bool, ∀ j, ∃ g, W j g (f g)

def lane (W : Wishes n m) : V n m → V n m → Prop
| S i, L g | S i, R g => i = g.castSucc
| L g, S i | R g, S i => i = g.succ
| L g, sep h i | sep h i, L g => g = h ∧ i = 0
| R g, sep h i | sep h i, R g => g = h ∧ i = Fin.last m
| sep g i, P h j | P h j, sep g i => g = h ∧ i = j.castSucc
| sep g i, Q h j | Q h j, sep g i => g = h ∧ i = j.succ
| P g i, Q h j | Q h j, P g i => g = h ∧ i = j
| P g i, K j | K j, Q g i => i = j ∧ W j g true
| Q g i, K j | K j, P g i => i = j ∧ W j g false
| _,_ => False

abbrev source : V n m := S 0
abbrev sink : V n m := S (Fin.last n)
lemma start (W : Wishes n m) (x) : ¬lane W x source := by
  cases x <;> simp [lane,Fin.ext_iff]
lemma finish (W : Wishes n m) (x) : ¬lane W sink x := by
  cases x <;> simp [lane,Fin.ext_iff] <;> omega

/-- Selected lane set. Each card's chosen guest picks up the detour. -/
inductive Pick (f : Fin n → Bool) (g : Fin m → Fin n) : V n m → V n m → Prop
| sl (i) : f i = true → Pick f g (S i.castSucc) (L i)
| sr (i) : f i = false → Pick f g (S i.castSucc) (R i)
| ls (i) : f i = false → Pick f g (L i) (S i.succ)
| rs (i) : f i = true → Pick f g (R i) (S i.succ)
| left (i) : f i = true → Pick f g (L i) (sep i 0)
| right (i) : f i = false → Pick f g (R i) (sep i (Fin.last m))
| left' (i) : f i = false → Pick f g (sep i 0) (L i)
| right' (i) : f i = true → Pick f g (sep i (Fin.last m)) (R i)
| rp (i j) : f i = true → Pick f g (sep i j.castSucc) (P i j)
| pr (i j) : f i = false → Pick f g (P i j) (sep i j.castSucc)
| qr (i j) : f i = true → Pick f g (Q i j) (sep i j.succ)
| rq (i j) : f i = false → Pick f g (sep i j.succ) (Q i j)
| pq (i j) : f i = true → g j ≠ i → Pick f g (P i j) (Q i j)
| qp (i j) : f i = false → g j ≠ i → Pick f g (Q i j) (P i j)
| pk (i j) : f i = true → g j = i → Pick f g (P i j) (K j)
| kq (i j) : f i = true → g j = i → Pick f g (K j) (Q i j)
| qk (i j) : f i = false → g j = i → Pick f g (Q i j) (K j)
| kp (i j) : f i = false → g j = i → Pick f g (K j) (P i j)

variable {W : Wishes n m} {f : Fin n → Bool} {g : Fin m → Fin n}

lemma Pick.sub (h : ∀ j, W j (g j) (f (g j))) {x y} (k : Pick f g x y) : lane W x y := by
  cases k <;> simp [lane] <;> grind

lemma Pick.nxt (f : Fin n → Bool) (g : Fin m → Fin n) (x : V n m) (hx : x ≠ sink) :
    ∃ y, Pick f g x y := by
  cases x with
  | S i =>
    refine Fin.lastCases ?_ (fun j hj => ?_) i hx
    · exact fun h => False.elim (h rfl)
    cases he : f j with
    | true => exact ⟨_,.sl j he⟩
    | false => exact ⟨_,.sr j he⟩
  | L i =>
    cases he : f i with
    | true => exact ⟨_,.left i he⟩
    | false => exact ⟨_,.ls i he⟩
  | R i =>
    cases he : f i with
    | true => exact ⟨_,.rs i he⟩
    | false => exact ⟨_,.right i he⟩
  | sep i j =>
    cases he : f i with
    | true => exact Fin.lastCases ⟨_,.right' i he⟩ (fun j => ⟨_,.rp i j he⟩) j
    | false => exact Fin.cases ⟨_,.left' i he⟩ (fun j => ⟨_,.rq i j he⟩) j
  | P i j =>
    cases he : f i with
    | true =>
      by_cases eq : g j = i
      · exact ⟨_,.pk i j he eq⟩
      exact ⟨_,.pq i j he eq⟩
    | false => exact ⟨_,.pr i j he⟩
  | Q i j =>
    cases he : f i with
    | true => exact ⟨_,.qr i j he⟩
    | false =>
      by_cases eq : g j = i
      · exact ⟨_,.qk i j he eq⟩
      exact ⟨_,.qp i j he eq⟩
  | K j =>
    cases he : f (g j) with
    | true => exact ⟨_,.kq _ _ he rfl⟩
    | false => exact ⟨_,.kp _ _ he rfl⟩

lemma Pick.pre (f : Fin n → Bool) (g : Fin m → Fin n) (x : V n m) (hx : x ≠ source) :
    ∃ y, Pick f g y x := by
  cases x with
  | S i =>
    refine Fin.cases ?_ (fun j hj => ?_) i hx
    · exact fun h => False.elim (h rfl)
    cases he : f j with
    | true => exact ⟨_,.rs j he⟩
    | false => exact ⟨_,.ls j he⟩
  | L i =>
    cases he : f i with
    | true => exact ⟨_,.sl i he⟩
    | false => exact ⟨_,.left' i he⟩
  | R i =>
    cases he : f i with
    | true => exact ⟨_,.right' i he⟩
    | false => exact ⟨_,.sr i he⟩
  | sep i j =>
    cases he : f i with
    | false => exact Fin.lastCases ⟨_,.right i he⟩ (fun j => ⟨_,.pr i j he⟩) j
    | true => exact Fin.cases ⟨_,.left i he⟩ (fun j => ⟨_,.qr i j he⟩) j
  | P i j =>
    cases he : f i with
    | false =>
      by_cases eq : g j = i
      · exact ⟨_,.kp i j he eq⟩
      exact ⟨_,.qp i j he eq⟩
    | true => exact ⟨_,.rp i j he⟩
  | Q i j =>
    cases he : f i with
    | false => exact ⟨_,.rq i j he⟩
    | true =>
      by_cases eq : g j = i
      · exact ⟨_,.kq i j he eq⟩
      exact ⟨_,.pq i j he eq⟩
  | K j =>
    cases he : f (g j) with
    | true => exact ⟨_,.pk _ _ he rfl⟩
    | false => exact ⟨_,.qk _ _ he rfl⟩

set_option maxHeartbeats 800000 in
lemma Pick.nj {x y z} (a : Pick f g x y) (b : Pick f g x z) : y = z := by
  generalize hx : x = u at b
  cases a <;> cases b <;> simp [Fin.ext_iff] at hx <;> grind [Fin.ext_iff]

set_option maxHeartbeats 800000 in
lemma Pick.pj {x y z} (a : Pick f g y x) (b : Pick f g z x) : y = z := by
  generalize hx : x = u at b
  cases a <;> cases b <;> simp [Fin.ext_iff] at hx <;> grind [Fin.ext_iff]

def base (m : ℕ) {k : ℕ} (i : Fin k) : ℤ := (4*(m:ℤ)+4) * i.val

def ord (f : Fin n → Bool) (i : Fin n) (m : ℕ) (z : ℤ) :=
  base m i + 1 + (if f i then z else 4*(m:ℤ)+2-z)

def index (f : Fin n → Bool) (g : Fin m → Fin n) : V n m → ℤ
| S i => base m i
| L i => ord f i m 0
| R i => ord f i m (4*m+2)
| sep i j => ord f i m (4*j.val+1)
| P i j => ord f i m (4*j.val+2)
| Q i j => ord f i m (4*j.val+4)
| K j => ord f (g j) m (4*j.val+3)

lemma Pick.incr {x y} (a : Pick f g x y) : index f g x < index f g y := by
  cases a <;> simp_all [index,ord,base,mul_add] <;> omega

lemma there (h : Sat W) : Row (know (lane W)) := by
  obtain ⟨f,hf⟩ := h
  choose g hg using hf
  exact pack (s := source) (t := sink)
    ⟨Pick f g,index f g,fun h => Pick.sub hg h,fun h => h.incr,Pick.nxt f g,Pick.pre f g,
      fun h k => h.nj k,fun h k => h.pj k,
      fun x h => start W x (Pick.sub hg h),fun x h => finish W x (Pick.sub hg h)⟩

/-- The two immediate street neighbours of separator i. -/
def before (u : Fin n) (i : Fin (m+1)) : V n m :=
  Fin.cases (L u) (Q u) i

def after (u : Fin n) (i : Fin (m+1)) : V n m :=
  Fin.lastCases (R u) (P u) i

lemma neighbours (u : Fin n) (i : Fin (m+1)) (v : V n m)
    (h : lane W (sep u i) v ∨ lane W v (sep u i)) :
    v = before u i ∨ v = after u i := by
  cases v <;> simp [lane] at h
  all_goals obtain ⟨rfl,rfl⟩ := h
  all_goals simp [before,after]

variable (r : Path (lane W) source sink)

lemma local_order (u : Fin n) (i : Fin (m+1)) :
    (r.step (before u i) (sep u i) ∧ r.step (sep u i) (after u i)) ∨
    (r.step (after u i) (sep u i) ∧ r.step (sep u i) (before u i)) := by
  obtain ⟨x,hx⟩ := r.pre (sep u i) (by simp [source])
  obtain ⟨y,hy⟩ := r.nxt (sep u i) (by simp [sink])
  have ne : x ≠ y := fun e => ((r.up hx).trans (r.up hy)).ne (congrArg r.rank e)
  rcases neighbours u i x (.inr (r.sub hx)) with rfl|rfl <;>
    rcases neighbours u i y (.inl (r.sub hy)) with rfl|rfl <;> tauto

def right (u : Fin n) (i : Fin (m+1)) := r.step (before u i) (sep u i)

lemma split_order (u : Fin n) (j : Fin m) :
    (right r u j.castSucc ∧ r.step (sep u j.castSucc) (P u j) ∨
      ¬right r u j.castSucc ∧ r.step (P u j) (sep u j.castSucc)) ∧
    (right r u j.succ ∧ r.step (Q u j) (sep u j.succ) ∨
      ¬right r u j.succ ∧ r.step (sep u j.succ) (Q u j)) := by
  have l := local_order r u j.castSucc
  have h := local_order r u j.succ
  simp only [after,Fin.lastCases_castSucc] at l
  simp only [before,Fin.cases_succ] at h
  constructor
  · rcases l with l|l
    · exact Or.inl l
    exact Or.inr ⟨fun e => (r.up e).not_ge (r.up l.2).le,l.1⟩
  · unfold right
    simp only [before,Fin.cases_succ]
    rcases h with h|h
    · exact Or.inl ⟨h.1,h.1⟩
    exact Or.inr ⟨fun e => (r.up e).not_ge (r.up h.2).le,h.2⟩

lemma nbP (u : Fin n) (j : Fin m) (x : V n m) (h : r.step (P u j) x ∨ r.step x (P u j)) :
    x = sep u j.castSucc ∨ x = Q u j ∨ x = K j := by
  have t := h.imp r.sub r.sub
  cases x <;> simp [lane] at t ⊢ <;> grind

lemma nbQ (u : Fin n) (j : Fin m) (x : V n m) (h : r.step (Q u j) x ∨ r.step x (Q u j)) :
    x = sep u j.succ ∨ x = P u j ∨ x = K j := by
  have t := h.imp r.sub r.sub
  cases x <;> simp [lane] at t ⊢ <;> grind

/-- Incompatible directions would require the card to have two
predecessors or two successors. -/
lemma same (u : Fin n) (j : Fin m) : right r u j.castSucc ↔ right r u j.succ := by
  obtain ⟨l,h⟩ := split_order r u j
  rcases l with ⟨l,a⟩|⟨l,a⟩ <;> rcases h with ⟨h,b⟩|⟨h,b⟩
  · exact iff_of_true l h
  · obtain ⟨x,hx⟩ := r.nxt (P u j) (by simp [sink])
    obtain ⟨y,hy⟩ := r.nxt (Q u j) (by simp [sink])
    rcases nbP r u j x (.inl hx) with rfl | rfl | rfl
    · exact False.elim ((r.up a).not_ge (r.up hx).le)
    · cases r.pj hx b
    rcases nbQ r u j y (.inl hy) with rfl | rfl | rfl
    · exact False.elim ((r.up b).not_ge (r.up hy).le)
    · cases r.pj hy a
    cases r.pj hx hy
  · obtain ⟨x,hx⟩ := r.pre (P u j) (by simp [source])
    obtain ⟨y,hy⟩ := r.pre (Q u j) (by simp [source])
    rcases nbP r u j x (.inr hx) with rfl | rfl | rfl
    · exact False.elim ((r.up a).not_ge (r.up hx).le)
    · cases r.nj hx b
    rcases nbQ r u j y (.inr hy) with rfl | rfl | rfl
    · exact False.elim ((r.up b).not_ge (r.up hy).le)
    · cases r.nj hy a
    cases r.nj hx hy
  · exact iff_of_false l h

lemma direction (u : Fin n) (i : Fin (m+1)) : right r u 0 ↔ right r u i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => exact ih.trans (same r u j)

lemma back (row : Row (know (lane W))) : Sat W := by
  classical
  obtain ⟨r⟩ := unpack (start W) (finish W) row
  refine ⟨fun u => decide (right r u 0),fun j => ?_⟩
  obtain ⟨x,hx⟩ := r.pre (K j) (by simp [source])
  have h := r.sub hx
  cases x <;> simp [lane] at h
  · rename_i u i
    obtain ⟨rfl,k⟩ := h
    have a : right r u 0 := by
      apply (direction r u i.castSucc).mpr
      rcases (split_order r u i).1 with h|h
      · exact h.1
      cases r.nj hx h.2
    exact ⟨u,by simpa [a] using k⟩
  · rename_i u i
    obtain ⟨rfl,k⟩ := h
    have a : ¬right r u 0 := by
      intro he
      have b := (direction r u i.succ).mp he
      rcases (split_order r u i).2 with h|h
      · cases r.nj hx h.2
      exact h.1 b
    exact ⟨u,by simpa [a] using k⟩

/-- This works even without bounding the number of wishes per card.
Each guest/wish pair is represented by membership in W. -/
theorem certificate (n m : ℕ) (W : Wishes n m) : Row (know (lane W)) ↔ Sat W :=
  ⟨back,there⟩

end Arche.Lessons.Astra.ClaimsHard1.Guests
