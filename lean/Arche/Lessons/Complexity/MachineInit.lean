import Arche.Lessons.Complexity.MachineWord

/-!
# Marking the space first

The programs of `MachineWord` need a register of the right length. A machine that marks `s n`
cells is run first, on work tapes of its own. Then its marks are counted from left to right and
back again, and for each of them a cell is added to the register. So the register gets the length
`2 s n + 1`, and its middle is distinguished. `host` says that a program on the level of words,
started in this way, is carried out by one machine for all inputs, with a bound for the space.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

inductive Phase
  | sim
  | left
  | right
  | back
  | rewind
  | home
  | done
  deriving DecidableEq, Fintype

section
variable (M : TM) (i₀ : M.ι) (mark : M.Γ) {σ Y : Type} (a₀ a₁ : Y)

/-- The work after the simulation: new phase, move on the input tape, symbol in the register, move
on the marked tape, move in the register. -/
noncomputable def plan [DecidableEq M.Γ] : Phase → Sign → M.Γ × Bool → Option Y →
    Phase × Dir × Option Y × Dir × Dir
  | .left, _, (_, true), r => (.left, .S, r, .L, .S)
  | .left, _, (_, false), r => (.right, .S, r, .R, .S)
  | .right, _, (m, true), r =>
    if m = mark then (.right, .S, some a₀, .R, .R) else (.right, .S, r, .R, .S)
  | .right, _, (_, false), _ => (.back, .S, some a₁, .L, .R)
  | .back, _, (m, true), r =>
    if m = mark then (.back, .S, some a₀, .L, .R) else (.back, .S, r, .L, .S)
  | .back, _, (_, false), r => (.rewind, .S, r, .S, .L)
  | .rewind, _, _, some a => (.rewind, .S, some a, .S, .L)
  | .rewind, _, _, none => (.home, .S, none, .S, .R)
  | .home, .left, _, r => (.done, .S, r, .S, .S)
  | .home, _, _, r => (.home, .L, r, .S, .S)
  | _, _, _, r => (.done, .S, r, .S, .S)

abbrev Tape := (M.Γ × Bool) × Option Y

open Classical in
noncomputable def walk : Table (M.ι ⊕ Bool) ((M.Γ × Bool) × Option Y) ((M.Q × Phase) × σ × Bool)
    ((M.Q × Phase) × σ × Bool) :=
  fun k a g k' d g' μ => k'.2 = k.2 ∧
    if k.1.2 = .sim then
      if k.1.1 ∈ M.acc ∪ M.rej then
        k'.1 = (k.1.1, .left) ∧ d = .S ∧
          g' = Sum.elim (fun i => (((g (.inl i)).1.1, true), none)) (fun b => g (.inr b)) ∧
          μ = fun _ => .S
      else ∃ q' g₁ μ₁, M.tr k.1.1 a (fun i => (g (.inl i)).1.1) q' d g₁ μ₁ ∧ k'.1 = (q', .sim) ∧
          g' = Sum.elim (fun i => ((g₁ i, true), none)) (fun b => g (.inr b)) ∧
          μ = Sum.elim μ₁ fun _ => .S
    else
      let F := plan M mark a₀ a₁ k.1.2 a (g (.inl i₀)).1 (g (.inr false)).2
      k'.1 = (k.1.1, F.1) ∧ d = F.2.1 ∧
        g' = Sum.elim (fun i => g (.inl i))
          (fun b => ((M.blank, false), bif b then (g (.inr true)).2 else F.2.2.1)) ∧
        μ = Sum.elim (fun i => if i = i₀ then F.2.2.2.1 else .S)
          (fun b => bif b then .S else F.2.2.2.2)

lemma walk_det (hM : M.Det) : (walk M i₀ mark (σ := σ) a₀ a₁).Det := by
  rintro ⟨⟨q, ph⟩, c⟩ a g ⟨k₁, c₁⟩ d₁ g₁ μ₁ ⟨k₂, c₂⟩ d₂ g₂ μ₂ ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
  dsimp only at e₁ e₂ h₁ h₂
  subst e₁ e₂
  split_ifs at h₁ h₂ with h h'
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₂
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨q₁, u₁, v₁, t₁, rfl, rfl, rfl⟩ := h₁
    obtain ⟨q₂, u₂, v₂, t₂, rfl, rfl, rfl⟩ := h₂
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hM _ h' _ _ _ _ _ _ _ _ _ _ t₁ t₂
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h₂
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The first part of the program. -/
noncomputable def prepare : Code M.ι (M.Γ × Bool) (M.Q × Phase) σ Y :=
  .loop (fun k => k.1.2 ≠ .done) (.atom (walk M i₀ mark a₀ a₁))

variable {M i₀ mark a₀ a₁} {x : List Bool} (c₀ : σ)

abbrev S₀ (M : TM) (σ Y : Type) :=
  Cfg (M.ι ⊕ Bool) ((M.Γ × Bool) × Option Y) ((M.Q × Phase) × σ × Bool)

/-- All heads are within certain bounds. -/
def Bound (A B : ℕ) (u : S₀ M σ Y) : Prop :=
  (∀ i, |u.head (.inl i)| ≤ B) ∧ ∀ b, -1 ≤ u.head (.inr b) ∧ u.head (.inr b) ≤ A

/-- From `s` the first part leads to `t`, always within the bounds. -/
def Leads (x : List Bool) (i₀ : M.ι) (mark : M.Γ) (a₀ a₁ : Y) (A B : ℕ) (s t : S₀ M σ Y) : Prop :=
  Prog.Run (Prog.does x) Cfg.q (prepare M i₀ mark a₀ a₁) s t ∧
    ∀ u, Prog.Vis (Prog.does x) Cfg.q (prepare M i₀ mark a₀ a₁) s u → Bound A B u

lemma Leads.step (hM : M.Det) {A B} {s s' t : S₀ M σ Y} (h : s.q.1.2 ≠ .done) (b : Bound A B s)
    (st : (walk M i₀ mark a₀ a₁).Step x s s') (l : Leads x i₀ mark a₀ a₁ A B s' t) :
    Leads x i₀ mark a₀ a₁ A B s t := by
  refine ⟨Prog.run_loop.mpr (.inl ⟨h, s', st, l.1⟩), fun u hu => ?_⟩
  rcases Prog.vis_loop.mp hu with rfl | ⟨-, e | ⟨s'', st', hu⟩⟩
  · exact b
  · obtain rfl : u = s := e
    exact b
  · obtain rfl := (walk_det M i₀ mark a₀ a₁ hM).step st st'
    exact l.2 u hu

lemma Leads.stop {A B} {s : S₀ M σ Y} (h : s.q.1.2 = .done) (b : Bound A B s) :
    Leads x i₀ mark a₀ a₁ A B s s := by
  refine ⟨Prog.run_loop.mpr (.inr ⟨not_not.mpr h, rfl⟩), fun u hu => ?_⟩
  rcases Prog.vis_loop.mp hu with rfl | ⟨h', -⟩
  · exact b
  · exact absurd h h'

open Classical in
/-- The stores in the phases after the simulation; the head on the marked tape is at `z`. -/
noncomputable def ps (q : M.Q) (ph : Phase) (T : M.ι → ℤ → M.Γ × Bool) (H : M.ι → ℤ) (i₀ : M.ι)
    (z : ℤ) (p : ℕ) (l : List Y) (h : ℤ) : S₀ M σ Y :=
  st (M.blank, false) ⟨(q, ph), fun i z => (T i z, none), Function.update H i₀ z⟩ true c₀ p (cell l)
    h (cell []) 0

variable {c₀} {q : M.Q} {T : M.ι → ℤ → M.Γ × Bool} {H : M.ι → ℤ} {z : ℤ} {p : ℕ}
  {l : List Y} {h : ℤ} {A B : ℕ}

lemma bound_ps {ph} (hH : ∀ i, |H i| ≤ B) (hz : |z| ≤ B) (h₁ : -1 ≤ h) (h₂ : h ≤ A) :
    Bound A B (ps c₀ q ph T H i₀ z p l h) := by
  classical
  constructor
  · intro i
    simp only [ps, st, Sum.elim_inl, Function.update_apply]
    split_ifs
    exacts [hz, hH i]
  · rintro (_ | _)
    · exact ⟨h₁, h₂⟩
    · exact ⟨by change (-1 : ℤ) ≤ 0; decide, by change (0 : ℤ) ≤ A; omega⟩

lemma ps_q {ph} : (ps (M := M) (σ := σ) c₀ q ph T H i₀ z p l h).q.1.2 = ph := rfl

open Classical in
lemma ps_step {ph} (hp : ph ≠ .sim) {F} (hF : plan M mark a₀ a₁ ph (sign x p) (T i₀ z) (cell l h) = F)
    {l' : List Y} (hl : Function.update (cell l) h F.2.2.1 = cell l') :
    (walk M i₀ mark a₀ a₁).Step x (ps c₀ q ph T H i₀ z p l h)
      (ps c₀ q F.1 T H i₀ (z + F.2.2.2.1.int) (shift x p F.2.1) l' (h + F.2.2.2.2.int)) := by
  refine ⟨F.2.1, Sum.elim (fun i => (T i (Function.update H i₀ z i), none))
    (fun b => ((M.blank, false), bif b then cell [] 0 else F.2.2.1)),
    Sum.elim (fun i => if i = i₀ then F.2.2.2.1 else .S) (fun b => bif b then .S else F.2.2.2.2),
    ⟨rfl, ?_⟩, rfl, ?_, ?_⟩
  · have hn : ¬ (ps (M := M) c₀ q ph T H i₀ z p l h).q.1.2 = .sim := hp
    rw [ite_eq_right hn]
    have e : plan M mark a₀ a₁ ph (sign x p) (T i₀ (Function.update H i₀ z i₀)) (cell l h) = F := by
      rw [Function.update_self, hF]
    refine ⟨congrArg (fun F => (q, F.1)) e.symm, congrArg (fun F => F.2.1) e.symm, ?_, ?_⟩
    · exact congrArg (fun F => Sum.elim (fun i => (T i (Function.update H i₀ z i), none))
        (fun b => ((M.blank, false), bif b then cell [] 0 else F.2.2.1))) e.symm
    · exact congrArg (fun F => Sum.elim (fun i => if i = i₀ then F.2.2.2.1 else .S)
        (fun b => bif b then .S else F.2.2.2.2)) e.symm
  · funext i y
    rcases i with i | _ | _
    · exact (congrFun (Function.update_eq_self _ _) y).symm
    · change ((M.blank, false), cell l' y) = Function.update (fun z => ((M.blank, false), cell l z)) h
        ((M.blank, false), F.2.2.1) y
      rw [← hl]
      by_cases e : y = h
      · subst e; simp
      · simp [Function.update_of_ne e]
    · exact (congrFun (Function.update_eq_self _ _) y).symm
  · funext i
    rcases i with i | _ | _
    · change Function.update H i₀ (z + F.2.2.2.1.int) i =
        Function.update H i₀ z i + (if i = i₀ then F.2.2.2.1 else Dir.S).int
      by_cases e : i = i₀
      · subst e; simp
      · simp [e, Dir.int]
    · rfl
    · exact (add_zero _).symm

lemma keep_cell (l : List Y) (h : ℤ) : Function.update (cell l) h (cell l h) = cell l := by simp

lemma home_leads (hM : M.Det) (hH : ∀ i, |H i| ≤ B) (hz : |z| ≤ B) :
    ∀ p, Leads x i₀ mark a₀ a₁ A B (ps c₀ q .home T H i₀ z p l 0)
      (ps c₀ q .done T H i₀ z 0 l 0) := by
  classical
  have b : ∀ ph p, Bound A B (ps c₀ q ph T H i₀ z p l 0) := fun ph p =>
    bound_ps hH hz (by omega) (by omega)
  intro p
  induction p with
  | zero =>
    refine .step hM (by simp [ps_q]) (b _ _) ?_ (.stop rfl (b _ _))
    have := ps_step (x := x) (i₀ := i₀) (mark := mark) (a₀ := a₀) (a₁ := a₁) (c₀ := c₀) (q := q)
      (T := T) (H := H) (z := z) (p := 0) (l := l) (h := 0) (ph := .home) (by simp) rfl
      (keep_cell l 0)
    simpa [sign, plan, Dir.int, shift] using this
  | succ p ih =>
    refine .step hM (by simp [ps_q]) (b _ _) ?_ ih
    have e : plan M mark a₀ a₁ .home (sign x (p + 1)) (T i₀ z) (cell l 0) =
        (.home, .L, cell l 0, .S, .S) := by
      simp only [sign]
      cases x[p]? <;> rfl
    have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (keep_cell l 0)
    simpa [Dir.int, shift] using this

lemma rewind_leads (hM : M.Det) (hH : ∀ i, |H i| ≤ B) (hz : |z| ≤ B) (p : ℕ) (hA : l.length ≤ A) :
    ∀ n ≤ l.length, Leads x i₀ mark a₀ a₁ A B (ps c₀ q .rewind T H i₀ z p l (n - 1))
      (ps c₀ q .done T H i₀ z 0 l 0) := by
  classical
  intro n hn
  induction n with
  | zero =>
    refine .step hM (by simp [ps_q]) (bound_ps hH hz (by omega) (by omega)) ?_
      (home_leads hM hH hz p)
    have e : plan M mark a₀ a₁ .rewind (sign x p) (T i₀ z) (cell l ((0 : ℕ) - 1)) =
        (.home, .S, none, .S, .R) := by
      rw [Nat.cast_zero, zero_sub, cell_neg]; rfl
    have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (l' := l)
      (by simpa using update_neg l)
    simpa [Dir.int, shift] using this
  | succ n ih =>
    refine .step hM (by simp [ps_q]) (bound_ps hH hz (by omega) (by push_cast; omega)) ?_
      (ih (by omega))
    have c : cell l n = some l[n] := by simp [cell, List.getElem?_eq_getElem (by omega : n < l.length)]
    have e : plan M mark a₀ a₁ .rewind (sign x p) (T i₀ z) (cell l ((n + 1 : ℕ) - 1)) =
        (.rewind, .S, some l[n], .S, .L) := by
      rw [show (((n + 1 : ℕ) : ℤ) - 1) = n by push_cast; ring, c]; rfl
    have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (l' := l)
      (by rw [show (((n + 1 : ℕ) : ℤ) - 1) = n by push_cast; ring, ← c]; exact keep_cell l n)
    simpa [Dir.int, shift, sub_eq_add_neg] using this

/-- The number of the marks between two places. -/
noncomputable def marks (T : ℤ → M.Γ × Bool) (mark : M.Γ) (a b : ℤ) : ℕ :=
  open Classical in ((Finset.Ico a b).filter fun z => (T z).1 = mark).card

open Classical in
lemma marks_left {T : ℤ → M.Γ × Bool} {a b : ℤ} (h : a < b) :
    marks T mark a b = (if (T a).1 = mark then 1 else 0) + marks T mark (a + 1) b := by
  have e : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
    ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [marks, e, Finset.filter_insert]
  split_ifs with k
  · rw [Finset.card_insert_of_notMem (by simp), marks]; omega
  · rw [marks]; omega

open Classical in
lemma marks_right {T : ℤ → M.Γ × Bool} {a b : ℤ} (h : a ≤ b) :
    marks T mark a (b + 1) = (if (T b).1 = mark then 1 else 0) + marks T mark a b := by
  have e : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [marks, e, Finset.filter_insert]
  split_ifs with k
  · rw [Finset.card_insert_of_notMem (by simp), marks]; omega
  · rw [marks]; omega

variable {a b : ℤ}

lemma back_leads (hM : M.Det) (hH : ∀ i, |H i| ≤ B) (hT : ∀ z, (T i₀ z).2 = true ↔ a ≤ z ∧ z < b)
    (ha : |a - 1| ≤ B) (hb : |b| ≤ B) (p : ℕ) :
    ∀ (n : ℕ) (l : List Y), a + n ≤ b → l.length + marks (T i₀) mark a (a + n) ≤ A →
      Leads x i₀ mark a₀ a₁ A B (ps c₀ q .back T H i₀ (a + n - 1) p l l.length)
        (ps c₀ q .done T H i₀ (a - 1) 0
          (l ++ List.replicate (marks (T i₀) mark a (a + n)) a₀) 0) := by
  classical
  intro n
  rw [abs_le] at ha hb
  induction n with
  | zero =>
    intro l _ hA
    have m0 : marks (T i₀) mark a (a + (0 : ℕ)) = 0 := by simp [marks]
    rw [m0] at hA ⊢
    simp only [Nat.cast_zero, add_zero, List.replicate_zero, List.append_nil] at hA ⊢
    refine .step hM (by simp [ps_q]) (bound_ps hH (abs_le.mpr ha) (by omega) (by omega)) ?_
      (rewind_leads hM hH (abs_le.mpr ha) p hA l.length le_rfl)
    have f : (T i₀ (a - 1)) = ((T i₀ (a - 1)).1, false) := by
      refine Prod.ext rfl (Bool.eq_false_iff.mpr fun h => ?_)
      have := (hT _).mp h; omega
    have e : plan M mark a₀ a₁ .back (sign x p) (T i₀ (a - 1)) (cell l l.length) =
        (.rewind, .S, none, .S, .L) := by
      rw [f, cell_length]; rfl
    have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (update_blank l)
    simpa [Dir.int, shift, sub_eq_add_neg] using this
  | succ n ih =>
    intro l hb' hA
    push_cast at hb'
    have z : a + (n + 1 : ℕ) - 1 = a + n := by push_cast; ring
    have f : T i₀ (a + n) = ((T i₀ (a + n)).1, true) :=
      Prod.ext rfl ((hT _).mpr ⟨by omega, by omega⟩)
    have mr := marks_right (T := T i₀) (mark := mark) (show a ≤ a + n by omega)
    rw [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring] at hA ⊢
    rw [add_sub_cancel_right]
    have B0 : Bound A B (ps (M := M) c₀ q .back T H i₀ (a + n) p l l.length) :=
      bound_ps hH (abs_le.mpr (by omega)) (by omega) (by omega)
    by_cases k : (T i₀ (a + n)).1 = mark
    · rw [ite_eq_left k] at mr
      rw [mr] at hA ⊢
      have := ih (l ++ [a₀]) (by omega) (by simp; omega)
      rw [List.append_assoc, ← List.replicate_one, List.replicate_append_replicate] at this
      refine .step hM (by simp [ps_q]) B0 ?_ this
      have e : plan M mark a₀ a₁ .back (sign x p) (T i₀ (a + n)) (cell l l.length) =
          (.back, .S, some a₀, .L, .R) := by
        rw [f]; simp only [plan]; rw [ite_eq_left k]
      have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (update_end l a₀)
      simpa [Dir.int, shift, sub_eq_add_neg] using this
    · rw [ite_eq_right k, zero_add] at mr
      rw [mr] at hA ⊢
      refine .step hM (by simp [ps_q]) B0 ?_ (ih l (by omega) hA)
      have e : plan M mark a₀ a₁ .back (sign x p) (T i₀ (a + n)) (cell l l.length) =
          (.back, .S, cell l l.length, .L, .S) := by
        rw [f]; simp only [plan]; rw [ite_eq_right k]
      have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (keep_cell l _)
      simpa [Dir.int, shift, sub_eq_add_neg] using this

lemma right_leads (hM : M.Det) (hH : ∀ i, |H i| ≤ B) (hT : ∀ z, (T i₀ z).2 = true ↔ a ≤ z ∧ z < b)
    (ha : |a - 1| ≤ B) (hb : |b| ≤ B) (hab : a ≤ b) (p : ℕ) :
    ∀ (n : ℕ) (l : List Y), a ≤ b - n →
      l.length + marks (T i₀) mark (b - n) b + 1 + marks (T i₀) mark a b ≤ A →
      Leads x i₀ mark a₀ a₁ A B (ps c₀ q .right T H i₀ (b - n) p l l.length)
        (ps c₀ q .done T H i₀ (a - 1) 0 (l ++ List.replicate (marks (T i₀) mark (b - n) b) a₀ ++
          a₁ :: List.replicate (marks (T i₀) mark a b) a₀) 0) := by
  classical
  intro n
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  induction n with
  | zero =>
    intro l _ hA
    have m0 : marks (T i₀) mark (b - (0 : ℕ)) b = 0 := by simp [marks]
    rw [m0] at hA ⊢
    simp only [Nat.cast_zero, sub_zero, List.replicate_zero, List.append_nil, add_zero] at hA ⊢
    have bl := back_leads (x := x) (mark := mark) (a₀ := a₀) (a₁ := a₁) (c₀ := c₀) (q := q) (A := A)
      hM hH hT ha hb p (b - a).toNat (l ++ [a₁]) (by omega)
      (by rw [show a + ((b - a).toNat : ℤ) = b by omega]; simp; omega)
    rw [show a + ((b - a).toNat : ℤ) = b by omega, List.append_assoc, List.singleton_append] at bl
    refine .step hM (by simp [ps_q]) (bound_ps hH hb (by omega) (by omega)) ?_ bl
    have f : (T i₀ b) = ((T i₀ b).1, false) := by
      refine Prod.ext rfl (Bool.eq_false_iff.mpr fun h => ?_)
      have := (hT _).mp h; omega
    have e : plan M mark a₀ a₁ .right (sign x p) (T i₀ b) (cell l l.length) =
        (.back, .S, some a₁, .L, .R) := by rw [f]; rfl
    have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (update_end l a₁)
    simpa [Dir.int, shift, sub_eq_add_neg] using this
  | succ n ih =>
    intro l h' hA
    push_cast at h'
    have z : b - (n + 1 : ℕ) + 1 = b - n := by push_cast; ring
    have f : T i₀ (b - (n + 1 : ℕ)) = ((T i₀ (b - (n + 1 : ℕ))).1, true) :=
      Prod.ext rfl ((hT _).mpr ⟨by push_cast; omega, by push_cast; omega⟩)
    have ml := marks_left (T := T i₀) (mark := mark) (show b - (n + 1 : ℕ) < b by push_cast; omega)
    rw [z] at ml
    have B0 : Bound A B (ps (M := M) c₀ q .right T H i₀ (b - (n + 1 : ℕ)) p l l.length) :=
      bound_ps hH (abs_le.mpr (by push_cast; omega)) (by omega) (by omega)
    by_cases k : (T i₀ (b - (n + 1 : ℕ))).1 = mark
    · rw [ite_eq_left k] at ml
      rw [ml] at hA ⊢
      have := ih (l ++ [a₀]) (by omega) (by simp; omega)
      rw [List.append_assoc l, ← List.replicate_one, List.replicate_append_replicate] at this
      refine .step hM (by simp [ps_q]) B0 ?_ this
      have e : plan M mark a₀ a₁ .right (sign x p) (T i₀ (b - (n + 1 : ℕ))) (cell l l.length) =
          (.right, .S, some a₀, .R, .R) := by
        rw [f]; simp only [plan]; rw [ite_eq_left k]
      have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (update_end l a₀)
      simp only [Dir.int, z] at this
      simpa [shift] using this
    · rw [ite_eq_right k, zero_add] at ml
      rw [ml] at hA ⊢
      refine .step hM (by simp [ps_q]) B0 ?_ (ih l (by omega) hA)
      have e : plan M mark a₀ a₁ .right (sign x p) (T i₀ (b - (n + 1 : ℕ))) (cell l l.length) =
          (.right, .S, cell l l.length, .R, .S) := by
        rw [f]; simp only [plan]; rw [ite_eq_right k]
      have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (keep_cell l _)
      simp only [Dir.int, z] at this
      simpa [shift] using this

lemma left_leads (hM : M.Det) (hH : ∀ i, |H i| ≤ B) (hT : ∀ z, (T i₀ z).2 = true ↔ a ≤ z ∧ z < b)
    (ha : |a - 1| ≤ B) (hb : |b| ≤ B) (hab : a ≤ b) (p : ℕ)
    (hA : 2 * marks (T i₀) mark a b + 1 ≤ A) : ∀ n : ℕ, a + n ≤ b →
      Leads x i₀ mark a₀ a₁ A B (ps c₀ q .left T H i₀ (a + n - 1) p [] 0)
        (ps c₀ q .done T H i₀ (a - 1) 0 (List.replicate (marks (T i₀) mark a b) a₀ ++
          a₁ :: List.replicate (marks (T i₀) mark a b) a₀) 0) := by
  classical
  intro n
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  induction n with
  | zero =>
    intro _
    have r := right_leads (x := x) (mark := mark) (a₀ := a₀) (a₁ := a₁) (c₀ := c₀) (q := q) (A := A)
      hM hH hT ha hb hab p (b - a).toNat [] (by omega)
      (by rw [show b - ((b - a).toNat : ℤ) = a by omega]; simp; omega)
    rw [show b - ((b - a).toNat : ℤ) = a by omega, List.nil_append] at r
    refine .step hM (by simp [ps_q]) (bound_ps hH (by simpa using ha) (by omega) (by omega)) ?_ r
    have f : (T i₀ (a + (0 : ℕ) - 1)) = ((T i₀ (a + (0 : ℕ) - 1)).1, false) := by
      refine Prod.ext rfl (Bool.eq_false_iff.mpr fun h => ?_)
      have := (hT _).mp h; omega
    have e : plan M mark a₀ a₁ .left (sign x p) (T i₀ (a + (0 : ℕ) - 1)) (cell [] 0) =
        (.right, .S, cell [] 0, .R, .S) := by rw [f]; rfl
    have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (keep_cell [] _)
    simpa [Dir.int, shift] using this
  | succ n ih =>
    intro h'
    push_cast at h'
    have z : a + (n + 1 : ℕ) - 1 = a + n := by push_cast; ring
    rw [z]
    refine .step hM (by simp [ps_q]) (bound_ps hH (abs_le.mpr (by omega)) (by omega) (by omega))
      ?_ (ih (by omega))
    have f : T i₀ (a + n) = ((T i₀ (a + n)).1, true) :=
      Prod.ext rfl ((hT _).mpr ⟨by omega, by omega⟩)
    have e : plan M mark a₀ a₁ .left (sign x p) (T i₀ (a + n)) (cell [] 0) =
        (.left, .S, cell [] 0, .L, .S) := by rw [f]; rfl
    have := ps_step (i₀ := i₀) (c₀ := c₀) (q := q) (H := H) (by simp) e (keep_cell [] _)
    simpa [Dir.int, shift, sub_eq_add_neg] using this

/-- The stores during the simulation; `V` is the set of the cells that the heads have left. -/
def ss (c₀ : σ) (c : M.Conf) (V : M.ι → ℤ → Bool) : S₀ M σ Y :=
  st (M.blank, false) ⟨(c.q, .sim), fun i z => ((c.tape i z, V i z), none), c.head⟩ true c₀ c.p
    (cell []) 0 (cell []) 0

/-- The visited cells form an interval, and everything else is blank. -/
def Seen (S : ℕ) (c : M.Conf) (V : M.ι → ℤ → Bool) (i : M.ι) : Prop :=
  ∃ a b : ℤ, -S < a ∧ b ≤ S ∧ a ≤ c.head i ∧ c.head i < b ∧
    (∀ z, (V i z = true ∨ z = c.head i) ↔ a ≤ z ∧ z < b) ∧ ∀ z, V i z = false → c.tape i z = M.blank

open Classical in
lemma sim_step {c c' : M.Conf} (V) (h : M.Step x c c') :
    (walk M i₀ mark a₀ a₁).Step x (ss (Y := Y) c₀ c V)
      (ss c₀ c' fun i => Function.update (V i) (c.head i) true) := by
  obtain ⟨n, d, g, μ, t, e₁, e₂, e₃⟩ := h
  refine ⟨d, Sum.elim (fun i => ((g i, true), none)) (fun _ => ((M.blank, false), none)),
    Sum.elim μ fun _ => .S, ⟨rfl, ?_⟩, e₁, ?_, ?_⟩
  · have hn : (ss (Y := Y) c₀ c V).q.1.2 = .sim := rfl
    have hq : ¬ (ss (Y := Y) c₀ c V).q.1.1 ∈ M.acc ∪ M.rej := n
    rw [ite_eq_left hn, ite_eq_right hq]
    refine ⟨c'.q, g, μ, t, rfl, ?_, rfl⟩
    congr 1
    funext b
    cases b <;> simp [ss, st, cell]
  · funext i z
    rcases i with i | b
    · simp only [ss, st, Sum.elim_inl, e₂]
      by_cases k : z = c.head i
      · subst k; simp
      · simp [Function.update_of_ne k]
    · cases b <;> exact (congrFun (Function.update_eq_self (0 : ℤ)
        fun z => ((M.blank, false), cell ([] : List Y) z)) z).symm
  · funext i
    rcases i with i | _ | _
    · simp [ss, st, e₃]
    · simp [ss, st, Dir.int]
    · simp [ss, st, Dir.int]

open Classical in
lemma turn_step {c : M.Conf} (V) (h : c.q ∈ M.acc ∪ M.rej) :
    (walk M i₀ mark a₀ a₁).Step x (ss (Y := Y) c₀ c V)
      (ps c₀ c.q .left (fun i z => (c.tape i z, Function.update (V i) (c.head i) true z)) c.head i₀
        (c.head i₀) c.p [] 0) := by
  refine ⟨.S, Sum.elim (fun i => ((c.tape i (c.head i), true), none))
    (fun _ => ((M.blank, false), none)), fun _ => .S, ⟨rfl, ?_⟩, rfl, ?_, ?_⟩
  · have hn : (ss (Y := Y) c₀ c V).q.1.2 = .sim := rfl
    have hq : (ss (Y := Y) c₀ c V).q.1.1 ∈ M.acc ∪ M.rej := h
    rw [ite_eq_left hn, ite_eq_left hq]
    refine ⟨rfl, rfl, ?_, rfl⟩
    congr 1
    funext b
    cases b <;> simp [ss, st, cell]
  · funext i z
    rcases i with i | b
    · simp only [ss, ps, st, Sum.elim_inl]
      by_cases k : z = c.head i
      · subst k; simp
      · simp [Function.update_of_ne k]
    · cases b <;> exact (congrFun (Function.update_eq_self (0 : ℤ)
        fun z => ((M.blank, false), cell ([] : List Y) z)) z).symm
  · funext i
    rcases i with i | _ | _
    · simp [ss, ps, st, Dir.int]
    · simp [ss, ps, st, Dir.int]
    · simp [ss, ps, st, Dir.int]

/-- The first part of the program for one input. -/
lemma sim_leads (hM : M.Det) {S s : ℕ}
    (hs : ∀ f N, M.Comp x f N → ∀ i, ((Finset.range (N + 1)).image fun j => (f j).head i).card ≤ S)
    (hm : mark ≠ M.blank) {e : M.Conf} (he : e.q ∈ M.acc ∪ M.rej)
    (count : {z | e.tape i₀ z = mark}.ncard = s) {c : M.Conf} (path : ReflTransGen (M.Step x) c e) :
    M.Reach x c → ∀ V, Seen S c V i₀ → ∃ T z, Leads x i₀ mark a₀ a₁ (2 * s + 1) S
      (ss c₀ c V) (ps c₀ e.q .done T e.head i₀ z 0
        (List.replicate s a₀ ++ a₁ :: List.replicate s a₀) 0) ∧ (∀ i, |e.head i| ≤ S) ∧ |z| ≤ S := by
  classical
  have near : ∀ c, M.Reach x c → ∀ i, |c.head i| ≤ S := fun c hc i =>
    (TM.head_lt hc i fun f N h => hs f N h i).le
  induction path using ReflTransGen.head_induction_on with
  | refl =>
    rintro hc V ⟨a, b, ha, hb, h₁, h₂, h₃, h₄⟩
    have hT : ∀ z, (Function.update (V i₀) (e.head i₀) true z) = true ↔ a ≤ z ∧ z < b := by
      intro z
      rw [← h₃ z, Function.update_apply]
      split_ifs with k <;> simp [k]
    have cnt : marks (fun z => (e.tape i₀ z, Function.update (V i₀) (e.head i₀) true z)) mark a b =
        s := by
      rw [← count, marks, ← Set.ncard_coe_finset]
      congr 1
      ext z
      simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro k
      refine (h₃ z).mp (.inl ?_)
      by_contra n
      exact hm (k.symm.trans (h₄ z (by simpa using n)))
    refine ⟨fun i z => (e.tape i z, Function.update (V i) (e.head i) true z), a - 1, .step hM (by simp [ss, st]) ⟨near _ hc, ?_⟩ (turn_step V he) ?_,
      near _ hc, abs_le.mpr (by omega)⟩
    · rintro (_ | _) <;> simp [ss, st] <;> omega
    · have := left_leads (x := x) (mark := mark) (a₀ := a₀) (a₁ := a₁) (c₀ := c₀) (q := e.q)
        (H := e.head) (A := 2 * s + 1) (i₀ := i₀) (B := S)
        (T := fun i z => (e.tape i z, Function.update (V i) (e.head i) true z))
        hM (near _ hc) hT (abs_le.mpr (by omega)) (abs_le.mpr (by omega)) (by omega) e.p
        (by rw [cnt]) (e.head i₀ - a + 1).toNat (by omega)
      rw [cnt, show a + ((e.head i₀ - a + 1).toNat : ℤ) - 1 = e.head i₀ by omega] at this
      exact this
  | @head c c' h _ ih =>
    rintro hc V ⟨a, b, ha, hb, h₁, h₂, h₃, h₄⟩
    have hc' := hc.tail h
    have near' := abs_lt.mp (TM.head_lt hc' i₀ fun f N h => hs f N h i₀)
    have mv := abs_le.mp (TM.step_head h i₀)
    obtain ⟨T, z, l, r⟩ := ih hc' (fun i => Function.update (V i) (c.head i) true) (by
      refine ⟨min a (c'.head i₀), max b (c'.head i₀ + 1), by omega, by omega, by omega, by omega,
        fun z => ?_, fun z hz => ?_⟩
      · have := h₃ z
        dsimp only
        rw [Function.update_apply]
        split_ifs with k
        · simp only [true_or, true_iff]; omega
        · simp only [k, or_false] at this
          rw [this]; omega
      · dsimp only at hz
        rw [Function.update_apply] at hz
        split_ifs at hz with k
        obtain ⟨-, d, g, μ, -, -, e₂, -⟩ := h
        rw [e₂]
        simp only [Function.update_of_ne k]
        exact h₄ z hz)
    refine ⟨T, z, .step hM (by simp [ss, st]) ⟨near _ hc, ?_⟩ (sim_step V h) l, r⟩
    rintro (_ | _) <;> simp [ss, st] <;> omega

end

/-- The length of the register does not change. -/
lemma act_length {σ Y : Type} {x : List Bool} (o : Op σ Y) {s t : Words σ Y} (h : o.act x s t) :
    t.w.length = s.w.length := by
  cases o with
  | tick => obtain ⟨q, d, -, rfl⟩ := h; rfl
  | sweep => obtain ⟨q, w, h, rfl⟩ := h; exact h.length
  | push => obtain rfl := h; rfl
  | pop => obtain ⟨v, f, -, h, rfl⟩ := h; exact h

lemma Prog.run_inv {σ A S : Type} {act : A → S → S → Prop} {ct : S → σ} (I : S → Prop)
    (h : ∀ a s t, I s → act a s t → I t) (P : Prog σ A) {s t : S} (hs : I s)
    (r : Prog.Run act ct P s t) : I t := by
  induction P generalizing s t with
  | atom a => exact h a _ _ hs r
  | seq p q hp hq => obtain ⟨u, r, r'⟩ := r; exact hq (hp hs r) r'
  | ite b p q hp hq =>
    rcases r with ⟨-, r⟩ | ⟨-, r⟩
    · exact hp hs r
    · exact hq hs r
  | loop b p hp => exact Prog.loop_inv I (fun s t hs _ r => hp hs r) hs r.1

lemma Prog.vis_inv {σ A S : Type} {act : A → S → S → Prop} {ct : S → σ} (I : S → Prop)
    (h : ∀ a s t, I s → act a s t → I t) (P : Prog σ A) {s t : S} (hs : I s)
    (r : Prog.Vis act ct P s t) : I t := by
  induction P generalizing s t with
  | atom a => obtain rfl := r; exact hs
  | seq p q hp hq =>
    rcases r with r | ⟨u, r, r'⟩
    · exact hp hs r
    · exact hq (Prog.run_inv I h p hs r) r'
  | ite b p q hp hq =>
    rcases r with rfl | ⟨-, r⟩ | ⟨-, r⟩
    · exact hs
    · exact hp hs r
    · exact hq hs r
  | loop b p hp =>
    obtain ⟨u, r, r'⟩ := r
    have := Prog.loop_inv I (fun s t hs _ r => Prog.run_inv I h p hs r) hs r
    rcases r' with rfl | ⟨-, r'⟩
    · exact this
    · exact hp this r'

lemma Prog.run_det {σ A S : Type} {act : A → S → S → Prop} {ct : S → σ} {D : A → Prop}
    (h : ∀ a, D a → ∀ s t t', act a s t → act a s t' → t = t') (P : Prog σ A) (hP : P.All D)
    {s t t' : S} (r : Prog.Run act ct P s t) (r' : Prog.Run act ct P s t') : t = t' := by
  induction P generalizing s t t' with
  | atom a => exact h a hP _ _ _ r r'
  | seq p q hp hq =>
    obtain ⟨u, r, k⟩ := r
    obtain ⟨u', r', k'⟩ := r'
    obtain rfl := hp hP.1 r r'
    exact hq hP.2 k k'
  | ite b p q hp hq =>
    rcases r with ⟨c, r⟩ | ⟨c, r⟩ <;> rcases r' with ⟨c', r'⟩ | ⟨c', r'⟩
    · exact hp hP.1 r r'
    · exact absurd c c'
    · exact absurd c' c
    · exact hq hP.2 r r'
  | loop b p hp =>
    obtain ⟨r, c⟩ := r
    obtain ⟨r', c'⟩ := r'
    have uniq : Relator.RightUnique (fun s t => b (ct s) ∧ Prog.Run act ct p s t) :=
      fun a b c k k' => hp hP k.2 k'.2
    rcases ReflTransGen.total_of_right_unique uniq r r' with k | k
    · rcases ReflTransGen.cases_head k with rfl | ⟨_, k, -⟩
      · rfl
      · exact absurd k.1 c
    · rcases ReflTransGen.cases_head k with rfl | ⟨_, k, -⟩
      · rfl
      · exact absurd k.1 c'

/-- The store on the level of words at the beginning. -/
def start₂ {σ Y : Type} (q₀ : σ) (a₀ a₁ : Y) (s : ℕ) : Words σ Y :=
  ⟨q₀, 0, List.replicate s a₀ ++ a₁ :: List.replicate s a₀, []⟩

/-- If some machine marks `s n` cells in space `C s n`, then each program on the level of words,
started with a register of length `2 s n + 1`, is carried out by one machine. -/
theorem host {s : ℕ → ℕ} {C : ℕ} {M : TM} (marks : M.Marks s) (space : M.InSpace fun n => C * s n)
    {σ Y : Type} [Finite σ] [Finite Y] (a₀ a₁ : Y) (q₀ : σ) (P : Prog σ (Op σ Y)) (ok : σ → Prop) :
    ∃ M' : TM, (P.All Op.Det → M'.Det) ∧ ∀ x : List Bool,
      (M'.Accepts x ↔ ∃ t, Prog.Run (Op.act x) Words.q P (start₂ q₀ a₀ a₁ (s x.length)) t ∧ ok t.q) ∧
      ((∃ t, Prog.Run (Op.act x) Words.q P (start₂ q₀ a₀ a₁ (s x.length)) t) →
        ∃ c, M'.Reach x c ∧ c.q ∈ M'.acc ∪ M'.rej) ∧
      ∀ D, (∀ t, Prog.Vis (Op.act x) Words.q P (start₂ q₀ a₀ a₁ (s x.length)) t ∨
          Prog.Run (Op.act x) Words.q P (start₂ q₀ a₀ a₁ (s x.length)) t → t.v.length ≤ D) →
        ∀ f N, M'.Comp x f N → ∀ i, ((Finset.range (N + 1)).image fun j => (f j).head i).card ≤
          2 * (C * s x.length) + 2 * s x.length + D + 3 := by
  obtain ⟨det, i₀, mark, hm, H⟩ := marks
  have := M.finι; have := M.finQ; have := M.finΓ
  let π : (M.Q × Phase) × σ × Bool → σ := fun k => k.2.1
  let P₁ : Code M.ι (M.Γ × Bool) (M.Q × Phase) σ Y :=
    .seq (prepare M i₀ mark a₀ a₁) (P.bind (Op.code (M.blank, false)) π)
  let M' := P₁.machine ((M.blank, false), none) ((M.start, .sim), q₀, true) fun k => ok k.2.1
  refine ⟨M', ?_, fun x => ?_⟩
  · intro h
    exact Prog.machine_det ⟨walk_det M i₀ mark a₀ a₁ det, Prog.All.bind (fun o ho => ho.code) h⟩
  obtain ⟨e, he, stop, count⟩ := H x
  have space' : ∀ f N, M.Comp x f N → ∀ i,
    ((Finset.range (N + 1)).image fun j => (f j).head i).card ≤ C * s x.length := space x
  generalize C * s x.length = B at space' ⊢
  obtain ⟨T, z, ⟨lead, near⟩, hh, hz⟩ := sim_leads (x := x) (i₀ := i₀) (mark := mark) (a₀ := a₀)
    (a₁ := a₁) (c₀ := q₀) det space' hm stop count he .refl (fun _ _ => false) (by
      refine ⟨0, 1, ?_, ?_, by simp [TM.init], by simp [TM.init], fun z => ?_, fun z _ => rfl⟩
      · have := TM.head_lt (M := M) (x := x) .refl i₀ fun f N h => space' f N h i₀
        simp only [TM.init, abs_zero] at this
        omega
      · have := TM.head_lt (M := M) (x := x) .refl i₀ fun f N h => space' f N h i₀
        simp only [TM.init, abs_zero] at this
        omega
      · simp only [TM.init, Bool.false_eq_true, false_or]; omega)
  set b := start₂ q₀ a₀ a₁ (s x.length) with hb
  have beg : (Prog.begin ((M.blank, false), none) ((M.start, .sim), q₀, true) :
      S₀ M σ Y) = ss q₀ M.init fun _ _ => false := by
    refine Cfg.ext rfl rfl ?_ ?_
    · funext i z
      rcases i with i | _ | _ <;> simp [Prog.begin, ss, st, TM.init, cell]
    · funext i
      rcases i with i | _ | _ <;> simp [Prog.begin, ss, st, TM.init]
  classical
  let r : Rest M.ι ((M.Γ × Bool) × Option Y) (M.Q × Phase) :=
    ⟨(e.q, .done), fun i z => (T i z, none), Function.update e.head i₀ z⟩
  have fin : ps q₀ e.q .done T e.head i₀ z 0
      (List.replicate (s x.length) a₀ ++ a₁ :: List.replicate (s x.length) a₀) 0 =
      enc (M.blank, false) r b := by
    simp only [ps, enc, hb, start₂, r]
    congr
  rw [fin] at lead
  rw [← beg] at lead near
  have rn := Prog.run_bind (T := Op.code (κ := M.ι) (K := M.Q × Phase) (M.blank, false)) (π := π)
    (act := Op.act x) (ct := Words.q) (act' := Prog.does x) (ct' := Cfg.q)
    (e := enc (M.blank, false) r) (fun _ => rfl) (fun o s t => o.run s t) P b
  have vs := Prog.vis_bind (T := Op.code (κ := M.ι) (K := M.Q × Phase) (M.blank, false)) (π := π)
    (act := Op.act x) (ct := Words.q) (act' := Prog.does x) (ct' := Cfg.q)
    (e := enc (M.blank, false) r) (fun _ => rfl) (fun o s t => o.run s t) P b
  have run : ∀ u, Prog.Run (Prog.does x) Cfg.q P₁
      (Prog.begin ((M.blank, false), none) ((M.start, .sim), q₀, true)) u ↔
      ∃ t, Prog.Run (Op.act x) Words.q P b t ∧ u = enc (M.blank, false) r t := by
    intro u
    rw [← rn u]
    constructor
    · rintro ⟨u', h, h'⟩
      rwa [← Prog.run_det (act := Prog.does x) (ct := Cfg.q) (D := Table.Det)
        (fun t ht _ _ _ a b => ht.step a b)
        (prepare M i₀ mark a₀ a₁) (walk_det M i₀ mark a₀ a₁ det) lead h] at h'
    · exact fun h => ⟨_, lead, h⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Prog.machine_accepts]
    constructor
    · rintro ⟨u, h, k⟩
      obtain ⟨t, h', rfl⟩ := (run u).mp h
      exact ⟨t, h', k⟩
    · rintro ⟨t, h, k⟩
      exact ⟨_, (run _).mpr ⟨t, h, rfl⟩, k⟩
  · rintro ⟨t, h⟩
    exact Prog.machine_halts ((run _).mpr ⟨t, h, rfl⟩)
  · intro D hD f N hf i
    have len : ∀ t, Prog.Vis (Op.act x) Words.q P b t ∨ Prog.Run (Op.act x) Words.q P b t →
        t.w.length = 2 * s x.length + 1 := by
      have b0 : b.w.length = 2 * s x.length + 1 := by simp [hb, start₂]; omega
      rintro t (h | h)
      · exact Prog.vis_inv (fun t => t.w.length = 2 * s x.length + 1)
          (fun a s t h k => (act_length a k).trans h) P b0 h
      · exact Prog.run_inv (fun t => t.w.length = 2 * s x.length + 1)
          (fun a s t h k => (act_length a k).trans h) P b0 h
    have rb : ∀ i, |r.head i| ≤ (B : ℕ) := by
      intro i
      simp only [r, Function.update_apply]
      split_ifs
      exacts [hz, hh i]
    have key : ∀ c, M'.Reach x c → -(B : ℕ) - 1 ≤ c.head i ∧
        c.head i < (B + 2 * s x.length + D + 2 : ℕ) := by
      intro c hc
      have nr : ∀ (A B' : ℕ) (u : S₀ M σ Y), Near r A B' u → A ≤ 2 * s x.length + 1 →
          B' ≤ D + 2 * s x.length + 1 → -(B : ℕ) - 1 ≤ u.head i ∧
          u.head i < (B + 2 * s x.length + D + 2 : ℕ) := by
        rintro A B' u ⟨n₁, n₂, n₃⟩ hA hB
        rcases i with i | _ | _
        · have : u.head (.inl i) = r.head i := congrFun n₁ i
          have := abs_le.mp (rb i)
          push_cast at this ⊢
          omega
        · push_cast; omega
        · push_cast; omega
      obtain ⟨u, ⟨-, -, eh⟩, h⟩ := Prog.machine_reach hc
      have eh : c.head i = u.head i := congrFun eh i
      rw [eh]
      rcases h with ⟨-, h⟩ | ⟨-, h | ⟨u', h', h⟩⟩
      · obtain ⟨t, h', rfl⟩ := (run u).mp h
        exact nr _ _ _ (near_enc t) (len t (.inr h')).le (by have := hD t (.inr h'); omega)
      · obtain ⟨n₁, n₂⟩ := near u h
        rcases i with i | b
        · have := abs_le.mp (n₁ i)
          push_cast at this ⊢
          omega
        · have := n₂ b
          push_cast at this ⊢
          omega
      · rw [← Prog.run_det (act := Prog.does x) (ct := Cfg.q) (D := Table.Det)
        (fun t ht _ _ _ a b => ht.step a b)
          (prepare M i₀ mark a₀ a₁) (walk_det M i₀ mark a₀ a₁ det) lead h'] at h
        obtain ⟨t, h₂, rfl | ⟨o, k⟩⟩ := vs u h
        · exact nr _ _ _ (near_enc t) (len t (.inl h₂)).le (by have := hD t (.inl h₂); omega)
        · exact nr _ _ _ (o.vis t u k) (len t (.inl h₂)).le
            (by have := hD t (.inl h₂); have := len t (.inl h₂); omega)
    refine (TM.space_of_bounds hf i _ _ key).trans ?_
    omega

end Arche.Lessons.Complexity.Machine
