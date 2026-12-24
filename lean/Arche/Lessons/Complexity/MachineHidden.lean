import Arche.Lessons.Complexity.MachineOracle

/-!
# The hidden word

Part (b) of the atom logic.complexity.oracles. In polynomial time a machine asks only few of the
`2 ^ n` words of length `n`, and there are only countably many machines with an oracle up to
renaming of tapes, states and symbols.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

namespace OTM

section run
variable (M : OTM) (A : Set (List Bool))

open Classical in
/-- The next configuration, or the same one if the machine has stopped. -/
noncomputable def next (x : List Bool) (c : M.Conf) : M.Conf :=
  if h : ∃ c', M.Step A x c c' then h.choose else c

noncomputable def run (x : List Bool) : ℕ → M.Conf
  | 0 => M.init
  | n + 1 => M.next A x (run x n)

/-- The word that is asked in a configuration, if there is one. -/
def Asked (c : M.Conf) (w : List Bool) : Prop := c.q ∈ M.ask ∧ M.Written (c.tape M.o) w

open Classical in
noncomputable def query (c : M.Conf) : Finset (List Bool) :=
  if h : ∃ w, M.Asked c w then {h.choose} else ∅

variable {M A}

lemma mem_query {c : M.Conf} {w} (h : M.Asked c w) : w ∈ M.query c := by
  have e : ∃ w, M.Asked c w := ⟨w, h⟩
  rw [query, dite_eq_left e, Finset.mem_singleton]
  exact written_unique h.2 e.choose_spec.2

lemma card_query (c : M.Conf) : (M.query c).card ≤ 1 := by
  unfold query; split <;> simp

/-- The next step depends only on the answer to the question. -/
lemma next_congr {B : Set (List Bool)} {x} {c : M.Conf} (h : ∀ w ∈ M.query c, w ∈ A ↔ w ∈ B) :
    M.next A x c = M.next B x c := by
  have : ∀ c', M.Step A x c c' ↔ M.Step B x c c' := by
    intro c'
    refine and_congr_right fun _ => or_congr_right (and_congr_right fun a => ?_)
    have : M.Yes A c ↔ M.Yes B c :=
      ⟨fun ⟨w, hw, k⟩ => ⟨w, (h w (mem_query ⟨a, k⟩)).mp hw, k⟩,
        fun ⟨w, hw, k⟩ => ⟨w, (h w (mem_query ⟨a, k⟩)).mpr hw, k⟩⟩
    have : M.answer A c = M.answer B c := by
      unfold answer; rw [show M.Yes A c = M.Yes B c from propext this]
    rw [this]
  classical
  have key : ∀ p q : M.Conf → Prop, p = q → (if h : ∃ c', p c' then h.choose else c) =
      if h : ∃ c', q c' then h.choose else c := by rintro p _ rfl; rfl
  exact key _ _ (funext fun c' => propext (this c'))

open Classical in
/-- The words that are asked in the first `t` steps. -/
noncomputable def asked (M : OTM) (A : Set (List Bool)) (x : List Bool) (t : ℕ) :
    Finset (List Bool) := (Finset.range t).biUnion fun j => M.query (M.run A x j)

lemma card_asked (x : List Bool) (t : ℕ) : (M.asked A x t).card ≤ t := by
  classical
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ => card_query _).trans ?_)
  simp

/-- The answers stay right if the oracle is changed only at other words. -/
lemma run_congr {B : Set (List Bool)} {x} {t : ℕ} (h : ∀ w ∈ M.asked A x t, w ∈ A ↔ w ∈ B) :
    ∀ j ≤ t, M.run A x j = M.run B x j := by
  classical
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run, run, ← ih (by omega)]
    exact next_congr fun w hw => h w (Finset.mem_biUnion.mpr ⟨j, by simpa using hj, hw⟩)

lemma run_reach (x : List Bool) (t : ℕ) : M.Reach A x (M.run A x t) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rw [run, next]
    split
    · next h => exact ih.tail h.choose_spec
    · exact ih

lemma run_halt {x : List Bool} {t : ℕ} (h : (M.run A x t).q ∈ M.acc ∪ M.rej) :
    ∀ j, M.run A x (t + j) = M.run A x t := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, run, ih, next, dite_eq_right]
    rintro ⟨c, s⟩
    exact s.1 h

/-- With a right time bound acceptance can be read off after `t |x|` steps. -/
lemma accepts_run (det : M.Det) {t : ℕ → ℕ} (time : M.InTime A t) (x : List Bool) :
    M.Accepts A x ↔ (M.run A x (t x.length)).q ∈ M.acc := by
  refine ⟨?_, fun h => ⟨_, run_reach x _, h⟩⟩
  rintro ⟨c, r, h⟩
  obtain ⟨f, N, hf, rfl⟩ := r.comp
  have same : ∀ j ≤ N, M.run A x j = f j := by
    intro j hj
    induction j with
    | zero => exact hf.1.symm
    | succ j ih =>
      have s := hf.2 j (by omega)
      have e : ∃ c', M.Step A x (f j) c' := ⟨_, s⟩
      rw [run, ih (by omega), next, dite_eq_left e]
      exact Det.step det e.choose_spec s
  have := run_halt (M := M) (A := A) (x := x) (t := N) (by rw [same N le_rfl]; exact .inl h)
    (t x.length - N)
  rw [Nat.add_sub_cancel' (time x f N hf), same N le_rfl] at this
  rwa [this]

end run

section copy
variable (M : OTM) {I G Q : Type} (e : M.ι ≃ I) (u : M.Γ ≃ G) (v : M.Q ≃ Q)

/-- The same machine with other names of the tapes, symbols and states. -/
def copy : OTM where
  ι := I
  Q := Q
  Γ := G
  finι := have := M.finι; .of_equiv _ e
  finQ := have := M.finQ; .of_equiv _ v
  finΓ := have := M.finΓ; .of_equiv _ u
  blank := u M.blank
  start := v M.start
  acc := {q | v.symm q ∈ M.acc}
  rej := {q | v.symm q ∈ M.rej}
  disj := Set.disjoint_left.mpr fun _ h k => Set.disjoint_left.mp M.disj h k
  tr q a g q' d g' μ := M.tr (v.symm q) a (fun i => u.symm (g (e i))) (v.symm q') d
    (fun i => u.symm (g' (e i))) (fun i => μ (e i))
  total q h a g := by
    obtain ⟨q', d, g', μ, t⟩ := M.total (v.symm q) h a fun i => u.symm (g (e i))
    exact ⟨v q', d, fun i => u (g' (e.symm i)), fun i => μ (e.symm i), by simpa using t⟩
  o := e M.o
  bit b := u (M.bit b)
  bit_inj := u.injective.comp M.bit_inj
  bit_blank b h := M.bit_blank b (u.injective h)
  ask := {q | v.symm q ∈ M.ask}
  yes q := v (M.yes (v.symm q))
  no q := v (M.no (v.symm q))

variable {M e u v}

/-- The configuration with the old names. -/
def back (c : (M.copy e u v).Conf) : M.Conf :=
  ⟨v.symm c.q, c.p, fun i z => u.symm (c.tape (e i) z), fun i => c.head (e i)⟩

def forth (c : M.Conf) : (M.copy e u v).Conf :=
  ⟨v c.q, c.p, fun i z => u (c.tape (e.symm i) z), fun i => c.head (e.symm i)⟩

lemma back_forth (c : M.Conf) : back (forth (e := e) (u := u) (v := v) c) = c := by
  simp [back, forth]

lemma back_init : back (M.copy e u v).init = M.init := by
  simp [back, TM.init, copy]

variable {A : Set (List Bool)}

lemma back_step {x} {c c' : (M.copy e u v).Conf} (h : (M.copy e u v).Step A x c c') :
    M.Step A x (back c) (back c') := by
  obtain ⟨h, ⟨n, d, g, μ, t, p, q, r⟩ | ⟨n, rfl⟩⟩ := h
  · refine ⟨h, .inl ⟨n, d, fun i => u.symm (g (e i)), fun i => μ (e i), t, p, ?_, ?_⟩⟩
    · funext i z
      simp only [back, q, Function.update_apply]
      split <;> rfl
    · funext i
      simp only [back, r]
  · refine ⟨h, .inr ⟨n, ?_⟩⟩
    have w : ∀ w, (M.copy e u v).Written (c.tape (e M.o)) w ↔
        M.Written (fun z => u.symm (c.tape (e M.o) z)) w := by
      intro w
      simp only [Written, copy, Equiv.symm_apply_eq, ne_eq]
    have y : (M.copy e u v).Yes A c ↔ M.Yes A (back c) :=
      exists_congr fun w' => and_congr_right fun _ => w w'
    refine Cfg.ext ?_ rfl rfl rfl
    change v.symm (answer _ A c) = answer _ A (back c)
    unfold answer
    by_cases k : M.Yes A (back c)
    · rw [ite_eq_left k, ite_eq_left (y.mpr k)]; exact v.symm_apply_apply _
    · rw [ite_eq_right k, ite_eq_right (mt y.mp k)]; exact v.symm_apply_apply _

lemma back_comp {x f N} (h : (M.copy e u v).Comp A x f N) : M.Comp A x (fun j => back (f j)) N :=
  ⟨by simp only [h.1, back_init], fun i hi => back_step (h.2 i hi)⟩

lemma back_reach {x} {c : (M.copy e u v).Conf} (h : (M.copy e u v).Reach A x c) :
    M.Reach A x (back c) := by
  obtain ⟨f, N, hf, rfl⟩ := h.comp
  exact (back_comp hf).reach N le_rfl

lemma copy_time {t} (h : M.InTime A t) : (M.copy e u v).InTime A t :=
  fun x _ N hf => h x _ N (back_comp hf)

lemma copy_det (h : M.Det) : (M.copy e u v).Det := by
  intro q hq a g q₁ d₁ g₁ μ₁ q₂ d₂ g₂ μ₂ t₁ t₂
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h _ hq _ _ _ _ _ _ _ _ _ _ t₁ t₂
  refine ⟨v.symm.injective h₁, h₂, funext fun i => ?_, funext fun i => ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective i
    exact u.symm.injective (congrFun h₃ j)
  · obtain ⟨j, rfl⟩ := e.surjective i
    exact congrFun h₄ j

lemma copy_decides {L} {t} (h : M.Decides A L) (time : M.InTime A t) :
    (M.copy e u v).Decides A L := by
  obtain ⟨det, halt, acc⟩ := h
  have stop : ∀ x, ∃ c, (M.copy e u v).Reach A x c ∧ v.symm c.q ∈ M.acc ∪ M.rej := by
    intro x
    by_contra! no
    have go : ∀ n, ∃ f, (M.copy e u v).Comp A x f n := by
      intro n
      have : ∀ n, ∃ c f, (M.copy e u v).Comp A x f n ∧ f n = c := by
        intro n
        induction n with
        | zero => exact ⟨_, fun _ => (M.copy e u v).init, ⟨rfl, by simp⟩, rfl⟩
        | succ n ih =>
          obtain ⟨c, f, hf, rfl⟩ := ih
          obtain ⟨c', s⟩ := exists_step (M := M.copy e u v) (A := A) (x := x) (c := f n)
            (no _ (hf.reach n le_rfl))
          refine ⟨c', fun i => if i ≤ n then f i else c', ⟨by simp [hf.1], fun i hi => ?_⟩, by simp⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
          · simpa [l.le, Nat.succ_le_of_lt l] using hf.2 i l
          · simpa using s
      obtain ⟨_, f, hf, -⟩ := this n
      exact ⟨f, hf⟩
    obtain ⟨f, hf⟩ := go (t x.length + 1)
    have := copy_time time x f _ hf
    omega
  refine ⟨copy_det det, stop, fun x => ⟨fun ⟨c, r, h⟩ => (acc x).mp ⟨_, back_reach r, h⟩,
    fun h => ?_⟩⟩
  obtain ⟨c, r, h'⟩ := stop x
  refine ⟨c, r, ?_⟩
  obtain ⟨c', r', a⟩ := (acc x).mpr h
  have uniq : Relator.RightUnique (M.Step A x) := fun _ _ _ => Det.step det
  have : back c = c' := by
    rcases ReflTransGen.total_of_right_unique uniq (back_reach r) r' with k | k
    · rcases ReflTransGen.cases_head k with k | ⟨b, s, -⟩
      · exact k
      · exact absurd h' s.1
    · rcases ReflTransGen.cases_head k with k | ⟨b, s, -⟩
      · exact k.symm
      · exact absurd (.inl a) s.1
  change (back c).q ∈ M.acc
  rwa [this]

end copy

/-- The parts of a machine whose tapes, symbols and states are the numbers below `a`, `b`, `c`. -/
abbrev Parts (a b c : ℕ) :=
  (Fin b × Fin c × Set (Fin c) × Set (Fin c)) × Table (Fin a) (Fin b) (Fin c) (Fin c) ×
    Fin a × (Bool → Fin b) × Set (Fin c) × (Fin c → Fin c) × (Fin c → Fin c)

/-- The conditions in the definition of a machine. -/
def Fit {a b c : ℕ} (p : Parts a b c) : Prop :=
  Disjoint p.1.2.2.1 p.1.2.2.2 ∧
  (∀ q, q ∉ p.1.2.2.1 ∪ p.1.2.2.2 → ∀ a g, ∃ q' d g' μ, p.2.1 q a g q' d g' μ) ∧
  Function.Injective p.2.2.2.1 ∧ ∀ i, p.2.2.2.1 i ≠ p.1.1

def build {a b c : ℕ} (p : Parts a b c) (h : Fit p) : OTM where
  ι := Fin a
  Q := Fin c
  Γ := Fin b
  finι := inferInstance
  finQ := inferInstance
  finΓ := inferInstance
  blank := p.1.1
  start := p.1.2.1
  acc := p.1.2.2.1
  rej := p.1.2.2.2
  disj := h.1
  tr := p.2.1
  total := h.2.1
  o := p.2.2.1
  bit := p.2.2.2.1
  bit_inj := h.2.2.1
  bit_blank := h.2.2.2
  ask := p.2.2.2.2.1
  yes := p.2.2.2.2.2.1
  no := p.2.2.2.2.2.2

/-- Each machine has a copy that is built from parts. -/
lemma exists_build (M : OTM) : ∃ (a b c : ℕ) (e : M.ι ≃ Fin a) (u : M.Γ ≃ Fin b) (v : M.Q ≃ Fin c)
    (p : Parts a b c) (h : Fit p), build p h = M.copy e u v := by
  have := M.finι; have := M.finΓ; have := M.finQ
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin M.ι
  obtain ⟨b, ⟨u⟩⟩ := Finite.exists_equiv_fin M.Γ
  obtain ⟨c, ⟨v⟩⟩ := Finite.exists_equiv_fin M.Q
  let N := M.copy e u v
  exact ⟨a, b, c, e, u, v, ((N.blank, N.start, N.acc, N.rej), N.tr, N.o, N.bit, N.ask, N.yes, N.no),
    ⟨N.disj, N.total, N.bit_inj, N.bit_blank⟩, rfl⟩

instance (a b c : ℕ) : Finite (Parts a b c) := by
  have : Finite (Table (Fin a) (Fin b) (Fin c) (Fin c)) := by
    have h₁ : Finite ((Fin a → Fin b) → (Fin a → Dir) → Prop) := inferInstance
    have h₂ : Finite (Fin c → Dir → (Fin a → Fin b) → (Fin a → Dir) → Prop) := inferInstance
    have h₃ : Finite ((Fin a → Fin b) → Fin c → Dir → (Fin a → Fin b) → (Fin a → Dir) → Prop) :=
      inferInstance
    unfold Table; infer_instance
  infer_instance

/-- There are only countably many machines up to the names. -/
lemma countable : ∃ F : ℕ → Option OTM, ∀ M : OTM, ∃ i N, F i = some N ∧
    ∀ (A : Set (List Bool)) L t, M.Decides A L → M.InTime A t → N.Decides A L ∧ N.InTime A t := by
  classical
  obtain ⟨f, hf⟩ : Countable (Σ a b c, Parts a b c) := inferInstance
  let G : (Σ a b c, Parts a b c) → Option OTM := fun s =>
    if h : Fit s.2.2.2 then some (build _ h) else none
  refine ⟨fun i => if h : ∃ s, f s = i then G h.choose else none, fun M => ?_⟩
  obtain ⟨a, b, c, e, u, v, p, h, eq⟩ := exists_build M
  have ex : ∃ s, f s = f ⟨a, b, c, p⟩ := ⟨_, rfl⟩
  refine ⟨f ⟨a, b, c, p⟩, M.copy e u v, ?_,
    fun A L t h time => ⟨copy_decides h time, copy_time time⟩⟩
  simp only [ex, ↓reduceDIte]
  rw [hf ex.choose_spec, ← eq]
  exact dite_eq_left h

end OTM

/-! ### The construction in stages -/

section stages

/-- The question whether there is a word of length `n` in the oracle. -/
def Has (B : Set (List Bool)) (n : ℕ) : Prop := ∃ w ∈ B, w.length = n

/-- An experiment gives an answer for each oracle and each `n`, and for each oracle this answer
depends only on a few words. -/
def Few (T : Set (List Bool) → ℕ → Prop) (t : ℕ → ℕ) : Prop :=
  ∀ B n, ∃ S : Finset (List Bool), S.card ≤ t n ∧
    ∀ C : Set (List Bool), (∀ w ∈ S, w ∈ B ↔ w ∈ C) → (T B n ↔ T C n)

structure Stage where
  B : Set (List Bool)
  limit : ℕ
  bounded : ∀ w ∈ B, w.length ≤ limit

/-- Later words are longer than all words that were put into the oracle or asked. -/
def Stage.Ext (s t : Stage) : Prop := s.limit ≤ t.limit ∧
  ∀ w : List Bool, w.length ≤ s.limit → (w ∈ t.B ↔ w ∈ s.B)

lemma card_words_length (n : ℕ) (S : Finset (List Bool)) (h : S.card < 2 ^ n) :
    ∃ w : List Bool, w.length = n ∧ w ∉ S := by
  by_contra! all
  have inj : Function.Injective fun v : List.Vector Bool n => (⟨v.1, all v.1 v.2⟩ : S) :=
    fun v w e => Subtype.ext (by simpa using congrArg Subtype.val e)
  have := Fintype.card_le_of_injective _ inj
  rw [card_vector, Fintype.card_bool, Fintype.card_coe] at this
  omega

/-- One stage: the experiment gives a wrong answer for a new length. -/
lemma Stage.extend (s : Stage) {T t} (few : Few T t) (h : ∀ l, ∃ n > l, t n < 2 ^ n) :
    ∃ s', s.Ext s' ∧ ∃ n, ∀ C : Set (List Bool),
      (∀ w : List Bool, w.length ≤ s'.limit → (w ∈ C ↔ w ∈ s'.B)) → (T C n ↔ ¬ Has C n) := by
  obtain ⟨n, hn, small⟩ := h s.limit
  obtain ⟨S, card, dep⟩ := few s.B n
  obtain ⟨w, hw, new⟩ := card_words_length n S (card.trans_lt small)
  let L := max n (S.sup List.length)
  have nl : n ≤ L := le_max_left ..
  refine ⟨⟨{u | u ∈ s.B ∨ ¬ T s.B n ∧ u = w}, L, ?_⟩, ⟨hn.le.trans nl, fun u hu => ?_⟩, n,
    fun C keep => ?_⟩
  · rintro u (hu | ⟨-, rfl⟩)
    · exact (s.bounded u hu).trans (hn.le.trans nl)
    · exact hw.le.trans nl
  · refine ⟨fun p => p.resolve_right ?_, .inl⟩
    rintro ⟨-, rfl⟩; omega
  · have same : T s.B n ↔ T C n := by
      refine dep C fun u hu => ?_
      rw [keep u ((Finset.le_sup (f := List.length) hu).trans (le_max_right ..))]
      refine ⟨.inl, fun p => p.resolve_right ?_⟩
      rintro ⟨-, rfl⟩; exact new hu
    rw [← same]
    constructor
    · rintro yes ⟨u, hu, len⟩
      rcases (keep u (len.le.trans nl)).mp hu with old | ⟨no, -⟩
      · have := s.bounded u old; omega
      · exact no yes
    · intro no
      by_contra fail
      exact no ⟨w, (keep w (hw.le.trans nl)).mpr (.inr ⟨fail, rfl⟩), hw⟩

/-- There is an oracle for which each experiment of a list fails. -/
theorem hide (T : ℕ → Set (List Bool) → ℕ → Prop) (t : ℕ → ℕ → ℕ) (few : ∀ i, Few (T i) (t i))
    (h : ∀ i l, ∃ n > l, t i n < 2 ^ n) :
    ∃ B : Set (List Bool), ∀ i, ∃ n, T i B n ↔ ¬ Has B n := by
  choose advance spec using fun i (s : Stage) => s.extend (few i) (h i)
  let S : ℕ → Stage := Nat.rec ⟨∅, 0, by simp⟩ advance
  have step (i : ℕ) : (S i).Ext (S (i + 1)) := (spec i (S i)).1
  have chain (i j : ℕ) (ij : i ≤ j) : (S i).Ext (S j) := by
    induction j, ij using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => Iff.rfl⟩
    | succ j _ ih =>
      exact ⟨ih.1.trans (step j).1, fun u hu =>
        ((step j).2 u (hu.trans ih.1)).trans (ih.2 u hu)⟩
  let B : Set (List Bool) := {u | ∃ j, u ∈ (S j).B}
  have keep (i : ℕ) (u : List Bool) (hu : u.length ≤ (S i).limit) : u ∈ B ↔ u ∈ (S i).B := by
    refine ⟨?_, fun m => ⟨i, m⟩⟩
    rintro ⟨j, m⟩
    rcases le_total i j with l | l
    · exact ((chain i j l).2 u hu).mp m
    · exact ((chain j i l).2 u ((S j).bounded u m)).mpr m
  refine ⟨B, fun i => ?_⟩
  obtain ⟨n, b⟩ := (spec i (S i)).2
  exact ⟨n, b B (keep (i + 1))⟩

end stages

/-- For large `n` a polynomial is smaller than `2 ^ n`. -/
lemma poly_lt (C k l : ℕ) : ∃ n > l, C * (n + 1) ^ k < 2 ^ n := by
  have h : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ k / 2 ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num)
  have h := h.comp (Filter.tendsto_add_atTop_nat 1)
  have pos : (0 : ℝ) < 1 / (2 * (C + 1)) := by positivity
  obtain ⟨n, hn, hl⟩ := ((h.eventually (gt_mem_nhds pos)).and
    (Filter.eventually_gt_atTop l)).exists
  refine ⟨n, hl, ?_⟩
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  have : (C : ℝ) * (n + 1) ^ k < 2 ^ n := by
    rw [pow_succ] at hn
    have : (0 : ℝ) < (n + 1) ^ k := by positivity
    nlinarith
  exact_mod_cast this

/-! ### The guessing machine -/

namespace Guess

inductive State
  | begin | go | ask | acc | rej
  deriving DecidableEq, Fintype

/-- Read `1^n`, write a guessed word of the same length on the oracle tape, and ask. -/
inductive Tr : Table Unit (Option Bool) State State
  | begin a g : Tr .begin a g .go .R g fun _ => .R
  | go b g : Tr .go (.bit true) g .go .R (fun _ => some b) fun _ => .R
  | bad g : Tr .go (.bit false) g .rej .S g fun _ => .S
  | no g : Tr .go .left g .rej .S g fun _ => .S
  | stop g : Tr .go .right g .ask .S g fun _ => .S
  | ask a g : Tr .ask a g .rej .S g fun _ => .S

def machine : OTM where
  ι := Unit
  Q := State
  Γ := Option Bool
  finι := inferInstance
  finQ := inferInstance
  finΓ := inferInstance
  blank := none
  start := .begin
  acc := {.acc}
  rej := {.rej}
  disj := by simp
  tr := Tr
  total := by
    rintro (_ | _ | _ | _ | _) h a g
    · exact ⟨_, _, _, _, .begin a g⟩
    · rcases a with _ | _ | (_ | _)
      · exact ⟨_, _, _, _, .no g⟩
      · exact ⟨_, _, _, _, .stop g⟩
      · exact ⟨_, _, _, _, .bad g⟩
      · exact ⟨_, _, _, _, .go true g⟩
    · exact ⟨_, _, _, _, .ask a g⟩
    · simp at h
    · simp at h
  o := ()
  bit := some
  bit_inj := Option.some_injective _
  bit_blank := by simp
  ask := {.ask}
  yes _ := .acc
  no _ := .rej

variable {B : Set (List Bool)} {x : List Bool}

/-- The word `w` is written in the cells `1, …, |w|`, and all other cells are empty. -/
def Tape (T : ℤ → Option Bool) (w : List Bool) : Prop :=
  ∀ z : ℤ, T z = if 1 ≤ z then w[(z - 1).toNat]? else none

lemma Tape.written {T : ℤ → Option Bool} {w : List Bool} (h : Tape T w) : machine.Written T w := by
  refine ⟨fun i hi => ?_, fun b => ?_⟩
  · rw [h, ite_eq_left (by omega)]; simp [machine, hi]
  · rw [h, ite_eq_left (by omega)]; simp [machine]

lemma Tape.snoc {T : ℤ → Option Bool} {w : List Bool} (h : Tape T w) (b : Bool) :
    Tape (Function.update T (w.length + 1) (some b)) (w ++ [b]) := by
  intro z
  rw [Function.update_apply]
  split
  · next e => subst e; rw [ite_eq_left (by omega)]; simp
  · next e =>
    rw [h]
    split
    · rcases lt_or_ge (z - 1).toNat w.length with l | l
      · rw [List.getElem?_append_left l]
      · rw [List.getElem?_eq_none l, List.getElem?_eq_none (by simp; omega)]
    · rfl

/-- What is true at each time. -/
def Inv (B : Set (List Bool)) (x : List Bool) (c : machine.Conf) : Prop :=
  match c.q with
  | .begin => c = machine.init
  | .go => ∃ w : List Bool, w.length ≤ x.length ∧ c.p = w.length + 1 ∧ c.head () = w.length + 1 ∧
      Tape (c.tape ()) w ∧ x.take w.length = List.replicate w.length true
  | .ask => ∃ w : List Bool, w.length = x.length ∧ Tape (c.tape ()) w ∧
      x = List.replicate x.length true
  | .acc => x = List.replicate x.length true ∧ Has B x.length
  | .rej => True

lemma sign_end {j : ℕ} (hj : j ≤ x.length) (h : sign x (j + 1) = .right) : j = x.length := by
  by_contra ne
  have : j < x.length := by omega
  simp [sign, this] at h

lemma sign_bit {j : ℕ} {b} (h : sign x (j + 1) = .bit b) : ∃ h : j < x.length, x[j] = b := by
  by_cases l : j < x.length
  · exact ⟨l, by simpa [sign, l] using h⟩
  · simp [sign, List.getElem?_eq_none (not_lt.mp l)] at h

lemma inv_step {c c' : machine.Conf} (h : Inv B x c) (s : machine.Step B x c c') : Inv B x c' := by
  obtain ⟨q, p, T, H⟩ := c
  obtain ⟨q', p', T', H'⟩ := c'
  obtain ⟨-, ⟨n, d, g, μ, t, hp, hT, hH⟩ | ⟨n, e⟩⟩ := s
  · simp only [machine] at t hp hT hH n
    generalize ha : sign x p = a at t
    generalize hg : (fun i => T i (H i)) = g₀ at t
    cases t with
    | begin =>
      obtain ⟨-, rfl, rfl, rfl⟩ := (Cfg.mk.injEq ..).mp h
      subst hp hT hH hg
      refine ⟨[], by simp, by simp [shift], by simp [Dir.int], fun z => ?_, by simp⟩
      simp [machine]
    | go b =>
      obtain ⟨w, len, rfl, hH₀, hw, all⟩ := h
      obtain ⟨l, e⟩ := sign_bit ha
      simp only at hH₀ hw
      subst hp hT hH
      refine ⟨w ++ [b], by simpa using l, by simp [shift]; omega, by simp [hH₀, Dir.int], ?_, ?_⟩
      · simpa only [hH₀] using hw.snoc b
      · rw [List.length_append, List.length_singleton, List.take_add_one, all,
          List.getElem?_eq_getElem l, e, List.replicate_add]
        rfl
    | bad => trivial
    | no => trivial
    | stop =>
      obtain ⟨w, len, rfl, hH₀, hw, all⟩ := h
      have e := sign_end len ha
      subst hT hg
      refine ⟨w, e, ?_, ?_⟩
      · have : Function.update (T ()) (H ()) (T () (H ())) = T () := Function.update_eq_self _ _
        exact (congrArg (fun T => Tape T w) this).mpr hw
      · rwa [e, List.take_length] at all
    | ask => trivial
  · obtain rfl : q = .ask := n
    obtain ⟨w, len, hw, all⟩ := h
    by_cases y : machine.Yes B ⟨State.ask, p, T, H⟩
    · obtain rfl : q' = .acc := (congrArg Cfg.q e).trans (ite_eq_left y)
      obtain ⟨u, hu, k⟩ := y
      exact ⟨all, u, hu, (congrArg List.length (OTM.written_unique k hw.written)).trans len⟩
    · obtain rfl : q' = .rej := (congrArg Cfg.q e).trans (ite_eq_right y)
      trivial

lemma inv_reach {c : machine.Conf} (h : machine.Reach B x c) : Inv B x c := by
  induction h with
  | refl => rfl
  | tail _ s ih => exact inv_step ih s

/-- The problem of the prose: the words `1^n` for which the oracle has a word of length `n`. -/
def problem (B : Set (List Bool)) : Set (List Bool) :=
  {x | x = List.replicate x.length true ∧ Has B x.length}

lemma accepts : machine.AcceptsSet B (problem B) := by
  intro x
  constructor
  · rintro ⟨c, r, h⟩
    have := inv_reach r
    rwa [Inv, show c.q = .acc from h] at this
  · rintro ⟨all, w, hw, len⟩
    have go : ∀ j ≤ x.length, ∃ T, Tape T (w.take j) ∧
        machine.Reach B x ⟨.go, j + 1, fun _ => T, fun _ => j + 1⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨fun _ => none, fun z => by simp, .single ⟨(by rintro (h | h) <;> cases h), .inl
          ⟨(by intro h; cases h), _, _, _, .begin _ _, ?_, ?_, ?_⟩⟩⟩
        · simp [shift, TM.init]
        · simp [TM.init, machine]
        · simp [TM.init, machine, Dir.int]
      | succ j ih =>
        intro hj
        obtain ⟨T, hT, r⟩ := ih (by omega)
        have hj' : j < w.length := by omega
        have e : w.take (j + 1) = w.take j ++ [w[j]] := by simp
        have := hT.snoc w[j]
        rw [← e, List.length_take, min_eq_left hj'.le] at this
        refine ⟨_, this, r.tail ⟨(by rintro (h | h) <;> cases h), .inl ⟨(by intro h; cases h), .R, _, fun _ => .R,
          ?_, ?_, rfl, ?_⟩⟩⟩
        · have : sign x (j + 1) = .bit true := by
            have : x[j] = true := by
              have := List.getElem_of_eq all hj
              simpa using this
            simp [sign, show j < x.length from hj, this]
          simp only [this]
          exact .go w[j] _
        · simp [shift]; omega
        · funext _; simp [Dir.int]
    obtain ⟨T, hT, r⟩ := go _ le_rfl
    rw [← len, List.take_length] at hT
    have r := r.tail (c := ⟨.ask, x.length + 1, fun _ => T, fun _ => x.length + 1⟩)
      ⟨(by rintro (h | h) <;> cases h), .inl ⟨(by intro h; cases h), .S, _, fun _ => .S, by
        simp only [sign, List.getElem?_length, Option.elim]; exact .stop _, rfl,
        funext fun _ => (Function.update_eq_self _ _).symm, by simp [Dir.int]⟩⟩
    exact ⟨_, r.tail ⟨(by rintro (h | h) <;> cases h), .inr ⟨rfl, rfl⟩⟩, ite_eq_left ⟨w, hw, hT.written⟩⟩

/-- The steps that are left. -/
def left (x : List Bool) (c : machine.Conf) : ℕ :=
  match c.q with
  | .begin => x.length + 4
  | .go => x.length + 1 - c.p + 2
  | .ask => 1
  | _ => 0

lemma left_step {c c' : machine.Conf} (h : Inv B x c) (s : machine.Step B x c c') :
    left x c' < left x c := by
  obtain ⟨q, p, T, H⟩ := c
  obtain ⟨q', p', T', H'⟩ := c'
  obtain ⟨-, ⟨n, d, g, μ, t, hp, hT, hH⟩ | ⟨n, e⟩⟩ := s
  · simp only [machine] at t hp hT hH n
    generalize ha : sign x p = a at t
    generalize hg : (fun i => T i (H i)) = g₀ at t
    cases t with
    | begin =>
      obtain ⟨-, rfl, rfl, rfl⟩ := (Cfg.mk.injEq ..).mp h
      subst hp
      simp only [left]; omega
    | go b =>
      obtain ⟨w, len, rfl, -⟩ := h
      obtain ⟨l, e⟩ := sign_bit ha
      subst hp
      simp only [left, shift]; omega
    | bad => simp only [left]; omega
    | no => simp only [left]; omega
    | stop => simp only [left]; omega
    | ask => simp only [left]; omega
  · obtain rfl : q = .ask := n
    by_cases y : machine.Yes B ⟨State.ask, p, T, H⟩
    · obtain rfl : q' = .acc := (congrArg Cfg.q e).trans (ite_eq_left y)
      simp [left]
    · obtain rfl : q' = .rej := (congrArg Cfg.q e).trans (ite_eq_right y)
      simp [left]

lemma in_NP (B : Set (List Bool)) : problem B ∈ NP B := by
  refine ⟨machine, 4, 1, accepts, fun x f N hf => ?_⟩
  have := OTM.time_of_measure (left x) (fun c c' r s => left_step (inv_reach r) s) hf
  refine this.trans ?_
  change x.length + 4 ≤ 4 * (x.length + 1) ^ 1
  rw [pow_one]
  omega

end Guess

/-- Part (b): for some oracle the two classes are different. -/
theorem hidden : ∃ B : Set (List Bool), P B ≠ NP B := by
  obtain ⟨F, hF⟩ := OTM.countable
  let T : ℕ → Set (List Bool) → ℕ → Prop := fun i B n =>
    match F i.unpair.1 with
    | some M => (M.run B (List.replicate n true)
        (i.unpair.2.unpair.1 * (n + 1) ^ i.unpair.2.unpair.2)).q ∈ M.acc
    | none => False
  obtain ⟨B, hB⟩ := hide T (fun i n => i.unpair.2.unpair.1 * (n + 1) ^ i.unpair.2.unpair.2) (by
    intro i B n
    simp only [T]
    cases F i.unpair.1 with
    | none => exact ⟨∅, by simp, by simp⟩
    | some M =>
      exact ⟨M.asked B (List.replicate n true) _, OTM.card_asked _ _, fun C h => by
        simp only [OTM.run_congr h _ le_rfl]⟩) fun i l => poly_lt _ _ l
  refine ⟨B, fun e => ?_⟩
  have := Guess.in_NP B
  rw [← e] at this
  obtain ⟨M, C, k, dec, time⟩ := this
  obtain ⟨i, N, hi, h⟩ := hF M
  obtain ⟨dec, time⟩ := h B _ _ dec time
  obtain ⟨n, hn⟩ := hB (Nat.pair i (Nat.pair C k))
  simp only [T, Nat.unpair_pair, hi] at hn
  have := OTM.accepts_run dec.1 time (List.replicate n true)
  rw [dec.2.2, List.length_replicate, hn] at this
  simp only [Guess.problem, Set.mem_ofPred_eq, List.length_replicate, true_and] at this
  exact (iff_not_self this)

end Arche.Lessons.Complexity.Machine
