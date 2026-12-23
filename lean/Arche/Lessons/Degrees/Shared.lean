import Mathlib.Computability.Halting
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-!
Programs with an oracle, for the folder Degrees.

An oracle program is an ordinary program (`Nat.Partrec.Code`) that holds a dialogue with the
oracle.  It is run on the input together with the list of the answers received so far (the newest
first).  An even value `2 * n` is the question "is `n` in the set?", an odd value `2 * y + 1`
stops the computation with the value `y`.
-/

namespace Arche.Lessons.Degrees.Shared
open Nat.Partrec (Code)
open Nat.Partrec.Code Encodable

/-- The `e`-th program. -/
def code (e : ℕ) : Code := Denumerable.ofNat Code e

/-- Input and answers, as one number. -/
def cell (x : ℕ) (l : List Bool) : ℕ := Nat.pair x (encode l)

/-- `Computes a e x l y`: with the oracle `a` the program `e` on the input `x`, after the answers
`l`, asks finitely many further questions and stops with the value `y`. -/
inductive Computes (a : ℕ → Bool) (e x : ℕ) : List Bool → ℕ → Prop
  | halt {l y} : 2 * y + 1 ∈ (code e).eval (cell x l) → Computes a e x l y
  | ask {l n y} : 2 * n ∈ (code e).eval (cell x l) → Computes a e x (a n :: l) y →
      Computes a e x l y

theorem Computes.unique {a : ℕ → Bool} {e x l y z} (h : Computes a e x l y)
    (k : Computes a e x l z) : y = z := by
  induction h with
  | halt h =>
    cases k with
    | halt k => have := Part.mem_unique h k; omega
    | ask k _ => have := Part.mem_unique h k; omega
  | ask h _ ih =>
    cases k with
    | halt k => have := Part.mem_unique h k; omega
    | ask k k' =>
      have := Part.mem_unique h k
      obtain rfl : _ = _ := Nat.eq_of_mul_eq_mul_left two_pos this
      exact ih k'

/-- The partial function `φ_e^a`. -/
noncomputable def φ (a : ℕ → Bool) (e x : ℕ) : Part ℕ :=
  ⟨∃ y, Computes a e x [] y, fun h => h.choose⟩

theorem mem_φ {a : ℕ → Bool} {e x y : ℕ} : y ∈ φ a e x ↔ Computes a e x [] y := by
  constructor
  · rintro ⟨h, rfl⟩; exact h.choose_spec
  · intro h; exact ⟨⟨y, h⟩, (Exists.choose_spec (⟨y, h⟩ : ∃ y, Computes a e x [] y)).unique h⟩

/-! ### The computation with a finite table of answers -/

/-- One move with the table `σ`: the ordinary program gets `|σ|` steps, and only questions about
numbers less than `|σ|` are answered. -/
def move (σ : List Bool) (e x : ℕ) : ℕ ⊕ List Bool → Option (ℕ ⊕ List Bool)
  | .inl y => some (.inl y)
  | .inr l => (evaln σ.length (code e) (cell x l)).bind fun m =>
      if m % 2 = 1 then some (.inl (m / 2)) else (σ[m / 2]?).map fun b => .inr (b :: l)

/-- The situation after `t` moves. -/
def moves (σ : List Bool) (e x t : ℕ) : Option (ℕ ⊕ List Bool) :=
  Nat.rec (some (.inr [])) (fun _ s => s.bind (move σ e x)) t

/-- `φ_e^σ(x)`: the program stops within `|σ|` steps, asks only about numbers less than `|σ|` and
gets the answers of `σ`. -/
def φs (σ : List Bool) (e x : ℕ) : Option ℕ :=
  (moves σ e x σ.length).bind fun s => s.casesOn some (fun _ => none)

theorem moves_succ (σ : List Bool) (e x t : ℕ) :
    moves σ e x (t + 1) = (moves σ e x t).bind (move σ e x) := rfl

theorem move_mono {σ τ : List Bool} (h : σ <+: τ) {e x s s'} (k : move σ e x s = some s') :
    move τ e x s = some s' := by
  cases s with
  | inl y => exact k
  | inr l =>
    simp only [move, Option.bind_eq_some_iff] at k ⊢
    obtain ⟨m, hm, k⟩ := k
    refine ⟨m, evaln_mono h.length_le hm, ?_⟩
    split_ifs with c
    · simpa [c] using k
    · simp only [c, ite_false, Option.map_eq_some_iff] at k ⊢
      obtain ⟨b, hb, k⟩ := k
      refine ⟨b, ?_, k⟩
      obtain ⟨r, rfl⟩ := h
      exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1 ▸ hb

theorem moves_mono {σ τ : List Bool} (h : σ <+: τ) {e x t s} (k : moves σ e x t = some s) :
    moves τ e x t = some s := by
  induction t generalizing s with
  | zero => exact k
  | succ t ih =>
    rw [moves_succ, Option.bind_eq_some_iff] at k ⊢
    obtain ⟨r, hr, k⟩ := k
    exact ⟨r, ih hr, move_mono h k⟩

theorem moves_stay {σ : List Bool} {e x t u y} (k : moves σ e x t = some (.inl y)) (h : t ≤ u) :
    moves σ e x u = some (.inl y) := by
  induction h with
  | refl => exact k
  | step _ ih => rw [moves_succ, ih]; rfl

theorem φs_eq {σ : List Bool} {e x y} :
    φs σ e x = some y ↔ moves σ e x σ.length = some (.inl y) := by
  unfold φs
  rcases moves σ e x σ.length with _ | (z | l) <;> simp

theorem φs_mono {σ τ : List Bool} (h : σ <+: τ) {e x y} (k : φs σ e x = some y) :
    φs τ e x = some y :=
  φs_eq.2 (moves_stay (moves_mono h (φs_eq.1 k)) h.length_le)

/-- The beginning of length `k` of the oracle. -/
def pre (a : ℕ → Bool) (k : ℕ) : List Bool := (List.range k).map a

@[simp] theorem pre_length (a : ℕ → Bool) (k : ℕ) : (pre a k).length = k := by simp [pre]

theorem pre_succ (a : ℕ → Bool) (k : ℕ) : pre a (k + 1) = pre a k ++ [a k] := by
  simp [pre, List.range_succ]

theorem pre_mono (a : ℕ → Bool) {j k : ℕ} (h : j ≤ k) : pre a j <+: pre a k := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => rw [pre_succ]; exact ih.trans (List.prefix_append _ _)

theorem pre_get (a : ℕ → Bool) {n k : ℕ} (h : n < k) : (pre a k)[n]? = some (a n) := by
  simp [pre, h]

theorem pre_get_eq {a : ℕ → Bool} {n k : ℕ} {b} (h : (pre a k)[n]? = some b) :
    n < k ∧ a n = b := by
  have hn : n < k := by simpa using (List.getElem?_eq_some_iff.1 h).1
  exact ⟨hn, by simpa [pre_get a hn] using h⟩

/-- A sequence that begins with `σ`. -/
theorem prefix_pre {a : ℕ → Bool} {σ : List Bool} (h : σ = pre a σ.length) {k : ℕ}
    (hk : σ.length ≤ k) : σ <+: pre a k := by
  have := pre_mono a hk
  rwa [← h] at this

theorem moves_sound {a : ℕ → Bool} {k e x t : ℕ} :
    (∀ y, moves (pre a k) e x t = some (.inl y) → Computes a e x [] y) ∧
    (∀ l, moves (pre a k) e x t = some (.inr l) → ∀ y, Computes a e x l y →
      Computes a e x [] y) := by
  induction t with
  | zero =>
    refine ⟨fun y h => by simp [moves] at h, fun l h y k => ?_⟩
    have : l = [] := by simpa [moves, eq_comm] using h
    exact this ▸ k
  | succ t ih =>
    constructor
    · intro y h
      rw [moves_succ, Option.bind_eq_some_iff] at h
      obtain ⟨s, hs, h⟩ := h
      cases s with
      | inl z =>
        have : z = y := by simpa [move] using h
        exact this ▸ ih.1 z hs
      | inr l =>
        simp only [move, Option.bind_eq_some_iff] at h
        obtain ⟨m, hm, h⟩ := h
        split_ifs at h with c
        · have : m / 2 = y := by simpa using h
          refine ih.2 l hs y (.halt ?_)
          have e2 : 2 * y + 1 = m := by omega
          exact e2 ▸ evaln_sound hm
        · simp at h
    · intro l' h y ky
      rw [moves_succ, Option.bind_eq_some_iff] at h
      obtain ⟨s, hs, h⟩ := h
      cases s with
      | inl z => simp [move] at h
      | inr l =>
        simp only [move, Option.bind_eq_some_iff] at h
        obtain ⟨m, hm, h⟩ := h
        split_ifs at h with c
        · simp at h
        · obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨-, rfl⟩ := pre_get_eq hb
          have hl : a (m / 2) :: l = l' := by simpa using h
          subst hl
          refine ih.2 l hs y (.ask (n := m / 2) ?_ ky)
          have e2 : 2 * (m / 2) = m := by omega
          exact e2.symm ▸ evaln_sound hm

theorem moves_complete {a : ℕ → Bool} {e x : ℕ} {l y} (h : Computes a e x l y) :
    ∀ k t, moves (pre a k) e x t = some (.inr l) →
      ∃ k t, moves (pre a k) e x t = some (.inl y) := by
  induction h with
  | @halt l y h =>
    intro k t hk
    obtain ⟨j, hj⟩ := evaln_complete.1 h
    refine ⟨max k j, t + 1, ?_⟩
    rw [moves_succ, moves_mono (pre_mono a (le_max_left k j)) hk]
    have := evaln_mono (le_max_right k j) hj
    simp only [Option.bind_some, move, pre_length, Option.mem_def.1 this]
    simp [Nat.add_mod, Nat.add_div]
  | @ask l n y h _ ih =>
    intro k t hk
    obtain ⟨j, hj⟩ := evaln_complete.1 h
    refine ih (max (max k j) (n + 1)) (t + 1) ?_
    rw [moves_succ, moves_mono (pre_mono a ((le_max_left k j).trans (le_max_left _ _))) hk]
    have := evaln_mono ((le_max_right k j).trans (le_max_left _ (n + 1))) hj
    simp only [Option.bind_some, move, pre_length, Option.mem_def.1 this]
    rw [ite_eq_right (by omega), Nat.mul_div_cancel_left n two_pos,
      pre_get a (show n < max (max k j) (n + 1) by omega)]
    rfl

/-- The use principle: a finished computation needs only a beginning of the oracle. -/
theorem use {a : ℕ → Bool} {e x y : ℕ} : y ∈ φ a e x ↔ ∃ k, φs (pre a k) e x = some y := by
  rw [mem_φ]
  constructor
  · intro h
    obtain ⟨k, t, hk⟩ := moves_complete h 0 0 rfl
    refine ⟨max k t, φs_eq.2 ?_⟩
    rw [pre_length]
    exact moves_stay (moves_mono (pre_mono a (le_max_left k t)) hk) (le_max_right k t)
  · rintro ⟨k, h⟩
    exact moves_sound.1 y (φs_eq.1 h)

/-! ### Decidability -/

theorem primrec_code : Primrec code := Primrec.ofNat Code

theorem primrec_move : Primrec fun p : (List Bool × ℕ × ℕ) × (ℕ ⊕ List Bool) =>
    move p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have h1 : Primrec₂ fun (_ : (List Bool × ℕ × ℕ) × (ℕ ⊕ List Bool)) (y : ℕ) =>
      (some (.inl y) : Option (ℕ ⊕ List Bool)) :=
    (Primrec.option_some.comp (Primrec.sumInl.comp Primrec.snd)).to₂
  have hev : Primrec fun q : ((List Bool × ℕ × ℕ) × (ℕ ⊕ List Bool)) × List Bool =>
      evaln q.1.1.1.length (code q.1.1.2.1) (cell q.1.1.2.2 q.2) := by
    have h11 := Primrec.fst.comp (Primrec.fst (α := (List Bool × ℕ × ℕ) × (ℕ ⊕ List Bool))
      (β := List Bool))
    exact primrec_evaln.comp (((Primrec.list_length.comp (Primrec.fst.comp h11)).pair
      (primrec_code.comp (Primrec.fst.comp (Primrec.snd.comp h11)))).pair
      (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.snd.comp h11))
        (Primrec.encode.comp Primrec.snd)))
  have hin : Primrec₂ fun (q : ((List Bool × ℕ × ℕ) × (ℕ ⊕ List Bool)) × List Bool) (m : ℕ) =>
      if m % 2 = 1 then some (Sum.inl (m / 2)) else
        ((q.1.1.1)[m / 2]?).map fun b => (Sum.inr (b :: q.2) : ℕ ⊕ List Bool) := by
    have hdiv : Primrec fun r : (((List Bool × ℕ × ℕ) × (ℕ ⊕ List Bool)) × List Bool) × ℕ =>
        r.2 / 2 := Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
    refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
      (Primrec.const 1)) (Primrec.option_some.comp (Primrec.sumInl.comp hdiv)) ?_
    refine Primrec.option_map (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.fst.comp Primrec.fst))) hdiv) ?_
    exact Primrec.sumInr.comp (Primrec.list_cons.comp Primrec.snd
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  refine (Primrec.sumCasesOn Primrec.snd h1 (Primrec.option_bind hev hin).to₂).of_eq ?_
  rintro ⟨p, s | s⟩ <;> rfl

theorem primrec_φs : Primrec fun p : List Bool × ℕ × ℕ => φs p.1 p.2.1 p.2.2 := by
  have hm : Primrec fun p : List Bool × ℕ × ℕ => moves p.1 p.2.1 p.2.2 p.1.length := by
    refine Primrec.nat_rec' (f := fun p : List Bool × ℕ × ℕ => p.1.length)
      (g := fun _ => some (Sum.inr []))
      (h := fun p (q : ℕ × Option (ℕ ⊕ List Bool)) => q.2.bind (move p.1 p.2.1 p.2.2))
      (Primrec.list_length.comp Primrec.fst) (Primrec.const _) ?_
    exact Primrec.option_bind (Primrec.snd.comp Primrec.snd)
      (primrec_move.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  refine (Primrec.option_bind hm (g := fun _ s => (s.casesOn some (fun _ => none) : Option ℕ))
    ?_).of_eq fun p => rfl
  exact (Primrec.sumCasesOn Primrec.snd (Primrec.option_some.comp Primrec.snd).to₂
    (Primrec.const none).to₂)

theorem primrec_find {α β : Type*} [Primcodable α] [Primcodable β] {f : α → List β}
    {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a => (f a).find? (p a) :=
  (Primrec.list_getElem?.comp hf (Primrec.list_findIdx hf hp)).of_eq fun _ =>
    List.find?_eq_getElem?_findIdx.symm

/-! ### Relative computability by tables

A partial function is computable from the oracle `a` if finitely many answers decide each value by
an elementary table computation.  This calculus is only a tool; `RecIn.index` and `RecIn.phi` show that
it describes exactly the functions `φ_e^a`. -/

section calculus
variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- A table computation: elementary, and longer tables keep the values. -/
structure Table (F : List Bool × α → Option β) : Prop where
  prim : Primrec F
  mono : ∀ {σ τ x y}, σ <+: τ → F (σ, x) = some y → F (τ, x) = some y

/-- `f` is computable from the oracle `a`. -/
def RecIn (a : ℕ → Bool) (f : α →. β) : Prop :=
  ∃ F : List Bool × α → Option β, Table F ∧ ∀ x y, y ∈ f x ↔ ∃ k, F (pre a k, x) = some y

theorem table_φs : Table fun p : List Bool × (ℕ × ℕ) => φs p.1 p.2.1 p.2.2 :=
  ⟨primrec_φs, fun h k => φs_mono h k⟩

theorem RecIn.phi (a : ℕ → Bool) : RecIn a fun p : ℕ × ℕ => φ a p.1 p.2 :=
  ⟨_, table_φs, fun _ _ => use⟩

/-- Every table computation is done by one program, for all oracles: it asks about `0, 1, 2, …`
until the table suffices. -/
theorem Table.index {F : List Bool × ℕ → Option ℕ} (hF : Table F) :
    ∃ e, ∀ a x y, y ∈ φ a e x ↔ ∃ k, F (pre a k, x) = some y := by
  let g : ℕ → ℕ := fun n =>
    let l : List Bool := ((decode n.unpair.2 : Option (List Bool))).getD []
    ((F (l.reverse, n.unpair.1)).map fun y => 2 * y + 1).getD (2 * l.length)
  have hl : Primrec fun n : ℕ => ((decode n.unpair.2 : Option (List Bool))).getD [] :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const [])
  have hg : Primrec g := by
    refine Primrec.option_getD.comp (Primrec.option_map (hF.prim.comp
      ((Primrec.list_reverse.comp hl).pair (Primrec.fst.comp Primrec.unpair))) ?_)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp hl))
    exact (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂
  obtain ⟨c, hc⟩ := exists_code.1 (Partrec.nat_iff.1 hg.to_comp.partrec)
  refine ⟨encode c, fun a x y => ?_⟩
  have hev : ∀ l, (code (encode c)).eval (cell x l) =
      Part.some (((F (l.reverse, x)).map fun y => 2 * y + 1).getD (2 * l.length)) := by
    intro l
    simp [code, hc, g, cell]
  have hrev : ∀ j, pre a (j + 1) = (a j :: (pre a j).reverse).reverse := by
    intro j; simp [pre_succ]
  rw [mem_φ]
  constructor
  · intro h
    have key : ∀ l, Computes a (encode c) x l y → ∀ j, l = (pre a j).reverse →
        ∃ k, F (pre a k, x) = some y := by
      intro l h'
      clear h
      induction h' with
      | @halt l y h =>
        rintro j rfl
        rw [hev, List.reverse_reverse, Part.mem_some_iff] at h
        rcases hf : F (pre a j, x) with _ | z
        · simp [hf] at h; omega
        · simp only [hf, Option.map_some, Option.getD_some] at h
          exact ⟨j, by rw [hf]; congr 1; omega⟩
      | @ask l n y h _ ih =>
        rintro j rfl
        rw [hev, List.reverse_reverse, Part.mem_some_iff] at h
        rcases hf : F (pre a j, x) with _ | z
        · have : n = j := by simpa [hf] using h
          subst this
          exact ih (n + 1) (by rw [pre_succ, List.reverse_append]; rfl)
        · simp only [hf, Option.map_some, Option.getD_some] at h
          omega
    exact key [] h 0 rfl
  · rintro ⟨k, hk⟩
    have key : ∀ i j, i + j = k → Computes a (encode c) x (pre a j).reverse y := by
      intro i
      induction i with
      | zero =>
        intro j hj
        obtain rfl : j = k := by omega
        refine .halt ?_
        rw [hev, List.reverse_reverse, hk]
        simp
      | succ i ih =>
        intro j hj
        rcases hf : F (pre a j, x) with _ | z
        · refine .ask (n := j) ?_ ?_
          · rw [hev, List.reverse_reverse, hf]; simp
          · have := ih (j + 1) (by omega)
            simpa [pre_succ] using this
        · have hz := hF.mono (pre_mono a (show j ≤ k by omega)) hf
          obtain rfl : y = z := by rw [hk] at hz; simpa using hz
          refine .halt ?_
          rw [hev, List.reverse_reverse, hf]
          simp
    simpa [pre] using key k 0 (by omega)

theorem RecIn.index {a : ℕ → Bool} {f : ℕ →. ℕ} (h : RecIn a f) : ∃ e, φ a e = f := by
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨e, he⟩ := hF.index
  exact ⟨e, funext fun x => Part.ext fun y => (he a x y).trans (hf x y).symm⟩

theorem RecIn.of_eq {a : ℕ → Bool} {f g : α →. β} (h : RecIn a f) (e : ∀ x, f x = g x) :
    RecIn a g := (funext e : f = g) ▸ h

theorem RecIn.comp {a : ℕ → Bool} {f : β →. γ} {g : α → β} (h : RecIn a f) (hg : Primrec g) :
    RecIn a fun x => f (g x) := by
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨fun p => F (p.1, g p.2), ⟨hF.prim.comp (Primrec.fst.pair (hg.comp Primrec.snd)),
    fun h k => hF.mono h k⟩, fun x y => hf (g x) y⟩

/-- Ordinary programs need no answers. -/
theorem RecIn.of_partrec (a : ℕ → Bool) {f : α →. β} (h : Partrec f) : RecIn a f := by
  obtain ⟨c, hc⟩ := exists_code.1 h
  have hev : ∀ x, c.eval (encode x) = (f x).map encode := by
    intro x; rw [hc]; simp
  refine ⟨fun p => (evaln p.1.length c (encode p.2)).bind decode, ⟨?_, ?_⟩, ?_⟩
  · exact Primrec.option_bind (primrec_evaln.comp (((Primrec.list_length.comp Primrec.fst).pair
      (Primrec.const c)).pair (Primrec.encode.comp Primrec.snd)))
      (Primrec.decode.comp Primrec.snd).to₂
  · intro σ τ x y h k
    rw [Option.bind_eq_some_iff] at k ⊢
    obtain ⟨m, hm, k⟩ := k
    exact ⟨m, evaln_mono h.length_le hm, k⟩
  · intro x y
    simp only [Option.bind_eq_some_iff, pre_length]
    constructor
    · intro hy
      have : encode y ∈ c.eval (encode x) := by rw [hev]; exact Part.mem_map _ hy
      obtain ⟨k, hk⟩ := evaln_complete.1 this
      exact ⟨k, _, hk, encodek y⟩
    · rintro ⟨k, m, hm, hd⟩
      have := evaln_sound hm
      rw [hev, Part.mem_map_iff] at this
      obtain ⟨z, hz, rfl⟩ := this
      rw [encodek] at hd
      exact Option.some.inj hd ▸ hz

theorem RecIn.oracle (a : ℕ → Bool) : RecIn a fun n => Part.some (a n) := by
  refine ⟨fun p => p.1[p.2]?, ⟨Primrec.list_getElem?.comp Primrec.fst Primrec.snd, ?_⟩, ?_⟩
  · rintro σ τ n y ⟨r, rfl⟩ k
    exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 k).1 ▸ k
  · intro n y
    rw [Part.mem_some_iff]
    constructor
    · rintro rfl; exact ⟨n + 1, pre_get a (Nat.lt_succ_self n)⟩
    · rintro ⟨k, h⟩; exact (pre_get_eq h).2.symm

theorem RecIn.bind {a : ℕ → Bool} {f : α →. β} {g : α × β →. γ} (hf : RecIn a f)
    (hg : RecIn a g) : RecIn a fun x => (f x).bind fun y => g (x, y) := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  refine ⟨fun p => (F p).bind fun y => G (p.1, (p.2, y)), ⟨?_, ?_⟩, ?_⟩
  · exact Primrec.option_bind hF.prim (hG.prim.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  · intro σ τ x y h k
    rw [Option.bind_eq_some_iff] at k ⊢
    obtain ⟨m, hm, k⟩ := k
    exact ⟨m, hF.mono h hm, hG.mono h k⟩
  · intro x z
    simp only [Part.mem_bind_iff, Option.bind_eq_some_iff, hf, hg]
    constructor
    · rintro ⟨y, ⟨k, hk⟩, j, hj⟩
      exact ⟨max k j, y, hF.mono (pre_mono a (le_max_left _ _)) hk,
        hG.mono (pre_mono a (le_max_right _ _)) hj⟩
    · rintro ⟨k, y, hy, hz⟩
      exact ⟨y, ⟨k, hy⟩, k, hz⟩

/-- Repetition of a step. -/
theorem RecIn.rec {a : ℕ → Bool} {f : α →. β} {g : α × ℕ × β →. β} (hf : RecIn a f)
    (hg : RecIn a g) : RecIn a fun p : α × ℕ =>
      (Nat.rec (f p.1) (fun n s => s.bind fun y => g (p.1, n, y)) p.2 : Part β) := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  let H : List Bool × α → ℕ → Option β := fun p n =>
    Nat.rec (F p) (fun n s => s.bind fun y => G (p.1, (p.2, n, y))) n
  have mono : ∀ {σ τ x} n {y}, σ <+: τ → H (σ, x) n = some y → H (τ, x) n = some y := by
    intro σ τ x n
    induction n with
    | zero => intro y h k; exact hF.mono h k
    | succ n ih =>
      intro y h k
      obtain ⟨m, hm, k⟩ := Option.bind_eq_some_iff.1 k
      exact Option.bind_eq_some_iff.2 ⟨m, ih h hm, hG.mono h k⟩
  refine ⟨fun p => H (p.1, p.2.1) p.2.2, ⟨?_, fun h k => mono _ h k⟩, ?_⟩
  · refine Primrec.nat_rec' (f := fun p : List Bool × α × ℕ => p.2.2)
      (g := fun p => F (p.1, p.2.1))
      (h := fun p q => q.2.bind fun y => G (p.1, (p.2.1, q.1, y)))
      (Primrec.snd.comp Primrec.snd)
      (hF.prim.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) ?_
    refine Primrec.option_bind (Primrec.snd.comp Primrec.snd)
      (g := fun (r : (List Bool × α × ℕ) × ℕ × Option β) (y : β) =>
        G (r.1.1, (r.1.2.1, r.2.1, y))) ?_
    refine hG.prim.comp (f := G) (g := fun q : ((List Bool × α × ℕ) × ℕ × Option β) × β =>
      (q.1.1.1, (q.1.1.2.1, q.1.2.1, q.2))) ?_
    have h1 : Primrec fun q : ((List Bool × α × ℕ) × ℕ × Option β) × β => q.1.1 :=
      Primrec.fst.comp Primrec.fst
    exact (Primrec.fst.comp h1).pair ((Primrec.fst.comp (Primrec.snd.comp h1)).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  · rintro ⟨x, n⟩ y
    dsimp only
    induction n generalizing y with
    | zero => exact hf x y
    | succ n ih =>
      have e1 : ∀ k, H (pre a k, x) (n + 1) = some y ↔
          ∃ z, H (pre a k, x) n = some z ∧ G (pre a k, (x, n, z)) = some y :=
        fun k => Option.bind_eq_some_iff
      simp only [e1, Part.mem_bind_iff, ih, hg]
      constructor
      · rintro ⟨z, ⟨k, hk⟩, j, hj⟩
        exact ⟨max k j, z, mono n (pre_mono a (le_max_left _ _)) hk,
          hG.mono (pre_mono a (le_max_right _ _)) hj⟩
      · rintro ⟨k, z, hz, hy⟩
        exact ⟨z, ⟨k, hz⟩, k, hy⟩

/-- The total function `f` is computable from `a`. -/
def TotIn (a : ℕ → Bool) (f : α → β) : Prop := RecIn a fun x => Part.some (f x)

theorem TotIn.of_eq {a : ℕ → Bool} {f g : α → β} (h : TotIn a f) (e : ∀ x, f x = g x) :
    TotIn a g := (funext e : f = g) ▸ h

theorem TotIn.of_computable (a : ℕ → Bool) {f : α → β} (h : Computable f) : TotIn a f :=
  RecIn.of_partrec a h.partrec

theorem TotIn.of_primrec (a : ℕ → Bool) {f : α → β} (h : Primrec f) : TotIn a f :=
  .of_computable a h.to_comp

theorem RecIn.comp' {a : ℕ → Bool} {f : β →. γ} {g : α → β} (hf : RecIn a f) (hg : TotIn a g) :
    RecIn a fun x => f (g x) :=
  (RecIn.bind hg (hf.comp Primrec.snd)).of_eq fun x => by simp

theorem TotIn.comp {a : ℕ → Bool} {f : β → γ} {g : α → β} (hf : TotIn a f) (hg : TotIn a g) :
    TotIn a fun x => f (g x) := RecIn.comp' (f := fun x => Part.some (f x)) hf hg

theorem TotIn.pair {a : ℕ → Bool} {f : α → β} {g : α → γ} (hf : TotIn a f) (hg : TotIn a g) :
    TotIn a fun x => (f x, g x) := by
  have h : RecIn a fun q : α × β => Part.some (q.2, g q.1) := by
    refine (RecIn.bind (RecIn.comp hg (Primrec.fst (α := α) (β := β)))
      (g := fun q : (α × β) × γ => Part.some (q.1.2, q.2))
      (TotIn.of_primrec a ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).of_eq ?_
    intro q; simp
  exact (RecIn.bind hf h).of_eq fun x => by simp

/-- Unbounded search. -/
theorem RecIn.search {a : ℕ → Bool} {p : α × ℕ → Bool} (h : TotIn a p) :
    RecIn a fun x => Nat.rfind fun n => Part.some (p (x, n)) := by
  obtain ⟨F, hF, hf⟩ := h
  let G : List Bool × α → Option ℕ := fun q =>
    ((List.range q.1.length).find? fun m => decide (F (q.1, (q.2, m)) ≠ some false)).bind
      fun m => if F (q.1, (q.2, m)) = some true then some m else none
  have hG : ∀ σ x n, G (σ, x) = some n ↔ n < σ.length ∧ F (σ, (x, n)) = some true ∧
      ∀ m < n, F (σ, (x, m)) = some false := by
    intro σ x n
    simp only [G, Option.bind_eq_some_iff, List.find?_range_eq_some, List.mem_range]
    constructor
    · rintro ⟨m, ⟨-, h2, h3⟩, h4⟩
      split_ifs at h4 with c
      obtain rfl : m = n := by simpa using h4
      exact ⟨h2, c, fun j hj => by simpa using h3 j hj⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨n, ⟨by simp [h2], h1, fun j hj => by simp [h3 j hj]⟩, by simp [h2]⟩
  have val : ∀ x n b k, F (pre a k, (x, n)) = some b → p (x, n) = b := by
    intro x n b k hk
    exact (Part.mem_some_iff.1 ((hf (x, n) b).2 ⟨k, hk⟩)).symm
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · have hF' : Primrec₂ fun (q : List Bool × α) (m : ℕ) => F (q.1, (q.2, m)) :=
      hF.prim.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
    refine Primrec.option_bind (primrec_find (Primrec.list_range.comp
      (Primrec.list_length.comp Primrec.fst)) ?_) ?_
    · exact (PrimrecPred.not (Primrec.eq.comp hF' (Primrec.const (some false)))).decide
    · exact Primrec.ite (Primrec.eq.comp hF' (Primrec.const (some true)))
        (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  · intro σ τ x n h k
    rw [hG] at k ⊢
    exact ⟨k.1.trans_le h.length_le, hF.mono h k.2.1, fun m hm => hF.mono h (k.2.2 m hm)⟩
  · intro x n
    have e1 : n ∈ (Nat.rfind fun n => Part.some (p (x, n))) ↔
        true = p (x, n) ∧ ∀ {m : ℕ}, m < n → false = p (x, m) :=
      (Nat.mem_rfind (p := fun n => Part.some (p (x, n)))).trans (by simp only [Part.mem_some_iff])
    refine e1.trans ?_
    simp only [hG, pre_length]
    constructor
    · rintro ⟨h1, h2⟩
      have : ∀ m, ∃ k, F (pre a k, (x, m)) = some (p (x, m)) :=
        fun m => (hf (x, m) _).1 (Part.mem_some _)
      choose K hK using this
      obtain ⟨S, hS⟩ : ∃ S, ∀ m ≤ n, K m ≤ S := ⟨(Finset.range (n + 1)).sup K, fun m hm =>
        Finset.le_sup (f := K) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))⟩
      let N := S + n + 1
      have hN : ∀ m ≤ n, F (pre a N, (x, m)) = some (p (x, m)) := by
        intro m hm
        refine hF.mono (pre_mono a ?_) (hK m)
        have := hS m hm
        omega
      refine ⟨N, by omega, ?_, fun m hm => ?_⟩
      · exact (hN n le_rfl).trans (congrArg some h1.symm)
      · exact (hN m hm.le).trans (congrArg some (h2 hm).symm)
    · rintro ⟨k, -, h2, h3⟩
      exact ⟨(val _ _ _ _ h2).symm, fun {m} hm => (val _ _ _ _ (h3 m hm)).symm⟩

/-- A search whose success is known gives a total function. -/
theorem TotIn.search {a : ℕ → Bool} {p : α × ℕ → Bool} (h : TotIn a p) {f : α → ℕ}
    (h1 : ∀ x, p (x, f x) = true) (h2 : ∀ x, ∀ m < f x, p (x, m) = false) : TotIn a f :=
  (RecIn.search h).of_eq fun x => Part.eq_some_iff.2 <| Nat.mem_rfind.2
    ⟨by simp [h1], fun {m} hm => by simp [h2 x m hm]⟩

theorem TotIn.rec {a : ℕ → Bool} {f : α → β} {g : α × ℕ × β → β} (hf : TotIn a f)
    (hg : TotIn a g) : TotIn a fun p : α × ℕ =>
      (Nat.rec (f p.1) (fun n y => g (p.1, n, y)) p.2 : β) := by
  refine (RecIn.rec hf hg).of_eq ?_
  rintro ⟨x, n⟩
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, Part.bind_some]

theorem TotIn.pre {a b : ℕ → Bool} (h : TotIn a b) : TotIn a (pre b) := by
  have h1 : TotIn a fun q : Unit × ℕ × List Bool => q.2.2 ++ [b q.2.1] := by
    refine TotIn.comp (f := fun r : List Bool × Bool => r.1 ++ [r.2])
      (.of_primrec a (Primrec.list_append.comp Primrec.fst
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
      (TotIn.pair (.of_primrec a (Primrec.snd.comp Primrec.snd))
        (h.comp (.of_primrec a (Primrec.fst.comp Primrec.snd))))
  have h2 := (TotIn.rec (.of_primrec a (Primrec.const ([] : List Bool))) h1).comp
    (.of_primrec a ((Primrec.const ()).pair (Primrec.id (α := ℕ))))
  refine h2.of_eq fun n => ?_
  dsimp only [id]
  induction n with
  | zero => rfl
  | succ n ih => rw [pre_succ, ← ih]

/-- A partial function as a search for a sufficient table. -/
theorem search_table {b : ℕ → Bool} {f : α →. β} {F : List Bool × α → Option β} (hF : Table F)
    (hf : ∀ x y, y ∈ f x ↔ ∃ k, F (Shared.pre b k, x) = some y) (x : α) :
    f x = (Nat.rfind fun n => Part.some (F (Shared.pre b n, x)).isSome).bind
      fun n => (F (Shared.pre b n, x) : Part β) := by
  refine Part.ext fun y => ?_
  rw [hf, Part.mem_bind_iff]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨n, hn, hnk⟩ := Nat.rfind_min' (p := fun n => (F (Shared.pre b n, x)).isSome) (m := k)
      (by simp [hk])
    refine ⟨n, hn, ?_⟩
    have := Nat.rfind_spec hn
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (Part.mem_some_iff.1 this).symm
    have hz' := hF.mono (pre_mono b hnk) hz
    rw [hk] at hz'
    rw [Part.mem_ofOption, hz, Option.some.inj hz']
    rfl
  · rintro ⟨n, -, hn⟩
    exact ⟨n, by simpa using hn⟩

/-- Answer the questions of a program by running a second one. -/
theorem RecIn.subst {a b : ℕ → Bool} {f : α →. β} (h : RecIn b f) (hb : TotIn a b) :
    RecIn a f := by
  obtain ⟨F, hF, hf⟩ := h
  have h1 : TotIn a fun q : α × ℕ => F (Shared.pre b q.2, q.1) :=
    (TotIn.of_primrec a hF.prim).comp ((hb.pre.comp (.of_primrec a Primrec.snd)).pair
      (.of_primrec a Primrec.fst))
  refine (RecIn.bind (RecIn.search (TotIn.comp (f := Option.isSome)
    (.of_primrec a Primrec.option_isSome) h1))
    (g := fun q : α × ℕ => (F (Shared.pre b q.2, q.1) : Part β)) ?_).of_eq
      fun x => (search_table hF hf x).symm
  exact RecIn.comp' (f := fun o : Option β => (o : Part β))
    (RecIn.of_partrec a (Computable.id.ofOption)) h1

theorem TotIn.subst {a b : ℕ → Bool} {f : α → β} (h : TotIn b f) (hb : TotIn a b) : TotIn a f :=
  RecIn.subst h hb

theorem computable_pre {b : ℕ → Bool} (hb : Computable b) : Computable (Shared.pre b) := by
  refine (Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ => ([] : List Bool))
    (h := fun _ q => q.2 ++ [b q.1]) Computable.id (Computable.const _) ?_).of_eq fun n => ?_
  · exact (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hb.comp (Computable.fst.comp Computable.snd))).to₂
  · induction n with
    | zero => rfl
    | succ n ih => rw [pre_succ, ← ih]

/-- A decidable oracle gives nothing new. -/
theorem RecIn.partrec {b : ℕ → Bool} {f : α →. β} (h : RecIn b f) (hb : Computable b) :
    Partrec f := by
  obtain ⟨F, hF, hf⟩ := h
  have h1 : Computable fun q : α × ℕ => F (Shared.pre b q.2, q.1) :=
    hF.prim.to_comp.comp (((computable_pre hb).comp Computable.snd).pair Computable.fst)
  refine ((Partrec.rfind (p := fun x n => Part.some (F (Shared.pre b n, x)).isSome)
    ((Primrec.option_isSome.to_comp.comp h1).partrec)).bind h1.ofOption.to₂).of_eq
      fun x => (search_table hF hf x).symm

theorem TotIn.computable {b : ℕ → Bool} {f : α → β} (h : TotIn b f) (hb : Computable b) :
    Computable f := RecIn.partrec h hb

end calculus

/-- The text of a program with a fixed first part of the input. -/
theorem smn (i : ℕ) : ∃ h : ℕ → ℕ, Primrec h ∧ ∀ a p x, φ a (h p) x = φ a i (Nat.pair p x) := by
  let g : ℕ → ℕ := fun n =>
    Nat.pair (Nat.pair n.unpair.1 n.unpair.2.unpair.1) n.unpair.2.unpair.2
  have hg : Primrec g := by
    have h2 := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
    exact Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.fst.comp h2)) (Primrec.snd.comp h2)
  obtain ⟨d, hd⟩ := exists_code.1 (Partrec.nat_iff.1 hg.to_comp.partrec)
  refine ⟨fun p => encode (curry (comp (code i) d) p), ?_, fun a p x => ?_⟩
  · exact Primrec.encode.comp (primrec₂_curry.comp (Primrec.const _) Primrec.id)
  have hev : ∀ l, (code (encode (curry (comp (code i) d) p))).eval (cell x l) =
      (code i).eval (cell (Nat.pair p x) l) := by
    intro l
    have : code (encode (curry (comp (code i) d) p)) = curry (comp (code i) d) p :=
      Denumerable.ofNat_encode _
    rw [this, eval_curry]
    simp only [Nat.Partrec.Code.eval, hd, cell]
    refine (Part.bind_some _ _).trans ?_
    simp [g]
  refine Part.ext fun y => ?_
  rw [mem_φ, mem_φ]
  generalize ([] : List Bool) = l
  constructor
  · intro h
    induction h with
    | halt h => exact .halt (hev _ ▸ h)
    | ask h _ ih => exact .ask (hev _ ▸ h) ih
  · intro h
    induction h with
    | halt h => exact .halt ((hev _).symm ▸ h)
    | ask h _ ih => exact .ask ((hev _).symm ▸ h) ih

/-! ### Sets -/

open Classical in
/-- The indicator of a set as a sequence of answers. -/
noncomputable def χ (A : Set ℕ) : ℕ → Bool := fun n => decide (n ∈ A)

@[simp] theorem χ_true {A : Set ℕ} {n : ℕ} : χ A n = true ↔ n ∈ A := by simp [χ]
@[simp] theorem χ_false {A : Set ℕ} {n : ℕ} : χ A n = false ↔ n ∉ A := by simp [χ]
theorem χ_set (a : ℕ → Bool) : χ {n | a n = true} = a := by
  funext n; cases h : a n <;> simp [h]

open Classical in
/-- `B` is computable from `A`: the function that is `1` on `B` and `0` elsewhere is some
`φ_e^A`. -/
def Reducible (B A : Set ℕ) : Prop := ∃ e, ∀ x, φ (χ A) e x = Part.some (if x ∈ B then 1 else 0)

/-- `B` is the domain of some `φ_e^A`. -/
def ListableIn (A B : Set ℕ) : Prop := ∃ e, ∀ x, x ∈ B ↔ (φ (χ A) e x).Dom

/-- The jump. -/
def jump (A : Set ℕ) : Set ℕ := {e | (φ (χ A) e e).Dom}

theorem reducible_iff {A B : Set ℕ} : Reducible B A ↔ TotIn (χ A) (χ B) := by
  classical
  constructor
  · rintro ⟨e, he⟩
    have h1 : TotIn (χ A) fun x => if x ∈ B then 1 else 0 :=
      ((RecIn.phi (χ A)).comp ((Primrec.const e).pair Primrec.id)).of_eq he
    refine (TotIn.comp (f := fun n : ℕ => decide (n = 1)) (.of_primrec _
      (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide) h1).of_eq fun x => ?_
    by_cases hx : x ∈ B <;> simp [hx, χ]
  · intro h
    obtain ⟨e, he⟩ := RecIn.index (TotIn.comp (f := fun b : Bool => cond b 1 0) (.of_primrec _
      (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0))) h)
    refine ⟨e, fun x => ?_⟩
    rw [he]
    by_cases hx : x ∈ B <;> simp [hx, χ]

/-- A listable set is a search with a computable test. -/
theorem listable_iff {A B : Set ℕ} :
    ListableIn A B ↔ ∃ p : ℕ × ℕ → Bool, TotIn (χ A) p ∧ ∀ x, x ∈ B ↔ ∃ n, p (x, n) = true := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨fun q => (φs (pre (χ A) q.2) e q.1).isSome, ?_, fun x => ?_⟩
    · exact TotIn.comp (f := fun r : List Bool × ℕ => (φs r.1 e r.2).isSome)
        (.of_primrec _ (Primrec.option_isSome.comp (primrec_φs.comp (Primrec.fst.pair
          ((Primrec.const e).pair Primrec.snd)))))
        (((TotIn.pre (RecIn.oracle (χ A))).comp (.of_primrec _ Primrec.snd)).pair
          (.of_primrec _ Primrec.fst))
    · rw [he, Part.dom_iff_mem]
      simp only [use, Option.isSome_iff_exists]
      exact exists_comm
  · rintro ⟨p, hp, h⟩
    obtain ⟨e, he⟩ := RecIn.index (RecIn.search hp)
    refine ⟨e, fun x => ?_⟩
    rw [he, h]
    refine Iff.trans ?_ (Nat.rfind_dom' (p := fun n => Part.some (p (x, n)))).symm
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by simp [hn], fun _ => trivial⟩
    · rintro ⟨n, hn, -⟩; exact ⟨n, by simpa [eq_comm] using hn⟩

/-- For the empty oracle one gets the ordinary decidable sets. -/
theorem computable_χ_empty : Computable (χ ∅) :=
  (Computable.const false).of_eq fun n => (χ_false.2 (Set.notMem_empty n)).symm

theorem reducible_empty {B : Set ℕ} : Reducible B ∅ ↔ ComputablePred (· ∈ B) := by
  classical
  rw [reducible_iff]
  constructor
  · intro h
    exact ComputablePred.computable_iff.2 ⟨χ B, h.computable computable_χ_empty,
      funext fun n => propext χ_true.symm⟩
  · intro h
    obtain ⟨f, hf, e⟩ := ComputablePred.computable_iff.1 h
    refine TotIn.of_computable _ (hf.of_eq fun n => ?_)
    have := congrFun e n
    rw [Bool.eq_iff_iff, χ_true]
    exact this.symm.to_iff

/-- For the empty oracle one gets the ordinary listable sets. -/
theorem listable_empty {B : Set ℕ} : ListableIn ∅ B ↔ REPred (· ∈ B) := by
  constructor
  · rintro ⟨e, he⟩
    have := (((RecIn.phi (χ ∅)).comp ((Primrec.const e).pair Primrec.id)).partrec
      computable_χ_empty).dom_re
    exact this.of_eq fun x => (he x).symm
  · intro h
    obtain ⟨e, he⟩ := RecIn.index (RecIn.of_partrec (χ ∅)
      (h.map (Computable.const 0).to₂))
    refine ⟨e, fun x => ?_⟩
    rw [he]; simp [Part.assert]

end Arche.Lessons.Degrees.Shared
