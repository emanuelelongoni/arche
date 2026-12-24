import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic

/-! The ordinals below ε₀ are Mathlib's notations in Cantor normal form (`ONote` with `NF`), with
`ONote.fundamentalSequence` for `α[n]` and `ONote.fastGrowing` for `f_α`. -/

namespace Arche.Lessons.Termination.Hierarchy

open Ordinal ONote Relation
open scoped Ordinal

/-! ### The notations are the ordinals below ε₀ -/

lemma repr_lt_epsilon (a : ONote) (h : a.NF) : a.repr < ε_ 0 := by
  induction a with
  | zero => exact epsilon_pos 0
  | oadd e n b ihe _ =>
    have lt := (NF.below_of_lt (lt_add_one (ONote.repr e)) h).repr_lt
    by_contra hc
    have le := (not_lt.1 hc).trans_lt lt
    rw [← omega0_opow_epsilon 0, opow_lt_opow_iff_right one_lt_omega0,
      Order.lt_add_one_iff] at le
    exact absurd (ihe h.fst) (not_lt.2 le)

lemma exists_notation (o : Ordinal) (h : o < ε_ 0) : ∃ a : ONote, a.NF ∧ a.repr = o := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
  rcases eq_or_ne o 0 with rfl | ho
  · exact ⟨0, inferInstance, rfl⟩
  have small : log ω o < o := by
    refine lt_of_le_of_ne (log_le_self _ _) fun eq => ?_
    have := opow_log_le_self ω ho
    rw [eq] at this
    exact absurd (epsilon_zero_le_of_omega0_opow_le this) (not_le.2 h)
  obtain ⟨e, he, re⟩ := ih _ small (small.trans h)
  have rest := mod_opow_log_lt_self ω ho
  obtain ⟨b, hb, rb⟩ := ih _ rest (rest.trans h)
  obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt o one_lt_omega0)
  have pos : 0 < n := by
    have := div_opow_log_pos ω ho
    rw [hn] at this
    exact_mod_cast this
  refine ⟨oadd e ⟨n, pos⟩ b, he.oadd _ (NF.below_of_lt' ?_ hb), ?_⟩
  · rw [rb, re]; exact mod_lt _ (opow_pos _ omega0_pos).ne'
  · simp only [ONote.repr, re, rb, PNat.mk_coe]
    rw [← hn]; exact div_add_mod _ _

/-! ### The fundamental sequence of γ + β -/

/-- The exponents of the normal form. -/
def exps : ONote → List ONote
  | .zero => []
  | .oadd e _ a => e :: exps a

/-- All exponents of `γ` are at least as large as those of `β`. -/
def Above (γ β : ONote) : Prop := ∀ c ∈ exps γ, ∀ e ∈ exps β, ONote.repr e ≤ ONote.repr c

/-- Add `γ` on the left to a predecessor or to a fundamental sequence. -/
def shift (γ : ONote) : Option ONote ⊕ (ℕ → ONote) → Option ONote ⊕ (ℕ → ONote) :=
  Sum.map (Option.map (γ + ·)) (fun f i => γ + f i)

lemma addAux_below (c : ONote) (m : ℕ+) (y : ONote) (hc : c.NF) (h : NFBelow y (ONote.repr c)) :
    addAux c m y = oadd c m y := by
  cases y with
  | zero => rfl
  | oadd e n a =>
    have he : e.NF := h.fst
    have := cmp_compares c e
    have lt := h.lt
    simp only [addAux]
    cases hh : ONote.cmp c e with
    | gt => rfl
    | lt => rw [hh] at this; exact absurd (lt_def.1 this) lt.not_gt
    | eq => rw [hh] at this; exact absurd (congrArg ONote.repr this) lt.ne'

lemma fs_ne (b : ONote) (h : b ≠ 0) : fundamentalSequence b ≠ .inl none := fun e => by
  have := fundamentalSequence_has_prop b
  rw [e] at this
  exact h this

/-- The parts of a fundamental sequence are smaller notations in normal form. -/
lemma parts_below {b : ONote} (h : b.NF) {c : Ordinal} (hb : NFBelow b c) :
    (∀ a, fundamentalSequence b = .inl (some a) → NFBelow a c) ∧
    (∀ f, fundamentalSequence b = .inr f → ∀ i, NFBelow (f i) c) := by
  have p := fundamentalSequence_has_prop b
  constructor
  · intro a e
    rw [e] at p
    exact NF.below_of_lt' ((by rw [p.1]; exact Order.lt_succ _ : a.repr < b.repr).trans
      hb.repr_lt) (p.2 h)
  · intro f e i
    rw [e] at p
    exact NF.below_of_lt' ((lt_def.1 (p.2.1 i).2.1).trans hb.repr_lt) ((p.2.1 i).2.2 h)

/-- Under a larger first member only the tail changes. -/
lemma fs_tail (c : ONote) (m : ℕ+) (b : ONote) (h : b ≠ 0) :
    fundamentalSequence (oadd c m b) =
      Sum.map (Option.map (oadd c m)) (fun f i => oadd c m (f i)) (fundamentalSequence b) := by
  have := fs_ne b h
  rw [fundamentalSequence]
  rcases e : fundamentalSequence b with (⟨_ | b'⟩ | f)
  · exact absurd e this
  · rfl
  · rfl

lemma oadd_eq_add (c : ONote) (m : ℕ+) (x : ONote) (hc : c.NF) (h : NFBelow x (ONote.repr c)) :
    oadd c m 0 + x = oadd c m x := by
  rw [oadd_add, zero_add, addAux_below c m x hc h]

lemma addAux_self (c : ONote) (m k : ℕ+) (b : ONote) (hc : c.NF) :
    addAux c m (oadd c k b) = oadd c (m + k) b := by
  have := cmp_compares c c
  simp only [addAux]
  cases hh : ONote.cmp c c with
  | eq => rfl
  | lt => rw [hh] at this; exact absurd this (lt_irrefl _)
  | gt => rw [hh] at this; exact absurd this (lt_irrefl _)

/-- The clause of the definition: `(γ + β)[n] = γ + β[n]`, and the predecessor of `γ + β` is
`γ` plus the predecessor of `β`, if the members of `γ` are at least as large as those of `β`. -/
lemma fs_add (γ β : ONote) (hγ : γ.NF) (hβ : β.NF) (h : Above γ β) (h0 : β ≠ 0) :
    fundamentalSequence (γ + β) = shift γ (fundamentalSequence β) := by
  induction γ with
  | zero =>
    change fundamentalSequence β = _
    rcases fundamentalSequence β with (⟨_ | b'⟩ | f) <;> rfl
  | oadd c m g _ ih =>
    have hc := hγ.fst
    have hg := hγ.snd
    have hgb : NFBelow g (ONote.repr c) := hγ.snd'
    by_cases low : NFBelow β (ONote.repr c)
    · have ih' := ih hg fun c' h1 => h c' (List.mem_cons_of_mem _ h1)
      have ne : g + β ≠ 0 := fun e => by
        have := repr_add g β
        rw [e, repr_zero] at this
        have hz : ONote.repr β = 0 := by
          by_contra hne
          exact (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hne)
            (le_add_self))) this.symm
        exact h0 (repr_inj.1 (hz.trans repr_zero.symm))
      have out (x : ONote) (hx : NFBelow x (ONote.repr c)) : oadd c m g + x = oadd c m (g + x) := by
        rw [oadd_add, addAux_below c m _ hc (add_nfBelow hgb hx)]
      rw [out β low, fs_tail c m _ ne, ih']
      obtain ⟨p1, p2⟩ := parts_below hβ low
      rcases e : fundamentalSequence β with (⟨_ | b'⟩ | f)
      · rfl
      · simp only [shift, Sum.map_inl, Option.map_some, out b' (p1 _ e)]
      · simp only [shift, Sum.map_inr]
        congr 1; funext i; exact (out _ (p2 _ e i)).symm
    cases β with
    | zero => exact absurd rfl h0
    | oadd e k b =>
    have he := hβ.fst
    have le : ONote.repr e ≤ ONote.repr c := h c (by simp [exps]) e (by simp [exps])
    have eq : e = c := repr_inj.1 (le.antisymm (not_lt.1 fun lt => low (NF.below_of_lt lt hβ)))
    subst eq
    have gz : g = 0 := by
      cases g with
      | zero => rfl
      | oadd e' k' b' =>
        exact absurd (h e' (by simp [exps]) e (by simp [exps])) (not_le.2 hgb.lt)
    subst gz
    have hb : NFBelow b (ONote.repr e) := hβ.snd'
    have join (k : ℕ+) (x : ONote) : oadd e m 0 + oadd e k x = oadd e (m + k) x := by
      rw [oadd_add, zero_add, addAux_self e m k x he]
    rw [join]
    by_cases b0 : b = 0
    · subst b0
      -- the last member is a power of ω, and only this member changes
      obtain ⟨m, rfl⟩ : ∃ m' : ℕ, m = m'.succPNat := ⟨m.natPred, (PNat.succPNat_natPred m).symm⟩
      obtain ⟨k, rfl⟩ : ∃ k' : ℕ, k = k'.succPNat := ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩
      have sum (i j : ℕ) : i.succPNat + j.succPNat = (i + j + 1).succPNat :=
        PNat.eq (by simp; omega)
      have low1 (a : ONote) (ha : a.NF) (hl : ONote.repr a < ONote.repr e) (j : ℕ+) :
          oadd e m.succPNat 0 + oadd a j 0 = oadd e m.succPNat (oadd a j 0) :=
        oadd_eq_add _ _ _ he (NF.below_of_lt hl (NF.oadd_zero a j))
      have p := fundamentalSequence_has_prop e
      rw [sum]
      rcases q : fundamentalSequence e with (⟨_ | a'⟩ | f)
      · rw [q] at p
        have e0 : e = 0 := p
        subst e0
        cases k with
        | zero => simp [fundamentalSequence, shift]; rfl
        | succ k =>
          simp [fundamentalSequence, shift, join, sum]; rfl
      · rw [q] at p
        have lt : ONote.repr a' < ONote.repr e := by rw [p.1]; exact Order.lt_succ _
        cases k with
        | zero =>
          simp only [fundamentalSequence, q, zero_def, Nat.natPred_succPNat, shift, Sum.map_inr]
          congr 1; funext i; exact (low1 _ (p.2 he) lt _).symm
        | succ k =>
          simp only [fundamentalSequence, q, zero_def, Nat.natPred_succPNat, shift, Sum.map_inr,
            join, sum]
          rfl
      · rw [q] at p
        cases k with
        | zero =>
          simp only [fundamentalSequence, q, zero_def, Nat.natPred_succPNat, shift, Sum.map_inr]
          congr 1; funext i
          exact (low1 _ ((p.2.1 i).2.2 he) (lt_def.1 (p.2.1 i).2.1) _).symm
        | succ k =>
          simp only [fundamentalSequence, q, zero_def, Nat.natPred_succPNat, shift, Sum.map_inr,
            join, sum]
          rfl
    · rw [fs_tail e _ b b0, fs_tail e k b b0]
      rcases fundamentalSequence b with (⟨_ | b'⟩ | f)
      · rfl
      · simp [shift, join]
      · simp [shift, join]

/-- Induction over the ordinals of the notations. -/
@[elab_as_elim] lemma induct {C : ONote → Prop} (a : ONote)
    (h : ∀ a, (∀ b, b < a → C b) → C a) : C a :=
  (InvImage.wf ONote.repr Ordinal.lt_wf).induction a h

/-! ### Step 1: walks -/

/-- One step `η+1 ↦ η` or `λ ↦ λ[n]`. -/
def Step (n : ℕ) (β α : ONote) : Prop :=
  fundamentalSequence β = .inl (some α) ∨ ∃ f, fundamentalSequence β = .inr f ∧ α = f n

/-- `β →ₙ α`: finitely many steps, possibly none. -/
abbrev Walk (n : ℕ) : ONote → ONote → Prop := ReflTransGen (Step n)

variable {n : ℕ} {α β γ : ONote}

lemma Step.nf (s : Step n β α) (h : β.NF) : α.NF ∧ α < β := by
  have p := fundamentalSequence_has_prop β
  rcases s with e | ⟨f, e, rfl⟩ <;> rw [e] at p
  · exact ⟨p.2 h, by rw [lt_def, p.1]; exact Order.lt_succ _⟩
  · exact ⟨(p.2.1 n).2.2 h, (p.2.1 n).2.1⟩

lemma Walk.nf (w : Walk n β α) (h : β.NF) : α.NF := by
  induction w with
  | refl => exact h
  | tail _ s ih => exact (s.nf ih).1

/-- (i) Every walk ends, and it ends only at 0. -/
lemma walk_zero (n : ℕ) (β : ONote) (h : β.NF) : Walk n β 0 := by
  induction β using induct with
  | h β ih =>
  have go (α) (s : Step n β α) : Walk n β 0 :=
    .head s (ih α (s.nf h).2 (s.nf h).1)
  rcases e : fundamentalSequence β with (⟨_ | a⟩ | f)
  · by_cases hb : β = 0
    · subst hb; exact .refl
    · exact absurd e (fs_ne β hb)
  · exact go a (.inl e)
  · exact go (f n) (.inr ⟨f, e, rfl⟩)

lemma above_iff (hβ : β.NF) : Above γ β ↔ ∀ c ∈ exps γ, NFBelow β (ONote.repr c + 1) := by
  refine ⟨fun h c hc => ?_, fun h c hc e he => ?_⟩
  · cases β with
    | zero => exact .zero
    | oadd e k b => exact NF.below_of_lt (Order.lt_add_one_iff.2 (h c hc e (by simp [exps]))) hβ
  · have key : ∀ (b : ONote) (o : Ordinal), NFBelow b o → e ∈ exps b → ONote.repr e < o := by
      intro b
      induction b with
      | zero => intro o _ he; simp [exps] at he
      | oadd e' k b _ ih =>
        intro o ho he
        rcases List.mem_cons.1 he with rfl | he
        · exact ho.lt
        · exact (ih _ ho.snd he).trans ho.lt
    exact Order.lt_add_one_iff.1 (key β _ (h c hc) he)

lemma Above.step (s : Step n β α) (hβ : β.NF) (h : Above γ β) : Above γ α := by
  rw [above_iff hβ] at h
  rw [above_iff (s.nf hβ).1]
  exact fun c hc => NF.below_of_lt' ((lt_def.1 (s.nf hβ).2).trans (h c hc).repr_lt) (s.nf hβ).1

/-- (ii) A step changes only the last member of the normal form. -/
lemma walk_add (w : Walk n β α) (hγ : γ.NF) (hβ : β.NF) (h : Above γ β) :
    Walk n (γ + β) (γ + α) := by
  induction w using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head b c s _ ih =>
    have b0 : b ≠ 0 := by
      rintro rfl
      rcases s with e | ⟨f, e, -⟩ <;> cases e
    refine .head ?_ (ih (s.nf hβ).1 (h.step s hβ))
    have := fs_add γ b hγ hβ h b0
    rcases s with e | ⟨f, e, rfl⟩ <;> rw [e] at this
    · exact .inl this
    · exact .inr ⟨_, this, rfl⟩

/-- The power `ω^a`. -/
abbrev pow (a : ONote) : ONote := oadd a 1 0

lemma above_pow (a : ONote) (m : ℕ+) : Above (oadd a m 0) (pow a) := by
  intro c hc e he
  simp only [exps, List.mem_cons] at hc he
  rcases hc with rfl | hc
  · rcases he with rfl | he
    · exact le_rfl
    · cases he
  · cases hc

/-- `ω^a·(i+2) = ω^a·(i+1) + ω^a`. -/
lemma add_pow (a : ONote) (i : ℕ) (h : a.NF) :
    oadd a (i + 1).succPNat 0 = oadd a i.succPNat 0 + pow a := by
  rw [oadd_add, zero_add, addAux_self _ _ _ _ h]; rfl

lemma add_zero' (a : ONote) (m : ℕ+) : oadd a m 0 + 0 = oadd a m 0 := rfl

/-- By (i) and (ii) the last members can be removed as long as there is more than one. -/
lemma remove (n : ℕ) (a : ONote) (h : a.NF) {i j : ℕ} (hij : i ≤ j) :
    Walk n (oadd a j.succPNat 0) (oadd a i.succPNat 0) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih =>
    refine .trans ?_ ih
    rw [add_pow a j h]
    exact walk_add (walk_zero n (pow a) (NF.oadd_zero a 1)) (NF.oadd_zero a _) (NF.oadd_zero a 1)
      (above_pow a _)

lemma fs_pow_succ {δ : ONote} (h : fundamentalSequence β = .inl (some δ)) :
    fundamentalSequence (pow β) = .inr fun i => oadd δ i.succPNat 0 := by
  simp only [fundamentalSequence, h]; rfl

lemma fs_pow_limit {f : ℕ → ONote} (h : fundamentalSequence β = .inr f) :
    fundamentalSequence (pow β) = .inr fun i => pow (f i) := by
  simp only [fundamentalSequence, h]; rfl

/-- (iii) Walks between exponents. -/
lemma walk_pow (w : Walk n β α) (h : β.NF) : Walk n (pow β) (pow α) := by
  induction w with
  | refl => exact .refl
  | @tail b c w s ih =>
    refine ih.trans ?_
    have hc := (s.nf (Walk.nf w h)).1
    rcases s with e | ⟨f, e, rfl⟩
    · exact .head (.inr ⟨_, fs_pow_succ e, rfl⟩) (remove n c hc (Nat.zero_le n))
    · exact .single (.inr ⟨_, fs_pow_limit e, rfl⟩)

/-! ### Step 2: walks between members of one sequence -/

/-- Every notation that is not 0 is `γ + ω^b`, with `b` the last exponent. -/
lemma last_member (l : ONote) (h : l.NF) (h0 : l ≠ 0) :
    ∃ g b, g.NF ∧ b.NF ∧ Above g (pow b) ∧ l = g + pow b ∧ b < l := by
  induction l with
  | zero => exact absurd rfl h0
  | oadd c m x _ ih =>
    have hc := h.fst
    have self : c < oadd c m x := by
      by_contra hh
      have h1 : ONote.repr (oadd c m x) ≤ ONote.repr c := not_lt.1 hh
      have h2 : ω ^ ONote.repr c ≤ ONote.repr c := (omega0_le_oadd c m x).trans h1
      exact absurd (repr_lt_epsilon c hc) (not_lt.2 (epsilon_zero_le_of_omega0_opow_le h2))
    by_cases hx : x = 0
    · subst hx
      obtain ⟨m, rfl⟩ : ∃ m' : ℕ, m = m'.succPNat := ⟨m.natPred, (PNat.succPNat_natPred m).symm⟩
      cases m with
      | zero => exact ⟨0, c, inferInstance, hc, fun _ h => (by cases h), rfl, self⟩
      | succ m => exact ⟨_, c, NF.oadd_zero c _, hc, above_pow c _, add_pow c m hc, self⟩
    · obtain ⟨g, b, hg, hb, ab, eq, lt⟩ := ih h.snd hx
      have hxl : ONote.repr x < ω ^ ONote.repr c := h.snd'.repr_lt
      have rx : ONote.repr x = ONote.repr g + ONote.repr (pow b) := by rw [eq, repr_add]
      have gl : NFBelow g (ONote.repr c) :=
        NF.below_of_lt' (lt_of_le_of_lt (by rw [rx]; exact le_self_add) hxl) hg
      have bl : NFBelow (pow b) (ONote.repr c) :=
        NF.below_of_lt' (lt_of_le_of_lt (by rw [rx]; exact le_add_self) hxl)
          (NF.oadd_zero b 1)
      refine ⟨oadd c m g, b, hc.oadd m gl, hb, ?_, ?_, ?_⟩
      · intro d hd e he
        rcases List.mem_cons.1 hd with rfl | hd
        · simp only [exps, List.mem_cons] at he
          rcases he with rfl | he
          · exact bl.lt.le
          · cases he
        · exact ab d hd e he
      · rw [oadd_add, ← eq, addAux_below c m x hc h.snd']
      · exact lt_def.2 ((lt_def.1 lt).trans (hxl.trans_le (omega0_le_oadd c m x)))

lemma walk_members (n : ℕ) (l : ONote) (hl : l.NF) (f : ℕ → ONote)
    (e : fundamentalSequence l = .inr f) {i j : ℕ} (hij : i ≤ j) : Walk n (f j) (f i) := by
  induction l using induct generalizing f with
  | h l ih =>
  obtain ⟨g, b, hg, hb, ab, eq, lt⟩ := last_member l hl (by rintro rfl; cases e)
  have hp : (pow b).NF := NF.oadd_zero b 1
  have key := fs_add g (pow b) hg hp ab (by rintro ⟨⟩)
  rw [← eq, e] at key
  -- the members are `g + (ω^b)[i]`; a walk between the second summands is enough
  have lift (u : ℕ → ONote) (hu : fundamentalSequence (pow b) = .inr u)
      (w : Walk n (u j) (u i)) : Walk n (f j) (f i) := by
    rw [hu] at key
    have hf : f = fun i => g + u i := Sum.inr_injective key
    have st : Step j (pow b) (u j) := .inr ⟨u, hu, rfl⟩
    rw [hf]
    exact walk_add w hg (st.nf hp).1 (ab.step st hp)
  rcases q : fundamentalSequence b with (⟨_ | d⟩ | u)
  · -- `b = 0`: then `l` is a successor
    exfalso
    have b0 : b = 0 := by by_contra hh; exact fs_ne b hh q
    subst b0
    cases key
  · have hd : d.NF := (Step.nf (n := 0) (.inl q) hb).1
    exact lift _ (fs_pow_succ q) (remove n d hd hij)
  · have st : Step j b (u j) := .inr ⟨u, q, rfl⟩
    exact lift _ (fs_pow_limit q) (walk_pow (ih b lt hb u q) (st.nf hb).1)

/-! ### Step 3: growth and walks -/

lemma growth (α : ONote) (h : α.NF) (n : ℕ) :
    n ≤ fastGrowing α n ∧ (1 ≤ n → n < fastGrowing α n) := by
  induction α using induct generalizing n with
  | h α ih =>
  rcases e : fundamentalSequence α with (⟨_ | a⟩ | f)
  · rw [fastGrowing_zero' α e]; exact ⟨Nat.le_succ n, fun _ => Nat.lt_succ_self n⟩
  · have s := Step.nf (n := n) (.inl e) h
    have it (i : ℕ) : n ≤ (fastGrowing a)^[i] n ∧ (1 ≤ n → 1 ≤ i → n < (fastGrowing a)^[i] n) := by
      induction i with
      | zero => exact ⟨le_rfl, fun _ h => absurd h (by omega)⟩
      | succ i hi =>
        rw [Function.iterate_succ_apply']
        have := ih a s.2 s.1 ((fastGrowing a)^[i] n)
        exact ⟨hi.1.trans this.1, fun h1 _ => hi.1.trans_lt (this.2 (h1.trans hi.1))⟩
    rw [fastGrowing_succ α e]
    exact ⟨(it n).1, fun h1 => (it n).2 h1 h1⟩
  · have s := Step.nf (n := n) (.inr ⟨f, e, rfl⟩) h
    rw [fastGrowing_limit α e]
    exact ih (f n) s.2 s.1 n

lemma le_iterate (α : ONote) (h : α.NF) {n i : ℕ} (hi : 1 ≤ i) :
    fastGrowing α n ≤ (fastGrowing α)^[i] n := by
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (growth α h _).1

lemma walk_le (w : Walk n β α) (h : β.NF) (hn : 1 ≤ n) : fastGrowing α n ≤ fastGrowing β n := by
  induction w with
  | refl => exact le_rfl
  | @tail b c w s ih =>
    refine le_trans ?_ ih
    have hc := (s.nf (Walk.nf w h)).1
    rcases s with e | ⟨f, e, rfl⟩
    · rw [fastGrowing_succ b e]; exact le_iterate c hc hn
    · rw [fastGrowing_limit b e]

/-! ### Step 4: the functions increase -/

lemma increases (α : ONote) (h : α.NF) (n : ℕ) : fastGrowing α n < fastGrowing α (n + 1) := by
  induction α using induct generalizing n with
  | h α ih =>
  rcases e : fundamentalSequence α with (⟨_ | a⟩ | f)
  · rw [fastGrowing_zero' α e]; exact Nat.lt_succ_self _
  · have s := Step.nf (n := n) (.inl e) h
    have mono : Monotone (fastGrowing a) := monotone_nat_of_le_succ fun m => (ih a s.2 s.1 m).le
    rw [fastGrowing_succ α e]
    change (fastGrowing a)^[n] n < (fastGrowing a)^[n + 1] (n + 1)
    rw [Function.iterate_succ_apply']
    have x1 : (fastGrowing a)^[n] n ≤ (fastGrowing a)^[n] (n + 1) := mono.iterate n (Nat.le_succ n)
    have x2 : 1 ≤ (fastGrowing a)^[n] (n + 1) := by
      have : n + 1 ≤ (fastGrowing a)^[n] (n + 1) :=
        Function.id_le_iterate_of_id_le (fun m => (growth a s.1 m).1) n (n + 1)
      omega
    exact x1.trans_lt ((growth a s.1 _).2 x2)
  · have s (i : ℕ) := Step.nf (n := i) (.inr ⟨f, e, rfl⟩) h
    rw [fastGrowing_limit α e]
    exact (ih (f n) (s n).2 (s n).1 n).trans_le
      (walk_le (walk_members (n + 1) α h f e (Nat.le_succ n)) (s (n + 1)).1 (by omega))

/-! ### Step 5: domination -/

lemma walk_eventually (β α : ONote) (hβ : β.NF) (hα : α.NF) (h : ONote.repr α ≤ ONote.repr β) :
    ∃ N, ∀ n ≥ N, Walk n β α := by
  induction β using induct with
  | h β ih =>
  rcases h.eq_or_lt with eq | lt
  · rw [repr_inj.1 eq]; exact ⟨0, fun _ _ => .refl⟩
  have p := fundamentalSequence_has_prop β
  rcases e : fundamentalSequence β with (⟨_ | a⟩ | f) <;> rw [e] at p
  · have b0 : β = 0 := p
    rw [b0, repr_zero] at lt; exact absurd lt not_lt_zero
  · have s := Step.nf (n := 0) (.inl e) hβ
    obtain ⟨N, hN⟩ := ih a s.2 s.1 (Order.lt_succ_iff.1 (by rwa [p.1] at lt))
    exact ⟨N, fun n hn => .head (.inl e) (hN n hn)⟩
  · obtain ⟨i, hi⟩ := p.2.2 _ lt
    have s := Step.nf (n := i) (.inr ⟨f, e, rfl⟩) hβ
    obtain ⟨N, hN⟩ := ih (f i) s.2 s.1 hi.le
    exact ⟨max i N, fun n hn => .head (.inr ⟨f, e, rfl⟩)
      ((walk_members n β hβ f e (le_of_max_le_left hn)).trans (hN n (le_of_max_le_right hn)))⟩

/-- The successor `α + 1`. -/
lemma fs_add_one (α : ONote) (h : α.NF) : fundamentalSequence (α + 1) = .inl (some α) := by
  have key := fs_add α 1 h inferInstance
    (fun c _ e he => by
      have : e = 0 := by simpa [exps] using (show e ∈ exps (oadd 0 1 0) from he)
      rw [this, repr_zero]; exact bot_le) (by rintro ⟨⟩)
  have z : fundamentalSequence 1 = .inl (some 0) := rfl
  rw [key, z]
  have : α + 0 = α := repr_inj.1 (by rw [repr_add, repr_zero, _root_.add_zero])
  simp [shift, this]

lemma succ_lt (α : ONote) (h : α.NF) {n : ℕ} (hn : 2 ≤ n) :
    fastGrowing α n < fastGrowing (α + 1) n := by
  rw [fastGrowing_succ _ (fs_add_one α h)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  change _ < (fastGrowing α)^[2 + k] (2 + k)
  rw [show 2 + k = (k + 1) + 1 by omega, Function.iterate_succ_apply']
  have h1 := le_iterate α h (n := k + 1 + 1) (i := k + 1) (by omega)
  have h2 := (growth α h (k + 1 + 1)).1
  exact h1.trans_lt ((growth α h _).2 (by omega))

/-- `g` dominates `f`. -/
def Dominates (g f : ℕ → ℕ) : Prop := ∃ N, ∀ n ≥ N, f n < g n

lemma dominates (α β : ONote) (hα : α.NF) (hβ : β.NF) (h : ONote.repr α < ONote.repr β) :
    Dominates (fastGrowing β) (fastGrowing α) := by
  have h1 : ONote.repr (α + 1) ≤ ONote.repr β := by
    rw [repr_add, repr_one, Nat.cast_one]; exact Order.add_one_le_of_lt h
  obtain ⟨N, hN⟩ := walk_eventually β (α + 1) hβ inferInstance h1
  exact ⟨max N 2, fun n hn => (succ_lt α hα (le_of_max_le_right hn)).trans_le
    (walk_le (hN n (le_of_max_le_left hn)) hβ (by have := le_of_max_le_right hn; omega))⟩

/-! ### The examples -/

lemma ofNat_succ' (k : ℕ) : ofNat (k + 1) = ofNat k + 1 := repr_inj.1 (by simp [repr_add])

lemma fast_omega (n : ℕ) : fastGrowing omega n = fastGrowing (ofNat (n + 1)) n := by
  rw [fastGrowing_limit omega (f := fun i => ofNat (i + 1)) rfl]

lemma small_values : fastGrowing omega 2 < fastGrowing (ofNat 5) 2 ∧
    fastGrowing omega 2 = fastGrowing (ofNat 3) 2 := by
  refine ⟨?_, fast_omega 2⟩
  rw [fast_omega 2]
  exact (succ_lt (ofNat 3) inferInstance le_rfl).trans (succ_lt (ofNat 4) inferInstance le_rfl)

/-- logic.termination.fast-growing: the notations in normal form are the ordinals below ε₀, the
fundamental sequences and the functions follow the clauses of the text, and the examples hold. -/
theorem definition_agrees :
    (∀ o : Ordinal, o < ε_ 0 ↔ ∃ a : ONote, a.NF ∧ a.repr = o) ∧
    (∀ a b : ONote, a.NF → b.NF → a.repr = b.repr → a = b) ∧
    (∀ g b d : ONote, g.NF → b.NF → Above g (pow b) → ONote.repr b = ONote.repr d + 1 → d.NF →
      fundamentalSequence (g + pow b) = .inr fun n => g + oadd d n.succPNat 0) ∧
    (∀ (g b : ONote) (u : ℕ → ONote), g.NF → b.NF → Above g (pow b) →
      fundamentalSequence b = .inr u →
      fundamentalSequence (g + pow b) = .inr fun n => g + pow (u n)) ∧
    (∀ l : ONote, l.NF → Order.IsSuccLimit l.repr → ∃ u, fundamentalSequence l = .inr u ∧
      (∀ n, (u n).NF ∧ (u n).repr < (u (n + 1)).repr ∧ (u n).repr < l.repr) ∧
      (∀ o < l.repr, ∃ n, o < (u n).repr) ∧ ∀ n, fastGrowing l n = fastGrowing (u n) n) ∧
    (∀ n, fastGrowing 0 n = n + 1) ∧
    (∀ a : ONote, a.NF → ∀ n, fastGrowing (a + 1) n = (fastGrowing a)^[n] n) ∧
    (∃ u, fundamentalSequence omega = .inr u ∧ ∀ n, (u n).repr = n + 1) ∧
    (∃ u, fundamentalSequence (pow omega) = .inr u ∧ ∀ n : ℕ, (u n).repr = ω ^ (n + 1)) ∧
    (∀ n, fastGrowing (ofNat 1) n = 2 * n) ∧ (∀ n, fastGrowing (ofNat 2) n = 2 ^ n * n) ∧
    (∀ n, fastGrowing omega n = fastGrowing (ofNat (n + 1)) n) := by
  refine ⟨fun o => ⟨exists_notation o, ?_⟩, fun a b _ _ h => repr_inj.1 h, ?_, ?_, ?_,
    fun n => by simp, fun a h n => by rw [fastGrowing_succ _ (fs_add_one a h)], ?_, ?_,
    fun n => congrFun fastGrowing_one n, fun n => congrFun fastGrowing_two n, fast_omega⟩
  · rintro ⟨a, h, rfl⟩; exact repr_lt_epsilon a h
  · intro g b d hg hb ab eq hd
    have : b = d + 1 := repr_inj.1 (by rw [eq, repr_add, repr_one, Nat.cast_one])
    rw [fs_add g _ hg (NF.oadd_zero b 1) ab (by rintro ⟨⟩),
      fs_pow_succ (this ▸ fs_add_one d hd)]; rfl
  · intro g b u hg hb ab e
    rw [fs_add g _ hg (NF.oadd_zero b 1) ab (by rintro ⟨⟩), fs_pow_limit e]; rfl
  · intro l hl lim
    have p := fundamentalSequence_has_prop l
    rcases e : fundamentalSequence l with (⟨_ | a⟩ | u) <;> rw [e] at p
    · have l0 : l = 0 := p
      subst l0; exact absurd lim (by simp)
    · rw [p.1] at lim; exact absurd lim (Order.not_isSuccLimit_succ _)
    · exact ⟨u, rfl, fun n => ⟨(p.2.1 n).2.2 hl, (p.2.1 n).1, (p.2.1 n).2.1⟩, p.2.2,
        fun n => by rw [fastGrowing_limit l e]⟩
  · exact ⟨fun i => ofNat (i + 1), rfl, fun n => by rw [repr_ofNat]; push_cast; rfl⟩
  · refine ⟨fun i => pow (ofNat (i + 1)), rfl, fun n => ?_⟩
    simp only [ONote.repr, repr_ofNat]
    simp [pow_succ]

/-- logic.termination.hierarchy.proof. Parts (a) and (b) for all ordinals below ε₀, and the
closing example. -/
theorem hierarchy :
    (∀ α : ONote, α.NF → (∀ n, fastGrowing α n < fastGrowing α (n + 1)) ∧
      (∀ n, n ≤ fastGrowing α n) ∧ ∀ n ≥ 1, n < fastGrowing α n) ∧
    (∀ α β : ONote, α.NF → β.NF → ONote.repr α < ONote.repr β →
      ∃ N, ∀ n ≥ N, fastGrowing α n < fastGrowing β n) ∧
    fastGrowing (ofNat 5) 2 > fastGrowing omega 2 ∧
    fastGrowing omega 2 = fastGrowing (ofNat 3) 2 :=
  ⟨fun α h => ⟨increases α h, fun n => (growth α h n).1, fun n => (growth α h n).2⟩,
    dominates, small_values⟩

end Arche.Lessons.Termination.Hierarchy
