import Arche.Lessons.OrdinalsAndArithmetic.Derivations

/-!
# From proofs in `PA` to infinite derivations

Step 3 of `logic.proof-theory.gentzen.proof` and step 5 of
`logic.proof-theory.provably-total.proof`. The conditions on heights and named numbers are a
parameter, so that the translation with a bound and the one without are the same.
-/

open Ordinal
namespace Arche.Lessons.OrdinalsAndArithmetic.Translation
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.OrdinalsAndArithmetic.Derivations
open Arche.Lessons.OrdinalsAndArithmetic.Derivations.Account
open Arche.Lessons.Undecidable.Ackermann (Bound levels level growth compose raiseLevel)

/-- The conditions `K` leave room for a proof of the size `m`. `fits k x` says that the account
`k` has reached the number `x`. -/
structure Room {I : Type} [Account I] (K : Ctl I) (m : ℕ) (fits : I → ℕ → Prop) : Prop where
  zero (k : I) : fits k 0
  le {k : I} {x y : ℕ} : x ≤ y → fits k y → fits k x
  up {k : I} {x : ℕ} (n : ℕ) : fits k x → fits (Account.up k n) x
  self (k : I) (n : ℕ) : fits (Account.up k n) n
  term {k : I} {ρ : ℕ → ℕ} {v : ℕ} : (∀ c, fits k (ρ c)) →
    (∀ x, (∀ c, ρ c ≤ x) → v ≤ ack m x) → K.num k v
  num {k : I} {n : ℕ} : fits k n → K.num k n
  fin {k : I} {n h : ℕ} : fits k n → h ≤ 2 * n + m → K.hgt k (h : Ordinal)
  omega {k : I} {h : ℕ} : h ≤ m → K.hgt k (ω + (h : Ordinal))

variable {I : Type} [Account I] {K : Ctl I} {fits : I → ℕ → Prop} {m m' : ℕ} {P : Type} {n : ℕ}

lemma Room.anti (T : Room K m fits) (h : m' ≤ m) : Room K m' fits where
  zero := T.zero
  le := T.le
  up := T.up
  self := T.self
  term a b := T.term a fun x hx => (b x hx).trans (level x h)
  num := T.num
  fin a b := T.fin a (by omega)
  omega a := T.omega (a.trans h)

lemma Room.fin' (T : Room K m fits) (k : I) {h : ℕ} (l : h ≤ m) : K.hgt k (h : Ordinal) :=
  T.fin (T.zero k) (by omega)

lemma cast_lt {a b : ℕ} (h : a < b) : (a : Ordinal.{0}) < b := by exact_mod_cast h
lemma cast_le {a b : ℕ} (h : a ≤ b) : (a : Ordinal.{0}) ≤ b := by exact_mod_cast h
lemma omega_lt {a b : ℕ} (h : a < b) : ω + (a : Ordinal.{0}) < ω + b :=
  (add_lt_add_iff_left _).2 (cast_lt h)

/-! ### The finite calculus -/

/-- Assign numbers to the parameters. -/
def as (ρ : ℕ → ℕ) : ℕ ⊕ Fin 0 → ℕ := Sum.elim ρ Fin.elim0

/-- The value of a term is bounded by a primitive recursive function of the parameters. -/
lemma term_bound (t : Tm (ℕ ⊕ Fin 0)) :
    ∃ m, ∀ (ρ : ℕ → ℕ) x, (∀ c, ρ c ≤ x) → t.ev (as ρ) ≤ ack m x := by
  induction t with
  | var y =>
    rcases y with c | i
    · exact ⟨0, fun ρ x h => (h c).trans ((growth 0).2 x).le⟩
    · exact i.elim0
  | @app k f a ih =>
    choose b hb using ih
    obtain ⟨p, hp⟩ := levels f.pr
    let q := max p (Finset.univ.sup b)
    refine ⟨q + 2, fun ρ x h => ?_⟩
    refine (raiseLevel hp (le_max_left _ _) _ (ack q x) fun j => ?_).le.trans (compose q x)
    exact (hb j ρ x h).trans (level x
      ((Finset.le_sup (f := b) (Finset.mem_univ j)).trans (le_max_right _ _)))

/-- The translation of a sequent, for all numerals in place of the parameters. -/
def Finite (Γ : Set (Fm ℕ 0)) : Prop :=
  ∃ m : ℕ, ∀ (I : Type) [Account I] (K : Ctl I) (fits : I → ℕ → Prop), Room K m fits →
    ∀ (k : I) (ρ : ℕ → ℕ), (∀ c, fits k (ρ c)) → Der K m k (m : Ordinal) (cl (as ρ) '' Γ)

lemma image_ins (e : ℕ ⊕ Fin 0 → ℕ) (A : Fm ℕ 0) (Γ : Set (Fm ℕ 0)) :
    cl e '' insert A Γ = insert (cl e A) (cl e '' Γ) := Set.image_insert_eq ..

lemma cl_param {c : ℕ} {A : Fm ℕ n} (h : ¬ A.has c) {e e' : ℕ ⊕ Fin n → ℕ}
    (h1 : ∀ d ≠ c, e (.inl d) = e' (.inl d)) (h2 : ∀ i, e (.inr i) = e' (.inr i)) :
    cl e A = cl e' A := by
  exact congrArg cls (A.sub_congr (fun p hp => by rw [h1 p (by rintro rfl; exact h hp)])
    fun i => by rw [h2 i])

/-- Step 3: the rules of the finite calculus. -/
lemma finite_calculus {Γ : Set (Fm ℕ 0)} (h : LK Γ) : Finite Γ := by
  induction h with
  | @ax Γ s t h1 h2 =>
    refine ⟨0, fun I _ K fits T k ρ hρ => ?_⟩
    by_cases h : s.ev (as ρ) = t.ev (as ρ)
    · exact .ax (T.fin' k le_rfl) ⟨_, h1, rfl⟩ (view_eq ..) h
    · exact .ax (T.fin' k le_rfl) ⟨_, h2, rfl⟩ (view_ne ..) h
  | @and Γ A B _ _ i1 i2 =>
    obtain ⟨a, ha⟩ := i1
    obtain ⟨b, hb⟩ := i2
    refine ⟨max a b + 1, fun I _ K fits T k ρ hρ => ?_⟩
    have da := ha I K fits (T.anti (by omega)) k ρ hρ
    have db := hb I K fits (T.anti (by omega)) k ρ hρ
    rw [image_ins] at da db ⊢
    have hm := T.fin' k (h := max a b) (by omega)
    refine .and (T.fin' k le_rfl) (.inl rfl) (view_and ..) (cast_lt (Nat.lt_succ_self _))
      (cast_lt (Nat.lt_succ_self _)) (da.mono le_rfl ?_ (cast_le (le_max_left _ _)) (by omega) hm)
      (db.mono le_rfl ?_ (cast_le (le_max_right _ _)) (by omega) hm)
    all_goals exact Set.insert_subset_insert (Set.subset_insert _ _)
  | @or Γ A B _ i1 =>
    obtain ⟨a, ha⟩ := i1
    refine ⟨a + 2, fun I _ K fits T k ρ hρ => ?_⟩
    have da := ha I K fits (T.anti (by omega)) k ρ hρ
    rw [image_ins, image_ins] at da
    rw [image_ins]
    -- first `Γ, A ∨ B, A`, then `Γ, A ∨ B`
    refine .or₁ (T.fin' k le_rfl) (.inl rfl) (view_or ..)
      (cast_lt (show a + 1 < a + 2 by omega)) ?_
    refine .or₂ (T.fin' k (by omega)) (.inr (.inl rfl)) (view_or ..)
      (cast_lt (show a < a + 1 by omega)) ?_
    refine da.mono le_rfl ?_ le_rfl (by omega) (T.fin' k (by omega))
    rintro x (rfl | rfl | h)
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr (.inr h))
  | @all Γ A c hΓ hA _ i1 =>
    obtain ⟨a, ha⟩ := i1
    refine ⟨a + 1, fun I _ K fits T k ρ hρ => ?_⟩
    rw [image_ins]
    refine .all (fun _ => (a : Ordinal)) (T.fin' k le_rfl) (.inl rfl) (view_all ..)
      (fun _ => cast_lt (by omega)) fun j => ?_
    -- replace the parameter by `j`
    have da := ha I K fits (T.anti (by omega)) (up k j) (Function.update ρ c j) (fun d => by
      by_cases h : d = c
      · subst h; rw [Function.update_self]; exact T.self k j
      · rw [Function.update_of_ne h]; exact T.up j (hρ d))
    rw [image_ins] at da
    refine da.mono le_rfl ?_ le_rfl (by omega) (T.fin' _ (by omega))
    rintro x (rfl | ⟨B, hB, rfl⟩)
    · left
      rw [Fm.at_, cl_sub]
      refine cl_param hA (fun d hd => ?_) fun i => ?_
      · exact Function.update_of_ne hd _ _
      · refine Fin.lastCases ?_ (fun i => i.elim0) i
        rw [snoc_last, snoc_last]
        exact Function.update_self c j ρ
    · right; right
      exact ⟨B, hB, cl_param (hΓ B hB) (fun d hd => (Function.update_of_ne hd _ _).symm)
        fun i => i.elim0⟩
  | @ex Γ A t _ i1 =>
    obtain ⟨a, ha⟩ := i1
    obtain ⟨b, hb⟩ := term_bound t
    refine ⟨max a b + 1, fun I _ K fits T k ρ hρ => ?_⟩
    have da := ha I K fits (T.anti (by omega)) k ρ hρ
    rw [image_ins] at da ⊢
    refine .ex (t.ev (as ρ)) (T.fin' k le_rfl) (.inl rfl) (view_ex ..)
      (T.term hρ fun x hx => (hb ρ x hx).trans (level x (by omega)))
      (cast_lt (show a < max a b + 1 by omega)) ?_
    refine da.mono le_rfl ?_ le_rfl (by omega) (T.fin' k (by omega))
    rintro x (rfl | h)
    · left
      rw [Fm.at_, cl_sub, comp_snoc]; rfl
    · exact .inr (.inr h)
  | @cut Γ C _ _ i1 i2 =>
    obtain ⟨a, ha⟩ := i1
    obtain ⟨b, hb⟩ := i2
    refine ⟨max a b + C.rank + 1, fun I _ K fits T k ρ hρ => ?_⟩
    have da := ha I K fits (T.anti (by omega)) k ρ hρ
    have db := hb I K fits (T.anti (by omega)) k ρ hρ
    rw [image_ins] at da db
    rw [cl_neg] at db
    exact .cut (cl (as ρ) C) (T.fin' k le_rfl) (by rw [cl_rank]; omega)
      (cast_lt (show a < _ by omega)) (cast_lt (show b < _ by omega))
      (da.mono le_rfl subset_rfl le_rfl (by omega) (T.fin' k (by omega)))
      (db.mono le_rfl subset_rfl le_rfl (by omega) (T.fin' k (by omega)))

/-! ### The axioms without quantifiers -/

/-- Truth in `ℕ`. -/
def True_ : {n : ℕ} → (P ⊕ Fin n → ℕ) → Fm P n → Prop
  | _, e, .eq s t => s.ev e = t.ev e
  | _, e, .ne s t => s.ev e ≠ t.ev e
  | _, e, .and A B => True_ e A ∧ True_ e B
  | _, e, .or A B => True_ e A ∨ True_ e B
  | _, e, .all A => ∀ k, True_ (snoc e k) A
  | _, e, .ex A => ∃ k, True_ (snoc e k) A

/-- There are no quantifiers. -/
def Open : {n : ℕ} → Fm P n → Prop
  | _, .eq _ _ => True
  | _, .ne _ _ => True
  | _, .and A B => Open A ∧ Open B
  | _, .or A B => Open A ∧ Open B
  | _, .all _ => False
  | _, .ex _ => False

/-- A true formula without quantifiers has a derivation of the height of its rank. -/
lemma open_true {r : ℕ} (k : I) (e : P ⊕ Fin n → ℕ) (A : Fm P n) : Open A → True_ e A →
    (∀ j ≤ A.rank, K.hgt k (j : Ordinal)) → ∀ Γ, cl e A ∈ Γ → Der K r k (A.rank : Ordinal) Γ := by
  induction A with
  | eq s t => intro _ h H Γ m; exact .ax (H _ le_rfl) m (view_eq ..) h
  | ne s t => intro _ h H Γ m; exact .ax (H _ le_rfl) m (view_ne ..) h
  | and A B ia ib =>
    intro o h H Γ m
    simp only [Fm.rank] at H ⊢
    exact .and (H _ le_rfl) m (view_and ..) (cast_lt (by omega)) (cast_lt (by omega))
      (ia e o.1 h.1 (fun j hj => H j (by omega)) _ (.inl rfl))
      (ib e o.2 h.2 (fun j hj => H j (by omega)) _ (.inl rfl))
  | or A B ia ib =>
    intro o h H Γ m
    simp only [Fm.rank] at H ⊢
    rcases h with h | h
    · exact .or₁ (H _ le_rfl) m (view_or ..) (cast_lt (by omega))
        (ia e o.1 h (fun j hj => H j (by omega)) _ (.inl rfl))
    · exact .or₂ (H _ le_rfl) m (view_or ..) (cast_lt (by omega))
        (ib e o.2 h (fun j hj => H j (by omega)) _ (.inl rfl))
  | all A => exact fun o => o.elim
  | ex A => exact fun o => o.elim

lemma lit_open {A : Fm P n} (h : A.IsLit) : Open A ∧ Open A.neg ∧ A.neg.IsLit := by
  cases A <;> simp_all [Fm.IsLit, Open, Fm.neg]

lemma lit_neg {A : Fm P n} (h : A.IsLit) (e : P ⊕ Fin n → ℕ) :
    True_ e A.neg ↔ ¬ True_ e A := by
  cases A <;> simp_all [Fm.IsLit, True_, Fm.neg]

lemma lit_sub {Q : Type} {l : ℕ} {A : Fm P n} (h : A.IsLit) (σ : P ⊕ Fin n → Tm (Q ⊕ Fin l))
    (e : Q ⊕ Fin l → ℕ) : (A.sub σ).IsLit ∧
    (True_ e (A.sub σ) ↔ True_ (fun x => (σ x).ev e) A) := by
  cases A <;> simp_all [Fm.IsLit, True_, Fm.sub]

/-- The axioms that are not induction axioms are true and have no quantifiers. -/
lemma axiom_true {n : ℕ} {B : Fm Empty n} (h : Ax n B) (e : Empty ⊕ Fin n → ℕ) :
    (∃ (j : ℕ) (A : Fm Empty (j + 1)) (hj : j = n), hj ▸ (Fm.imp (.and (A.sub (plug id .zero))
      (.all (.imp A (A.sub (plug Fin.castSucc (x_ (Fin.last j)).succ))))) (.all A)) = B) ∨
    (Open B ∧ True_ e B) := by
  cases h with
  | ind A => exact .inl ⟨_, A, rfl, rfl⟩
  | refl => exact .inr ⟨trivial, rfl⟩
  | @subst j A hA =>
    right
    obtain ⟨l1, t1⟩ := lit_sub hA (plug (fun i : Fin j => i.castSucc.castSucc)
      (x_ (P := Empty) (Fin.last j).castSucc)) e
    obtain ⟨l2, t2⟩ := lit_sub hA (plug (fun i : Fin j => i.castSucc.castSucc)
      (x_ (P := Empty) (Fin.last (j + 1)))) e
    refine ⟨⟨⟨trivial, (lit_open l1).2.1⟩, (lit_open l2).1⟩, ?_⟩
    change ((¬ e (.inr (Fin.last j).castSucc) = e (.inr (Fin.last (j + 1)))) ∨ True_ e (Fm.neg _)) ∨
      True_ e _
    rw [lit_neg l1, t1, t2]
    by_cases hx : e (.inr (Fin.last j).castSucc) = e (.inr (Fin.last (j + 1)))
    · by_cases hy : True_ (fun x => ((plug (fun i : Fin j => i.castSucc.castSucc)
          (x_ (P := Empty) (Fin.last j).castSucc)) x).ev e) A
      · right
        have eq : (fun x => ((plug (fun i : Fin j => i.castSucc.castSucc)
            (x_ (P := Empty) (Fin.last (j + 1)))) x).ev e) = fun x =>
            ((plug (fun i : Fin j => i.castSucc.castSucc)
              (x_ (P := Empty) (Fin.last j).castSucc)) x).ev e := by
          funext x
          rcases x with p | i
          · exact p.elim
          · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [plug, x_, Tm.ev, hx]
        rw [eq]; exact hy
      · exact .inl (.inr hy)
    · exact .inl (.inl hx)
  | succ_ne => exact .inr ⟨trivial, Nat.succ_ne_zero _⟩
  | succ_inj =>
    refine .inr ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [Fm.imp, Fm.neg, True_, Tm.ev, Tm.succ, x_, Sym.ev]
    omega
  | proj i => exact .inr ⟨trivial, rfl⟩
  | comp f u => exact .inr ⟨trivial, rfl⟩
  | prec_zero g h =>
    refine .inr ⟨trivial, ?_⟩
    simp only [True_, Tm.ev, Sym.ev]
    rfl
  | prec_succ g h =>
    refine .inr ⟨trivial, ?_⟩
    simp only [True_, Tm.ev, Sym.ev]
    change Arche.Lessons.Undecidable.Ackermann.loop _ _ _ (_ + 1) = _
    rw [Arche.Lessons.Undecidable.Ackermann.loop]
    congr 1; funext i
    refine Fin.cases rfl (fun i => ?_) i
    refine Fin.cases rfl (fun i => rfl) i

/-! ### Induction -/

/-- The chain of cuts of growing length that replaces induction. -/
lemma ladder (T : Room K m fits) {r q : ℕ} (hq : 2 * q ≤ m) {X Y : ℕ → F} {W : F}
    (hX : ∀ j, (X j).rank = q) (vW : W.view = .ex Y)
    (vY : ∀ j, (Y j).view = .and (X j) (X (j + 1)).neg) {Δ : Set F}
    (hZ : (X 0).neg ∈ Δ) (hW : W ∈ Δ) :
    ∀ (j : ℕ) (k : I), fits k j →
      Der K r k ((2 * j + 2 * q : ℕ) : Ordinal) (insert (X j) Δ) := by
  have nu : ∀ (k : I) n, K.num (up k n) n := fun k n => T.num (T.self k n)
  intro j
  induction j with
  | zero =>
    intro k f
    exact excluded nu _ (X 0) k _ (by rw [hX]; omega) (fun h hh => T.fin f (by omega))
      (.inl rfl) (.inr hZ)
  | succ j ih =>
    intro k f
    have f' := T.le (Nat.le_succ j) f
    have H : ∀ h ≤ 2 * (j + 1) + 2 * q, K.hgt k (h : Ordinal) := fun h hh => T.fin f (by omega)
    refine .ex j (H _ le_rfl) (.inr hW) vW (T.num f')
      (cast_lt (show 2 * j + 2 * q + 1 < _ by omega)) ?_
    refine .and (H _ (by omega)) (.inl rfl) (vY j) (cast_lt (Nat.lt_succ_self _))
      (cast_lt (Nat.lt_succ_self _)) ?_ ?_
    · refine (ih k f').mono le_rfl (Set.insert_subset_insert fun x hx => .inr (.inr hx))
        le_rfl le_rfl (H _ (by omega))
    · exact excluded nu _ (X (j + 1)) k _ (by rw [hX]; omega) (fun h hh => H h (by omega))
        (.inr (.inr (.inl rfl))) (.inl rfl)

/-- What is claimed of an axiom with free variables, for all numerals in their place. -/
def AxOk (n : ℕ) (B : Fm Empty n) : Prop :=
  ∃ m : ℕ, ∀ (I : Type) [Account I] (K : Ctl I) (fits : I → ℕ → Prop), Room K m fits →
    ∀ (k : I) (e : Empty ⊕ Fin n → ℕ), (∀ i, fits k (e (.inr i))) →
      Der K m k (ω + (m : Ordinal)) {cl e B}

lemma induction_ok (A : Fm Empty (n + 1)) : AxOk n
    (.imp (.and (A.sub (plug id .zero))
      (.all (.imp A (A.sub (plug Fin.castSucc (x_ (Fin.last n)).succ))))) (.all A)) := by
  refine ⟨2 * A.rank + 4, fun I _ K fits T k e he => ?_⟩
  let X : ℕ → F := fun j => cl (snoc e j) A
  let S : Fm Empty (n + 1) := A.sub (plug Fin.castSucc (x_ (Fin.last n)).succ)
  have hS : ∀ j, cl (snoc e j) S = X (j + 1) := fun j => by
    rw [cl_sub]; change cl _ A = cl _ A; congr 1; funext x
    refine snoc_cases ?_ ?_ ?_ x <;> intros <;> simp [plug, x_, Tm.ev, Tm.succ, Sym.ev]
  have hZ : cl e (A.sub (plug id .zero)).neg = (X 0).neg := by
    rw [cl_neg, cl_sub]; congr 1; change cl _ A = cl _ A; congr 1; funext x
    refine snoc_cases ?_ ?_ ?_ x <;> intros <;> simp [plug, x_, Tm.ev, Tm.zero, Sym.ev]
  let W : F := cl e (.ex (Fm.imp A S).neg)
  let U : F := cl e (.all A)
  let V : F := cl e (Fm.imp (.and (A.sub (plug id .zero)) (.all (.imp A S))) (.all A))
  let N : F := cl e (Fm.and (A.sub (plug id .zero)) (.all (.imp A S))).neg
  have vV : V.view = .or N U := rfl
  have vN : N.view = .or (X 0).neg W := by rw [← hZ]; rfl
  have vW : W.view = .ex fun j => cl (snoc e j) (Fm.imp A S).neg := view_ex ..
  have vY : ∀ j, (cl (snoc e j) (Fm.imp A S).neg).view = .and (X j) (X (j + 1)).neg := by
    intro j
    rw [← hS, ← cl_neg]
    simp only [Fm.imp, Fm.neg, Fm.neg_neg]; rfl
  change Der K _ k _ {V}
  have H : ∀ h ≤ 2 * A.rank + 4, K.hgt k (ω + (h : Ordinal)) := fun h hh => T.omega hh
  have H0 : K.hgt k ω := by simpa only [Nat.cast_zero, add_zero] using H 0 (by omega)
  have big := H (2 * A.rank + 4) le_rfl
  have w1 : (ω : Ordinal) < ω + ((1 : ℕ) : Ordinal) := by simp
  refine Der.mono (α := ω + ((4 : ℕ) : Ordinal)) ?_ le_rfl subset_rfl
    ((add_le_add_iff_left _).2 (cast_le (by omega))) le_rfl big
  refine .or₂ (H 4 (by omega)) rfl vV (omega_lt (show 3 < 4 by omega)) ?_
  refine .or₁ (H 3 (by omega)) (.inr rfl) vV (omega_lt (show 2 < 3 by omega)) ?_
  refine .or₁ (H 2 (by omega)) (.inl rfl) vN (omega_lt (show 1 < 2 by omega)) ?_
  refine .or₂ (H 1 (by omega)) (.inr (.inl rfl)) vN w1 ?_
  refine .all (fun j => ((2 * j + 2 * A.rank : ℕ) : Ordinal)) H0 (.inr (.inr (.inr (.inl rfl))))
    (view_all ..) (fun j => natCast_lt_omega0 _) fun j => ?_
  refine ladder T (q := A.rank) (by omega) (X := X) (fun j => cl_rank _ _) vW vY ?_ ?_
    j _ (T.self k j)
  · exact .inr (.inl rfl)
  · exact .inl rfl

lemma ax_ok {B : Fm Empty n} (h : Ax n B) : AxOk n B := by
  rcases axiom_true h (fun _ => 0) with ⟨j, A, rfl, rfl⟩ | ⟨o, _⟩
  · exact induction_ok A
  refine ⟨B.rank, fun I _ K fits T k e he => ?_⟩
  rcases axiom_true h e with ⟨j, A, rfl, rfl⟩ | ⟨o, t⟩
  · exact o.2.elim
  · exact (open_true k e B o t (fun j hj => T.fin' k hj) _ rfl).mono le_rfl subset_rfl
      le_add_self le_rfl (T.omega le_rfl)

/-- Each `∀` in front adds `1` to the height. -/
lemma close_ok : ∀ (n : ℕ) (B : Fm Empty n), AxOk n B → AxOk 0 B.close
  | 0, _, h => h
  | n + 1, B, ⟨m, h⟩ => by
    refine close_ok n _ ⟨m + 1, fun I _ K fits T k e he => ?_⟩
    refine .all (fun _ => ω + (m : Ordinal)) (T.omega le_rfl) rfl (view_all ..)
      (fun _ => omega_lt (by omega)) fun j => ?_
    refine (h I K fits (T.anti (by omega)) (up k j) (snoc e j) fun i => ?_).mono le_rfl
      (by rintro x rfl; exact .inl rfl) le_rfl (by omega) (T.omega (by omega))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [snoc_last]; exact T.self k j
    · rw [snoc_cast]; exact T.up j (he i)

/-! ### The cuts with the axioms -/

/-- `Γ` has a derivation of a height `ω + m` with cuts of finitely many ranks. -/
def Prov (Γ : Set F) : Prop :=
  ∃ m : ℕ, ∀ (I : Type) [Account I] (K : Ctl I) (fits : I → ℕ → Prop), Room K m fits →
    ∀ k : I, Der K m k (ω + (m : Ordinal)) Γ

lemma axiom_prov {E : Fm Empty 0} (h : IsAxiom E) : Prov {cls E} := by
  obtain ⟨n, B, hB, rfl⟩ := h
  obtain ⟨m, hm⟩ := close_ok n B (ax_ok hB)
  refine ⟨m, fun I _ K fits T k => ?_⟩
  have := hm I K fits T k (fun _ => 0) fun _ => T.zero k
  rwa [cl_closed] at this

lemma Prov.cut {C : F} {Γ : Set F} : Prov {C} → Prov (insert C.neg Γ) → Prov Γ := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨max a b + C.rank + 1, fun I _ K fits T k => ?_⟩
  exact .cut C (T.omega le_rfl) (by omega) (omega_lt (show a < _ by omega))
    (omega_lt (show b < _ by omega))
    ((ha I K fits (T.anti (by omega)) k).mono le_rfl (by rintro x rfl; exact .inl rfl)
      le_rfl (by omega) (T.omega (by omega)))
    ((hb I K fits (T.anti (by omega)) k).mono le_rfl subset_rfl le_rfl (by omega)
      (T.omega (by omega)))

/-- The translation of a proof in `PA`. -/
theorem translation {A : Fm Empty 0} (h : PA A) : Prov {cls A} := by
  obtain ⟨L, fin, ax, d⟩ := h
  have start : Prov ((fun E => (cls E).neg) '' L ∪ {cls A}) := by
    obtain ⟨m, hm⟩ := finite_calculus d
    refine ⟨m, fun I _ K fits T k => ?_⟩
    refine (hm I K fits T k (fun _ => 0) fun _ => T.zero k).mono le_rfl ?_ le_add_self le_rfl
      (T.omega le_rfl)
    rintro _ ⟨B, rfl | ⟨E, hE, rfl⟩, rfl⟩
    · right; exact cl_emb _ A
    · left; exact ⟨E, hE, by rw [cl_neg, cl_emb]⟩
  clear d
  induction L, fin using Set.Finite.induction_on with
  | empty => simpa using start
  | @insert E L _ _ ih =>
    refine ih (fun E' h => ax E' (.inr h)) ((axiom_prov (ax E (.inl rfl))).cut ?_)
    rwa [Set.image_insert_eq, Set.insert_union] at start

end Arche.Lessons.OrdinalsAndArithmetic.Translation
