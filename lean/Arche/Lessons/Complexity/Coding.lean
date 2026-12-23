import Arche.Lessons.Complexity.Loops

/-!
# Polynomial time on coded data

A type is *coded* if each of its elements is given by a finite family of words. `Poly f` says
that a machine turns the code of `a` into the code of `f a` in polynomial time. These functions
are closed under composition, pairs, finite case distinctions and loops whose states stay
polynomially short.
-/

namespace Arche.Lessons.Complexity

open Function Polynomial TauCeti TauCeti.Computability TauCeti.BitPrinter
open Loops (Word)

/-! ### Printers -/

section Printers

variable {U V : Type}

lemma printer_bound {f : (V → Word) → Word} (hf : IsPoly f) :
    ∃ p : Polynomial ℕ, ∀ X n, (∀ v, (X v).length ≤ n) → (f X).length ≤ p.eval n := by
  classical
  obtain ⟨W, _, q, h⟩ := isPoly_iff.mp hf
  let l : Layout V W (V ⊕ Option W) :=
    { arg := .inl, out := .inr none, work := ⟨fun w => .inr (some w), fun _ _ h => by simpa using h⟩,
      arg_ne_out := by simp, work_ne_out := by intro w h; exact absurd (Sum.inr.inj h) (by simp),
      arg_ne_work := fun _ _ h => Sum.inl_ne_inr h }
  obtain ⟨c, hc⟩ := h _ l
  refine ⟨q, fun X n hn => ?_⟩
  exact (realizes_iff.mp hc (Sum.elim X fun _ => []) none n hn (fun _ => rfl)).1

/-- Printers can be inserted in a printer. -/
lemma printer_comp [Finite U] {g : (U → Word) → Word} (hg : IsPoly g)
    {f : (V → Word) → U → Word} (hf : ∀ u, IsPoly fun X => f X u) : IsPoly fun X => g (f X) := by
  have := Fintype.ofFinite U
  cases isEmpty_or_nonempty U with
  | inl h =>
    have : (fun X => g (f X)) = fun _ => g (fun _ => []) :=
      funext fun X => congrArg g (Subsingleton.elim _ _)
    rw [this]
    exact isPoly_const _
  | inr h =>
    choose p hp using fun u => printer_bound (hf u)
    refine Loops.isPoly_loop hf (F := id) (fun u => isPoly_arg u) h.some (fun _ => false) hg
      (fun _ => 0) (∑ u, p u) (by simp) (by simp) (by simp) ?_
    intro X n hn i hi u
    obtain rfl : i = 0 := by omega
    rw [eval_finsetSum]
    exact (hp u X n hn).trans
      (Finset.single_le_sum (f := fun u => (p u).eval n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ u))

lemma printer_ifHead {t f g : (V → Word) → Word} (test : Option Bool → Bool) (ht : IsPoly t)
    (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly fun X => if test (t X).head? then f X else g X := by
  have h := ht.bind (((hf.precomp (Sum.inr : V → Unit ⊕ V)).branch (hg.precomp Sum.inr) (.inl ())
    test))
  exact h

lemma printer_tail (v : V) : IsPoly fun X => (X v).tail := by
  have h := IsPoly.forWord (isPoly_arg v) (f := fun X : LoopArg ⊕ V → Word =>
      if (fun o : Option Bool => o.isSome) (X (.inl .index)).head? then X (.inl .bit) else [])
    ((isPoly_arg _).branch (isPoly_const []) _ _)
  convert h using 2 with X
  have aux (i : ℕ) (w : Word) : concatIndexed (fun i b bs =>
      if (fun o : Option Bool => o.isSome)
        ((Sum.elim (loopArgs i b bs) X : LoopArg ⊕ V → Word) (.inl .index)).head? then
          (Sum.elim (loopArgs i b bs) X : LoopArg ⊕ V → Word) (.inl .bit) else []) (i + 1) w = w := by
    induction w generalizing i with
    | nil => rfl
    | cons b w ih => rw [concatIndexed_cons, ih]; simp [List.replicate_succ]
  cases X v with
  | nil => rfl
  | cons b w => rw [concatIndexed_cons, aux]; simp

lemma printer_head (v : V) : IsPoly fun X => (X v).take 1 := by
  have h := (isPoly_const (V := V) [true]).branch
    ((isPoly_const [false]).branch (isPoly_const []) v (fun o => o == some false)) v
    (fun o => o == some true)
  convert h using 2 with X
  cases X v with
  | nil => rfl
  | cons b w => cases b <;> simp

lemma printer_take (v w : V) : IsPoly fun X => (X w).take (X v).length := by
  let F (Y : Fin 3 → Word) : Fin 3 → Word := ![(Y 0).tail, (Y 1).tail, Y 2 ++ (Y 1).take 1]
  let init (X : V → Word) : Fin 3 → Word := ![X v, X w, []]
  have run (X : V → Word) (i : ℕ) :
      F^[i] (init X) = ![(X v).drop i, (X w).drop i, (X w).take i] := by
    induction i with
    | zero => simp [init]
    | succ i ih =>
      rw [iterate_succ_apply', ih]
      funext u
      fin_cases u
      · simp [F]
      · simp [F]
      · simp [F, List.take_add_one]
  have key := Loops.isPoly_loop (init := init) (F := F) (g := fun Y => Y 2)
    (fun u => by
      fin_cases u
      exacts [isPoly_arg v, isPoly_arg w, isPoly_const []])
    (fun u => by
      fin_cases u
      exacts [printer_tail 0, printer_tail 1, (isPoly_arg 2).append (printer_head 1)])
    0 (·.isSome) (isPoly_arg 2) (fun X => (X v).length) X
    (fun X n hn => by simpa using hn v)
    (fun X i hi => by
      rw [run]
      simp [hi])
    (fun X => by rw [run]; simp)
    (fun X n hn i _ u => by
      rw [run, eval_X]
      have h₁ := hn v
      have h₂ := hn w
      fin_cases u
      · simp; omega
      · simp; omega
      · simp; omega)
  simp only [run] at key
  exact key

lemma printer_total [Fintype V] : IsPolyCount fun X : V → Word => ∑ v, (X v).length := by
  have h := IsPoly.flatMap_const (Finset.univ : Finset V).toList
    (fun v X => List.replicate (X v).length true) (fun v _ => isPolyCount_length v)
  convert h using 2 with X
  have aux (l : List V) : List.replicate (l.map fun v => (X v).length).sum true =
      l.flatMap fun a => List.replicate (X a).length true := by
    induction l with
    | nil => rfl
    | cons v l ih => simp [List.replicate_add, ih]
  rw [← aux, Finset.sum_map_toList]

/-- A loop with a given number of passes. The states need to be short only for the arguments
in the set `D`; a clock cuts them for the others. -/
lemma printer_iterate [Fintype V] [Finite U] {init : (V → Word) → U → Word}
    (hi : ∀ u, IsPoly fun X => init X u) {F : (U → Word) → U → Word}
    (hF : ∀ u, IsPoly fun Y => F Y u) {c : (V → Word) → Word} (hc : IsPoly c)
    (D : Set (V → Word)) (p : Polynomial ℕ)
    (hm : ∀ X ∈ D, ∀ i ≤ (c X).length, ∀ u,
      (F^[i] (init X) u).length ≤ p.eval (∑ v, (X v).length)) (u : U) :
    ∃ h, IsPoly h ∧ ∀ X ∈ D, h X = F^[(c X).length] (init X) u := by
  have := Fintype.ofFinite U
  let M (X : V → Word) : Word := List.replicate (p.eval (∑ v, (X v).length)) true
  have hM : IsPoly M := printer_total.eval p
  let I (X : V → Word) : Bool ⊕ U → Word :=
    Sum.elim (fun b => if b then c X else M X) fun u => (init X u).take (M X).length
  let G (Y : Bool ⊕ U → Word) : Bool ⊕ U → Word :=
    Sum.elim (fun b => if b then (Y (.inl true)).tail else Y (.inl false))
      fun u => (F (Y ∘ .inr) u).take (Y (.inl false)).length
  have cut {T : Type} [Fintype T] {f g : (T → Word) → Word} (hf : IsPoly f) (hg : IsPoly g) :
      IsPoly fun X => (f X).take (g X).length :=
    printer_comp (printer_take (V := Bool) true false) (f := fun X b => if b then g X else f X)
      (by rintro (_ | _) <;> simpa)
  have hI u : IsPoly fun X => I X u := by
    rcases u with (_ | _) | u
    exacts [hM, hc, cut (hi u) hM]
  have hG u : IsPoly fun X => G X u := by
    rcases u with (_ | _) | u
    exacts [isPoly_arg _, printer_tail _, cut ((hF u).precomp Sum.inr) (isPoly_arg _)]
  have clock X i : G^[i] (I X) (.inl false) = M X ∧ G^[i] (I X) (.inl true) = (c X).drop i := by
    induction i with
    | zero => simp [I]
    | succ i ih => rw [iterate_succ_apply']; simp [G, ih.1, ih.2]
  obtain ⟨pc, hpc⟩ := printer_bound hc
  obtain ⟨pM, hpM⟩ := printer_bound hM
  refine ⟨_, Loops.isPoly_loop hI hG (.inl true) (·.isSome) (isPoly_arg (.inr u))
    (fun X => (c X).length) (pc + pM) (fun X n hn => by
      rw [eval_add]; exact (hpc X n hn).trans (Nat.le_add_right _ _)) (fun X i hi => by
      rw [(clock X i).2]; simp [hi]) (fun X => by rw [(clock X _).2]; simp) ?_, ?_⟩
  · intro X n hn i hi u
    rw [eval_add]
    have h₁ := hpc X n hn
    have h₂ := hpM X n hn
    rcases u with (_ | _) | u
    · rw [(clock X i).1]; omega
    · rw [(clock X i).2, List.length_drop]; omega
    · refine le_trans ?_ (h₂.trans (Nat.le_add_left _ _))
      cases i with
      | zero => simp [I]
      | succ i => rw [iterate_succ_apply']; simp [G, (clock X i).1]
  · intro X hX
    have run (i) (hi : i ≤ (c X).length) : G^[i] (I X) ∘ .inr = F^[i] (init X) := by
      induction i with
      | zero =>
        funext u
        have := hm X hX 0 (by omega) u
        simpa [I, M] using this
      | succ i ih =>
        funext u
        have h := hm X hX (i + 1) hi u
        rw [iterate_succ_apply'] at h ⊢
        rw [iterate_succ_apply']
        simp only [comp_apply, G, Sum.elim_inr, (clock X i).1, ih (by omega)]
        exact List.take_of_length_le (by simpa [M] using h)
    exact congrFun (run _ le_rfl) u

end Printers

/-! ### Coded types -/

/-- The elements of a coded type are given by finitely many words. -/
class Coded (α : Type) where
  Slot : Type
  fin : Fintype Slot
  enc : α → Slot → Word
  inj : Injective enc

export Coded (enc Slot)

instance {α : Type} [Coded α] : Fintype (Slot α) := Coded.fin

variable {α β γ σ : Type} [Coded α] [Coded β] [Coded γ] [Coded σ]

/-- The length of a code. -/
def sz (a : α) : ℕ := ∑ u, (enc a u).length

lemma slot_le (a : α) (u : Slot α) : (enc a u).length ≤ sz a :=
  Finset.single_le_sum (f := fun u => (enc a u).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ u)

/-- A machine turns codes of `a` into codes of `f a` in polynomial time. -/
@[fun_prop]
def Poly (f : α → β) : Prop := ∀ u, ∃ g, IsPoly g ∧ ∀ a, g (enc a) = enc (f a) u

lemma Poly.size {f : α → β} (hf : Poly f) : ∃ p : Polynomial ℕ, ∀ a, sz (f a) ≤ p.eval (sz a) := by
  choose g hg h using hf
  choose p hp using fun u => printer_bound (hg u)
  refine ⟨∑ u, p u, fun a => ?_⟩
  rw [eval_finsetSum, sz]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← h u a]
  exact hp u _ _ (slot_le a)

@[fun_prop] lemma Poly.id : Poly (fun a : α => a) := fun u => ⟨_, isPoly_arg u, fun _ => rfl⟩

@[fun_prop] lemma Poly.const (b : β) : Poly (fun _ : α => b) :=
  fun u => ⟨_, isPoly_const (enc b u), fun _ => rfl⟩

@[fun_prop] lemma Poly.comp {g : β → γ} {f : α → β} (hg : Poly g) (hf : Poly f) :
    Poly (fun a => g (f a)) := by
  intro u
  obtain ⟨g', hg', h⟩ := hg u
  choose f' hf' h' using hf
  refine ⟨_, printer_comp hg' (f := fun X v => f' v X) hf', fun a => ?_⟩
  simp only [h', h]

instance : Coded Word := ⟨Unit, inferInstance, fun w _ => w, fun _ _ h => congrFun h ()⟩

@[simp] lemma enc_word (w : Word) (u) : enc w u = w := rfl
@[simp] lemma sz_word (w : Word) : sz w = w.length := by
  change ∑ _ : Unit, w.length = _; simp

lemma poly_word_iff {f : α → Word} : Poly f ↔ ∃ g, IsPoly g ∧ ∀ a, g (enc a) = f a :=
  ⟨fun h => h (), fun h _ => h⟩

/-- For functions on words `Poly` gives the machines of `IsPolyTime`. -/
theorem Poly.isPolyTime {f : Word → Word} (hf : Poly f) : IsPolyTime f := by
  obtain ⟨g, hg, h⟩ := hf ()
  apply IsPoly.isPolyTime
  have e : (fun X : Unit → Word => f (X ())) = g := funext fun X => (h (X ())).symm
  rw [e]
  exact hg

instance : Coded (α × β) where
  Slot := Slot α ⊕ Slot β
  fin := inferInstance
  enc p := Sum.elim (enc p.1) (enc p.2)
  inj := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    exact Prod.ext (Coded.inj (funext fun u => congrFun h (.inl u)))
      (Coded.inj (funext fun u => congrFun h (.inr u)))

@[simp] lemma sz_prod (p : α × β) : sz p = sz p.1 + sz p.2 := by
  change ∑ u : Slot α ⊕ Slot β, _ = _
  rw [Fintype.sum_sum_type]; rfl

@[fun_prop] lemma Poly.fst : Poly (Prod.fst : α × β → α) :=
  fun u => ⟨_, isPoly_arg (.inl u), fun _ => rfl⟩
@[fun_prop] lemma Poly.snd : Poly (Prod.snd : α × β → β) :=
  fun u => ⟨_, isPoly_arg (.inr u), fun _ => rfl⟩
lemma Poly.fst' {f : α → β × γ} (hf : Poly f) : Poly fun a => (f a).1 := Poly.fst.comp hf
lemma Poly.snd' {f : α → β × γ} (hf : Poly f) : Poly fun a => (f a).2 := Poly.snd.comp hf
@[fun_prop] lemma Poly.prodMk {f : α → β} {g : α → γ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => (f a, g a)) := by
  rintro (u | u)
  exacts [hf u, hg u]

/-- A finite type whose elements are recognised by one bit. -/
class FinCoded (Q : Type) extends Coded Q where
  finite : Fintype Q
  test : Q → Slot
  test_iff : ∀ q r, (enc r (test q)).head? = some true ↔ r = q

/-- One bit for each element. -/
@[reducible] def FinCoded.ofFintype (Q : Type) [Fintype Q] [DecidableEq Q] : FinCoded Q where
  Slot := Q
  fin := inferInstance
  enc q r := [decide (q = r)]
  inj q r h := by simpa using congrFun h r
  finite := inferInstance
  test := id
  test_iff := by simp

instance : FinCoded Bool := .ofFintype Bool
instance : FinCoded (Option Bool) := .ofFintype _

/-- Distinguish the finitely many values of `q a`. -/
lemma Poly.cases {Q : Type} [FinCoded Q] {q : α → Q} (hq : Poly q) {f : Q → α → β}
    (hf : ∀ i, Poly (f i)) : Poly (fun a => f (q a) a) := by
  intro u
  choose t ht h using hq
  choose g hg h' using fun i => hf i u
  have := FinCoded.finite (Q := Q)
  let G (l : List Q) (X : Slot α → Word) : Word := l.foldr (fun i r =>
    if (fun o => o == some true) (t (FinCoded.test i) X).head? then g i X else r) []
  have hG (l : List Q) : IsPoly (G l) := by
    induction l with
    | nil => exact isPoly_const []
    | cons i l ih => exact printer_ifHead (fun o => o == some true) (ht _) (hg i) ih
  refine ⟨_, hG Finset.univ.toList, fun a => ?_⟩
  have key (l : List Q) (hl : q a ∈ l) : G l (enc a) = g (q a) (enc a) := by
    induction l with
    | nil => simp at hl
    | cons i l ih =>
      have e : ((t (FinCoded.test i) (enc a)).head? == some true) = true ↔ q a = i := by
        rw [beq_iff_eq, h]; exact FinCoded.test_iff _ _
      change (if _ then _ else G l (enc a)) = _
      by_cases hi : q a = i
      · rw [ite_eq_left (e.mpr hi), hi]
      · rw [ite_eq_right (mt e.mp hi)]
        exact ih ((List.mem_cons.mp hl).resolve_left hi)
  rw [key _ (by simp), h']

lemma Poly.ofFin {Q : Type} [FinCoded Q] (f : Q → β) : Poly f :=
  Poly.cases (q := fun q => q) .id (f := fun i _ => f i) fun _ => .const _

@[fun_prop] lemma Poly.ite {b : α → Bool} (hb : Poly b) {f g : α → β} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => if b a then f a else g a) := by
  have := Poly.cases hb (f := fun i a => if i then f a else g a) (by rintro (_ | _) <;> simpa)
  exact this

@[fun_prop] lemma Poly.and {b c : α → Bool} (hb : Poly b) (hc : Poly c) :
    Poly (fun a => b a && c a) :=
  Poly.cases hb (f := fun i a => i && c a) fun i => (Poly.ofFin (i && ·)).comp hc
@[fun_prop] lemma Poly.or {b c : α → Bool} (hb : Poly b) (hc : Poly c) :
    Poly (fun a => b a || c a) :=
  Poly.cases hb (f := fun i a => i || c a) fun i => (Poly.ofFin (i || ·)).comp hc
@[fun_prop] lemma Poly.not {b : α → Bool} (hb : Poly b) : Poly (fun a => !b a) :=
  (Poly.ofFin (!·)).comp hb
@[fun_prop] lemma Poly.beq {b c : α → Bool} (hb : Poly b) (hc : Poly c) :
    Poly (fun a => b a == c a) :=
  Poly.cases hb (f := fun i a => i == c a) fun i => (Poly.ofFin (i == ·)).comp hc

/-- A loop with polynomially many passes through states of polynomial length. -/
theorem Poly.iterate {init : α → σ} (hi : Poly init) {F : σ → σ} (hF : Poly F) {c : α → Word}
    (hc : Poly c) (hm : ∃ p : Polynomial ℕ, ∀ a, ∀ i ≤ (c a).length,
      sz (F^[i] (init a)) ≤ p.eval (sz a)) : Poly (fun a => F^[(c a).length] (init a)) := by
  intro u
  obtain ⟨p, hp⟩ := hm
  choose i' hi' h₁ using hi
  choose F' hF' h₂ using hF
  obtain ⟨c', hc', h₃⟩ := hc ()
  have run (a : α) (i : ℕ) : (fun Y v => F' v Y)^[i] (fun v => i' v (enc a)) =
      enc (F^[i] (init a)) := by
    induction i with
    | zero => funext v; exact h₁ v a
    | succ i ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; funext v; exact h₂ v _
  obtain ⟨h, hh, e⟩ := printer_iterate (init := fun X v => i' v X) hi' (F := fun Y v => F' v Y) hF'
    hc' (Set.range (enc : α → _)) p (by
      rintro _ ⟨a, rfl⟩ i hle v
      rw [h₃] at hle
      rw [run]
      exact (slot_le _ v).trans (hp a i hle)) u
  refine ⟨h, hh, fun a => ?_⟩
  rw [e _ ⟨a, rfl⟩, run, h₃]
  rfl

end Arche.Lessons.Complexity
