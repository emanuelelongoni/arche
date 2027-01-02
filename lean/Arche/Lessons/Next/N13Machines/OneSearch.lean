import Arche.Lessons.MachinesAndEquations.RegisterMachine

/-! The configuration after a given number of steps is found without a search. -/
namespace Arche.Lessons.Next.N13Machines.OneSearch
open Arche.Lessons.MachinesAndEquations Shared Function

/-! ### Step 1: the configuration at a given time -/

/-- A configuration of a machine with `k` registers. Mathlib codes it by one number, by pairs. -/
abbrev Conf (k : ℕ) := ℕ × (Fin k → ℕ)

lemma tuple {α : Type*} [Primcodable α] {k : ℕ} {f : α → Fin k → ℕ}
    (h : ∀ i, Primrec fun a => f a i) : Primrec f :=
  Primrec.fin_curry.2 (Primrec₂.swap (Primrec.fin_curry₁.2 h))

/-- The content of the register `j`. -/
def read {k : ℕ} (j : ℕ) (c : Conf k) : ℕ := if h : j < k then c.2 ⟨j, h⟩ else 0

lemma read_prim {k : ℕ} (j : ℕ) : Primrec (read (k := k) j) := by
  unfold read
  by_cases h : j < k
  · simp only [h, dite_true]
    exact Primrec.fin_app.comp Primrec.snd (Primrec.const _)
  · simp only [h, dite_false]
    exact Primrec.const 0

/-- What one line does. -/
def act {k : ℕ} : Line → Conf k → Conf k
  | .inc j a, c => (a, fun i => if i.val = j then c.2 i + 1 else c.2 i)
  | .dec j a b, c => if read j c = 0 then (b, c.2) else
      (a, fun i => if i.val = j then c.2 i - 1 else c.2 i)

lemma act_prim {k : ℕ} (l : Line) : Primrec (act (k := k) l) := by
  have get (i : Fin k) : Primrec fun c : Conf k => c.2 i :=
    Primrec.fin_app.comp Primrec.snd (Primrec.const i)
  cases l with
  | inc j a =>
    refine Primrec.pair (Primrec.const a) (tuple fun i => ?_)
    by_cases h : i.val = j
    · simpa only [h, ite_true] using Primrec.succ.comp (get i)
    · simpa only [h, ite_false] using get i
  | dec j a b =>
    refine Primrec.ite (Primrec.eq.comp (read_prim j) (Primrec.const 0))
      (Primrec.pair (Primrec.const b) Primrec.snd)
      (Primrec.pair (Primrec.const a) (tuple fun i => ?_))
    by_cases h : i.val = j
    · simpa only [h, ite_true] using Primrec.nat_sub.comp (get i) (Primrec.const 1)
    · simpa only [h, ite_false] using get i

/-- The distinction of cases: which line is the current one. -/
def choose {k : ℕ} : Prog → ℕ → Conf k → Conf k
  | [], _, c => c
  | l :: p, m, c => if m = 0 then act l c else choose p (m - 1) c

lemma choose_prim {k : ℕ} (p : Prog) : Primrec₂ (choose (k := k) p) := by
  induction p with
  | nil => exact Primrec.snd
  | cons l p ih =>
    exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      ((act_prim l).comp Primrec.snd) (ih.comp (Primrec.pred.comp Primrec.fst) Primrec.snd)

/-- The registers of the machine as a tuple. -/
def cut (k : ℕ) (c : ℕ × (ℕ → ℕ)) : Conf k := (c.1, fun i => c.2 i)

lemma choose_eq {k : ℕ} (p : Prog) (m : ℕ) (c : Conf k) :
    choose p m c = match p[m]? with | none => c | some l => act l c := by
  induction p generalizing m with
  | nil => simp [choose]
  | cons l p ih => cases m <;> simp [choose, ih]

lemma step_eq {k : ℕ} {prog : Prog} (hM : Machine k prog) (c : ℕ × (ℕ → ℕ)) :
    cut k (next prog c) = choose prog c.1 (cut k c) := by
  rw [choose_eq]
  unfold next
  cases e : prog[c.1]? with
  | none => rfl
  | some l =>
    have hl := hM l (List.mem_of_getElem? e)
    cases l with
    | inc j a =>
      refine Prod.ext rfl (funext fun i => ?_)
      simp only [cut, act, update_apply]
      split_ifs with h
      · rw [h]
      · rfl
    | dec j a b =>
      have hr : read j (cut k c) = c.2 j := dite_eq_left hl.1
      simp only [act, hr]
      split_ifs
      · rfl
      · refine Prod.ext rfl (funext fun i => ?_)
        simp only [cut, update_apply]
        split_ifs with h
        · rw [h]
        · rfl

/-- One recursion on the time gives the line and all contents. -/
lemma conf_prim {k n : ℕ} {prog : Prog} (hM : Machine k prog) :
    Primrec₂ fun (x : Fin n → ℕ) (t : ℕ) => cut k (run prog (init x) t) := by
  have h0 : Primrec fun x : Fin n → ℕ => cut k (0, init x) := by
    refine Primrec.pair (Primrec.const 0) (tuple fun i => ?_)
    unfold init
    by_cases h : i.val < n
    · simp only [h, dite_true]
      exact Primrec.fin_app.comp Primrec.id (Primrec.const _)
    · simp only [h, dite_false]
      exact Primrec.const 0
  have h1 : Primrec₂ fun (_ : (Fin n → ℕ) × ℕ) (c : Conf k) => choose prog c.1 c :=
    (choose_prim prog).comp (Primrec.fst.comp Primrec.snd) Primrec.snd
  refine (Primrec.nat_iterate Primrec.snd (h0.comp Primrec.fst) h1).of_eq fun p => ?_
  obtain ⟨x, t⟩ := p
  change (fun c : Conf k => choose prog c.1 c)^[t] _ = cut k ((next prog)^[t] (0, init x))
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', iterate_succ_apply', ih, step_eq hM]; rfl

/-! ### Step 2: the search for the time -/

/-- `g x t = l - L(x, t)`, the distance of the current line from the last one. -/
def g (prog : Prog) {n : ℕ} (x : Fin n → ℕ) (t : ℕ) : ℕ := prog.length - (run prog (init x) t).1

/-- `u x t`, the content of the register after those of the arguments. -/
def u (prog : Prog) {n : ℕ} (x : Fin n → ℕ) (t : ℕ) : ℕ := (run prog (init x) t).2 n

lemma g_prim {k n : ℕ} {prog : Prog} (hM : Machine k prog) : Primrec₂ (g prog (n := n)) :=
  have h : Primrec₂ fun (x : Fin n → ℕ) (t : ℕ) => (cut k (run prog (init x) t)).1 :=
    Primrec.fst.comp (conf_prim hM)
  Primrec.nat_sub.comp (Primrec.const _) h

lemma u_prim {k n : ℕ} {prog : Prog} (hM : Machine k prog) (hk : n + 1 ≤ k) :
    Primrec₂ (u prog (n := n)) :=
  Primrec.fin_app.comp (Primrec.snd.comp (conf_prim hM)) (Primrec.const (⟨n, hk⟩ : Fin k))

/-- The machine only comes to existing lines. -/
lemma line_le {k : ℕ} {prog : Prog} (hM : Machine k prog) (s : ℕ → ℕ) (t : ℕ) :
    (run prog s t).1 ≤ prog.length := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [run, iterate_succ_apply']
    change (next prog (run prog s t)).1 ≤ _
    generalize run prog s t = c at ih
    unfold next
    split
    · exact ih
    · next e => exact (hM _ (List.mem_of_getElem? e)).2
    · next e =>
      have := hM _ (List.mem_of_getElem? e)
      split_ifs
      exacts [this.2.2.1, this.2.1]

/-- `g` is `0` exactly if the machine has reached the last line. -/
lemma g_zero {k n : ℕ} {prog : Prog} (hM : Machine k prog) (x : Fin n → ℕ) (t : ℕ) :
    g prog x t = 0 ↔ (run prog (init x) t).1 = prog.length := by
  have := line_le hM (init x) t
  unfold g; omega

/-- In the last line the machine stands still. -/
lemma still {prog : Prog} {s : ℕ → ℕ} {t : ℕ} (h : (run prog s t).1 = prog.length) {t' : ℕ}
    (ht : t ≤ t') : run prog s t' = run prog s t := by
  induction t', ht using Nat.le_induction with
  | base => rfl
  | succ t' _ ih =>
    rw [run, iterate_succ_apply']
    change next prog (run prog s t') = _
    rw [ih]
    unfold next
    simp [h]

lemma search {k n : ℕ} {prog : Prog} {f : (Fin n → ℕ) →. ℕ} (h : Computes k prog f) :
    (∀ x, (f x).Dom ↔ ∃ t, g prog x t = 0) ∧
      ∀ x t, g prog x t = 0 → u prog x t ∈ f x ∧ ∀ t' ≥ t, g prog x t' = 0 := by
  obtain ⟨hM, -, hc⟩ := h
  refine ⟨fun x => ?_, fun x t ht => ?_⟩
  · simp only [g_zero hM]
    exact (hc x).1.symm
  · rw [g_zero hM] at ht
    refine ⟨(hc x).2 t ht, fun t' h' => ?_⟩
    rw [g_zero hM, still ht h', ht]

/-! ### Step 3: every computable function -/

/-- One search for the time, and then the value is read. -/
lemma oneSearch {n : ℕ} {f : (Fin n → ℕ) →. ℕ} {g u : (Fin n → ℕ) → ℕ → ℕ}
    (h1 : ∀ x, (f x).Dom ↔ ∃ t, g x t = 0) (h2 : ∀ x t, g x t = 0 → u x t ∈ f x) (x : Fin n → ℕ) :
    f x = (Nat.rfind fun t => Part.some (decide (g x t = 0))).map (u x) := by
  ext y
  rw [Part.mem_map_iff]
  constructor
  · intro hy
    have hd := (h1 x).mp (Part.dom_iff_mem.mpr ⟨y, hy⟩)
    refine ⟨Nat.find hd, Nat.mem_rfind.mpr ⟨by simpa using Nat.find_spec hd, fun hm => ?_⟩,
      Part.mem_unique (h2 x _ (Nat.find_spec hd)) hy⟩
    simpa using Nat.find_min hd hm
  · rintro ⟨t, ht, rfl⟩
    exact h2 x t (by simpa using (Nat.mem_rfind.mp ht).1)

/-- logic.machines.one-search.proof. For a partial function that a register machine computes there
are primitive recursive `g` and `u` with (a) and (b). So it is computable, register machines
compute exactly the computable partial functions, and each of these is built with one search. -/
theorem cert (n : ℕ) (f : (Fin n → ℕ) →. ℕ) :
    ((∃ k prog, Computes k prog f) → ∃ g u : (Fin n → ℕ) → ℕ → ℕ, Primrec₂ g ∧ Primrec₂ u ∧
      (∀ x, (f x).Dom ↔ ∃ t, g x t = 0) ∧
      ∀ x t, g x t = 0 → u x t ∈ f x ∧ ∀ t' ≥ t, g x t' = 0) ∧
    ((∃ k prog, Computes k prog f) ↔ Partrec f) ∧
    (Partrec f → ∃ g u : (Fin n → ℕ) → ℕ → ℕ, Primrec₂ g ∧ Primrec₂ u ∧
      ∀ x, f x = (Nat.rfind fun t => Part.some (decide (g x t = 0))).map (u x)) := by
  have main : (∃ k prog, Computes k prog f) → ∃ g u : (Fin n → ℕ) → ℕ → ℕ,
      Primrec₂ g ∧ Primrec₂ u ∧ (∀ x, (f x).Dom ↔ ∃ t, g x t = 0) ∧
      ∀ x t, g x t = 0 → u x t ∈ f x ∧ ∀ t' ≥ t, g x t' = 0 := by
    rintro ⟨k, prog, h⟩
    exact ⟨g prog, u prog, g_prim h.1, u_prim h.1 h.2.1, search h⟩
  have back : Partrec f → ∃ k prog, Computes k prog f := RegisterMachine.cert.1 n f
  refine ⟨main, ⟨fun h => ?_, back⟩, fun h => ?_⟩
  · obtain ⟨g, u, hg, hu, h1, h2⟩ := main h
    have hd : Computable₂ fun (x : Fin n → ℕ) (t : ℕ) => decide (g x t = 0) :=
      (Primrec.eq.decide.comp hg (Primrec.const 0)).to_comp
    exact ((Partrec.rfind hd.partrec₂).map hu.to_comp).of_eq fun x =>
      (oneSearch h1 (fun x t ht => (h2 x t ht).1) x).symm
  · obtain ⟨g, u, hg, hu, h1, h2⟩ := main (back h)
    exact ⟨g, u, hg, hu, oneSearch h1 fun x t ht => (h2 x t ht).1⟩

end Arche.Lessons.Next.N13Machines.OneSearch
