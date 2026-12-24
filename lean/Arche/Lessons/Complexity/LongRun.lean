import Arche.Lessons.Complexity.Simulate

/-!
# Machines with an arbitrary time bound

A loop on coded states is turned into a finite stack machine whose time is the number of passes
times a polynomial. The number of passes is not restricted, so this also gives machines that
run for exponential time.
-/

namespace Arche.Lessons.Complexity

open Function Polynomial Turing TauCeti TauCeti.Computability TauCeti.BitPrinter
open Loops (Word Ev)

open private Program.compile Program.entry Program.labelFintype Program.Label Program.config
  Program.Eval.compile from TauCeti.Computability.TuringMachine.StructuredProgram

variable {σ : Type} [Coded σ]

/-- A structured program is a finite stack machine with the same number of steps. This is
`Program.exists_tm2ComputableInPolyTime` of TauCeti for an arbitrary time bound. -/
theorem machineOfProgram {K τ : Type} [DecidableEq K] [Finite K] [Finite τ]
    (p : Program (fun _ : K => Bool) τ) (io : K) (init : τ) (f : Word → Word) (T : ℕ → ℕ)
    (hrun : ∀ x : Word, ∃ n ≤ T x.length, Program.Eval p (init, update (fun _ => []) io x) n
      (init, update (fun _ => []) io (f x))) :
    ∃ M : TM2ComputableInTime (id : Word → Word) id f, M.time = T := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite τ
  let _ := Program.labelFintype p
  let M : FinTM2 :=
    { K := K, k₀ := io, k₁ := io, Γ := fun _ => Bool, Λ := Program.Label p,
      main := Program.entry p, σ := τ, initialState := init, m := Program.compile p id none }
  choose n hn hstep using hrun
  refine ⟨{ tm := M, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _, time := T,
            outputsFun := fun x => ⟨⟨n x, ?_⟩, hn x⟩ }, rfl⟩
  have hi : initList M x = Program.config (some (Program.entry p))
      (init, update (fun _ => []) io x) :=
    congrArg (TM2.Cfg.mk (some (Program.entry p)) init) (initList_stk M x)
  have hf : haltList M (f x) = Program.config none (init, update (fun _ => []) io (f x)) :=
    congrArg (TM2.Cfg.mk none init) (haltList_stk M (f x))
  simp only [FinTM2.step, Equiv.refl, List.map_id, Option.map_some, id_eq, hi, hf]
  exact Program.Eval.compile (hstep x) M.m id none fun _ => rfl

/-- Repeat `F` while `go` holds. There are at most `T n` passes on words of length `n`, and the
states have polynomial length. Then a machine finds the last state in time `(T n + 1) * q n`. -/
theorem longRun {init : Word → σ} (hi : Poly init) {F : σ → σ} (hF : Poly F) {go : σ → Bool}
    (hg : Poly go) {out : σ → Word} (ho : Poly out) (N : Word → ℕ) (T : ℕ → ℕ)
    (hT : ∀ x, N x ≤ T x.length) (hgo : ∀ x, ∀ i < N x, go (F^[i] (init x)) = true)
    (hstop : ∀ x, go (F^[N x] (init x)) = false) (p : Polynomial ℕ)
    (hp : ∀ x, ∀ i ≤ N x, sz (F^[i] (init x)) ≤ p.eval x.length) :
    ∃ q : Polynomial ℕ, ∃ M : TM2ComputableInTime (id : Word → Word) id
      (fun x => out (F^[N x] (init x))), ∀ n, M.time n = (T n + 1) * q.eval n := by
  classical
  let I (x : Word) : Word × σ := ([go (init x)], init x)
  let G (s : Word × σ) : Word × σ := ([go (F s.2)], F s.2)
  have hI : Poly I := (Poly.bit.comp (hg.comp hi)).prodMk hi
  have hG : Poly G := by
    have h := hF.comp (Poly.snd (α := Word))
    exact (Poly.bit.comp (hg.comp h)).prodMk h
  have run (x : Word) (i : ℕ) :
      G^[i] (I x) = ([go (F^[i] (init x))], F^[i] (init x)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', ih, iterate_succ_apply']
  choose I' hI' e₁ using hI
  choose G' hG' e₂ using hG
  obtain ⟨o', ho', e₃⟩ := ho.comp (Poly.snd (α := Word)) ()
  have run' (x : Word) (i : ℕ) : (fun Y v => G' v Y)^[i] (fun v => I' v (enc x)) =
      enc (([go (F^[i] (init x))], F^[i] (init x)) : Word × σ) := by
    rw [← run]
    induction i with
    | zero => funext v; exact e₁ v x
    | succ i ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; funext v; exact e₂ v _
  obtain ⟨W, hW, q, h⟩ := Loops.loopRun (V := Unit) hI' hG' (.inl () : Unit ⊕ Slot σ)
    (· == some true) ho'
  let K := Option (Option W)
  let l : Layout Unit W K :=
    { arg := fun _ => none, out := some none,
      work := ⟨fun w => some (some w), fun _ _ h => Option.some.inj (Option.some.inj h)⟩,
      arg_ne_out := by simp, work_ne_out := (by intro w h; cases h),
      arg_ne_work := (by intro _ w h; cases h) }
  obtain ⟨c, hc⟩ := h K l
  let r : Polynomial ℕ := X + p + 1
  let prog : Code K := .seq c (.seq (Program.clear (none : K)) (Program.transfer l.out none false))
  obtain ⟨M, hM⟩ := machineOfProgram prog none ((), none) (fun x => out (F^[N x] (init x)))
    (fun n => (T n + 1) * (4 * q.comp r + 3 * X + 4).eval n) (fun x => by
      let S : K → Word := update (fun _ => []) none x
      have hS : S ∘ l.arg = enc x := by funext v; simp [S, l]
      have key := hc S none (N x) (r.eval x.length)
        (fun v => by
          have := congrFun hS v
          simp only [comp_apply] at this
          rw [this]; simp only [enc_word, r, eval_add, eval_X, eval_one]; omega)
        (fun w => by simp [S, l])
        (fun i hlt => by rw [hS, run', hgo x i hlt]; rfl)
        (by rw [hS, run', hstop x]; rfl)
        (fun i hle v => by
          rw [hS, run']
          have h₁ := hp x i hle
          simp only [r, eval_add, eval_X, eval_one]
          rcases v with v | v
          · change 1 ≤ _; omega
          · exact (slot_le (F^[i] (init x)) v).trans (by omega))
      rw [hS, run', e₃] at key
      obtain ⟨hlen, t, ht, r', he⟩ := key
      change (out (F^[N x] (init x))).length ≤ _ at hlen
      change Ev c none S t r' (update S l.out ((out (F^[N x] (init x))).reverse ++ S l.out)) at he
      set y := out (F^[N x] (init x))
      have hout : S l.out = [] := by simp [S, l]
      rw [hout, List.append_nil] at he
      have hne : (none : K) ≠ l.out := by simp [l]
      obtain ⟨u, hu, h₁⟩ := Program.eval_clear_update (Γ := fun _ : K => Bool) (fun _ => []) hne
        rfl () r' x y.reverse
      obtain ⟨v, hv, h₂⟩ := Program.eval_transfer_reversed (fun _ : K => ([] : Word)) hne rfl rfl ()
        none y false
      refine ⟨v + u + t, ?_, .seq he (.seq h₁ h₂)⟩
      simp only [eval_add, eval_mul, eval_comp, eval_X, eval_ofNat]
      have h₃ : v + u ≤ 3 * eval (eval x.length r) q + 3 * x.length + 4 := by omega
      nlinarith [Nat.zero_le (T x.length * (3 * eval (eval x.length r) q + 3 * x.length + 4)),
        Nat.mul_le_mul_right (eval (eval x.length r) q) (Nat.succ_le_succ (hT x))])
  exact ⟨_, M, fun n => by rw [hM]⟩

end Arche.Lessons.Complexity
