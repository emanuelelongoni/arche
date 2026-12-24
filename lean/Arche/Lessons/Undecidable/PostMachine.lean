import Mathlib.Computability.TuringMachine.ToPartrec
import Arche.Lessons.Undecidable.Halting

/-! What grp.undecidable.modular-halting.proof quotes, first part: some Turing machine does not
allow to decide from which inputs it stops. Mathlib's translation of programs into machines is
used. -/
namespace Arche.Lessons.Undecidable.PostMachine
open Turing PartrecToTM2

/-- Mathlib's binary digits of a number, written with lists of Booleans. -/
lemma digits (n : ℕ) : trNat n = (Nat.bits n).map fun b => cond b Γ'.bit1 Γ'.bit0 := by
  induction n using Nat.binaryRec' with
  | zero => simp [trNat, trNum]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.map_cons, ← ih]
    rcases n.eq_zero_or_pos with rfl | hn
    · obtain rfl := h rfl
      simp [trNat, trNum, Nat.bit]
      rfl
    · obtain ⟨p, hp⟩ : ∃ p, (n : Num) = Num.pos p := by
        rcases e : (n : Num) with _ | p
        · have := congrArg (fun x : Num => (x : ℕ)) e
          simp at this; omega
        · exact ⟨p, rfl⟩
      have : ((Nat.bit b n : ℕ) : Num) = Num.pos (cond b (PosNum.bit1 p) (PosNum.bit0 p)) := by
        rw [← Num.ofNat'_eq] at hp ⊢
        rw [Num.ofNat'_bit, hp]
        cases b <;> rfl
      rw [trNat, trNat, this, hp]
      cases b <;> rfl

lemma computable_bits : Computable Nat.bits := by
  have h : Primrec₂ fun (_ : Unit) n => Nat.bits n := by
    refine Primrec.nat_strong_rec _
      (g := fun _ L => if L.length = 0 then some [] else
        some (Nat.bodd L.length :: (L[L.length / 2]?).getD [])) ?_ ?_
    · have hl : Primrec fun p : Unit × List (List Bool) => p.2.length :=
        Primrec.list_length.comp Primrec.snd
      refine Primrec.ite (Primrec.eq.comp hl (Primrec.const 0)) (Primrec.const _) ?_
      refine Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.nat_bodd.comp hl) ?_)
      exact Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd
        (Primrec.nat_div.comp hl (Primrec.const 2))) (Primrec.const [])
    · intro _ n
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · have h2 : n / 2 < n := Nat.div_lt_self hn (by omega)
        simp only [List.length_map, List.length_range, hn.ne', ite_false]
        rw [List.getElem?_map, List.getElem?_range h2]
        simp only [Option.map_some, Option.getD_some, Option.some.injEq]
        have := Nat.bits_append_bit (n / 2) (Nat.bodd n) (by
          intro h
          have : n = 1 := by omega
          subst this; rfl)
        rw [← this, ← Nat.div2_val, Nat.bit_bodd_div2]
  exact (h.comp (Primrec.const ()) Primrec.id).to_comp

/-- The word on the tape for the number `n`. -/
noncomputable def input (n : ℕ) : List (TM2to1.Γ' K' fun _ => Γ') :=
  TM2to1.trInit K'.main (trList [n])

lemma map_three {A B C D : Type*} (g : A → B) (h : B → C) (k : C → D) (L : List A) :
    ((L.map g).reverse.map h).map k = (L.map fun a => k (h (g a))).reverse := by simp

lemma computable_input (c : TM2to1.Γ' K' (fun _ => Γ') → ℕ) :
    Computable fun n => (input n).map c := by
  let f : Bool → ℕ := fun b =>
    c (false, Function.update (fun _ => none) K'.main (some (cond b Γ'.bit1 Γ'.bit0)))
  let y : ℕ := c (true, Function.update (fun _ => none) K'.main (some Γ'.cons))
  have e (n : ℕ) : (input n).map c = y :: ((Nat.bits n).map f).reverse := by
    have e1 : (trList [n]).reverse =
        Γ'.cons :: ((Nat.bits n).map fun b => cond b Γ'.bit1 Γ'.bit0).reverse := by
      simp only [trList, digits, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
    unfold input TM2to1.trInit
    rw [e1]
    exact congrArg (y :: ·) (map_three _ _ c _)
  simp only [e]
  have hf : Primrec f := Primrec.dom_finite f
  exact Computable.list_cons.comp (Computable.const y) (Primrec.list_reverse.to_comp.comp
    ((Primrec.list_map Primrec.id (hf.comp Primrec.snd).to₂).to_comp.comp computable_bits))

theorem exists_machine : ∃ (Λ : Type) (_ : Inhabited Λ) (S : Finset Λ)
    (M : TM0.Machine (TM2to1.Γ' K' fun _ => Γ') Λ), TM0.Supports M ↑S ∧
      ¬ ComputablePred fun n => (TM0.eval M (input n)).Dom := by
  have hp : Nat.Partrec' fun v : List.Vector ℕ 1 => Universal.φ v.head v.head := by
    have : Partrec fun n : ℕ => Universal.φ n n :=
      Universal.universal.comp Computable.id Computable.id
    exact Nat.Partrec'.part_iff₁.mpr this
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code hp
  let i : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  let M₁ := TM2to1.tr (Γ := fun _ : K' => Γ') tr
  let M₀ := TM1to0.tr M₁
  refine ⟨_, inferInstance, TM1to0.trStmts M₁ (TM2to1.trSupp tr (codeSupp c Cont'.halt)), M₀,
    TM1to0.tr_supports M₁ (TM2to1.tr_supports tr (tr_supports c Cont'.halt)), ?_⟩
  intro h
  apply Halting.diagonal
  refine h.of_eq fun n => ?_
  rw [TM1to0.tr_eval]
  refine (TM2to1.tr_eval_dom tr K'.main (trList [n])).trans ?_
  have h1 : (TM2.eval tr K'.main (trList [n])).Dom ↔
      (StateTransition.eval (TM2.step tr) (init c [n])).Dom := by
    have : (TM2.init K'.main (trList [n]) : TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')) =
        init c [n] := by
      simp only [TM2.init, init]
      congr 1
      funext k; cases k <;> rfl
    change (StateTransition.eval (TM2.step tr) (TM2.init K'.main (trList [n]))).Dom ↔ _
    rw [this]
  rw [h1, tr_eval]
  have := hc ⟨[n], rfl⟩
  change c.eval [n] = _ at this
  rw [this]; rfl
end Arche.Lessons.Undecidable.PostMachine
