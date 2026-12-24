import Arche.Lessons.Complexity.Lists
import TauCeti.Computability.TuringMachine.Window

/-!
# Every machine is a subroutine

`IsPolyTime f` gives some finite stack machine for `f`, with any alphabets and states. Here it is
simulated step by step on coded configurations, so that `f` becomes a function in the sense of
`Poly` and can be composed with others or called in a loop. Hence functions computed in
polynomial time can be composed: the first machine writes a word of polynomial length, and the
second runs for a polynomial number of steps on that word.
-/

namespace Arche.Lessons.Complexity

open Function Polynomial Turing TauCeti TauCeti.Computability TauCeti.BitPrinter
open Loops (Word)

variable {α β : Type} [Coded α] [Coded β]

lemma Poly.ofSlots {f : α → β} (h : ∀ u, Poly fun a => enc (f a) u) : Poly f := fun u => h u ()

lemma Poly.slot (u : Slot α) : Poly fun a : α => enc a u := fun _ => ⟨_, isPoly_arg u, fun _ => rfl⟩

@[fun_prop] lemma Poly.drop {f : α → Word} (n : ℕ) (hf : Poly f) : Poly fun a => (f a).drop n := by
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa only [List.tail_drop] using ih.tail

lemma Poly.allConst {ι : Type} (l : List ι) {f : ι → α → Bool} (hf : ∀ i ∈ l, Poly (f i)) :
    Poly fun a => l.all fun i => f i a := by
  induction l with
  | nil => exact .const _
  | cons i l ih =>
    simp only [List.all_cons]
    exact (hf i (by simp)).and (ih fun j hj => hf j (by simp [hj]))

section

variable (tm : FinTM2)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Configurations in which only finitely many letters occur. -/
abbrev Conf := {c : tm.Cfg // tm.UsesActiveLetters c}

variable {tm} in
abbrev Conf.stack (c : Conf tm) (k : tm.K) : List (tm.Letter k) := tm.activeStack c.1 c.2 k

/-- One place for each control state and for each letter of each stack. -/
abbrev ConfSlot := (Option tm.Λ × tm.σ) ⊕ (Σ k, tm.Letter k)

lemma marks_inj {A : Type} [DecidableEq A] {l m : List A}
    (h : ∀ a, l.map (fun b => decide (b = a)) = m.map fun b => decide (b = a)) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons b m => simpa using h b
  | cons b l ih => cases m with
    | nil => simpa using h b
    | cons c m =>
      have := h b
      simp only [List.map_cons, decide_true, List.cons.injEq] at this
      obtain rfl : c = b := by simpa using this.1.symm
      rw [ih fun a => (List.cons.inj (h a)).2]

open Classical in
/-- One bit for each control state, and for each letter of each stack the word of its places. -/
noncomputable instance [Finite (tm.Γ tm.k₁)] : Coded (Conf tm) where
  Slot := ConfSlot tm
  fin := Fintype.ofFinite _
  enc c := Sum.elim (fun q => [decide ((c.1.l, c.1.var) = q)])
    fun x => (c.stack x.1).map fun b => decide (b = x.2)
  inj := by
    rintro ⟨⟨l, v, S⟩, hc⟩ ⟨⟨l', v', S'⟩, hc'⟩ h
    have h₁ := congrFun h (.inl (l', v'))
    simp only [Sum.elim_inl, List.cons.injEq, decide_true, decide_eq_true_eq, and_true,
      Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    have h₂ : S = S' := by
      funext k
      have : tm.activeStack ⟨l, v, S⟩ hc k = tm.activeStack ⟨l, v, S'⟩ hc' k := by
        apply marks_inj
        intro a
        have := congrFun h (.inr ⟨k, a⟩)
        simp only [Sum.elim_inr] at this
        convert this
      have h₄ := congrArg List.unattach this
      exact (tm.unattach_activeStack _ hc k).symm.trans
        (h₄.trans (tm.unattach_activeStack _ hc' k))
    subst h₂
    rfl

variable [Finite (tm.Γ tm.k₁)]

open Classical in
noncomputable instance : FinCoded tm.Window :=
  let _ := Fintype.ofFinite tm.Window
  .ofFintype tm.Window

open Classical in
lemma poly_window : Poly fun c : Conf tm => FinTM2.Window.ofCfg c.1 c.2 := by
  let _ (k : tm.K) : Fintype (tm.Letter k) := Fintype.ofFinite _
  apply Poly.ofSlots
  intro (w : tm.Window)
  let same (c : Conf tm) : Bool := decide ((c.1.l, c.1.var) = w.control) &&
    (Finset.univ : Finset tm.K).toList.all fun k => (List.range tm.readDepth).all fun i =>
      (Finset.univ : Finset (tm.Letter k)).toList.all fun a =>
        decide ((((c.stack k).map fun b => decide (b = a)).drop i).head? =
          (((w.prefixes k).val.map fun b => decide (b = a)).drop i).head?)
  have hs : Poly same := by
    refine Poly.and ?_ (Poly.allConst _ fun k _ => Poly.allConst _ fun i _ =>
      Poly.allConst _ fun a _ => ?_)
    · have h := (Poly.ofFin (fun o : Option Bool => o == some true)).comp
        (Poly.slot (α := Conf tm) (Sum.inl w.control : ConfSlot tm)).head?
      convert h using 2 with c
      change _ = ([decide ((c.1.l, c.1.var) = w.control)].head? == some true)
      by_cases h : (c.1.l, c.1.var) = w.control <;> simp [h]
    · exact Poly.comp (g := fun o : Option Bool => decide (o =
        (((w.prefixes k).val.map fun b => decide (b = a)).drop i).head?)) (Poly.ofFin _)
        (Poly.head? (Poly.drop i (Poly.slot (α := Conf tm) (Sum.inr ⟨k, a⟩ : ConfSlot tm))))
  have h := Poly.bit.comp hs
  convert h using 2 with c
  have e : enc (FinTM2.Window.ofCfg c.1 c.2) w = [decide (FinTM2.Window.ofCfg c.1 c.2 = w)] := rfl
  rw [e]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Finset.mem_toList,
    Finset.mem_univ, true_implies, List.mem_range, List.head?_drop, List.getElem?_map]
  constructor
  · rintro rfl
    refine ⟨rfl, fun k i hi a => ?_⟩
    rw [FinTM2.Window.val_prefixes_ofCfg, List.getElem?_take_of_lt hi]
  · rintro ⟨h₁, h₂⟩
    apply FinTM2.Window.ext h₁
    funext k
    apply Subtype.ext
    rw [FinTM2.Window.val_prefixes_ofCfg]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < tm.readDepth
    · rw [List.getElem?_take_of_lt hi]
      have h := h₂ k i hi
      change (∀ a, Option.map _ (tm.activeStack c.1 c.2 k)[i]? = _) at h
      generalize (tm.activeStack c.1 c.2 k)[i]? = x at h ⊢
      generalize (w.prefixes k).val[i]? = y at h ⊢
      rcases x with _ | x <;> rcases y with _ | y
      · rfl
      · simpa using h y
      · simpa using h x
      · have := h x
        simp only [Option.map_some, decide_true, Option.some.injEq] at this
        rw [show y = x by simpa using this.symm]
    · rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none ((w.prefixes k).2.trans (by omega))]

/-- One step of the machine. -/
def stepConf (c : Conf tm) : Conf tm :=
  ⟨tm.stepOrStay c.1, tm.usesActiveLetters_stepOrStay c.1 c.2⟩

open Classical in
lemma poly_stepConf : Poly (stepConf tm) := by
  apply Poly.ofSlots
  intro (u : ConfSlot tm)
  rcases u with q | ⟨k, a⟩
  · refine Poly.comp (g := fun w : tm.Window =>
      [decide (((tm.stepOrStay w.toCfg).l, (tm.stepOrStay w.toCfg).var) = q)])
      (Poly.ofFin _) (poly_window tm) |> fun h => ?_
    convert h using 2 with c
    change [decide ((_, _) = q)] = _
    rw [show (stepConf tm c).1 = _ from FinTM2.Window.stepOrStay_eq_append_nextPrefix c.1 c.2]
  · have h := Poly.cases (poly_window tm) (f := fun w c =>
      (w.nextPrefix k).map (fun b => decide (b = a)) ++
        (enc c (Sum.inr ⟨k, a⟩ : ConfSlot tm) : Word).drop tm.readDepth)
      fun w => (Poly.const _).append (Poly.drop _ (Poly.slot _))
    convert h using 2 with c
    change (tm.activeStack _ _ k).map _ = _ ++ ((tm.activeStack c.1 c.2 k).map _).drop _
    rw [← List.map_drop, ← List.map_append, ← FinTM2.Window.activeStack_stepOrStay]
    rfl

end

/-- The machine of `f` is run on coded configurations. -/
theorem Poly.ofPolyTime {f : Word → Word} (hf : IsPolyTime f) : Poly f := by
  classical
  obtain ⟨M⟩ := isPolyTime_iff.mp hf
  let tm := M.tm
  have : Finite (tm.Γ tm.k₁) := Finite.of_injective _ M.outputAlphabet.injective
  let e := M.inputAlphabet.symm
  let init (x : Word) : Conf tm := ⟨initList tm (x.map e), tm.usesActiveLetters_initList _⟩
  have hinit : Poly init := by
    apply Poly.ofSlots
    intro (u : ConfSlot tm)
    rcases u with q | ⟨k, a⟩
    · exact Poly.const [decide ((some tm.main, tm.initialState) = q)]
    · by_cases hk : k = tm.k₀
      · subst hk
        have h := Poly.comp (g := fun w : Word => w.flatMap fun b => [decide (e b = a.1)])
          (fun _ => ⟨_, isPoly_flatMap () _, fun _ => rfl⟩) (Poly.id (α := Word))
        convert h using 2 with x
        change (tm.activeStack (initList tm (x.map e)) _ tm.k₀).map _ = _
        have h₁ : (tm.activeStack (initList tm (x.map e)) (init x).2 tm.k₀).map
            (fun b => decide (b = a)) = ((initList tm (x.map e)).stk tm.k₀).map
              fun b => decide (b = a.1) := by
          conv_rhs => rw [← FinTM2.unattach_activeStack tm _ (init x).2 tm.k₀]
          rw [List.unattach, List.map_map]
          exact List.map_congr_left fun b _ => by simp [Subtype.ext_iff]
        rw [h₁]
        simp [initList, List.map_eq_flatMap, List.flatMap_assoc]
      · have h : Poly fun _ : Word => ([] : Word) := .const _
        convert h using 2 with x
        change (tm.activeStack (initList tm (x.map e)) _ k).map _ = _
        have : (tm.activeStack (initList tm (x.map e)) (init x).2 k).length = 0 := by
          rw [FinTM2.length_activeStack]; simp [initList, hk]
        rw [List.eq_nil_of_length_eq_zero this]; rfl
  have run (x : Word) (i : ℕ) : ((stepConf tm)^[i] (init x)).1 =
      tm.stepOrStay^[i] (initList tm (x.map e)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  let Q := Fintype.card (Slot (Conf tm))
  have hrun := Poly.iterate hinit (poly_stepConf tm) (c := fun x : Word =>
    List.replicate (M.time.eval x.length) true) (Poly.clock _ .id)
    ⟨C Q * (1 + X + C tm.maxNextPrefixLength * M.time), fun x i hi => by
      rw [List.length_replicate] at hi
      simp only [eval_mul, eval_add, eval_one, eval_C, eval_X, sz_word]
      rw [sz, ← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ ?_
      intro (u : ConfSlot tm) _
      rcases u with q | ⟨k, a⟩
      · change 1 ≤ _; omega
      · change ((tm.activeStack _ _ k).map _).length ≤ _
        rw [List.length_map, FinTM2.length_activeStack, run]
        have h := tm.length_stk_iterate_stepOrStay_le (x.map e) i k
        rw [List.length_map] at h
        have := Nat.mul_le_mul_left tm.maxNextPrefixLength hi
        omega⟩
  let a : tm.Letter tm.k₁ := ⟨M.outputAlphabet.symm true, tm.mem_activeLetters_output _⟩
  have hout := (Poly.slot (α := Conf tm) (Sum.inr ⟨tm.k₁, a⟩ : ConfSlot tm)).comp hrun
  convert hout using 2 with x
  rw [List.length_replicate]
  have hfin : (stepConf tm)^[M.time.eval x.length] (init x) =
      ⟨haltList tm ((f x).map M.outputAlphabet.symm), tm.usesActiveLetters_haltList _⟩ :=
    Subtype.ext ((run x _).trans (FinTM2.iterate_stepOrStay_eq_of_outputs (M.outputsFun x)))
  rw [hfin]
  change _ = (tm.activeStack (haltList tm _) _ tm.k₁).map _
  have h₁ : ∀ hc, (tm.activeStack (haltList tm ((f x).map M.outputAlphabet.symm)) hc tm.k₁).map
      (fun b => decide (b = a)) = ((haltList tm ((f x).map M.outputAlphabet.symm)).stk tm.k₁).map
        fun b => decide (b = a.1) := by
    intro hc
    conv_rhs => rw [← FinTM2.unattach_activeStack tm _ hc tm.k₁]
    rw [List.unattach, List.map_map]
    exact List.map_congr_left fun b _ => by simp [Subtype.ext_iff]
  rw [h₁]
  simp [haltList, a, comp_def]

/-- `Poly` and `IsPolyTime` agree on words. -/
theorem poly_iff_isPolyTime {f : Word → Word} : Poly f ↔ IsPolyTime f :=
  ⟨Poly.isPolyTime, Poly.ofPolyTime⟩

end Arche.Lessons.Complexity
