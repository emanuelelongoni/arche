import Arche.Lessons.Complexity.Simulate

/-!
# A machine whose time is known only for some inputs

The simulation of `Complexity.Simulate` for a machine that is used only on the inputs `g a`, and
whose time on them is bounded by the length of a word `c a`. It is needed for the time of an
approximation scheme, which depends on the size of the graph and on `1/ε`.
-/

namespace Arche.Lessons.Next.N13NearlyBest.Machine

open Arche.Lessons.Complexity
open Function Polynomial Turing TauCeti TauCeti.Computability TauCeti.BitPrinter
open Loops (Word)

/-- On the input `x` the machine writes `y` and stops after at most `t` steps. -/
def Writes (M : TM2ComputableAux Bool Bool) (x y : Word) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (x.map M.inputAlphabet.symm)
    (some (y.map M.outputAlphabet.symm)) t)

/-- If the inputs `g a` and a word with the length of the time are computed in polynomial time, then
the outputs are computed in polynomial time. -/
theorem poly_of_writes {α : Type} [Coded α] {g h c : α → Word} (hg : Poly g) (hc : Poly c)
    (M : TM2ComputableAux Bool Bool) (hM : ∀ a, Writes M (g a) (h a) (c a).length) : Poly h := by
  classical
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
  obtain ⟨pg, hpg⟩ := hg.size
  obtain ⟨pc, hpc⟩ := hc.size
  have hrun := Poly.iterate (hinit.comp hg) (poly_stepConf tm) hc
    ⟨C Q * (1 + pg + C tm.maxNextPrefixLength * pc), fun a i hi => by
      have g1 := hpg a
      have c1 := hpc a
      rw [sz_word] at g1 c1
      simp only [eval_mul, eval_add, eval_one, eval_C]
      rw [sz, ← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ ?_
      intro (u : ConfSlot tm) _
      rcases u with q | ⟨k, b⟩
      · change 1 ≤ _; omega
      · change ((tm.activeStack _ _ k).map _).length ≤ _
        rw [List.length_map, FinTM2.length_activeStack, run]
        have h := tm.length_stk_iterate_stepOrStay_le ((g a).map e) i k
        rw [List.length_map] at h
        have := Nat.mul_le_mul_left tm.maxNextPrefixLength (hi.trans c1)
        omega⟩
  let a : tm.Letter tm.k₁ := ⟨M.outputAlphabet.symm true, tm.mem_activeLetters_output _⟩
  have hout := (Poly.slot (α := Conf tm) (Sum.inr ⟨tm.k₁, a⟩ : ConfSlot tm)).comp hrun
  convert hout using 2 with x
  have hfin : (stepConf tm)^[(c x).length] (init (g x)) =
      ⟨haltList tm ((h x).map M.outputAlphabet.symm), tm.usesActiveLetters_haltList _⟩ :=
    Subtype.ext ((run _ _).trans (FinTM2.iterate_stepOrStay_eq_of_outputs (hM x).some))
  rw [hfin]
  change _ = (tm.activeStack (haltList tm _) _ tm.k₁).map _
  have h₁ : ∀ hc, (tm.activeStack (haltList tm ((h x).map M.outputAlphabet.symm)) hc tm.k₁).map
      (fun b => decide (b = a)) = ((haltList tm ((h x).map M.outputAlphabet.symm)).stk tm.k₁).map
        fun b => decide (b = a.1) := by
    intro hc
    conv_rhs => rw [← FinTM2.unattach_activeStack tm _ hc tm.k₁]
    rw [List.unattach, List.map_map]
    exact List.map_congr_left fun b _ => by simp [Subtype.ext_iff]
  rw [h₁]
  simp [haltList, a, comp_def]

end Arche.Lessons.Next.N13NearlyBest.Machine
