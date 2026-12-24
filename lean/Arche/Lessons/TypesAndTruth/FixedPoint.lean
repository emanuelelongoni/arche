import Arche.Lessons.TypesAndTruth.Completeness

/-!
# Sentences that speak about themselves
-/

noncomputable section
namespace Arche.Lessons.TypesAndTruth.FixedPoint
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness

variable {n : ℕ}

/-- `A ↔ B` -/
def iff_ (A B : Fm Empty n) : Fm Empty n := .and (.imp A B) (.imp B A)

lemma holds_iff (I : Interp) (A B : Fm Empty 0) : I.Holds (iff_ A B) ↔ (I.Holds A ↔ I.Holds B) := by
  simp only [Interp.Holds, iff_, Interp.Sat, I.sat_imp]; exact iff_def.symm

/-- Step 1 in a model: a term without variables with the value `n` is equal to the numeral. It
follows from the inside to the outside from the claim for function symbols, which is
`Models.fn_num` and is shown by induction on the way in which the symbol is built. -/
lemma tm_val (I : Mod) (t : Tm (Empty ⊕ Fin 0)) : I.tm I.none t = I.num (val t) := by
  induction t with
  | var x => rcases x with x | x
             · exact x.elim
             · exact x.elim0
  | app f a ih => simp only [Interp.tm, ih]; exact fn_num I f _

/-- Part (a). -/
lemma part_a (t : Tm (Empty ⊕ Fin 0)) : PA (.eq t (.num (val t))) :=
  (pa_iff _).2 fun I => (tm_val I t).trans (tm_num I I.none _).symm

lemma part_a' (s t : Tm (Empty ⊕ Fin 0)) (h : val s = val t) : PA (.eq s t) :=
  (pa_iff _).2 fun I => (tm_val I s).trans (h ▸ (tm_val I t).symm)

/-- The symbol `sbt` belongs to the function that sends the number of a formula `A(x)` and a number
`k` to the number of `A(k)`, with the numeral of `k`. -/
lemma ev_sbt (A : Fm Empty 1) (k : ℕ) : sbt.ev ![numb A, k] = numb (A.at_ (.num k)) := by
  have s : ∀ a : ℕ, (insS numS).ev ![a, k] = if a = 0 then numS.ev ![k] else node 1 (a - 1) 0 := by
    intro a; simp [insS]
  refine (mv_fm A (fun i => ?_) fun j => ?_).symm
  · obtain rfl : i = Fin.last 0 := Subsingleton.elim _ _
    rw [snoc_last, s]
    have := numS_num (I := N) 0 k
    rw [N_num, N_num] at this
    exact this.symm
  · rw [s, ite_eq_right (by omega)]; congr 1; omega

/-- `B(sub(x, x))` -/
def diag (B : Fm Empty 1) : Fm Empty 1 := B.sub (snoc (Sum.elim Empty.elim Fin.elim0) (a2 sbt (x_ 0) (x_ 0)))

/-- The sentence `G = D(d)`, where `D(x)` is `B(sub(x, x))` and `d` is the number of `D(x)`. -/
def G (B : Fm Empty 1) : Fm Empty 0 := (diag B).at_ (.num (numb (diag B)))

/-- Part (b). -/
lemma part_b (B : Fm Empty 1) : PA (iff_ (G B) (B.at_ (.num (numb (G B))))) := by
  -- the value of `sub(d, d)` is the number of `G`
  let d := numb (diag B)
  let t : Tm (Empty ⊕ Fin 0) := a2 sbt (.num d) (.num d)
  have v : val t = numb (G B) := by
    simp only [val, t, ev_a2, Tm.ev_num]; exact ev_sbt _ _
  have h : PA (.eq t (.num (numb (G B)))) := v ▸ part_a t
  -- `G` is the sentence `B(sub(d, d))`
  have g : G B = B.at_ t := by
    rw [G, diag, Fm.at_, Fm.at_, Fm.sub_sub]
    congr 1; funext x
    refine snoc_cases (fun p => p.elim) ?_ (fun i => i.elim0) x
    rw [snoc_last, snoc_last]
    simp only [a2, Tm.bind, t]
    congr 1; funext i
    have : (x_ 0 : Tm (Empty ⊕ Fin 1)).bind (snoc Tm.var (Tm.num d)) = .num d :=
      snoc_last (n := 0) Tm.var (Tm.num d)
    fin_cases i <;> exact this
  -- exchange equal terms
  refine (pa_iff _).2 fun I => (holds_iff _ _ _).2 ?_
  have e : I.tm I.none t = I.tm I.none (.num (numb (G B))) := (pa_iff _).1 h I
  nth_rw 1 [g]
  rw [Interp.Holds, Interp.Holds, I.sat_at, I.sat_at, e]

/-- `logic.diagonal.fixed-point.proof`: different formulas have different numbers, the numbers of
formulas can be recognised by a primitive recursive function, inserting a numeral is primitive
recursive, and (a) and (b) hold. -/
theorem fixedPoint :
    (∀ n, Function.Injective (numb (n := n))) ∧
    (∃ s : Sym 1, ∀ c, s.ev ![c] = 0 ↔ ∃ A : Fm Empty 0, numb A = c) ∧
    (∃ s : Sym 2, ∀ (A : Fm Empty 1) k, s.ev ![numb A, k] = numb (A.at_ (.num k))) ∧
    (∀ t : Tm (Empty ⊕ Fin 0), PA (.eq t (.num (val t)))) ∧
    (∀ s t : Tm (Empty ⊕ Fin 0), val s = val t → PA (.eq s t)) ∧
    (∀ B : Fm Empty 1, ∃ G : Fm Empty 0, PA (iff_ G (B.at_ (.num (numb G))))) := by
  refine ⟨fun n _ _ => numb_inj, ⟨lam (pl (eqn (kd (a1 srt (x_ 0))) 4) (vr (a1 srt (x_ 0)))),
    fun c => ?_⟩, ⟨sbt, ev_sbt⟩, part_a, part_a', fun B => ⟨G B, part_b B⟩⟩
  rw [← is_code]
  simp [sr]

end Arche.Lessons.TypesAndTruth.FixedPoint
