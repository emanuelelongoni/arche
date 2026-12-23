import Mathlib

namespace Arche.Lessons.InfiniteSets.Algebraic

open Set Polynomial

def algebraics : Set ℂ := {z | ∃ p : ℤ[X], p ≠ 0 ∧ aeval z p = 0}

private lemma roots : algebraics.Countable := by
  let decode (w : Σ n, Fin n → ℤ) := ofFn w.1 w.2
  have polys : Function.Surjective decode := fun p =>
    ⟨⟨p.natDegree+1,toFn _ p⟩,ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_self _)⟩
  have hc : (univ : Set ℤ[X]).Countable := polys.range_eq ▸ countable_range decode
  let T (p : ℤ[X]) := {z : ℂ | (p.map (algebraMap ℤ ℂ)).IsRoot z}
  have fin (p : ℤ[X]) (hp : p ≠ 0) : (T p).Finite :=
    finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℂ)).mpr hp)
  have hn : {p : ℤ[X] | p ≠ 0}.Countable := hc.mono (subset_univ _)
  apply (hn.biUnion (t := fun p _ => T p) (fun p h => (fin p h).countable)).mono
  rintro z ⟨p,hp,e⟩
  exact mem_iUnion₂.mpr ⟨p,hp,by simpa [T,IsRoot,eval_map,aeval_def] using e⟩

private abbrev Interval := {p : ℝ × ℝ // p.1 < p.2}

private def box (p : Interval) := Icc p.val.1 p.val.2

private noncomputable def third (x : ℝ) (p : Interval) : Interval :=
  if x ≤ (p.val.1+p.val.2)/2 then
    ⟨((p.val.1+2*p.val.2)/3,p.val.2),by dsimp; linarith [p.property]⟩
  else
    ⟨(p.val.1,(2*p.val.1+p.val.2)/3),by dsimp; linarith [p.property]⟩

private lemma shrink (x : ℝ) (p : Interval) :
    box (third x p) ⊆ box p ∧ x ∉ box (third x p) := by
  have hp := p.property
  unfold third
  split <;> simp only [box,mem_Icc] <;> constructor
  all_goals first
    | (intro y hy; simp only [mem_Icc] at hy ⊢; constructor <;> linarith)
    | (intro h; linarith)

private lemma diagonal (x : ℕ → ℝ) : ∃ y, ∀ n, y ≠ x n := by
  let p : ℕ → Interval := Nat.rec ⟨(x 0+1,x 0+2),by dsimp; linarith⟩
    (fun n I => third (x (n+1)) I)
  have nested (n) : box (p (n+1)) ⊆ box (p n) := (shrink _ _).1
  have avoids (n) : x n ∉ box (p n) := by
    cases n with
    | zero => simp [box,p]
    | succ n => exact (shrink _ _).2
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => box (p n)) nested (fun n => nonempty_Icc.mpr (p n).property.le)
    isCompact_Icc (fun _ => isClosed_Icc)
  exact ⟨y,fun n e => avoids n (e ▸ mem_iInter.mp hy n)⟩

/-- set.size.algebraic.proof — count the roots, avoid a list by thirds, and take the complement. -/
theorem cantor : algebraics.Countable ∧ ¬ Countable ℝ ∧
    ¬ {x : ℝ | (x : ℂ) ∉ algebraics}.Countable := by
  have a := roots
  have b : ¬ Countable ℝ := by
    intro h
    obtain ⟨x,hx⟩ := exists_surjective_nat ℝ
    obtain ⟨y,hy⟩ := diagonal x
    obtain ⟨n,e⟩ := hx y
    exact hy n e.symm
  refine ⟨a,b,?_⟩
  intro h
  have r := a.preimage Complex.ofReal_injective
  apply b
  rw [← countable_univ_iff]
  exact (r.union h).mono (fun x _ => or_iff_not_imp_left.mpr id)

end Arche.Lessons.InfiniteSets.Algebraic
