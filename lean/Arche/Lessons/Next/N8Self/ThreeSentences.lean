import Arche.Lessons.Next.N8Self.Slander

/-!
# Three sentences that speak of their own proofs

"I have no proof", "I have a proof", and "I have no proof with a number below `N`". Truth means
truth in `ℕ`. That the axioms of `PA` are primitive recursive, so that the third sentence can be
written down, is `Slander.pa_theory`.
-/

noncomputable section
namespace Arche.Lessons.Next.N8Self.ThreeSentences
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.TypesAndTruth.Provability
open Arche.Lessons.TypesAndTruth.Models
open Arche.Lessons.TypesAndTruth.Codes
open Arche.Lessons.TypesAndTruth.Recognise
open Arche.Lessons.TypesAndTruth.Schemes
open Arche.Lessons.TypesAndTruth.Completeness
open Arche.Lessons.TypesAndTruth.FixedPoint
open Arche.Lessons.TypesAndTruth.Proofs
open Arche.Lessons.TypesAndTruth.SecondIncompleteness
open Arche.Lessons.Next.N8Self.Slander (paS pa_theory)

attribute [local irreducible] rec2 nd hd tl neg srt sbt logS thS
variable {T : Fm Empty 0 → Prop} {t : Sym 1}

/-- All that `PA` proves is true. -/
lemma pa_true {A : Fm Empty 0} (h : PA A) : N.Holds A := (pa_iff A).1 h N

/-- `□A` is true exactly if `T` proves `A`. -/
lemma box_true (hT : Theory T t) (A : Fm Empty 0) : N.Holds (box t A) ↔ Proves T A := by
  rw [(secondIncompleteness hT).1.2, holds_box, N_num]; exact Iff.rfl

/-- The formula `∃p th(p) = x`. -/
def pr (t : Sym 1) : Fm Empty 1 := .ex (.eq (a1 (th t) (x_ 1)) (x_ 0))
lemma holds_pr (I : Mod) (A : Fm Empty 0) :
    I.Holds ((pr t).at_ (.num (numb A))) ↔ I.Holds (box t A) := by
  rw [holds_box, Interp.Holds, I.sat_at]
  simp only [pr, Interp.Sat, tm_a1, tm_num]; exact Iff.rfl

/-! ### "I have no proof" and "I have a proof" -/

/-- There is a sentence `G` for which `PA` proves `G ↔ ¬□G`. -/
lemma exists_G (t : Sym 1) : ∃ G, PA (iff_ G (box t G).neg) := by
  obtain ⟨G, h⟩ := fixedPoint.2.2.2.2.2 (pr t).neg
  refine ⟨G, (pa_iff _).2 fun I => ?_⟩
  have := (pa_iff _).1 h I
  rw [holds_iff] at this ⊢
  rw [this, Fm.at_, ← Fm.neg_sub, Interp.Holds, Interp.Holds, I.sat_neg, I.sat_neg]
  exact not_congr (holds_pr I G)

/-- There is a sentence `H` for which `PA` proves `H ↔ □H`. -/
lemma exists_H (t : Sym 1) : ∃ H, PA (iff_ H (box t H)) := by
  obtain ⟨H, h⟩ := fixedPoint.2.2.2.2.2 (pr t)
  refine ⟨H, (pa_iff _).2 fun I => ?_⟩
  have := (pa_iff _).1 h I
  rw [holds_iff] at this ⊢
  rw [this]; exact holds_pr I H

lemma no_proof (hT : Theory T t) (con : ¬ Proves T bot) {G : Fm Empty 0}
    (h : PA (iff_ G (box t G).neg)) : ¬ Proves T G ∧ ¬ N.Holds (box t G) ∧ N.Holds G := by
  have n : ¬ Proves T G := by
    intro g
    -- `T` proves `□G` by the first condition, and also `¬□G`
    have h1 : Proves T (box t G) := proves_of_pa hT.pa ((secondIncompleteness hT).2.1.1 G g)
    have h2 : Proves T (box t G).neg := (proves_iff hT.pa _).2.2 fun J hJ =>
      ((holds_iff _ _ _).1 ((proves_iff hT.pa _).2.1 (proves_of_pa hT.pa h) J hJ)).1
        ((proves_iff hT.pa _).2.1 g J hJ)
    -- so a contradiction would follow
    exact con ((proves_iff hT.pa _).1.2
      (((proves_iff hT.pa _).1.1 h1).explode ((proves_iff hT.pa _).1.1 h2) _))
  have b : ¬ N.Holds (box t G) := fun b => n ((box_true hT G).1 b)
  exact ⟨n, b, ((holds_iff _ _ _).1 (pa_true h)).2 ((N.sat_neg _ _).2 b)⟩

lemma has_proof (hT : Theory T t) {H : Fm Empty 0} (h : PA (iff_ H (box t H))) :
    Proves T H ∧ N.Holds (box t H) ∧ N.Holds H := by
  have h1 : Proves T (.imp (box t H) H) := proves_of_pa hT.pa ((pa_iff _).2 fun I =>
    (holds_imp _ _ _).2 ((holds_iff _ _ _).1 ((pa_iff _).1 h I)).2)
  -- Löb's theorem
  have h2 : Proves T H := (secondIncompleteness hT).2.2.1 H h1
  have h3 := (box_true hT H).2 h2
  exact ⟨h2, h3, ((holds_iff _ _ _).1 (pa_true h)).2 h3⟩

/-! ### "I have no proof with a number below `N`" -/

/-- The sentence `∀p (p < N → th(p) ≠ ⌜A⌝)`, where `N` is a term without variables. Here `p < N` is
written `S p - N = 0`, with the symbol for the difference that is `0` instead of negative. -/
def noneBelow (s : Tm (Empty ⊕ Fin 0)) (A : Fm Empty 0) : Fm Empty 0 :=
  .all (.imp (.eq (a2 sub (s.bind (Sum.elim Empty.elim Fin.elim0)) (x_ 0).succ) .zero)
    (.ne (a1 (th paS) (x_ 0)) (.num (numb A))))

lemma holds_noneBelow (I : Mod) (s : Tm (Empty ⊕ Fin 0)) (A : Fm Empty 0) :
    I.Holds (noneBelow s A) ↔ ∀ p, I.fn sub ![I.num (val s), I.S p] = I.z →
      I.fn (th paS) ![p] ≠ I.num (numb A) := by
  have e : ∀ p, I.tm (snoc I.none p) (s.bind (Sum.elim Empty.elim Fin.elim0)) = I.num (val s) := by
    intro p
    rw [I.tm_bind, ← tm_val]; congr 1; funext x
    rcases x with x | x
    · exact x.elim
    · exact x.elim0
  simp only [Interp.Holds, noneBelow, Interp.Sat, I.sat_imp, tm_a2, tm_a1, tm_S, tm_z, tm_num, e]
  exact Iff.rfl

/-- What the sentence says: no number below `N` is the number of a proof of `A` in `PA`. -/
lemma noneBelow_true (s : Tm (Empty ⊕ Fin 0)) (A : Fm Empty 0) :
    N.Holds (noneBelow s A) ↔ ∀ p < val s, (th paS).ev ![p] ≠ numb A := by
  rw [holds_noneBelow, N_num, N_num]
  refine forall_congr' fun p => imp_congr_left ?_
  exact (ev_sub (p + 1) (val s) ▸ Nat.sub_eq_zero_iff_le : sub.ev ![val s, p + 1] = 0 ↔ p + 1 ≤ val s)

/-- There is a sentence `L` for which `PA` proves `L ↔ ∀p (p < N → th(p) ≠ ⌜L⌝)`. -/
lemma exists_L (s : Tm (Empty ⊕ Fin 0)) : ∃ L, PA (iff_ L (noneBelow s L)) := by
  obtain ⟨L, h⟩ := fixedPoint.2.2.2.2.2 (.all (.imp
    (.eq (a2 sub (s.bind (Sum.elim Empty.elim Fin.elim0)) (x_ 1).succ) .zero)
    (.ne (a1 (th paS) (x_ 1)) (x_ 0))))
  refine ⟨L, (pa_iff _).2 fun I => ?_⟩
  have := (pa_iff _).1 h I
  rw [holds_iff] at this ⊢
  rw [this, Interp.Holds, Interp.Holds, I.sat_at]
  simp only [noneBelow, Interp.Sat, I.sat_imp, tm_a2, tm_a1, tm_S, tm_z, tm_num]
  have e : ∀ {m} (e : Empty ⊕ Fin m → I.M), I.tm e (s.bind (Sum.elim Empty.elim Fin.elim0)) =
      I.num (val s) := by
    intro m e
    rw [I.tm_bind, ← tm_val]; congr 1; funext x
    rcases x with x | x
    · exact x.elim
    · exact x.elim0
  simp only [e]; exact Iff.rfl

/-- In a model of `PA` the elements below the numeral of `n` are the numerals `0, …, n - 1`. -/
lemma below (I : Mod) : ∀ (n : ℕ) (p : I.M), I.fn sub ![I.num n, I.S p] = I.z →
    ∃ i < n, p = I.num i
  | 0, p, h => absurd ((sub_z _).symm.trans h) (Mod.S_ne _)
  | n + 1, p, h => by
    rcases Mod.cases p with rfl | ⟨q, rfl⟩
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨i, hi, e⟩ := below I n q ((S_sub_S _ _).symm.trans h)
      exact ⟨i + 1, by omega, by rw [e]; rfl⟩

lemma no_short_proof (s : Tm (Empty ⊕ Fin 0)) {L : Fm Empty 0} (h : PA (iff_ L (noneBelow s L))) :
    (∀ p < val s, (th paS).ev ![p] ≠ numb L) ∧ N.Holds L ∧ PA L ∧
      (∃ p, (th paS).ev ![p] = numb L) ∧ ∀ p, (th paS).ev ![p] = numb L → val s ≤ p := by
  have en := (secondIncompleteness pa_theory).1.2 L
  have hL := ((holds_iff _ _ _).1 (pa_true h)).trans (noneBelow_true s L)
  -- a proof with a number below `N` would show that `L` is true, so that there is no such proof
  have h1 : ∀ p < val s, (th paS).ev ![p] ≠ numb L := fun p hp e =>
    hL.1 (pa_true (en.2 ⟨p, e⟩)) p hp e
  -- for each of the numbers `p < N` a computation in `PA` shows `th(p) ≠ ⌜L⌝`
  have h2 : ∀ p < val s, PA (.ne (a1 (th paS) (.num p)) (.num (numb L))) := fun p hp =>
    (pa_iff _).2 fun I => by
      simp only [Interp.Holds, Interp.Sat, tm_a1, tm_num, num_ev1]
      exact fun e => h1 p hp (num_inj e)
  have h3 : PA L := (pa_iff _).2 fun I => by
    refine ((holds_iff _ _ _).1 ((pa_iff _).1 h I)).2 ((holds_noneBelow I s L).2 fun p hp => ?_)
    obtain ⟨i, hi, rfl⟩ := below I _ p hp
    have := (pa_iff _).1 (h2 i hi) I
    simpa only [Interp.Holds, Interp.Sat, tm_a1, tm_num] using this
  exact ⟨h1, hL.2 h1, h3, en.1 h3, fun p e => not_lt.1 fun hp => h1 p hp e⟩

/-! ### The number `10 ^ (10 ^ 100)` as a short term -/

/-- `x * y` and `x ^ y`, with the arguments `(y, x)`. -/
def mulS : Sym 2 := .prec (lam .zero) (lam (a2 add (x_ 2) (x_ 0)))
def powS : Sym 2 := .prec (lam (.num 1)) (lam (a2 mulS (x_ 2) (x_ 0)))
lemma ev_mulS (x : ℕ) : ∀ y, mulS.ev ![y, x] = x * y
  | 0 => (ev_prec0 _ _ ![x]).trans (by simp)
  | y + 1 => by
    refine (ev_precS _ _ y ![x]).trans ?_
    change (lam _ : Sym 3).ev ![mulS.ev ![y, x], y, x] = _
    rw [ev_mulS x y]; simp [Nat.mul_succ]
lemma ev_powS (x : ℕ) : ∀ y, powS.ev ![y, x] = x ^ y
  | 0 => (ev_prec0 _ _ ![x]).trans (by simp)
  | y + 1 => by
    refine (ev_precS _ _ y ![x]).trans ?_
    change (lam _ : Sym 3).ev ![powS.ev ![y, x], y, x] = _
    rw [ev_powS x y]; simp [ev_mulS, pow_succ]

/-- The number of the function symbols in a term, each counted as often as it is written. -/
def signs {X : Type} : Tm X → ℕ
  | .var _ => 1
  | .app _ a => 1 + ∑ i, signs (a i)
lemma signs_num {X : Type} : ∀ n, signs (.num n : Tm X) = n + 1
  | 0 => rfl
  | n + 1 => by
    have : signs (.num (n + 1) : Tm X) = 1 + ∑ _i : Fin 1, signs (.num n : Tm X) := rfl
    rw [this, signs_num n]; simp; omega

/-- The term `10 ^ (10 ^ 100)`. -/
def big : Tm (Empty ⊕ Fin 0) := a2 powS (a2 powS (.num 100) (.num 10)) (.num 10)
lemma val_big : val big = 10 ^ (10 ^ 100) := by
  simp only [val, big, ev_a2, ev_powS, Tm.ev_num]
lemma signs_big : signs big = 125 := by
  have : ∀ (f : Sym 2) (u v : Tm (Empty ⊕ Fin 0)), signs (a2 f u v) = 1 + (signs u + signs v) :=
    fun f u v => by simp [a2, signs, Fin.sum_univ_two]
  simp only [big, this, signs_num]

/-- `logic.self.eg-three-sentences`. Let the primitive recursive test `t` decide the set `T` of
sentences, let `T` contain the axioms of `PA`, and let `T` not prove `0 = S0`. There are sentences
`G` and `H` such that `PA` proves `G ↔ ¬□G` and `H ↔ □H`. For each such `G`: `T` does not prove `G`,
`□G` is false, and `G` is true. For each such `H`: `T` proves `H`, and `□H` and `H` are true.

Now let `T = PA`, and let `s` be a term without variables with the value `N`. There is a sentence
`L` such that `PA` proves `L ↔ ∀p (p < N → th(p) ≠ ⌜L⌝)`. For each such `L`: no number below `N` is
the number of a proof of `L`, `L` is true, `PA` proves `L`, and each proof of `L` has a number of at
least `N`. The number `10 ^ (10 ^ 100)` is the value of a term with 125 signs. -/
theorem three_sentences (hT : Theory T t) (con : ¬ Proves T bot) :
    ((∃ G, PA (iff_ G (box t G).neg)) ∧ ∀ G, PA (iff_ G (box t G).neg) →
      ¬ Proves T G ∧ ¬ N.Holds (box t G) ∧ N.Holds G) ∧
    ((∃ H, PA (iff_ H (box t H))) ∧ ∀ H, PA (iff_ H (box t H)) →
      Proves T H ∧ N.Holds (box t H) ∧ N.Holds H) ∧
    (Theory IsAxiom paS ∧ ∀ s : Tm (Empty ⊕ Fin 0),
      (∀ A, N.Holds (noneBelow s A) ↔ ∀ p < val s, (th paS).ev ![p] ≠ numb A) ∧
      (∃ L, PA (iff_ L (noneBelow s L))) ∧ ∀ L, PA (iff_ L (noneBelow s L)) →
        (∀ p < val s, (th paS).ev ![p] ≠ numb L) ∧ N.Holds L ∧ PA L ∧
          (∃ p, (th paS).ev ![p] = numb L) ∧ ∀ p, (th paS).ev ![p] = numb L → val s ≤ p) ∧
    val big = 10 ^ (10 ^ 100) ∧ signs big = 125 :=
  ⟨⟨exists_G t, fun _ h => no_proof hT con h⟩, ⟨exists_H t, fun _ h => has_proof hT h⟩,
    ⟨pa_theory, fun s => ⟨noneBelow_true s, exists_L s, fun _ h => no_short_proof s h⟩⟩,
    val_big, signs_big⟩

end Arche.Lessons.Next.N8Self.ThreeSentences
#print axioms Arche.Lessons.Next.N8Self.ThreeSentences.three_sentences
