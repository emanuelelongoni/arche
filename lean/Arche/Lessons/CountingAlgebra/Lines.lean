import Mathlib
import Arche.Lessons.CountingAlgebra.Fisher
open Matrix Finset Module
namespace Arche.Lessons.CountingAlgebra.Lines

variable {V L : Type} [Fintype V] [Fintype L] [DecidableEq V]
  (D : L → Finset V) (hn : 2 ≤ Fintype.card V)
  (proper : ∀ l, ∃ x, x ∉ D l)
  (join : ∀ x y, x ≠ y → ∃! l, x ∈ D l ∧ y ∈ D l)

private def pencil (x : V) := univ.filter fun l => x ∈ D l

include hn proper join in
/-- comb.algebraic.lines.proof-by-fishers-inequality — apply Fisher to pencils. -/
theorem byFisher (_size : ∀ l, 2 ≤ (D l).card) : Fintype.card V ≤ Fintype.card L := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨a,b,hab⟩ := exists_pair_ne V
  obtain ⟨l,_,_⟩ := join a b hab
  have hp : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr ⟨l⟩
  have common (x y) (h : x ≠ y) : (pencil D x ∩ pencil D y).card = 1 := by
    obtain ⟨k,hk,hu⟩ := join x y h
    apply card_eq_one.mpr
    refine ⟨k,?_⟩
    ext t
    simp only [pencil,mem_inter,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨hu t,fun e => e.symm ▸ hk⟩
  have inj : Function.Injective (pencil D) := by
    intro x y he
    by_contra h
    obtain ⟨k,hk,hu⟩ := join x y h
    obtain ⟨z,hz⟩ := proper k
    have hx : x ≠ z := fun e => hz (e ▸ hk.1)
    obtain ⟨t,ht,_⟩ := join x z hx
    have hm : t ∈ pencil D x := by simp [pencil,ht.1]
    rw [he] at hm
    have eq := hu t ⟨ht.1,(mem_filter.mp hm).2⟩
    exact hz (eq ▸ ht.2)
  exact Fisher.fisher _ hp inj 1 le_rfl common

include join in
omit [Fintype V] in
private lemma degree (x : V) (l : L) (hx : x ∉ D l) :
    (D l).card ≤ (pencil D x).card := by
  have line (y : ↥(D l)) := join x y.val (by rintro rfl; exact hx y.property)
  let f (y : ↥(D l)) : ↥(pencil D x) :=
    ⟨(line y).choose, mem_filter.mpr ⟨mem_univ _, (line y).choose_spec.1.1⟩⟩
  have onLine (y : ↥(D l)) : y.val ∈ D (f y).val := (line y).choose_spec.1.2
  have inj : Function.Injective f := by
    intro y z e
    by_contra h
    have u := join y.val z.val (fun a => h (Subtype.ext a))
    have eq := u.unique (y₁ := (f y).val) (y₂ := l) (by exact ⟨onLine y,by rw [e]; exact onLine z⟩)
      (show y.val ∈ D l ∧ z.val ∈ D l from ⟨y.property,z.property⟩)
    exact hx (eq ▸ (mem_filter.mp (f y).property).2)
  simpa using Fintype.card_le_of_injective f inj

include hn proper join in
omit [Fintype L] [DecidableEq V] in
private lemma missing (x : V) : ∃ t, x ∉ D t := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨l,hl,hu⟩ := join x y hy.symm
  obtain ⟨z,hz⟩ := proper l
  have xz : x ≠ z := fun e => hz (e ▸ hl.1)
  obtain ⟨k,hk,_⟩ := join x z xz
  have kl : k ≠ l := fun e => hz (e ▸ hk.2)
  have yz : y ≠ z := fun e => hz (e ▸ hl.2)
  obtain ⟨t,ht,_⟩ := join y z yz
  refine ⟨t,fun xt => kl ?_⟩
  exact ((join x z xz).unique hk ⟨xt,ht.2⟩).trans (hu t ⟨xt,ht.1⟩)

private lemma weights {X Y : Type} [Fintype X] (h : 0 < Fintype.card X)
    (s : X → Finset Y) (ne : ∀ x, (s x).Nonempty) :
    ∑ x, ∑ _y ∈ s x, 1 / ((Fintype.card X : ℝ) * (s x).card) = 1 := by
  have hp : (0 : ℝ) < Fintype.card X := by exact_mod_cast h
  have row (x) : ∑ _y ∈ s x, 1 / ((Fintype.card X : ℝ) * (s x).card) =
      1 / (Fintype.card X : ℝ) := by
    have hs : (0 : ℝ) < (s x).card := by exact_mod_cast card_pos.mpr (ne x)
    rw [sum_const,nsmul_eq_mul]
    field_simp
  simp_rw [row]
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp

include hn proper join in
/-- comb.algebraic.lines.proof-by-counting — compare the two normalized sums. -/
theorem byCounting (size : ∀ l, 2 ≤ (D l).card) :
    Fintype.card V ≤ Fintype.card L := by
  have step1 := degree D join
  let R (x : V) := univ.filter fun l => x ∉ D l
  let C (l : L) := univ.filter fun x => x ∉ D l
  have rn (x) : (R x).Nonempty := by
    obtain ⟨l,h⟩ := missing D hn proper join x
    exact ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have cn (l) : (C l).Nonempty := by simpa [C,Finset.Nonempty] using proper l
  have nv : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp nv
  have nb : 0 < Fintype.card L :=
    Fintype.card_pos_iff.mpr ⟨(rn (Classical.arbitrary V)).choose⟩
  by_contra! h
  have smaller (x) (l) (hl : l ∈ R x) :
      (Fintype.card V : ℝ) * (R x).card < (Fintype.card L : ℝ) * (C l).card := by
    have le := step1 x l (mem_filter.mp hl).2
    have prod := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h
      (show 0 < (D l).card by have := size l; omega)) (Nat.mul_le_mul_left _ le)
    have r : (pencil D x).card + (R x).card = Fintype.card L :=
      (card_filter_add_card_filter_not (s := univ) (fun l => x ∈ D l)).trans card_univ
    have c : (D l).card + (C l).card = Fintype.card V := by
      simpa [C] using card_filter_add_card_filter_not (s := univ) (fun x => x ∈ D l)
    exact_mod_cast (show Fintype.card V * (R x).card < Fintype.card L * (C l).card by
      nlinarith [congrArg (Fintype.card V * ·) r, congrArg (Fintype.card L * ·) c])
  have impossible : (1 : ℝ) < 1 := calc
    _ = ∑ l, ∑ _x ∈ C l, 1 / ((Fintype.card L : ℝ) * (C l).card) := (weights nb C cn).symm
    _ = ∑ x, ∑ l ∈ R x, 1 / ((Fintype.card L : ℝ) * (C l).card) := by
      simp only [C,R,sum_filter]
      rw [sum_comm]
    _ < ∑ x, ∑ _l ∈ R x, 1 / ((Fintype.card V : ℝ) * (R x).card) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro x _
      apply sum_lt_sum_of_nonempty (rn x)
      intro l hl
      have := card_pos.mpr (rn x)
      exact one_div_lt_one_div_of_lt (by positivity) (smaller x l hl)
    _ = 1 := weights nv R rn
  exact lt_irrefl _ impossible

end Arche.Lessons.CountingAlgebra.Lines
