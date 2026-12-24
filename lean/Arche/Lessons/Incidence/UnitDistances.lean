import Mathlib
open Finset
namespace Arche.Lessons.Incidence.UnitDistances
open scoped Classical
noncomputable section
variable {α β : Type*}

lemma count (P : Finset α) (L : Finset β) (R : α → β → Prop) (b : ℕ)
    (h : ∀ x y : α, x ≠ y → #(L.filter fun l => R x l ∧ R y l) ≤ b) :
    (∑ l ∈ L, (#(P.filter fun x => R x l) : ℝ)) ≤
      L.card + Real.sqrt ((L.card : ℝ) * (P.card ^ 2 * (b : ℝ))) := by
  let S := fun l => P.filter fun x => R x l
  let k := fun l => ((S l).card : ℝ)
  let I := ∑ l ∈ L, k l
  have pairs : ∑ l ∈ L, ((S l).offDiag.card : ℝ) ≤ (P.card : ℝ)^2 * b := by
    have e (l : β) : (S l).offDiag =
        (P ×ˢ P).filter fun z => z.1 ≠ z.2 ∧ R z.1 l ∧ R z.2 l := by
      ext z
      simp only [S, mem_offDiag, mem_filter, mem_product]
      tauto
    simp_rw [e, ← sum_boole]
    rw [sum_comm]
    calc
      _ ≤ ∑ _z ∈ P ×ˢ P, (b : ℝ) := by
        apply sum_le_sum
        intro z _
        by_cases hz : z.1 = z.2
        · simp [hz]
        · simp only [hz, ne_eq, not_false_eq_true, true_and, sum_boole]
          exact_mod_cast h _ _ hz
      _ = _ := by simp [sq]
  have squares : ∑ l ∈ L, (k l)^2 ≤ P.card ^ 2 * (b : ℝ) + I := by
    rw [← sub_le_iff_le_add]
    unfold I
    rw [← sum_sub_distrib]
    convert pairs using 1
    apply sum_congr rfl
    intro l _
    rw [offDiag_card, Nat.cast_sub (by nlinarith : (S l).card ≤ (S l).card * (S l).card)]
    simp [k, sq]
  have cs : I^2 ≤ L.card * (∑ l ∈ L, (k l)^2) := by
    simpa [I] using sum_mul_sq_le_sq_mul_sq L (fun _ => (1 : ℝ)) k
  change I ≤ _
  by_cases hi : I ≤ L.card
  · exact hi.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hs : (I - L.card)^2 ≤ (L.card : ℝ) * (P.card ^ 2 * (b : ℝ)) := by
    nlinarith [cs.trans (mul_le_mul_of_nonneg_left squares (Nat.cast_nonneg L.card)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) L.card) (sub_nonneg.mpr (le_of_not_ge hi))]
  linarith [Real.le_sqrt_of_sq_le hs]

abbrev Pt := ℝ × ℝ
def unit (p q : Pt) := (p.1-q.1)^2 + (p.2-q.2)^2 = 1

noncomputable def graph (P : Finset Pt) : SimpleGraph P where
  Adj p q := unit p.val q.val
  symm := ⟨by intro p q h; unfold unit at *; linarith⟩
  loopless := ⟨by intro p; simp [unit]⟩

lemma circles (P : Finset Pt) (q r : P) (hne : q ≠ r) :
    #(univ.filter fun p : P => (graph P).Adj q p ∧ (graph P).Adj r p) ≤ 2 := by
  let S := univ.filter fun p : P => (graph P).Adj q p ∧ (graph P).Adj r p
  let a := r.val.1 - q.val.1
  let b := r.val.2 - q.val.2
  let x := fun p : P => p.val.1 - q.val.1
  let y := fun p : P => p.val.2 - q.val.2
  let t := fun p => a * y p - b * x p
  have pos : 0 < a^2+b^2 := by
    by_contra! h
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact hne (Subtype.ext (Prod.ext (sub_eq_zero.mp ha).symm (sub_eq_zero.mp hb).symm))
  have data (p : P) (hp : p ∈ S) :
      2*(a*x p+b*y p) = a^2+b^2 ∧ (x p)^2+(y p)^2 = 1 := by
    obtain ⟨h,k⟩ := (mem_filter.mp hp).2
    change unit _ _ at h k
    unfold unit at h k
    dsimp [a,b,x,y]
    constructor <;> linarith
  have sqt (p : P) (hp : p ∈ S) :
      (t p)^2 = a^2+b^2 - ((a^2+b^2)/2)^2 := by
    have e : (a^2+b^2)/2 = a*x p+b*y p := by linarith [(data p hp).1]
    rw [e]
    unfold t
    linear_combination (a^2+b^2) * (data p hp).2
  change S.card ≤ 2
  obtain h | ⟨p,hp⟩ := S.eq_empty_or_nonempty
  · simp [h]
  refine le_trans (card_le_card_of_injOn (t := {t p,-t p}) t ?_ ?_) card_le_two
  · intro z hz
    simp only [mem_coe, mem_insert, mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((sqt z hz).trans (sqt p hp).symm)
  · intro z hz w hw he
    have hd := (data z hz).1.trans (data w hw).1.symm
    unfold t at he
    have hx : x z = x w := by
      apply mul_left_cancel₀ pos.ne'
      linear_combination a/2 * hd - b * he
    have hy : y z = y w := by
      apply mul_left_cancel₀ pos.ne'
      linear_combination b/2 * hd + a * he
    exact Subtype.ext (Prod.ext (sub_left_inj.mp hx) (sub_left_inj.mp hy))

/-- comb.incidence.unit-distances.proof. Edges are unordered unit pairs. -/
theorem unitDistances (P : Finset Pt) (hn : 1 ≤ P.card) :
    ((graph P).edgeFinset.card : ℝ) ≤
      (P.card : ℝ) ^ ((3:ℝ)/2) / Real.sqrt 2 + P.card / 2 := by
  have h := count univ univ (graph P).Adj 2 (circles P)
  have hand : ∑ p : P, (#(univ.filter fun q => (graph P).Adj q p) : ℝ) =
      2 * ((graph P).edgeFinset.card : ℝ) := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, (graph P).two_mul_card_edgeFinset]
    simp_rw [← sum_boole]
    rw [← univ_product_univ, sum_product, sum_comm]
  rw [hand, card_univ, Fintype.card_coe] at h
  have pos : 0 < (P.card : ℝ) := by exact_mod_cast hn
  have e : (P.card : ℝ) ^ ((3:ℝ)/2) = Real.sqrt ((P.card : ℝ)^3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul pos.le]
    norm_num
  rw [e, div_add_div _ _ _ _] <;> try positivity
  have r : Real.sqrt 2 > 0 := by positivity
  push_cast at h
  rw [show (P.card : ℝ) * (P.card ^ 2 * 2) = P.card ^ 3 * (2:ℝ) by ring,
      Real.sqrt_mul (by positivity)] at h
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right h r.le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    congrArg (fun z => Real.sqrt ((P.card : ℝ)^3) * z) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
end
end Arche.Lessons.Incidence.UnitDistances
