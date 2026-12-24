import Mathlib
open Finset
namespace Arche.Lessons.Incidence.Joints
open MvPolynomial
open scoped Classical
variable {F : Type*} [Field F] {n : ℕ}

abbrev Ind (n d : ℕ) := ↥((univ : Finset (Option (Fin n))).finsuppAntidiag d)
noncomputable def expn {d : ℕ} (a : Ind n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a.val (some i))

lemma weight {d : ℕ} (a : Ind n d) :
    a.val none + (expn a).sum (fun _ e => e) = d := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa [Fintype.sum_option, expn] using (mem_finsuppAntidiag.mp a.property).1

lemma distinct {d : ℕ} : Function.Injective (expn (n := n) (d := d)) := by
  intro a b h
  have ha := weight a
  rw [h] at ha
  apply Subtype.ext
  ext i
  cases i with
  | none => exact Nat.add_right_cancel (ha.trans (weight b).symm)
  | some i => exact DFunLike.congr_fun h i

lemma interpolate (E : Finset (Fin n → F)) (d : ℕ) (h : E.card < (n+d).choose n) :
    ∃ f : MvPolynomial (Fin n) F, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ x ∈ E, eval x f = 0 := by
  let v : Ind n d → E → F := fun a x => eval x.val (monomial (expn a) (1:F))
  have dep : ¬ LinearIndependent F v := by
    intro hi
    have hh := hi.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe,
      card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_option, Fintype.card_fin,
      show n + 1 + d - 1 = n+d by omega, ← Nat.choose_symm_add] at hh
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨c,hc,a,ha⟩ := dep
  refine ⟨∑ i, monomial (expn i) (c i), ?_, ?_, ?_⟩
  · intro he
    have he' := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff (expn a)) he
    simp [coeff_monomial, distinct.eq_iff, ha] at he'
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_monomial_le _ _).trans ((Nat.le_add_left _ _).trans_eq (weight i))
  · intro x hx
    have e := congrFun hc ⟨x,hx⟩
    simpa [v, sum_apply, eval_monomial] using e

noncomputable def restrictLine (x v : Fin n → F) :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X)

lemma lineEval (x v : Fin n → F) (t : F) (f : MvPolynomial (Fin n) F) :
    Polynomial.eval t (restrictLine x v f) = eval (fun i => x i + v i * t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [restrictLine]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, show restrictLine x v (X i) =
      Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X by simp [restrictLine]]

lemma lineDegree (x v : Fin n → F) (f : MvPolynomial (Fin n) F) :
    (restrictLine x v f).natDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [restrictLine, eval₂Hom_monomial]
  apply le_trans Polynomial.natDegree_mul_le
  rw [Polynomial.natDegree_C, zero_add]
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  apply le_trans _ (le_totalDegree hi)
  apply sum_le_sum
  intro j _
  rw [Polynomial.natDegree_pow]
  have h : (Polynomial.C (x j) + Polynomial.C (v j) * Polynomial.X).natDegree ≤ 1 := by
    exact Polynomial.natDegree_add_le_of_degree_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
  simpa using Nat.mul_le_mul_left (i j) h

lemma partialLower (f : MvPolynomial (Fin n) F) (i : Fin n)
    (pos : 0 < f.totalDegree) : (pderiv i f).totalDegree < f.totalDegree := by
  apply Nat.lt_of_le_pred pos
  apply Finset.sup_le
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have he := le_totalDegree (show m + Finsupp.single i 1 ∈ f.support from
    mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index (by simp) (by simp), Finsupp.sum_single_index (by simp)] at he
  exact Nat.le_pred_of_lt he

lemma descent [IsAlgClosed F] (f : MvPolynomial (Fin n) F) (hf : f ≠ 0)
    (pos : 0 < f.totalDegree) (h : ∀ i, pderiv i f = 0) :
    ∃ (g : MvPolynomial (Fin n) F), g ≠ 0 ∧ g.totalDegree < f.totalDegree ∧
      ∀ x, eval x f = 0 → eval x g = 0 := by
  obtain ⟨p,hp⟩ := CharP.exists F
  have div (m : Fin n →₀ ℕ) (hm : m ∈ f.support) (i : Fin n) : p ∣ m i := by
    by_cases hz : m i = 0
    · simp [hz]
    let k := m - Finsupp.single i 1
    have e : k + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hz))
    have he := coeff_pderiv (i := i) f k
    rw [h, e] at he
    change (0:F) = f.coeff m * ((k i : F) + 1) at he
    have hi : k i + 1 = m i := by simpa using DFunLike.congr_fun e i
    rw [← Nat.cast_one (R := F), ← Nat.cast_add, hi] at he
    exact (CharP.cast_eq_zero_iff F p _).mp ((mul_eq_zero.mp he.symm).resolve_left
      (mem_support_iff.mp hm))
  rcases CharP.char_is_prime_or_zero F p with prime | rfl
  · have : Fact p.Prime := ⟨prime⟩
    choose c hc using fun a : F => IsAlgClosed.exists_pow_nat_eq a prime.pos
    let r := fun m : Fin n →₀ ℕ => Finsupp.equivFunOnFinite.symm (fun i => m i / p)
    have er (m) (hm : m ∈ f.support) : p • r m = m := by
      ext i
      simpa [r,smul_eq_mul] using Nat.mul_div_cancel' (div m hm i)
    let g := ∑ m ∈ f.support, monomial (r m) (c (f.coeff m))
    have power : g^p = f := by
      unfold g
      rw [sum_pow_char]
      conv_rhs => rw [f.as_sum]
      apply sum_congr rfl
      intro m hm
      rw [monomial_pow, hc, er m hm]
    refine ⟨g, fun hg => hf (by rw [← power,hg,zero_pow prime.ne_zero]), ?_, ?_⟩
    · apply Nat.lt_of_le_pred pos
      apply totalDegree_finsetSum_le
      intro m hm
      apply (totalDegree_monomial_le _ _).trans
      have hw := le_totalDegree hm
      rw [← er m hm, Finsupp.sum_fintype _ _ (by simp)] at hw
      simp only [Finsupp.smul_apply, smul_eq_mul, ← mul_sum] at hw
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [id_eq]
      have := Nat.mul_le_mul_right (∑ i, (r m) i) prime.two_le
      rw [Nat.pred_eq_sub_one]
      omega
    · intro x hx
      rw [← power,map_pow] at hx
      exact eq_zero_of_pow_eq_zero hx
  · exfalso
    apply pos.ne'
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro m hm
    have e : m = 0 := by ext i; simpa using div m hm i
    simp [e]

lemma chain (x v : Fin n → F) (t : F) (f : MvPolynomial (Fin n) F) :
    Polynomial.eval t (Polynomial.derivative (restrictLine x v f)) =
      ∑ i, v i * eval (fun j => x j + v j * t) (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [restrictLine]
  | add p q hp hq => simp [hp,hq,mul_add,sum_add_distrib]
  | mul_X p j hp =>
    have ex : restrictLine x v (X j) =
      Polynomial.C (x j) + Polynomial.C (v j) * Polynomial.X := by simp [restrictLine]
    simp only [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hp, lineEval, pderiv_mul, map_add, eval_X, pderiv_X, mul_add, sum_add_distrib]
    simp only [ex, Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one, Polynomial.eval_C]
    simp_rw [← mul_assoc, ← sum_mul]
    simp [Pi.single_apply, apply_ite, mul_comm]

abbrev Pt (F : Type*) := Fin 3 → F
-- A parametrisation for each line. Even repeated lines are harmless.
abbrev Line (F : Type*) := Pt F × Pt F
def through (l : Line F) (x : Pt F) := ∃ t, (fun i => l.1 i + l.2 i * t) = x
def joints (L : Finset (Line F)) : Set (Pt F) :=
  {x | ∃ b : Fin 3 → Line F, (∀ j, b j ∈ L ∧ through (b j) x) ∧
    LinearIndependent F (fun j => (b j).2)}

variable {K : Type*} [Field K]
def liftPt (φ : F →+* K) (x : Pt F) : Pt K := fun i => φ (x i)

lemma gradient (φ : F →+* K) (v : Fin 3 → Pt F) (hi : LinearIndependent F v)
    (w : Pt K) (h : ∀ j, ∑ i, φ (v j i) * w i = 0) : ∀ i, w i = 0 := by
  have all (x : Pt F) : ∑ i, φ (x i) * w i = 0 := by
    have hx : x ∈ Submodule.span F (Set.range v) := by
      rw [hi.span_eq_top_of_card_eq_finrank (by simp [Pt])]
      trivial
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact h j
    | zero => simp
    | add x y _ _ a b => simp [add_mul,sum_add_distrib,a,b]
    | smul a x _ e => simp [mul_assoc, ← mul_sum,e]
  intro i
  simpa [Pi.single_apply, apply_ite, ite_mul] using all (Pi.single i 1)

lemma sparse [IsAlgClosed K] (φ : F →+* K) (J : Finset (Pt F)) (L : Finset (Line F))
    (hj : ↑J ⊆ joints L) (hne : J.Nonempty) (d : ℕ) (hd : J.card < (3+d).choose 3) :
    ∃ l ∈ L, (J.filter (through l)).card ≤ d := by
  let E := J.image (liftPt φ)
  obtain ⟨f,hf,hfd,hv⟩ := interpolate E d (card_image_le.trans_lt hd)
  let good := fun g : MvPolynomial (Fin 3) K => g ≠ 0 ∧ ∀ x ∈ E, eval x g = 0
  have ex : ∃ k, ∃ g, good g ∧ g.totalDegree = k := ⟨_,f,⟨hf,hv⟩,rfl⟩
  obtain ⟨g,⟨hg,hz⟩,he⟩ := Nat.find_spec ex
  have min (u) (hu : good u) : g.totalDegree ≤ u.totalDegree :=
    he.le.trans (Nat.find_min' ex ⟨u,hu,rfl⟩)
  have gd := (min f ⟨hf,hv⟩).trans hfd
  have pos : 0 < g.totalDegree := by
    by_contra! h
    obtain ⟨x,hx⟩ := hne.image (liftPt φ)
    have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have z := hz x hx
    rw [c,eval_C] at z
    exact hg (c.trans (by rw [z,map_zero]))
  by_contra! many
  have van (l : Line F) (hl : l ∈ L) :
      restrictLine (liftPt φ l.1) (liftPt φ l.2) g = 0 := by
    let S := J.filter (through l)
    have param (x : S) := (mem_filter.mp x.property).2
    unfold through at param
    choose t ht using param
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun x : S => φ (t x))
    · intro x y e
      exact Subtype.ext ((ht x).symm.trans (by rw [φ.injective e, ht y]))
    · intro x
      rw [lineEval]
      have eq : (fun i => liftPt φ l.1 i + liftPt φ l.2 i * φ (t x)) = liftPt φ x.val := by
        funext i
        simpa [liftPt] using congrArg φ (congrFun (ht x) i)
      rw [eq]
      exact hz _ (mem_image_of_mem _ (mem_filter.mp x.property).1)
    · rw [Fintype.card_coe]
      exact (lineDegree _ _ _).trans_lt (gd.trans_lt (many l hl))
  have partials (i : Fin 3) : pderiv i g = 0 := by
    by_contra hi
    apply (partialLower g i pos).not_ge
    apply min
    refine ⟨hi,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,ind⟩ := hj ha
    apply gradient φ (fun j => (b j).2) ind (fun k => eval (liftPt φ a) (pderiv k g)) _ i
    intro j
    obtain ⟨hl,t,ht⟩ := hb j
    have eq : (fun i => liftPt φ (b j).1 i + liftPt φ (b j).2 i * φ t) = liftPt φ a := by
      funext i
      simpa [liftPt] using congrArg φ (congrFun ht i)
    have e := chain (liftPt φ (b j).1) (liftPt φ (b j).2) (φ t) g
    rw [van _ hl,eq] at e
    simpa [liftPt] using e.symm
  obtain ⟨u,hu,lt,v⟩ := descent g hg pos partials
  exact lt.not_ge (min u ⟨hu,fun x hx => v x (hz x hx)⟩)

lemma degreeChoice (j : ℕ) : ∃ d : ℕ, d^3 ≤ 6*j ∧ 6*j < (d+1)^3 ∧ j < (3+d).choose 3 := by
  let d := Nat.findGreatest (fun k => k^3 ≤ 6*j) (6*j+1)
  have hd : d^3 ≤ 6*j := Nat.findGreatest_spec (P := fun k => k^3 ≤ 6*j) (Nat.zero_le (6*j+1)) (by simp)
  have h : d ≤ 6*j := by
    have e : d ≤ d^3 := by
      by_cases z : d = 0
      · simp [z]
      · simpa using Nat.pow_le_pow_right (show 0 < d by omega) (show 1 ≤ 3 by decide)
    exact e.trans hd
  have high : 6*j < (d+1)^3 := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P := fun k => k^3 ≤ 6*j) (n := 6*j+1) (k := d+1) (Nat.lt_succ_self d) (by omega))
  refine ⟨d,hd,high,?_⟩
  have eq : (3+d).choose 3 * 6 = (d+3)*(d+2)*(d+1) := by
    apply mul_right_cancel₀ (Nat.factorial_pos d).ne'
    rw [add_comm 3 d]
    have e := Nat.add_choose_mul_factorial_mul_factorial d 3
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at e
    norm_num [Nat.factorial] at e
    linarith
  nlinarith

lemma removeLines (L : Finset (Line F)) (J : Finset (Pt F)) (hj : ↑J ⊆ joints L)
    (D : ℕ) (bound : 6*J.card < (D+1)^3) : J.card ≤ L.card * D := by
  induction L using Finset.strongInductionOn generalizing J with
  | _ L ih =>
    obtain h | h := J.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨d,hd,_,dim⟩ := degreeChoice J.card
    obtain ⟨l,hl,few⟩ := sparse (algebraMap F (AlgebraicClosure F)) J L hj h d dim
    have dd : d ≤ D := by
      by_contra! e
      exact (hd.trans_lt bound).not_ge (Nat.pow_le_pow_left e 3)
    let T := J.filter (fun x => ¬ through l x)
    have sub : ↑T ⊆ joints (L.erase l) := by
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨v,hv,ind⟩ := hj a
      refine ⟨v,fun i => ⟨mem_erase.mpr ⟨?_,(hv i).1⟩,(hv i).2⟩,ind⟩
      intro e
      exact b (e ▸ (hv i).2)
    have ht := ih _ (erase_ssubset hl) T sub
      ((Nat.mul_le_mul_left 6 (card_filter_le _ _)).trans_lt bound)
    have count : (J.filter (through l)).card + T.card = J.card :=
      card_filter_add_card_filter_not _
    have eq := congrArg (fun k => k * D) (card_erase_add_one hl)
    rw [add_mul,one_mul] at eq
    nlinarith

lemma finiteBound (L : Finset (Line F)) (J : Finset (Pt F)) (hj : ↑J ⊆ joints L) :
    J.card^2 ≤ (2*L.card)^3 := by
  by_cases z : J.card = 0
  · simp [z]
  obtain ⟨d,hd,high,_⟩ := degreeChoice J.card
  have b := removeLines L J hj d high
  apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero z)
  calc
    _ = J.card^3 := by ring
    _ ≤ (L.card*d)^3 := Nat.pow_le_pow_left b 3
    _ = L.card^3*d^3 := mul_pow _ _ _
    _ ≤ L.card^3*(8*J.card) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- comb.incidence.joints.proof. Arbitrary affine parametrisations over any field. -/
theorem jointsBound (L : Finset (Line F)) :
    (joints L).Finite ∧ ((joints L).ncard : ℝ) ≤ (2*(L.card : ℝ))^((3:ℝ)/2) := by
  have fin : (joints L).Finite := by
    by_contra inf
    obtain ⟨J,hj,h⟩ := Set.Infinite.exists_subset_card_eq inf ((2*L.card)^3+1)
    have e := finiteBound L J hj
    rw [h] at e
    nlinarith
  refine ⟨fin,?_⟩
  have b := finiteBound L fin.toFinset (by simp)
  rw [← Set.ncard_eq_toFinset_card _ fin] at b
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact_mod_cast b
end Arche.Lessons.Incidence.Joints
