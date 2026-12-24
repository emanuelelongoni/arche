import Mathlib
namespace Arche.Lessons.Invariants.QuarterTurn
noncomputable section
open MvPolynomial Complex Module
abbrev R := MvPolynomial (Fin 2) ℂ
local notation "x" => (X 0 : R)
local notation "y" => (X 1 : R)
def rot : R →ₐ[ℂ] R := aeval ![-y,x]
def changeVars : R →ₐ[ℂ] R := aeval ![x+y,C (-I)*(x-y)]
def diag : R →ₐ[ℂ] R := aeval ![C I*x,C (-I)*y]
def fixed (d : ℕ) := homogeneousSubmodule (Fin 2) ℂ d ⊓
  LinearMap.ker (rot.toLinearMap - LinearMap.id)
def count (d : ℕ) := if d%2 = 0 then d/2+1-(d/2)%2 else 0

lemma unitSq : (C I : R)^2 = -1 := by rw [← map_pow, I_sq,map_neg,map_one]

lemma inject : Function.Injective changeVars := by
  let back : R →ₐ[ℂ] R := aeval ![C (2⁻¹ : ℂ)*(x+C I*y),C (2⁻¹ : ℂ)*(x-C I*y)]
  have e : back.comp changeVars = AlgHom.id ℂ R := by
    have two : (2:R)*C (2⁻¹ : ℂ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    ext i : 1
    fin_cases i <;> simp [changeVars,back,algebraMap_eq] <;> grind [unitSq]
  exact Function.LeftInverse.injective (g := back) (fun p => DFunLike.congr_fun e p)

lemma intertwine : diag.comp changeVars = changeVars.comp rot := by
  ext i : 1
  fin_cases i <;> simp [changeVars,diag,rot,algebraMap_eq] <;> grind [unitSq]

lemma weight (p : R) (m : Fin 2 →₀ ℕ) :
    (diag p).coeff m = (I ^ m 0 * (-I) ^ m 1) * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,mul_add]
  | monomial n a =>
    have e : diag (monomial n a) = (I ^ n 0 * (-I) ^ n 1) • monomial n a := by
      rw [smul_eq_C_mul,monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
      simp [diag,algebraMap_eq,mul_pow]
      ring
    rw [e,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,coeff_monomial]
    split <;> simp_all

lemma allowed {i j : ℕ} (h : I^i * (-I)^j = 1) : i%4 = j%4 := by
  have a : I^4 = 1 := by norm_num [show I^4 = (I^2)^2 by ring,I_sq]
  have b : (-I)^4 = 1 := by rw [neg_pow, a]; norm_num
  have red (z : ℂ) (hz : z^4 = 1) (k : ℕ) : z^k = z^(k%4) := by
    calc
      _ = z^(k%4+4*(k/4)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
  rw [red _ a i,red _ b j] at h
  have hi := Nat.mod_lt i (by decide : 0 < 4)
  have hj := Nat.mod_lt j (by decide : 0 < 4)
  generalize i%4 = u at *
  generalize j%4 = v at *
  interval_cases u <;> interval_cases v <;> norm_num [pow_succ,I_mul_I] at * <;>
    (apply_fun Complex.re at h; norm_num at h)

def idx (d j : ℕ) := Finsupp.single (0 : Fin 2) (2*j+(d/2)%2) +
  Finsupp.single 1 (d-(2*j+(d/2)%2))

def project (d : ℕ) : fixed d →ₗ[ℂ] (Fin (count d) → ℂ) where
  toFun p j := (changeVars p.val).coeff (idx d j)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma bound (d : ℕ) : Function.Injective (project d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have h : IsHomogeneous p.val d := p.property.1
  have r : rot p.val = p.val := sub_eq_zero.mp p.property.2
  have s : diag (changeVars p.val) = changeVars p.val :=
    (DFunLike.congr_fun intertwine p.val).trans (congrArg changeVars r)
  have hc : IsHomogeneous (changeVars p.val) d := by
    conv_rhs => rw [← one_mul d]
    unfold changeVars
    apply h.aeval
    intro i
    fin_cases i
    · exact (isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1)
    · exact ((isHomogeneous_X ℂ 0).sub (isHomogeneous_X ℂ 1)).C_mul _
  apply Subtype.ext
  apply inject
  simp only [Submodule.coe_zero,map_zero]
  ext m
  simp only [AddMonoidAlgebra.coeff_zero,Finsupp.coe_zero,Pi.zero_apply]
  by_contra hn
  have e := weight (changeVars p.val) m
  rw [s] at e
  have a := allowed (mul_right_cancel₀ hn (e.symm.trans (one_mul _).symm))
  have b : m 0 + m 1 = d := by
    have t := hc hn
    change Finsupp.weight (fun _ => (1 : ℕ)) m = d at t
    rw [← Finsupp.degree_eq_weight_one] at t
    simpa [Finsupp.degree_eq_sum,Fin.sum_univ_two] using t
  let j : Fin (count d) := ⟨m 0 / 2, by unfold count; split <;> omega⟩
  have eq : idx d j = m := by
    ext i
    fin_cases i <;> simp [idx,j] <;> omega
  apply hn
  rw [← eq]
  exact congrFun hp j
def a := x^2+y^2
def b := x^2*y^2
def c := x*y*(x^2-y^2)

lemma relations : rot a = a ∧ rot b = b ∧ rot c = c ∧ c^2 = b*(a^2-4*b) := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [a,b,c,rot] <;> ring

def basisTerm (d : ℕ) (j : Fin (count d)) :=
  a^(d/2-j.val-j.val%2) * b^(j.val/2) * c^(j.val%2)

lemma arith (d : ℕ) (j : Fin (count d)) :
    2*(d/2-j.val-j.val%2)+4*(j.val/2)+4*(j.val%2) = d ∧
    2*(d/2-j.val-j.val%2)+2*(j.val/2)+3*(j.val%2)+j.val = d := by
  have t := j.isLt
  unfold count at t
  split at t <;> omega

lemma inside (d : ℕ) (j : Fin (count d)) : basisTerm d j ∈ fixed d := by
  constructor
  · have u := isHomogeneous_X ℂ (0 : Fin 2)
    have v := isHomogeneous_X ℂ (1 : Fin 2)
    have ha : IsHomogeneous a 2 := (u.pow 2).add (v.pow 2)
    have hb : IsHomogeneous b 4 := (u.pow 2).mul (v.pow 2)
    have hc : IsHomogeneous c 4 := (u.mul v).mul ((u.pow 2).sub (v.pow 2))
    have h := ((ha.pow (d/2-j.val-j.val%2)).mul (hb.pow (j.val/2))).mul (hc.pow (j.val%2))
    rw [(arith d j).1] at h
    exact h
  · change rot _ - _ = 0
    simp [basisTerm,relations.1,relations.2.1,relations.2.2.1]

def dehom : R →ₐ[ℂ] Polynomial ℂ := aeval ![Polynomial.X,1]

lemma degree (d : ℕ) (j : Fin (count d)) :
    (dehom (basisTerm d j)).Monic ∧ (dehom (basisTerm d j)).natDegree + j.val = d := by
  have ha : dehom a = Polynomial.X^2 + Polynomial.C 1 := by simp [dehom,a]
  have hb : dehom b = Polynomial.X^2 := by simp [dehom,b]
  have hc : dehom c = Polynomial.X*(Polynomial.X^2-Polynomial.C 1) := by simp [dehom,c]
  have u := Polynomial.monic_X_pow_add_C (1:ℂ) (by decide : 2 ≠ 0)
  have v := Polynomial.monic_X_pow (R := ℂ) 2
  have w := (Polynomial.monic_X (R := ℂ)).mul
    (Polynomial.monic_X_pow_sub_C 1 (by decide : 2 ≠ 0))
  simp only [basisTerm,map_mul,map_pow,ha,hb,hc]
  refine ⟨((u.pow _).mul (v.pow _)).mul (w.pow _),?_⟩
  rw [((u.pow _).mul (v.pow _)).natDegree_mul (w.pow _),
    (u.pow _).natDegree_mul (v.pow _),u.natDegree_pow,v.natDegree_pow,w.natDegree_pow,
    Polynomial.monic_X.natDegree_mul (Polynomial.monic_X_pow_sub_C 1 (by decide : 2 ≠ 0)),
    Polynomial.natDegree_X,Polynomial.natDegree_X_pow_sub_C,Polynomial.natDegree_X_pow_add_C,
    Polynomial.natDegree_X_pow]
  have := (arith d j).2
  omega

lemma independent (d : ℕ) : LinearIndependent ℂ (basisTerm d) := by
  apply LinearIndependent.of_comp dehom.toLinearMap
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let f := fun j => dehom (basisTerm d j)
    change ∑ j, g j • f j = 0 at h
    have e := congrArg (Polynomial.lcoeff ℂ (f i).natDegree) h
    rw [map_sum,map_zero] at e
    simp only [map_smul, Polynomial.lcoeff_apply] at e
    rw [Finset.sum_eq_single i] at e
    · simpa [f,(degree d i).1.coeff_natDegree] using e
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with l|l
      · rw [ih j l, zero_smul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt,smul_zero]
        unfold f
        have := (degree d i).2
        have := (degree d j).2
        omega
    · simp

/-- x.ring.invariants.quarter-turn.solution. The homogeneous invariant
space has the indicated dimension and basis in every degree. -/
theorem graded (d : ℕ) : finrank ℂ (fixed d) = count d ∧
    Submodule.span ℂ (Set.range (basisTerm d)) = fixed d ∧
    LinearIndependent ℂ (basisTerm d) ∧ c^2 = b*(a^2-4*b) := by
  have h := LinearMap.finrank_le_finrank_of_injective (bound d)
  simp at h
  let := Module.Finite.of_injective (project d) (bound d)
  have l : Submodule.span ℂ (Set.range (basisTerm d)) ≤ fixed d :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact inside d i)
  have e := finrank_span_eq_card (independent d)
  rw [Fintype.card_fin] at e
  have eq := Submodule.eq_of_le_of_finrank_le l (h.trans e.ge)
  rw [eq] at e
  exact ⟨e,eq,independent d,relations.2.2.2⟩
/-- x.ring.invariants.quarter-turn.solution. The Hilbert series, with
the two denominators cleared in the formal power series ring. -/
theorem series :
    let t := PowerSeries.X (R := ℂ)
    PowerSeries.mk (fun d => (finrank ℂ (fixed d) : ℂ)) * (1-t^2)*(1-t^4) = 1+t^4 := by
  dsimp only
  simp_rw [(graded _).1]
  rw [mul_sub,mul_one,mul_sub,mul_one,sub_mul,mul_assoc,← pow_add]
  ext n
  simp only [map_sub,map_add,PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
    PowerSeries.coeff_one,PowerSeries.coeff_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;> norm_num [count]
  have e : count n + count (n-6) = count (n-2) + count (n-4) := by
    unfold count
    split_ifs <;> omega
  norm_num [show 2 ≤ n by omega, show 4 ≤ n by omega, show 6 ≤ n by omega,
    show n ≠ 0 by omega, show n ≠ 4 by omega]
  have h := congrArg (Nat.cast : ℕ → ℂ) e
  push_cast at h
  linear_combination h
/-- x.ring.invariants.quarter-turn.solution. The elementary symmetric
polynomials in the two squares are algebraically independent. -/
theorem free : Function.Injective (aeval ![a,b] : R →ₐ[ℂ] R) := by
  let e := esymmAlgHom (Fin 2) ℂ 2
  have t : esymm (Fin 2) ℂ 2 = x*y := by
    have h : (2 : ℕ) = Finset.card (Finset.univ : Finset (Fin 2)) := by simp
    have u := Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
    rw [← h] at u
    rw [esymm,u]
    simp [Fin.prod_univ_two]
  have eq : (aeval ![a,b] : R →ₐ[ℂ] R) =
      (expand 2).comp ((symmetricSubalgebra (Fin 2) ℂ).val.comp e) := by
    ext i : 1
    fin_cases i <;> simp [e,esymmAlgHom,esymm_one,Fin.sum_univ_two,t,a,b]
  rw [eq]
  exact (expand_injective (by decide : 0 < 2)).comp
    (Subtype.val_injective.comp (esymmAlgHom_fin_bijective ℂ 2).1)

/-- x.ring.invariants.quarter-turn.solution. Swapping the variables
separates the two summands. -/
theorem direct (p q : R) (h : aeval ![a,b] p + c * aeval ![a,b] q = 0) :
    aeval ![a,b] p = 0 ∧ c * aeval ![a,b] q = 0 := by
  let s : R →ₐ[ℂ] R := aeval ![y,x]
  have eq : s.comp (aeval ![a,b]) = aeval ![a,b] := by
    ext i : 1
    fin_cases i <;> simp [a,b,s] <;> ring
  have neg : s c = -c := by simp [s,c]; ring
  have e := DFunLike.congr_arg s h
  rw [map_add,map_mul,map_zero,neg,← AlgHom.comp_apply,← AlgHom.comp_apply s,eq] at e
  constructor <;> grind
/-- x.ring.invariants.quarter-turn.solution. Molien numerator over
the common denominator (1-t)^2 (1+t)^2 (1+t^2). -/
theorem molien (t : ℂ) :
    (1-I*t)*(1+I*t) = 1+t^2 ∧
    (1+t)^2*(1+t^2)+(1-t)^2*(1+t^2)+2*(1-t)^2*(1+t)^2 = 4*(1+t^4) ∧
    (1-t)^2*(1+t)^2*(1+t^2) = (1-t^2)*(1-t^4) := by
  refine ⟨?_,by ring,by ring⟩
  linear_combination -t^2 * I_sq
def ab : R →ₐ[ℂ] R := aeval ![a,b]

lemma pieces (p : R) (h : rot p = p) (d : ℕ) :
    homogeneousComponent d p ∈ fixed d := by
  refine ⟨homogeneousComponent_isHomogeneous _ _,?_⟩
  have comm : rot (homogeneousComponent d p) = homogeneousComponent d (rot p) := by
    rw [← sum_homogeneousComponent p,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi := homogeneousComponent_isHomogeneous i p
    have hr : IsHomogeneous (rot (homogeneousComponent i p)) i := by
      have q : ∀ j : Fin 2, IsHomogeneous (![ -y,x] j) 1 := by
        intro j
        fin_cases j
        · exact (isHomogeneous_X ℂ 1).neg
        · exact isHomogeneous_X ℂ 0
      simpa only [rot,one_mul] using hi.aeval _ q
    rw [homogeneousComponent_of_mem hi, homogeneousComponent_of_mem hr]
    split <;> simp
  exact sub_eq_zero.mpr (comm.trans (congrArg (homogeneousComponent d) h))

/-- x.ring.invariants.quarter-turn.solution. Summing the graded pieces gives
the two polynomial summands for every invariant. -/
theorem ringDescription (p : R) :
    rot p = p ↔ ∃ u v, p = ab u + c * ab v := by
  let W := LinearMap.range ab.toLinearMap ⊔ LinearMap.range
    ((LinearMap.mul ℂ R c).comp ab.toLinearMap)
  constructor
  · intro h
    have hp : p ∈ W := by
      rw [← sum_homogeneousComponent p]
      apply Submodule.sum_mem
      intro d _
      have l : fixed d ≤ W := by
        rw [← (graded d).2.1]
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        let u := x^(d/2-j.val-j.val%2)*y^(j.val/2)
        have hu : ab u = a^(d/2-j.val-j.val%2)*b^(j.val/2) := by simp [ab,u]
        unfold basisTerm
        rw [← hu]
        rcases Nat.mod_two_eq_zero_or_one j.val with e|e
        · rw [e,pow_zero,mul_one]
          exact le_sup_left (a := LinearMap.range ab.toLinearMap)
            (b := LinearMap.range ((LinearMap.mul ℂ R c).comp ab.toLinearMap)) (show ab u ∈ _ from ⟨u,rfl⟩)
        rw [e,pow_one,mul_comm]
        exact (show LinearMap.range ((LinearMap.mul ℂ R c).comp ab.toLinearMap) ≤ W from
          le_sup_right) (show c * ab u ∈ _ from ⟨u,rfl⟩)
      exact l (pieces p h d)
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,e⟩ := Submodule.mem_sup.mp hp
    exact ⟨u,v,e.symm⟩
  · rintro ⟨u,v,rfl⟩
    have eq : rot.comp ab = ab := by
      ext i : 1
      fin_cases i <;> simp [ab,relations.1,relations.2.1]
    rw [map_add,map_mul,relations.2.2.1,← AlgHom.comp_apply,← AlgHom.comp_apply rot,eq]
/-- x.ring.invariants.quarter-turn.solution. The ring, its relation,
the free generators, directness and the formal series. -/
theorem solution :
    (∀ p : R, rot p = p ↔ ∃ u v, p = ab u + c * ab v) ∧
    c^2 = b*(a^2-4*b) ∧ Function.Injective ab ∧
    (∀ u v, ab u + c * ab v = 0 → ab u = 0 ∧ c * ab v = 0) ∧
    (let t := PowerSeries.X (R := ℂ)
     PowerSeries.mk (fun d => (finrank ℂ (fixed d) : ℂ)) * (1-t^2)*(1-t^4) = 1+t^4) :=
  ⟨ringDescription,relations.2.2.2,free,direct,series⟩
end
end Arche.Lessons.Invariants.QuarterTurn
