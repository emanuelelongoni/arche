import Mathlib
noncomputable section
open Finset ComplexConjugate
namespace Arche.Lessons.FiniteFourier.PrimeMinors
open MvPolynomial Matrix
variable {k : ℕ}
abbrev R (k : ℕ) := MvPolynomial (Fin k) ℤ
abbrev Pair (k : ℕ) := Σ _ : Fin k, Fin k
def edges (k : ℕ) : Finset (Pair k) := univ.sigma fun i => Ioi i
def diff (e : Pair k) : R k := X e.2 - X e.1
def D (b : Fin k → ℕ) : R k := (Matrix.of fun j i => (X i : R k) ^ b j).det

def collapse (e : Pair k) (i : Fin k) := if i = e.2 then e.1 else i
def sub (e : Pair k) := eval₂Hom (C : ℤ →+* R k) (fun i => X (collapse e i))

lemma kernel (e : Pair k) (f : R k) : diff e ∣ f - sub e f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [sub]
  | add f g hf hg =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    have h : diff e ∣ (X i : R k) - sub e (X i) := by
      simp only [sub,eval₂Hom_X',collapse]
      split
      · subst i; exact dvd_refl _
      simp
    rw [map_mul,show f * X i - sub e f * sub e (X i) =
      (f-sub e f)*X i + sub e f*(X i-sub e (X i)) by ring1]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right h _)

lemma factor (b : Fin k → ℕ) (s : Finset (Pair k)) (hs : s ⊆ edges k) :
    (∏ e ∈ s, diff e) ∣ D b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have lt : e.1 < e.2 := (mem_Ioi.mp (mem_sigma.mp (hs (mem_insert_self _ _))).2)
    have z : sub e (D b) = 0 := by
      rw [D,RingHom.map_det]
      apply Matrix.det_zero_of_column_eq lt.ne
      intro j
      simp [sub,collapse,lt.ne]
    obtain ⟨q,hq⟩ := ih (fun i hi => hs (mem_insert_of_mem hi))
    have nz : sub e (∏ a ∈ s, diff a) ≠ 0 := by
      rw [map_prod]
      apply prod_ne_zero_iff.mpr
      intro a ha
      have al : a.1 < a.2 := mem_Ioi.mp (mem_sigma.mp (hs (mem_insert_of_mem ha))).2
      have ne : a.1 ≠ e.1 ∨ a.2 ≠ e.2 := by
        by_contra! h
        exact he ((show a = e from Sigma.ext h.1 (heq_of_eq h.2)) ▸ ha)
      rw [diff,map_sub,sub_ne_zero]
      simp only [sub,eval₂Hom_X',Ne,X_injective.eq_iff,collapse]
      split_ifs <;> omega
    rw [hq,map_mul] at z
    have d := kernel e q
    rw [(mul_eq_zero.mp z).resolve_left nz,sub_zero] at d
    rw [prod_insert he,hq,mul_comm (diff e)]
    exact mul_dvd_mul_left _ d

def theta (i : Fin k) : R k →+ R k where
  toFun f := X i * pderiv i f
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

lemma rule (i : Fin k) (f g : R k) :
    theta i (f*g) = theta i f * g + f * theta i g := by
  simp only [theta,AddMonoidHom.coe_mk,ZeroHom.coe_mk,pderiv_mul]
  ring1

def test : List (Fin k) → R k →+ ℤ
  | [] => (eval (fun _ => 1)).toAddMonoidHom
  | i::l => (test l).comp (theta i)

lemma product (l : List (Fin k)) (f g : R k)
    (h : ∀ t : List (Fin k), t.length < l.length → test t g = 0) :
    test l (f*g) = eval (fun _ => 1) f * test l g := by
  induction l generalizing f g with
  | nil => exact map_mul (eval _) _ _
  | cons i l ih =>
    change test l (theta i (f*g)) = _ * test l (theta i g)
    rw [rule,map_add,ih _ g (fun t ht => h t (by simp; omega)),h l (by simp),
      mul_zero,zero_add]
    exact ih _ _ (fun t ht => h (i::t) (by simpa))

lemma vanish (s : Finset (Pair k)) (l : List (Fin k)) (h : l.length < #s) :
    test l (∏ e ∈ s, diff e) = 0 := by
  induction s using Finset.induction_on generalizing l with
  | empty => simp at h
  | @insert e s he ih =>
    rw [card_insert_of_notMem he] at h
    rw [prod_insert he,product _ _ _ (fun t ht => ih t (by omega))]
    simp [diff]

def ops (k : ℕ) : List (Fin k) := (edges k).toList.map Sigma.snd

lemma transfer (f : R k) : test (ops k) (f * ∏ e ∈ edges k, diff e) =
    eval (fun _ => 1) f * test (ops k) (∏ e ∈ edges k, diff e) := by
  exact product _ _ _ (fun t ht => vanish _ _ (by simpa [ops] using ht))


lemma eigen (b : Fin k → ℕ) (i : Fin k) (s : Finset (Fin k)) :
    theta i (∏ j ∈ s, X j ^ b j) =
    (if i ∈ s then (b i : R k) else 0) * ∏ j ∈ s, X j ^ b j := by
  have single (j : Fin k) : theta i (X j ^ b j) =
      (if i = j then (b j : R k) else 0) * X j ^ b j := by
    change X i * pderiv i (X j ^ b j) = _
    rw [Derivation.leibniz_pow]
    by_cases h : i = j
    · subst j
      cases b i <;> simp [nsmul_eq_mul,smul_eq_mul,pow_succ]; ring1
    simp [h,pderiv_X_of_ne (Ne.symm h)]
  induction s using Finset.induction_on with
  | empty => simp [theta]
  | @insert j s hj ih =>
    rw [prod_insert hj,rule,single,ih]
    by_cases h : i = j
    · subst j; simp [hj,mul_assoc]
    simp [h]; split <;> ring1

lemma monomial (b : Fin k → ℕ) (l : List (Fin k)) :
    test l (∏ j, X j ^ b j) = (l.map (fun j => (b j : ℤ))).prod := by
  induction l with
  | nil => simp [test]
  | cons i l ih =>
    change test l (theta i _) = _
    rw [eigen,ite_eq_left (mem_univ _),← nsmul_eq_mul,map_nsmul,ih]
    simp

lemma differentiated (b : Fin k → ℕ) :
    test (ops k) (D b) = (vandermonde fun j => (b j : ℤ)).det := by
  rw [D,det_apply',det_apply',map_sum]
  apply sum_congr rfl
  intro σ _
  simp only [of_apply,vandermonde_apply,← zsmul_eq_mul,map_zsmul]
  rw [monomial (fun j => b (σ j)),ops,List.map_map,prod_map_toList,edges,prod_sigma]
  have swap : (∏ i : Fin k, ∏ j ∈ Ioi i, (b (σ j) : ℤ)) =
      ∏ j : Fin k, ∏ _i ∈ Iio j, (b (σ j) : ℤ) := by
    apply prod_comm'
    simp
  simpa [Function.comp_def,Fin.card_Iio] using
    congrArg (fun z : ℤ => (↑(Equiv.Perm.sign σ) : ℤ) • z) swap

lemma standard : D (fun i : Fin k => i.val) = ∏ e ∈ edges k, diff e := by
  change (vandermonde (X : Fin k → R k)).transpose.det = _
  rw [det_transpose,det_vandermonde,edges,prod_sigma]
  rfl

variable {p : ℕ} [Fact p.Prime]

lemma atOne (b : Fin k → ZMod p) (hb : Function.Injective b) (f : R k)
    (hf : D (fun j => (b j).val) = (∏ e ∈ edges k, diff e) * f) :
    ¬ (p : ℤ) ∣ eval (fun _ => 1) f := by
  have d := differentiated (fun j => (b j).val)
  rw [hf,mul_comm,transfer,← standard,differentiated] at d
  intro bad
  have z := dvd_mul_of_dvd_left bad (vandermonde fun i : Fin k => (i.val : ℤ)).det
  rw [d] at z
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr z
  rw [det_vandermonde] at h
  push_cast at h
  simp only [ZMod.natCast_zmod_val] at h
  exact (det_vandermonde_ne_zero_iff.mpr hb) ((det_vandermonde b).trans h)


lemma specialize (ζ : ℂ) (hz : IsPrimitiveRoot ζ p) (a : Fin k → ZMod p)
    (f : R k) (h : ¬ (p : ℤ) ∣ eval (fun _ => 1) f) :
    eval₂Hom (Int.castRingHom ℂ) (fun i => ζ ^ (a i).val) f ≠ 0 := by
  let S := eval₂Hom (Int.castRingHom (Polynomial ℤ))
    (fun i => Polynomial.X ^ (a i).val)
  let Q := S f
  have one : Polynomial.eval 1 Q = eval (fun _ => 1) f := by
    have e : (Polynomial.evalRingHom (1 : ℤ)).comp S = eval (fun _ => 1) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [S]
      intro i; simp [S]
    exact DFunLike.congr_fun e f
  intro zero
  have root : Polynomial.aeval ζ Q = 0 := by
    have e : (Polynomial.aeval ζ).toRingHom.comp S =
        eval₂Hom (Int.castRingHom ℂ) (fun i => ζ ^ (a i).val) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [S]
      intro i; simp [S]
    exact (DFunLike.congr_fun e f).trans zero
  have pos := (Fact.out : p.Prime).pos
  have dv := minpoly.isIntegrallyClosed_dvd (hz.isIntegral pos) root
  rw [← Polynomial.cyclotomic_eq_minpoly hz pos] at dv
  obtain ⟨q,hq⟩ := dv
  apply h
  rw [← one,hq,Polynomial.eval_mul,Polynomial.eval_one_cyclotomic_prime]
  exact dvd_mul_right _ _

/-- ana.finfourier.prime-minors.proof -/
theorem minor (ζ : ℂ) (hz : IsPrimitiveRoot ζ p) (a b : Fin k → ZMod p)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (Matrix.of fun i j => ζ ^ ((a i).val * (b j).val)).det ≠ 0 := by
  obtain ⟨f,hf⟩ := factor (fun j => (b j).val) (edges k) (Subset.refl _)
  let v := fun i => ζ ^ (a i).val
  have hv : Function.Injective v := fun i j h => ha (ZMod.val_injective p
    (hz.pow_inj (a i).val_lt (a j).val_lt h))
  let E := eval₂Hom (Int.castRingHom ℂ) v
  have nz : E (D fun j => (b j).val) ≠ 0 := by
    rw [hf,map_mul,← standard,D,RingHom.map_det]
    apply mul_ne_zero _ (specialize ζ hz a f (atOne b hb f hf))
    have mat : E.mapMatrix (Matrix.of fun j i => (X i : R k)^j.val) =
        (vandermonde v).transpose := by
      ext; simp [E,vandermonde_apply]
    rw [mat,det_transpose]
    exact det_vandermonde_ne_zero_iff.mpr hv
  rw [D,RingHom.map_det,← det_transpose] at nz
  have eq : (E.mapMatrix (Matrix.of fun j i => (X i : R k)^(b j).val)).transpose =
      Matrix.of fun i j => ζ ^ ((a i).val * (b j).val) := by
    ext; simp [E,v,pow_mul]
  rwa [eq] at nz

