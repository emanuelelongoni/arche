import Mathlib
namespace Arche.Lessons.Invariants.BinaryForms
noncomputable section
open Polynomial Complex
abbrev V := ℂ × ℂ
def det (u v : V) := u.1*v.2-u.2*v.1
def act (a b c d : ℂ) (u : V) : V := (u.1*a+u.2*c,u.1*b+u.2*d)
def Q (u v : V) := ![u.1*v.1,u.1*v.2+u.2*v.1,u.2*v.2]
def B (u v w : V) := ![u.1*v.1*w.1,(u.1*v.2+u.2*v.1)*w.1+u.1*v.1*w.2,
  u.2*v.2*w.1+(u.1*v.2+u.2*v.1)*w.2,u.2*v.2*w.2]
def normQ (s : ℂ) := ![0,s,0]
def normB (s : ℂ) := ![0,s,s,0]
def D₂ {R : Type*} [CommRing R] (q : Fin 3 → R) := q 1^2-4*q 0*q 2
def D₃ {R : Type*} [CommRing R] (q : Fin 4 → R) :=
  q 1^2*q 2^2-4*q 0*q 2^3-4*q 1^3*q 3-27*q 0^2*q 3^2+18*q 0*q 1*q 2*q 3

/-- ring.invariants.binary-forms.proof, step 1. Each bracket is unchanged. -/
theorem bracket (u v : V) {a b c d : ℂ} (h : a*d-b*c=1) :
    det (act a b c d u) (act a b c d v) = det u v := by
  unfold det act
  dsimp
  linear_combination (u.1*v.2-u.2*v.1)*h

/-- ring.invariants.binary-forms.proof, both explicit formulas, including
factors with vanishing leading coefficient. -/
theorem formula (u v w : V) : D₂ (Q u v) = det u v ^ 2 ∧
    D₃ (B u v w) = det u v ^ 2 * det u w ^ 2 * det v w ^ 2 := by
  constructor <;> simp [Q,B,D₂,D₃,det] <;> ring

lemma splitQ (a b c : ℂ) : ∃ u v, Q u v = ![a,b,c] := by
  by_cases ha : a = 0
  · subst a
    exact ⟨(0,1),(b,c),by ext i; fin_cases i <;> simp [Q]⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (by decide : 0 < 2)
  refine ⟨(a,(b+z)/2),(1,(b-z)/(2*a)),?_⟩
  ext i
  fin_cases i <;> simp [Q] <;> field_simp <;> grind

lemma splitB (a b c d : ℂ) : ∃ u v w, B u v w = ![a,b,c,d] := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨u,v,h⟩ := splitQ b c d
    refine ⟨u,v,(0,1),?_⟩
    have e := congrFun h 0
    have f := congrFun h 1
    have g := congrFun h 2
    ext i
    fin_cases i <;> simp [B,Q] at * <;> assumption
  let p := C a*X^3+C b*X^2+C c*X+C d
  have hp : p.degree ≠ 0 := by
    intro h
    have e := coeff_eq_zero_of_natDegree_lt (p := p)
      (show p.natDegree < 3 by simp [natDegree,h])
    norm_num [p,coeff_C_mul,coeff_X_pow,coeff_X] at e
    contradiction
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root p hp
  simp [IsRoot,p] at hr
  obtain ⟨u,v,h⟩ := splitQ a (b+a*r) (c+(b+a*r)*r)
  refine ⟨u,v,(1,-r),?_⟩
  have e := congrFun h 0
  have f := congrFun h 1
  have g := congrFun h 2
  ext i
  fin_cases i <;> simp [B,Q] at * <;> grind

lemma root (p : ℂ[X]) (k : ℕ) (hk : 0 < k) (z : ℂ)
    (hz : ∀ n : ℕ, z^n = 1 → k ∣ n) (h : ∀ s, p.eval (z*s) = p.eval s) :
    ∃ q : ℂ[X], ∀ s, p.eval s = q.eval (s^k) := by
  have e : p.comp (C z*X) = p := by
    apply eq_of_infinite_eval_eq
    exact Set.infinite_univ.mono fun s _ => by simp [eval_comp,h]
  have eq : expand ℂ k (contract k p) = p := by
    ext n
    rw [coeff_expand hk]
    split
    · rename_i hn
      rw [coeff_contract hk.ne',Nat.div_mul_cancel hn]
    · rename_i hn
      by_contra hp
      apply hn
      apply hz
      apply mul_left_cancel₀ (Ne.symm hp)
      rw [mul_one,← comp_C_mul_X_coeff,e]
  refine ⟨contract k p,fun s => ?_⟩
  conv_lhs => rw [← eq, expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X]

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℂ
def val {n : ℕ} (F : P n) (q : Fin n → ℂ) := MvPolynomial.eval q F

lemma line {n : ℕ} (F : P n) (v : Fin n → ℂ) :
    ∃ p : ℂ[X], ∀ s, p.eval s = val F (fun i => v i*s) := by
  let f : P n →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval (fun i => C (v i)*X)
  refine ⟨f F,fun s => ?_⟩
  have e : (evalRingHom s).comp f.toRingHom = MvPolynomial.eval (fun i => v i*s) := by
    ext i <;> simp [f]
  exact DFunLike.congr_fun e F

lemma extend {n : ℕ} (F D : P n) (v : Fin n → ℂ) (hv : val D v ≠ 0)
    (q : ℂ[X]) (h : ∀ t, val D t ≠ 0 → val F t = q.eval (val D t)) :
    ∀ t, val F t = q.eval (val D t) := by
  let H : P n := aeval D q
  have e (t) : val H t = q.eval (val D t) := by
    have eq : (MvPolynomial.eval t).comp (aeval D).toRingHom = evalRingHom (val D t) := by
      ext <;> simp [val]
    exact DFunLike.congr_fun eq q
  have z : D*(F-H) = 0 := by
    apply MvPolynomial.funext
    intro t
    rw [map_mul,map_sub,map_zero]
    change val D t * (val F t - val H t) = 0
    by_cases ht : val D t = 0
    · rw [ht,zero_mul]
    rw [e,h t ht,sub_self,mul_zero]
  have hn : D ≠ 0 := by intro hd; exact hv (by simp [hd,val])
  rw [sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hn)]
  exact e
def invQ (F : P 3) := ∀ u v a b c d, a*d-b*c = 1 →
  val F (Q (act a b c d u) (act a b c d v)) = val F (Q u v)
def invB (F : P 4) := ∀ u v w a b c d, a*d-b*c = 1 →
  val F (B (act a b c d u) (act a b c d v) (act a b c d w)) = val F (B u v w)

lemma normalQ (F : P 3) (h : invQ F) (u v : V) (hn : D₂ (Q u v) ≠ 0) :
    ∃ s, val F (Q u v) = val F (normQ s) ∧ D₂ (Q u v) = s^2 := by
  rw [(formula u v v).1] at hn ⊢
  have hd : det u v ≠ 0 := by exact fun e => hn (by rw [e]; norm_num)
  refine ⟨det u v,?_,rfl⟩
  have hg : v.2/det u v*u.1 - (-u.2)*(-v.1/det u v) = 1 := by
    field_simp
    unfold det
    ring
  rw [← h u v _ _ _ _ hg]
  congr 1
  ext i
  fin_cases i <;> simp [Q,act,normQ] <;> field_simp <;> simp [det]
  ring

lemma normalB (F : P 4) (h : invB F) (u v w : V) (hn : D₃ (B u v w) ≠ 0) :
    ∃ s, val F (B u v w) = val F (normB s) ∧ D₃ (B u v w) = s^4 := by
  let l := det w v
  let r := det u w
  have nz : det u v*r*l ≠ 0 := by
    intro e
    apply hn
    rw [(formula u v w).2]
    have eq : det v w = -l := by unfold l det; ring
    rw [eq,show det u v^2*det u w^2*(-l)^2 = (det u v*r*l)^2 by unfold r; ring,e]
    norm_num
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (det u v*r*l)⁻¹ (by decide : 0 < 2)
  let a := t*v.2*r
  let b := -t*u.2*l
  let c := -t*v.1*r
  let d := t*u.1*l
  have hg : a*d-b*c = 1 := by
    rw [show a*d-b*c = t^2*(det u v*r*l) by unfold a b c d det; ring,ht,inv_mul_cancel₀ nz]
  have e : B (act a b c d u) (act a b c d v) (act a b c d w) =
      normB ((t*r*det u v)*(t*l*det u v)*(t*r*l)) := by
    have hu : act a b c d u = (t*r*det u v,0) := by
      ext <;> simp [act,a,b,c,d,det] <;> ring
    have hv : act a b c d v = (0,t*l*det u v) := by
      ext <;> simp [act,a,b,c,d,det] <;> ring
    have hw : act a b c d w = (t*r*l,t*r*l) := by
      ext <;> simp [act,a,b,c,d,r,l,det] <;> ring
    rw [hu,hv,hw]
    simp [B,normB]
  refine ⟨_,(h u v w a b c d hg).symm.trans (congrArg (val F) e),?_⟩
  have k := congrArg (D₃ (R := ℂ)) e
  rw [(formula _ _ _).2,bracket _ _ hg,bracket _ _ hg,bracket _ _ hg] at k
  rw [(formula _ _ _).2,k]
  simp [normB,D₃]
  ring

/-- ring.invariants.binary-forms.proof, part (b) for quadratics. -/
theorem quadratic (F : P 3) (h : invQ F) :
    ∃ q : ℂ[X], ∀ t, val F t = q.eval (D₂ t) := by
  obtain ⟨p,hp⟩ := line F ![0,1,0]
  have e (s) : p.eval s = val F (normQ s) := by
    rw [hp]
    congr 1
    ext i
    fin_cases i <;> simp [normQ]
  have even (s) : p.eval (-1*s) = p.eval s := by
    rw [e,e]
    simpa [Q,act,normQ] using h (s,0) (0,1) 0 (-1) 1 0 (by norm_num)
  obtain ⟨q,hq⟩ := root p 2 (by decide) (-1) (by
    intro n hn
    rcases Nat.even_or_odd n with he|ho
    · exact even_iff_two_dvd.mp he
    rw [ho.neg_one_pow] at hn
    norm_num at hn) even
  let D : P 3 := D₂ MvPolynomial.X
  have ed (t) : val D t = D₂ t := by simp [val,D,D₂]
  refine ⟨q,?_⟩
  simp_rw [← ed]
  apply extend F D (normQ 1) (by rw [ed]; norm_num [D₂,normQ])
  intro t hn
  rw [ed] at hn ⊢
  obtain ⟨u,v,eq⟩ := splitQ (t 0) (t 1) (t 2)
  have f : Q u v = t := eq.trans (by ext i; fin_cases i <;> rfl)
  rw [← f] at hn ⊢
  obtain ⟨s,hs,hd⟩ := normalQ F h u v hn
  rw [hs,hd,← e,hq]

/-- ring.invariants.binary-forms.proof, part (b) for cubics. -/
theorem cubic (F : P 4) (h : invB F) :
    ∃ q : ℂ[X], ∀ t, val F t = q.eval (D₃ t) := by
  obtain ⟨p,hp⟩ := line F ![0,1,1,0]
  have e (s) : p.eval s = val F (normB s) := by
    rw [hp]
    congr 1
    ext i
    fin_cases i <;> simp [normB]
  have turn (s) : p.eval (-I*s) = p.eval s := by
    rw [e,e]
    have a := h (s,0) (0,1) (1,1) 0 I I 0 (by simp)
    simp [B,act] at a
    convert a using 2 <;> ext i <;> fin_cases i <;> simp [normB] <;> grind [I_mul_I]
  obtain ⟨q,hq⟩ := root p 4 (by decide) (-I) (by
    intro n hn
    have h4 : (-I)^4 = 1 := by norm_num [pow_succ]
    have he : (-I)^(n%4) = 1 := by
      conv_rhs => rw [← hn]
      conv_rhs => arg 2; rw [← Nat.mod_add_div n 4]
      rw [pow_add,pow_mul,h4,one_pow,mul_one]
    rw [Nat.dvd_iff_mod_eq_zero]
    have hi := Nat.mod_lt n (by decide : 0 < 4)
    generalize n%4 = u at *
    interval_cases u <;> norm_num [pow_succ] at * <;> apply_fun Complex.re at he <;> norm_num at he) turn
  let D : P 4 := D₃ MvPolynomial.X
  have ed (t) : val D t = D₃ t := by simp [val,D,D₃]
  refine ⟨q,?_⟩
  simp_rw [← ed]
  apply extend F D (normB 1) (by rw [ed]; norm_num [D₃,normB])
  intro t hn
  rw [ed] at hn ⊢
  obtain ⟨u,v,w,eq⟩ := splitB (t 0) (t 1) (t 2) (t 3)
  have f : B u v w = t := eq.trans (by ext i; fin_cases i <;> rfl)
  rw [← f] at hn ⊢
  obtain ⟨s,hs,hd⟩ := normalB F h u v w hn
  rw [hs,hd,← e,hq]
namespace General
open MvPolynomial Finset AddMonoidAlgebra
variable {n : ℕ} [NeZero n]
abbrev Co (n : ℕ) := MvPolynomial (Option (Fin n)) ℂ
def coord (c : ℂ) : Option (Fin n) → P n
  | none => MvPolynomial.C c
  | some i => MvPolynomial.C c * esymm (Fin n) ℂ (i.val+1)

omit [NeZero n] in
lemma term (k : ℕ) (t : Fin n →₀ ℕ) (r : ℂ) (ht : t.degree ≤ k) :
    ∃ H : Co n, H.IsHomogeneous k ∧ ∀ c : ℂ,
      MvPolynomial.aeval (coord c) H = MvPolynomial.C c ^ k * esymmAlgHomMonomial (Fin n) t r := by
  let g : Fin n → Co n := fun i => MvPolynomial.X (some i)
  refine ⟨MvPolynomial.X none ^ (k-t.degree) * MvPolynomial.aeval g (monomial t r),?_,?_⟩
  · have h := ((isHomogeneous_X ℂ (none : Option (Fin n))).pow (k-t.degree)).mul
      ((isHomogeneous_monomial r (show t.degree = t.degree from rfl)).aeval g
        (fun i => isHomogeneous_X _ _))
    simpa [Nat.sub_add_cancel ht] using h
  intro c
  rw [map_mul,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_monomial,esymmAlgHomMonomial,esymmAlgHom_apply,
    MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul,map_prod,map_pow,g,MvPolynomial.aeval_X,coord,MvPolynomial.algebraMap_eq,MvPolynomial.aeval_C,mul_pow,
    prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finsupp.degree_eq_sum]
  conv_rhs => arg 1; rw [← Nat.sub_add_cancel ht,pow_add]
  ring

lemma homogenize (k : ℕ) (p : P n) (hp : p.IsSymmetric)
    (bound : ofLex (p.supDegree toLex) 0 ≤ k) :
    ∃ H : Co n, H.IsHomogeneous k ∧ ∀ c : ℂ,
      MvPolynomial.aeval (coord c) H = MvPolynomial.C c ^ k * p := by
  induction he : p.supDegree toLex using WellFoundedLT.induction generalizing p with
  | ind _ ih =>
    subst he
    obtain rfl|hn := eq_or_ne p 0
    · exact ⟨0,isHomogeneous_zero _ _ _,by simp⟩
    let t := Finsupp.equivFunOnFinite.symm (Fin.invAccumulate n n ↑(ofLex (p.supDegree toLex)))
    have hr : p.leadingCoeff toLex ≠ 0 := by rwa [Ne,leadingCoeff_eq_zero toLex.injective]
    have hd : (esymmAlgHomMonomial (Fin n) t (p.leadingCoeff toLex)).supDegree toLex =
        p.supDegree toLex := by
      rw [← ofLex_inj, DFunLike.ext'_iff, supDegree_esymmAlgHomMonomial hr t le_rfl]
      exact Fin.accumulate_invAccumulate le_rfl hp.antitone_supDegree
    have ht : t.degree ≤ k := by
      rw [← hd,supDegree_esymmAlgHomMonomial hr t le_rfl,Fin.accumulate_apply] at bound
      simpa [Finsupp.degree_eq_sum] using bound
    obtain ⟨H,hH,eH⟩ := term k t (p.leadingCoeff toLex) ht
    rcases supDegree_sub_lt_of_leadingCoeff_eq toLex.injective hd.symm
      (leadingCoeff_esymmAlgHomMonomial t le_rfl).symm with lt|eq
    · have l : ofLex ((p - esymmAlgHomMonomial (Fin n) t (p.leadingCoeff toLex)).supDegree toLex) 0 ≤ k := by
        obtain ⟨i,hi,hl⟩ := lt
        by_cases h : i = 0
        · subst i; exact le_trans (le_of_lt hl) bound
        exact le_trans (hi 0 (by exact lt_of_le_of_ne (Fin.zero_le i) (Ne.symm h))).le bound
      obtain ⟨J,hJ,eJ⟩ := ih _ lt _ (Subalgebra.sub_mem (symmetricSubalgebra (Fin n) ℂ)
        hp (isSymmetric_esymmAlgHomMonomial _ _)) l rfl
      refine ⟨J+H,hJ.add hH,fun c => ?_⟩
      rw [map_add,eJ,eH,mul_sub,sub_add_cancel]
    exact ⟨H,hH,fun c => by rw [eH,← eq]⟩
omit [NeZero n] in
def disc {R : Type*} [CommRing R] (a b : Fin n → R) :=
  ∏ i, ∏ j, if i < j then (a i*b j-b i*a j)^2 else 1

omit [NeZero n] in
lemma sign (z : Fin n → ℂ) :
    (∏ i, ∏ j, if i ≠ j then z j-z i else 1) =
    (∏ i : Fin n, ∏ j, if j < i then (-1:ℂ) else 1) * disc 1 z := by
  let g := fun i j => if i < j then z j-z i else 1
  have e (i j) : (if i ≠ j then z j-z i else 1) =
      (if j < i then (-1:ℂ) else 1) * g i j * g j i := by
    rcases lt_trichotomy i j with l|l|l
    · simp [l,l.ne,g,not_lt.mpr l.le]
    · simp [l,g]
    · simp [l,l.ne',g,not_lt.mpr l.le]
  simp_rw [e,prod_mul_distrib]
  rw [prod_comm (f := fun i j => g j i),mul_assoc]
  congr 1
  simp [disc,← sq,g,← Finset.prod_pow,ite_pow]

omit [NeZero n] in
lemma symmetric : IsSymmetric (disc (1 : Fin n → P n) MvPolynomial.X) := by
  intro σ
  apply MvPolynomial.funext
  intro z
  rw [eval_rename]
  have e : disc 1 (z ∘ σ) = disc 1 z := by
    apply mul_left_cancel₀ (show (∏ i : Fin n, ∏ j, if j < i then (-1:ℂ) else 1) ≠ 0 from
      prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => by split <;> simp)
    rw [← sign,← sign]
    exact Fintype.prod_equiv σ _ _ fun i =>
      Fintype.prod_equiv σ _ _ fun j => by simp
  simpa [disc,apply_ite] using e

lemma bound : degreeOf (0 : Fin n) (disc (1 : Fin n → P n) MvPolynomial.X) ≤ 2*n-2 := by
  simp only [disc,Pi.one_apply,one_mul,mul_one]
  apply (degreeOf_prod_le _ _ _).trans
  apply le_trans (b := ∑ i : Fin n, ∑ j : Fin n, if i = 0 ∧ j ≠ 0 then 2 else 0)
  · apply sum_le_sum
    intro i _
    apply (degreeOf_prod_le _ _ _).trans
    apply sum_le_sum
    intro j _
    split
    · rename_i h
      have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) h).ne'
      by_cases hi : i = 0
      · simp only [hi,hj,ne_eq,not_false_eq_true,and_self,ite_true]
        apply (degreeOf_pow_le _ _ _).trans
        apply le_trans (b := 2*1) _ (by decide)
        apply Nat.mul_le_mul_left
        apply (degreeOf_le_totalDegree _ _).trans
        exact (totalDegree_sub _ _).trans (by simp)
      · simp [hi]
        apply le_antisymm _ (Nat.zero_le _)
        apply (degreeOf_pow_le _ _ _).trans
        have z : degreeOf (0 : Fin n) (MvPolynomial.X j - MvPolynomial.X i : P n) = 0 := by
          by_contra hn
          have hh := mem_vars_iff_degreeOf_ne_zero.mpr hn
          have := vars_sub_subset _ hh
          simp [hj.symm,Ne.symm hi] at this
        simp [z]
    · simp
  · rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp only [true_and,← Finset.sum_filter,Finset.filter_ne',sum_const,nsmul_eq_mul,
        card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_id]
      omega
    · intro i _ h; simp [h]
omit [NeZero n] in
lemma scale (a z : Fin n → ℂ) :
    disc a (a*z) = (∏ i,a i)^(2*n-2) * disc 1 z := by
  let g := fun i j : Fin n => if i < j then a i^2 else 1
  let h := fun i j : Fin n => if i < j then a j^2 else 1
  have e (i j : Fin n) : (if i < j then (a i*(a*z) j-(a*z) i*a j)^2 else 1) =
      g i j * h i j * (if i < j then ((1 : Fin n → ℂ) i*z j-z i*1)^2 else 1) := by
    by_cases l : i < j <;> simp [g,h,l]
    ring
  unfold disc
  simp_rw [e,prod_mul_distrib]
  congr 1
  rw [prod_comm (f := h), ← prod_mul_distrib,← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← prod_mul_distrib]
  have eq (j : Fin n) : g i j*h j i = if j ≠ i then a i^2 else 1 := by
    rcases lt_trichotomy i j with l|l|l
    · simp [l,l.ne',g,h,not_lt.mpr l.le]
    · simp [l,g,h]
    · simp [l,l.ne,g,h,not_lt.mpr l.le]
  simp_rw [eq]
  rw [← prod_filter,filter_ne',prod_const,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,← pow_mul]
  congr 1
  omega

def coefficients {R : Type*} [CommRing R] (a b : Fin n → R) :
    Option (Fin n) → R
  | none => ∏ i, a i
  | some i => (∏ j, (Polynomial.C (a j)*Polynomial.X + Polynomial.C (b j))).coeff
      (n-(i.val+1))

omit [NeZero n] in
lemma vieta (a z : Fin n → ℂ) :
    coefficients a (a*z) = fun i => MvPolynomial.eval z (coord (∏ j,a j) i) := by
  funext i
  cases i with
  | none => simp [coefficients,coord]
  | some i =>
    have e (j) : Polynomial.C (a j)*Polynomial.X + Polynomial.C ((a*z) j) =
        Polynomial.C (a j)*(Polynomial.X+Polynomial.C (z j)) := by simp [mul_add]
    simp only [coefficients,e,prod_mul_distrib,← map_prod,Polynomial.coeff_C_mul,
      coord,map_mul,MvPolynomial.eval_C]
    have eq := MvPolynomial.prod_X_add_C_coeff ℂ (Fin n) (n-(i.val+1)) (by simp)
    rw [Fintype.card_fin,Nat.sub_sub_self i.isLt] at eq
    rw [← eq,← Polynomial.coeff_map]
    rw [← Polynomial.coe_mapRingHom,map_prod]
    simp [Polynomial.coe_mapRingHom]
omit [NeZero n] in
lemma specialization (H : Co n) (a b : Fin n → ℂ) :
    MvPolynomial.eval a (MvPolynomial.aeval (coefficients MvPolynomial.X (MvPolynomial.C ∘ b)) H) =
      MvPolynomial.eval (coefficients a b) H := by
  let g : Option (Fin n) → P n := coefficients MvPolynomial.X (MvPolynomial.C ∘ b)
  have e : (MvPolynomial.eval a).comp (MvPolynomial.aeval g).toRingHom =
      MvPolynomial.eval (coefficients a b) := by
    ext i
    · simp
    · cases i with
      | none => simp [g,coefficients]
      | some i =>
        simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
          MvPolynomial.aeval_X,MvPolynomial.eval_X,g,coefficients]
        rw [← Polynomial.coeff_map,← Polynomial.coe_mapRingHom,map_prod]
        simp [Polynomial.coe_mapRingHom]
  exact DFunLike.congr_fun e H

/-- ring.invariants.binary-forms.proof, part (a). The coefficients are
indexed by none for the leading term and some i for the next n terms.
Homogenize the symmetric expression and extend across leading coefficient zero. -/
theorem discriminant :
    ∃ H : Co n, H.IsHomogeneous (2*n-2) ∧ H ≠ 0 ∧
      (∀ a b : Fin n → ℂ, MvPolynomial.eval (coefficients a b) H = disc a b) ∧
      ∀ (a b : Fin n → ℂ) (r s t u : ℂ), r*u-s*t=1 →
        MvPolynomial.eval (coefficients (fun i => a i*r+b i*t) (fun i => a i*s+b i*u)) H =
          MvPolynomial.eval (coefficients a b) H := by
  let p := disc (1 : Fin n → P n) MvPolynomial.X
  have hb : (ofLex (p.supDegree toLex)) 0 ≤ 2*n-2 := by
    by_cases h : p = 0
    · simp [h,supDegree_zero,bot_eq_zero]
    apply degreeOf_le_iff.mp bound
    rw [MvPolynomial.mem_support_iff]
    change p.coeff _ ≠ 0
    rwa [← MvPolynomial.leadingCoeff_toLex,Ne,leadingCoeff_eq_zero toLex.injective]
  obtain ⟨H,hH,eH⟩ := homogenize _ p symmetric hb
  have main (a b : Fin n → ℂ) :
      MvPolynomial.eval (coefficients a b) H = disc a b := by
    let L : P n := ∏ i, MvPolynomial.X i
    let W : P n := MvPolynomial.aeval (coefficients MvPolynomial.X (MvPolynomial.C ∘ b)) H
    let D : P n := disc MvPolynomial.X (MvPolynomial.C ∘ b)
    have de (x : Fin n → ℂ) : MvPolynomial.eval x D = disc x b := by
      simp [D,disc,apply_ite]
    have hn : L ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => MvPolynomial.X_ne_zero _
    have eq : L*(W-D) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul,map_sub,map_zero,de]
      by_cases hx : MvPolynomial.eval x L = 0
      · rw [hx,zero_mul]
      simp [L] at hx
      let z := b/x
      have ez : b = x*z := by
        ext i
        have hi := prod_ne_zero_iff.mp hx i (mem_univ _)
        exact (mul_div_cancel₀ (b i) hi).symm
      unfold W
      rw [specialization,ez,vieta,scale]
      have hh := DFunLike.congr_arg (MvPolynomial.aeval z) (eH (∏ i,x i))
      rw [MvPolynomial.comp_aeval_apply] at hh
      simp only [MvPolynomial.aeval_eq_eval,map_mul,map_pow,MvPolynomial.eval_C] at hh
      rw [hh]
      simp [p,disc,apply_ite]
    have we := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hn)
    rw [← specialization, ← de]
    exact DFunLike.congr_arg (MvPolynomial.eval a) we
  refine ⟨H,hH,?_,main,?_⟩
  · intro h
    let z := fun i : Fin n => (i.val : ℂ)
    have e := main 1 z
    rw [h,map_zero] at e
    apply Ne.symm _ e
    unfold disc
    refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => ?_
    split
    · rename_i l
      simp [z,sub_ne_zero,Fin.val_ne_iff.mpr l.ne']
    · exact one_ne_zero
  · intro a b r s t u h
    rw [main,main]
    unfold disc
    apply prod_congr rfl
    intro i _
    apply prod_congr rfl
    intro j _
    rw [show (a i*r+b i*t)*(a j*s+b j*u)-(a i*s+b i*u)*(a j*r+b j*t) =
      a i*b j-b i*a j from bracket (a i,b i) (a j,b j) h]
end General
open General in
/-- ring.invariants.binary-forms.proof. Positive-degree discriminants in
factor coordinates and generation on the full quadratic and cubic spaces. -/
theorem binaryForms (n : ℕ) [NeZero n] :
    (∃ H : Co n, H.IsHomogeneous (2*n-2) ∧ H ≠ 0 ∧
      (∀ a b : Fin n → ℂ, MvPolynomial.eval (coefficients a b) H = disc a b) ∧
      ∀ (a b : Fin n → ℂ) (r s t u : ℂ), r*u-s*t=1 →
        MvPolynomial.eval (coefficients (fun i => a i*r+b i*t) (fun i => a i*s+b i*u)) H =
          MvPolynomial.eval (coefficients a b) H) ∧
    (∀ u v w, D₂ (Q u v) = det u v ^ 2 ∧
      D₃ (B u v w) = det u v ^ 2 * det u w ^ 2 * det v w ^ 2) ∧
    (∀ F : P 3, invQ F → ∃ q : ℂ[X], ∀ t, val F t = q.eval (D₂ t)) ∧
    (∀ F : P 4, invB F → ∃ q : ℂ[X], ∀ t, val F t = q.eval (D₃ t)) :=
  ⟨discriminant,formula,quadratic,cubic⟩
end
end Arche.Lessons.Invariants.BinaryForms
