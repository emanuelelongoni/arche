import Mathlib

namespace Arche.Lessons.PolynomialRoots.Curves
open Polynomial Finset IsLocalization
open scoped nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] {m n : ℕ}

set_option maxHeartbeats 600000 in
private lemma gauss (f g : K[X][X]) (nf : f ≠ 0) (cop : IsRelPrime f g) :
    IsCoprime (f.map (algebraMap K[X] (FractionRing K[X])))
      (g.map (algebraMap K[X] (FractionRing K[X]))) := by
  let : NormalizedGCDMonoid K[X] := Classical.arbitrary _
  let i := algebraMap K[X] (FractionRing K[X])
  apply isRelPrime_iff_isCoprime.mp
  intro h hf hg
  have hn := ne_zero_of_dvd_ne_zero ((Polynomial.map_ne_zero_iff (IsFractionRing.injective K[X]
    (FractionRing K[X]))).mpr nf) hf
  let p := integerNormalization K[X]⁰ h
  obtain ⟨b,hb,e⟩ := integerNormalization_spec K[X]⁰ h
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at e
  have div : p.primPart.map i ∣ h := by
    have d := Polynomial.map_dvd i p.primPart_dvd
    change p.primPart.map i ∣ (integerNormalization K[X]⁰ h).map i at d
    rw [e] at d
    have u : IsUnit (C (i b)) := (isUnit_iff_ne_zero.mpr
      (show i b ≠ 0 from (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr
        (nonZeroDivisors.ne_zero hb))).map C
    exact (u.dvd_mul_left).mp d
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R := K[X]) hn
  exact cop (p.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (div.trans hf))
    (p.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (div.trans hg))

def bounded (f : K[X][X]) (m : ℕ) :=
  ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ m

/-- ring.roots.curves.proof, step 3. Each permutation uses every row once. -/
theorem degreeBound (f g : K[X][X]) (hf : bounded f m) (hg : bounded g n) :
    (f.resultant g m n).natDegree ≤ m*n := by
  let M := sylvester f g m n
  let extra := fun j : Fin (m+n) => if j.val < m then n else 0
  have entry (i j : Fin (m+n)) (nz : M i j ≠ 0) :
      (M i j).natDegree + i.val ≤ j.val + extra j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [M, sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc,
        extra, Fin.val_castAdd] at nz ⊢
      split_ifs at nz ⊢ <;> first | contradiction | have := hg _ nz; omega
    | right j =>
      simp only [M, sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc,
        extra, Fin.val_natAdd] at nz ⊢
      split_ifs at nz ⊢ <;> first | contradiction | have := hf _ nz; omega
  have total : ∑ j, extra j = m*n := by
    rw [Fin.sum_univ_add]
    simp [extra]
  change M.det.natDegree ≤ _
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  by_cases zero : ∃ j, M (σ j) j = 0
  · obtain ⟨j,hj⟩ := zero
    rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ j) hj, natDegree_zero]
    omega
  push Not at zero
  apply (natDegree_prod_le _ _).trans
  have h := sum_le_sum (s := univ) fun j _ => entry (σ j) j (zero j)
  rw [sum_add_distrib, sum_add_distrib, total, Equiv.sum_comp σ (fun j => j.val)] at h
  omega

private lemma specialized (f : K[X][X]) (hf : f.natDegree = m)
    (lf : ∀ x, f.leadingCoeff.eval x ≠ 0) (hm : 0 < m) (x : K) :
    (f.map (evalRingHom x)).natDegree = m ∧ f.map (evalRingHom x) ≠ 0 := by
  have d := (natDegree_map_of_leadingCoeff_ne_zero (evalRingHom x)
    (p := f) (lf x)).trans hf
  exact ⟨d,fun h => by rw [h,natDegree_zero] at d; omega⟩

/-- ring.roots.curves.proof, step 4 in separating coordinates. -/
theorem count (f g : K[X][X]) (hf : f.natDegree = m) (hg : g.natDegree = n)
    (hm : 0 < m) (hn : 0 < n) (bf : bounded f m) (bg : bounded g n)
    (lf : ∀ x, f.leadingCoeff.eval x ≠ 0) (lg : ∀ x, g.leadingCoeff.eval x ≠ 0)
    (cop : IsRelPrime f g) (s : Finset (K × K)) (sep : Set.InjOn Prod.fst (s : Set (K × K)))
    (zeros : ∀ p ∈ s, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) :
    s.card ≤ m*n := by
  classical
  have nf : f ≠ 0 := fun h => by rw [h,natDegree_zero] at hf; omega
  have ne := resultant_ne_zero _ _ (gauss f g nf cop)
  rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    natDegree_map_eq_of_injective (IsFractionRing.injective _ _), hf, hg,
    resultant_map_map] at ne
  have nz : f.resultant g m n ≠ 0 := fun h => ne (by rw [h,map_zero])
  have sub : s.image Prod.fst ⊆ (f.resultant g m n).roots.toFinset := by
    intro x hx
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,mem_roots nz,IsRoot.def]
    change evalRingHom p _ = 0
    obtain ⟨df,fnz⟩ := specialized f hf lf hm p
    obtain ⟨dg,_⟩ := specialized g hg lg hn p
    rw [← resultant_map_map, ← df, ← dg, resultant_eq_zero_iff]
    refine ⟨Or.inl fnz, fun c => ?_⟩
    have h := zeros (p,q) hp
    apply (not_isUnit_of_natDegree_pos (X - C q) (by simp))
    exact c.isUnit_of_dvd' (dvd_iff_isRoot.mpr (by rw [IsRoot.def,map_evalRingHom_eval]; exact h.1))
      (dvd_iff_isRoot.mpr (by rw [IsRoot.def,map_evalRingHom_eval]; exact h.2))
  rw [← card_image_of_injOn sep]
  exact (card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (degreeBound f g bf bg)))

private lemma clearDenominators (f g : K[X][X]) (nf : f ≠ 0) (cop : IsRelPrime f g) :
    ∃ r : K[X], r ≠ 0 ∧ ∃ u v : K[X][X], u*f+v*g = C r := by
  let i := algebraMap K[X] (FractionRing K[X])
  obtain ⟨u,v,e⟩ := gauss f g nf cop
  obtain ⟨a,ha,ua⟩ := integerNormalization_spec K[X]⁰ u
  obtain ⟨b,hb,vb⟩ := integerNormalization_spec K[X]⁰ v
  refine ⟨a*b, mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb),
    C b * integerNormalization K[X]⁰ u, C a * integerNormalization K[X]⁰ v, ?_⟩
  apply Polynomial.map_injective i (IsFractionRing.injective _ _)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ua vb
  simp only [i, Polynomial.map_add, Polynomial.map_mul, map_C, ua, vb, map_mul]
  linear_combination C (i a) * C (i b) * e

private lemma transport (e : K[X][X] ≃ₐ[K] K[X][X]) {f g : K[X][X]}
    (cop : IsRelPrime f g) : IsRelPrime (e f) (e g) := by
  intro h hf hg
  have a := map_dvd e.symm hf
  have b := map_dvd e.symm hg
  rw [AlgEquiv.symm_apply_apply] at a b
  simpa using (cop a b).map e

private lemma coords (f g : K[X][X]) (nf : f ≠ 0) (cop : IsRelPrime f g) :
    ∃ r : K[X], r ≠ 0 ∧ ∀ x y, f.evalEval x y = 0 → g.evalEval x y = 0 → r.eval x = 0 := by
  obtain ⟨r,nr,u,v,e⟩ := clearDenominators f g nf cop
  refine ⟨r,nr,fun x y hx hy => ?_⟩
  have h := congrArg (evalEval x y) e
  have t : evalEval x y (C r) = 0 := by simpa [hx, hy] using h.symm
  simpa [evalEval] using t

/-- ring.roots.curves.proof, step 1 by clearing two Bézout identities. -/
theorem finiteZeros (f g : K[X][X]) (nf : f ≠ 0) (cop : IsRelPrime f g) :
    {p : K × K | f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0}.Finite := by
  classical
  obtain ⟨r,nr,hr⟩ := coords f g nf cop
  obtain ⟨s,ns,hs⟩ := coords _ _ ((map_ne_zero_iff Bivariate.swap
    Bivariate.swap.injective).mpr nf) (transport Bivariate.swap cop)
  apply (r.roots.toFinset.finite_toSet.prod s.roots.toFinset.finite_toSet).subset
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have sw (p : K[X][X]) : (Bivariate.swap p).evalEval y x = p.evalEval x y := by
    rw [← coe_aevalAeval_eq_evalEval, ← coe_aevalAeval_eq_evalEval]; exact Bivariate.aevalAeval_swap y x p
  simp only [Set.mem_prod, mem_coe, Multiset.mem_toFinset, mem_roots nr, mem_roots ns,
    IsRoot.def]
  exact ⟨hr x y hx hy, hs y x ((sw f).trans hx) ((sw g).trans hy)⟩

-- Total degree m means bounded support with a nonzero term on the outer diagonal.
def exactDegree (f : K[X][X]) (m : ℕ) :=
  bounded f m ∧ ∃ j ≤ m, (f.coeff j).coeff (m-j) ≠ 0

def top (f : K[X][X]) (m : ℕ) :=
  ∑ j ∈ range (m+1), C ((f.coeff j).coeff (m-j)) * X^(m-j)

private lemma topNZ (f : K[X][X]) (d : exactDegree f m) : top f m ≠ 0 := by
  obtain ⟨j,hj,h⟩ := d.2
  intro e
  apply h
  have t := congrArg (fun p : K[X] => p.coeff (m-j)) e
  simp only [top, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at t
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))] at t
  · simpa using t
  intro k hk ne
  have := mem_range.mp hk
  simp [show m-j ≠ m-k by omega]

private def line (c : K) : K[X][X] := C X + C (C c) * X
private def shear (c : K) := aevalAeval (R := K) (line c) X

private lemma undo (c : K) (p : K[X][X]) : shear (-c) (shear c p) = p := by
  have h : (shear (-c)).comp (shear c) = AlgHom.id K K[X][X] := by
    ext : 2 <;> simp [shear,line,Polynomial.algebraMap_apply]; ring
  exact DFunLike.congr_fun h p

private def changeVars (c : K) : K[X][X] ≃ₐ[K] K[X][X] :=
  AlgEquiv.ofAlgHom (shear c) (shear (-c))
    (by apply DFunLike.ext; intro p; simpa using undo (-c) p)
    (by apply DFunLike.ext; intro p; exact undo c p)

private lemma point (c x y : K) (p : K[X][X]) :
    (shear c p).evalEval (x-c*y) y = p.evalEval x y := by
  have e : (aevalAeval (x-c*y) y).comp (shear c) = aevalAeval (R := K) x y := by
    ext <;> simp [shear,line]
  rw [← coe_aevalAeval_eq_evalEval, ← coe_aevalAeval_eq_evalEval]
  exact DFunLike.congr_fun e p

private lemma linePower (c : K) (r k : ℕ) :
    ((line c)^r).coeff r = C (c^r) ∧
    (r < k → ((line c)^r).coeff k = 0) ∧
    (((line c)^r).coeff k).natDegree ≤ r-k := by
  induction r generalizing k with
  | zero =>
    simp [coeff_one]
    split <;> simp <;> omega
  | succ r ih =>
    have step (i : ℕ) : ((line c)^(r+1)).coeff (i+1) =
        ((line c)^r).coeff (i+1) * X + ((line c)^r).coeff i * C c := by
      rw [pow_succ, show line c = C X + C (C c) * X from rfl, mul_add, ← mul_assoc,
        coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_C]
    constructor
    · rw [step, (ih (r+1)).2.1 (by omega), (ih r).1, zero_mul, zero_add,
        pow_succ, map_mul]
    cases k with
    | zero =>
      refine ⟨by omega, ?_⟩
      rw [pow_succ, coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
      have h : (line c).coeff 0 = X := by simp [line]
      rw [h, Nat.sub_zero]
      exact natDegree_mul_le.trans (by rw [natDegree_X]; have := (ih 0).2.2; omega)
    | succ k =>
      rw [step]
      constructor
      · intro h
        rw [(ih (k+1)).2.1 (by omega), (ih k).2.1 (by omega)]
        simp
      apply (natDegree_add_le _ _).trans
      apply max_le
      · by_cases h : r < k+1
        · simp [(ih (k+1)).2.1 h]
        exact natDegree_mul_le.trans (by rw [natDegree_X]; have := (ih (k+1)).2.2; omega)
      exact natDegree_mul_le.trans (by rw [natDegree_C]; have := (ih k).2.2; omega)

private lemma lineEval (c : K) (p : K[X]) (d : p.natDegree ≤ m) :
    let q := aeval (line c) p
    q.coeff m = C (p.coeff m * c^m) ∧ bounded q m := by
  dsimp only
  have e : aeval (line c) p =
      ∑ r ∈ range (m+1), C (C (p.coeff r)) * line c ^ r := by
    calc
      _ = aeval (line c) (∑ r ∈ range (m+1), C (p.coeff r) * X^r) :=
        congrArg _ (p.as_sum_range_C_mul_X_pow' (by omega))
      _ = _ := by simp [Polynomial.algebraMap_apply]
  rw [e]
  constructor
  · rw [finsetSum_coeff, sum_eq_single_of_mem m (mem_range.mpr (by omega)),
        coeff_C_mul, (linePower c m m).1, map_mul]
    intro r hr ne
    have := mem_range.mp hr
    rw [coeff_C_mul, (linePower c r m).2.1 (by omega), mul_zero]
  intro k nz
  rw [finsetSum_coeff] at nz ⊢
  have km : k ≤ m := by
    by_contra! h
    apply nz
    apply sum_eq_zero
    intro r hr
    have := mem_range.mp hr
    rw [coeff_C_mul, (linePower c r k).2.1 (by omega), mul_zero]
  apply (show ∀ x : ℕ, x ≤ m-k → x+k ≤ m by intro x; omega)
  apply natDegree_sum_le_of_forall_le
  intro r hr
  rw [coeff_C_mul]
  exact natDegree_mul_le.trans (by
    rw [natDegree_C]; have := (linePower c r k).2.2; have := mem_range.mp hr; omega)

private lemma outer (f : K[X][X]) (b : bounded f m) : f.natDegree ≤ m := by
  by_cases z : f = 0
  · simp [z]
  have := b f.natDegree (leadingCoeff_ne_zero.mpr z)
  omega

set_option maxHeartbeats 600000 in
private lemma shearData (f : K[X][X]) (b : bounded f m) (c : K)
    (nz : (top f m).eval c ≠ 0) :
    (shear c f).natDegree = m ∧ bounded (shear c f) m ∧
    ∀ x, (shear c f).leadingCoeff.eval x ≠ 0 := by
  let q := fun j => aeval (line c) (f.coeff j)
  have aux (j : ℕ) : (q j).coeff (m-j) = C ((f.coeff j).coeff (m-j) * c^(m-j)) ∧
      bounded (q j) (m-j) := by
    apply lineEval
    by_cases h : f.coeff j = 0
    · simp [h]
    have := b j h
    omega
  have e : shear c f = ∑ j ∈ range (m+1), q j * X^j := by
    calc
      _ = shear c (∑ j ∈ range (m+1), C (f.coeff j) * X^j) :=
        congrArg _ (f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (outer f b)))
      _ = _ := by simp [shear,q]
  have lead : (shear c f).coeff m = C ((top f m).eval c) := by
    rw [e,finsetSum_coeff,top,eval_finsetSum,map_sum]
    apply sum_congr rfl
    intro j hj
    have le : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [coeff_mul_X_pow', ite_eq_left le, (aux j).1, eval_mul, eval_C, eval_pow, eval_X]
  have bound : bounded (shear c f) m := by
    intro k ne
    rw [e,finsetSum_coeff] at ne ⊢
    have term (j : ℕ) (hj : j ∈ range (m+1)) (h : (q j * X^j).coeff k ≠ 0) :
        ((q j * X^j).coeff k).natDegree + k ≤ m := by
      have := mem_range.mp hj
      rw [coeff_mul_X_pow'] at h ⊢
      split_ifs at h ⊢ with le
      · have d := (aux j).2 (k-j) h
        omega
      · exact False.elim (h rfl)
    obtain ⟨j,hj,h⟩ := exists_ne_zero_of_sum_ne_zero ne
    have := term j hj h
    apply (show ∀ x : ℕ, x ≤ m-k → x+k ≤ m by intro x; omega)
    apply natDegree_sum_le_of_forall_le
    intro r hr
    by_cases z : (q r * X^r).coeff k = 0
    · simp [z]
    have := term r hr z
    omega
  have deg : (shear c f).natDegree = m := le_antisymm (outer _ bound)
    (le_natDegree_of_ne_zero (by rw [lead]; exact C_ne_zero.mpr nz))
  refine ⟨deg,bound,fun x => ?_⟩
  rw [leadingCoeff,deg,lead,eval_C]
  exact nz


private def move (c : K) (p : K × K) := (p.1-c*p.2,p.2)

private lemma good [Infinite K] (f g : K[X][X]) (df : exactDegree f m)
    (dg : exactDegree g n) (s : Finset (K × K)) :
    ∃ c : K, (top f m).eval c ≠ 0 ∧ (top g n).eval c ≠ 0 ∧
      Set.InjOn Prod.fst ((move c) '' (s : Set (K × K))) := by
  classical
  let slope := fun z : (K × K) × (K × K) => (z.1.1-z.2.1)/(z.1.2-z.2.2)
  let bad := ((s ×ˢ s).image slope) ∪ (top f m).roots.toFinset ∪ (top g n).roots.toFinset
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset bad
  simp only [bad,mem_union,Multiset.mem_toFinset,mem_roots (topNZ f df),
    mem_roots (topNZ g dg),IsRoot.def,not_or] at hc
  refine ⟨c,hc.1.2,hc.2,?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ e
  apply Prod.ext e
  change p.2 = q.2
  by_contra ne
  apply hc.1.1
  refine mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,?_⟩
  change p.1-c*p.2 = q.1-c*q.2 at e
  exact (div_eq_iff (sub_ne_zero.mpr ne)).mpr (by dsimp; linear_combination e)

private lemma infiniteBound [Infinite K] (f g : K[X][X])
    (df : exactDegree f m) (dg : exactDegree g n) (hm : 0 < m) (hn : 0 < n)
    (cop : IsRelPrime f g) (s : Finset (K × K))
    (zeros : ∀ p ∈ s, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) :
    s.card ≤ m*n := by
  classical
  obtain ⟨c,hf,hg,sep⟩ := good f g df dg s
  obtain ⟨a,b,d⟩ := shearData f df.1 c hf
  obtain ⟨u,v,w⟩ := shearData g dg.1 c hg
  have inj : Function.Injective (move c) := by
    rintro ⟨x,y⟩ ⟨r,t⟩ e
    simp [move] at e
    obtain ⟨h,rfl⟩ := e
    exact Prod.ext (sub_left_inj.mp h) rfl
  rw [← card_image_of_injective s inj]
  refine count _ _ a u hm hn b v d w (transport (changeVars c) cop) _ ?_ ?_
  · simpa only [coe_image] using sep
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  simpa only [move,point] using
    (show (shear c f).evalEval (q.1-c*q.2) q.2 = 0 ∧
      (shear c g).evalEval (q.1-c*q.2) q.2 = 0 by rw [point,point]; exact zeros q hq)


variable {L : Type*} [Field L]

-- Gauss descent: clear denominators of the common divisor and both cofactors.
private lemma localCop {A B : Type*} [CommRing A] [IsDomain A] [DecompositionMonoid A]
    [CommRing B] (M : Submonoid A) [Algebra A B] [IsLocalization M B]
    (inj : Function.Injective (algebraMap A B)) {f g : A} (cop : IsRelPrime f g) :
    IsRelPrime (algebraMap A B f) (algebraMap A B g) := by
  let i := algebraMap A B
  intro h hf hg
  obtain ⟨⟨p,d⟩,hp⟩ := IsLocalization.surj M h
  change h * i d = i p at hp
  have clear (a : A) (ha : h ∣ i a) : ∃ t : M, p ∣ a * t.val := by
    obtain ⟨u,hu⟩ := ha
    obtain ⟨⟨b,e⟩,he⟩ := IsLocalization.surj M u
    change u * i e = i b at he
    refine ⟨d*e,b,inj ?_⟩
    change i (a * (d.val*e.val)) = i (p*b)
    rw [map_mul,map_mul,map_mul,hu,← hp,← he]
    ring
  obtain ⟨r,hr⟩ := clear f hf
  obtain ⟨s,hs⟩ := clear g hg
  obtain ⟨u,v,uf,vr,e⟩ := exists_dvd_and_dvd_of_dvd_mul hr
  have us : u ∣ s.val := (cop.of_dvd_left uf).dvd_of_dvd_mul_left
    ((dvd_of_mul_right_eq v e.symm).trans hs)
  have pu : IsUnit (i p) := isUnit_of_dvd_unit (map_dvd i
    (show p ∣ s.val*r.val by rw [e]; exact mul_dvd_mul us vr))
    (IsLocalization.map_units B (s*r))
  exact isUnit_of_dvd_unit ⟨_,hp.symm⟩ pu

private lemma adjoin {A : Type*} [CommRing A] [IsDomain A] {f g : A}
    (nf : f ≠ 0) (cop : IsRelPrime f g) : IsRelPrime (C f) (C g) := by
  intro h hf hg
  have d := natDegree_le_of_dvd hf (C_ne_zero.mpr nf)
  rw [natDegree_C] at d
  have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero d)
  rw [e] at hf hg ⊢
  exact (cop (by simpa using (C_dvd_iff_dvd_coeff _ _).mp hf 0)
    (by simpa using (C_dvd_iff_dvd_coeff _ _).mp hg 0)).map C

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
private lemma localTwo {A B : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing B] (M : Submonoid A) [Algebra A B] [IsLocalization M B]
    (inj : Function.Injective (algebraMap A B)) {f g : A[X][X]} (cop : IsRelPrime f g) :
    IsRelPrime (f.map (mapRingHom (algebraMap A B))) (g.map (mapRingHom (algebraMap A B))) := by
  have inj2 : Function.Injective (algebraMap A[X][X] B[X][X]) := by
    rw [Polynomial.algebraMap_def,Polynomial.algebraMap_def,coe_mapRingHom]
    exact Polynomial.map_injective _ (Polynomial.map_injective _ inj)
  exact localCop ((M.map C).map C) inj2 cop

set_option maxHeartbeats 800000 in
private lemma extendCop (f g : K[X][X]) (nf : f ≠ 0) (cop : IsRelPrime f g) :
    let i := algebraMap K (RatFunc K)
    IsRelPrime (f.map (mapRingHom i)) (g.map (mapRingHom i)) := by
  let j := algebraMap K[X] (RatFunc K)
  have inj := IsFractionRing.injective K[X] (RatFunc K)
  have h : IsRelPrime (f.map C) (g.map C) := by
    rw [← Bivariate.swap_C,← Bivariate.swap_C]
    intro p hp hq
    have a := map_dvd Bivariate.swap hp
    have b := map_dvd Bivariate.swap hq
    rw [Bivariate.swap_swap_apply] at a b
    simpa using (adjoin nf cop a b).map Bivariate.swap
  let e := mapAlgEquiv (Bivariate.swap (R := K))
  have trans : IsRelPrime (e (f.map C)) (e (g.map C)) := by
    intro p hp hq
    have a := map_dvd e.symm hp
    have b := map_dvd e.symm hq
    rw [AlgEquiv.symm_apply_apply] at a b
    simpa using (h a b).map e
  have eq (p : K[X][X]) : e (p.map C) = p.map (mapRingHom C) := by
    change (p.map C).map Bivariate.swap.toRingEquiv.toRingHom = _
    rw [Polynomial.map_map]
    apply congrArg (fun φ => p.map φ)
    exact RingHom.ext fun x => Bivariate.swap_C x
  rw [eq,eq] at trans
  have h' := localTwo K[X]⁰ inj trans
  let i := algebraMap K (RatFunc K)
  have base (p : K[X][X]) : (p.map (mapRingHom C)).map (mapRingHom j) =
      p.map (mapRingHom i) := by
    rw [Polynomial.map_map]
    apply congrArg (fun φ => p.map φ)
    ext x <;> simp [j,i]
  rw [base,base] at h'
  exact h'

private lemma extendDeg (i : K →+* L) (f : K[X][X]) (d : exactDegree f m) :
    exactDegree (f.map (mapRingHom i)) m := by
  constructor
  · intro j h
    rw [coeff_map,coe_mapRingHom] at h ⊢
    rw [natDegree_map_eq_of_injective i.injective]
    exact d.1 j ((Polynomial.map_ne_zero_iff i.injective).mp h)
  obtain ⟨j,hj,h⟩ := d.2
  refine ⟨j,hj,?_⟩
  rw [coeff_map,coe_mapRingHom,coeff_map]
  exact (map_ne_zero_iff i i.injective).mpr h

/-- ring.roots.curves.proof, all fields, counting distinct affine points. -/
theorem curves (f g : K[X][X]) (df : exactDegree f m) (dg : exactDegree g n)
    (hm : 0 < m) (hn : 0 < n) (cop : IsRelPrime f g) :
    let Z := {p : K × K | f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0}
    Z.Finite ∧ Z.ncard ≤ m*n := by
  classical
  intro Z
  have nf : f ≠ 0 := by
    obtain ⟨j,_,hj⟩ := df.2
    intro h
    simp [h] at hj
  have fin : Z.Finite := finiteZeros f g nf cop
  refine ⟨fin,?_⟩
  let i := algebraMap K (RatFunc K)
  let : Infinite (RatFunc K) := Infinite.of_injective _ (IsFractionRing.injective K[X] (RatFunc K))
  rw [Set.ncard_eq_toFinset_card Z fin, ← card_image_of_injective fin.toFinset
    (i.injective.prodMap i.injective)]
  apply infiniteBound _ _ (extendDeg i f df) (extendDeg i g dg) hm hn (extendCop f g nf cop)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨a,b⟩ := fin.mem_toFinset.mp hq
  simp only [Prod.map_fst, Prod.map_snd, map_mapRingHom_evalEval, a, b, map_zero, and_self]

end
end Arche.Lessons.PolynomialRoots.Curves
