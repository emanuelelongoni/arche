import Mathlib

open Module Submodule Set
namespace Arche.Lessons.ModulesPid.Smith
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

open Submodule.IsPrincipal
variable {X : Type*} [AddCommGroup X] [Module R X]

private theorem pivot {n : ℕ} (b : Basis (Fin n) R M) (N : Submodule R M) (hn : N ≠ ⊥) :
    ∃ (f : M →ₗ[R] R) (a : R) (y : M), a ≠ 0 ∧ f y = 1 ∧ a • y ∈ N ∧
      (∀ z ∈ N, a ∣ f z) ∧ (∀ g : M →ₗ[R] R, g y = 1 → ∀ z ∈ N, a ∣ g z) := by
  -- Step 1. Maximise the image ideal by ACC.
  obtain ⟨I, ⟨f,rfl⟩, hm⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) (Set.range fun g : M →ₗ[R] R => N.map g)
    ⟨_, ⟨0,rfl⟩⟩
  have maximal (g : M →ₗ[R] R) : ¬ N.map f < N.map g := hm _ ⟨g,rfl⟩
  let a := generator (N.map f)
  have ha : a ≠ 0 := fun h => hn (eq_bot_of_generator_maximal_map_eq_zero b maximal h)
  obtain ⟨x,hx,hfx⟩ := (show a ∈ N.map f from generator_mem _)
  have force (g : M →ₗ[R] R) (h : a ∈ N.map g) : N.map g = N.map f := by
    have le : N.map f ≤ N.map g := by
      nth_rw 1 [← span_singleton_generator (N.map f)]
      exact (span_singleton_le_iff_mem _ _).mpr h
    exact (le.eq_of_not_lt (maximal g)).symm
  -- Step 2. A Bezout combination detecting the two-generated ideal.
  have dvd (g : M →ₗ[R] R) : a ∣ g x := by
    let J := span R {a, g x}
    obtain ⟨u,z,hz,he⟩ := mem_span_insert.mp (generator_mem (span R {a,g x}))
    obtain ⟨v,rfl⟩ := mem_span_singleton.mp hz
    let l := u • f + v • g
    have d : generator J ∈ N.map l := by
      refine ⟨x,hx,?_⟩
      change u • f x + v • g x = _
      rw [hfx]
      exact he.symm
    have sub : J ≤ N.map l := by
      rw [← span_singleton_generator J]
      exact (span_singleton_le_iff_mem _ _).mpr d
    rw [force l (sub (subset_span (by simp : a ∈ ({a,g x} : Set R))))] at sub
    exact (mem_iff_generator_dvd (N.map f)).mp (sub (subset_span (by simp)))
  choose c hc using fun i => dvd (b.coord i)
  let y := ∑ i, c i • b i
  have hy : a • y = x := by
    unfold y
    rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [← mul_smul, ← hc]; rfl).trans (b.sum_repr x)
  have fy : f y = 1 := by
    apply mul_left_cancel₀ ha
    change a • f y = _
    rw [← map_smul, hy, hfx, mul_one]
  refine ⟨f,a,y,ha,fy,hy.symm ▸ hx,fun z hz =>
    (mem_iff_generator_dvd (N.map f)).mp ⟨z,hz,rfl⟩,?_⟩
  intro g hg z hz
  have eq := force g ⟨a • y, by rwa [hy], by simp [hg]⟩
  apply (mem_iff_generator_dvd (N.map f)).mp
  rw [← eq]
  exact ⟨z,hz,rfl⟩

omit [IsPrincipalIdealRing R] in
private theorem extendBasis {n : ℕ} (f : M →ₗ[R] R) (y : M) (hy : f y ≠ 0)
    (div : ∀ z, f y ∣ f z) (b : Basis (Fin n) R (LinearMap.ker f)) :
    ∃ B : Basis (Fin (n+1)) R M, B 0 = y ∧ ∀ i, B i.succ = (b i).val := by
  have li (c : R) (x : M) (hx : x ∈ LinearMap.ker f) (h : c • y + x = 0) : c = 0 := by
    simpa [LinearMap.mem_ker.mp hx,hy] using congrArg f h
  have sp (x : M) : ∃ c : R, x + c • y ∈ LinearMap.ker f := by
    obtain ⟨r,hr⟩ := div x
    exact ⟨-r, by simp [hr,mul_comm]⟩
  exact ⟨Basis.mkFinCons y b li sp, by simp, by simp⟩

/-- mod.pid.smith.proof-by-functionals, part (b), written for an injection. -/
theorem adapted {n : ℕ} (b : Basis (Fin n) R M) (L : X →ₗ[R] M) (inj : Function.Injective L) :
    ∃ (r : ℕ) (h : r ≤ n) (B : Basis (Fin n) R M) (C : Basis (Fin r) R X)
      (d : Fin r → R), (∀ i, d i ≠ 0) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
        ∀ i, L (C i) = d i • B (Fin.castLE h i) := by
  induction n using Nat.strong_induction_on generalizing M X with
  | ind n ih =>
    by_cases zero : LinearMap.range L = ⊥
    · have hL := LinearMap.range_eq_bot.mp zero
      let : Subsingleton X := ⟨fun x y => inj (by simp [hL])⟩
      exact ⟨0,Nat.zero_le _,b,Basis.empty _,Fin.elim0,by simp,by simp,by simp⟩
    obtain ⟨f,a,y,ha,fy,⟨x,hx⟩,div,force⟩ := pivot b _ zero
    -- Step 3. Split both modules along y and its scaled preimage.
    let p := f.comp L
    have px : p x = a := by simp [p,hx,fy]
    have extY := fun {k} (D : Basis (Fin k) R (LinearMap.ker f)) =>
      extendBasis f y (by simp [fy]) (by simp [fy]) D
    have extX := fun {k} (D : Basis (Fin k) R (LinearMap.ker p)) =>
      extendBasis p x (by rwa [px]) (fun z => by rw [px]; exact div _ ⟨z,rfl⟩) D
    let T : LinearMap.ker p →ₗ[R] LinearMap.ker f :=
      (L.comp (LinearMap.ker p).subtype).codRestrict _ (fun z => z.property)
    have ti : Function.Injective T := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
    -- Step 4. Induct in the kernel.
    obtain ⟨k,⟨D⟩⟩ := Submodule.nonempty_basis_of_pid b (LinearMap.ker f)
    obtain ⟨E,_,_⟩ := extY D
    have nk : n = k + 1 := by
      simpa using (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis E)
    obtain ⟨r,h,B,C,d,ne,chain,diag⟩ := ih k (by omega) D T ti
    subst n
    obtain ⟨U,u0,us⟩ := extY B
    obtain ⟨V,v0,vs⟩ := extX C
    have first (i : Fin r) : a ∣ d i := by
      let g := U.coord 0 + U.coord (Fin.castLE h i).succ
      have gy : g y = 1 := by simp [g, ← u0, Basis.coord_apply]
      have hd : L (C i).val = d i • U (Fin.castLE h i).succ := by
        rw [us]
        exact congrArg Subtype.val (diag i)
      have dg := force g gy _ ⟨(C i).val,rfl⟩
      rw [hd, map_smul] at dg
      simpa [g, Basis.coord_apply] using dg
    refine ⟨r+1,Nat.succ_le_succ h,U,V,Fin.cons a d,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => simpa using ne i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [first]
      exact chain _ _
    · intro i
      cases i using Fin.cases with
      | zero => simpa [v0,u0] using hx
      | succ i =>
        rw [vs, Fin.cons_succ]
        change L _ = d i • U (Fin.castLE h i).succ
        rw [us]
        exact congrArg Subtype.val (diag i)

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem liftRange (L : X →ₗ[R] M) {r k : ℕ} (C : Basis (Fin r) R (LinearMap.range L))
    (D : Basis (Fin k) R (LinearMap.ker L)) :
    ∃ V : Basis (Fin (r+k)) R X, (∀ i, L (V (Fin.castAdd k i)) = (C i).val) ∧
      ∀ i, L (V (Fin.natAdd r i)) = 0 := by
  let : Free R (LinearMap.range L) := Free.of_basis C
  obtain ⟨s,hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have sec (z) : L (s z) = z.val := congrArg Subtype.val (LinearMap.congr_fun hs z)
  let t := s.coprod (LinearMap.ker L).subtype
  have ht (z : LinearMap.range L × LinearMap.ker L) : L (t z) = z.1.val := by
    simp [t,sec,LinearMap.mem_ker.mp z.2.property]
  have inj : Function.Injective t := by
    apply (injective_iff_map_eq_zero t).mpr
    rintro ⟨x,y⟩ e
    have hx : x = 0 := Subtype.ext (by rw [← show L (t (x,y)) = x.val from ht _,e,map_zero];rfl)
    subst x
    simpa [t] using e
  have sur : Function.Surjective t := by
    intro x
    have h : x - s (L.rangeRestrict x) ∈ LinearMap.ker L := by simp [sec]
    exact ⟨(L.rangeRestrict x, ⟨_,h⟩), add_sub_cancel _ _⟩
  let E := LinearEquiv.ofBijective t ⟨inj,sur⟩
  refine ⟨((C.prod D).map E).reindex finSumFinEquiv,?_,?_⟩
  · intro i
    change L (((C.prod D).map E |>.reindex finSumFinEquiv) (finSumFinEquiv (.inl i))) = _
    simp
    exact ht (C i,0)
  · intro i
    change L (((C.prod D).map E |>.reindex finSumFinEquiv) (finSumFinEquiv (.inr i))) = _
    simp
    exact ht (0,D i)

abbrev Mat (R : Type*) (m n : ℕ) := Matrix (Fin m) (Fin n) R

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem unitChange {n} (b c : Basis (Fin n) R M) : IsUnit (b.toMatrix c) :=
  ⟨⟨_,_,b.toMatrix_mul_toMatrix_flip c,c.toMatrix_mul_toMatrix_flip b⟩,rfl⟩

private theorem matrixStep {m n} (b : Basis (Fin n) R X) (c : Basis (Fin m) R M)
    (A : Mat R m n) :
    ∃ (P : Mat R m m) (Q : Mat R n n) (d : Fin n → R), IsUnit P ∧ IsUnit Q ∧
      (∀ i j, i ≤ j → d i ∣ d j) ∧
      ∀ i j, (P * A * Q) i j = if i.val = j.val then d j else 0 := by
  let L := Matrix.toLin b c A
  obtain ⟨r,h,B,C,d,_,chain,diag⟩ := adapted c (LinearMap.range L).subtype
    (LinearMap.range L).subtype_injective
  obtain ⟨k,⟨D⟩⟩ := Submodule.nonempty_basis_of_pid b (LinearMap.ker L)
  obtain ⟨V,head,tail⟩ := liftRange L C D
  have nk : n = r+k := by
    simpa using (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis V)
  subst n
  let e (i : Fin (r+k)) := if hi : i.val < r then d ⟨i.val,hi⟩ else 0
  refine ⟨B.toMatrix c,b.toMatrix V,e,unitChange _ _,unitChange _ _,?_,?_⟩
  · intro i j ij
    by_cases hj : j.val < r
    · have hi : i.val < r := Nat.lt_of_le_of_lt ij hj
      simp only [e,hi,hj, dite_true]
      exact chain ⟨_,hi⟩ ⟨_,hj⟩ ij
    simp [e,hj]
  · have eq := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix V b B c L
    rw [show LinearMap.toMatrix b c L = A from LinearMap.toMatrix_toLin b c A] at eq
    rw [eq]
    intro i j
    rw [LinearMap.toMatrix_apply]
    cases j using Fin.addCases with
    | left j =>
      rw [head, show (C j).val = _ from diag j]
      simp [e, Finsupp.single_apply, Fin.ext_iff, eq_comm]
    | right j => simp [tail,e]

/-- mod.pid.smith.proof-by-functionals, step 5. Matrix form including the zero columns. -/
theorem byFunctionals {m n} (A : Mat R m n) :
    ∃ (P : Mat R m m) (Q : Mat R n n) (d : Fin n → R), IsUnit P ∧ IsUnit Q ∧
      (∀ i j, i ≤ j → d i ∣ d j) ∧
      ∀ i j, (P * A * Q) i j = if i.val = j.val then d j else 0 :=
  matrixStep (Pi.basisFun R _) (Pi.basisFun R _) A

open Matrix UniqueFactorizationMonoid
variable {m n : ℕ}

section Elementary
omit [IsDomain R] [IsPrincipalIdealRing R]

private theorem invert {P Q : Mat R m m} (h : P * Q = 1) : IsUnit P := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have e := congrArg Matrix.det h
  rw [det_mul,det_one] at e
  exact isUnit_of_mul_isUnit_left (show IsUnit (P.det * Q.det) by rw [e]; exact isUnit_one)

private def pair (i j : Fin m) (u v s t : R) : Mat R m m :=
  Matrix.of fun k => if k = i then u • (1 : Mat R m m) i + v • (1 : Mat R m m) j
    else if k = j then s • (1 : Mat R m m) i + t • (1 : Mat R m m) j else (1 : Mat R m m) k

private lemma pair_mul (i j : Fin m) (u v s t : R) (A : Mat R m n) (k l) :
    (pair i j u v s t * A) k l =
      if k = i then u * A i l + v * A j l else
      if k = j then s * A i l + t * A j l else A k l := by
  rw [Matrix.mul_apply]
  split_ifs <;> simp_all [pair,Matrix.one_apply, add_mul, Finset.sum_add_distrib]

private lemma pair_unit {i j : Fin m} (h : i ≠ j) {u v s t : R} (e : u*t-v*s = 1) :
    IsUnit (pair i j u v s t) := by
  apply invert (Q := pair i j t (-v) (-s) u)
  ext k l
  rw [pair_mul]
  by_cases a : k = i
  · subst k
    simp [pair,h.symm]
    linear_combination (1 : Mat R m m) i l * e
  by_cases b : k = j
  · subst k
    simp [pair,h.symm]
    linear_combination (1 : Mat R m m) j l * e
  simp [pair,a,b]

private def clearOp (c : Fin m → R) (i : Fin m) : Mat R m m :=
  Matrix.of fun j => (1 : Mat R m m) j - c j • (1 : Mat R m m) i

private lemma clear_mul (c : Fin m → R) (i : Fin m) (A : Mat R m n) (k l) :
    (clearOp c i * A) k l = A k l - c k * A i l := by
  simp [Matrix.mul_apply,clearOp,Matrix.one_apply,sub_mul,Finset.sum_sub_distrib]

private lemma clear_unit (c : Fin m → R) (i : Fin m) (h : c i = 0) : IsUnit (clearOp c i) := by
  apply invert (Q := clearOp (-c) i)
  ext k l
  rw [clear_mul]
  simp [clearOp,h]
end Elementary

section Reduction
variable [NormalizationMonoid R]
private noncomputable def cost (x : R) := (normalizedFactors x).card

private def Best (A : Mat R (m+1) (n+1)) :=
  A 0 0 ≠ 0 ∧ ∀ (P : Mat R (m+1) (m+1)) (Q : Mat R (n+1) (n+1)), IsUnit P → IsUnit Q →
    (P * A * Q) 0 0 ≠ 0 → cost (A 0 0) ≤ cost ((P * A * Q) 0 0)

private lemma column {A : Mat R (m+1) (n+1)} (best : Best A) (i) : A 0 0 ∣ A i 0 := by
  by_cases h : 0 = i
  · rw [← h]
  let a := A 0 0
  let b := A i 0
  let J := span R {a,b}
  let d := generator J
  have da : d ∣ a := (mem_iff_generator_dvd J).mp (subset_span (by simp))
  have db : d ∣ b := (mem_iff_generator_dvd J).mp (subset_span (by simp))
  have nd : d ≠ 0 := ne_zero_of_dvd_ne_zero best.1 da
  obtain ⟨s,hs⟩ := da
  obtain ⟨t,ht⟩ := db
  obtain ⟨u,z,hz,he⟩ := mem_span_insert.mp (generator_mem (span R {a,b}))
  obtain ⟨v,rfl⟩ := mem_span_singleton.mp hz
  change d = u*a + v*b at he
  have det1 : u*s - v*(-t) = 1 := by
    apply mul_left_cancel₀ nd
    linear_combination -he - u*hs - v*ht
  have ne : (pair 0 i u v (-t) s * A * (1 : Mat R (n+1) (n+1))) 0 0 = d := by
    rw [Matrix.mul_one,pair_mul,ite_eq_left rfl]
    exact he.symm
  have min := best.2 _ _ (pair_unit h det1) isUnit_one (ne.trans_ne nd)
  rw [ne] at min
  suffices a ∣ d from dvd_trans this ⟨t,ht⟩
  rw [dvd_iff_normalizedFactors_le_normalizedFactors best.1 nd]
  have le := (dvd_iff_normalizedFactors_le_normalizedFactors nd best.1).mp (show d ∣ a from ⟨s,hs⟩)
  exact (le.eq_of_not_lt (fun lt => min.not_gt (Multiset.card_lt_card lt))).ge

omit [IsDomain R] [IsPrincipalIdealRing R] [NormalizationMonoid R] in
private lemma move (i : Fin (m+1)) (A : Mat R (m+1) n) :
    ∃ P : Mat R (m+1) (m+1), IsUnit P ∧ ∀ j, (P * A) 0 j = A i j := by
  by_cases h : 0 = i
  · exact ⟨1,isUnit_one,by simp [← h]⟩
  exact ⟨pair 0 i 0 1 (-1) 0,pair_unit h (by simp),by simp [pair_mul]⟩

private lemma minimum (A : Mat R (m+1) (n+1)) (h : A ≠ 0) :
    ∃ (P : Mat R (m+1) (m+1)) (Q : Mat R (n+1) (n+1)), IsUnit P ∧ IsUnit Q ∧ Best (P*A*Q) := by
  classical
  let S (l : ℕ) := ∃ (P : Mat R (m+1) (m+1)) (Q : Mat R (n+1) (n+1)),
    IsUnit P ∧ IsUnit Q ∧ (P*A*Q) 0 0 ≠ 0 ∧ cost ((P*A*Q) 0 0) = l
  have ex : ∃ l, S l := by
    obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra! e
      exact h (Matrix.ext fun i j => e i j)
    obtain ⟨P,hP,p⟩ := move i A
    obtain ⟨Q,hQ,q⟩ := move j (P*A)ᵀ
    refine ⟨_,P,Qᵀ,hP,(Matrix.isUnit_transpose _).mpr hQ,?_,rfl⟩
    have e := q 0
    rw [← Matrix.transpose_transpose Q, ← Matrix.transpose_mul] at e
    simpa using e.trans_ne ((p j).trans_ne hij)
  obtain ⟨P,Q,hP,hQ,ne,eq⟩ := Nat.find_spec ex
  refine ⟨P,Q,hP,hQ,ne,?_⟩
  intro U V hu hv hn
  rw [eq]
  apply Nat.find_min' ex
  exact ⟨U*P,Q*V,hu.mul hP,hQ.mul hv,by simpa [Matrix.mul_assoc] using hn,
    by simp [Matrix.mul_assoc]⟩

private lemma flip {A : Mat R (m+1) (n+1)} (h : Best A) : Best Aᵀ := by
  refine ⟨h.1,?_⟩
  intro P Q hp hq hn
  have eq : (Qᵀ*A*Pᵀ) 0 0 = (P*Aᵀ*Q) 0 0 := by
    change _ = (P*Aᵀ*Q)ᵀ 0 0
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  exact (h.2 _ _ ((Matrix.isUnit_transpose _).mpr hq) ((Matrix.isUnit_transpose _).mpr hp)
    (eq.trans_ne hn)).trans (le_of_eq (congrArg cost eq))

private lemma preserve {A : Mat R (m+1) (n+1)} (h : Best A)
    {P : Mat R (m+1) (m+1)} (hp : IsUnit P) (e : (P*A) 0 0 = A 0 0) : Best (P*A) := by
  refine ⟨e.trans_ne h.1,?_⟩
  intro U V hu hv hn
  rw [e, ← Matrix.mul_assoc U P A] at *
  exact h.2 _ _ (hu.mul hp) hv hn

private lemma clean {A : Mat R (m+1) (n+1)} (h : Best A) :
    ∃ P : Mat R (m+1) (m+1), IsUnit P ∧ Best (P*A) ∧
      (∀ j, (P*A) 0 j = A 0 j) ∧ ∀ i : Fin m, (P*A) i.succ 0 = 0 := by
  choose c hc using column h
  let d (i : Fin (m+1)) := if i = 0 then 0 else c i
  have unit := clear_unit d 0 (by simp [d])
  have row (j) : (clearOp d 0 * A) 0 j = A 0 j := by simp [clear_mul,d]
  exact ⟨_,unit,preserve h unit (row 0),row,fun i => by
    rw [clear_mul,hc i.succ]; simp [d,mul_comm]⟩

private lemma block {A : Mat R (m+1) (n+1)} (h : Best A)
    (col : ∀ i : Fin m, A i.succ 0 = 0) (row : ∀ j : Fin n, A 0 j.succ = 0)
    (i : Fin m) (j : Fin n) : A 0 0 ∣ A i.succ j.succ := by
  let P := pair 0 i.succ (1:R) 1 0 1
  have unit : IsUnit P := pair_unit (Fin.succ_ne_zero i).symm (by simp)
  have e : (P*A) 0 0 = A 0 0 := by simp [P,pair_mul,col]
  have dvd := column (flip (preserve h unit e)) j.succ
  simpa [P,pair_mul,col,row] using dvd
end Reduction

section Blocks
omit [IsDomain R] [IsPrincipalIdealRing R]
private def join (a : R) (A : Mat R m n) : Mat R (m+1) (n+1) :=
  Matrix.of (Fin.cons (Fin.cons a 0) (fun i => Fin.cons 0 (A i)))

private lemma join_mul {k} (a b : R) (A : Mat R m n) (B : Mat R n k) :
    join a A * join b B = join (a*b) (A*B) := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [join,Matrix.mul_apply]

private lemma join_unit {A : Mat R m m} (h : IsUnit A) : IsUnit (join 1 A) := by
  obtain ⟨U,rfl⟩ := h
  apply invert (Q := join 1 U⁻¹.val)
  rw [join_mul,Units.mul_inv,one_mul]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [join,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]
end Blocks

private def Reduced (A : Mat R m n) := ∃ d : Fin n → R, (∀ i j, i ≤ j → d i ∣ d j) ∧
  (∀ i j, A i j = if i.val = j.val then d j else 0) ∧ ∀ j, m ≤ j.val → d j = 0

private def CanReduce (A : Mat R m n) :=
  ∃ (P : Mat R m m) (Q : Mat R n n), IsUnit P ∧ IsUnit Q ∧ Reduced (P*A*Q)

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma back {A : Mat R m n} {P : Mat R m m} {Q : Mat R n n}
    (hp : IsUnit P) (hq : IsUnit Q) (h : CanReduce (P*A*Q)) : CanReduce A := by
  obtain ⟨U,V,hu,hv,e⟩ := h
  exact ⟨U*P,Q*V,hu.mul hp,hq.mul hv,by simpa [Matrix.mul_assoc] using e⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma recurse {A : Mat R m n} {a : R} (dvd : ∀ i j, a ∣ A i j)
    (h : CanReduce A) : CanReduce (join a A) := by
  obtain ⟨P,Q,hp,hq,d,chain,diag,tail⟩ := h
  have all (j) : a ∣ d j := by
    by_cases hj : j.val < m
    · let i : Fin m := ⟨_,hj⟩
      rw [← show (P*A*Q) i j = d j by simp [diag,i],Matrix.mul_apply]
      apply Finset.dvd_sum
      intro k _
      apply dvd_mul_of_dvd_left
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (dvd l k) _
    rw [tail j (le_of_not_gt hj)]
    exact dvd_zero _
  refine ⟨_,_,join_unit hp,join_unit hq,Fin.cons a d,?_,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [all]
    exact chain _ _
  · rw [join_mul,join_mul,one_mul,mul_one]
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [join,diag]
  · intro j
    cases j using Fin.cases <;> simp
    exact tail _

private lemma reduce (A : Mat R m n) : CanReduce A := by
  let : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  induction m generalizing n with
  | zero =>
    exact ⟨1,1,isUnit_one,isUnit_one,0,by simp,by simp,by simp⟩
  | succ m ih =>
    cases n with
    | zero => exact ⟨1,1,isUnit_one,isUnit_one,0,by simp,by simp,by simp⟩
    | succ n =>
      by_cases z : A = 0
      · exact ⟨1,1,isUnit_one,isUnit_one,0,by simp,by simp [z],by simp⟩
      obtain ⟨P,Q,hp,hq,h⟩ := minimum A z
      apply back hp hq
      obtain ⟨U,hu,h',_,col⟩ := clean h
      obtain ⟨V,hv,h'',keep,row⟩ := clean (flip h')
      apply back hu ((Matrix.isUnit_transpose _).mpr hv)
      rw [← Matrix.transpose_transpose (U * (P*A*Q)), ← Matrix.transpose_mul]
      let B := (V * (U * (P*A*Q))ᵀ)ᵀ
      have c (i : Fin m) : B i.succ 0 = 0 := (keep i.succ).trans (col i)
      have r (j : Fin n) : B 0 j.succ = 0 := row j
      let D := B.submatrix Fin.succ Fin.succ
      have eq : B = join (B 0 0) D := by
        ext i j
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp [join,D,c,r]
      change CanReduce B
      rw [eq]
      exact recurse (block (flip h'') c r) (ih D)

/-- mod.pid.smith.proof-by-prime-factors, steps 1–3. Minimise the prime count, clear and recurse. -/
theorem byPrimeFactors (A : Mat R m n) :
    ∃ (P : Mat R m m) (Q : Mat R n n) (d : Fin n → R), IsUnit P ∧ IsUnit Q ∧
      (∀ i j, i ≤ j → d i ∣ d j) ∧
      ∀ i j, (P * A * Q) i j = if i.val = j.val then d j else 0 := by
  obtain ⟨P,Q,hp,hq,d,chain,diag,_⟩ := reduce A
  exact ⟨P,Q,d,hp,hq,chain,diag⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma changeBasis (b : Basis (Fin n) R M) (U : (Mat R n n)ˣ) :
    ∃ B : Basis (Fin n) R M, b.toMatrix B = U.val := by
  let f := Matrix.toLin b b U.val
  let g := Matrix.toLin b b U⁻¹.val
  have gf : g.comp f = LinearMap.id := by
    unfold f g
    rw [← Matrix.toLin_mul,Units.inv_mul,Matrix.toLin_one]
  have fg : f.comp g = LinearMap.id := by
    unfold f g
    rw [← Matrix.toLin_mul,Units.mul_inv,Matrix.toLin_one]
  let e : M ≃ₗ[R] M := LinearEquiv.ofLinearMap f g fg gf
  refine ⟨b.map e,?_⟩
  have eq := LinearMap.toMatrix_toLin b b U.val
  rw [LinearMap.toMatrix_eq_basisToMatrix] at eq
  exact Eq.trans (congrArg b.toMatrix (show ⇑(b.map e) = f ∘ b from funext fun i => b.map_apply e i)) eq

/-- mod.pid.smith.proof-by-prime-factors, step 4. Apply the matrix changes to the inclusion. -/
theorem byPrimeBases (b : Basis (Fin m) R M) (N : Submodule R M) :
    ∃ (r : ℕ) (h : r ≤ m) (B : Basis (Fin m) R M) (C : Basis (Fin r) R N)
      (d : Fin r → R), (∀ i, d i ≠ 0) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
        ∀ i, (C i).val = d i • B (Fin.castLE h i) := by
  obtain ⟨r,⟨c⟩⟩ := Submodule.nonempty_basis_of_pid b N
  obtain ⟨_,_,d,⟨P,rfl⟩,⟨Q,rfl⟩,chain,diag⟩ :=
    byPrimeFactors (LinearMap.toMatrix c b N.subtype)
  obtain ⟨B,hB⟩ := changeBasis b P⁻¹
  obtain ⟨C,hC⟩ := changeBasis c Q
  have p : B.toMatrix b = P.val := by
    rw [← Matrix.one_mul P.val,← B.toMatrix_mul_toMatrix_flip b,Matrix.mul_assoc,hB,
      Units.inv_mul,Matrix.mul_one]
  rw [← p,← hC,basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix] at diag
  have nz (i) : ∃ j, (LinearMap.toMatrix C B N.subtype) j i ≠ 0 := by
    by_contra! e
    apply C.ne_zero i
    apply N.subtype_injective
    apply B.ext_elem
    intro j
    rw [map_zero,map_zero,Finsupp.zero_apply]
    simpa only [LinearMap.toMatrix_apply] using e j
  have bounds (i : Fin r) : i.val < m ∧ d i ≠ 0 := by
    obtain ⟨j,hj⟩ := nz i
    rw [diag] at hj
    split at hj
    · rename_i e
      exact ⟨e ▸ j.isLt,hj⟩
    contradiction
  have hr : r ≤ m := by
    by_contra! lt
    exact (lt_irrefl m) (bounds ⟨m,lt⟩).1
  refine ⟨r,hr,B,C,d,fun i => (bounds i).2,chain,?_⟩
  intro i
  apply B.ext_elem
  intro j
  have e := diag j i
  rw [LinearMap.toMatrix_apply] at e
  simpa [Finsupp.single_apply, Fin.ext_iff,eq_comm] using e

def SmithForm (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  (∀ {m n} (A : Mat R m n),
    ∃ (P : Mat R m m) (Q : Mat R n n) (d : Fin n → R), IsUnit P ∧ IsUnit Q ∧
      (∀ i j, i ≤ j → d i ∣ d j) ∧
      ∀ i j, (P * A * Q) i j = if i.val = j.val then d j else 0) ∧
  ∀ {m}, Basis (Fin m) R M → ∀ N : Submodule R M,
    ∃ (r : ℕ) (h : r ≤ m) (B : Basis (Fin m) R M) (C : Basis (Fin r) R N)
      (d : Fin r → R), (∀ i, d i ≠ 0) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
        ∀ i, (C i).val = d i • B (Fin.castLE h i)

/-- mod.pid.smith.proof-by-functionals. Adapt bases first, then lift image generators. -/
theorem functionalSmith : SmithForm R M :=
  ⟨fun A => byFunctionals A,fun b N => adapted b N.subtype N.subtype_injective⟩

/-- mod.pid.smith.proof-by-prime-factors. Reduce matrices first, then apply to an inclusion. -/
theorem primeSmith : SmithForm R M :=
  ⟨fun A => byPrimeFactors A,fun b N => byPrimeBases b N⟩
end Arche.Lessons.ModulesPid.Smith
