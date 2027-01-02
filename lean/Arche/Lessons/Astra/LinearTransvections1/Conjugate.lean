import Arche.Lessons.Linear.SylowOfSL2
import Arche.Lessons.CertFour.LinIwasawa.Line
namespace Arche.Lessons.Astra.LinearTransvections1.Conjugate
open Matrix Module Arche.Lessons.CertFour.LinIwasawa.Line
open scoped MatrixGroups
variable {F : Type*} [Field F]

def T (c : Fˣ) : SL(2,F) := ⟨!![1,c;0,1],by simp⟩

private lemma intertwine (c d : Fˣ) (g : SL(2,F)) :
    g * T c = T d * g ↔ g 1 0 = 0 ∧ g 0 0 * c = d * g 1 1 := by
  constructor
  · intro h
    have h₁ := congrArg (fun x : SL(2,F) => x 1 1) h
    have h₂ := congrArg (fun x : SL(2,F) => x 0 1) h
    change (g.val * (T c).val) 1 1 = ((T d).val * g.val) 1 1 at h₁
    change (g.val * (T c).val) 0 1 = ((T d).val * g.val) 0 1 at h₂
    simp [T,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
    exact ⟨h₁, add_right_cancel (h₂.trans (add_comm _ _))⟩
  · rintro ⟨h₁,h₂⟩
    ext i j
    change (g.val * (T c).val) i j = ((T d).val * g.val) i j
    fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_two,h₁,h₂,add_comm]

theorem criterion (c d : Fˣ) : IsConj (T c) (T d) ↔ d/c ∈ squares F := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨h₁,h₂⟩ := (intertwine c d g).mp (mul_inv_eq_iff_eq_mul.mp hg)
    have h := g.det_coe
    rw [det_fin_two,h₁,mul_zero,sub_zero] at h
    refine ⟨Units.mk0 (g 0 0) (left_ne_zero_of_mul (h.trans_ne one_ne_zero)), ?_⟩
    change (_ : Fˣ)^2 = _
    apply (mul_left_injective c)
    dsimp only
    rw [div_mul_cancel]
    apply Units.ext
    change g 0 0 ^ 2 * c = (d : F)
    calc
      _ = g 0 0 * (g 0 0*c) := by ring
      _ = d * (g 0 0 * g 1 1) := by rw [h₂]; ring
      _ = _ := by rw [h, mul_one]
  · rintro ⟨a,ha⟩
    change a^2 = d / c at ha
    let g : SL(2,F) := ⟨!![(a:F),0;0,↑a⁻¹],by simp⟩
    refine ⟨g,mul_inv_eq_iff_eq_mul.mpr ((intertwine c d g).mpr ⟨rfl,?_⟩)⟩
    change (a:F)*c = d*(↑a⁻¹ : F)
    rw [← (show a^2 * c = d by rw [ha,div_mul_cancel])]
    simp [pow_two,mul_assoc,mul_comm]

private theorem transport {V : Type*} [AddCommGroup V] [Module F V]
    (g : V ≃ₗ[F] V) (f : V →ₗ[F] F) (u : V) (hf : f ≠ 0) (hu : u ≠ 0) (h : f u = 0) :
    let l := f.comp g.symm.toLinearMap
    g u ≠ 0 ∧ l ≠ 0 ∧ l (g u) = 0 ∧
    (∀ x, g (LinearMap.transvection f u (g.symm x)) =
      LinearMap.transvection l (g u) x) ∧
    (∀ x, LinearMap.transvection l (g u) x = x ↔ x ∈ (LinearMap.ker f).map g.toLinearMap) := by
  have hu' : g u ≠ 0 := by simpa using hu
  refine ⟨hu',?_,by simp [h],?_,?_⟩
  · intro he
    apply hf
    ext x
    simpa using LinearMap.congr_fun he (g x)
  · intro x
    simp [LinearMap.transvection.apply]
  · intro x
    simp only [LinearMap.transvection.apply, add_eq_left, smul_eq_zero, hu', or_false,
      LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
    exact ⟨fun h' => ⟨g.symm x,h',g.apply_symm_apply _⟩, by
      rintro ⟨y,hy,rfl⟩; simpa using (show f y = 0 from hy)⟩

theorem carry :
    (∀ {V : Type*} [AddCommGroup V] [Module F V]
      (g : V ≃ₗ[F] V) (f : V →ₗ[F] F) (u : V), f ≠ 0 → u ≠ 0 → f u = 0 →
      let l := f.comp g.symm.toLinearMap
      g u ≠ 0 ∧ l ≠ 0 ∧ l (g u) = 0 ∧
      (∀ x, g (LinearMap.transvection f u (g.symm x)) = LinearMap.transvection l (g u) x) ∧
      (∀ x, LinearMap.transvection l (g u) x = x ↔ x ∈ (LinearMap.ker f).map g.toLinearMap)) ∧
    (∀ c d : Fˣ, IsConj (T c) (T d) ↔ d/c ∈ squares F) :=
  ⟨fun g f u => transport g f u, criterion⟩

variable {n : ℕ}

def IsTrans (A : SL(n,F)) := ∃ (u : Fin n → F) (f : (Fin n → F) →ₗ[F] F),
  f ≠ 0 ∧ u ≠ 0 ∧ f u = 0 ∧ ∀ x, A.val *ᵥ x = x + f x • u

private lemma adapted (A : SL(n,F)) (h : IsTrans A) (i j : Fin n) (hij : i ≠ j) :
    ∃ P : Matrix (Fin n) (Fin n) F, P.det ≠ 0 ∧
      A.val * P = P * Matrix.transvection i j 1 := by
  classical
  obtain ⟨u,f,hf,hu,h,ha⟩ := h
  obtain ⟨s,b,x,y,hxy,hx,hy⟩ := exists_basis_of_pairing_eq_zero h hf hu
  let := FiniteDimensional.fintypeBasisIndex b
  let e : Fin n ≃ s := Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis b]; simp)
  let d := e.trans (Equiv.swap (e i) x)
  have hi : d i = x := by simp [d]
  let r := d.trans (Equiv.swap (d j) y)
  have ri : r i = x := by
    exact (Equiv.swap_apply_of_ne_of_ne (d.injective.ne hij) (hi.trans_ne hxy)).trans hi
  have rj : r j = y := by simp [r]
  let B := b.reindex r.symm
  let P := (Pi.basisFun F (Fin n)).toMatrix B
  have hp (a k) : P a k = b (r k) a := by simp [P, Basis.toMatrix_apply, B]
  let := (Pi.basisFun F (Fin n)).invertibleToMatrix B
  refine ⟨P, (Matrix.isUnit_iff_isUnit_det P |>.mp (isUnit_of_invertible P)).ne_zero, ?_⟩
  ext a k
  have eq : (A.val * P) a k = (A.val *ᵥ b (r k)) a := by simp [Matrix.mul_apply,hp,mulVec,dotProduct]
  rw [eq,ha,hx,hy]
  by_cases hk : k = j
  · subst k
    rw [mul_transvection_apply_same,hp,hp,ri,rj]
    simp
  · have hn : y ≠ r k := rj.symm.trans_ne (r.injective.ne (Ne.symm hk))
    rw [mul_transvection_apply_of_ne i j a k hk,hp]
    simp [Basis.coord_apply, Finsupp.single_eq_of_ne hn]

private theorem scale (A : SL(n,F)) (i j k : Fin n) (hij : i ≠ j)
    (P : Matrix (Fin n) (Fin n) F) (hp : P.det ≠ 0)
    (he : A.val * P = P * Matrix.transvection i j 1)
    (c : F) (hc : (if i = k then P.det⁻¹ else 1) * c = if j = k then P.det⁻¹ else 1) :
    IsConj (SpecialLinearGroup.transvection hij c) A := by
  let d : Fin n → F := fun t => if t = k then P.det⁻¹ else 1
  have hu : (P * diagonal d).det = 1 := by
    rw [det_mul,det_diagonal]
    simp [d,hp]
  let Q : SL(n,F) := ⟨P * diagonal d,hu⟩
  refine isConj_iff.mpr ⟨Q,mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
  change P * diagonal d * Matrix.transvection i j c = A.val * (P * diagonal d)
  rw [← Matrix.mul_assoc A.val, he, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  ext a b
  rw [diagonal_mul,mul_diagonal]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := h
    simpa [Matrix.transvection,hij,d] using hc
  · simp only [Matrix.transvection,Matrix.add_apply,Matrix.single_apply_of_ne (h := h),add_zero]
    by_cases e : a = b
    · simp [e, mul_comm]
    · simp [e]

theorem general (A : SL(n,F)) (h : IsTrans A) (i j : Fin n) (hij : i ≠ j) :
    IsConj (SpecialLinearGroup.transvection hij (1:F)).toGL A.toGL ∧
    (3 ≤ n → IsConj (SpecialLinearGroup.transvection hij (1:F)) A) := by
  obtain ⟨P,hp,he⟩ := adapted A h i j hij
  constructor
  · refine isConj_iff.mpr ⟨GeneralLinearGroup.mkOfDetNeZero P hp, mul_inv_eq_iff_eq_mul.mpr ?_⟩
    exact Units.ext he.symm
  · intro hn
    obtain ⟨k,hki,hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
      have hs : ({i,j} : Finset (Fin n)) ≠ Finset.univ := by
        intro hs
        have := congrArg Finset.card hs
        simp [hij] at this
        omega
      by_contra! bad
      apply hs
      ext k
      simp
      exact or_iff_not_imp_left.mpr (bad k)
    exact scale A i j k hij P hp he 1 (by simp [Ne.symm hki,Ne.symm hkj])

theorem small (A : SL(2,F)) (h : IsTrans A) : ∃ c : Fˣ, IsConj (T c) A := by
  obtain ⟨P,hp,he⟩ := adapted A h 0 1 (by decide)
  refine ⟨Units.mk0 _ hp, ?_⟩
  have eq : T (Units.mk0 _ hp) =
      SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) P.det := by
    apply Subtype.ext
    change !![1,P.det;0,1] = Matrix.transvection 0 1 P.det
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]
  rw [eq]
  exact scale A 0 1 0 (by decide) P hp he P.det (by simp [hp])

lemma T_isTrans (c : Fˣ) : IsTrans (T c) := by
  refine ⟨![1,0], (c:F) • LinearMap.proj 1,?_, by simp, by simp, ?_⟩
  · intro he
    have h := LinearMap.congr_fun he (![0,1] : Fin 2 → F)
    simp at h
  · intro x
    ext i
    fin_cases i <;> simp [T,mulVec,dotProduct,Fin.sum_univ_two]

def Classes (F : Type*) [Field F] := ConjClasses.mk '' {A : SL(2,F) | IsTrans A}

def cl (c : Fˣ) : ↥(Classes F) := ⟨ConjClasses.mk (T c), T c,T_isTrans c,rfl⟩

theorem classify (F : Type*) [Field F] :
    ∃ e : ↥(Classes F) ≃ (Fˣ ⧸ squares F), ∀ c, e (cl c) = ↑c := by
  have iff' (c d : Fˣ) : cl c = cl d ↔ (c : Fˣ ⧸ squares F) = d := by
    rw [Subtype.ext_iff,cl,cl]
    change ConjClasses.mk (T c) = ConjClasses.mk (T d) ↔ _
    rw [ConjClasses.mk_eq_mk_iff_isConj,criterion,eq_comm (a := (c : Fˣ ⧸ squares F)),
      QuotientGroup.eq_iff_div_mem]
  let f : (Fˣ ⧸ squares F) → ↥(Classes F) := Quotient.lift cl (fun c d h =>
    (iff' c d).mpr (Quotient.sound h))
  have h : Function.Bijective f := by
    constructor
    · intro x y
      obtain ⟨c,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨d,rfl⟩ := QuotientGroup.mk_surjective y
      exact (iff' c d).mp
    · rintro ⟨_,A,hA,rfl⟩
      obtain ⟨c,hc⟩ := small A hA
      exact ⟨↑c, Subtype.ext (ConjClasses.mk_eq_mk_iff_isConj.mpr hc)⟩
  exact ⟨(Equiv.ofBijective f h).symm,fun c => (Equiv.ofBijective f h).symm_apply_apply ↑c⟩

private lemma central [Finite F] (h : Odd (Nat.card F)) (c : Fˣ) :
    Nat.card (Subgroup.centralizer {T c}) = 2 * Nat.card F := by
  classical
  let S : Set F := {a | a ^ 2 = 1}
  have hS : S = {1,-1} := by ext; exact sq_eq_one_iff
  have cs : Nat.card S = 2 := by
    rw [hS, Nat.card_coe_set_eq, Set.ncard_pair (one_ne_neg h)]
  let f : S × F → SL(2,F) := fun x =>
    ⟨!![x.1.val,x.2;0,x.1.val],by simpa [det_fin_two,pow_two] using (show x.1.val^2 = 1 from x.1.2)⟩
  have mem (x : S × F) : f x ∈ Subgroup.centralizer {T c} := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact (intertwine c c (f x)).mpr ⟨rfl,mul_comm _ _⟩
  let g : S × F → Subgroup.centralizer {T c} := fun x => ⟨f x,mem x⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y he
      exact Prod.ext (Subtype.ext (congrArg (fun t => (t.val : SL(2,F)) 0 0) he))
        (congrArg (fun t => (t.val : SL(2,F)) 0 1) he)
    · rintro ⟨M,hM⟩
      obtain ⟨h₁,h₂⟩ := (intertwine c c M).mp (Subgroup.mem_centralizer_singleton_iff.mp hM)
      have hd : M 0 0 = M 1 1 := mul_right_cancel₀ c.ne_zero (h₂.trans (mul_comm _ _))
      have hs := M.det_coe
      rw [det_fin_two,h₁,mul_zero,sub_zero,← hd,← pow_two] at hs
      refine ⟨(⟨_,hs⟩, M 0 1),Subtype.ext (Subtype.ext ?_)⟩
      change !![M 0 0,M 0 1;0,M 0 0] = M.val
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hd,h₁]
  rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_prod, cs]

lemma classSize [Finite F] (h : Odd (Nat.card F)) (c : Fˣ) :
    (conjugatesOf (T c)).ncard = (Nat.card F ^ 2 - 1) / 2 := by
  have e := (Subgroup.centralizer {T c}).card_mul_index
  rw [central h, Subgroup.index_centralizer_eq_ncard, Arche.Lessons.Linear.SylowOfSL2.cardSL2,
    mul_comm 2, mul_assoc, mul_assoc] at e
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have id : (Nat.card F - 1) * (Nat.card F + 1) = Nat.card F ^ 2 - 1 := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]; omega
  rw [id] at e
  have he := Nat.eq_of_mul_eq_mul_left Nat.card_pos e
  omega

private def conjugate (D : GL (Fin 2) F) (A : SL(2,F)) : SL(2,F) :=
  ⟨(D * A.toGL * D⁻¹).val,by
    change (D.val * A.val * (D⁻¹).val).det = 1
    rw [det_mul, det_mul, A.det_coe, mul_one, ← det_mul]
    simp⟩

private lemma coe_conj (D : GL (Fin 2) F) (A : SL(2,F)) :
    (conjugate D A).toGL = D * A.toGL * D⁻¹ := Units.ext rfl

private def conjAut (D : GL (Fin 2) F) : SL(2,F) ≃* SL(2,F) where
  toFun := conjugate D
  invFun := conjugate D⁻¹
  left_inv A := by apply SpecialLinearGroup.toGL_injective; simp [coe_conj,mul_assoc]
  right_inv A := by apply SpecialLinearGroup.toGL_injective; simp [coe_conj,mul_assoc]
  map_mul' A B := by apply SpecialLinearGroup.toGL_injective; simp [coe_conj,mul_assoc]

theorem scaling (a c : Fˣ) :
    ∃ e : SL(2,F) ≃* SL(2,F), e (T c) = T (a*c) := by
  let D := mat (a:F) 0 0 1 (by simp)
  refine ⟨conjAut D, SpecialLinearGroup.toGL_injective ?_⟩
  change (conjugate D (T c)).toGL = _
  rw [coe_conj,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  change !![(a:F),0;0,1] * (T c).val = (T (a*c)).val * !![(a:F),0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,Matrix.mul_apply,Fin.sum_univ_two]

theorem conjugacy (F : Type*) [Field F] :
    (∀ {n : ℕ} (i j : Fin n) (hij : i ≠ j) (A B : SL(n,F)), IsTrans A → IsTrans B →
      IsConj (SpecialLinearGroup.transvection hij (1:F)).toGL A.toGL ∧
      IsConj A.toGL B.toGL ∧ (3 ≤ n → IsConj A B)) ∧
    (∀ A : SL(2,F), IsTrans A → ∃ c : Fˣ, IsConj (T c) A) ∧
    (∃ e : ↥(Classes F) ≃ (Fˣ ⧸ squares F), ∀ c, e (cl c) = ↑c) ∧
    (∀ a c : Fˣ, ∃ e : SL(2,F) ≃* SL(2,F), e (T c) = T (a*c)) ∧
    (∀ [Finite F], (Even (Nat.card F) → Nat.card (Classes F) = 1) ∧
      (Odd (Nat.card F) → Nat.card (Classes F) = 2 ∧
        ∀ A : SL(2,F), IsTrans A → (conjugatesOf A).ncard = (Nat.card F^2-1)/2)) := by
  refine ⟨?_,small,classify F,scaling,?_⟩
  · intro n i j hij A B hA hB
    obtain ⟨a,sa⟩ := general A hA i j hij
    obtain ⟨b,sb⟩ := general B hB i j hij
    exact ⟨a,a.symm.trans b, fun hn => (sa hn).symm.trans (sb hn)⟩
  · intro hf
    classical
    obtain ⟨e,-⟩ := classify F
    rw [Nat.card_congr e,← Subgroup.index_eq_card]
    refine ⟨fun h => by rw [squares_even h,Subgroup.index_top],
      fun h => ⟨squares_odd h, ?_⟩⟩
    intro A ha
    obtain ⟨c,hc⟩ := small A ha
    rw [← hc.conjugatesOf_eq]
    exact classSize h c

end Arche.Lessons.Astra.LinearTransvections1.Conjugate
