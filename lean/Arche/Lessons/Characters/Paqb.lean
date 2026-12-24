import Mathlib

noncomputable section
namespace Arche.Lessons.Characters.Paqb
open Representation Finset Module
open scoped Classical

section Blocks
variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
variable {J : Type*} [Fintype J] (S : J → Submodule A A)
  [∀ i, IsSimpleModule A (S i)] (d : J → ℕ)

local instance fd (T : Submodule A A) : FiniteDimensional ℂ T :=
  Module.Finite.of_injective (T.subtype.restrictScalars ℂ) T.subtype_injective

def schur (T : Submodule A A) [IsSimpleModule A T] : ℂ ≃ₐ[ℂ] End A T :=
  AlgEquiv.ofBijective (Algebra.ofId ℂ _) (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ)

variable (e : A ≃ₗ[A] (∀ i, Fin (d i) → S i))
  (sep : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)

omit [Algebra ℂ A] [FiniteDimensional ℂ A] in
include e in
lemma exhaustive (V : Type*) [AddCommGroup V] [Module A V] [IsSimpleModule A V] :
    ∃ i, Nonempty (S i ≃ₗ[A] V) := by
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let f := (LinearMap.ringLmapEquivSelf A ℕ V).symm v
  let g := (LinearEquiv.congrLeft V ℕ e) f
  let l := LinearMap.lsum A (fun i => Fin (d i) → S i) ℕ (M := V)
  by_contra! h
  have hz : l.symm g = 0 := by
    funext i
    let m := LinearMap.lsum A (fun _ : Fin (d i) => S i) ℕ (M := V)
    apply m.symm.injective
    rw [Pi.zero_apply,map_zero]
    funext k
    exact (LinearMap.bijective_or_eq_zero _).resolve_left fun b =>
      (h i).false (LinearEquiv.ofBijective _ b)
  have hg := l.symm.map_eq_zero_iff.mp hz
  exact hv ((LinearMap.ringLmapEquivSelf A ℕ V).symm.map_eq_zero_iff.mp
    ((LinearEquiv.congrLeft V ℕ e).map_eq_zero_iff.mp hg))

include e sep in
lemma multiplicity (j : J) : finrank ℂ (S j) = d j := by
  let H (i : J) := (S i →ₗ[A] S j)
  have off (i : J) (hi : i ≠ j) : Subsingleton (H i) := by
    have z (f : H i) : f = 0 := (LinearMap.bijective_or_eq_zero f).resolve_left
      fun b => hi (sep i j ⟨LinearEquiv.ofBijective f b⟩)
    exact ⟨fun f g => (z f).trans (z g).symm⟩
  have hf (i : J) : FiniteDimensional ℂ (H i) := by
    by_cases h : i = j
    · subst i; exact (schur (S j)).toLinearEquiv.finiteDimensional
    · have := off i h; infer_instance
  let l : S j ≃ₗ[ℂ] (∀ i, Fin (d i) → H i) :=
    (LinearMap.ringLmapEquivSelf A ℂ (S j)).symm.trans <|
    (LinearEquiv.congrLeft (S j) ℂ e).trans <|
    (LinearMap.lsum A (fun i => Fin (d i) → S i) ℂ).symm.trans <|
    LinearEquiv.piCongrRight fun i => (LinearMap.lsum A (fun _ : Fin (d i) => S i) ℂ).symm
  rw [l.finrank_eq, finrank_pi_fintype, sum_eq_single j]
  · have one : finrank ℂ (H j) = 1 := (schur (S j)).symm.toLinearEquiv.finrank_eq.trans
      (CommSemiring.finrank_self ℂ)
    simp [finrank_pi_fintype,one]
  · intro i _ hi
    have := off i hi
    exact finrank_zero_of_subsingleton
  · simp

variable [IsSemisimpleRing A]

universe u
lemma blocks (A : Type u) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] [IsSemisimpleRing A] :
    ∃ (J : Type u) (_ : Fintype J) (S : J → Submodule A A) (d : J → ℕ),
      (∀ i, IsSimpleModule A (S i)) ∧ (∀ i, NeZero (d i)) ∧
      (∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) ∧
      Nonempty (A ≃ₗ[A] (∀ i, Fin (d i) → S i)) ∧
      Nonempty (End A A ≃ₐ[ℂ] (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) := by
  classical
  choose d pos S le simple eq using fun c : isotypicComponents A A =>
    (IsIsotypic.isotypicComponents c.property).submodule_linearEquiv_fun
  let J := ↥(isotypicComponents A A)
  let := Fintype.ofFinite J
  have sep (i j : J) (h : Nonempty (S i ≃ₗ[A] S j)) : i = j := by
    apply Subtype.ext
    rw [eq_isotypicComponent_of_le i.property (le i),eq_isotypicComponent_of_le j.property (le j)]
    exact h.some.isotypicComponent_eq
  let u := ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents A A)).linearEquiv
    ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents A A))
  have iso := (IsSemisimpleModule.endAlgEquiv ℂ A A).trans (AlgEquiv.piCongrRight fun i =>
    ((eq i).some.conjAlgEquiv ℂ).trans ((endVecAlgEquivMatrixEnd (Fin (d i)) ℂ A (S i)).trans
      (schur (S i)).symm.mapMatrix))
  exact ⟨J,Fintype.ofFinite J,S,d,simple,pos,sep,⟨u.symm.trans (DFinsupp.linearEquivFunOnFintype.trans
    (LinearEquiv.piCongrRight fun i => (eq i).some))⟩,⟨iso⟩⟩
end Blocks

section Regular
open MonoidAlgebra
variable {G : Type*} [Group G] [Fintype G]

lemma tracePi {J : Type*} [Fintype J] (M : J → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℂ (M i)] [∀ i, FiniteDimensional ℂ (M i)]
    (f : ∀ i, End ℂ (M i)) (T : End ℂ (∀ i, M i))
    (h : ∀ v i, T v i = f i (v i)) :
    LinearMap.trace ℂ _ T = ∑ i, LinearMap.trace ℂ _ (f i) := by
  let a (i : J) := LinearMap.single ℂ M i
  let b (i : J) := (f i).comp (LinearMap.proj i)
  have e : T = ∑ i, (a i).comp (b i) := by
    apply LinearMap.ext
    intro v
    funext i
    rw [h,LinearMap.sum_apply,Finset.sum_apply,sum_eq_single i]
    · simp [a,b]
    · intro j _ hj
      simp [a,Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  rw [e,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  congr 1
  ext x
  simp [a,b]

abbrev act (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (MonoidAlgebra ℂ G) M]
    [IsScalarTower ℂ (MonoidAlgebra ℂ G) M] : Representation ℂ G M :=
  ofModule' M

omit [Fintype G] in
lemma simpleAct (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (MonoidAlgebra ℂ G) M]
    [IsScalarTower ℂ (MonoidAlgebra ℂ G) M] [IsSimpleModule (MonoidAlgebra ℂ G) M] :
    IsIrreducible (act (G := G) M) := by
  let ρ := act (G := G) M
  rw [irreducible_iff_isSimpleModule_asModule]
  have e : ρ.asAlgebraHom = Algebra.lsmul ℂ ℂ M (A := MonoidAlgebra ℂ G) := by
    unfold ρ act ofModule' asAlgebraHom
    exact (MonoidAlgebra.lift ℂ _ G).apply_symm_apply _
  let u : ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] M :=
    { ρ.asModuleEquiv.toAddEquiv with
      map_smul' := by
        intro a x
        change ρ.asModuleEquiv (a • x) = a • ρ.asModuleEquiv x
        rw [asModuleEquiv_map_smul,e]; rfl }
  exact IsSimpleModule.congr u

lemma regularTrace (g : G) :
    (act (G := G) (MonoidAlgebra ℂ G)).character g =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  let A := MonoidAlgebra ℂ G
  let u : A ≃ₗ[ℂ] G → ℂ :=
    (coeffLinearEquiv ℂ).trans (Finsupp.linearEquivFunOnFinite ℂ ℂ G)
  let b := (Pi.basisFun ℂ G).map u.symm
  rw [character,LinearMap.trace_eq_matrix_trace _ b,Matrix.trace]
  have diag (i : G) : ((LinearMap.toMatrix b b) (act A g)) i i =
      if g = 1 then 1 else 0 := by
    rw [LinearMap.toMatrix_apply]
    change (single g 1 * u.symm (Pi.single i 1)).coeff i = _
    rw [coeff_single_mul_apply,one_mul]
    change u (u.symm (Pi.single i 1)) (g⁻¹*i) = _
    rw [u.apply_symm_apply,Pi.single_apply]
    simp
  simp only [Matrix.diag_apply]
  rw [sum_congr rfl fun i _ => diag i]
  split <;> simp [*, Nat.card_eq_fintype_card]

universe uG
lemma columns (G : Type uG) [Group G] [Fintype G] :
    ∃ (J : Type uG) (_ : Fintype J) (S : J → Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G)),
      (∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (S i)) ∧
      ∀ g : G, (∑ i, (finrank ℂ (S i) : ℂ) * (act (S i)).character g) =
        if g = 1 then (Nat.card G : ℂ) else 0 := by
  let A := MonoidAlgebra ℂ G
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨J,ft,S,d,simple,pos,sep,⟨e⟩,_⟩ := blocks A
  refine ⟨J,ft,S,simple,fun g => ?_⟩
  let M (i : J) := Fin (d i) → S i
  let T := (e.restrictScalars ℂ).conj (act A g)
  rw [← regularTrace g,character,← LinearMap.trace_conj' _ (e.restrictScalars ℂ)]
  have he (v : ∀ i, M i) (i : J) : T v i = act (M i) g (v i) := by
    change e ((single g (1:ℂ)) • e.symm v) i = (single g (1:ℂ)) • v i
    rw [map_smul,e.apply_symm_apply]; rfl
  rw [tracePi M _ T he]
  refine sum_congr rfl fun i _ => ?_
  rw [tracePi (fun _ : Fin (d i) => ↥(S i)) (fun _ => act (S i) g) _ (by intros; rfl)]
  rw [multiplicity S d e sep i]
  simp [character]
  exact Or.inl rfl

end Regular

section Choose
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

-- Project onto the trivial summand to separate its contribution of one.
omit [FiniteDimensional ℂ V] in
lemma zeroSum (hn : ρ ≠ 1) : ∑ g, ρ.character g = 0 := by
  let T := ∑ x, ρ x
  have left (g : G) : ρ g * T = T := by
    unfold T
    rw [mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) ρ
  have right (g : G) : T * ρ g = T := by
    unfold T
    rw [sum_mul]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight g) ρ
  let u : IntertwiningMap ρ ρ := ⟨T,fun g => (right g).trans (left g).symm⟩
  have hz : T = 0 := by
    rcases IsIrreducible.surjective_or_eq_zero u with hs | he
    · exfalso
      apply hn
      apply MonoidHom.ext
      intro g
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := hs x
      exact LinearMap.congr_fun (left g) y
    · exact congrArg IntertwiningMap.toLinearMap he
  unfold T at hz
  unfold character
  rw [← map_sum,hz,map_zero]

lemma unsuitable {p : ℕ} (hp : p.Prime) (c : G)
    (h : ρ ≠ 1 → ρ.character c ≠ 0 → p ∣ finrank ℂ V) :
    IsIntegral ℤ ((finrank ℂ V : ℂ) * (ρ.character c -
      (Nat.card G : ℂ)⁻¹ * ∑ g, ρ.character g) / p) := by
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  by_cases hn : ρ = 1
  · have eq (g : G) : ρ.character g = ρ.character c := by simp [hn,character]
    rw [sum_congr rfl fun g _ => eq g, sum_const,card_univ,nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ hc,sub_self,mul_zero,zero_div]
    exact isIntegral_zero
  rw [zeroSum ρ hn,mul_zero,sub_zero]
  by_cases hz : ρ.character c = 0
  · rw [hz,mul_zero,zero_div]; exact isIntegral_zero
  obtain ⟨m,hm⟩ := h hn hz
  rw [hm,Nat.cast_mul,mul_assoc,mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne_zero)]
  exact (isIntegral_natCast (R := ℤ) m).mul (ρ.isIntegral_character _)

lemma chooseChar {p : ℕ} (hp : p.Prime) (c : G) (hc : c ≠ 1) :
    ∃ S : Submodule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G),
      IsSimpleModule (MonoidAlgebra ℂ G) S ∧ act (G := G) S ≠ 1 ∧
      (act S).character c ≠ 0 ∧ ¬ p ∣ finrank ℂ S := by
  obtain ⟨J,ft,S,hs,col⟩ := columns G
  let χ (i : J) := (act (G := G) (S i)).character
  let d (i : J) := (finrank ℂ (S i) : ℂ)
  have he : ∑ i, d i * (χ i c - (Nat.card G : ℂ)⁻¹ * ∑ g, χ i g) = -1 := by
    have aux (i : J) : d i * ((Nat.card G : ℂ)⁻¹ * ∑ g, χ i g) =
        (Nat.card G : ℂ)⁻¹ * ∑ g, d i * χ i g := by rw [← mul_sum,mul_left_comm]
    simp_rw [mul_sub,aux]
    rw [sum_sub_distrib,← mul_sum,sum_comm (f := fun i g => d i * χ i g)]
    unfold d χ
    simp_rw [col]
    simp [hc]
  by_contra! h
  have hi : IsIntegral ℤ ((-1 : ℂ) / p) := by
    rw [← he,sum_div]
    apply IsIntegral.sum
    intro i _
    have := simpleAct (G := G) (S i)
    exact unsuitable (act (S i)) hp c (h (S i) (hs i))
  have hq : IsIntegral ℤ ((-1 : ℚ) / p) := (isIntegral_algebraMap_iff (B := ℂ)).mp
    (by simpa using hi)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
  rw [eq_div_iff (by exact_mod_cast hp.ne_zero)] at hm
  change (m : ℚ) * _ = _ at hm
  have hd : (p : ℤ) ∣ -1 := ⟨m, by rw [mul_comm]; exact_mod_cast hm.symm⟩
  have hd' : p ∣ 1 := by exact_mod_cast (dvd_neg.mp hd)
  exact hp.not_dvd_one hd'
end Choose

section Average

open Polynomial ComplexConjugate

variable {I : Type*} [Fintype I] [Nonempty I]
def torsion (x : ℂ) := ∃ k : ℕ, 0 < k ∧ x^k = 1

lemma unitNorm {x : ℂ} (h : torsion x) : ‖x‖ = 1 := by
  obtain ⟨k,hk,e⟩ := h
  exact Complex.norm_eq_one_of_pow_eq_one e hk.ne'

lemma bound (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) : ‖a‖ ≤ 1 := by
  have h := norm_sum_le univ z
  rw [e, norm_mul, Complex.norm_natCast] at h
  simp_rw [fun i => unitNorm (hz i)] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card I by positivity)
  simpa using h

-- Extend the embedding to all algebraic numbers in ℂ, hence to every summand.
lemma conjugates (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) (ha : IsIntegral ℤ a)
    (b : ℂ) (hb : aeval b (minpoly ℚ a) = 0) : IsIntegral ℤ b ∧ ‖b‖ ≤ 1 := by
  let K := algebraicClosure ℚ ℂ
  let x : K := ⟨a,mem_algebraicClosure_iff.mpr (ha.tower_top (A := ℚ)).isAlgebraic⟩
  have hint (i : I) : IsIntegral ℚ (z i) := by
    obtain ⟨k,hk,h⟩ := hz i
    exact IsIntegral.of_pow hk (by rw [h]; exact isIntegral_one)
  let w (i : I) : K := ⟨z i,mem_algebraicClosure_iff.mpr (hint i).isAlgebraic⟩
  have em : ∑ i, w i = Fintype.card I * x := by
    apply K.val.injective
    rw [map_sum,map_mul,map_natCast]
    exact e
  have hmin : minpoly ℚ a = minpoly ℚ x := minpoly.algHom_eq K.val K.val.injective x
  rw [hmin] at hb
  obtain ⟨φ,hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun s : K => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) hb
  rw [← hφ]
  constructor
  · have hx : IsIntegral ℤ x := (isIntegral_algebraMap_iff (B := ℂ)).mp ha
    exact hx.map φ
  · apply bound (fun i => φ (w i))
    · intro i
      obtain ⟨k,hk,h⟩ := hz i
      have hw : w i ^ k = 1 := K.val.injective (by rw [map_pow,map_one]; exact h)
      exact ⟨k,hk,by rw [← map_pow, hw, map_one]⟩
    · rw [← map_sum,em,map_mul,map_natCast]

lemma productBound (s : Multiset ℂ) (h : ∀ b ∈ s, ‖b‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h x (by simp))).trans
      (ih fun b hb => h b (by simp [hb]))

lemma small (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) (ha : IsIntegral ℤ a) (hlt : ‖a‖ < 1) :
    a = 0 := by
  let p := minpoly ℚ a
  let f := p.map (algebraMap ℚ ℂ)
  have hi : IsIntegral ℚ a := ha.tower_top
  have hm : f.Monic := (minpoly.monic hi).map _
  have mem (b : ℂ) : b ∈ f.roots ↔ aeval b p = 0 := by
    rw [mem_roots hm.ne_zero, IsRoot.def,eval_map_algebraMap]
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((mem a).mpr (minpoly.aeval _ _))
  have hs' : ‖s.prod‖ ≤ 1 := by
    apply productBound
    intro b hb
    exact (conjugates z hz a e ha b ((mem b).mp (by rw [hs]; simp [hb]))).2
  have hsmall : ‖f.coeff 0‖ < 1 := by
    rw [(IsAlgClosed.splits f).coeff_zero_eq_prod_roots_of_monic hm,hs,
      Multiset.prod_cons,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hs') hlt
  by_contra hn
  have hne := minpoly.coeff_zero_ne_zero hi hn
  unfold f p at hsmall
  rw [coeff_map] at hsmall
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha,coeff_map] at hne hsmall
  simp at hne hsmall
  exact (not_lt.mpr (by exact_mod_cast Int.one_le_abs hne)) hsmall

omit [Nonempty I] in
lemma equality (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) (ha : ‖a‖ = 1) : ∀ i, z i = a := by
  have h1 : a * conj a = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, ha]; simp
  let u (i : I) := z i * conj a
  have hu (i : I) : ‖u i‖ = 1 := by simp [u,unitNorm (hz i),ha]
  have hsum : ∑ i, (u i).re = ∑ _i : I, (1 : ℝ) := by
    rw [← Complex.re_sum]
    simp [u,← sum_mul,e,mul_assoc,h1]
  have hall := (sum_eq_sum_iff_of_le (s := univ) (f := fun i => (u i).re)
    (g := fun _ => (1:ℝ)) (fun i _ => (Complex.re_le_norm _).trans_eq (hu i))).mp hsum
  intro i
  have hr := hall i (mem_univ i)
  have him := Complex.sq_norm (u i)
  rw [hu,Complex.normSq_apply,hr] at him
  have he : u i = 1 := Complex.ext hr (by simp; nlinarith)
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (he.trans h1.symm)

/-- grp.chars.average.proof. An integral mean vanishes or all terms equal that mean. -/
theorem average (z : I → ℂ) (hz : ∀ i, torsion (z i)) (a : ℂ)
    (e : ∑ i, z i = Fintype.card I * a) (ha : IsIntegral ℤ a) :
    a = 0 ∨ ∀ i, z i = a := by
  rcases (bound z hz a e).lt_or_eq with h|h
  · exact Or.inl (small z hz a e ha h)
  · exact Or.inr (equality z hz a e h)

end Average
section Central

lemma integralEigen {I : Type*} [Fintype I] (M : Matrix I I ℤ) (v : I → ℂ)
    (a : ℂ) (hv : v ≠ 0) (h : ∀ i, ∑ j, (M i j : ℂ) * v j = a * v i) :
    IsIntegral ℤ a := by
  let L := (M.map (algebraMap ℤ ℂ)).toLin'
  have he : End.HasEigenvector L a v := by
    refine ⟨End.mem_eigenspace_iff.mpr ?_, hv⟩
    ext i : 1
    simpa [L, Matrix.mulVec, dotProduct] using h i
  have hr := (End.hasEigenvalue_iff_isRoot_charpoly L a).mp (End.hasEigenvalue_of_hasEigenvector he)
  refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map,
    ← Matrix.charpoly_toLin']
  exact hr

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

def cl (C : ConjClasses G) := univ.filter fun g => ConjClasses.mk g = C
def rep (C : ConjClasses G) : G := (ConjClasses.mk_surjective C).choose
omit [Fintype G] in
lemma rep_eq (C : ConjClasses G) : ConjClasses.mk (rep C) = C :=
  (ConjClasses.mk_surjective C).choose_spec
omit [Fintype G] in
lemma conjMk (h x : G) : ConjClasses.mk (h*x*h⁻¹) = ConjClasses.mk x :=
  (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h,rfl⟩)).symm

omit [Fintype G] [FiniteDimensional ℂ V] [IsIrreducible ρ] in
lemma same (x y : G) (h : ConjClasses.mk x = ConjClasses.mk y) :
    ρ.character x = ρ.character y := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  exact (ρ.char_conj x g).symm

def z (C : ConjClasses G) := ∑ x ∈ cl C, ρ x
def ω (C : ConjClasses G) := (cl C).card * ρ.character (rep C) / ρ.character 1

omit [Fintype G] in
lemma deg_ne : ρ.character 1 ≠ 0 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  rw [char_one]
  exact_mod_cast finrank_pos.ne'

lemma scalar (C : ConjClasses G) : z ρ C = ω ρ C • (1 : End ℂ V) := by
  have comm (g : G) : z ρ C * ρ g = ρ g * z ρ C := by
    unfold z
    rw [sum_mul, mul_sum]
    refine sum_bij' (fun x _ => g⁻¹*x*(g⁻¹)⁻¹) (fun x _ => g*x*g⁻¹)
      ?_ ?_ (by intros; group) (by intros; group) ?_
    · simp [cl, conjMk, -inv_inv]
    · simp [cl, conjMk]
    · intro x _
      rw [← map_mul, ← map_mul]
      congr 1
      group
  let T : IntertwiningMap ρ ρ := ⟨z ρ C,comm⟩
  obtain ⟨a,ha⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 T
  have e : z ρ C = a • (1 : End ℂ V) := congrArg IntertwiningMap.toLinearMap ha.symm
  have tr : a * ρ.character 1 = (cl C).card * ρ.character (rep C) := by
    rw [character, map_one, ← smul_eq_mul, ← map_smul, ← e, z, map_sum]
    change ∑ x ∈ cl C, ρ.character x = _
    rw [sum_congr (s₁ := cl C) rfl (g := fun _ => ρ.character (rep C)) (fun x hx =>
      same ρ x _ ((mem_filter.mp hx).2.trans (rep_eq C).symm))]
    simp
  rw [e, ω, ← tr, mul_div_cancel_right₀ _ (deg_ne ρ)]

def pairs (C D : ConjClasses G) (x : G) :=
  (cl C ×ˢ cl D).filter fun p => p.1 * p.2 = x

lemma counts (C D : ConjClasses G) (x y : G) (h : ConjClasses.mk x = ConjClasses.mk y) :
    (pairs C D x).card = (pairs C D y).card := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  let f (g : G) (p : G × G) := (g*p.1*g⁻¹,g*p.2*g⁻¹)
  have aux (a b : G) (p : G × G) (hp : p ∈ pairs C D b) :
      f a p ∈ pairs C D (a*b*a⁻¹) := by
    simp [pairs, cl, f, conjMk] at hp ⊢
    exact ⟨hp.1, by rw [← hp.2]⟩
  refine card_bij' (fun p _ => f g p) (fun p _ => f g⁻¹ p)
    (aux g x) ?_ ?_ ?_
  · intro p hp
    convert aux g⁻¹ _ p hp using 2
    group
  all_goals intro p hp; ext <;> simp [f, mul_assoc]

omit [FiniteDimensional ℂ V] [IsIrreducible ρ] in
lemma productZ (C D : ConjClasses G) :
    z ρ C * z ρ D = ∑ E : ConjClasses G, ((pairs C D (rep E)).card : ℂ) • z ρ E := by
  calc
    _ = ∑ p ∈ cl C ×ˢ cl D, ρ (p.1*p.2) := by
      simp [z, sum_product, sum_mul, mul_sum]
      exact sum_comm
    _ = ∑ x : G, ((pairs C D x).card : ℂ) • ρ x := by
      rw [← sum_fiberwise (cl C ×ˢ cl D) (fun p => p.1*p.2)]
      refine sum_congr rfl fun x _ => ?_
      unfold pairs
      rw [sum_congr rfl (g := fun _ => ρ x) (fun p hp => congrArg ρ (mem_filter.mp hp).2)]
      rw [sum_const, Nat.cast_smul_eq_nsmul]
    _ = _ := by
      rw [← sum_fiberwise univ ConjClasses.mk]
      refine sum_congr rfl fun E _ => ?_
      rw [z, smul_sum]
      exact sum_congr rfl fun x hx => by
        rw [counts C D x (rep E) (Eq.trans (mem_filter.mp hx).2 (rep_eq E).symm)]

lemma integralω (C : ConjClasses G) : IsIntegral ℤ (ω ρ C) := by
  have hn : ω ρ ≠ 0 := by
    have e : cl (ConjClasses.mk (1:G)) = {1} := by
      ext x
      simp [cl, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, mul_inv_eq_one, mul_eq_left]
    intro h
    have hh := congrFun h (ConjClasses.mk (1:G))
    simp [ω,e,same ρ _ 1 (rep_eq _),-char_one,deg_ne ρ] at hh
  refine integralEigen (Matrix.of fun D E => ((pairs C D (rep E)).card : ℤ)) _ _ hn ?_
  intro D
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  apply smul_left_injective ℂ (one_ne_zero : (1 : End ℂ V) ≠ 0)
  simpa [scalar, smul_mul_assoc, mul_smul_comm, smul_smul, sum_smul, mul_comm (ω ρ D)] using (productZ ρ C D).symm

/-- grp.chars.central-character.proof. Class sums and their integral eigenvalues. -/
theorem centralCharacter (C : ConjClasses G) (c : G) (hc : ConjClasses.mk c = C) :
    let a := (cl C).card * ρ.character c / ρ.character 1
    (∑ g ∈ cl C, ρ g) = a • (1 : End ℂ V) ∧ IsIntegral ℤ a := by
  rw [same ρ c (rep C) (hc.trans (rep_eq C).symm)]
  exact ⟨scalar ρ C, integralω ρ C⟩

end Central

section Diagonal
open Polynomial
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

lemma diagonal (c : G) (a : ℂ) (ha : IsIntegral ℤ a) (hn : a ≠ 0)
    (he : ρ.character c = (finrank ℂ V : ℂ) * a) : ρ c = a • (1 : End ℂ V) := by
  let T : End ℂ V := ρ c
  let n := Fintype.card G
  have hp : T ^ n = 1 := by rw [show T = ρ c from rfl,← map_pow,pow_card_eq_one,map_one]
  have hs : T.IsSemisimple := by
    refine End.isSemisimple_of_squarefree_aeval_eq_zero
      (separable_X_pow_sub_C (1:ℂ) (n := n) (by exact_mod_cast (Fintype.card_pos (α := G)).ne') one_ne_zero).squarefree ?_
    simp [hp]
  let L := T.charpoly.roots.toList
  have splitT := IsAlgClosed.splits T.charpoly
  have len : L.length = finrank ℂ V := by
    simp [L,← splitT.natDegree_eq_card_roots,LinearMap.charpoly_natDegree]
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have : NeZero L.length := ⟨len ▸ (finrank_pos (R := ℂ) (M := V)).ne'⟩
  have ev (x : ℂ) : x ∈ L ↔ T.HasEigenvalue x := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly]
    simp [L,mem_roots T.charpoly_monic.ne_zero]
  have root (i : Fin L.length) : torsion (L.get i) := by
    obtain ⟨v,hv⟩ := ((ev _).mp (List.get_mem L i)).exists_hasEigenvector
    have e := End.HasEigenvector.pow_apply hv n
    rw [hp] at e
    exact ⟨n,Fintype.card_pos,smul_left_injective ℂ hv.2 (e.symm.trans (one_smul ℂ v).symm)⟩
  have total : ∑ i, L.get i = Fintype.card (Fin L.length) * a := by
    rw [← List.sum_ofFn,List.ofFn_get,Fintype.card_fin,len,← he]
    exact (Multiset.sum_toList _).trans (End.trace_eq_sum_roots_charpoly_of_splits splitT).symm
  have same := (average L.get root a total ha).resolve_left hn
  have all : ⊤ ≤ T.eigenspace a := by
    rw [← hs.iSup_eigenspace_eq_top]
    apply iSup_le
    intro x
    by_cases h : T.HasEigenvalue x
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((ev x).mpr h)
      rw [← hi,same]
    · have hbot : T.eigenspace x = ⊥ := Classical.byContradiction fun hne => h hne
      rw [hbot]; exact bot_le
  exact LinearMap.ext fun v => End.mem_eigenspace_iff.mp (all (show v ∈ (⊤ : Submodule ℂ V) from trivial))

lemma scalarAt {p k : ℕ}
    (hp : p.Prime) (c : G) (hc : (cl (ConjClasses.mk c)).card = p ^ k)
    (hd : ¬ p ∣ finrank ℂ V) (hz : ρ.character c ≠ 0) :
    ∃ a : ℂ, ρ c = a • (1 : End ℂ V) := by
  let d := finrank ℂ V
  have hcop := (hp.coprime_iff_not_dvd.mpr hd).pow_left k
  have hb := Nat.gcd_eq_gcd_ab (p^k) d
  rw [hcop.gcd_eq_one] at hb
  have bez : (1 : ℂ) = ((p^k : ℕ) : ℂ) * ((p^k).gcdA d : ℂ) +
      (d : ℂ) * ((p^k).gcdB d : ℂ) := by exact_mod_cast hb
  have hi := (centralCharacter ρ _ c rfl).2
  rw [hc,char_one] at hi
  have hn := deg_ne ρ
  rw [char_one] at hn
  let a := ρ.character c / (d : ℂ)
  have he : ρ.character c = (d : ℂ) * a := (mul_div_cancel₀ _ hn).symm
  have ha : IsIntegral ℤ a := by
    have eq : a = ((p^k).gcdA d : ℂ) * (((p^k : ℕ) : ℂ) * ρ.character c / d) +
        ((p^k).gcdB d : ℂ) * ρ.character c := by
      rw [mul_div_assoc,he]
      have hne : (d : ℂ) ≠ 0 := hn
      rw [mul_div_cancel_left₀ _ hne]
      linear_combination a * bez
    rw [eq]
    exact ((isIntegral_intCast _).mul hi).add ((isIntegral_intCast _).mul (ρ.isIntegral_character c))
  exact ⟨a,diagonal ρ c a ha (div_ne_zero hz hn) he⟩
end Diagonal

variable {G : Type*} [Group G] [Fintype G]

lemma classSize (c : G) : (cl (ConjClasses.mk c)).card = (Subgroup.centralizer {c}).index := by
  rw [Subgroup.index_centralizer_eq_ncard,← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [cl,mem_coe,mem_filter,mem_univ,true_and,ConjClasses.mk_eq_mk_iff_isConj]
  exact ⟨IsConj.symm,IsConj.symm⟩

/-- grp.extensions.prime-power-class.proof. A nontrivial prime power class excludes simplicity. -/
theorem primePowerClass {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (c : G)
    (hc : (cl (ConjClasses.mk c)).card = p ^ k) : ¬ IsSimpleGroup G := by
  have large : (Subgroup.centralizer {c}).index ≠ 1 := by
    rw [← classSize,hc]
    exact (one_lt_pow₀ hp.one_lt hk.ne').ne'
  have hn : c ≠ 1 := by
    rintro rfl
    apply large
    rw [Subgroup.index_eq_one]
    exact top_unique fun g _ => Subgroup.mem_centralizer_singleton_iff.mpr (Commute.one_right g)
  obtain ⟨S,hS,ht,hz,hd⟩ := chooseChar hp c hn
  let ρ := act (G := G) S
  have : IsIrreducible ρ := simpleAct S
  obtain ⟨a,ha⟩ := scalarAt ρ hp c hc hd hz
  intro simple
  have inj := ρ.ker_eq_bot_iff.mp ((IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker).resolve_right
    fun h => ht (ρ.ker_eq_top_iff.mp h))
  apply large
  rw [Subgroup.index_eq_one]
  refine top_unique fun g _ => Subgroup.mem_centralizer_singleton_iff.mpr ?_
  apply inj
  rw [map_mul,map_mul,ha,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]


section Solvability
open Group Subgroup
universe w

-- Strong induction implements the reduction on a divisor-closed family of orders.
lemma reduction (n : ℕ)
    (simple : ∀ (H : Type w) [Group H] [Finite H] [IsSimpleGroup H],
      Nat.card H ∣ n → Group.IsSolvable H)
    (H : Type w) [Group H] [Finite H] (hd : Nat.card H ∣ n) : Group.IsSolvable H := by
  generalize he : Nat.card H = m at hd
  induction m using Nat.strong_induction_on generalizing H with
  | ind m ih =>
    subst m
    rcases subsingleton_or_nontrivial H with hs | hs
    · infer_instance
    by_cases h : IsSimpleGroup H
    · exact simple H hd
    have ex : ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra! e
      exact h ⟨fun N hN => or_iff_not_imp_left.mpr (e N hN)⟩
    obtain ⟨N,hN,hb,ht⟩ := ex
    have hl := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr ht)
    rw [Subgroup.card_top] at hl
    have hq : Nat.card (H ⧸ N) < Nat.card H := by
      have hh := Nat.mul_lt_mul_of_pos_left ((N.one_lt_card_iff_ne_bot).mpr hb) N.index_pos
      rwa [mul_one,N.index_mul_card,N.index_eq_card] at hh
    have : Group.IsSolvable N := ih _ hl N rfl (N.card_subgroup_dvd_card.trans hd)
    have : Group.IsSolvable (H ⧸ N) := ih _ hq (H ⧸ N) rfl (N.index_dvd_card.trans hd)
    exact Group.isSolvable_of_subgroup_quotient N

lemma simpleCase {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (H : Type*) [Group H] [Finite H] [IsSimpleGroup H]
    (hd : Nat.card H ∣ p^a*q^b) : Group.IsSolvable H := by
  let _ := Fintype.ofFinite H
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  by_contra h
  have centerBot : center H = ⊥ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center H)).resolve_right fun he => h ?_
    exact Group.isSolvable_of_comm fun x y => mem_center_iff.mp (show y ∈ center H by rw [he]; trivial) x
  have noPower (r : ℕ) [Fact r.Prime] (hr : IsPGroup r H) : False := by
    have := hr.center_nontrivial
    exact ((center H).nontrivial_iff_ne_bot.mp this) centerBot
  have qdvd : q ∣ Nat.card H := by
    by_contra he
    exact noPower p (IsPGroup.of_card_dvd_pow
      ((hq.coprime_pow_of_not_dvd he).dvd_of_dvd_mul_right hd))
  have distinct : p ≠ q := by
    rintro rfl
    rw [← pow_add] at hd
    exact noPower p (IsPGroup.of_card_dvd_pow hd)
  have pdvd : p ∣ Nat.card H := by
    by_contra he
    exact noPower q (IsPGroup.of_card_dvd_pow
      ((hp.coprime_pow_of_not_dvd he).dvd_of_dvd_mul_left hd))
  let Q : Sylow q H := Classical.arbitrary _
  have : Nontrivial Q := Q.toSubgroup.nontrivial_iff_ne_bot.mpr (Q.ne_bot_of_dvd_card qdvd)
  have := Q.isPGroup.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : center Q)
  let c : H := z.val.val
  have le : Q.toSubgroup ≤ centralizer {c} := by
    intro x hx
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (mem_center_iff.mp z.property (⟨x,hx⟩ : Q)))
  have div : Q.toSubgroup.index ∣ p^a :=
    (hq.coprime_pow_of_not_dvd Q.not_dvd_index).dvd_of_dvd_mul_right
      (Q.toSubgroup.index_dvd_card.trans hd)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp ((index_dvd_of_le le).trans div)
  have pos : 0 < k := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero,index_eq_one] at hk
    have hm : c ∈ center H := mem_center_iff.mpr fun g =>
      (mem_centralizer_singleton_iff.mp (show g ∈ centralizer {c} by rw [hk]; trivial)).eq
    rw [centerBot,mem_bot] at hm
    exact hz (Subtype.ext (Subtype.ext hm))
  exact primePowerClass hp pos c ((classSize c).trans hk) inferInstance

/-- grp.solvable.burnside-paqb.proof. Includes equal primes and zero exponents. -/
theorem paqb {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (H : Type w) [Group H] (h : Nat.card H = p^a*q^b) : Group.IsSolvable H := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [h]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
  exact reduction (p^a*q^b) (fun K _ _ _ => simpleCase hp hq K) H h.dvd

end Solvability
