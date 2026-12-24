import Mathlib
import Arche.Lessons.Characters.CentralCharacter
import Arche.Lessons.Characters.Shared
import Arche.Lessons.Characters.Average
import Arche.Lessons.Characters.GroupAlgebra

noncomputable section
namespace Arche.Lessons.Characters.PrimePowerClass
open Representation Finset Module
open scoped Classical
open Characters.GroupAlgebra (multiplicity blocks)
open Average (torsion average)
open Shared (cl deg_ne)
open CentralCharacter (centralCharacter)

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
