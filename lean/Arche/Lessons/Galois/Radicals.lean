import Mathlib
namespace Arche.Lessons.Galois.Radicals
noncomputable section
open IntermediateField Module Polynomial Group
open scoped commutatorElement
universe u v
variable {K : Type u} {A : Type v} [Field K] [Field A] [Algebra K A]

-- Use one common exponent, obtained by multiplying the individual exponents.
inductive Chain (n : ℕ) : IntermediateField K A → Prop
  | start : Chain n ⊥
  | step {M : IntermediateField K A} (h : Chain n M) (x : A) (hx : x^n ∈ M) :
      Chain n (M ⊔ K⟮x⟯)

variable {n : ℕ} {M : IntermediateField K A}
lemma Chain.enlarge (h : Chain n M) {m : ℕ} (d : n ∣ m) : Chain m M := by
  induction h with
  | start => exact .start
  | step _ x hx ih =>
    obtain ⟨k,rfl⟩ := d
    exact .step ih x (by rw [pow_mul]; exact pow_mem hx _)

lemma Chain.batch (h : Chain n M) (s : Set A) (fin : s.Finite) (pow : ∀ x ∈ s, x^n ∈ M) :
    Chain n (M ⊔ adjoin K s) := by
  induction s,fin using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert x s _ _ ih =>
    rw [Set.insert_eq,adjoin_union,sup_comm K⟮x⟯,← sup_assoc]
    exact .step (ih fun y hy => pow _ (Set.mem_insert_of_mem _ hy)) x
      ((show M ≤ M ⊔ adjoin K s from le_sup_left) (pow x (Set.mem_insert _ _)))

abbrev Aut (K : Type u) (A : Type v) [Field K] [Field A] [Algebra K A] := A ≃ₐ[K] A

lemma commFix (H : Subgroup (Aut K A)) (x : A)
    (comm : ∀ σ ∈ H, ∀ τ ∈ H, σ (τ x) = τ (σ x)) :
    x ∈ fixedField ⁅H,H⁆ := by
  have incl : ⁅H,H⁆ ≤ K⟮x⟯.fixingSubgroup := by
    apply Subgroup.commutator_le.mpr
    intro σ hs τ ht
    have e := comm σ⁻¹ (H.inv_mem hs) τ⁻¹ (H.inv_mem ht)
    have fix : (⁅σ,τ⁆ : Aut K A) x = x := by
      rw [commutatorElement_def]
      change σ (τ (σ.symm (τ.symm x))) = x
      change σ.symm (τ.symm x) = τ.symm (σ.symm x) at e
      rw [e,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
    apply (mem_fixingSubgroup_iff _ _).mpr
    intro y hy
    induction hy using adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.mp hy]; exact fix
    | algebraMap => exact AlgEquiv.commutes _ _
    | add _ _ _ _ h k => rw [map_add,h,k]
    | mul _ _ _ _ h k => rw [map_mul,h,k]
    | inv _ _ h => rw [map_inv₀,h]
  exact adjoin_simple_le_iff.mp ((le_fixedField_iff_le_fixingSubgroup _ _).mpr incl)

lemma scale [NeZero n] {ζ : A} (hz : IsPrimitiveRoot ζ n)
    (x : A) (σ : Aut K A) (h : σ (x^n) = x^n) : ∃ k : ℕ, σ x = ζ^k*x := by
  by_cases e : x = 0
  · exact ⟨0,by simp [e]⟩
  have eq : (σ x/x)^n = 1 := by rw [div_pow,← map_pow,h,div_self (pow_ne_zero _ e)]
  obtain ⟨k,_,hk⟩ := hz.eq_pow_of_pow_eq_one eq
  exact ⟨k,(div_eq_iff e).mp hk.symm⟩

lemma radicalFix [NeZero n] {ζ : A} (hz : IsPrimitiveRoot ζ n)
    (H : Subgroup (Aut K A)) (x : A) (h : ζ ∈ fixedField H)
    (p : x^n ∈ fixedField H) : x ∈ fixedField ⁅H,H⁆ := by
  apply commFix
  intro σ hs τ ht
  obtain ⟨i,hi⟩ := scale hz x σ ((mem_fixedField_iff _ _).mp p σ hs)
  obtain ⟨j,hj⟩ := scale hz x τ ((mem_fixedField_iff _ _).mp p τ ht)
  have f := (mem_fixedField_iff _ _).mp h
  rw [hi,hj,map_mul,map_mul,map_pow,map_pow,f σ hs,f τ ht,hi,hj]
  ring

variable [CharZero K] [IsAlgClosure K A]
lemma normalTower [NeZero n] {ζ : A} (hz : IsPrimitiveRoot ζ n) (h : Chain n M) :
    ∃ N : IntermediateField K A, M ≤ N ∧ ζ ∈ N ∧ Chain n N ∧ Normal K N ∧
      ∃ k, N ≤ fixedField (Subgroup.derivedSeries (Aut K A) k) := by
  induction h with
  | start =>
    have pow (σ : Aut K A) : ∃ i : ℕ, ζ^i = σ ζ := by
      obtain ⟨i,_,e⟩ := hz.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow,hz.pow_eq_one,map_one])
      exact ⟨i,e⟩
    refine ⟨K⟮ζ⟯,bot_le,mem_adjoin_simple_self _ _,?_,?_,1,?_⟩
    · simpa using Chain.step (K := K) (n := n) .start ζ (by rw [hz.pow_eq_one]; exact one_mem _)
    · apply normal_iff_forall_map_le'.mpr
      intro σ
      obtain ⟨i,e⟩ := pow σ
      rw [adjoin_map,Set.image_singleton,adjoin_simple_le_iff]
      exact e ▸ pow_mem (mem_adjoin_simple_self K ζ) i
    · rw [Subgroup.derivedSeries_succ,adjoin_simple_le_iff]
      apply commFix
      intro σ _ τ _
      obtain ⟨i,hi⟩ := pow σ
      obtain ⟨j,hj⟩ := pow τ
      rw [← hi,← hj,map_pow,map_pow,← hi,← hj,← pow_mul,← pow_mul,mul_comm]
  | @step M h x hx ih =>
    obtain ⟨N,le,z,tower,norm,k,hk⟩ := ih
    let s := Set.range fun σ : Aut K A => σ x
    have fin : s.Finite := by
      apply (minpoly K x).rootSet_finite A |>.subset
      rintro _ ⟨σ,rfl⟩
      exact mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
        by rw [aeval_algHom_apply,minpoly.aeval,map_zero]⟩
    have powers : ∀ y ∈ s, y^n ∈ N := by
      rintro _ ⟨σ,rfl⟩
      rw [← map_pow]
      exact (normal_iff_forall_map_le'.mp norm σ) ⟨_,le hx,rfl⟩
    refine ⟨N ⊔ adjoin K s,sup_le_sup le (adjoin_simple_le_iff.mpr
      (subset_adjoin K s ⟨1,rfl⟩)),(show N ≤ N ⊔ adjoin K s from le_sup_left) z,tower.batch s fin powers,?_,k+1,?_⟩
    · apply normal_iff_forall_map_le'.mpr
      intro σ
      rw [IntermediateField.map_sup,adjoin_map]
      refine sup_le_sup (normal_iff_forall_map_le'.mp norm σ) (adjoin.mono _ _ _ ?_)
      rintro _ ⟨_,⟨τ,rfl⟩,rfl⟩
      exact ⟨σ*τ,rfl⟩
    · refine sup_le (hk.trans (fixedField_le (Subgroup.derivedSeries_antitone _ (Nat.le_succ k)))) ?_
      rw [Subgroup.derivedSeries_succ]
      exact adjoin_le_iff.mpr fun y hy => radicalFix hz _ y (hk z) (hk (powers _ hy))

lemma forward (L : IntermediateField K A) [Normal K L] [NeZero n]
    (tower : Chain n M) (le : L ≤ M) : Group.IsSolvable (L ≃ₐ[K] L) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : NeZero (n : A) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  obtain ⟨ζ,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A n
  obtain ⟨N,inc,_,_,_,k,hk⟩ := normalTower hz tower
  refine ⟨k,eq_bot_iff.mpr ?_⟩
  apply le_trans (Subgroup.derivedSeries_le_map_derivedSeries
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) A) k)
  rintro _ ⟨σ,hσ,rfl⟩
  apply Subgroup.mem_bot.mpr
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [AlgEquiv.restrictNormalHom_apply]
  exact (mem_fixedField_iff _ _).mp (hk (inc (le x.property))) σ hσ

lemma primeStep (G : Type*) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ H : Subgroup G, ∃ _ : H.Normal, Nat.Prime (Nat.card (G ⧸ H)) := by
  obtain ⟨H,co,le⟩ := (eq_top_or_exists_le_coatom (commutator G)).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have hn : H.Normal := Subgroup.commutator_top_left_le_iff.mp
    ((Subgroup.commutator_mono le_rfl le_top).trans le)
  have := Group.isSimpleGroup_of_isCoatom co
  have : IsMulCommutative (G ⧸ H) :=
    .of_comm (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance)
  exact ⟨H,hn,Group.is_simple_iff_prime_card.mp inferInstance⟩

lemma rootsFor {B : Type*} [Field B] [NeZero n] {ζ : B} (hz : IsPrimitiveRoot ζ n)
    {d : ℕ} (hd : 0 < d) (dvd : d ∣ n) : (primitiveRoots d B).Nonempty := by
  obtain ⟨m,e⟩ := dvd
  have mn : m ≠ 0 := by intro h; rw [h,mul_zero] at e; exact NeZero.ne n e
  have t := hz.pow_of_dvd mn (show m ∣ n by rw [e]; exact dvd_mul_left _ _)
  rw [e,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero mn)] at t
  exact ⟨_,(mem_primitiveRoots hd).mpr t⟩

-- Follow the fixed fields of a subnormal series with prime cyclic factors.
omit [CharZero K] [IsAlgClosure K A] in
lemma descend [NeZero n] {E : Type v} [Field E] (f : E →+* A)
    (d : ℕ) (B : Type v) [Field B] [Algebra B E] [FiniteDimensional B E] [IsGalois B E]
    [Group.IsSolvable (Aut B E)] (eq : finrank B E = d) (dvd : d ∣ n)
    (ζ : B) (hz : IsPrimitiveRoot ζ n) (M : IntermediateField K A)
    (t : Chain n M) (base : ∀ b : B, f (algebraMap B E b) ∈ M) :
    ∃ N : IntermediateField K A, Chain n N ∧ ∀ x, f x ∈ N := by
  induction d using Nat.strong_induction_on generalizing B M with
  | ind d ih =>
    subst d
    rcases subsingleton_or_nontrivial (Aut B E) with sub|nt
    · have one : finrank B E = 1 := by rw [← IsGalois.card_aut_eq_finrank]; exact Nat.card_unique
      refine ⟨M,t,fun x => ?_⟩
      obtain ⟨b,rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp one).2 x
      exact base b
    obtain ⟨H,hn,prime⟩ := primeStep (Aut B E)
    let C := fixedField H
    have card : Nat.card (Aut B C) = Nat.card (Aut B E ⧸ H) :=
      Nat.card_congr (IsGalois.normalAutEquivQuotient H).symm.toEquiv
    have pr : Nat.Prime (finrank B C) := by
      rw [← IsGalois.card_aut_eq_finrank,card]; exact prime
    have : Fact (Nat.Prime (finrank B C)) := ⟨pr⟩
    have : IsCyclic (Aut B C) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank B C)
    have mul := finrank_mul_finrank B C E
    have fac : finrank B C ∣ n := dvd_trans ⟨_,mul.symm⟩ dvd
    obtain ⟨a,⟨b,hb⟩,gen⟩ := exists_root_adjoin_eq_top_of_isCyclic B C
      (rootsFor hz pr.pos fac)
    let g := f.comp (algebraMap C E)
    have gb (y : B) : g (algebraMap B C y) ∈ M := by
      rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]; exact base y
    have rad : g a ^ n ∈ M := by
      obtain ⟨m,hm⟩ := fac
      rw [hm,pow_mul,← map_pow,← hb]; exact pow_mem (gb _) _
    let P := M ⊔ K⟮g a⟯
    have lift (y : C) : g y ∈ P := by
      have hy : y ∈ B⟮a⟯ := gen.symm ▸ mem_top
      induction hy using adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.mp hx]
        exact (show K⟮g a⟯ ≤ P from le_sup_right) (mem_adjoin_simple_self _ _)
      | algebraMap x => exact (show M ≤ P from le_sup_left) (gb x)
      | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
      | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k
      | inv _ _ h => rw [map_inv₀]; exact inv_mem h
    have small : finrank C E < finrank B E := by
      rw [← mul]; exact lt_mul_of_one_lt_left finrank_pos pr.one_lt
    have sv : Group.IsSolvable (Aut C E) :=
      Group.isSolvable_of_surjective (f := (subgroupEquivAlgEquiv H).toMonoidHom)
        (subgroupEquivAlgEquiv H).surjective
    have remn : finrank C E ∣ n := dvd_trans ⟨finrank B C,by rw [mul_comm,mul]⟩ dvd
    exact ih _ small C rfl remn (algebraMap B C ζ)
      (hz.map_of_injective (algebraMap B C).injective) P (.step t _ rad) lift

lemma reverse (L : IntermediateField K A) [Normal K L] [FiniteDimensional K L]
    [Group.IsSolvable (Aut K L)] :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ M : IntermediateField K A, Chain n M ∧ L ≤ M := by
  let n := Nat.card (Aut K L)
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have : NeZero n := ⟨hn⟩
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : NeZero (n : A) := ⟨Nat.cast_ne_zero.mpr hn⟩
  obtain ⟨ζ,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A n
  let B := K⟮ζ⟯
  have init : Chain n B := by
    simpa [B] using Chain.step (K := K) (n := n) .start ζ (by rw [hz.pow_eq_one]; exact one_mem _)
  have nb : Normal K B := by
    apply normal_iff_forall_map_le'.mpr
    intro σ
    obtain ⟨i,_,e⟩ := hz.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow,hz.pow_eq_one,map_one])
    unfold B
    rw [adjoin_map,Set.image_singleton,adjoin_simple_le_iff]
    exact e ▸ pow_mem (mem_adjoin_simple_self K ζ) i
  have fb : FiniteDimensional K B := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  let E := L ⊔ B
  have le : L ≤ E := le_sup_left
  have be : B ≤ E := le_sup_right
  let := (inclusion le).toAlgebra
  let := (inclusion be).toAlgebra
  have : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K E := by unfold E; infer_instance
  have : Normal K E := by unfold E; infer_instance
  have : IsGalois K E := ⟨⟩
  have : IsGalois B E := IsGalois.tower_top_of_isGalois K B E
  have : FiniteDimensional B E := FiniteDimensional.right K B E
  let ρ := restrictRestrictAlgEquivMapHom K L B E
  have inj : Function.Injective ρ := by
    intro σ τ eq
    let s := σ.restrictScalars K
    let t := τ.restrictScalars K
    have e : s.toAlgHom = t.toAlgHom := by
      apply adjoin_algHom_ext K (s := (L : Set A) ∪ (B : Set A))
      intro a ha
      rcases ha with h|h
      · let y : L := ⟨a,h⟩
        have rel : s.restrictNormal L y = t.restrictNormal L y := DFunLike.congr_fun eq y
        exact (s.restrictNormal_commutes L y).symm.trans
          ((congrArg (algebraMap L E) rel).trans (t.restrictNormal_commutes L y))
      · exact (σ.commutes (⟨a,h⟩ : B)).trans (τ.commutes (⟨a,h⟩ : B)).symm
    exact AlgEquiv.ext fun a => DFunLike.congr_fun e a
  have : Group.IsSolvable (Aut B E) := Group.isSolvable_of_isSolvable_injective (f := ρ) inj
  have dvd : finrank B E ∣ n := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact Subgroup.card_dvd_of_injective ρ inj
  let z : B := ⟨ζ,mem_adjoin_simple_self _ _⟩
  have prim : IsPrimitiveRoot z n := (IsPrimitiveRoot.map_iff_of_injective B.val.injective).mp hz
  obtain ⟨N,tower,all⟩ := descend E.val.toRingHom _ B rfl dvd z prim B init (fun b => b.property)
  exact ⟨n,hn,N,tower,fun a ha => all ⟨a,le ha⟩⟩

-- Arbitrary positive exponents in the original definition.
inductive Tower : IntermediateField K A → Prop
  | start : Tower ⊥
  | step {M : IntermediateField K A} (h : Tower M) (x : A) (m : ℕ) (hm : m ≠ 0)
      (hx : x^m ∈ M) : Tower (M ⊔ K⟮x⟯)

omit [CharZero K] [IsAlgClosure K A] in
lemma common (h : Tower M) : ∃ n, n ≠ 0 ∧ Chain n M := by
  induction h with
  | start => exact ⟨1,one_ne_zero,.start⟩
  | step _ x m hm hx ih =>
    obtain ⟨n,hn,t⟩ := ih
    exact ⟨n*m,mul_ne_zero hn hm,.step (t.enlarge (dvd_mul_right _ _)) x
      (by rw [mul_comm,pow_mul]; exact pow_mem hx _)⟩

/-- fld.galois.radicals.proof. Realize the splitting field and all finite towers inside an algebraic closure. -/
theorem radicals (f : K[X]) (_nonconstant : 0 < f.degree) (L : IntermediateField K A)
    [IsSplittingField K L f] :
    (∃ M : IntermediateField K A, Tower M ∧ L ≤ M) ↔ Group.IsSolvable (Aut K L) := by
  have := IsSplittingField.finiteDimensional L f
  have := Normal.of_isSplittingField (F := K) (E := L) f
  constructor
  · rintro ⟨M,t,le⟩
    obtain ⟨n,hn,c⟩ := common t
    have : NeZero n := ⟨hn⟩
    exact forward L c le
  · intro h
    obtain ⟨n,hn,M,c,le⟩ := reverse L
    refine ⟨M,?_,le⟩
    clear le
    induction c with
    | start => exact .start
    | step _ x hx ih => exact .step ih x n hn hx
