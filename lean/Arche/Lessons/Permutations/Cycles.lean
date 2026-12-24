import Mathlib

open scoped Pointwise MatrixGroups

namespace Arche.Lessons.Permutations.Cycles

section

open Equiv

section PermutationBasics

variable {X Y : Type*}

theorem cyclesCompositeInverseBothWays (σ τ : Perm X) :
    (σ*τ)*(τ⁻¹*σ⁻¹)=1 ∧ (τ⁻¹*σ⁻¹)*(σ*τ)=1 := by
  constructor <;> apply Equiv.ext <;> intro x
  · change σ (τ (τ.symm (σ.symm x)))=x
    rw [τ.apply_symm_apply,σ.apply_symm_apply]
  · change τ.symm (σ.symm (σ (τ x)))=x
    rw [σ.symm_apply_apply,τ.symm_apply_apply]

theorem cyclesPermutationAxioms (σ τ ρ : Perm X) :
    (σ*τ)*ρ=σ*(τ*ρ) ∧ 1*σ=σ ∧ σ*1=σ ∧ σ⁻¹ * σ=1 ∧ σ*σ⁻¹=1 := by
  refine ⟨Equiv.ext (fun _ => rfl),Equiv.ext (fun _ => rfl),Equiv.ext (fun _ => rfl),
    Equiv.ext (fun x => σ.symm_apply_apply x),Equiv.ext (fun x => σ.apply_symm_apply x)⟩

theorem cyclesEmptyHasOnlyIdentity [IsEmpty X] (σ : Perm X) : σ=1 :=
  Equiv.ext (fun x => isEmptyElim x)

def cyclesRelabelPermutation (f : X ≃ Y) : Perm X ≃* Perm Y where
  toFun g := (f.symm.trans g).trans f
  invFun g := (f.trans g).trans f.symm
  left_inv σ := Equiv.ext fun x => by
    change f.symm (f (σ (f.symm (f x))))=σ x
    rw [f.symm_apply_apply,f.symm_apply_apply]
  right_inv σ := Equiv.ext fun x => by
    change f (f.symm (σ (f (f.symm x))))=σ x
    rw [f.apply_symm_apply,f.apply_symm_apply]
  map_mul' σ τ := Equiv.ext fun x => by
    change f (σ (τ (f.symm x)))=f (σ (f.symm (f (τ (f.symm x)))))
    rw [f.symm_apply_apply]

theorem cyclesRelabelPermutationAtImage (f : X ≃ Y) (σ : Perm X) (x : X) :
    cyclesRelabelPermutation f σ (f x)=f (σ x) := by
  change f (σ (f.symm (f x)))=_
  rw [f.symm_apply_apply]

def cyclesMovedSet (σ : Perm X) : Set X := {x | σ x≠x}

theorem cyclesPermutationPreservesMoved (σ : Perm X) {x : X}
    (moved : x ∈ cyclesMovedSet σ) : σ x ∈ cyclesMovedSet σ :=
  fun fixed => moved (σ.injective fixed)

private theorem cyclesDisjointFix {σ τ : Perm X}
    (separate : Disjoint (cyclesMovedSet σ) (cyclesMovedSet τ))
    {x : X} (moved : x ∈ cyclesMovedSet σ) : τ x=x := by
  by_contra ht
  exact Set.disjoint_left.mp separate moved ht

/-- Proof A tests the two possible moves and the common fixed-point case pointwise. -/
theorem cyclesCommuteByPointwise (σ τ : Perm X)
    (separate : Disjoint (cyclesMovedSet σ) (cyclesMovedSet τ)) :
    σ*τ=τ*σ ∧ cyclesMovedSet (σ*τ)=cyclesMovedSet σ ∪ cyclesMovedSet τ := by
  classical
  have atPoint (x : X) : (σ*τ) x=(τ*σ) x ∧
      ((σ*τ) x≠x ↔ σ x≠x ∨ τ x≠x) := by
    by_cases hσ : σ x=x
    · by_cases hτ : τ x=x
      · simp only [Equiv.Perm.mul_apply,hσ,hτ,ne_self_iff_false,or_false,iff_self, and_self]
      · have fixed := cyclesDisjointFix separate.symm (cyclesPermutationPreservesMoved τ hτ)
        simp only [Equiv.Perm.mul_apply,hσ,fixed,ne_self_iff_false,false_or,iff_self,and_self]
    · have hτ := cyclesDisjointFix separate hσ
      have fixed := cyclesDisjointFix separate (cyclesPermutationPreservesMoved σ hσ)
      simp only [Equiv.Perm.mul_apply,hτ,fixed,ne_self_iff_false,or_false,iff_self,and_self]
  exact ⟨Equiv.ext (fun x => (atPoint x).1),Set.ext (fun x => (atPoint x).2)⟩

/-- Proof B shows that the second permutation leaves the relabelled action unchanged. -/
theorem cyclesCommuteByRelabelling (σ τ : Perm X)
    (separate : Disjoint (cyclesMovedSet σ) (cyclesMovedSet τ)) : τ*σ=σ*τ := by
  classical
  have conj : cyclesRelabelPermutation (τ : X ≃ X) σ=σ := by
    apply Equiv.ext
    intro y
    obtain ⟨x,rfl⟩ := τ.surjective y
    rw [cyclesRelabelPermutationAtImage]
    by_cases move : σ x=x
    · have preserved : σ (τ x)=τ x := by
        by_contra h
        have fixes := cyclesDisjointFix separate h
        have hp : τ x=x := τ.injective fixes
        exact h (by rw [hp,move])
      rw [move,preserved]
    · have fixX := cyclesDisjointFix separate move
      have fixImg := cyclesDisjointFix separate (cyclesPermutationPreservesMoved σ move)
      rw [fixImg,fixX]
  have equality : τ*σ*τ⁻¹=σ := conj
  exact (mul_inv_eq_iff_eq_mul).mp equality

theorem cyclesSharedPointTranspositionsDoNotCommute [DecidableEq X] (x y z : X)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    Equiv.swap x y * Equiv.swap x z ≠ Equiv.swap x z * Equiv.swap x y := by
  intro he
  have value := congrArg (fun σ : Perm X => σ x) he
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne xz.symm yz.symm,
    Equiv.swap_apply_of_ne_of_ne xy.symm yz] at value
  exact yz value.symm

end PermutationBasics

end

section

open Equiv

section Factorial

variable {X : Type*}

noncomputable def cyclesOneLineNotation [Finite X] : Perm X ≃ (X ↪ X) where
  toFun := Equiv.toEmbedding
  invFun f := Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  left_inv _ := Equiv.ext (fun _ => rfl)
  right_inv _ := Function.Embedding.ext (fun _ => rfl)

/-- Proof A counts injective image lists by the descending factorial of available images. -/
theorem cyclesCardBySuccessiveImages [Fintype X] [DecidableEq X] : Fintype.card (Perm X) = (Fintype.card X).factorial := by
  classical
  rw [Fintype.card_congr cyclesOneLineNotation, Fintype.card_embedding_eq, Nat.descFactorial_self]

private def cyclesPointStabiliser (p : X) : Subgroup (Perm X) where
  carrier := {g | g p=p}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by
    change g (h p)=p
    change g p=p at hg
    change h p=p at hh
    rw [hh,hg]
  inv_mem' {g} hg := by
    change g.symm p=p
    apply g.injective
    rw [g.apply_symm_apply]
    exact hg.symm

def cyclesRestrictAtLast {T : Type*} :
    cyclesPointStabiliser (none : Option T) ≃* Perm T where
  toFun g := g.val.removeNone
  invFun g := ⟨g.optionCongr,rfl⟩
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    cases x with
    | none => exact g.property.symm
    | some x =>
      obtain ⟨y,hy⟩ : ∃ y, g.val (some x)=some y := by
        cases he : g.val (some x) with
        | none =>
          have eq : g.val (some x)=g.val none := he.trans g.property.symm
          cases g.val.injective eq
        | some y => exact ⟨y,rfl⟩
      exact g.val.removeNone_some ⟨y,hy⟩
  right_inv := Equiv.removeNone_optionCongr
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Option.some_injective
    have occurs (p : cyclesPointStabiliser (none : Option T)) (x : T) :
        ∃ y, p.val (some x)=some y := by
      cases he : p.val (some x) with
      | none =>
        have eq : p.val (some x)=p.val none := he.trans p.property.symm
        cases p.val.injective eq
      | some y => exact ⟨y,rfl⟩
    rw [(g*h).val.removeNone_some (occurs (g*h) x),Equiv.Perm.mul_apply,
      g.val.removeNone_some (occurs g (h.val.removeNone x)),h.val.removeNone_some (occurs h x)]
    rfl

theorem cyclesCosetExactlyEvaluationFiber (p : X) (σ τ : Perm X) :
    (τ⁻¹*σ) ∈ cyclesPointStabiliser p ↔ σ p=τ p := by
  change τ.symm (σ p)=p ↔ σ p=τ p
  constructor
  · intro h
    exact (τ.apply_symm_apply (σ p)).symm.trans (congrArg τ h)
  · intro h
    rw [h,τ.symm_apply_apply]

noncomputable def cyclesCosetsOfStabiliser (p : X) : (Perm X ⧸ cyclesPointStabiliser p) ≃ X := by
  classical
  let eval : (Perm X ⧸ cyclesPointStabiliser p) → X :=
    Quotient.lift (fun g : Perm X => g p) fun a b eq =>
      ((cyclesCosetExactlyEvaluationFiber p b a).mp (QuotientGroup.leftRel_apply.mp eq)).symm
  refine Equiv.ofBijective eval ⟨?_,?_⟩
  · intro a b eq
    revert eq
    refine Quotient.inductionOn₂ a b ?_
    intro u v he
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr
      ((cyclesCosetExactlyEvaluationFiber p v u).mpr he.symm))
  · intro q
    exact ⟨QuotientGroup.mk (Equiv.swap p q),Equiv.swap_apply_left p q⟩

/-- Proof B restricts the point stabiliser, labels its cosets by the final point's image,
and applies the subgroup index formula before taking the induction step. -/
theorem cyclesCardOptionByStabiliser (T : Type*) [Finite T] :
    Nat.card (Perm (Option T)) = (Nat.card T + 1) * Nat.card (Perm T) := by
  let P := cyclesPointStabiliser (none : Option T)
  have sizeP : Nat.card P = Nat.card (Perm T) := Nat.card_congr cyclesRestrictAtLast.toEquiv
  have idx : P.index=Nat.card (Option T) := Nat.card_congr (cyclesCosetsOfStabiliser none)
  let : Fintype T := Fintype.ofFinite T
  rw [← P.index_mul_card,idx,sizeP,Nat.card_eq_fintype_card (α := Option T),
    Fintype.card_option,Nat.card_eq_fintype_card (α := T)]

theorem cyclesCardFinByStabiliser (n : ℕ) : Nat.card (Perm (Fin n))=n.factorial := by
  induction n with
  | zero => rw [Nat.card_unique,Nat.factorial_zero]
  | succ n ih =>
    let e := cyclesRelabelPermutation (finSuccEquiv' (Fin.last n))
    rw [Nat.card_congr e.toEquiv,cyclesCardOptionByStabiliser,Nat.card_fin,ih,Nat.factorial_succ]

theorem cyclesSymmetricOrderAnyFiniteSet [Finite X] :
    Nat.card (Perm X)=(Nat.card X).factorial := by
  classical
  let : Fintype X := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact cyclesCardBySuccessiveImages

theorem cyclesSymmetricGroupAbelianExactlyAtMostTwo [Finite X] :
    (∀ a b : Perm X, a*b=b*a) ↔ Nat.card X≤2 := by
  classical
  constructor
  · intro comm
    by_contra! h
    rw [← Set.ncard_univ,Set.two_lt_ncard_iff] at h
    obtain ⟨x,y,z,_,_,_,xy,xz,yz⟩ := h
    exact cyclesSharedPointTranspositionsDoNotCommute x y z xy xz yz (comm _ _)
  · intro h a b
    have card : Nat.card (Perm X)≤2 :=
      (cyclesSymmetricOrderAnyFiniteSet (X := X)).le.trans
        ((Nat.factorial_le h).trans (show (2 : ℕ).factorial ≤ 2 from by decide))
    by_cases ha : a=1
    · rw [ha,one_mul,mul_one]
    · by_cases hb : b=1
      · rw [hb,one_mul,mul_one]
      · by_cases eq : a=b
        · rw [eq]
        · exfalso
          have big : 2<Nat.card (Perm X) := by
            rw [← Set.ncard_univ,Set.two_lt_ncard_iff]
            exact ⟨1,a,b,Set.mem_univ _,Set.mem_univ _,Set.mem_univ _,Ne.symm ha,Ne.symm hb,eq⟩
          omega

end Factorial

end

section

open Equiv

section Period

variable {X : Type*} (σ : Perm X) (x : X)

theorem cyclesOrbitRelationIsEquivalence : Equivalence σ.SameCycle := by
  refine ⟨fun y => ⟨0,rfl⟩,?_,?_⟩
  · intro y z h
    obtain ⟨i,hi⟩ := h
    refine ⟨-i,?_⟩
    rw [zpow_neg,← hi]
    exact (σ^i).symm_apply_apply y
  · intro y z t hy hz
    obtain ⟨i,hi⟩ := hy
    obtain ⟨j,hj⟩ := hz
    refine ⟨j+i,?_⟩
    rw [zpow_add,Equiv.Perm.mul_apply,hi,hj]

private theorem cyclesCancelEqualIterates (i j : ℤ)
    (same : (σ^i) x=(σ^j) x) : (σ^(j-i)) x=x := by
  rw [show j-i= -i+j by omega,zpow_add,Equiv.Perm.mul_apply,← same,zpow_neg]
  exact (σ^i).symm_apply_apply x

theorem cyclesIteratesNoReturnAreDistinct
    (stays : ¬∃ n : ℕ, 0<n ∧ (σ^n) x=x) :
    Function.Injective (fun i : ℤ => (σ^i) x) := by
  have strictly {i j : ℤ} (lt : i<j) (same : (σ^i) x=(σ^j) x) : False := by
    have d := cyclesCancelEqualIterates σ x i j same
    have he : (((j-i).toNat : ℕ) : ℤ)=j-i := Int.toNat_of_nonneg (by omega)
    rw [← he,zpow_natCast] at d
    exact stays ⟨_,by omega,d⟩
  intro i j he
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (strictly lt he).elim
  · exact eq
  · exact (strictly gt he.symm).elim

noncomputable def cyclesLeastReturn (returns : ∃ n : ℕ, 0<n ∧ (σ^n) x=x) : ℕ := by
  classical
  exact Nat.find returns

theorem cyclesLeastReturnSpec (returns : ∃ n : ℕ, 0<n ∧ (σ^n) x=x) :
    0<cyclesLeastReturn σ x returns ∧ (σ^(cyclesLeastReturn σ x returns)) x=x := by
  classical
  exact Nat.find_spec returns

theorem cyclesFirstPeriodDistinct (returns : ∃ n : ℕ, 0<n ∧ (σ^n) x=x) :
    Function.Injective (fun i : Fin (cyclesLeastReturn σ x returns) => (σ^i.val) x) := by
  classical
  have contradictionOfOrder (i j : Fin (cyclesLeastReturn σ x returns))
      (lt : i.val<j.val) (eq : (σ^i.val) x=(σ^j.val) x) : False := by
    have d := cyclesCancelEqualIterates σ x (i.val : ℤ) (j.val : ℤ)
      (by simpa only [zpow_natCast] using eq)
    rw [← Int.natCast_sub lt.le,zpow_natCast] at d
    exact Nat.find_min returns (show j.val-i.val<cyclesLeastReturn σ x returns by omega)
      ⟨by omega,d⟩
  intro i j he
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · exact (contradictionOfOrder i j lt he).elim
  · exact Fin.ext eq
  · exact (contradictionOfOrder j i gt he.symm).elim

theorem cyclesReduceExponentByRemainder (returns : ∃ n : ℕ, 0<n ∧ (σ^n) x=x) (k : ℤ) :
    let m : ℤ := cyclesLeastReturn σ x returns
    (σ^k) x=(σ^(k%m)) x := by
  intro m
  have fixed : σ^m ∈ MulAction.stabilizer (Perm X) x := by
    change (σ^m) x=x
    dsimp [m]
    rw [zpow_natCast]
    exact (cyclesLeastReturnSpec σ x returns).2
  have mult : (σ^(m*(k/m))) x=x := by
    rw [zpow_mul]
    exact (MulAction.stabilizer (Perm X) x).zpow_mem fixed _
  calc
    (σ^k) x=(σ^(k%m+m*(k/m))) x :=
      congrArg (fun a : ℤ => (σ^a) x) (Int.emod_add_mul_ediv k m).symm
    _=(σ^(k%m)) x := by rw [zpow_add,Equiv.Perm.mul_apply,mult]

noncomputable def cyclesOrbitPeriodCoordinates (returns : ∃ n : ℕ, 0<n ∧ (σ^n) x=x) :
    Fin (cyclesLeastReturn σ x returns) ≃ {y : X // σ.SameCycle x y} := by
  let f (i : Fin (cyclesLeastReturn σ x returns)) :
      {y : X // σ.SameCycle x y} := ⟨(σ^i.val) x,⟨i.val,by rw [zpow_natCast]⟩⟩
  refine Equiv.ofBijective f ⟨fun i j he => cyclesFirstPeriodDistinct σ x returns
    (congrArg Subtype.val he),?_⟩
  rintro ⟨y,⟨k,rfl⟩⟩
  let m := cyclesLeastReturn σ x returns
  have mpos : 0 < (m : ℤ) := by exact_mod_cast (cyclesLeastReturnSpec σ x returns).1
  let r := k%(m : ℤ)
  have nonneg : 0≤r := Int.emod_nonneg _ (ne_of_gt mpos)
  have under : r<(m : ℤ) := Int.emod_lt_of_pos _ mpos
  have he : (r.toNat : ℤ)=r := Int.toNat_of_nonneg nonneg
  have bound : r.toNat < m := by exact_mod_cast (he ▸ under)
  refine ⟨⟨r.toNat,bound⟩,Subtype.ext ?_⟩
  change (σ^r.toNat) x=(σ^k) x
  rw [← zpow_natCast,he]
  exact (cyclesReduceExponentByRemainder σ x returns k).symm

theorem cyclesReturnExponentsExactlyMultiples (returns : ∃ n : ℕ, 0<n ∧ (σ^n) x=x) (k : ℤ) :
    (σ^k) x=x ↔ (cyclesLeastReturn σ x returns : ℤ)∣k := by
  let m := cyclesLeastReturn σ x returns
  have pos := (cyclesLeastReturnSpec σ x returns).1
  have mpos : 0 < (m : ℤ) := by exact_mod_cast pos
  let r := k % (m : ℤ)
  have he : (r.toNat : ℤ)=r := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt mpos))
  have small : r.toNat < m := by
    have under : r<(m : ℤ) := Int.emod_lt_of_pos _ mpos
    exact_mod_cast (he ▸ under)
  have reduces := cyclesReduceExponentByRemainder σ x returns k
  change (σ^k) x=(σ^r) x at reduces
  rw [reduces, Int.dvd_iff_emod_eq_zero]
  change (σ^r) x=x ↔ r=0
  constructor
  · intro hx
    have same : (σ^r.toNat) x=(σ^(0 : ℕ)) x := by rw [← zpow_natCast,he,hx,pow_zero]; rfl
    have eq := cyclesFirstPeriodDistinct σ x returns (a₁ := ⟨r.toNat,small⟩) (a₂ := ⟨0,pos⟩) same
    have n : r.toNat=0 := congrArg Fin.val eq
    exact he.symm.trans (by rw [n,Nat.cast_zero])
  · intro eq
    rw [eq,zpow_zero]
    rfl

theorem cyclesMapsOrbitOntoItself (y : X) :
    σ.SameCycle x (σ y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i-1,?_⟩
    rw [sub_eq_add_neg,add_comm,zpow_add,Equiv.Perm.mul_apply,zpow_neg_one,hi]
    exact σ.symm_apply_apply y
  · rintro ⟨i,rfl⟩
    exact ⟨1+i,by rw [zpow_add,zpow_one,Equiv.Perm.mul_apply]⟩

theorem cyclesRotateFiniteOrbitCoordinates (returns : ∃ n : ℕ, 0 < n ∧ (σ ^ n) x = x)
    (i : ℕ) (hi : i < cyclesLeastReturn σ x returns) :
    σ ((σ ^ i) x) =
      if i + 1 < cyclesLeastReturn σ x returns then (σ ^ (i + 1)) x else x := by
  have advance : σ ((σ ^ i) x) = (σ ^ (i + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
  rw [advance]
  split_ifs with next
  · rfl
  · have last : i + 1 = cyclesLeastReturn σ x returns := by omega
    rw [last]
    exact (cyclesLeastReturnSpec σ x returns).2

theorem cyclesSingletonOrbitIffFixed :
    {y : X | σ.SameCycle x y} = {x} ↔ σ x = x := by
  constructor
  · intro hs
    have hm : σ x ∈ {y : X | σ.SameCycle x y} := ⟨1, by rw [zpow_one]⟩
    rwa [hs, Set.mem_singleton_iff] at hm
  · intro fixed
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      have h : σ ∈ MulAction.stabilizer (Perm X) x := fixed
      exact (MulAction.stabilizer (Perm X) x).zpow_mem h k
    · intro hy
      change y = x at hy
      subst y
      exact (cyclesOrbitRelationIsEquivalence σ).refl x

theorem cyclesFiniteSetHasPositiveReturn [Finite X] :
    ∃ n : ℕ, 0<n ∧ (σ^n) x=x := by
  by_contra h
  have e := Finite.of_injective _ (cyclesIteratesNoReturnAreDistinct σ x h)
  exact Infinite.not_finite e

end Period

end

section

open Equiv Equiv.Perm

section Decomposition

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
private theorem cyclesListFixesPoint (L : List (Perm X)) (x : X)
    (fixes : ∀ c ∈ L, c x=x) : L.prod x=x := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.prod_cons,Equiv.Perm.mul_apply,ih,fixes c List.mem_cons_self]
    exact fun d hd => fixes d (List.mem_cons_of_mem _ hd)

private theorem cyclesOfDistinctOrbitsDisjoint {σ : Perm X} {x y : X}
    (nx : σ x≠x) (ny : σ y≠y) (distinct : σ.cycleOf x≠σ.cycleOf y) :
    (σ.cycleOf x).Disjoint (σ.cycleOf y) := by
  rw [Equiv.Perm.disjoint_iff_eq_or_eq]
  intro z
  by_contra! h
  have zx := (mem_supportFinset_cycleOf_iff' nx).mp (mem_supportFinset_iff.mpr h.1)
  have zy := (mem_supportFinset_cycleOf_iff' ny).mp (mem_supportFinset_iff.mpr h.2)
  exact distinct ((zx.trans zy.symm).cycleOf_eq)

noncomputable def cyclesOrbitFactors (σ : Perm X) : Finset (Perm X) :=
  σ.supportFinset.image σ.cycleOf

theorem cyclesOrbitFactors_areDistinctDisjoint (σ : Perm X) :
    (cyclesOrbitFactors σ : Set (Perm X)).Pairwise Equiv.Perm.Disjoint := by
  intro a ha b hb hb'
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  exact cyclesOfDistinctOrbitsDisjoint (mem_supportFinset_iff.mp hx) (mem_supportFinset_iff.mp hy) hb'

/-- Proof A enumerates each nontrivial orbit once and evaluates the resulting product. -/
theorem cyclesDecompositionFromOrbitFactors (σ : Perm X) :
    ∃ L : List (Perm X), L.toFinset=cyclesOrbitFactors σ ∧ L.prod=σ ∧
      (∀ c ∈ L, c.IsCycle) ∧ L.Pairwise Equiv.Perm.Disjoint := by
  classical
  let L := (cyclesOrbitFactors σ).toList
  have nodup : L.Nodup := Finset.nodup_toList _
  have mem (c : Perm X) : c ∈ L ↔ c ∈ cyclesOrbitFactors σ := Finset.mem_toList
  have dj : L.Pairwise Equiv.Perm.Disjoint := by
    refine (List.pairwise_iff_getElem).mpr (?_)
    intro i j hi hj lt
    exact cyclesOrbitFactors_areDistinctDisjoint σ
      ((mem _).mp (List.getElem_mem hi)) ((mem _).mp (List.getElem_mem hj))
      (fun he => (ne_of_lt lt) (nodup.getElem_inj_iff.mp he))
  refine ⟨L,?_,?_,?_,dj⟩
  · ext c
    exact List.mem_toFinset.trans (mem c)
  · apply Equiv.ext
    intro x
    by_cases h : σ x=x
    · have hfix : ∀ c ∈ L, c x=x := by
        intro c hc
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ((mem _).mp hc)
        rw [cycleOf_apply]
        split_ifs <;> first | exact h | rfl
      exact (cyclesListFixesPoint L x hfix).trans h.symm
    · have hc : σ.cycleOf x ∈ L := (mem _).mpr (Finset.mem_image.mpr ⟨x,mem_supportFinset_iff.mpr h,rfl⟩)
      have moves : x ∈ (σ.cycleOf x).supportFinset := mem_supportFinset_iff.mpr (by rwa [cycleOf_apply_self])
      exact (eq_on_supportFinset_mem_disjoint hc dj x moves).symm.trans (cycleOf_apply_self σ x)
  · intro c hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ((mem _).mp hc)
    exact isCycle_cycleOf σ (mem_supportFinset_iff.mp hx)

theorem cyclesFactorSupportIsOrbit {c σ : Perm X} (cycle : c.IsCycle) (x : X) (moved : c x≠x)
    (agree : ∀ y, c y≠y → c y=σ y) :
    (c.supportFinset : Set X)={y | σ.SameCycle x y} := by
  have eachPow (m : ℕ) : (σ^m) x=(c^m) x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
      have h : c ((c^m) x) ≠ (c^m) x := by
        intro bad
        apply moved
        apply (c^m).injective
        have hcomm := Commute.pow_right (Commute.refl c) m
        rw [← Equiv.Perm.mul_apply,← hcomm.eq,Equiv.Perm.mul_apply]
        exact bad
      exact (agree _ h).symm
  ext y
  have rew (g : Perm X) : g.SameCycle x y ↔ ∃ m : ℕ, (g^m) x=y :=
    ⟨fun h => let ⟨i,_,_,e⟩ := h.exists_pow_eq; ⟨i,e⟩,fun ⟨m,hm⟩ => ⟨m,by rwa [zpow_natCast]⟩⟩
  change y∈c.supportFinset ↔ σ.SameCycle x y
  rw [mem_supportFinset_iff, ← (isCycle_iff_sameCycle moved).mp cycle, rew c, rew σ]
  simp only [eachPow]

theorem cyclesAnyDisjointFactorsAreOrbitFactors (σ : Perm X) (L : List (Perm X))
    (product : L.prod=σ) (cyclic : ∀ c ∈ L, c.IsCycle) (dj : L.Pairwise Equiv.Perm.Disjoint) :
    L.toFinset=cyclesOrbitFactors σ := by
  ext c
  rw [List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨x,hx,_⟩ := cyclic c h
    have agree (y : X) (my : c y≠y) : c y=σ y :=
      product ▸ eq_on_supportFinset_mem_disjoint h dj y (mem_supportFinset_iff.mpr my)
    have same := cyclesFactorSupportIsOrbit (cyclic c h) x hx agree
    have σx : σ x≠x := (agree x hx) ▸ hx
    refine Finset.mem_image.mpr ⟨x,mem_supportFinset_iff.mpr σx,?_⟩
    apply Equiv.ext
    intro y
    by_cases m : c y≠y
    · exact ((Set.ext_iff.mp same) y |>.mp (mem_supportFinset_iff.mpr m)).cycleOf_apply.trans (agree y m).symm
    · have exterior : ¬σ.SameCycle x y := by
        intro hy
        exact m (mem_supportFinset_iff.mp ((Set.ext_iff.mp same y).mpr hy))
      exact (cycleOf_apply_of_not_sameCycle exterior).trans (not_ne_iff.mp m).symm
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    have hx' : x∈L.prod.supportFinset := product ▸ hx
    obtain ⟨d,hd,hdx⟩ := exists_mem_supportFinset_of_mem_supportFinset_prod hx'
    have agree (y : X) (my : d y≠y) : d y=σ y :=
      product ▸ eq_on_supportFinset_mem_disjoint hd dj y (mem_supportFinset_iff.mpr my)
    have same := cyclesFactorSupportIsOrbit (cyclic d hd) x (mem_supportFinset_iff.mp hdx) agree
    have equiv : σ.cycleOf x=d := by
      apply Equiv.ext
      intro y
      by_cases orbit : σ.SameCycle x y
      · exact orbit.cycleOf_apply.trans (agree y (mem_supportFinset_iff.mp ((Set.ext_iff.mp same y).mpr orbit))).symm
      · rw [cycleOf_apply_of_not_sameCycle orbit]
        exact (notMem_supportFinset_iff.mp (fun dy => orbit ((Set.ext_iff.mp same y).mp dy))).symm
    rwa [equiv]

theorem cyclesRemoveAnOrbit (σ : Perm X) (x : X) (moved : σ x≠x) :
    let c := σ.cycleOf x
    let ρ := c⁻¹*σ
    ρ.supportFinset=σ.supportFinset \ c.supportFinset ∧
      (∀ y, σ.SameCycle x y → ρ y=y) ∧
      (∀ y, ¬σ.SameCycle x y → ρ y=σ y) := by
  intro c ρ
  have onOrbit (y : X) (belongs : σ.SameCycle x y) : ρ y=y := by
    change c.symm (σ y)=y
    rw [← belongs.cycleOf_apply]
    exact c.symm_apply_apply y
  have outside (y : X) (off : ¬σ.SameCycle x y) : ρ y=σ y := by
    change c.symm (σ y)=σ y
    apply c.injective
    rw [c.apply_symm_apply]
    exact (cycleOf_apply_of_not_sameCycle (fun h => off (sameCycle_apply_right.mp h))).symm
  refine ⟨?_,onOrbit,outside⟩
  ext y
  rw [Finset.mem_sdiff,mem_supportFinset_iff,mem_supportFinset_iff,mem_supportFinset_cycleOf_iff' moved]
  by_cases h : σ.SameCycle x y
  · simp [onOrbit y h,h]
  · simp [outside y h,h]

theorem cyclesRemoveAnOrbitKeepsOtherCycles (σ : Perm X) (x y : X)
    (off : ¬σ.SameCycle x y) :
    ((σ.cycleOf x)⁻¹*σ).cycleOf y = σ.cycleOf y := by
  let c := σ.cycleOf x
  have commute : Commute σ c⁻¹ := by
    have hc : Commute σ c := by
      apply Equiv.ext
      intro z
      change σ (c z)=c (σ z)
      by_cases orbit : σ.SameCycle x z
      · rw [orbit.cycleOf_apply,(sameCycle_apply_right.mpr orbit).cycleOf_apply]
      · rw [cycleOf_apply_of_not_sameCycle orbit,
          cycleOf_apply_of_not_sameCycle (fun h => orbit (sameCycle_apply_right.mp h))]
    exact hc.inv_right
  have fix : c⁻¹ y=y := by
    change c.symm y=y
    apply c.injective
    rw [c.apply_symm_apply,cycleOf_apply_of_not_sameCycle off]
  rw [← commute.eq]
  exact cycleOf_mul_of_apply_right_eq_self commute y fix

/-- Proof B peels off the orbit of a moved point and recurses on strictly smaller support. -/
theorem cyclesDecompositionBySupportInduction (σ : Perm X) :
    ∃ L : List (Perm X), L.prod=σ ∧ (∀ c ∈ L, c.IsCycle) ∧
      L.Pairwise Equiv.Perm.Disjoint ∧ (∀ c ∈ L, ∃ y∈σ.supportFinset, c=σ.cycleOf y) := by
  classical
  induction σ using (measure fun g : Perm X => g.supportFinset.card).wf.induction with
  | h σ ih =>
    by_cases h : σ=1
    · exact ⟨[],by simpa only [List.prod_nil] using h.symm,by simp,by simp,by simp⟩
    · obtain ⟨x,hx⟩ : ∃ x : X, σ x≠x := by
        by_contra! no
        exact h (Equiv.ext no)
      let c := σ.cycleOf x
      let ρ := c⁻¹*σ
      have removed := (cyclesRemoveAnOrbit σ x hx).1
      have xc : x∈c.supportFinset := (mem_supportFinset_cycleOf_iff' hx).mpr (SameCycle.refl σ x)
      have smaller : ρ.supportFinset.card<σ.supportFinset.card := by
        rw [removed]
        exact Finset.card_lt_card ⟨Finset.sdiff_subset,
          fun sup => (Finset.mem_sdiff.mp (sup (mem_supportFinset_iff.mpr hx))).2 xc⟩
      obtain ⟨L,prod,cyclic,dj,cameFrom⟩ := ih ρ smaller
      have supports (d : Perm X) (hd : d ∈ L) : d.supportFinset ⊆ ρ.supportFinset := by
        intro y hy
        have eq := eq_on_supportFinset_mem_disjoint hd dj y hy
        rw [prod] at eq
        exact mem_supportFinset_iff.mpr (eq ▸ mem_supportFinset_iff.mp hy)
      refine ⟨c::L,?_,?_,?_,?_⟩
      · rw [List.prod_cons,prod]
        exact mul_inv_cancel_left c σ
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | inL
        · exact isCycle_cycleOf σ hx
        · exact cyclic _ inL
      · apply List.pairwise_cons.mpr
        refine ⟨fun d hd => disjoint_iff_disjoint_supportFinset.mpr ?_,dj⟩
        apply Finset.disjoint_left.mpr
        intro y hy dy
        have yy := supports d hd dy
        rw [removed] at yy
        exact (Finset.mem_sdiff.mp yy).2 hy
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | inL
        · exact ⟨x,mem_supportFinset_iff.mpr hx,rfl⟩
        · obtain ⟨y,hy,eq⟩ := cameFrom d inL
          rw [removed,Finset.mem_sdiff,mem_supportFinset_cycleOf_iff' hx] at hy
          exact ⟨y,hy.1,eq.trans (cyclesRemoveAnOrbitKeepsOtherCycles σ x y hy.2)⟩

/-- The deletion proof of uniqueness removes the canonical orbit cycle from both
lists, cancels it, then applies the induction hypothesis to the smaller support. -/
theorem cyclesUniquenessByPeeling (σ : Perm X) (L R : List (Perm X))
    (pL : L.prod=σ) (pR : R.prod=σ) (cL : ∀ c ∈ L, c.IsCycle) (cR : ∀ c ∈ R, c.IsCycle)
    (dL : L.Pairwise Equiv.Perm.Disjoint) (dR : R.Pairwise Equiv.Perm.Disjoint) :
    L.Perm R := by
  classical
  induction σ using (measure fun g : Perm X => g.supportFinset.card).wf.induction generalizing L R with
  | h σ ih =>
    by_cases id : σ=1
    · have nil (W : List (Perm X)) (pw : W.prod=σ) (cw : ∀ d ∈ W, d.IsCycle)
          (dw : W.Pairwise Equiv.Perm.Disjoint) : W=[] := by
        cases W with
        | nil => rfl
        | cons d W =>
          obtain ⟨x,moved,_⟩ := cw d List.mem_cons_self
          have he := eq_on_supportFinset_mem_disjoint List.mem_cons_self dw x (mem_supportFinset_iff.mpr moved)
          rw [pw,id] at he
          exact (moved he).elim
      rw [nil L pL cL dL,nil R pR cR dR]
    · obtain ⟨x,hx⟩ : ∃ x : X, σ x≠x := by
        by_contra! h
        exact id (Equiv.ext h)
      let c := σ.cycleOf x
      let ρ := c⁻¹*σ
      have removed := (cyclesRemoveAnOrbit σ x hx).1
      have xc : x∈c.supportFinset := (mem_supportFinset_cycleOf_iff' hx).mpr (SameCycle.refl σ x)
      have smaller : ρ.supportFinset.card<σ.supportFinset.card := by
        rw [removed]
        exact Finset.card_lt_card ⟨Finset.sdiff_subset,
          fun sup => (Finset.mem_sdiff.mp (sup (mem_supportFinset_iff.mpr hx))).2 xc⟩
      have peel (W : List (Perm X)) (pw : W.prod=σ) (cw : ∀ d ∈ W, d.IsCycle)
          (dw : W.Pairwise Equiv.Perm.Disjoint) :
          W.Perm (c :: W.erase c) ∧ (W.erase c).prod=ρ ∧
          (∀ d ∈ W.erase c, d.IsCycle) ∧ (W.erase c).Pairwise Equiv.Perm.Disjoint := by
        have can : c ∈ W := by
          apply List.mem_toFinset.mp
          rw [cyclesAnyDisjointFactorsAreOrbitFactors σ W pw cw dw]
          exact Finset.mem_image.mpr ⟨x,mem_supportFinset_iff.mpr hx,rfl⟩
        have rearrange : (c :: W.erase c).Perm W :=
          List.cons_perm_iff_perm_erase.mpr ⟨can,List.Perm.refl _⟩
        have tail := (List.pairwise_cons.mp ((rearrange.pairwise_iff Equiv.Perm.Disjoint.symm).2 dw)).2
        have p := disjoint_prod_perm dw rearrange.symm
        rw [pw,List.prod_cons] at p
        refine ⟨rearrange.symm,?_,fun d hd => cw d (List.mem_of_mem_erase hd),tail⟩
        change (W.erase c).prod=c⁻¹*σ
        rw [p,inv_mul_cancel_left]
      obtain ⟨pl,rl,cl,dl⟩ := peel L pL cL dL
      obtain ⟨pr,rr,cr,dr⟩ := peel R pR cR dR
      exact pl.trans ((ih ρ smaller _ _ rl rr cl cr dl dr).cons c |>.trans pr.symm)

end Decomposition

end

section

open Equiv Equiv.Perm

section Reflections

variable {X : Type*} [Fintype X] [DecidableEq X]

private def cyclesModuloReflection (m : ℕ) (b : ZMod m) : Perm (ZMod m) where
  toFun i := b-i
  invFun i := b-i
  left_inv i := sub_sub_cancel b i
  right_inv i := sub_sub_cancel b i

private theorem cyclesModuloReflectionSquare (m : ℕ) (b : ZMod m) :
    cyclesModuloReflection m b ^ 2=1 := by
  apply Equiv.ext
  intro i
  rw [pow_two]
  exact (cyclesModuloReflection m b).left_inv i

private theorem cyclesModuloReflectionProduct (m : ℕ) (i : ZMod m) :
    (cyclesModuloReflection m 1 * cyclesModuloReflection m 0) i=i+1 := by
  change 1-(0-i)=i+1
  abel

private theorem cyclesResidueCoordinateValue (m : ℕ) [NeZero m] (i : ZMod m) :
    ((ZMod.finEquiv m).symm i).val=i.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

/-- In a single orbit's residue coordinates the two maps are i ↦ −i and i ↦ 1−i. -/
theorem cyclesTwoReflectionsOnOneCycle (c : Perm X) (cyclic : c.IsCycle) :
    ∃ s t : Perm X, s^2=1 ∧ t^2=1 ∧ t*s=c ∧
      s.supportFinset⊆c.supportFinset ∧ t.supportFinset⊆c.supportFinset := by
  classical
  obtain ⟨x,moved,fromX⟩ := cyclic
  let returns := cyclesFiniteSetHasPositiveReturn c x
  let m := cyclesLeastReturn c x returns
  have pos := (cyclesLeastReturnSpec c x returns).1
  let : NeZero m := ⟨pos.ne'⟩
  let e := (ZMod.finEquiv m).symm.toEquiv.trans (cyclesOrbitPeriodCoordinates c x returns)
  let s' := cyclesRelabelPermutation e (cyclesModuloReflection m 0)
  let t' := cyclesRelabelPermutation e (cyclesModuloReflection m 1)
  let s := Equiv.Perm.ofSubtype s'
  let t := Equiv.Perm.ofSubtype t'
  have ss : s^2=1 := by
    change Equiv.Perm.ofSubtype s'^2=1
    rw [← map_pow]
    change Equiv.Perm.ofSubtype (cyclesRelabelPermutation e (cyclesModuloReflection m 0)^2)=1
    rw [← map_pow, cyclesModuloReflectionSquare,map_one,map_one]
  have tt : t^2=1 := by
    change Equiv.Perm.ofSubtype t'^2=1
    rw [← map_pow]
    change Equiv.Perm.ofSubtype (cyclesRelabelPermutation e (cyclesModuloReflection m 1)^2)=1
    rw [← map_pow, cyclesModuloReflectionSquare,map_one,map_one]
  have orbit : ∀ i : ℤ, (e (i : ZMod m)).val=(c^i) x := by
    intro i
    change (c^(((ZMod.finEquiv m).symm (i : ZMod m)).val)) x=(c^i) x
    rw [cyclesResidueCoordinateValue]
    rw [← zpow_natCast,ZMod.val_intCast]
    exact (cyclesReduceExponentByRemainder c x returns i).symm
  have product : t*s=c := by
    apply Equiv.ext
    intro y
    by_cases inCycle : c.SameCycle x y
    · obtain ⟨i,hi⟩ := inCycle
      have hy : y=(e (i : ZMod m)).val := hi.symm.trans (orbit i).symm
      rw [hy]
      calc
        (t*s) (e (i : ZMod m)).val =
            (cyclesRelabelPermutation e (cyclesModuloReflection m 1 * cyclesModuloReflection m 0)
              (e (i : ZMod m))).val := by
          change (Equiv.Perm.ofSubtype t' * Equiv.Perm.ofSubtype s') _ = _
          rw [← map_mul,ofSubtype_apply_coe, map_mul]
        _ = (e ((i : ZMod m)+1)).val := by
          rw [cyclesRelabelPermutationAtImage,cyclesModuloReflectionProduct]
        _ = c (e (i : ZMod m)).val := by
          rw [← Int.cast_one,← Int.cast_add,orbit,orbit,add_comm i 1,zpow_add,zpow_one,Equiv.Perm.mul_apply]
    · have hfixed : c y=y := by
        by_contra h
        exact inCycle (fromX h)
      rw [Equiv.Perm.mul_apply,show s y=y from ofSubtype_apply_of_not_mem s' inCycle,
        show t y=y from ofSubtype_apply_of_not_mem t' inCycle, hfixed]
  have contained (p : Perm {y // c.SameCycle x y}) :
      (Equiv.Perm.ofSubtype p).supportFinset⊆c.supportFinset := by
    intro y hy
    apply mem_supportFinset_iff.mpr
    intro h
    have exc : ¬c.SameCycle x y := by
      intro belong
      obtain ⟨i,hi⟩ := belong
      have inv : (c^(-i)) y=x := by
        rw [← hi,zpow_neg]
        exact (c^i).symm_apply_apply x
      have fixed : c ((c^(-i)) y)=(c^(-i)) y := by
        have commute := (Commute.refl c).zpow_right (-i)
        rw [← Equiv.Perm.mul_apply,commute.eq,Equiv.Perm.mul_apply,h]
      exact moved (inv ▸ fixed)
    exact (mem_supportFinset_iff.mp hy) (ofSubtype_apply_of_not_mem p exc)
  exact ⟨s,t,ss,tt,product,contained s',contained t'⟩

private theorem cyclesTwoReflectionsOnList (L : List (Perm X)) (cyclic : ∀ c ∈ L, c.IsCycle)
    (dj : L.Pairwise Equiv.Perm.Disjoint) :
    ∃ s t : Perm X, s^2=1 ∧ t^2=1 ∧ t*s=L.prod ∧
      s.supportFinset⊆L.prod.supportFinset ∧ t.supportFinset⊆L.prod.supportFinset := by
  induction L with
  | nil => exact ⟨1,1,by simp,by simp,by simp,subset_rfl,subset_rfl⟩
  | cons c L ih =>
    obtain ⟨s,t,ss,tt,st,hs,ht⟩ := cyclesTwoReflectionsOnOneCycle c (cyclic c List.mem_cons_self)
    obtain ⟨s',t',ss',tt',st',hs',ht'⟩ := ih
      (fun a ha => cyclic a (List.mem_cons_of_mem _ ha)) (List.pairwise_cons.mp dj).2
    have separate : c.Disjoint L.prod := disjoint_prod_right _ (List.pairwise_cons.mp dj).1
    have sep (a b : Perm X) (ha : a.supportFinset⊆c.supportFinset) (hb : b.supportFinset⊆L.prod.supportFinset) :
        a.Disjoint b :=
      disjoint_iff_disjoint_supportFinset.mpr (separate.disjoint_supportFinset.mono ha hb)
    have scomm := (sep s s' hs hs').commute
    have tcomm := (sep t t' ht ht').commute
    have middle := (sep s t' hs ht').commute
    refine ⟨s*s',t*t',?_,?_,?_,?_,?_⟩
    · rw [scomm.mul_pow,ss,ss',mul_one]
    · rw [tcomm.mul_pow,tt,tt',mul_one]
    · rw [List.prod_cons,← st,← st']
      simp only [mul_assoc]
      rw [← mul_assoc t' s s', ← middle.eq, mul_assoc]
    · rw [List.prod_cons,separate.supportFinset_mul]
      exact (supportFinset_mul_subset s s').trans (Finset.union_subset_union hs hs')
    · rw [List.prod_cons,separate.supportFinset_mul]
      exact (supportFinset_mul_subset t t').trans (Finset.union_subset_union ht ht')

theorem cyclesEveryPermutationTwoInvolutions (σ : Perm X) :
    ∃ s t : Perm X, s^2=1 ∧ t^2=1 ∧ t*s=σ := by
  obtain ⟨L,prod,cyclic,dj,_⟩ := cyclesDecompositionBySupportInduction σ
  obtain ⟨s,t,ss,tt,st,_,_⟩ := cyclesTwoReflectionsOnList L cyclic dj
  exact ⟨s,t,ss,tt,st.trans prod⟩

theorem cyclesExercise21FiveCycle :
    let s : Perm (Fin 5) := Equiv.swap 1 4*Equiv.swap 2 3
    let t : Perm (Fin 5) := Equiv.swap 0 1*Equiv.swap 2 4
    s^2=1 ∧ t^2=1 ∧ t*s=([0,1,2,3,4] : List (Fin 5)).formPerm ∧
      (∀ i : Fin 5, (t*s) i=![1,2,3,4,0] i) := by
  decide

end Reflections

end

section

open Equiv

def cyclesEmptyAndOnePointSymmetricIso : Perm (Fin 0) ≃* Perm (Fin 1) where
  toFun := fun _ => 1
  invFun := fun _ => 1
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _
  map_mul' := fun _ _ => (one_mul 1).symm

private theorem cyclesFactorialStrictAfterOne (n m : ℕ) (pos : 1 ≤ n) (hm : n < m) :
    n.factorial < m.factorial := by
  calc
    n.factorial < (n+1)*n.factorial := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < n + 1 by omega) (Nat.factorial_pos n)
    _=(n+1).factorial := (Nat.factorial_succ n).symm
    _ ≤ m.factorial := Nat.factorial_le hm

theorem cyclesNonemptyFiniteSymmetricIsoForcesSameCard
    {X Y : Type*} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (e : Perm X ≃* Perm Y) : Nat.card X=Nat.card Y := by
  have he := Nat.card_congr e.toEquiv
  rw [Nat.card_perm,Nat.card_perm] at he
  rcases lt_trichotomy (Nat.card X) (Nat.card Y) with h | h | h
  · exact (ne_of_lt (cyclesFactorialStrictAfterOne _ _ Nat.card_pos h) he).elim
  · exact h
  · exact (ne_of_lt (cyclesFactorialStrictAfterOne _ _ Nat.card_pos h) he.symm).elim

section OneLineEight

private def cyclesEx23FirstWord : Perm (Fin 8) where
  toFun := ![5,3,2,1,7,0,6,4]
  invFun := ![5,3,2,1,7,0,6,4]
  left_inv := by decide
  right_inv := by decide

private def cyclesEx23SecondWord : Perm (Fin 8) where
  toFun := ![4,5,0,6,7,3,1,2]
  invFun := ![2,6,7,5,0,1,3,4]
  left_inv := by decide
  right_inv := by decide

theorem cyclesExercise23FirstWord :
    cyclesEx23FirstWord=([0,5] : List (Fin 8)).formPerm *
      ([1,3] : List (Fin 8)).formPerm * ([4,7] : List (Fin 8)).formPerm ∧
    cyclesEx23FirstWord 2=2 ∧ cyclesEx23FirstWord 6=6 := by decide

theorem cyclesExercise23SecondWord :
    cyclesEx23SecondWord=([0,4,7,2] : List (Fin 8)).formPerm * ([1,5,3,6] : List (Fin 8)).formPerm :=
  by decide

end OneLineEight

section TwoPermutations

private def cyclesEx23Sigma : Perm (Fin 5) where
  toFun := ![3,0,4,1,2]
  invFun := ![1,3,4,0,2]
  left_inv := by decide
  right_inv := by decide

private def cyclesEx23Tau : Perm (Fin 5) where
  toFun := ![2,0,3,4,1]
  invFun := ![1,4,0,2,3]
  left_inv := by decide
  right_inv := by decide

theorem cyclesExercise23FiveWords :
    cyclesEx23Sigma=([0,3,1] : List (Fin 5)).formPerm*([2,4] : List (Fin 5)).formPerm ∧
    cyclesEx23Tau=([0,2,3,4,1] : List (Fin 5)).formPerm := by decide

theorem cyclesExercise23FivePowers :
    cyclesEx23Sigma^2=([0,1,3] : List (Fin 5)).formPerm ∧
    cyclesEx23Sigma^3=([2,4] : List (Fin 5)).formPerm := by
  let a := ([0,3,1] : List (Fin 5)).formPerm
  let b := ([2,4] : List (Fin 5)).formPerm
  have commute : Commute a b := by
    change a * b = b * a
    decide
  have ha₂ : a^2=([0,1,3] : List (Fin 5)).formPerm := by decide
  have ha₃ : a^3=1 := by decide
  have hb₂ : b^2=1 := by decide
  have hb₃ : b^3=b := by rw [pow_succ,hb₂,one_mul]
  have hab : cyclesEx23Sigma = a * b := cyclesExercise23FiveWords.1
  constructor
  · rw [hab, commute.mul_pow, ha₂, hb₂, mul_one]
  · rw [hab, commute.mul_pow, ha₃, hb₃, one_mul]

theorem cyclesExercise23FiveProducts :
    cyclesEx23Sigma * cyclesEx23Tau =
      ([0,4] : List (Fin 5)).formPerm * ([1,3,2] : List (Fin 5)).formPerm ∧
    cyclesEx23Tau * cyclesEx23Sigma =
      ([0,4,3] : List (Fin 5)).formPerm * ([1,2] : List (Fin 5)).formPerm ∧
    (cyclesEx23Sigma * cyclesEx23Tau) 4 = 0 ∧
    (cyclesEx23Tau * cyclesEx23Sigma) 4 = 3 := by decide

end TwoPermutations

end

section

section NamedFiniteCycleExamples

open Equiv.Perm

private abbrev cycleWord {n : ℕ} (entries : List (Fin n)) : Equiv.Perm (Fin n) := entries.formPerm

/-- Labels 1 through n in the lesson are represented by indices 0 through n-1. -/
theorem cyclesNamedSixPointOpening :
    let p : Equiv.Perm (Fin 6) := cycleWord [0,2,5] * cycleWord [1,4] * cycleWord [3]
    (∀ i, p i=(![2,4,5,3,1,0] : Fin 6 → Fin 6) i) ∧
    p 0=2 ∧ p 2=5 ∧ p 5=0 ∧ p 1=4 ∧ p 4=1 ∧ p 3=3 := by decide

private def cyclesNamedDoubleSeven : Equiv.Perm (ZMod 7) where
  toFun x := 2*x
  invFun x := 4*x
  left_inv := by decide
  right_inv := by decide

theorem cyclesNamedDoubleSevenOpening :
    cyclesNamedDoubleSeven = ([1,2,4] : List (ZMod 7)).formPerm *
      ([3,6,5] : List (ZMod 7)).formPerm * ([0] : List (ZMod 7)).formPerm ∧
    cyclesNamedDoubleSeven 0=0 ∧
    cyclesNamedDoubleSeven 1=2 ∧ cyclesNamedDoubleSeven 2=4 ∧ cyclesNamedDoubleSeven 4=1 ∧
    cyclesNamedDoubleSeven 3=6 ∧ cyclesNamedDoubleSeven 6=5 ∧ cyclesNamedDoubleSeven 5=3 := by decide

theorem cyclesNamedFourPointProducts :
    let a : Equiv.Perm (Fin 4) := cycleWord [0,1,2]
    let b : Equiv.Perm (Fin 4) := cycleWord [1,2,3]
    a*b = cycleWord [0,1]*cycleWord [2,3] ∧ b*a=cycleWord [0,2]*cycleWord [1,3] ∧ a*b≠b*a := by decide

theorem cyclesNamedFourPointProductSteps :
    let a : Equiv.Perm (Fin 4) := cycleWord [0,1,2]
    let b : Equiv.Perm (Fin 4) := cycleWord [1,2,3]
    b 0 = 0 ∧ a 0 = 1 ∧ b 1 = 2 ∧ a 2 = 0 ∧
    b 2 = 3 ∧ a 3 = 3 ∧ b 3 = 1 ∧ a 1 = 2 := by decide

theorem cyclesNamedSixPointProducts :
    let a : Equiv.Perm (Fin 6) := cycleWord [0,4,2]
    let b : Equiv.Perm (Fin 6) := cycleWord [4,1,5]
    (a*b) 4=1 ∧ (a*b) 5=2 ∧ (a*b) 0=4 ∧ (a*b) 1=5 ∧ (a*b) 2=0 ∧ (a*b) 3=3 ∧
      a*b=cycleWord [0,4,1,5,2] := by decide

theorem cyclesNamedSixPointProductSteps :
    let a : Equiv.Perm (Fin 6) := cycleWord [0,4,2]
    let b : Equiv.Perm (Fin 6) := cycleWord [4,1,5]
    b 4 = 1 ∧ a 1 = 1 ∧ b 5 = 4 ∧ a 4 = 2 ∧ b 0 = 0 ∧ a 0 = 4 := by decide

theorem cyclesNamedSecondSixPointTable :
    let p : Equiv.Perm (Fin 6) := cycleWord [0,4,5]*cycleWord [1,3]
    (∀ i, p i=(![4,3,2,1,5,0] : Fin 6 → Fin 6) i) ∧
      p = cycleWord [0,4,5]*cycleWord [1,3]*cycleWord [2] := by decide

theorem cyclesNamedFivePointTwoWords :
    let a : Equiv.Perm (Fin 5) := cycleWord [0,1,2]
    let b : Equiv.Perm (Fin 5) := cycleWord [0,1,3]
    let c : Equiv.Perm (Fin 5) := cycleWord [3,1,4]
    let d : Equiv.Perm (Fin 5) := cycleWord [2,4,0]
    let e : Equiv.Perm (Fin 5) := cycleWord [2,4,3]
    let f : Equiv.Perm (Fin 5) := cycleWord [3,4,1]
    a*b*c=cycleWord [0,2]*cycleWord [1,4] ∧ d*e*f=cycleWord [0,2]*cycleWord [1,4] ∧
      c*b*a=cycleWord [0,1,2,4,3] ∧ f*e*d=cycleWord [0,1,3,2,4] ∧ c*b*a≠f*e*d := by decide

theorem cyclesNamedFivePointTwoWordSteps :
    let a : Equiv.Perm (Fin 5) := cycleWord [0,1,2]
    let b : Equiv.Perm (Fin 5) := cycleWord [0,1,3]
    let c : Equiv.Perm (Fin 5) := cycleWord [3,1,4]
    let d : Equiv.Perm (Fin 5) := cycleWord [2,4,0]
    let e : Equiv.Perm (Fin 5) := cycleWord [2,4,3]
    let f : Equiv.Perm (Fin 5) := cycleWord [3,4,1]
    (∀ i, c i = (![0,4,2,1,3] : Fin 5 → Fin 5) i ∧
      b (c i) = (![1,4,2,3,0] : Fin 5 → Fin 5) i ∧
      a (b (c i)) = (![2,4,0,3,1] : Fin 5 → Fin 5) i) ∧
    (∀ i, f i = (![0,3,2,4,1] : Fin 5 → Fin 5) i ∧
      e (f i) = (![0,2,4,3,1] : Fin 5 → Fin 5) i ∧
      d (e (f i)) = (![2,4,0,3,1] : Fin 5 → Fin 5) i) := by decide

theorem cyclesNamedSpellingAndOneLine :
    (cycleWord [0,1,2] : Equiv.Perm (Fin 3))=cycleWord [1,2,0] ∧
    (cycleWord [0,1,2] : Equiv.Perm (Fin 3))=cycleWord [2,0,1] ∧
    (cycleWord [0,1,2] : Equiv.Perm (Fin 3))≠cycleWord [0,2,1] ∧
    (∀ i, (cycleWord [0,2,1] : Equiv.Perm (Fin 3)) i=(![2,0,1] : Fin 3 → Fin 3) i) ∧
    (cycleWord [2,0,1] : Equiv.Perm (Fin 3))≠cycleWord [0,2,1] := by decide

theorem cyclesNamedDisjointInverse :
    ((cycleWord [0,2,4] : Equiv.Perm (Fin 5))*cycleWord [1,3])⁻¹=
      cycleWord [0,4,2]*cycleWord [1,3] := by
  rw [mul_inv_rev,← List.formPerm_reverse,← List.formPerm_reverse]
  decide

private def cyclesNamedOutShuffle : Equiv.Perm (Fin 8) :=
  cycleWord [1,2,4]*cycleWord [3,6,5]

theorem cyclesNamedOutShuffleTable :
    (∀ j, cyclesNamedOutShuffle⁻¹ j=(![0,4,1,5,2,6,3,7] : Fin 8 → Fin 8) j) ∧
    (∀ i : Fin 8, (cyclesNamedOutShuffle i).val = (if i.val≤3 then 2*i.val else 2*(i.val-4)+1)) ∧
    (∀ i : Fin 8, i.val≤6 → (cyclesNamedOutShuffle i).val=2*i.val%7) ∧
    cyclesNamedOutShuffle 7=7 ∧
    cyclesNamedOutShuffle^3=1 ∧ (∀ i : Fin 8, 1 ≤ i.val → i.val ≤ 6 →
      cyclesNamedOutShuffle i≠i ∧ (cyclesNamedOutShuffle^2) i≠i) := by decide

theorem cyclesNamedOutShuffleFirstReturn : orderOf cyclesNamedOutShuffle=3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a : Equiv.Perm (Fin 8) := cycleWord [1,2,4]
  let b : Equiv.Perm (Fin 8) := cycleWord [3,6,5]
  have commute : Commute a b := by
    change a * b = b * a
    decide
  have third : cyclesNamedOutShuffle ^ 3 = 1 := by
    change (a * b) ^ 3 = 1
    rw [commute.mul_pow, show a ^ 3 = 1 by decide, show b ^ 3 = 1 by decide, mul_one]
  have nontrivial : cyclesNamedOutShuffle ≠ 1 := by
    intro h
    exact (cyclesNamedOutShuffleTable.2.2.2.2.2 (1 : Fin 8) (by decide) (by decide)).1
      (congrArg (fun p : Equiv.Perm (Fin 8) => p 1) h)
  exact orderOf_eq_prime third nontrivial

theorem cyclesNamedDoublingSixTable :
    (∀ i : ZMod 6, 2*i=(![0,2,4,0,2,4] : Fin 6 → ZMod 6) ⟨i.val,ZMod.val_lt i⟩) ∧
    (Finset.univ.image fun i : ZMod 6 => 2*i)={0,2,4} := by decide

theorem cyclesNamedDoublingSixTail :
    ¬ Function.Injective (fun i : ZMod 6 => 2*i) ∧
    (∀ k : ℕ, (fun i : ZMod 6 => 2*i)^[k+1] 1 = if k%2=0 then 2 else 4) := by
  refine ⟨fun inj => (by decide : (0 : ZMod 6) ≠ 3) (inj (by decide)),?_⟩
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    by_cases h : k%2=0
    · have h' : (k+1)%2≠0 := by omega
      simp only [h,h',ite_true,ite_false]
      decide
    · have h' : (k+1)%2=0 := by omega
      simp only [h,h',ite_true,ite_false]
      decide

theorem cyclesNamedTwoOverlappingTranspositions :
    let p : Equiv.Perm (Fin 3) := cycleWord [0,1]
    let q : Equiv.Perm (Fin 3) := cycleWord [1,2]
    p*q=cycleWord [0,1,2] ∧ q*p=cycleWord [0,2,1] ∧
    (p*q) 0=1 ∧ (q*p) 0=2 ∧ p 1≠1 ∧ q 1≠1 := by decide

private def cyclesNamedDoubleU : Equiv.Perm (Fin 4) := cycleWord [0,1]*cycleWord [2,3]
private def cyclesNamedDoubleV : Equiv.Perm (Fin 4) := cycleWord [0,2]*cycleWord [1,3]

theorem cyclesNamedOverlappingCommuting :
    cyclesNamedDoubleU*cyclesNamedDoubleV=cycleWord [0,3]*cycleWord [1,2] ∧
    cyclesNamedDoubleV*cyclesNamedDoubleU=cycleWord [0,3]*cycleWord [1,2] ∧
    cyclesNamedDoubleU.supportFinset=Finset.univ ∧ cyclesNamedDoubleV.supportFinset=Finset.univ ∧
    cyclesNamedDoubleU^2=1 ∧ cyclesNamedDoubleV^2=1 ∧
    cyclesNamedDoubleV*cyclesNamedDoubleU*cyclesNamedDoubleV⁻¹=cyclesNamedDoubleU := by decide

theorem cyclesNamedNeitherIsPower :
    cyclesNamedDoubleU ∉ Subgroup.zpowers cyclesNamedDoubleV ∧
    cyclesNamedDoubleV ∉ Subgroup.zpowers cyclesNamedDoubleU := by
  have twoU : orderOf cyclesNamedDoubleU=2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have twoV : orderOf cyclesNamedDoubleV=2 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  rw [mem_zpowers_iff_mem_range_orderOf,mem_zpowers_iff_mem_range_orderOf,twoU,twoV]
  decide

theorem cyclesNamedNonDisjointFactorisations :
    (cycleWord [0,1] : Equiv.Perm (Fin 3))*cycleWord [0,2]=cycleWord [0,2,1] ∧
    (cycleWord [0,2] : Equiv.Perm (Fin 3))*cycleWord [0,1]=cycleWord [0,1,2] ∧
    (cycleWord [0,1] : Equiv.Perm (Fin 3))*cycleWord [1,2]=cycleWord [0,1,2] := by decide

end NamedFiniteCycleExamples

end

section

section NamedCycleShapeTables

open Equiv.Perm Finset

private abbrev CyclesNamedS3 := Equiv.Perm (Fin 3)
private abbrev CyclesNamedS4 := Equiv.Perm (Fin 4)

private def cyclesNamedS4PairChoices : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p => p.1<p.2

private def cyclesNamedS4Transpositions : Finset CyclesNamedS4 :=
  cyclesNamedS4PairChoices.image (fun p => cycleWord [p.1,p.2])

private def cyclesNamedS4Partner (b : Fin 3) : CyclesNamedS4 :=
  ![cycleWord [0,1]*cycleWord [2,3],cycleWord [0,2]*cycleWord [1,3],cycleWord [0,3]*cycleWord [1,2]] b

private def cyclesNamedS4DoubleTranspositions : Finset CyclesNamedS4 :=
  Finset.univ.image cyclesNamedS4Partner

private def cyclesNamedS4TripleChoices : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun p => p.1<p.2.1 ∧ p.2.1<p.2.2

private def cyclesNamedS4ThreeWord (p : (Fin 4 × Fin 4 × Fin 4) × Bool) : CyclesNamedS4 :=
  if p.2 then cycleWord [p.1.1,p.1.2.1,p.1.2.2] else cycleWord [p.1.1,p.1.2.2,p.1.2.1]

private def cyclesNamedS4ThreeCycles : Finset CyclesNamedS4 :=
  (cyclesNamedS4TripleChoices.product (Finset.univ : Finset Bool)).image cyclesNamedS4ThreeWord

private def cyclesNamedS4FourWord (q : CyclesNamedS3) : CyclesNamedS4 :=
  cycleWord [0,(q 0).succ,(q 1).succ,(q 2).succ]

private def cyclesNamedS4FourCycles : Finset CyclesNamedS4 := Finset.univ.image cyclesNamedS4FourWord

theorem cyclesNamedS4ShapeCountsByChoices :
    cyclesNamedS4Transpositions.card=6 ∧ cyclesNamedS4DoubleTranspositions.card=3 ∧
    cyclesNamedS4ThreeCycles.card=8 ∧ cyclesNamedS4FourCycles.card=6 := by
  refine ⟨?_,?_,?_,?_⟩
  · have inj (a : Fin 4 × Fin 4) (ha : a ∈ cyclesNamedS4PairChoices)
        (b : Fin 4 × Fin 4) (hb : b ∈ cyclesNamedS4PairChoices)
        (eq : cycleWord [a.1,a.2]=cycleWord [b.1,b.2]) : a=b :=
      (by decide : ∀ a b : Fin 4 × Fin 4, a∈cyclesNamedS4PairChoices → b∈cyclesNamedS4PairChoices →
        cycleWord [a.1,a.2]=cycleWord [b.1,b.2] → a=b) a b ha hb eq
    rw [cyclesNamedS4Transpositions,Finset.card_image_of_injOn inj]
    decide
  · have inj : Function.Injective cyclesNamedS4Partner := by
      intro a b eq
      have h := congrArg (fun p : CyclesNamedS4 => p 0) eq
      exact (by decide : ∀ a b : Fin 3, cyclesNamedS4Partner a 0=cyclesNamedS4Partner b 0 → a=b) a b h
    rw [cyclesNamedS4DoubleTranspositions,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  · have inj (a : (Fin 4 × Fin 4 × Fin 4) × Bool) (ha : a ∈ cyclesNamedS4TripleChoices.product (Finset.univ : Finset Bool))
        (b : (Fin 4 × Fin 4 × Fin 4) × Bool) (hb : b ∈ cyclesNamedS4TripleChoices.product (Finset.univ : Finset Bool))
        (eq : cyclesNamedS4ThreeWord a=cyclesNamedS4ThreeWord b) : a=b :=
      by
        let choices := cyclesNamedS4TripleChoices.product (Finset.univ : Finset Bool)
        have restricted : ∀ a b : choices,
            cyclesNamedS4ThreeWord a.val=cyclesNamedS4ThreeWord b.val → a=b := by decide
        exact congrArg Subtype.val (restricted ⟨a,ha⟩ ⟨b,hb⟩ eq)
    rw [cyclesNamedS4ThreeCycles,Finset.card_image_of_injOn inj,Finset.product_eq_sprod,Finset.card_product]
    decide
  · have inj : Function.Injective cyclesNamedS4FourWord := by
      intro a b eq
      exact (by decide : ∀ a b : CyclesNamedS3, cyclesNamedS4FourWord a=cyclesNamedS4FourWord b → a=b) a b eq
    rw [cyclesNamedS4FourCycles,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
    decide

theorem cyclesNamedS3CompleteList :
    let rows : List CyclesNamedS3 := [1,cycleWord [0,1],cycleWord [0,2],cycleWord [1,2],
      cycleWord [0,1,2],cycleWord [0,2,1]]
    rows.Nodup ∧ rows.toFinset=Finset.univ := by decide

private def cyclesNamedS4Rows : List CyclesNamedS4 :=
  [1,
    cycleWord [0,1],cycleWord [0,2],cycleWord [0,3],cycleWord [1,2],cycleWord [1,3],cycleWord [2,3],
    cycleWord [0,1]*cycleWord [2,3],cycleWord [0,2]*cycleWord [1,3],cycleWord [0,3]*cycleWord [1,2],
    cycleWord [0,1,2],cycleWord [0,2,1],cycleWord [0,1,3],cycleWord [0,3,1],
    cycleWord [0,2,3],cycleWord [0,3,2],cycleWord [1,2,3],cycleWord [1,3,2],
    cycleWord [0,1,2,3],cycleWord [0,1,3,2],cycleWord [0,2,1,3],cycleWord [0,2,3,1],cycleWord [0,3,1,2],cycleWord [0,3,2,1]]

theorem cyclesNamedS4CompleteList :
    cyclesNamedS4Rows.Nodup ∧ cyclesNamedS4Rows.toFinset=Finset.univ ∧
    cyclesNamedS4Rows.toFinset =
      {1} ∪ cyclesNamedS4Transpositions ∪ cyclesNamedS4DoubleTranspositions ∪
        cyclesNamedS4ThreeCycles ∪ cyclesNamedS4FourCycles := by decide


theorem cyclesNamedS4RowsByCycleType (p : CyclesNamedS4) :
    (p.cycleType=∅ ↔ p=1) ∧
    (p.cycleType={2} ↔ p ∈ cyclesNamedS4Transpositions) ∧
    (p.cycleType={2,2} ↔ p ∈ cyclesNamedS4DoubleTranspositions) ∧
    (p.cycleType={3} ↔ p ∈ cyclesNamedS4ThreeCycles) ∧
    (p.cycleType={4} ↔ p ∈ cyclesNamedS4FourCycles) := by
  exact (by decide : ∀ p : CyclesNamedS4,
    (p.cycleType=∅ ↔ p=1) ∧
    (p.cycleType={2} ↔ p ∈ cyclesNamedS4Transpositions) ∧
    (p.cycleType={2,2} ↔ p ∈ cyclesNamedS4DoubleTranspositions) ∧
    (p.cycleType={3} ↔ p ∈ cyclesNamedS4ThreeCycles) ∧
    (p.cycleType={4} ↔ p ∈ cyclesNamedS4FourCycles)) p

end NamedCycleShapeTables

end

section

section NamedInfiniteCycleExamples

open Equiv.Perm

theorem cyclesNamedFiniteWordsFixOutside {X : Type*} [DecidableEq X] (words : List (List X)) {x : X}
    (outside : x∉words.flatten) : (words.map List.formPerm).prod x=x := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    have outer : x∉word := fun h => outside (List.mem_flatten.mpr ⟨word,by simp,h⟩)
    have rest : x∉words.flatten := fun h => by
      obtain ⟨w,hw,hx⟩ := List.mem_flatten.mp h
      exact outside (List.mem_flatten.mpr ⟨w,List.mem_cons_of_mem _ hw,hx⟩)
    rw [List.map_cons,List.prod_cons,mul_apply,ih rest,List.formPerm_apply_of_notMem outer]

private theorem cyclesNamedIntegerWordsCannotMoveAll (p : Equiv.Perm ℤ) (moves : ∀ x, p x≠x) :
    ¬ ∃ words : List (List ℤ), p=(words.map List.formPerm).prod := by
  rintro ⟨words,rfl⟩
  obtain ⟨i,outside⟩ := Infinite.exists_notMem_finset words.flatten.toFinset
  exact moves i (cyclesNamedFiniteWordsFixOutside words (fun h => outside (List.mem_toFinset.mpr h)))

private def cyclesNamedIntegerTranslation : Multiplicative ℤ →* Equiv.Perm ℤ where
  toFun k :=
    { toFun := fun n => n+k.toAdd
      invFun := fun n => n-k.toAdd
      left_inv := fun _ => add_sub_cancel_right _ _
      right_inv := fun _ => sub_add_cancel _ _ }
  map_one' := Equiv.ext (fun n => show n+0=n from add_zero n)
  map_mul' k l := Equiv.ext (fun n => by
    change n+(k.toAdd+l.toAdd)=n+l.toAdd+k.toAdd
    omega)

def cyclesNamedShift : Equiv.Perm ℤ := cyclesNamedIntegerTranslation (Multiplicative.ofAdd 1)

theorem cyclesNamedShiftPower (k x : ℤ) : (cyclesNamedShift^k) x=x+k := by
  rw [cyclesNamedShift,← map_zpow]
  change x+((Multiplicative.ofAdd (1 : ℤ))^k).toAdd=x+k
  rw [toAdd_zpow,zsmul_eq_mul]
  change x+k*1=x+k
  rw [mul_one]

theorem cyclesNamedShiftOneInfiniteOrbit :
    (∀ x y : ℤ, cyclesNamedShift.SameCycle x y) ∧
    (∀ k : ℕ, 0<k → ∀ x : ℤ, (cyclesNamedShift^k) x≠x) ∧
    ¬ ∃ words : List (List ℤ), cyclesNamedShift=(words.map List.formPerm).prod := by
  refine ⟨?_,?_,cyclesNamedIntegerWordsCannotMoveAll _ (fun x => by change x+1≠x; omega)⟩
  · intro x y
    exact ⟨y-x,(cyclesNamedShiftPower (y-x) x).trans (by omega)⟩
  · intro k pos x
    rw [← zpow_natCast,cyclesNamedShiftPower]
    omega

private def cyclesNamedSwapAdjacentFn (x : ℤ) : ℤ := if x%2=0 then x+1 else x-1

private theorem cyclesNamedSwapAdjacentInvolution :
    Function.Involutive cyclesNamedSwapAdjacentFn := by
  intro x
  by_cases even : x%2=0
  · have odd : (x+1)%2≠0 := by omega
    simp only [cyclesNamedSwapAdjacentFn,even,ite_true,odd,ite_false]
    omega
  · have he : (x-1)%2=0 := by omega
    simp only [cyclesNamedSwapAdjacentFn,even,ite_false,he,ite_true]
    omega

def cyclesNamedSwapAdjacent : Equiv.Perm ℤ :=
  cyclesNamedSwapAdjacentInvolution.toPerm _

theorem cyclesNamedAdjacentPairImages (j : ℤ) :
    cyclesNamedSwapAdjacent (2*j)=2*j+1 ∧ cyclesNamedSwapAdjacent (2*j+1)=2*j := by
  change cyclesNamedSwapAdjacentFn (2*j)=_ ∧ cyclesNamedSwapAdjacentFn (2*j+1)=_
  have even : (2*j)%2=0 := by omega
  have odd : (2*j+1)%2≠0 := by omega
  unfold cyclesNamedSwapAdjacentFn
  rw [ite_eq_left even,ite_eq_right odd,add_sub_cancel_right]
  exact ⟨rfl,rfl⟩

private theorem cyclesNamedAdjacentNoFixed (x : ℤ) : cyclesNamedSwapAdjacent x≠x := by
  change cyclesNamedSwapAdjacentFn x≠x
  unfold cyclesNamedSwapAdjacentFn
  split <;> omega

theorem cyclesNamedAdjacentTwoPointOrbits (x y : ℤ) :
    cyclesNamedSwapAdjacent.SameCycle x y ↔ y=x ∨ y=cyclesNamedSwapAdjacent x := by
  have square : cyclesNamedSwapAdjacent^2=1 := by
    rw [pow_two]
    exact Equiv.ext cyclesNamedSwapAdjacentInvolution
  constructor
  · rintro ⟨m,hm⟩
    rw [zpow_eq_zpow_emod' m square] at hm
    change (cyclesNamedSwapAdjacent ^ (m%2 : ℤ)) x=y at hm
    have choices : m%2=0 ∨ m%2=1 := by omega
    rcases choices with h|h
    · rw [h,zpow_zero] at hm
      exact Or.inl hm.symm
    · rw [h,zpow_one] at hm
      exact Or.inr hm.symm
  · rintro (rfl|rfl)
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩

theorem cyclesNamedAdjacentPairsAreDifferent (i j : ℤ) :
    cyclesNamedSwapAdjacent.SameCycle (2*i) (2*j) ↔ i=j := by
  rw [cyclesNamedAdjacentTwoPointOrbits,(cyclesNamedAdjacentPairImages i).1]
  omega

theorem cyclesNamedAdjacentNotFiniteWords :
    ¬ ∃ words : List (List ℤ), cyclesNamedSwapAdjacent=(words.map List.formPerm).prod :=
  cyclesNamedIntegerWordsCannotMoveAll _ cyclesNamedAdjacentNoFixed

end NamedInfiniteCycleExamples

end

section

section NamedCycleSpellings

open Equiv.Perm

private abbrev cyclesNamedSpellings {X : Type*} [DecidableEq X] (p : Equiv.Perm X) :=
  {w : List X // w.Nodup ∧ 1<w.length ∧ w.formPerm=p}

private def cyclesNamedSpellingStart {X : Type*} [DecidableEq X] (p : Equiv.Perm X)
    (w : cyclesNamedSpellings p) : {x : X // p x≠x} := by
  let h : 0<w.val.length := by have := w.property.2.1; omega
  refine ⟨w.val[0],?_⟩
  have moved : w.val.formPerm w.val[0] ≠ w.val[0] :=
    (List.formPerm_apply_mem_ne_self_iff w.val w.property.1 _ (List.getElem_mem h)).mpr
      (by have := w.property.2.1; omega)
  exact fun fixed => moved ((congrArg (fun q : Equiv.Perm X => q w.val[0]) w.property.2.2).trans fixed)

private theorem cyclesNamedSpellingStartInjective {X : Type*} [DecidableEq X] (p : Equiv.Perm X) :
    Function.Injective (cyclesNamedSpellingStart p) := by
  intro u v heads
  have starts := congrArg Subtype.val heads
  have hu : 0<u.val.length := by have := u.property.2.1; omega
  have hv : 0<v.val.length := by have := v.property.2.1; omega
  change u.val[0]=v.val[0] at starts
  have forms := u.property.2.2.trans v.property.2.2.symm
  have rotated := (List.formPerm_eq_formPerm_iff u.property.1 v.property.1).mp forms
  have length : u.val.length=v.val.length := by
    rcases rotated with rot | small
    · exact rot.perm.length_eq
    · have large := u.property.2.1
      omega
  apply Subtype.ext
  apply List.ext_getElem length
  intro i hi hj
  have left := List.formPerm_pow_apply_getElem u.val u.property.1 i 0 hu
  have right := List.formPerm_pow_apply_getElem v.val v.property.1 i 0 hv
  have L : (p^i) v.val[0]=u.val[i] := by
    simpa only [u.property.2.2,zero_add,Nat.mod_eq_of_lt hi,starts] using left
  have R : (p^i) v.val[0]=v.val[i] := by
    simpa only [v.property.2.2,zero_add,Nat.mod_eq_of_lt hj] using right
  exact L.symm.trans R

private theorem cyclesNamedSpellingStartSurjective {X : Type*} [DecidableEq X]
    (l : List X) (unique : l.Nodup) (long : 1<l.length) :
    Function.Surjective (cyclesNamedSpellingStart l.formPerm) := by
  rintro ⟨x,moved⟩
  obtain ⟨i,inBounds,value⟩ := List.getElem_of_mem (List.mem_of_formPerm_apply_ne moved)
  let r : List X := l.rotate i
  have length : r.length=l.length := List.length_rotate _ _
  let spell : cyclesNamedSpellings l.formPerm :=
    ⟨r,List.nodup_rotate.mpr unique,length.symm ▸ long,List.formPerm_rotate l unique i⟩
  refine ⟨spell,Subtype.ext ?_⟩
  have hr : 0<r.length := by omega
  change (l.rotate i)[0]'hr=x
  simpa only [List.getElem_rotate,zero_add,Nat.mod_eq_of_lt inBounds] using value

noncomputable def cyclesNamedSpellingsByStartingPoint {X : Type*} [DecidableEq X]
    (l : List X) (unique : l.Nodup) (long : 1<l.length) :
    cyclesNamedSpellings l.formPerm ≃ {x : X // l.formPerm x≠x} :=
  Equiv.ofBijective _ ⟨cyclesNamedSpellingStartInjective _,cyclesNamedSpellingStartSurjective l unique long⟩

theorem cyclesNamedNumberOfSpellings {X : Type*} [DecidableEq X]
    (l : List X) (unique : l.Nodup) (long : 1<l.length) :
    Nat.card (cyclesNamedSpellings l.formPerm)=l.length := by
  have singleton (x : X) : l≠[x] := by
    intro eq
    simp [eq] at long
  calc
    Nat.card (cyclesNamedSpellings l.formPerm) =
      Nat.card {x : X // l.formPerm x≠x} := Nat.card_congr (cyclesNamedSpellingsByStartingPoint l unique long)
    _ = l.toFinset.card := by
      change Nat.card ({x | l.formPerm x≠x} : Set X) = _
      rw [List.support_formPerm_of_nodup' l unique singleton]
      exact Nat.card_eq_finsetCard l.toFinset
    _ = l.length := List.toFinset_card_of_nodup unique

theorem cyclesNamedSingletonSpellingCount {X : Type*} [DecidableEq X] [Finite X] :
    Nat.card {w : List X // w.length=1 ∧ w.formPerm=1} = Nat.card X := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun w : X => (⟨[w],rfl,List.formPerm_singleton w⟩ :
    {w : List X // w.length=1 ∧ w.formPerm=1})) ⟨?_,?_⟩ |>.symm
  · intro a b eq
    have e : ([a] : List X)=[b] := congrArg Subtype.val eq
    simpa using e
  · rintro ⟨l,len,_⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨x,rfl⟩

end NamedCycleSpellings

end

section

section CyclesExercisesOneToFiveAndEight

open Equiv.Perm

/-- Labels 1 through n are represented by indices 0 through n-1. -/
theorem cyclesExercise01OneAndTwoLine :
    (∀ i, (cycleWord [0,3,2]*cycleWord [1,5]*cycleWord [4,6] : Equiv.Perm (Fin 7)) i =
      (![3,5,0,2,6,1,4] : Fin 7 → Fin 7) i) ∧
    (∀ i, (cycleWord [0,4,1]*cycleWord [2,6] : Equiv.Perm (Fin 7)) i =
      (![4,0,6,3,1,5,2] : Fin 7 → Fin 7) i) ∧
    (∀ i, (cycleWord [0,1,3,2] : Equiv.Perm (Fin 4)) i =
      (![1,3,0,2] : Fin 4 → Fin 4) i) ∧
    (cycleWord [1,3,0,2] : Equiv.Perm (Fin 4))=cycleWord [0,2,1,3] ∧
    (cycleWord [0,1,3,2] : Equiv.Perm (Fin 4)) 0=1 ∧
    (cycleWord [0,2,1,3] : Equiv.Perm (Fin 4)) 0=2 := by decide

private def cyclesEx02P : Equiv.Perm (Fin 5) := cycleWord [0,1,2,3]
private def cyclesEx02Q : Equiv.Perm (Fin 5) := cycleWord [1,3,4]

theorem cyclesExercise02RightAndLeftProducts :
    (∀ i, (cyclesEx02P*cyclesEx02Q) i=(![1,0,3,4,2] : Fin 5 → Fin 5) i) ∧
    (∀ i, (cyclesEx02Q*cyclesEx02P) i=(![3,2,4,0,1] : Fin 5 → Fin 5) i) ∧
    cyclesEx02P*cyclesEx02Q=cycleWord [0,1]*cycleWord [2,3,4] ∧
    cyclesEx02Q*cyclesEx02P=cycleWord [0,3]*cycleWord [1,2,4] ∧
    (∀ i, cyclesEx02Q (cyclesEx02P i)=(cycleWord [0,3]*cycleWord [1,2,4] : Equiv.Perm (Fin 5)) i) ∧
    (cycleWord [0,1]*cycleWord [0,2]*cycleWord [0,3] : Equiv.Perm (Fin 4))=cycleWord [0,3,2,1] := by decide

theorem cyclesExercise02Inverses :
    ((cycleWord [0,3,1] : Equiv.Perm (Fin 5))*cycleWord [2,4])⁻¹=cycleWord [0,1,3]*cycleWord [2,4] ∧
    (cyclesEx02P*cyclesEx02Q)⁻¹=cycleWord [0,1]*cycleWord [2,4,3] ∧
    cyclesEx02Q⁻¹*cyclesEx02P⁻¹=cycleWord [1,4,3]*cycleWord [0,3,2,1] ∧
    cyclesEx02P⁻¹*cyclesEx02Q⁻¹=cycleWord [0,3]*cycleWord [1,4,2] ∧
    cyclesEx02P⁻¹*cyclesEx02Q⁻¹≠(cyclesEx02P*cyclesEx02Q)⁻¹ := by
  refine ⟨?_,?_,by decide,by decide,by decide⟩
  · rw [mul_inv_rev,← List.formPerm_reverse,← List.formPerm_reverse]
    decide
  · rw [cyclesExercise02RightAndLeftProducts.2.2.1,mul_inv_rev,← List.formPerm_reverse,← List.formPerm_reverse]
    decide

theorem cyclesExercise03OrderError :
    let a : Equiv.Perm (Fin 3) := cycleWord [0,1]
    let b : Equiv.Perm (Fin 3) := cycleWord [1,2]
    b (a 0)=2 ∧ a (b 0)=1 ∧ (a*b) 1=2 ∧ (a*b) 2=0 ∧
    a*b=cycleWord [0,1,2] ∧ ¬ Function.Injective (![2,2,0] : Fin 3 → Fin 3) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro injective
  exact (by decide : (0 : Fin 3)≠1) (injective (by decide : (![2,2,0] : Fin 3 → Fin 3) 0=(![2,2,0] : Fin 3 → Fin 3) 1))

theorem cyclesExercise04RotationAndSingletonWitnesses :
    (cycleWord [0,2,1,3] : Equiv.Perm (Fin 4))=cycleWord [1,3,0,2] ∧
    ([0,2,1,3] : List (Fin 4)).head? ≠ ([1,3,0,2] : List (Fin 4)).head? ∧
    (cycleWord [0] : Equiv.Perm (Fin 2))=cycleWord [1] ∧ (0 : Fin 2)≠1 := by decide

private theorem cyclesEx04NotSingleton {X : Type*} (w : List X) (h : 2 ≤ w.length) (x : X) : w≠[x] := by
  rintro rfl
  simp at h

theorem cyclesExercise04EqualLongWordsRotate {X : Type*} [DecidableEq X] (a b : List X)
    (an : a.Nodup) (bn : b.Nodup) (al : 2 ≤ a.length) (bl : 2 ≤ b.length)
    (e : a.formPerm=b.formPerm) :
    ∃ j < a.length, b=a.rotate j := by
  have bpos : 0 < b.length := by omega
  have move : b.formPerm b[0]≠b[0] :=
    (List.formPerm_apply_mem_ne_self_iff b bn _ (List.getElem_mem bpos)).mpr bl
  have moveA : a.formPerm b[0]≠b[0] := fun h => move ((congrArg (fun p : Equiv.Perm X => p b[0]) e).symm.trans h)
  obtain ⟨j,hj,hstart⟩ := List.getElem_of_mem (List.mem_of_formPerm_apply_ne moveA)
  let lb : cyclesNamedSpellings a.formPerm := ⟨b,bn,by omega,e.symm⟩
  let la : cyclesNamedSpellings a.formPerm :=
    ⟨a.rotate j,List.nodup_rotate.mpr an,by simpa only [List.length_rotate] using (show 1<a.length by omega),
      List.formPerm_rotate a an j⟩
  have sameStart : cyclesNamedSpellingStart a.formPerm lb = cyclesNamedSpellingStart a.formPerm la := by
    apply Subtype.ext
    have hpos : 0 < (a.rotate j).length := by simpa using (show 0<a.length by omega)
    change b[0] = (a.rotate j)[0]'hpos
    simpa only [List.getElem_rotate,zero_add,Nat.mod_eq_of_lt hj] using hstart.symm
  exact ⟨j,hj,congrArg Subtype.val (cyclesNamedSpellingStartInjective _ sameStart)⟩

theorem cyclesExercise04SupportDeterminesLength {X : Type*} [DecidableEq X] (a b : List X)
    (an : a.Nodup) (bn : b.Nodup) (al : 2 ≤ a.length) (bl : 2 ≤ b.length)
    (e : a.formPerm=b.formPerm) : a.length=b.length := by
  have supports : (a.toFinset : Set X)=b.toFinset :=
    (List.support_formPerm_of_nodup' a an (cyclesEx04NotSingleton a al)).symm.trans
      ((congrArg cyclesMovedSet e).trans (List.support_formPerm_of_nodup' b bn (cyclesEx04NotSingleton b bl)))
  have eq : a.toFinset=b.toFinset := Finset.coe_injective supports
  rw [← List.toFinset_card_of_nodup an,← List.toFinset_card_of_nodup bn,eq]

theorem cyclesExercise05InverseSupport {X : Type*} (σ : Equiv.Perm X) :
    cyclesMovedSet σ⁻¹=cyclesMovedSet σ := by
  ext x
  apply not_congr
  change σ.symm x=x ↔ σ x=x
  constructor
  · intro h
    exact (congrArg σ h).symm.trans (σ.apply_symm_apply x)
  · intro h
    exact (congrArg σ.symm h).symm.trans (σ.symm_apply_apply x)

theorem cyclesExercise05ProductSupport {X : Type*} (σ τ : Equiv.Perm X) :
    cyclesMovedSet (σ*τ) ⊆ cyclesMovedSet σ ∪ cyclesMovedSet τ := by
  classical
  intro x moved
  change σ (τ x)≠x at moved
  by_contra no
  have hσ : σ x=x := not_not.mp (fun h => no (Or.inl h))
  have hτ : τ x=x := not_not.mp (fun h => no (Or.inr h))
  exact moved (by rw [hτ,hσ])


theorem cyclesExercise05DisjointSupportsMultiply {X : Type*} (σ τ : Equiv.Perm X)
    (disj : Disjoint (cyclesMovedSet σ) (cyclesMovedSet τ)) :
    cyclesMovedSet (σ*τ)=cyclesMovedSet σ ∪ cyclesMovedSet τ := by
  classical
  apply Set.Subset.antisymm (cyclesExercise05ProductSupport σ τ)
  intro x member
  change σ (τ x)≠x
  rcases member with moved | moved
  · have fixed : τ x=x := not_not.mp (fun h => Set.disjoint_left.mp disj moved h)
    rwa [fixed]
  · have target := cyclesPermutationPreservesMoved τ moved
    have fixed : σ (τ x)=τ x := not_not.mp (fun h => Set.disjoint_left.mp disj h target)
    rwa [fixed]

theorem cyclesExercise05DistinctSupportWitnesses :
    let a : Equiv.Perm (Fin 3) := cycleWord [0,1,2]
    let b : Equiv.Perm (Fin 3) := cycleWord [0,1]
    let σ : Equiv.Perm (Fin 5) := cycleWord [0,1]*cycleWord [2,3,4]
    a*b=cycleWord [0,2] ∧
    (a*b).supportFinset={0,2} ∧ a.supportFinset∪b.supportFinset=Finset.univ ∧
    σ^2=cycleWord [2,4,3] ∧ (σ^2).supportFinset={2,3,4} ∧ σ.supportFinset=Finset.univ := by decide

theorem cyclesExercise05PowerSupport {X : Type*} (σ : Equiv.Perm X) (k : ℕ) :
    cyclesMovedSet (σ^k) ⊆ cyclesMovedSet σ := by
  intro x moved
  change (σ^k) x≠x at moved
  change σ x≠x
  intro fixed
  apply moved
  clear moved
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',mul_apply,ih,fixed]

theorem cyclesExercise05ConjugateSupport {X : Type*} (σ τ : Equiv.Perm X) :
    cyclesMovedSet (τ*σ*τ⁻¹)=τ '' cyclesMovedSet σ := by
  ext y
  obtain ⟨x,rfl⟩ := τ.surjective y
  have applyAt : (τ*σ*τ⁻¹) (τ x)=τ (σ x) := by
    change τ (σ (τ.symm (τ x))) = _
    rw [τ.symm_apply_apply]
  constructor
  · intro moved
    exact ⟨x,fun h => moved (applyAt.trans (congrArg τ h)),rfl⟩
  · rintro ⟨z,moved,e⟩ fixed
    obtain rfl : z=x := τ.injective e
    exact moved (τ.injective (applyAt.symm.trans fixed))

private def cyclesEx08Sigma : Equiv.Perm (Fin 5) := cycleWord [0,1,2]*cycleWord [3,4]
private def cyclesEx08Tau : Equiv.Perm (Fin 5) := cycleWord [0,3]*cycleWord [1,4,2]
private def cyclesEx08Rho : Equiv.Perm (Fin 5) := cycleWord [0,1,2,3,4]

theorem cyclesExercise08SolveEachEquation (x : Equiv.Perm (Fin 5)) :
    (x*cyclesEx08Sigma=cyclesEx08Tau ↔ x=cycleWord [0,1,3,2,4]) ∧
    (cyclesEx08Sigma*x=cyclesEx08Tau ↔ x=cycleWord [0,4,1,3,2]) ∧
    (cyclesEx08Sigma*x*cyclesEx08Tau=cyclesEx08Rho ↔ x=cycleWord [0,3]*cycleWord [1,4]) := by
  have first : cyclesEx08Tau*cyclesEx08Sigma⁻¹=cycleWord [0,1,3,2,4] := by decide
  have second : cyclesEx08Sigma⁻¹*cyclesEx08Tau=cycleWord [0,4,1,3,2] := by decide
  have third : cyclesEx08Sigma⁻¹*cyclesEx08Rho*cyclesEx08Tau⁻¹=cycleWord [0,3]*cycleWord [1,4] := by decide
  rw [← first,← second,← third]
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro h
      simpa only [mul_inv_cancel_right] using congrArg (·*cyclesEx08Sigma⁻¹) h
    · intro h
      rw [h,inv_mul_cancel_right]
  · constructor
    · intro h
      simpa only [inv_mul_cancel_left] using congrArg (cyclesEx08Sigma⁻¹*·) h
    · intro h
      rw [h,mul_inv_cancel_left]
  · constructor
    · intro h
      have right : cyclesEx08Sigma*x=cyclesEx08Rho*cyclesEx08Tau⁻¹ := by
        simpa only [mul_inv_cancel_right] using congrArg (·*cyclesEx08Tau⁻¹) h
      simpa only [← mul_assoc,inv_mul_cancel,mul_one,one_mul] using congrArg (cyclesEx08Sigma⁻¹*·) right
    · intro h
      rw [h]
      group

end CyclesExercisesOneToFiveAndEight

end

section

section CyclesExerciseSeven

open Equiv.Perm
open scoped BigOperators

private abbrev cyclesEx07Words (n k : ℕ) :=
  {w : List (Fin n) // w.Nodup ∧ w.length=k}

abbrev CyclesExerciseSevenKCycles (n k : ℕ) :=
  {p : Equiv.Perm (Fin n) // p.IsCycle ∧ p.supportFinset.card=k}

private def cyclesEx07WordsAsEmbeddings (n k : ℕ) : (Fin k ↪ Fin n) ≃ cyclesEx07Words n k where
  toFun e := ⟨List.ofFn e,List.nodup_ofFn_ofInjective e.injective,List.length_ofFn⟩
  invFun w :=
    { toFun := fun i => w.val.get (i.cast w.property.2.symm)
      inj' := fun i j h => (Fin.cast_injective _)
        ((List.nodup_iff_injective_get.mp w.property.1) h) }
  left_inv e := DFunLike.ext _ _ fun i => by
    change (List.ofFn (e : Fin k → Fin n)).get (i.cast List.length_ofFn.symm)=e i
    exact List.get_ofFn _ _
  right_inv w := Subtype.ext (by
    rcases w with ⟨w,nodup,len⟩
    change List.ofFn (fun (i : Fin k) => w.get (i.cast len.symm))=w
    subst k
    exact List.ofFn_get _)

private theorem cyclesEx07WordSupport {n k : ℕ} (long : 2 ≤ k) (w : cyclesEx07Words n k) :
    w.val.formPerm.supportFinset.card=k := by
  rw [List.supportFinset_formPerm_of_nodup _ w.property.1 (cyclesEx04NotSingleton _ (w.property.2.symm ▸ long)),
    List.toFinset_card_of_nodup w.property.1,w.property.2]

private def cyclesEx07Spell (n k : ℕ) (long : 2 ≤ k) : cyclesEx07Words n k → CyclesExerciseSevenKCycles n k :=
  fun w => ⟨w.val.formPerm,List.isCycle_formPerm w.property.1 (w.property.2.symm ▸ long),
    cyclesEx07WordSupport long w⟩

private theorem cyclesEx07SpellOnto (n k : ℕ) (long : 2 ≤ k) :
    Function.Surjective (cyclesEx07Spell n k long) := by
  rintro ⟨p,hp,kp⟩
  obtain ⟨x,moved⟩ : ∃ x, p x≠x := by
    obtain ⟨x,moved,_⟩ := hp
    exact ⟨x,moved⟩
  have cycle := hp.cycleOf_eq moved
  let w := p.toList x
  have len : w.length=k := by rw [length_toList,cycle,kp]
  refine ⟨⟨w,nodup_toList p x,len⟩,Subtype.ext ?_⟩
  change (p.toList x).formPerm=p
  rw [formPerm_toList,cycle]

private def cyclesEx07FibreAsSpellings {n k : ℕ} (long : 2 ≤ k) (p : CyclesExerciseSevenKCycles n k) :
    {w // cyclesEx07Spell n k long w=p} ≃ cyclesNamedSpellings p.val where
  toFun w := ⟨w.val.val,w.val.property.1,by
    rw [w.val.property.2]
    omega,congrArg Subtype.val w.property⟩
  invFun w := by
    have length : w.val.length=k := by
      have q : w.val.formPerm.supportFinset.card=k := w.property.2.2.symm ▸ p.property.2
      rw [List.supportFinset_formPerm_of_nodup _ w.property.1
        (cyclesEx04NotSingleton _ (by have := w.property.2.1; omega)),
        List.toFinset_card_of_nodup w.property.1] at q
      exact q
    exact ⟨⟨w.val,w.property.1,length⟩,Subtype.ext w.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cyclesEx07EveryFibreHasK {n k : ℕ} (long : 2 ≤ k) (p : CyclesExerciseSevenKCycles n k) :
    Nat.card {w // cyclesEx07Spell n k long w=p}=k := by
  obtain ⟨w,rfl⟩ := cyclesEx07SpellOnto n k long p
  rw [Nat.card_congr (cyclesEx07FibreAsSpellings long _)]
  exact (cyclesNamedNumberOfSpellings w.val w.property.1 (by rw [w.property.2]; omega)).trans w.property.2

private theorem cyclesEx07MultiplyBySpellings (n k : ℕ) (long : 2 ≤ k) :
    Nat.card (CyclesExerciseSevenKCycles n k) * k = n.descFactorial k := by
  classical
  let : Finite (cyclesEx07Words n k) := Finite.of_equiv _ (cyclesEx07WordsAsEmbeddings n k)
  let : Fintype (CyclesExerciseSevenKCycles n k) := Fintype.ofFinite _
  calc
    Nat.card (CyclesExerciseSevenKCycles n k)*k =
      Nat.card (Σ p : CyclesExerciseSevenKCycles n k, {w // cyclesEx07Spell n k long w=p}) := by
        rw [Nat.card_sigma]
        simp only [cyclesEx07EveryFibreHasK long,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
        rfl
    _ = Nat.card (cyclesEx07Words n k) := Nat.card_congr (Equiv.sigmaFiberEquiv (cyclesEx07Spell n k long))
    _ = n.descFactorial k := by
      rw [← Nat.card_congr (cyclesEx07WordsAsEmbeddings n k),Nat.card_eq_fintype_card,Fintype.card_embedding_eq,
        Fintype.card_fin,Fintype.card_fin]

theorem cyclesExercise07CountBySpellings (n k : ℕ) (lo : 2 ≤ k) (hi : k ≤ n) :
    Nat.card (CyclesExerciseSevenKCycles n k) = n.factorial/(k*(n-k).factorial) ∧
    Nat.card (CyclesExerciseSevenKCycles n k) = n.choose k*(k-1).factorial := by
  have pos : 0<k := by omega
  have count := cyclesEx07MultiplyBySpellings n k lo
  constructor
  · have numerator : n.factorial=Nat.card (CyclesExerciseSevenKCycles n k)*(k*(n-k).factorial) := by
      rw [← Nat.factorial_mul_descFactorial hi,← count]
      ring
    rw [numerator,Nat.mul_div_cancel _ (Nat.mul_pos pos (Nat.factorial_pos _))]
  · have eq : n.descFactorial k = (n.choose k*(k-1).factorial)*k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,
        show k.factorial=k*(k-1).factorial by
          conv_lhs => rw [show k=(k-1)+1 by omega,Nat.factorial_succ]
          rw [show k-1+1=k by omega]]
      ring
    have final := count.trans eq
    exact mul_right_cancel₀ pos.ne' final

theorem cyclesExercise07OneCycleException (n : ℕ) (positive : 0<n) :
    (∀ p : Equiv.Perm (Fin n), (∃ i : Fin n, ([i] : List (Fin n)).formPerm=p) ↔ p=1) ∧
    Nat.card {w : List (Fin n) // w.length=1 ∧ w.formPerm=1}=n := by
  refine ⟨fun p => ?_,(cyclesNamedSingletonSpellingCount (X:=Fin n)).trans (Nat.card_fin n)⟩
  constructor
  · rintro ⟨a,rfl⟩
    exact List.formPerm_singleton a
  · rintro rfl
    exact ⟨⟨0,positive⟩,List.formPerm_singleton _⟩

theorem cyclesExercise07S5SingleCycleRows :
    Nat.card (CyclesExerciseSevenKCycles 5 2)=10 ∧ Nat.card (CyclesExerciseSevenKCycles 5 3)=20 ∧
    Nat.card (CyclesExerciseSevenKCycles 5 4)=30 ∧ Nat.card (CyclesExerciseSevenKCycles 5 5)=24 := by
  rw [(cyclesExercise07CountBySpellings 5 2 (by decide) (by decide)).1,
    (cyclesExercise07CountBySpellings 5 3 (by decide) (by decide)).1,
    (cyclesExercise07CountBySpellings 5 4 (by decide) (by decide)).1,
    (cyclesExercise07CountBySpellings 5 5 (by decide) (by decide)).1]
  decide

end CyclesExerciseSeven

end

section

section CyclesExerciseSix

open Equiv.Perm Finset
open scoped BigOperators

private abbrev CyclesEx06S5 := Equiv.Perm (Fin 5)

private def cyclesEx06DoubleWord (p : Fin 5 × Fin 3) : CyclesEx06S5 :=
  let f := p.1.succAbove
  ![cycleWord [f 0,f 1]*cycleWord [f 2,f 3],
    cycleWord [f 0,f 2]*cycleWord [f 1,f 3],
    cycleWord [f 0,f 3]*cycleWord [f 1,f 2]] p.2

private def cyclesEx06DoubleSet : Finset CyclesEx06S5 := Finset.univ.image cyclesEx06DoubleWord

private def cyclesEx06PairChoices : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p => p.1<p.2

private def cyclesEx06MixedWord (p : (Fin 5 × Fin 5) × Bool) : CyclesEx06S5 :=
  let a := p.1.1
  let b := p.1.2
  let complement := (List.finRange 5).filter (fun x => x≠a ∧ x≠b)
  cycleWord [a,b]*cycleWord (if p.2 then complement else complement.reverse)

private def cyclesEx06MixedChoices : Finset ((Fin 5 × Fin 5) × Bool) :=
  cyclesEx06PairChoices.product Finset.univ

private def cyclesEx06MixedSet : Finset CyclesEx06S5 := cyclesEx06MixedChoices.image cyclesEx06MixedWord

private theorem cyclesEx06DoubleCount : cyclesEx06DoubleSet.card=15 := by
  have inj : Function.Injective cyclesEx06DoubleWord := by
    intro a b eq
    exact (by decide : ∀ a b : Fin 5 × Fin 3, cyclesEx06DoubleWord a=cyclesEx06DoubleWord b → a=b) a b eq
  rw [cyclesEx06DoubleSet,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin]

private theorem cyclesEx06MixedCount : cyclesEx06MixedSet.card=20 := by
  have inj : Set.InjOn cyclesEx06MixedWord (cyclesEx06MixedChoices : Set ((Fin 5 × Fin 5) × Bool)) := by
    intro a ha b hb eq
    have r : ∀ a b : cyclesEx06MixedChoices, cyclesEx06MixedWord a.val=cyclesEx06MixedWord b.val → a=b := by decide
    exact congrArg Subtype.val (r ⟨a,ha⟩ ⟨b,hb⟩ eq)
  have pairs : cyclesEx06PairChoices.card=10 := by decide
  rw [cyclesEx06MixedSet,Finset.card_image_of_injOn inj,cyclesEx06MixedChoices,Finset.product_eq_sprod,
    Finset.card_product,pairs,Finset.card_univ]
  decide

private def cyclesEx06Shapes : Fin 7 → Multiset ℕ := ![0,{2},{3},{4},{5},{2,2},{2,3}]

private def cyclesEx06Families (i : Fin 7) : Finset CyclesEx06S5 :=
  if i=5 then cyclesEx06DoubleSet else if i=6 then cyclesEx06MixedSet
  else Finset.univ.filter (fun p => p.cycleType=cyclesEx06Shapes i)

private theorem cyclesEx06DoubleShape (p : CyclesEx06S5) (m : p∈cyclesEx06DoubleSet) : p.cycleType={2,2} := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  exact (by decide : ∀ i : Fin 5 × Fin 3, (cyclesEx06DoubleWord i).cycleType={2,2}) i

private theorem cyclesEx06MixedShape (p : CyclesEx06S5) (m : p∈cyclesEx06MixedSet) : p.cycleType={2,3} := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
  exact (by decide : ∀ i : cyclesEx06MixedChoices, (cyclesEx06MixedWord i.val).cycleType={2,3}) ⟨i,hi⟩

private theorem cyclesEx06FamilyGivesShape (i : Fin 7) (p : CyclesEx06S5) (m : p ∈ cyclesEx06Families i) :
    p.cycleType=cyclesEx06Shapes i := by
  by_cases d : i=5
  · subst i
    exact cyclesEx06DoubleShape _ (by simpa only [cyclesEx06Families,ite_true] using m)
  by_cases t : i=6
  · subst i
    exact cyclesEx06MixedShape _ (by simpa only [cyclesEx06Families,d,ite_false,ite_true] using m)
  have mm : p ∈ Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType=cyclesEx06Shapes i) := by
    simpa only [cyclesEx06Families,d,t,ite_false] using m
  exact (Finset.mem_filter.mp mm).2

private theorem cyclesEx06SingleShape (k : ℕ) :
    (Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={k})).card =
      Nat.card (CyclesExerciseSevenKCycles 5 k) := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    have c := card_cycleType_eq_one.mp (by rw [h,Multiset.card_singleton])
    exact ⟨c,Multiset.singleton_inj.mp (c.cycleType.symm.trans h)⟩
  · rintro ⟨h,c⟩
    rw [h.cycleType,c]

private theorem cyclesEx06FamiliesCounts :
    ∀ i : Fin 7, (cyclesEx06Families i).card=(![1,10,20,30,24,15,20] : Fin 7 → ℕ) i := by
  intro i
  fin_cases i
  · change (Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType=0)).card=1
    have eq : Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType=0)={1} := by
      ext q; simp [cycleType_eq_zero]
    rw [eq,Finset.card_singleton]
  · change (Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={2})).card=10
    rw [cyclesEx06SingleShape,cyclesExercise07S5SingleCycleRows.1]
  · change (Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={3})).card=20
    rw [cyclesEx06SingleShape,cyclesExercise07S5SingleCycleRows.2.1]
  · change (Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={4})).card=30
    rw [cyclesEx06SingleShape,cyclesExercise07S5SingleCycleRows.2.2.1]
  · change (Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={5})).card=24
    rw [cyclesEx06SingleShape,cyclesExercise07S5SingleCycleRows.2.2.2]
  · exact cyclesEx06DoubleCount
  · exact cyclesEx06MixedCount

private def cyclesEx06FamilyElement : (Σ i : Fin 7, cyclesEx06Families i) → CyclesEx06S5 := fun p => p.2.val

private theorem cyclesEx06FamilyElementInjective : Function.Injective cyclesEx06FamilyElement := by
  rintro ⟨i,p⟩ ⟨j,q⟩ eq
  have inj : Function.Injective cyclesEx06Shapes := by
    intro i j h
    exact (by decide : ∀ i j : Fin 7, cyclesEx06Shapes i=cyclesEx06Shapes j → i=j) i j h
  have e : i=j := inj ((cyclesEx06FamilyGivesShape i p p.property).symm.trans
    ((congrArg (fun r : CyclesEx06S5 => r.cycleType) eq).trans (cyclesEx06FamilyGivesShape j q q.property)))
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext eq)

private theorem cyclesEx06FamilyElementOnto : Function.Surjective cyclesEx06FamilyElement := by
  classical
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨cyclesEx06FamilyElementInjective,?_⟩).surjective
  rw [Fintype.card_sigma,Fintype.card_perm,Fintype.card_fin]
  simp only [Fintype.card_coe,cyclesEx06FamiliesCounts]
  decide

theorem cyclesExercise06ShapeTable (p : Equiv.Perm (Fin 5)) :
    (∃ i : Fin 7, p.cycleType=cyclesEx06Shapes i) ∧
    ∀ i : Fin 7, (Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType=cyclesEx06Shapes i)).card =
      (![1,10,20,30,24,15,20] : Fin 7 → ℕ) i := by
  have inj : Function.Injective cyclesEx06Shapes := by
    intro i j h
    exact (by decide : ∀ i j : Fin 7, cyclesEx06Shapes i=cyclesEx06Shapes j → i=j) i j h
  refine ⟨?_,fun i => ?_⟩
  · obtain ⟨⟨i,q⟩,rfl⟩ := cyclesEx06FamilyElementOnto p
    exact ⟨i,cyclesEx06FamilyGivesShape i q q.property⟩
  have eq : Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType=cyclesEx06Shapes i)=cyclesEx06Families i := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro qt
      obtain ⟨⟨j,r⟩,rfl⟩ := cyclesEx06FamilyElementOnto q
      have jt := cyclesEx06FamilyGivesShape j r r.property
      have e : j=i := inj (jt.symm.trans qt)
      subst j
      exact r.property
    · exact cyclesEx06FamilyGivesShape i q
  rw [eq,cyclesEx06FamiliesCounts]

end CyclesExerciseSix

end

section

section CyclesExerciseSixSingleCycleChoices

open Equiv.Perm Finset

private def cyclesEx06TripleChoices : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter fun p => p.1<p.2.1 ∧ p.2.1<p.2.2

private def cyclesEx06TripleWithDirection : Finset ((Fin 5 × Fin 5 × Fin 5) × Bool) :=
  cyclesEx06TripleChoices.product Finset.univ

private def cyclesEx06TranspositionByPair (p : Fin 5 × Fin 5) : CyclesEx06S5 :=
  cycleWord [p.1,p.2]

private def cyclesEx06ThreeCycleByTriple (p : (Fin 5 × Fin 5 × Fin 5) × Bool) : CyclesEx06S5 :=
  if p.2 then cycleWord [p.1.1,p.1.2.1,p.1.2.2] else cycleWord [p.1.1,p.1.2.2,p.1.2.1]

private def cyclesEx06FourCycleByFixed (p : Fin 5 × Equiv.Perm (Fin 3)) : CyclesEx06S5 :=
  let f := p.1.succAbove
  cycleWord [f 0,f (p.2 0).succ,f (p.2 1).succ,f (p.2 2).succ]

private def cyclesEx06FiveCycleByTail (p : Equiv.Perm (Fin 4)) : CyclesEx06S5 :=
  cycleWord [0,(p 0).succ,(p 1).succ,(p 2).succ,(p 3).succ]

private theorem cyclesEx06ChoicesCard
    {α : Type*} [DecidableEq α] (choices : Finset α) (word : α → CyclesEx06S5)
    (injects : ∀ a b : choices, word a.val=word b.val → a=b) :
    (choices.image word).card=choices.card := by
  apply Finset.card_image_of_injOn
  intro a ha b hb eq
  exact congrArg Subtype.val (injects ⟨a,ha⟩ ⟨b,hb⟩ eq)

theorem cyclesExercise06SingleCyclesByChoiceCounts :
    (cyclesEx06PairChoices.image cyclesEx06TranspositionByPair).card=10 ∧
    (cyclesEx06TripleWithDirection.image cyclesEx06ThreeCycleByTriple).card=20 ∧
    (Finset.univ.image cyclesEx06FourCycleByFixed).card=30 ∧
    (Finset.univ.image cyclesEx06FiveCycleByTail).card=24 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [cyclesEx06ChoicesCard _ _ (by decide)]
    decide
  · rw [cyclesEx06ChoicesCard _ _ (by decide),cyclesEx06TripleWithDirection,
      Finset.product_eq_sprod,Finset.card_product,Finset.card_univ]
    decide
  · rw [cyclesEx06ChoicesCard _ _ (by decide),Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_perm,Fintype.card_fin]
    decide
  · rw [cyclesEx06ChoicesCard _ _ (by decide),Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
    decide

private theorem cyclesEx06WordWithLengthShape (w : List (Fin 5)) (nodup : w.Nodup) (long : 2 ≤ w.length) :
    w.formPerm.cycleType={w.length} := by
  rw [(List.isCycle_formPerm nodup long).cycleType,
    List.supportFinset_formPerm_of_nodup _ nodup (cyclesEx04NotSingleton _ long),List.toFinset_card_of_nodup nodup]

private theorem cyclesEx06ChoicesGiveWholeShape {α : Type*} [DecidableEq α]
    (s : Finset α) (word : α → CyclesEx06S5) (k : ℕ)
    (shape : ∀ a ∈ s, (word a).cycleType={k})
    (size : (s.image word).card=(Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={k})).card) :
    s.image word=Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={k}) := by
  apply Finset.eq_of_subset_of_card_le ?_ size.ge
  intro p hp
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,shape a ha⟩

theorem cyclesExercise06SingleCyclesBySupportChoices :
    cyclesEx06PairChoices.image cyclesEx06TranspositionByPair =
      Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={2}) ∧
    cyclesEx06TripleWithDirection.image cyclesEx06ThreeCycleByTriple =
      Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={3}) ∧
    Finset.univ.image cyclesEx06FourCycleByFixed =
      Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={4}) ∧
    Finset.univ.image cyclesEx06FiveCycleByTail =
      Finset.univ.filter (fun p : CyclesEx06S5 => p.cycleType={5}) := by
  refine ⟨cyclesEx06ChoicesGiveWholeShape _ _ 2 ?_ ?_,cyclesEx06ChoicesGiveWholeShape _ _ 3 ?_ ?_,
    cyclesEx06ChoicesGiveWholeShape _ _ 4 ?_ ?_,cyclesEx06ChoicesGiveWholeShape _ _ 5 ?_ ?_⟩
  · intro p hp
    have nd : ([p.1,p.2] : List (Fin 5)).Nodup := by
      simpa using (Finset.mem_filter.mp hp).2.ne
    exact cyclesEx06WordWithLengthShape _ nd (by change 2 ≤ 2; decide)
  · rw [cyclesExercise06SingleCyclesByChoiceCounts.1,cyclesEx06SingleShape,cyclesExercise07S5SingleCycleRows.1]
  · rintro ⟨p,d⟩ hd
    have sorted := (Finset.mem_filter.mp (Finset.mem_product.mp hd).1).2
    have a : p.1≠p.2.1 := sorted.1.ne
    have b : p.2.1≠p.2.2 := sorted.2.ne
    have c : p.1≠p.2.2 := (sorted.1.trans sorted.2).ne
    cases d with
    | false =>
        exact cyclesEx06WordWithLengthShape _ (by simp [a,b.symm,c]) (by change 2 ≤ 3; decide)
    | true =>
        exact cyclesEx06WordWithLengthShape _ (by simp [a,b,c]) (by change 2 ≤ 3; decide)
  · rw [cyclesExercise06SingleCyclesByChoiceCounts.2.1,cyclesEx06SingleShape,cyclesExercise07S5SingleCycleRows.2.1]
  · intro p _
    change (cycleWord [p.1.succAbove 0,p.1.succAbove (p.2 0).succ,p.1.succAbove (p.2 1).succ,p.1.succAbove (p.2 2).succ]).cycleType={4}
    apply cyclesEx06WordWithLengthShape
    · exact (by decide : ∀ p : Fin 5 × Equiv.Perm (Fin 3),
        ([p.1.succAbove 0,p.1.succAbove (p.2 0).succ,p.1.succAbove (p.2 1).succ,
          p.1.succAbove (p.2 2).succ] : List (Fin 5)).Nodup) p
    · change 2 ≤ 4
      decide
  · rw [cyclesExercise06SingleCyclesByChoiceCounts.2.2.1,cyclesEx06SingleShape,cyclesExercise07S5SingleCycleRows.2.2.1]
  · intro p _
    change (cycleWord [0,(p 0).succ,(p 1).succ,(p 2).succ,(p 3).succ]).cycleType={5}
    apply cyclesEx06WordWithLengthShape
    · exact (by decide : ∀ p : Equiv.Perm (Fin 4),
        ([0,(p 0).succ,(p 1).succ,(p 2).succ,(p 3).succ] : List (Fin 5)).Nodup) p
    · change 2 ≤ 5
      decide
  · rw [cyclesExercise06SingleCyclesByChoiceCounts.2.2.2,cyclesEx06SingleShape,cyclesExercise07S5SingleCycleRows.2.2.2]

end CyclesExerciseSixSingleCycleChoices

end

section

section CycleExercisesProofOrder

open Equiv Equiv.Perm

/-- B, D, E, F, C, G, A: use the support induction, dropping its stronger orbit conclusion. -/
theorem cyclesExercise09SupportInduction {X : Type*} [Fintype X] [DecidableEq X] (σ : Perm X) :
    ∃ L : List (Perm X), L.prod = σ ∧ (∀ c ∈ L, c.IsCycle) ∧
      L.Pairwise Equiv.Perm.Disjoint ∧ (∀ c ∈ L, c.supportFinset ⊆ σ.supportFinset) := by
  obtain ⟨L, prod, cyclic, pairwise, orbit⟩ := cyclesDecompositionBySupportInduction σ
  refine ⟨L, prod, cyclic, pairwise, fun c hc => ?_⟩
  obtain ⟨a, _, rfl⟩ := orbit c hc
  intro x hx
  apply mem_supportFinset_iff.mpr
  intro fixed
  exact (mem_supportFinset_iff.mp hx) (by rw [cycleOf_apply, fixed, ite_self])

/-- The two omitted statements fail for the specified two disjoint swaps. -/
theorem cyclesExercise09RejectedLines :
    let a := Equiv.swap (0 : Fin 4) 1
    let b := Equiv.swap (2 : Fin 4) 3
    let σ := a*b
    σ.cycleOf 0 = a ∧ a.supportFinset = {0,1} ∧
      (2 : Fin 4) ∉ a.supportFinset ∧ (a⁻¹*σ) 1 = 1 ∧ σ 1 ≠ 1 := by
  dsimp only
  have ha : ((Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))*Equiv.swap 2 3).cycleOf 0 =
      Equiv.swap 0 1 := by
    have support : (0 : Fin 4) ∈ (Equiv.swap (0 : Fin 4) 1).supportFinset :=
      mem_supportFinset_iff.mpr (by decide)
    have cyc : Equiv.Perm.IsCycle (Equiv.swap (0 : Fin 4) 1) :=
      isCycle_swap (by decide)
    have member : Equiv.swap (0 : Fin 4) 1 ∈
        cycleFactorsFinset ((Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))*Equiv.swap 2 3) := by
      rw [mem_cycleFactorsFinset_iff]
      refine ⟨cyc, fun x hx => ?_⟩
      have moved := mem_supportFinset_iff.mp hx
      fin_cases x <;> first | exact False.elim (moved (by decide)) | decide
    exact (cycle_is_cycleOf support member).symm
  exact ⟨ha, by decide, by decide, by decide, by decide⟩

private theorem cyclesExerciseFixingProduct {X : Type*} (L : List (Perm X)) (z : X)
    (fixes : ∀ d ∈ L, d z = z) : L.prod z = z := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply, ih, fixes d List.mem_cons_self]
    exact fun e he => fixes e (List.mem_cons_of_mem _ he)

/-- Candidate (ii) computes the rightmost factors before the distinguished leftmost cycle. -/
theorem cyclesExercise10HeadActsLast {X : Type*} (d : Perm X) (L : List (Perm X))
    (disjoint : ∀ e ∈ L, d.Disjoint e) (z : X) (move : d z ≠ z) :
    L.prod z = z ∧ ((d::L).prod) z = d z := by
  have rest : L.prod z = z := cyclesExerciseFixingProduct L z fun e he =>
    ((Equiv.Perm.disjoint_iff_eq_or_eq.mp (disjoint e he) z).resolve_left move)
  exact ⟨rest, by rw [List.prod_cons, Equiv.Perm.mul_apply, rest]⟩

theorem cyclesExercise10SupportAndRestriction {X : Type*} [Fintype X] [DecidableEq X]
    (d : Perm X) (L : List (Perm X)) (cyclic : d.IsCycle)
    (disjoint : ∀ e ∈ L, d.Disjoint e) (z : X) (move : d z ≠ z) :
    (d.supportFinset : Set X) = {y | ((d::L).prod).SameCycle z y} ∧
      (∀ y ∈ d.supportFinset, d y = ((d::L).prod) y) ∧
      (∀ y ∉ d.supportFinset, d y = y) := by
  have agree (y : X) (h : d y ≠ y) : d y = ((d::L).prod) y :=
    (cyclesExercise10HeadActsLast d L disjoint y h).2.symm
  exact ⟨cyclesFactorSupportIsOrbit cyclic z move agree,
    fun y hy => agree y (mem_supportFinset_iff.mp hy), fun _ hy => notMem_supportFinset_iff.mp hy⟩

/-- Step (4) fails at the shared label 2. The same witness refutes candidate (iv) without disjointness. -/
theorem cyclesExercise11SharedMovedPoint :
    let c := Equiv.swap (0 : Fin 3) 1
    let d := Equiv.swap (1 : Fin 3) 2
    c 1 ≠ 1 ∧ d 1 ≠ 1 ∧ d (d 1) ≠ d 1 ∧
      (c*d) 1 = 2 ∧ (d*c) 1 = 0 ∧ c*d ≠ d*c := by decide

end CycleExercisesProofOrder

end

section

section CycleExercisesMaps

open Equiv Equiv.Perm

private def cycleExerciseNegNine : Perm (ZMod 9) where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg

private def cycleExerciseAffineEight : Perm (ZMod 8) where
  toFun x := 3*x+1
  invFun y := 3*(y-1)
  left_inv := by
    intro x
    have unit : (3 : ZMod 8)*3 = 1 := by decide
    simp only [add_sub_cancel_right, ← mul_assoc, unit, one_mul]
  right_inv := by
    intro y
    have unit : (3 : ZMod 8)*3 = 1 := by decide
    change 3*(3*(y-1))+1 = y
    rw [← mul_assoc, unit, one_mul, sub_add_cancel]

private def cycleExerciseDoubleNine : Perm (ZMod 9) where
  toFun x := 2*x
  invFun x := 5*x
  left_inv := by
    intro x
    have unit : (5 : ZMod 9)*2 = 1 := by decide
    change 5*(2*x)=x
    rw [← mul_assoc, unit, one_mul]
  right_inv := by
    intro x
    have unit : (2 : ZMod 9)*5 = 1 := by decide
    change 2*(5*x)=x
    rw [← mul_assoc, unit, one_mul]

theorem cyclesExercise12NegationModNine :
    (∀ x, cycleExerciseNegNine x = x ↔ x=0) ∧
    cycleExerciseNegNine = ([1,8] : List (ZMod 9)).formPerm *
      ([2,7] : List (ZMod 9)).formPerm * ([3,6] : List (ZMod 9)).formPerm *
      ([4,5] : List (ZMod 9)).formPerm := by decide

theorem cyclesExercise12AffineModEight :
    cycleExerciseAffineEight = ([0,1,4,5] : List (ZMod 8)).formPerm *
      ([2,7,6,3] : List (ZMod 8)).formPerm ∧
    cycleExerciseAffineEight 0=1 ∧ cycleExerciseAffineEight 1=4 ∧
    cycleExerciseAffineEight 4=5 ∧ cycleExerciseAffineEight 5=0 ∧
    cycleExerciseAffineEight 2=7 ∧ cycleExerciseAffineEight 7=6 ∧
    cycleExerciseAffineEight 6=3 ∧ cycleExerciseAffineEight 3=2 := by decide

theorem cyclesExercise12DoublingModNine :
    cycleExerciseDoubleNine = ([1,2,4,8,7,5] : List (ZMod 9)).formPerm *
      ([3,6] : List (ZMod 9)).formPerm ∧
    (∀ k : ℕ, (cycleExerciseDoubleNine^k) 1=(2 : ZMod 9)^k) ∧
    (∀ k : ℕ, (cycleExerciseDoubleNine^k) 3=3*(2 : ZMod 9)^k) ∧
    cycleExerciseDoubleNine 0=0 := by
  have powAt (x : ZMod 9) (k : ℕ) : (cycleExerciseDoubleNine^k) x =
      (2 : ZMod 9)^k*x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ']
      change 2*(2^k*x)=(2*2^k)*x
      rw [mul_assoc]
  exact ⟨by decide, fun k => by rw [powAt, mul_one],
    fun k => by rw [powAt, mul_comm], by decide⟩

private def cycleExerciseReversePairs (n : ℕ) : List (Perm (Fin n)) :=
  ((List.finRange n).filter (fun i => decide (i < i.rev))).map (fun i => Equiv.swap i i.rev)

private theorem cycleExerciseReversePairwise (n : ℕ) :
    (cycleExerciseReversePairs n).Pairwise Equiv.Perm.Disjoint := by
  unfold cycleExerciseReversePairs
  rw [List.pairwise_map, List.pairwise_filter]
  apply (List.nodup_finRange n).imp
  intro i j ne hi hj
  simp only [decide_eq_true_eq] at hi hj
  apply Equiv.Perm.disjoint_iff_eq_or_eq.mpr
  intro x
  by_cases fixed : Equiv.swap i i.rev x = x
  · exact Or.inl fixed
  · right
    apply Equiv.swap_apply_of_ne_of_ne
    · rcases Equiv.eq_or_eq_of_swap_apply_ne_self fixed with rfl | rfl
      · exact ne
      · intro ij
        rw [← ij, Fin.rev_rev] at hj
        exact hi.not_gt hj
    · rcases Equiv.eq_or_eq_of_swap_apply_ne_self fixed with rfl | rfl
      · intro ij
        rw [ij, Fin.rev_rev] at hi
        exact hj.not_gt hi
      · exact fun eq => ne (Fin.rev_injective eq)

theorem cyclesExercise12ReversalByOppositePairs (n : ℕ) :
    Fin.revPerm = (cycleExerciseReversePairs n).prod ∧
    (cycleExerciseReversePairs n).Pairwise Equiv.Perm.Disjoint ∧
    (∀ i : Fin n, Fin.revPerm i = i ↔ 2*(i.val+1)=n+1) := by
  have pairwise := cycleExerciseReversePairwise n
  have pairAt (a : Fin n) (ha : a < a.rev) :
      Equiv.swap a a.rev ∈ cycleExerciseReversePairs n := by
    apply List.mem_map.mpr
    exact ⟨a, List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true ha⟩, rfl⟩
  refine ⟨?_, pairwise, fun i => ?_⟩
  · apply Equiv.ext
    intro i
    change i.rev = (cycleExerciseReversePairs n).prod i
    rcases lt_trichotomy i i.rev with lo | mid | hi
    · have hmove : i ∈ (Equiv.swap i i.rev).supportFinset :=
        mem_supportFinset_iff.mpr (by simpa only [Equiv.swap_apply_left] using lo.ne.symm)
      exact (Equiv.swap_apply_left i i.rev).symm.trans
        (eq_on_supportFinset_mem_disjoint (pairAt i lo) pairwise i hmove)
    · rw [← mid]
      apply (cyclesExerciseFixingProduct _ i ?_).symm
      intro c hc
      obtain ⟨a, h, rfl⟩ := List.mem_map.mp hc
      have ha := of_decide_eq_true (List.mem_filter.mp h).2
      apply Equiv.swap_apply_of_ne_of_ne
      · intro eq
        rw [← eq, ← mid] at ha
        exact (lt_irrefl i) ha
      · intro eq
        have back := congrArg Fin.rev eq
        rw [← mid, Fin.rev_rev] at back
        rw [← back, ← mid] at ha
        exact (lt_irrefl i) ha
    · have hrev : i.rev < i.rev.rev := by simpa only [Fin.rev_rev] using hi
      have swapAt : Equiv.swap i.rev i.rev.rev i = i.rev := by
        simp only [Fin.rev_rev, Equiv.swap_apply_right]
      have hmove : i ∈ (Equiv.swap i.rev i.rev.rev).supportFinset :=
        mem_supportFinset_iff.mpr (by rw [swapAt]; exact hi.ne)
      exact swapAt.symm.trans (eq_on_supportFinset_mem_disjoint (pairAt i.rev hrev) pairwise i hmove)
  · change i.rev=i ↔ _
    rw [← Fin.val_inj]
    change n-(i.val+1)=i.val ↔ _
    have bound := i.isLt
    omega

theorem cyclesExercise12ReversalSevenAndEight :
    @Fin.revPerm 7 = ([0,6] : List (Fin 7)).formPerm * ([1,5] : List (Fin 7)).formPerm *
      ([2,4] : List (Fin 7)).formPerm ∧ (@Fin.revPerm 7) 3=3 ∧
    @Fin.revPerm 8 = ([0,7] : List (Fin 8)).formPerm * ([1,6] : List (Fin 8)).formPerm *
      ([2,5] : List (Fin 8)).formPerm * ([3,4] : List (Fin 8)).formPerm := by decide

theorem cyclesExercise12AffineTenCollision :
    let f (x : ZMod 10) := 4*x+3
    f 0=3 ∧ f 5=3 ∧ (0 : ZMod 10)≠5 ∧
      (∀ x, (f x).val%2=1) ∧ (Finset.univ.image f).card≤5 := by decide

end CycleExercisesMaps

end

section

section CycleExercisesTranspositions

open Equiv Equiv.Perm

theorem cyclesExercise13CycleProducts :
    (([0,1,2] : List (Fin 5)).formPerm * ([2,3,4] : List (Fin 5)).formPerm =
      ([0,1,2,3,4] : List (Fin 5)).formPerm) ∧
    (([0,1,2] : List (Fin 4)).formPerm * ([2,3] : List (Fin 4)).formPerm =
      ([0,1,2,3] : List (Fin 4)).formPerm) := by decide

private theorem cycleExerciseSharedSwapTable {X : Type*} [DecidableEq X]
    (a b c : X) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let p : Perm X := Equiv.swap a b * Equiv.swap a c
    p a=c ∧ p c=b ∧ p b=a ∧ (∀ x, x≠a → x≠b → x≠c → p x=x) := by
  dsimp only
  constructor
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm]
  constructor
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  constructor
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ab.symm bc, Equiv.swap_apply_right]
  · intro x xa xb xc
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne xa xc,
      Equiv.swap_apply_of_ne_of_ne xa xb]

theorem cyclesExercise13SharedSwapOrder {X : Type*} [DecidableEq X]
    (a b c : X) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let p : Perm X := Equiv.swap a b * Equiv.swap a c
    (p^2) a=b ∧ p^2≠1 ∧ p^3=1 ∧ orderOf p=3 := by
  let p : Perm X := Equiv.swap a b * Equiv.swap a c
  obtain ⟨ha,hc,hb,rest⟩ := cycleExerciseSharedSwapTable a b c ab ac bc
  change p a=c at ha
  change p c=b at hc
  change p b=a at hb
  change ∀ x, x≠a → x≠b → x≠c → p x=x at rest
  have square : (p^2) a=b := by rw [pow_two, Equiv.Perm.mul_apply, ha, hc]
  have cube : p^3=1 := by
    apply Equiv.ext
    intro x
    rw [show (3 : ℕ)=2+1 by decide, pow_succ, pow_two]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases xa : x=a
    · subst x; rw [ha,hc,hb]
    by_cases xb : x=b
    · subst x; rw [hb,ha,hc]
    by_cases xc : x=c
    · subst x; rw [hc,hb,ha]
    · simp only [rest x xa xb xc]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨square, ?_, cube, orderOf_eq_prime cube ?_⟩
  · intro ident
    rw [ident, Equiv.Perm.one_apply] at square
    exact ab square
  · intro ident
    change p=1 at ident
    rw [ident, Equiv.Perm.one_apply] at ha
    exact ac ha

private theorem cycleExerciseSameSwapOrder {X : Type*} [DecidableEq X] (a b : X) :
    orderOf (Equiv.swap a b * Equiv.swap a b) = 1 := by
  have id : Equiv.swap a b * Equiv.swap a b = 1 :=
    Equiv.ext (fun x => Equiv.swap_apply_self a b x)
  rw [id, orderOf_one]

theorem cyclesExercise13DisjointSwapOrder {X : Type*} [DecidableEq X]
    (a b c d : X) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) :
    let p : Perm X := Equiv.swap a b * Equiv.swap c d
    p a=b ∧ p^2=1 ∧ orderOf p=2 := by
  let s := Equiv.swap a b
  let t := Equiv.swap c d
  have dj : s.Disjoint t := by
    apply Equiv.Perm.disjoint_iff_eq_or_eq.mpr
    intro x
    by_cases h : s x=x
    · exact Or.inl h
    · right
      rcases Equiv.eq_or_eq_of_swap_apply_ne_self h with rfl|rfl
      · exact Equiv.swap_apply_of_ne_of_ne ac ad
      · exact Equiv.swap_apply_of_ne_of_ne bc bd
  have moved : (s*t) a=b := by
    rw [Equiv.Perm.mul_apply, show t a=a from Equiv.swap_apply_of_ne_of_ne ac ad]
    exact Equiv.swap_apply_left a b
  have square : (s*t)^2=1 := by
    rw [dj.commute.mul_pow, pow_two, pow_two]
    have hs : s*s=1 := Equiv.ext (fun x => Equiv.swap_apply_self a b x)
    have ht : t*t=1 := Equiv.ext (fun x => Equiv.swap_apply_self c d x)
    rw [hs,ht,mul_one]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨moved, square, orderOf_eq_prime square ?_⟩
  intro id
  rw [id, Equiv.Perm.one_apply] at moved
  exact ab moved

/-- Equal transpositions, exactly one common point, and disjoint supports. -/
theorem cyclesExercise13TwoTranspositionsOrders {X : Type*} [DecidableEq X]
    (a b c d : X) (ab : a ≠ b) (cd : c ≠ d) :
    let m := orderOf (Equiv.swap a b * Equiv.swap c d)
    (m=1 ∨ m=2 ∨ m=3) ∧ m≠4 := by
  have aux (a b c d : X) (ab : a≠b) (cd : c≠d) (shared : a=c) :
      orderOf (Equiv.swap a b * Equiv.swap c d)=1 ∨
      orderOf (Equiv.swap a b * Equiv.swap c d)=3 := by
    subst c
    by_cases same : b=d
    · subst d; exact Or.inl (cycleExerciseSameSwapOrder a b)
    · exact Or.inr (cyclesExercise13SharedSwapOrder a b d ab cd same).2.2.2
  have h : orderOf (Equiv.swap a b * Equiv.swap c d)=1 ∨
      orderOf (Equiv.swap a b * Equiv.swap c d)=2 ∨ orderOf (Equiv.swap a b * Equiv.swap c d)=3 := by
    by_cases ac : a=c
    · rcases aux a b c d ab cd ac with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    by_cases ad : a=d
    · rw [Equiv.swap_comm c d]
      rcases aux a b d c ab cd.symm ad with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    by_cases bc : b=c
    · rw [Equiv.swap_comm a b]
      rcases aux b a c d ab.symm cd bc with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    by_cases bd : b=d
    · rw [Equiv.swap_comm a b, Equiv.swap_comm c d]
      rcases aux b a d c ab.symm cd.symm bd with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    exact Or.inr (Or.inl (cyclesExercise13DisjointSwapOrder a b c d ab ac ad bc bd).2.2)
  exact ⟨h, by rcases h with h | h | h <;> omega⟩

end CycleExercisesTranspositions

end

section

section CycleExercisesStabilizers

open Equiv Equiv.Perm
open scoped Nat

private theorem cycleExerciseImageMul {X : Type*} (p q : Perm X) (A : Set X) :
    (⇑(p*q)) '' A = p '' (q '' A) := (Set.image_image p q A).symm

private theorem cycleExerciseImageOne {X : Type*} (A : Set X) :
    (⇑(1 : Perm X)) '' A=A := Set.image_id A

def cyclesExerciseSetwise {X : Type*} (A : Set X) : Subgroup (Perm X) where
  carrier := {p | p '' A=A}
  one_mem' := cycleExerciseImageOne A
  mul_mem' {p q} hp hq := by
    change p '' A=A at hp
    change q '' A=A at hq
    change (⇑(p*q)) '' A=A
    rw [cycleExerciseImageMul, hq, hp]
  inv_mem' {p} hp := by
    change p '' A=A at hp
    change (⇑p⁻¹) '' A=A
    calc
      (⇑p⁻¹) '' A = (⇑p⁻¹) '' (p '' A) := congrArg (Set.image (⇑(p⁻¹ : Perm X))) hp.symm
      _ = A := by rw [← cycleExerciseImageMul, inv_mul_cancel, cycleExerciseImageOne]

def cyclesExercisePointwise {X : Type*} (A : Set X) : Subgroup (Perm X) where
  carrier := {p | ∀ a ∈ A, p a=a}
  one_mem' := fun _ _ => rfl
  mul_mem' {p q} hp hq := fun a ha =>
    show p (q a)=a by rw [hq a ha,hp a ha]
  inv_mem' {p} hp := fun a ha =>
    p.injective (by rw [show p (p⁻¹ a)=a from p.apply_symm_apply a, hp a ha])

private noncomputable def cycleExerciseRestriction {X : Type*} {A : Set X}
    (p : cyclesExerciseSetwise A) : Perm A :=
  Set.BijOn.equiv p.val ⟨fun _ ha => by
    have := Set.mem_image_of_mem p.val ha
    rwa [p.property] at this,
    p.val.injective.injOn, fun a ha => by
      rwa [p.property]⟩

private noncomputable def cycleExerciseGlue {X : Type*} {A B : Set X}
    (p : A ≃ B) (q : (Aᶜ : Set X) ≃ (Bᶜ : Set X)) : Perm X := by
  classical
  exact ((Equiv.Set.sumCompl A).symm.trans (p.sumCongr q)).trans (Equiv.Set.sumCompl B)

private theorem cycleExerciseGlueInside {X : Type*} {A B : Set X}
    (p : A ≃ B) (q : (Aᶜ : Set X) ≃ (Bᶜ : Set X)) (a : A) :
    cycleExerciseGlue p q a = p a := by
  classical
  simp [cycleExerciseGlue]

private theorem cycleExerciseGlueOutside {X : Type*} {A B : Set X}
    (p : A ≃ B) (q : (Aᶜ : Set X) ≃ (Bᶜ : Set X)) (a : (Aᶜ : Set X)) :
    cycleExerciseGlue p q a = q a := by
  classical
  simp [cycleExerciseGlue]

private theorem cycleExerciseGlueImage {X : Type*} {A B : Set X}
    (p : A ≃ B) (q : (Aᶜ : Set X) ≃ (Bᶜ : Set X)) :
    cycleExerciseGlue p q '' A=B := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [cycleExerciseGlueInside p q (⟨a,ha⟩ : A)]
    exact (p ⟨a,ha⟩).property
  · intro hx
    obtain ⟨a,h⟩ := p.surjective (⟨x,hx⟩ : B)
    refine ⟨a.val,a.property,?_⟩
    rw [cycleExerciseGlueInside p q a]
    exact congrArg Subtype.val h

private noncomputable def cycleExerciseSetwiseRestrictions {X : Type*} (A : Set X) :
    cyclesExerciseSetwise A ≃ Perm A × Perm (Aᶜ : Set X) := by
  classical
  let fixCompl (p : cyclesExerciseSetwise A) : cyclesExerciseSetwise (Aᶜ : Set X) :=
    ⟨p.val, by change p.val '' Aᶜ=Aᶜ; rw [p.val.image_compl,p.property]⟩
  refine
    { toFun := fun p => (cycleExerciseRestriction p, cycleExerciseRestriction (fixCompl p))
      invFun := fun pq => ⟨cycleExerciseGlue pq.1 pq.2, cycleExerciseGlueImage pq.1 pq.2⟩
      left_inv := fun p => ?_
      right_inv := fun pq => ?_ }
  · apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases h : x ∈ A
    · exact cycleExerciseGlueInside _ _ (⟨x,h⟩ : A)
    · exact cycleExerciseGlueOutside _ _ (⟨x,h⟩ : (Aᶜ : Set X))
  · apply Prod.ext
    · apply Equiv.ext
      intro x
      exact Subtype.ext (cycleExerciseGlueInside _ _ x)
    · apply Equiv.ext
      intro x
      exact Subtype.ext (cycleExerciseGlueOutside _ _ x)

private theorem cycleExerciseComplementCard {X : Type*} [Finite X] (A : Set X) :
    Nat.card (Aᶜ : Set X) = Nat.card X - Nat.card A := by
  classical
  have h := Nat.card_congr (Equiv.Set.sumCompl A)
  rw [Nat.card_sum] at h
  omega

theorem cyclesExercise15SetwiseOrder {X : Type*} [Finite X] (A : Set X) :
    Nat.card (cyclesExerciseSetwise A) =
      (Nat.card A)! * (Nat.card X - Nat.card A)! := by
  rw [Nat.card_congr (cycleExerciseSetwiseRestrictions A), Nat.card_prod, Nat.card_perm,
    Nat.card_perm, cycleExerciseComplementCard]

private noncomputable def cycleExercisePointwiseRestriction {X : Type*} (A : Set X) :
    cyclesExercisePointwise A ≃ Perm (Aᶜ : Set X) := by
  classical
  refine (Equiv.subtypeEquivProp ?_).trans (Equiv.Set.compl (Equiv.refl A))
  ext p
  exact ⟨fun h a => h a a.property, fun h a ha => h ⟨a,ha⟩⟩

theorem cyclesExercise15PointwiseOrderAndIndex {X : Type*} [Finite X] (A : Set X) :
    Nat.card (cyclesExercisePointwise A)=(Nat.card X - Nat.card A)! ∧
    (cyclesExercisePointwise A).index=(Nat.card X)!/(Nat.card X - Nat.card A)! := by
  have order : Nat.card (cyclesExercisePointwise A)=(Nat.card X - Nat.card A)! := by
    rw [Nat.card_congr (cycleExercisePointwiseRestriction A), Nat.card_perm, cycleExerciseComplementCard]
  exact ⟨order, by rw [Subgroup.index_eq_card_div, order, Nat.card_perm]⟩

theorem cyclesExercise15SetwiseCosetIff {X : Type*} (A : Set X) (p q : Perm X) :
    (QuotientGroup.mk p : Perm X ⧸ cyclesExerciseSetwise A) = QuotientGroup.mk q ↔
      p '' A = q '' A := by
  rw [QuotientGroup.eq]
  change ((⇑(p⁻¹*q)) '' A=A) ↔ _
  rw [cycleExerciseImageMul]
  constructor
  · intro h
    have e := congrArg (Set.image p) h
    rwa [← cycleExerciseImageMul, mul_inv_cancel, cycleExerciseImageOne, eq_comm] at e
  · intro h
    rw [← h, ← cycleExerciseImageMul, inv_mul_cancel, cycleExerciseImageOne]

private noncomputable def cycleExerciseCosetsByFibres {G Y : Type*} [Group G]
    (H : Subgroup G) (f : G → Y) (same : ∀ p q : G,
      (QuotientGroup.mk p : G ⧸ H)=QuotientGroup.mk q ↔ f p=f q)
    (onto : Function.Surjective f) : G ⧸ H ≃ Y := by
  let lift (q : G ⧸ H) := f q.out
  have compute (x : G) : lift (QuotientGroup.mk x) = f x :=
    (same _ _).mp (QuotientGroup.out_eq' _)
  apply Equiv.ofBijective lift
  constructor
  · intro p q eq
    exact (QuotientGroup.out_eq' p).symm.trans
      (((same _ _).mpr eq).trans (QuotientGroup.out_eq' q))
  · intro y
    obtain ⟨x,hx⟩ := onto y
    exact ⟨QuotientGroup.mk x, (compute x).trans hx⟩

private theorem cycleExerciseImageCard {X : Type*} [Finite X] (p : Perm X) (A : Set X) :
    Nat.card (p '' A : Set X)=Nat.card A :=
  Nat.card_congr (Equiv.Set.imageOfInjOn p A p.injective.injOn).symm

private noncomputable def cycleExerciseChooseEquiv {U V : Type*} [Finite U] [Finite V]
    (h : Nat.card U=Nat.card V) : U ≃ V := by
  classical
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite V
  have e : Fintype.card U=Fintype.card V := by simpa only [Nat.card_eq_fintype_card] using h
  exact (Fintype.equivFin U).trans (Fintype.equivFinOfCardEq e.symm).symm

noncomputable def cyclesExercise15SetwiseCosets {X : Type*} [Finite X] (A : Set X) :
    Perm X ⧸ cyclesExerciseSetwise A ≃ {B : Set X // Nat.card B = Nat.card A} := by
  let f (p : Perm X) : {B : Set X // Nat.card B = Nat.card A} :=
    ⟨p '' A,cycleExerciseImageCard p A⟩
  apply cycleExerciseCosetsByFibres _ f
  · intro p q
    apply (cyclesExercise15SetwiseCosetIff A p q).trans
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · rintro ⟨B,h⟩
    have hc : Nat.card (Aᶜ : Set X)=Nat.card (Bᶜ : Set X) := by
      rw [cycleExerciseComplementCard A, cycleExerciseComplementCard B, h]
    let eq := cycleExerciseChooseEquiv h.symm
    let eqc := cycleExerciseChooseEquiv hc
    exact ⟨cycleExerciseGlue eq eqc, Subtype.ext (cycleExerciseGlueImage eq eqc)⟩

theorem cyclesExercise15CountSubsets {X : Type*} [Finite X] (A : Set X) :
    Nat.card {B : Set X // Nat.card B=Nat.card A} =
      (Nat.card X)! / ((Nat.card A)! * (Nat.card X-Nat.card A)!) := by
  rw [← Nat.card_congr (cyclesExercise15SetwiseCosets A), ← Subgroup.index_eq_card,
    Subgroup.index_eq_card_div, cyclesExercise15SetwiseOrder, Nat.card_perm]


private def cycleExerciseRestrictionEmbedding {X : Type*} (A : Set X) (p : Perm X) : A ↪ X :=
  ⟨fun a => p a,fun _ _ h => Subtype.ext (p.injective h)⟩

noncomputable def cyclesExercise15PointwiseCosets {X : Type*} [Finite X] (A : Set X) :
    Perm X ⧸ cyclesExercisePointwise A ≃ (A ↪ X) := by
  let f := cycleExerciseRestrictionEmbedding A
  apply cycleExerciseCosetsByFibres _ f
  · intro p q
    rw [QuotientGroup.eq]
    change (∀ a ∈ A, p⁻¹ (q a)=a) ↔ _
    constructor
    · intro h
      apply Function.Embedding.ext
      intro a
      change p a=q a
      have hh := congrArg p (h a a.property)
      rwa [show p (p⁻¹ (q a))=q a from p.apply_symm_apply _ ,eq_comm] at hh
    · intro h a ha
      have same := congrArg (fun e : A ↪ X => e ⟨a,ha⟩) h
      change p a=q a at same
      rw [← same]
      exact p.symm_apply_apply _
  · intro e
    let B : Set X := Set.range e
    let eq : A ≃ B := Equiv.ofInjective e e.injective
    have hc : Nat.card (Aᶜ : Set X)=Nat.card (Bᶜ : Set X) := by
      rw [cycleExerciseComplementCard A, cycleExerciseComplementCard B, Nat.card_congr eq]
    let eqc := cycleExerciseChooseEquiv hc
    refine ⟨cycleExerciseGlue eq eqc,Function.Embedding.ext fun a => ?_⟩
    exact cycleExerciseGlueInside eq eqc a

theorem cyclesExercise15PointwiseIndexByOrderedChoices {X : Type*} [Finite X] (A : Set X) :
    (cyclesExercisePointwise A).index=(Nat.card X).descFactorial (Nat.card A) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  rw [Subgroup.index_eq_card, Nat.card_congr (cyclesExercise15PointwiseCosets A)]
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  simp only [Nat.card_eq_fintype_card]

end CycleExercisesStabilizers

section CycleExercisesSwapCentralizers

open Equiv Equiv.Perm
open scoped Nat

private theorem cycleExerciseSwapSupportEquality {X : Type*} [DecidableEq X]
    (x y a b : X) (xy : x≠y) (ab : a≠b) :
    Equiv.swap x y=Equiv.swap a b ↔ ({x,y} : Set X)={a,b} := by
  constructor
  · intro h
    ext z
    have support {i j : X} (ne : i≠j) :
        (z ∈ ({i,j} : Set X)) ↔ Equiv.swap i j z≠z := by
      rw [Equiv.swap_apply_ne_self_iff, and_iff_right ne]
      exact Set.mem_insert_iff
    rw [support xy, support ab, h]
  · intro h
    rcases Set.pair_eq_pair_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact Equiv.swap_comm _ _

theorem cyclesExercise14SingleSwap {X : Type*} [DecidableEq X]
    (p : Perm X) (a b : X) (ab : a≠b) :
    Commute p (Equiv.swap a b) ↔ p '' ({a,b} : Set X)={a,b} := by
  have move : p * Equiv.swap a b * p⁻¹=Equiv.swap (p a) (p b) := by
    rw [mul_swap_eq_swap_mul, mul_assoc, mul_inv_cancel, mul_one]
  rw [Set.image_pair, ← cycleExerciseSwapSupportEquality _ _ _ _ (p.injective.ne ab) ab, ← move]
  exact ⟨fun h => by rw [h.eq, mul_assoc, mul_inv_cancel, mul_one],
    fun h => by simpa only [Commute, SemiconjBy, mul_assoc, inv_mul_cancel, mul_one]
      using congrArg (· * p) h⟩

theorem cyclesExercise14TwoSwaps {X : Type*} [DecidableEq X]
    (p : Perm X) (a b c : X) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (Commute p (Equiv.swap a b) ∧ Commute p (Equiv.swap b c)) ↔
      p a=a ∧ p b=b ∧ p c=c := by
  rw [cyclesExercise14SingleSwap p a b ab, cyclesExercise14SingleSwap p b c bc,
    Set.image_pair, Set.image_pair]
  constructor
  · rintro ⟨left,right⟩
    have h1 : p b∈({a,b} : Set X) := left ▸ (by simp : p b∈({p a,p b} : Set X))
    have h2 : p b∈({b,c} : Set X) := right ▸ (by simp : p b∈({p b,p c} : Set X))
    have hb : p b=b := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with h1|h1
      · rcases h2 with h2|h2
        · exact h2
        · exact False.elim (ac (h1.symm.trans h2))
      · exact h1
    rw [hb] at left right
    rcases Set.pair_eq_pair_iff.mp left with ⟨ha,_⟩ | ⟨_,bad⟩
    · rcases Set.pair_eq_pair_iff.mp right with ⟨_,hc⟩ | ⟨bad,_⟩
      · exact ⟨ha,hb,hc⟩
      · exact False.elim (bc bad)
    · exact False.elim (ab bad.symm)
  · rintro ⟨ha,hb,hc⟩
    rw [ha,hb,hc]
    exact ⟨rfl,rfl⟩

theorem cyclesExercise14SingleSwapCount {X : Type*} [DecidableEq X] [Finite X]
    (a b : X) (ab : a≠b) :
    Nat.card {p : Perm X // Commute p (Equiv.swap a b)} =
      2 * (Nat.card X-2)! := by
  trans Nat.card (cyclesExerciseSetwise ({a,b} : Set X))
  · apply Nat.card_congr (Equiv.subtypeEquivProp ?_)
    ext p
    exact cyclesExercise14SingleSwap p a b ab
  · rw [cyclesExercise15SetwiseOrder]
    change ({a,b} : Set X).ncard ! * (Nat.card X-({a,b} : Set X).ncard)! = _
    rw [Set.ncard_pair ab, Nat.factorial_two]

theorem cyclesExercise14TwoSwapCount {X : Type*} [DecidableEq X] [Finite X]
    (a b c : X) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    Nat.card {p : Perm X // Commute p (Equiv.swap a b) ∧ Commute p (Equiv.swap b c)} =
      (Nat.card X-3)! := by
  trans Nat.card (cyclesExercisePointwise ({a,b,c} : Set X))
  · apply Nat.card_congr (Equiv.subtypeEquivProp ?_)
    ext p
    rw [cyclesExercise14TwoSwaps p a b c ab ac bc]
    change (p a=a ∧ p b=b ∧ p c=c) ↔ ∀ x∈({a,b,c} : Set X), p x=x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  · rw [(cyclesExercise15PointwiseOrderAndIndex ({a,b,c} : Set X)).1]
    change (Nat.card X-({a,b,c} : Set X).ncard)! = _
    have aOutside : a∉({b,c} : Set X) := by simp [ab,ac]
    rw [Set.ncard_insert_of_notMem aOutside, Set.ncard_pair bc]

end CycleExercisesSwapCentralizers

end

section

section CycleExercisesPolygon

open Equiv Equiv.Perm

private def cycleExerciseTriangleCorner (p : Fin 3 × Bool) : Perm (Fin 3) :=
  ([0,1,2] : List (Fin 3)).formPerm ^ p.1.val *
    (if p.2 then Equiv.swap 1 2 else 1)

theorem cyclesExercise16TrianglePermutations :
    cycleExerciseTriangleCorner (0,false)=1 ∧
    cycleExerciseTriangleCorner (1,false)=([0,1,2] : List (Fin 3)).formPerm ∧
    cycleExerciseTriangleCorner (2,false)=([0,2,1] : List (Fin 3)).formPerm ∧
    cycleExerciseTriangleCorner (0,true)=Equiv.swap 1 2 ∧
    cycleExerciseTriangleCorner (1,true)=Equiv.swap 0 1 ∧
    cycleExerciseTriangleCorner (2,true)=Equiv.swap 0 2 := by decide

theorem cyclesExercise16TriangleUnique :
    ∀ p : Perm (Fin 3), ∃! q : Fin 3 × Bool, cycleExerciseTriangleCorner q=p := by
  have inj : Function.Injective cycleExerciseTriangleCorner := by decide
  have surj : Function.Surjective cycleExerciseTriangleCorner := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩ |>.2
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool]
    decide
  intro p
  obtain ⟨q,rfl⟩ := surj p
  exact ⟨q,rfl,fun _ e => inj e⟩

/-- Two planar isometries agreeing on the three noncollinear corners agree everywhere. -/
theorem cyclesExercise16PlaneIsometryDeterminedByCorners {V P : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [FiniteDimensional ℝ V] (plane : Module.finrank ℝ V=2)
    (vertex : Fin 3 → P) (noncollinear : AffineIndependent ℝ vertex)
    (f g : P ≃ᵃⁱ[ℝ] P) (same : ∀ i, f (vertex i)=g (vertex i)) : f=g := by
  apply AffineIsometryEquiv.toAffineEquiv_injective
  have span : affineSpan ℝ (Set.range vertex) = ⊤ :=
    noncollinear.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin,plane])
  apply AffineEquiv.ext_on span
  rintro _ ⟨i,rfl⟩
  exact same i


private def cycleExerciseSquareAdjacent (x y : Fin 4) : Prop :=
  y=x+1 ∨ y=x-1

local instance (x y : Fin 4) : Decidable (cycleExerciseSquareAdjacent x y) :=
  inferInstanceAs (Decidable (y=x+1 ∨ y=x-1))

private def cycleExerciseSquarePreserves (p : Perm (Fin 4)) : Prop :=
  ∀ x y, cycleExerciseSquareAdjacent x y → cycleExerciseSquareAdjacent (p x) (p y)

local instance (p : Perm (Fin 4)) : Decidable (cycleExerciseSquarePreserves p) :=
  inferInstanceAs (Decidable (∀ x y, cycleExerciseSquareAdjacent x y →
    cycleExerciseSquareAdjacent (p x) (p y)))

private def cycleExerciseSquareCorner (p : Fin 4 × Bool) : Perm (Fin 4) :=
  ([0,1,2,3] : List (Fin 4)).formPerm ^ p.1.val *
    (if p.2 then Equiv.swap 1 3 else 1)

theorem cyclesExercise16SquarePermutations :
    cycleExerciseSquareCorner (0,false)=1 ∧
    cycleExerciseSquareCorner (1,false)=([0,1,2,3] : List (Fin 4)).formPerm ∧
    cycleExerciseSquareCorner (2,false)=Equiv.swap 0 2 * Equiv.swap 1 3 ∧
    cycleExerciseSquareCorner (3,false)=([0,3,2,1] : List (Fin 4)).formPerm ∧
    cycleExerciseSquareCorner (0,true)=Equiv.swap 1 3 ∧
    cycleExerciseSquareCorner (1,true)=Equiv.swap 0 1 * Equiv.swap 2 3 ∧
    cycleExerciseSquareCorner (2,true)=Equiv.swap 0 2 ∧
    cycleExerciseSquareCorner (3,true)=Equiv.swap 0 3 * Equiv.swap 1 2 := by decide

private def cycleExerciseSquareSides (x y : Fin 4) : Set (Fin 4) := {x,y}

private theorem cycleExerciseSquareAdjacency :
    ∀ x y, cycleExerciseSquareAdjacent x y ↔
      cycleExerciseSquareSides x y = cycleExerciseSquareSides 0 1 ∨
      cycleExerciseSquareSides x y = cycleExerciseSquareSides 1 2 ∨
      cycleExerciseSquareSides x y = cycleExerciseSquareSides 2 3 ∨
      cycleExerciseSquareSides x y = cycleExerciseSquareSides 3 0 := by
  intro x y
  simp only [cycleExerciseSquareSides, Set.pair_eq_pair_iff]
  decide +revert

private theorem cycleExerciseSquareChoiceUnique (p q : Perm (Fin 4))
    (hp : cycleExerciseSquarePreserves p) (hq : cycleExerciseSquarePreserves q)
    (a : p 0=q 0) (b : p 1=q 1) : p=q := by
  have last : ∀ i j k l : Fin 4, cycleExerciseSquareAdjacent i j →
      cycleExerciseSquareAdjacent i k → cycleExerciseSquareAdjacent i l →
      k≠j → l≠j → k=l := by decide
  have d : p 3=q 3 := by
    apply last (p 0) (p 1)
    · exact hp 0 1 (by decide)
    · exact hp 0 3 (by decide)
    · rw [a]; exact hq 0 3 (by decide)
    · exact p.injective.ne (by decide)
    · rw [b]; exact q.injective.ne (by decide)
  have unique : ∀ i j k x y : Fin 4, i≠j → j≠k → i≠k →
      x≠i → x≠j → x≠k → y≠i → y≠j → y≠k → x=y := by decide
  have c : p 2=q 2 := by
    apply unique (p 0) (p 1) (p 3)
    · exact p.injective.ne (by decide)
    · exact p.injective.ne (by decide)
    · exact p.injective.ne (by decide)
    · exact p.injective.ne (by decide)
    · exact p.injective.ne (by decide)
    · exact p.injective.ne (by decide)
    · rw [a]; exact q.injective.ne (by decide)
    · rw [b]; exact q.injective.ne (by decide)
    · rw [d]; exact q.injective.ne (by decide)
  apply Equiv.ext
  intro x
  fin_cases x
  · exact a
  · exact b
  · exact c
  · exact d

theorem cyclesExercise16SquarePreservingIff (p : Perm (Fin 4)) :
    cycleExerciseSquarePreserves p ↔ ∃ q, cycleExerciseSquareCorner q=p := by
  have candidates (q : Fin 4 × Bool) :
      cycleExerciseSquarePreserves (cycleExerciseSquareCorner q) := by decide +revert
  have choose (a b : Fin 4) : cycleExerciseSquareAdjacent a b →
      ∃ q : Fin 4 × Bool, cycleExerciseSquareCorner q 0=a ∧ cycleExerciseSquareCorner q 1=b := by
    decide +revert
  constructor
  · intro hp
    obtain ⟨q,a,b⟩ := choose (p 0) (p 1) (hp 0 1 (by decide))
    exact ⟨q,cycleExerciseSquareChoiceUnique _ _ (candidates q) hp a b⟩
  · rintro ⟨q,rfl⟩
    exact candidates q

private abbrev cycleExerciseEdge :=
  {S : Finset (Fin 4) // ∃ i j, cycleExerciseSquareAdjacent i j ∧ S={i,j}}

private theorem cycleExerciseInversePreservesEdges (p : Perm (Fin 4))
    (preserves : cycleExerciseSquarePreserves p) : cycleExerciseSquarePreserves p⁻¹ := by
  classical
  let f (e : cycleExerciseEdge) : cycleExerciseEdge :=
    ⟨e.val.map p.toEmbedding, by
      obtain ⟨i,j,h,eq⟩ := e.property
      rw [eq,Finset.map_insert,Finset.map_singleton]
      exact ⟨p i,p j,preserves i j h,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ h =>
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  have onto := Finite.surjective_of_injective inj
  intro i j h
  obtain ⟨e,he⟩ := onto (⟨{i,j},i,j,h,rfl⟩ : cycleExerciseEdge)
  obtain ⟨a,b,ab,eq⟩ := e.property
  have pairs := congrArg Subtype.val he
  change e.val.map p.toEmbedding={i,j} at pairs
  rw [eq,Finset.map_insert,Finset.map_singleton] at pairs
  have sets := congrArg (fun S : Finset (Fin 4) => (S : Set (Fin 4))) pairs
  change (↑({p a,p b} : Finset (Fin 4)) : Set (Fin 4))=↑({i,j} : Finset (Fin 4)) at sets
  simp only [Finset.coe_insert,Finset.coe_singleton] at sets
  have symm : ∀ x y, cycleExerciseSquareAdjacent x y → cycleExerciseSquareAdjacent y x := by decide
  change cycleExerciseSquareAdjacent (p.symm i) (p.symm j)
  rcases Set.pair_eq_pair_iff.mp sets with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact ab
  · rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact symm a b ab

def cyclesExerciseSquareGroup : Subgroup (Perm (Fin 4)) where
  carrier := {p | cycleExerciseSquarePreserves p}
  one_mem' := fun _ _ h => h
  mul_mem' {_p q} hp hq := fun x y h => hp (q x) (q y) (hq x y h)
  inv_mem' {p} hp := cycleExerciseInversePreservesEdges p hp

theorem cyclesExercise16SquareGroupAndMissing :
    Nat.card cyclesExerciseSquareGroup=8 ∧ cyclesExerciseSquareGroup.index=3 ∧
    Equiv.swap (0 : Fin 4) 1 ∉ cyclesExerciseSquareGroup := by
  have all (q : Fin 4 × Bool) : cycleExerciseSquareCorner q ∈ cyclesExerciseSquareGroup :=
    (cyclesExercise16SquarePreservingIff _).mpr ⟨q,rfl⟩
  let f (q : Fin 4 × Bool) : cyclesExerciseSquareGroup := ⟨cycleExerciseSquareCorner q,all q⟩
  have inj : Function.Injective cycleExerciseSquareCorner := by decide
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h), ?_⟩
    intro p
    obtain ⟨q,h⟩ := (cyclesExercise16SquarePreservingIff p.val).mp p.property
    exact ⟨q,Subtype.ext h⟩
  have count : Nat.card cyclesExerciseSquareGroup=8 := by
    rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card]
    decide
  refine ⟨count, ?_, ?_⟩
  · rw [Subgroup.index_eq_card_div, count, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  · intro belongs
    have adjacent := belongs (1 : Fin 4) 2 (by decide)
    exact (by decide : ¬cycleExerciseSquareAdjacent (Equiv.swap (0 : Fin 4) 1 1)
      (Equiv.swap (0 : Fin 4) 1 2)) adjacent

end CycleExercisesPolygon

end

section

section CycleCoverageAudit

open Equiv

/-- Renaming every entry gives the cycle word for the renamed permutation. -/
theorem cyclesRelabelWord {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X ≃ Y) (w : List X) :
    cyclesRelabelPermutation f w.formPerm = (w.map f).formPerm := by
  have swapRelabel (x y : X) :
      cyclesRelabelPermutation f (Equiv.swap x y) = Equiv.swap (f x) (f y) := by
    ext z
    obtain ⟨z, rfl⟩ := f.surjective z
    rw [cyclesRelabelPermutationAtImage]
    by_cases hzx : z = x
    · subst z
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases hzy : z = y
      · subst z
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy,
          Equiv.swap_apply_of_ne_of_ne (f.injective.ne hzx) (f.injective.ne hzy)]
  induction w with
  | nil => simp
  | cons x tail ih =>
    cases tail with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.formPerm_cons_cons, map_mul, swapRelabel, ih]

/-- The noncommuting transpositions argument applies to every set of points. -/
theorem cyclesSymmetricGroupAbelianExactlyWhenNoThree {X : Type*} :
    (∀ a b : Perm X, a * b = b * a) ↔
      ¬ ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  classical
  constructor
  · intro comm ⟨x, y, z, xy, xz, yz⟩
    exact cyclesSharedPointTranspositionsDoNotCommute x y z xy xz yz (comm _ _)
  · intro noThree
    by_cases finite : Finite X
    · let := finite
      apply cyclesSymmetricGroupAbelianExactlyAtMostTwo.mpr
      by_contra! h
      rw [← Set.ncard_univ, Set.two_lt_ncard_iff] at h
      obtain ⟨x, y, z, _, _, _, xy, xz, yz⟩ := h
      exact noThree ⟨x, y, z, xy, xz, yz⟩
    · let : Infinite X := not_finite_iff_infinite.mp finite
      let e := Infinite.natEmbedding X
      exact (noThree ⟨e 0, e 1, e 2, e.injective.ne (by decide),
        e.injective.ne (by decide), e.injective.ne (by decide)⟩).elim

end CycleCoverageAudit

end

section

section CycleCoverageOrbitAndWord

open Equiv

/-- On listed entries both maps advance one index, and outside the list both fix the point. -/
theorem cyclesRelabelWordByEntries {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X ≃ Y) (w : List X) (distinct : w.Nodup) :
    cyclesRelabelPermutation f w.formPerm = (w.map f).formPerm := by
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [cyclesRelabelPermutationAtImage]
  by_cases listed : x ∈ w
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem listed
    have hi' : i < (w.map f).length := by simpa using hi
    have fx : f w[i] = (w.map f)[i]'hi' := (List.getElem_map f).symm
    rw [fx, List.formPerm_apply_getElem _ (distinct.map f.injective),
      List.formPerm_apply_getElem _ distinct]
    simp
  · have notImage : f x ∉ w.map f := by
      rintro h
      obtain ⟨z, hz, eq⟩ := List.mem_map.mp h
      exact listed (f.injective eq ▸ hz)
    rw [List.formPerm_apply_of_notMem listed, List.formPerm_apply_of_notMem notImage]

/-- A nonreturning orbit has an integer coordinate given by the exponent. -/
noncomputable def cyclesInfiniteOrbitCoordinates {X : Type*} (σ : Perm X) (x : X)
    (stays : ¬ ∃ n : ℕ, 0 < n ∧ (σ ^ n) x = x) :
    ℤ ≃ {y : X // σ.SameCycle x y} := by
  refine Equiv.ofBijective (fun k => ⟨(σ ^ k) x, ⟨k, rfl⟩⟩) ⟨?_, ?_⟩
  · intro j k eq
    exact cyclesIteratesNoReturnAreDistinct σ x stays (congrArg Subtype.val eq)
  · rintro ⟨y, k, hk⟩
    exact ⟨k, Subtype.ext hk⟩

theorem cyclesInfiniteOrbitActsByShift {X : Type*} (σ : Perm X) (x : X)
    (stays : ¬ ∃ n : ℕ, 0 < n ∧ (σ ^ n) x = x) (k : ℤ) :
    σ ((cyclesInfiniteOrbitCoordinates σ x stays k).val) =
      (cyclesInfiniteOrbitCoordinates σ x stays (k + 1)).val := by
  change σ ((σ ^ (k : ℤ)) x) = (σ ^ (k + 1 : ℤ)) x
  rw [add_comm k 1, zpow_add, zpow_one, Perm.mul_apply]

end CycleCoverageOrbitAndWord

end

section

open Equiv Equiv.Perm

section Exercise17

variable {G : Type*} [Group G]

def cyclesExercise17Translation : G →* Perm G where
  toFun g :=
    ⟨(g * ·),(g⁻¹ * ·),fun x => inv_mul_cancel_left g x,fun x => mul_inv_cancel_left g x⟩
  map_one' := Equiv.ext (one_mul)
  map_mul' g h := Equiv.ext (mul_assoc g h)

theorem cyclesExercise17PowerApply (g x : G) (k : ℤ) :
    (cyclesExercise17Translation g ^ k) x=g^k*x := by
  rw [← map_zpow]
  rfl

theorem cyclesExercise17OrbitRightCoset (g x y : G) :
    (cyclesExercise17Translation g).SameCycle x y ↔
      ∃ a : ↥(Subgroup.zpowers g), a.val*x=y := by
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨⟨g^k,⟨k,rfl⟩⟩,(cyclesExercise17PowerApply g x k).symm.trans hk⟩
  · rintro ⟨⟨a,⟨k,rfl⟩⟩,ha⟩
    exact ⟨k,(cyclesExercise17PowerApply g x k).trans ha⟩

theorem cyclesExercise17ReturnsAtMultiples (g x : G) (k : ℕ) :
    (cyclesExercise17Translation g ^ k) x=x ↔ orderOf g ∣ k := by
  rw [← zpow_natCast, cyclesExercise17PowerApply,zpow_natCast,orderOf_dvd_iff_pow_eq_one]
  exact ⟨fun h => mul_right_cancel (h.trans (one_mul x).symm),fun h => h ▸ one_mul _⟩

private theorem cyclesExercise17HasReturn [Finite G] (g x : G) :
    ∃ k : ℕ, 0<k ∧ (cyclesExercise17Translation g ^ k) x=x :=
  ⟨orderOf g,orderOf_pos g,(cyclesExercise17ReturnsAtMultiples g x _).mpr dvd_rfl⟩

private theorem cyclesExercise17Least [Finite G] (g x : G) :
    cyclesLeastReturn (cyclesExercise17Translation g) x (cyclesExercise17HasReturn g x)=orderOf g := by
  classical
  have gt := cyclesLeastReturnSpec (cyclesExercise17Translation g) x (cyclesExercise17HasReturn g x)
  apply le_antisymm
  · apply Nat.find_min'
    exact ⟨orderOf_pos g, (cyclesExercise17ReturnsAtMultiples g x _).mpr dvd_rfl⟩
  · exact Nat.le_of_dvd gt.1 ((cyclesExercise17ReturnsAtMultiples g x _).mp gt.2)

noncomputable def cyclesExercise17OrbitCoordinates [Finite G] (g x : G) :
    Fin (orderOf g) ≃ {y : G // (cyclesExercise17Translation g).SameCycle x y} :=
  (finCongr (cyclesExercise17Least g x).symm).trans
    (cyclesOrbitPeriodCoordinates _ _ (cyclesExercise17HasReturn g x))

theorem cyclesExercise17CardOrbit [Finite G] (g x : G) :
    Nat.card {y : G // (cyclesExercise17Translation g).SameCycle x y}=orderOf g :=
  (Nat.card_congr (cyclesExercise17OrbitCoordinates g x)).symm.trans (Nat.card_fin _)

theorem cyclesExercise17OrbitRotation [Finite G] (g x : G) (i : ℕ) (hi : i<orderOf g) :
    g*(g^i*x) = if i+1<orderOf g then g^(i+1)*x else x := by
  rw [← mul_assoc,← pow_succ']
  split_ifs with h
  · rfl
  · have eq : i+1=orderOf g := by omega
    rw [eq, pow_orderOf_eq_one, one_mul]

abbrev CyclesExercise17Orbits (g : G) := Quotient (SameCycle.setoid (cyclesExercise17Translation g))

private noncomputable def cyclesExercise17FiberAsOrbit (g : G) (o : CyclesExercise17Orbits g) :
    {x : G // (Quotient.mk'' x : CyclesExercise17Orbits g)=o} ≃
      {x : G // (cyclesExercise17Translation g).SameCycle o.out x} :=
  Equiv.subtypeEquivProp (funext fun x => propext (by
    constructor
    · intro h
      exact Quotient.exact (o.out_eq'.trans h.symm)
    · intro h
      exact (Quotient.sound h).symm.trans o.out_eq'))

/-- The orbits partition the group into equal-sized fibers of the orbit quotient. -/
theorem cyclesExercise17PartitionCount [Finite G] (g : G) :
    Nat.card G = orderOf g * Nat.card (CyclesExercise17Orbits g) := by
  let classes := CyclesExercise17Orbits g
  let e : (Σ o : classes, {x : G // (Quotient.mk'' x : classes)=o}) ≃ G :=
    Equiv.sigmaFiberEquiv Quotient.mk''
  let replace : (Σ o : classes, {x : G // (Quotient.mk'' x : classes)=o}) ≃
      (Σ _ : classes, Fin (orderOf g)) :=
    Equiv.sigmaCongrRight (fun o => (cyclesExercise17FiberAsOrbit g o).trans
      (cyclesExercise17OrbitCoordinates g o.out).symm)
  let final := e.symm.trans (replace.trans (Equiv.sigmaEquivProd _ _))
  rw [Nat.card_congr final,Nat.card_prod,Nat.card_fin,Nat.mul_comm]

theorem cyclesExercise17NumberAndDivisibility [Finite G] (g : G) :
    Nat.card (CyclesExercise17Orbits g)=Nat.card G/orderOf g ∧ orderOf g∣Nat.card G := by
  have h := cyclesExercise17PartitionCount g
  refine ⟨?_,⟨_,h⟩⟩
  rw [h,Nat.mul_comm,Nat.mul_div_cancel _ (orderOf_pos g)]

private noncomputable def cyclesExercise17OrbitsToFactors [Fintype G] [DecidableEq G]
    (g : G) (non : g≠1) :
    CyclesExercise17Orbits g ≃ cyclesOrbitFactors (cyclesExercise17Translation g) := by
  let τ := cyclesExercise17Translation g
  have moves (x : G) : x ∈ τ.supportFinset :=
    mem_supportFinset_iff.mpr (fun h => non (mul_right_cancel (h.trans (one_mul x).symm)))
  let f : CyclesExercise17Orbits g → cyclesOrbitFactors τ :=
    Quotient.lift (fun x => ⟨τ.cycleOf x,Finset.mem_image.mpr ⟨x,moves x,rfl⟩⟩)
      (fun x y h => Subtype.ext (SameCycle.cycleOf_eq h))
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        exact Quotient.sound ((sameCycle_iff_cycleOf_eq_of_mem_supportFinset (moves x) (moves y)).mpr
          (congrArg (fun c : cyclesOrbitFactors τ => c.val) h))
  · rintro ⟨c,h⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨Quotient.mk'' x,rfl⟩

theorem cyclesExercise17DecompositionSizes [Finite G] (g : G) :
    let τ := cyclesExercise17Translation g
    orderOf g=1 ∧ τ=1 ∨
      ∃ L : List (Perm G), L.prod=τ ∧ L.Pairwise Disjoint ∧
        L.length=Nat.card G/orderOf g ∧ ∀ c ∈ L, c.IsCycle ∧ orderOf c=orderOf g := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let τ := cyclesExercise17Translation g
  by_cases one : g=1
  · subst g
    exact Or.inl ⟨orderOf_one,map_one _⟩
  · refine Or.inr ?_
    obtain ⟨L,exactL,product,cyclic,disjoint⟩ := cyclesDecompositionFromOrbitFactors τ
    refine ⟨L,product,disjoint,?_,fun c hc => ⟨cyclic c hc,?_⟩⟩
    · have nodup : L.Nodup := disjoint.imp_of_mem (fun {a b} ha _ hd he => by
        subst b
        obtain ⟨x,hx,_⟩ := cyclic a ha
        exact (hd x).elim hx hx)
      have cardinal := Nat.card_congr (cyclesExercise17OrbitsToFactors g one)
      rw [Nat.card_eq_finsetCard, ← exactL, List.toFinset_card_of_nodup nodup] at cardinal
      exact cardinal.symm.trans (cyclesExercise17NumberAndDivisibility g).1
    have inS : c ∈ cyclesOrbitFactors τ := exactL ▸ List.mem_toFinset.mpr hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp inS
    have same := cyclesFactorSupportIsOrbit (cyclic _ hc) x
      (by rw [cycleOf_apply_self]; exact mem_supportFinset_iff.mp hx)
      (fun y hy => product ▸ eq_on_supportFinset_mem_disjoint hc disjoint y (mem_supportFinset_iff.mpr hy))
    rw [(cyclic _ hc).orderOf]
    rw [← Nat.card_eq_finsetCard]
    have he := Nat.card_congr (Equiv.cast (congrArg (fun S : Set G => ↥S) same))
    exact he.trans (cyclesExercise17CardOrbit g x)

private abbrev CyclesEx17S3 := Perm (Fin 3)
private def cyclesExercise17ThreeCycle : CyclesEx17S3 := List.formPerm [0,1,2]

theorem cyclesExercise17S3TwoThreeCycles :
    ∀ t : CyclesEx17S3, t.IsSwap →
      ∀ x : CyclesEx17S3,
        (x=1 ∨ x=cyclesExercise17ThreeCycle ∨ x=cyclesExercise17ThreeCycle^2) ∨
        (x=t ∨ x=cyclesExercise17ThreeCycle*t ∨ x=cyclesExercise17ThreeCycle^2*t) := by
  intro t ht x
  obtain ⟨a,b,ab,rfl⟩ := ht
  exact (by decide : ∀ a b : Fin 3, a≠b → ∀ x : CyclesEx17S3,
    (x=1 ∨ x=cyclesExercise17ThreeCycle ∨ x=cyclesExercise17ThreeCycle^2) ∨
    (x=swap a b ∨ x=cyclesExercise17ThreeCycle*swap a b ∨ x=cyclesExercise17ThreeCycle^2*swap a b))
    a b ab x

theorem cyclesExercise17S3ThreeCycleOrder : orderOf cyclesExercise17ThreeCycle=3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide) (by decide)

end Exercise17

end

section

open Equiv Equiv.Perm

section Exercise18

variable {X : Type*}

def cyclesExercise18Finitary (X : Type*) : Subgroup (Perm X) where
  carrier := {σ | {x | σ x≠x}.Finite}
  one_mem' := by
    change {x : X | (1 : Perm X) x≠x}.Finite
    simp
  mul_mem' {σ τ} hσ hτ := by
    apply (hσ.union hτ).subset
    intro x h
    change σ (τ x)≠x at h
    by_cases e : τ x=x
    · exact Or.inl (by rwa [e] at h)
    · exact Or.inr e
  inv_mem' {σ} h := by
    apply h.subset
    intro x hx ex
    exact hx ((congrArg σ.symm ex).symm.trans (σ.symm_apply_apply x))

private theorem cyclesExercise18ListFixes {L : List (Perm X)} {x : X}
    (fixes : ∀ c ∈ L, c x=x) : L.prod x=x := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    rw [List.prod_cons, Perm.mul_apply, ih (fun d hd => fixes d (List.mem_cons_of_mem _ hd))]
    exact fixes c (List.mem_cons_self ..)

private theorem cyclesExercise18DisjointListEvaluation {L : List (Perm X)}
    (D : L.Pairwise Disjoint) {c : Perm X} (mem : c∈L) {x : X} (moved : c x≠x) :
    L.prod x=c x := by
  induction L with
  | nil => simp at mem
  | cons d L ih =>
    rw [List.pairwise_cons] at D
    rcases List.mem_cons.mp mem with rfl|hc
    · rw [List.prod_cons, Perm.mul_apply, cyclesExercise18ListFixes (fun a ha =>
        ((D.1 a ha) x).resolve_left moved)]
    · rw [List.prod_cons, Perm.mul_apply, ih D.2 hc]
      refine ((D.1 c hc) (c x)).resolve_right ?_
      exact c.injective.ne moved

private theorem cyclesExercise18FoundSupport {p : X → Prop} (c : Perm X)
    (contained : ∀ x, c x≠x → p x) : ∀ x, p (c x) ↔ p x := by
  intro x
  by_cases fixed : c x=x
  · rw [fixed]
  · have movedNext : c (c x)≠c x := c.injective.ne fixed
    exact ⟨fun _ => contained x fixed, fun _ => contained _ movedNext⟩

private theorem cyclesExercise18ExtendReflectCycle {p : X → Prop} [DecidablePred p]
    (c : Perm (Subtype p)) :
    (Equiv.Perm.ofSubtype c).IsCycle ↔ c.IsCycle := by
  constructor
  · rintro ⟨x,hx,orbit⟩
    have inS : p x := by
      by_contra hp
      exact hx (Equiv.Perm.ofSubtype_apply_of_not_mem c hp)
    let a : Subtype p := ⟨x,inS⟩
    refine ⟨a,?_,?_⟩
    · intro he
      apply hx
      exact (Equiv.Perm.ofSubtype_apply_coe c a).trans (congrArg Subtype.val he)
    · intro b hb
      have moved : Equiv.Perm.ofSubtype c b.val ≠ b.val := by
        intro he
        apply hb
        exact Subtype.ext ((Equiv.Perm.ofSubtype_apply_coe c b).symm.trans he)
      exact (Equiv.Perm.sameCycle_extendDomain (f := Equiv.refl (Subtype p))).mp (orbit moved)
  · exact Equiv.Perm.IsCycle.extendDomain (Equiv.refl (Subtype p))

private theorem cyclesExercise18ExtendReflectDisjoint {p : X → Prop} [DecidablePred p]
    (a b : Perm (Subtype p)) :
    Disjoint (Equiv.Perm.ofSubtype a) (Equiv.Perm.ofSubtype b) ↔ Disjoint a b := by
  constructor
  · intro h x
    rcases h x.val with ha|hb
    · exact Or.inl (Subtype.ext ((Equiv.Perm.ofSubtype_apply_coe a x).symm.trans ha))
    · exact Or.inr (Subtype.ext ((Equiv.Perm.ofSubtype_apply_coe b x).symm.trans hb))
  · intro h x
    by_cases hp : p x
    · rcases h ⟨x,hp⟩ with ha|hb
      · exact Or.inl ((Equiv.Perm.ofSubtype_apply_of_mem a hp).trans (congrArg Subtype.val ha))
      · exact Or.inr ((Equiv.Perm.ofSubtype_apply_of_mem b hp).trans (congrArg Subtype.val hb))
    · exact Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem a hp)

/-- Part (c) restricts to the finite moved set, decomposes there and extends the factors. -/
theorem cyclesExercise18FiniteSupportDecomposition (σ : Perm X)
    (finite : σ∈cyclesExercise18Finitary X) :
    ∃ L : List (Perm X), L.prod=σ ∧ (∀ c ∈ L, c.IsCycle) ∧ L.Pairwise Disjoint := by
  classical
  let p (x : X) := σ x≠x
  let _ : Finite (Subtype p) := Set.Finite.to_subtype finite
  let _ : Fintype (Subtype p) := Fintype.ofFinite _
  let σ' := σ.subtypePerm (cyclesExercise18FoundSupport σ (fun _ hx => hx))
  let E : Perm (Subtype p) →* Perm X := Equiv.Perm.ofSubtype
  have full : E σ'=σ := Equiv.Perm.ofSubtype_subtypePerm _ (fun _ hx => hx)
  obtain ⟨L,_,product,cyclic,disjoint⟩ := cyclesDecompositionFromOrbitFactors σ'
  refine ⟨L.map E, ?_, ?_, ?_⟩
  · rw [← map_list_prod,product,full]
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact (cyclesExercise18ExtendReflectCycle a).mpr (cyclic a ha)
  · apply List.pairwise_map.mpr (disjoint.imp _)
    intro a b d
    exact (cyclesExercise18ExtendReflectDisjoint a b).mpr d

theorem cyclesExercise18FiniteSupportUniqueness (σ : Perm X)
    (finite : σ∈cyclesExercise18Finitary X) (L R : List (Perm X))
    (pL : L.prod=σ) (pR : R.prod=σ) (cL : ∀ c ∈ L, c.IsCycle)
    (cR : ∀ c ∈ R, c.IsCycle) (dL : L.Pairwise Disjoint) (dR : R.Pairwise Disjoint) :
    L.Perm R := by
  classical
  let p (x : X) := σ x≠x
  let _ : Finite (Subtype p) := Set.Finite.to_subtype finite
  let _ : Fintype (Subtype p) := Fintype.ofFinite _
  let σ' := σ.subtypePerm (cyclesExercise18FoundSupport σ (fun _ hx => hx))
  let E : Perm (Subtype p) →* Perm X := Equiv.Perm.ofSubtype
  have full : E σ'=σ := Equiv.Perm.ofSubtype_subtypePerm _ (fun _ hx => hx)
  have liftFactors (W : List (Perm X)) (inside : ∀ d ∈ W, ∀ x, d x≠x → p x) :
      ∃ V : List (Perm (Subtype p)), V.map E=W := by
    induction W with
    | nil => exact ⟨[],rfl⟩
    | cons c W ih =>
      have cinside := inside c (List.mem_cons_self ..)
      obtain ⟨V,hV⟩ := ih (fun d hd => inside d (List.mem_cons_of_mem _ hd))
      let a := c.subtypePerm (cyclesExercise18FoundSupport c cinside)
      have ha : E a=c := Equiv.Perm.ofSubtype_subtypePerm _ cinside
      exact ⟨a::V, by rw [List.map_cons,ha,hV]⟩
  have pull (W : List (Perm X)) (product : W.prod=σ)
      (cyclic : ∀ c∈W, c.IsCycle) (disjoint : W.Pairwise Disjoint) :
      ∃ V : List (Perm (Subtype p)), V.map E=W ∧ V.prod=σ' ∧
        (∀ c∈V, c.IsCycle) ∧ V.Pairwise Disjoint := by
    obtain ⟨V,rfl⟩ := liftFactors W (fun d hd x hx => by
      have e := cyclesExercise18DisjointListEvaluation disjoint hd hx
      exact fun he => hx (e.symm.trans (congrArg (fun z : Perm X => z x) product |>.trans he)))
    refine ⟨V,rfl,?_,?_,?_⟩
    · apply (Equiv.Perm.ofSubtype_injective (p:=p))
      change E V.prod=E σ'
      rw [map_list_prod,product,full]
    · intro a ha
      exact (cyclesExercise18ExtendReflectCycle a).mp (cyclic _ (List.mem_map_of_mem ha))
    · exact (List.pairwise_map.mp disjoint).imp (fun {a b} d =>
        (cyclesExercise18ExtendReflectDisjoint a b).mp d)
  obtain ⟨L',rfl,pL',cL',dL'⟩ := pull L pL cL dL
  obtain ⟨R',rfl,pR',cR',dR'⟩ := pull R pR cR dR
  have nodup (W : List (Perm (Subtype p))) (cyclic : ∀ c ∈ W, c.IsCycle)
      (disjoint : W.Pairwise Disjoint) : W.Nodup :=
    disjoint.imp_of_mem (fun {a b} ha _ h e => by
      subst b
      obtain ⟨x,hx,_⟩ := cyclic a ha
      exact (h x).elim hx hx)
  have he := (cyclesAnyDisjointFactorsAreOrbitFactors σ' L' pL' cL' dL').trans
    (cyclesAnyDisjointFactorsAreOrbitFactors σ' R' pR' cR' dR').symm
  have pm := (List.perm_ext_iff_of_nodup (nodup L' cL' dL') (nodup R' cR' dR')).mpr
    (fun c => by rw [← List.mem_toFinset, he, List.mem_toFinset])
  exact pm.map E

private def cyclesExercise18Adjacent (n : ℕ) : ℕ :=
  if n%2=0 then n+1 else n-1

private theorem cyclesExercise18AdjacentInvolutive : Function.Involutive cyclesExercise18Adjacent := by
  intro n
  unfold cyclesExercise18Adjacent
  split_ifs <;> omega

private def cyclesExercise18NatSwap : Perm ℕ := cyclesExercise18AdjacentInvolutive.toPerm _

noncomputable def cyclesExercise18InfinitePairs [Infinite X] : Perm X :=
  cyclesExercise18NatSwap.viaEmbedding (Infinite.natEmbedding X)

theorem cyclesExercise18InfinitePairsMovesInfinitely [Infinite X] :
    cyclesExercise18InfinitePairs (X:=X) ∉ cyclesExercise18Finitary X := by
  let f (n : ℕ) : X := Infinite.natEmbedding X (2*n)
  have inj : Function.Injective f := fun a b h => by
    have e := (Infinite.natEmbedding X).injective h
    omega
  intro finite
  apply (Set.infinite_range_of_injective inj)
  apply finite.subset
  rintro x ⟨n,rfl⟩
  change cyclesExercise18NatSwap.viaEmbedding (Infinite.natEmbedding X)
    (Infinite.natEmbedding X (2*n)) ≠ Infinite.natEmbedding X (2*n)
  rw [Equiv.Perm.viaEmbedding_apply]
  apply (Infinite.natEmbedding X).injective.ne
  change cyclesExercise18Adjacent (2*n)≠2*n
  unfold cyclesExercise18Adjacent
  split_ifs <;> omega

theorem cyclesExercise18InfinitePairsOrbits [Infinite X] (x : X) :
    {y | (cyclesExercise18InfinitePairs (X:=X)).SameCycle x y} =
      {x, cyclesExercise18InfinitePairs (X:=X) x} := by
  let E := Equiv.Perm.viaEmbeddingHom (Infinite.natEmbedding X)
  let t := cyclesExercise18InfinitePairs (X:=X)
  have sq : t^2=1 := by
    have h : cyclesExercise18NatSwap^2=1 :=
      Equiv.ext (fun n => cyclesExercise18AdjacentInvolutive n)
    change (E cyclesExercise18NatSwap)^2=1
    rw [← map_pow,h,map_one]
  ext y
  change t.SameCycle x y ↔ y=x ∨ y=t x
  constructor
  · rintro ⟨k,rfl⟩
    have rem := Int.emod_add_mul_ediv k 2
    have he : t^k=t^(k%2) := by
      calc
        t^k = t^(k%2 + 2*(k/2)) := congrArg (fun n : ℤ => t^n) rem.symm
        _ = t^(k%2) := by rw [zpow_add,zpow_mul,show t^(2:ℤ)=1 by exact sq,one_zpow,mul_one]
    rw [he]
    have cases : k%2=0 ∨ k%2=1 := by omega
    rcases cases with h|h
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h])
  · rintro (rfl|rfl)
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩

theorem cyclesExercise18FinitaryProper [Infinite X] : cyclesExercise18Finitary X≠⊤ :=
  fun eq => cyclesExercise18InfinitePairsMovesInfinitely (eq.symm ▸ Subgroup.mem_top _)

end Exercise18

end

section

open Equiv Equiv.Perm

section Exercise19

private def cyclesExercise19OutPos (m : ℕ) (i : Fin (2*m)) : Fin (2*m) :=
  ⟨if i.val < m then 2*i.val else 2*(i.val-m)+1, by
    have := i.isLt
    split_ifs <;> omega⟩

private def cyclesExercise19OutUnshuffle (m : ℕ) (i : Fin (2*m)) : Fin (2*m) :=
  ⟨if i.val%2=0 then i.val/2 else i.val/2+m, by
    have := i.isLt
    split_ifs <;> omega⟩

/-- Zero-based out-shuffle interleaves the top half in the even positions. -/
def cyclesExercise19Out (m : ℕ) : Perm (Fin (2*m)) where
  toFun := cyclesExercise19OutPos m
  invFun := cyclesExercise19OutUnshuffle m
  left_inv i := by
    apply Fin.ext
    have h := i.isLt
    dsimp [cyclesExercise19OutPos,cyclesExercise19OutUnshuffle]
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    have h := i.isLt
    dsimp [cyclesExercise19OutPos,cyclesExercise19OutUnshuffle]
    split_ifs <;> omega

private def cyclesExercise19InPos (m : ℕ) (i : Fin (2*m)) : Fin (2*m) :=
  ⟨if i.val < m then 2*i.val+1 else 2*(i.val-m), by
    have := i.isLt
    split_ifs <;> omega⟩

private def cyclesExercise19InUnshuffle (m : ℕ) (i : Fin (2*m)) : Fin (2*m) :=
  ⟨if i.val%2=0 then i.val/2+m else i.val/2, by
    have := i.isLt
    split_ifs <;> omega⟩

/-- The in-shuffle puts the top half in the odd positions in zero-based indexing. -/
def cyclesExercise19In (m : ℕ) : Perm (Fin (2*m)) where
  toFun := cyclesExercise19InPos m
  invFun := cyclesExercise19InUnshuffle m
  left_inv i := by
    apply Fin.ext
    have h := i.isLt
    dsimp [cyclesExercise19InPos,cyclesExercise19InUnshuffle]
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    have h := i.isLt
    dsimp [cyclesExercise19InPos,cyclesExercise19InUnshuffle]
    split_ifs <;> omega

theorem cyclesExercise19OutModulo (m : ℕ) (i : Fin (2*m)) :
    (cyclesExercise19Out m i).val =
      if i.val=2*m-1 then i.val else (2*i.val)%(2*m-1) := by
  have bound := i.isLt
  have pos : 0 < 2*m-1 := by omega
  change (if i.val < m then 2*i.val else 2*(i.val-m)+1) = _
  split_ifs with top bottom bottom
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]
  · omega
  · rw [show 2*i.val=2*(i.val-m)+1+(2*m-1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem cyclesExercise19InModulo (m : ℕ) (i : Fin (2*m)) :
    (cyclesExercise19In m i).val+1 = (2*(i.val+1))%(2*m+1) := by
  have bound := i.isLt
  change (if i.val < m then 2*i.val+1 else 2*(i.val-m))+1=_
  split_ifs with top
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show 2*(i.val+1)=2*(i.val-m)+1+(2*m+1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private def cyclesExercise19InnerEmbedding (m : ℕ) : Fin (2*m) ↪ Fin (2*(m+1)) where
  toFun i := ⟨i.val+1,by have := i.isLt; omega⟩
  inj' := fun a b h => Fin.ext (by
    have e := congrArg Fin.val h
    change a.val+1=b.val+1 at e
    omega)

theorem cyclesExercise19OutOnInterior (m : ℕ) :
    cyclesExercise19Out (m+1) =
      (cyclesExercise19In m).viaEmbedding (cyclesExercise19InnerEmbedding m) := by
  apply Equiv.ext
  intro i
  have ib := i.isLt
  by_cases lo : i.val=0
  · have hnot : i ∉ Set.range (cyclesExercise19InnerEmbedding m) := by
      rintro ⟨j,rfl⟩
      change j.val+1=0 at lo
      omega
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hnot]
    apply Fin.ext
    rw [cyclesExercise19OutModulo]
    simp [lo]
  · by_cases hi : i.val=2*m+1
    · have hnot : i ∉ Set.range (cyclesExercise19InnerEmbedding m) := by
        rintro ⟨j,rfl⟩
        have jlt := j.isLt
        change j.val+1=2*m+1 at hi
        omega
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hnot]
      apply Fin.ext
      rw [cyclesExercise19OutModulo, ite_eq_left (by omega)]
    · let j : Fin (2*m) := ⟨i.val-1,by omega⟩
      have image : cyclesExercise19InnerEmbedding m j=i := Fin.ext (by
        change i.val-1+1=i.val
        omega)
      rw [← image, Equiv.Perm.viaEmbedding_apply]
      apply Fin.ext
      change (cyclesExercise19Out (m+1) (cyclesExercise19InnerEmbedding m j)).val =
        (cyclesExercise19In m j).val+1
      rw [cyclesExercise19OutModulo,cyclesExercise19InModulo]
      have h : (cyclesExercise19InnerEmbedding m j).val ≠ 2*(m+1)-1 := by
        have := j.isLt
        change j.val+1 ≠ _
        omega
      rw [ite_eq_right h]
      congr 1

/-- The written lists are the exact permutations; in-shuffle labels have been shifted by one. -/
theorem cyclesExercise19Tables :
    cyclesExercise19Out 3=List.formPerm ([1,2,4,3] : List (Fin 6)) ∧
    cyclesExercise19In 3=
      List.formPerm ([0,1,3] : List (Fin 6))*List.formPerm [2,5,4] ∧
    cyclesExercise19Out 4=
      List.formPerm ([1,2,4] : List (Fin 8))*List.formPerm [3,6,5] ∧
    cyclesExercise19In 4=
      List.formPerm ([0,1,3,7,6,4] : List (Fin 8))*List.formPerm [2,5] ∧
    cyclesExercise19Out 5=
      List.formPerm ([1,2,4,8,7,5] : List (Fin 10))*List.formPerm [3,6] ∧
    cyclesExercise19In 5=List.formPerm ([0,1,3,7,4,9,8,6,2,5] : List (Fin 10)) := by decide

private theorem cyclesExercise19PositiveReturns {X : Type*}
    (σ : Perm X) (k : ℕ) (pos : 0 < k) (point : X)
    (test : σ^k=1) (short : ∀ i, 0 < i → i < k → (σ^i) point≠point) :
    orderOf σ=k := by
  apply (orderOf_eq_iff pos).mpr
  exact ⟨test,fun i hi hp h => short i hp hi (congrArg (fun e : Perm X => e point) h)⟩

theorem cyclesExercise19EightCardReturns (k : ℕ) :
    (cyclesExercise19Out 4 ^ k=1 ↔ 3∣k) ∧ (cyclesExercise19In 4 ^ k=1 ↔ 6∣k) := by
  have out := cyclesExercise19PositiveReturns (cyclesExercise19Out 4) 3 (by decide)
    (1 : Fin 8) (by decide)
    (by intro i hi h; interval_cases i <;> decide)
  have inn := cyclesExercise19PositiveReturns (cyclesExercise19In 4) 6 (by decide)
    (0 : Fin 8) (by decide)
    (by intro i hi h; interval_cases i <;> decide)
  exact ⟨orderOf_dvd_iff_pow_eq_one.symm.trans (out ▸ Iff.rfl),
    orderOf_dvd_iff_pow_eq_one.symm.trans (inn ▸ Iff.rfl)⟩

theorem cyclesExercise19FiftyTwoCardReturns :
    orderOf (cyclesExercise19Out 26)=8 :=
  cyclesExercise19PositiveReturns (cyclesExercise19Out 26) 8 (by decide)
    (1 : Fin 52) (by decide)
    (by intro i hi h; interval_cases i <;> decide)

theorem cyclesExercise19InPowerModulo (m : ℕ) (i : Fin (2*m)) (k : ℕ) :
    ((cyclesExercise19In m^k) i).val+1 = (2^k*(i.val+1))%(2*m+1) := by
  induction k with
  | zero =>
    have bounds := i.isLt
    simp [Nat.mod_eq_of_lt (by omega : i.val+1 < 2*m+1)]
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,cyclesExercise19InModulo,ih,
      Nat.mul_mod_mod, pow_succ',mul_assoc]

theorem cyclesExercise19InUnitPositionPeriod (m : ℕ) (i : Fin (2*m)) (k : ℕ)
    (coprime : (i.val+1).Coprime (2*m+1)) :
    ((cyclesExercise19In m)^k) i=i ↔ (2 : ZMod (2*m+1))^k=1 := by
  let M := 2*m+1
  let v : ZMod M := ((i.val+1 : ℕ) : ZMod M)
  have size := i.isLt
  have unit : IsUnit v := (ZMod.isUnit_iff_coprime _ _).mpr coprime
  have mod : ((cyclesExercise19In m)^k) i=i ↔ (2^k*(i.val+1))%M=(i.val+1)%M := by
    constructor
    · intro h
      rw [← cyclesExercise19InPowerModulo m i k,h,Nat.mod_eq_of_lt (by dsimp [M]; omega)]
    · intro h
      apply Fin.ext
      apply Nat.add_right_cancel (m:=1)
      rw [cyclesExercise19InPowerModulo]
      have small : i.val+1 < M := by dsimp [M]; omega
      rw [Nat.mod_eq_of_lt small] at h
      exact h
  rw [mod,← ZMod.natCast_eq_natCast_iff',Nat.cast_mul,Nat.cast_pow]
  change (2 : ZMod M)^k*v=v ↔ (2 : ZMod M)^k=1
  constructor
  · intro h
    apply unit.mul_right_cancel
    exact h.trans (one_mul v).symm
  · intro h
    rw [h,one_mul]

end Exercise19

end

section

open Equiv Equiv.Perm

section Exercise20

private abbrev CyclesEx20Spellings (n k : ℕ) :=
  {e : Fin (k+1) ↪ Fin (n+1) // e 0 = 0}

private abbrev CyclesEx20Remainder {n k : ℕ} (e : CyclesEx20Spellings n k) :=
  {x : Fin (n+1) // x ∉ Set.range e.val}

abbrev CyclesExercise20Pointed (n k : ℕ) :=
  {p : Perm (Fin (n+1)) // Nat.card {x : Fin (n+1) // p.SameCycle 0 x}=k+1}

private theorem cyclesExercise20FinRotatePower {k : ℕ} (i : Fin (k+1)) :
    ((finRotate (k+1))^i.val) 0=i := by
  change ((finRotate (k+1))^[i.val]) 0=i
  rw [← finCycle_eq_finRotate_iterate (k:=i)]
  exact zero_add i

private theorem cyclesExercise20MarkedPowers {n k : ℕ}
    (p : Perm (Fin (n+1))) (e : CyclesEx20Spellings n k)
    (action : ∀ i, p (e.val i) = e.val (finRotate (k+1) i)) (j : ℕ) :
    (p^j) 0 = e.val (((finRotate (k+1))^j) 0) := by
  induction j with
  | zero => exact e.property.symm
  | succ j ih =>
    rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih,action]

private theorem cyclesExercise20PeriodFromCycleAction {n k : ℕ}
    (p : Perm (Fin (n+1))) (e : CyclesEx20Spellings n k)
    (action : ∀ i, p (e.val i) = e.val (finRotate (k+1) i)) :
    Nat.card {x : Fin (n+1) // p.SameCycle 0 x}=k+1 := by
  classical
  have full : (p^(k+1)) 0=0 := by
    rw [cyclesExercise20MarkedPowers p e action, pow_succ', Perm.mul_apply,
      show ((finRotate (k+1))^k) 0=Fin.last k from cyclesExercise20FinRotatePower (Fin.last k),
      finRotate_last,e.property]
  let has : ∃ n : ℕ, 0<n ∧ (p^n) 0=0 := ⟨k+1,by omega,full⟩
  have length : cyclesLeastReturn p 0 has=k+1 := by
    have le : cyclesLeastReturn p 0 has ≤ k+1 := by
      have hd := (cyclesReturnExponentsExactlyMultiples p 0 has ((k+1 : ℕ) : ℤ)).mp
        (by rwa [zpow_natCast])
      exact Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd)
    have pos := cyclesLeastReturnSpec p 0 has |>.1
    have ret := cyclesLeastReturnSpec p 0 has |>.2
    by_contra he
    have lt : cyclesLeastReturn p 0 has < k+1 := by omega
    let j : Fin (k+1) := ⟨cyclesLeastReturn p 0 has, lt⟩
    rw [cyclesExercise20MarkedPowers p e action,
      show ((finRotate (k+1))^(cyclesLeastReturn p 0 has)) 0=j from cyclesExercise20FinRotatePower j] at ret
    have j0 := congrArg Fin.val (e.val.injective (ret.trans e.property.symm))
    change cyclesLeastReturn p 0 has=0 at j0
    omega
  exact (Nat.card_congr (cyclesOrbitPeriodCoordinates p 0 has)).symm.trans
    ((Nat.card_fin _).trans length)

noncomputable def cyclesExercise20Build {n k : ℕ} (e : CyclesEx20Spellings n k)
    (s : Perm (CyclesEx20Remainder e)) : Perm (Fin (n+1)) := by
  classical
  exact (finRotate (k+1)).viaEmbedding e.val * Equiv.Perm.ofSubtype s

private theorem cyclesExercise20BuildCycle {n k : ℕ} (e : CyclesEx20Spellings n k)
    (s : Perm (CyclesEx20Remainder e)) (i : Fin (k+1)) :
    cyclesExercise20Build e s (e.val i)=e.val (finRotate (k+1) i) := by
  classical
  rw [cyclesExercise20Build,Perm.mul_apply]
  have outside : ¬ (e.val i ∉ Set.range e.val) := not_not.mpr ⟨i,rfl⟩
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem s outside, Equiv.Perm.viaEmbedding_apply]

private theorem cyclesExercise20BuildOutside {n k : ℕ} (e : CyclesEx20Spellings n k)
    (s : Perm (CyclesEx20Remainder e)) (i : CyclesEx20Remainder e) :
    cyclesExercise20Build e s i.val=(s i).val := by
  classical
  rw [cyclesExercise20Build,Perm.mul_apply,Equiv.Perm.ofSubtype_apply_coe,
    Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (s i).property]

private theorem cyclesExercise20CodeInjective (n k : ℕ) :
    Function.Injective (fun c : Σ e : CyclesEx20Spellings n k, Perm (CyclesEx20Remainder e) =>
      cyclesExercise20Build c.1 c.2) := by
  rintro ⟨e,s⟩ ⟨e',s'⟩ eq
  change cyclesExercise20Build e s=cyclesExercise20Build e' s' at eq
  have he : e=e' := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    have l := cyclesExercise20MarkedPowers (cyclesExercise20Build e s) e
      (cyclesExercise20BuildCycle e s) i.val
    have r := cyclesExercise20MarkedPowers (cyclesExercise20Build e' s') e'
      (cyclesExercise20BuildCycle e' s') i.val
    rw [eq, cyclesExercise20FinRotatePower, r, cyclesExercise20FinRotatePower] at l
    exact l.symm
  subst e'
  suffices s=s' from congrArg (Sigma.mk e) this
  apply Equiv.ext
  intro i
  exact Subtype.ext ((cyclesExercise20BuildOutside e s i).symm.trans
    ((congrArg (fun p : Perm (Fin (n+1)) => p i.val) eq).trans (cyclesExercise20BuildOutside e s' i)))

private theorem cyclesExercise20CodeSurjective (n k : ℕ) (p : CyclesExercise20Pointed n k) :
    ∃ c : Σ e : CyclesEx20Spellings n k, Perm (CyclesEx20Remainder e),
      cyclesExercise20Build c.1 c.2=p.val := by
  classical
  let σ := p.val
  let returns := cyclesFiniteSetHasPositiveReturn σ (0 : Fin (n+1))
  let len := cyclesLeastReturn σ 0 returns
  let coord := cyclesOrbitPeriodCoordinates σ 0 returns
  have length : len=k+1 := by
    have hc := Nat.card_congr coord
    rw [Nat.card_fin] at hc
    exact hc.trans p.property
  let f := (finCongr length.symm).trans coord
  let e : CyclesEx20Spellings n k := ⟨f.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩,rfl⟩
  have ev (i : Fin (k+1)) : e.val i=(σ^i.val) 0 := rfl
  have ran (x : Fin (n+1)) : x ∈ Set.range e.val ↔ σ.SameCycle 0 x := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (f i).property
    · intro hx
      obtain ⟨i,h⟩ := f.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val h⟩
  let s := σ.subtypePerm (p:=fun x => x ∉ Set.range e.val) (by
    intro x
    rw [ran,ran,sameCycle_apply_right])
  refine ⟨⟨e,s⟩,Equiv.ext fun x => ?_⟩
  by_cases hx : x ∈ Set.range e.val
  · obtain ⟨i,rfl⟩ := hx
    rw [cyclesExercise20BuildCycle, ev, ev, ← Perm.mul_apply, ← pow_succ']
    have bound := i.isLt
    by_cases last : i=Fin.last k
    · subst i
      rw [finRotate_last]
      change (σ^0) 0 = (σ^(k+1)) 0
      symm
      have ret := (cyclesLeastReturnSpec σ 0 returns).2
      change (σ^len) 0=0 at ret
      rwa [length] at ret
    · rw [coe_finRotate_of_ne_last last]
  · exact cyclesExercise20BuildOutside e s ⟨x,hx⟩

/-- The marked cycle spelling and the permutation of its complement are independent. -/
noncomputable def cyclesExercise20Codes (n k : ℕ) :
    (Σ e : CyclesEx20Spellings n k, Perm (CyclesEx20Remainder e)) ≃ CyclesExercise20Pointed n k :=
  Equiv.ofBijective (fun c => ⟨cyclesExercise20Build c.1 c.2,
    cyclesExercise20PeriodFromCycleAction _ c.1 (cyclesExercise20BuildCycle c.1 c.2)⟩)
    ⟨fun _ _ h => cyclesExercise20CodeInjective n k (congrArg Subtype.val h),
     fun p => let ⟨c,h⟩ := cyclesExercise20CodeSurjective n k p
       ⟨c,Subtype.ext h⟩⟩

private def cyclesExercise20AfterZero (n k : ℕ) :
    CyclesEx20Spellings n k ≃ (Fin k ↪ Fin n) where
  toFun e :=
    { toFun := fun i => (e.val i.succ).pred (fun h => Fin.succ_ne_zero i
        (e.val.injective (h.trans e.property.symm)))
      inj' := fun i j he => Fin.succ_injective _
        (e.val.injective (by simpa only [Fin.succ_pred] using congrArg Fin.succ he)) }
  invFun e :=
    ⟨{ toFun := Fin.cases 0 (fun i => (e i).succ)
       inj' := by
         intro i j
         refine Fin.cases ?_ (fun a => ?_) i
         · refine Fin.cases (fun _ => rfl) (fun b h => ?_) j
           exact ((Fin.succ_ne_zero (e b)) h.symm).elim
         · refine Fin.cases (fun h => ?_) (fun b h => ?_) j
           · exact ((Fin.succ_ne_zero (e a)) h).elim
           · exact congrArg Fin.succ (e.injective (Fin.succ_injective _ h)) },rfl⟩
  left_inv e := Subtype.ext (Function.Embedding.ext (Fin.cases e.property.symm (fun i =>
    Fin.succ_pred (e.val i.succ) (fun h => Fin.succ_ne_zero i
      (e.val.injective (h.trans e.property.symm))))))
  right_inv e := Function.Embedding.ext (fun i => Fin.pred_succ (e i) (h:=Fin.succ_ne_zero (e i)))

private theorem cyclesExercise20NumberOfSpellings (n k : ℕ) :
    Nat.card (CyclesEx20Spellings n k) = n.descFactorial k := by
  rw [Nat.card_congr (cyclesExercise20AfterZero n k),Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

private theorem cyclesExercise20NumberOfRemainderPerms {n k : ℕ} (e : CyclesEx20Spellings n k) :
    Nat.card (Perm (CyclesEx20Remainder e)) = (n-k).factorial := by
  classical
  let S := Set.range e.val
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (↥Sᶜ : Type) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_perm]
  change (Fintype.card (↥Sᶜ : Type)).factorial=(n-k).factorial
  rw [Fintype.card_compl_set S,Fintype.card_fin]
  have c := Fintype.card_congr e.val.toEquivRange
  rw [Fintype.card_fin] at c
  rw [← c]
  congr 1
  omega

theorem cyclesExercise20UniformCount (n k : ℕ) (bound : k≤n) :
    Nat.card (CyclesExercise20Pointed n k)=n.factorial := by
  classical
  let : Fintype (CyclesEx20Spellings n k) := Fintype.ofFinite _
  rw [← Nat.card_congr (cyclesExercise20Codes n k),Nat.card_sigma]
  simp only [cyclesExercise20NumberOfRemainderPerms,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card,cyclesExercise20NumberOfSpellings,mul_comm]
  exact Nat.factorial_mul_descFactorial bound

theorem cyclesExercise20UniformSum (n : ℕ) :
    (∑ k : Fin (n+1), Nat.card (CyclesExercise20Pointed n k.val))=(n+1).factorial := by
  calc
    _ = ∑ _k : Fin (n+1), n.factorial := by
      apply Finset.sum_congr rfl
      intro k _
      exact cyclesExercise20UniformCount n k.val (Nat.le_of_lt_succ k.isLt)
    _ = _ := by simp [Nat.factorial_succ]

theorem cyclesExercise20UniformProbability (n k : ℕ) (bound : k≤n) :
    (Nat.card (CyclesExercise20Pointed n k) : ℚ) /
      (Nat.card (Perm (Fin (n+1))) : ℚ) = 1/(n+1 : ℚ) := by
  rw [cyclesExercise20UniformCount n k bound, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have nonzero : (n.factorial : ℚ)≠0 := by positivity
  field_simp [nonzero]

private def cyclesExercise20EnumerateOrbit (n : ℕ) (p : Perm (Fin (n+1))) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun x => ∃ j : Fin (n+1).factorial, (p^j.val) 0=x)

private theorem cyclesExercise20EnumerateOrbitExact (n : ℕ) (p : Perm (Fin (n+1))) (x : Fin (n+1)) :
    x∈cyclesExercise20EnumerateOrbit n p ↔ p.SameCycle 0 x := by
  simp only [cyclesExercise20EnumerateOrbit,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j.val, by rwa [zpow_natCast]⟩
  · intro h
    obtain ⟨j,jm,he⟩ := h.exists_pow_eq'
    have bound := Nat.le_of_dvd (Nat.card_pos (α:=Perm (Fin (n+1)))) (orderOf_dvd_natCard p)
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin] at bound
    exact ⟨⟨j,lt_of_lt_of_le jm bound⟩,he⟩

private theorem cyclesExercise20CountByEnumeration (n k : ℕ) :
    Nat.card (CyclesExercise20Pointed n k)=
      (Finset.univ.filter (fun p : Perm (Fin (n+1)) =>
        (cyclesExercise20EnumerateOrbit n p).card=k+1)).card := by
  have count (p : Perm (Fin (n+1))) :
      Nat.card {x : Fin (n+1) // p.SameCycle 0 x} =
        (cyclesExercise20EnumerateOrbit n p).card := by
    let e : {x : Fin (n+1) // p.SameCycle 0 x} ≃ cyclesExercise20EnumerateOrbit n p :=
      Equiv.subtypeEquivProp (funext fun x => propext (cyclesExercise20EnumerateOrbitExact n p x).symm)
    exact (Nat.card_congr e).trans (Nat.card_eq_finsetCard _)
  let e : CyclesExercise20Pointed n k ≃
      Finset.univ.filter (fun p : Perm (Fin (n+1)) => (cyclesExercise20EnumerateOrbit n p).card=k+1) :=
    Equiv.subtypeEquivProp (funext fun p => propext (by
      change Nat.card {x : Fin (n+1) // p.SameCycle 0 x}=k+1 ↔ _
      rw [count]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]))
  exact (Nat.card_congr e).trans (Nat.card_eq_finsetCard _)

theorem cyclesExercise20SmallTables :
    (∀ k : Fin 3, Nat.card (CyclesExercise20Pointed 2 k.val)=2) ∧
    (∀ k : Fin 4, Nat.card (CyclesExercise20Pointed 3 k.val)=6) := by
  simp only [cyclesExercise20CountByEnumeration]
  decide

end Exercise20

end

end Arche.Lessons.Permutations.Cycles
