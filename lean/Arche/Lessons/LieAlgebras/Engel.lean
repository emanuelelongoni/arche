import Mathlib

namespace Arche.Lessons.LieAlgebras.Engel
open LieAlgebra LieModule Submodule Module
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable (K : Type*) [Field K]

/-- ring.lie.engel.proof, steps 1 and 2, retaining the adjoint hypothesis in the induction. -/
theorem common (L : Type u) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (ha : ∀ x : L, _root_.IsNilpotent (ad K L x))
    (V : Type u) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [Nontrivial V] (hn : ∀ x : L, _root_.IsNilpotent (toEnd K L V x)) :
    ∃ v : V, v ≠ 0 ∧ ∀ x : L, ⁅x,v⁆ = 0 := by
  cases subsingleton_or_nontrivial L with
  | inl h =>
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact ⟨v,hv,fun x => by rw [Subsingleton.elim x 0, zero_lie]⟩
  | inr h =>
    obtain ⟨H,hH,hmax⟩ := (LieSubalgebra.wellFoundedGT_of_noetherian K L).has_min
      {A : LieSubalgebra K L | A ≠ ⊤} ⟨⊥,fun e => by obtain ⟨z,hz⟩ := exists_ne (0 : L); exact hz (show z ∈ (⊥ : LieSubalgebra K L) by rw [e]; trivial)⟩
    change H ≠ ⊤ at hH
    have ah (x : H) := H.isNilpotent_ad_of_isNilpotent_ad (x := x) (ha x)
    have : Nontrivial (L ⧸ H.toLieSubmodule) := Submodule.Quotient.nontrivial_iff.2 (by simpa)
    have nq (x : H) : _root_.IsNilpotent (toEnd K H (L ⧸ H.toLieSubmodule) x) := by
      apply Module.End.IsNilpotent.mapQ ?_ (ha x)
      intro z hz
      exact H.lie_mem x.property hz
    obtain ⟨q,hq,hq'⟩ := common H ah (L ⧸ H.toLieSubmodule) nq
    have lt : H < H.normalizer := by
      apply lt_of_le_of_ne H.le_normalizer
      rw [Ne, eq_comm, H.normalizer_eq_self_iff]
      intro e
      have m := (mem_maxTrivSubmodule K H _ q).mpr hq'
      rw [e] at m
      exact hq m
    obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_lt lt
    let B : LieSubalgebra K L :=
      { (K ∙ y) ⊔ H.toSubmodule with
        lie_mem' := fun {a b} => LieSubalgebra.lie_mem_sup_of_mem_normalizer hy }
    have hB : B = ⊤ := by
      by_contra hb
      apply hmax B hb
      exact lt_of_le_of_ne (show H ≤ B from fun _ hx => mem_sup_right hx)
        (fun e => hy' (e.symm ▸ (show y ∈ B from mem_sup_left (subset_span rfl))))
    obtain ⟨w,hw,hw'⟩ := common H ah V (fun x => hn x)
    let W := maxTrivSubmodule K H V
    have stable (v : V) (hv : v ∈ W) : ⁅y,v⁆ ∈ W := by
      rw [mem_maxTrivSubmodule] at hv ⊢
      intro x
      change ⁅x.val,⁅y,v⁆⁆ = 0
      have hm := (H.mem_normalizer_iff' y).mp hy x x.property
      rw [leibniz_lie, show ⁅⁅x.val,y⁆,v⁆ = 0 from hv ⟨_,hm⟩,
        show ⁅x.val,v⁆ = 0 from hv x, lie_zero, add_zero]
    let T := toEnd K L V y
    have kill (n : ℕ) (e : (T^n) w = 0) : ∃ v ∈ W, v ≠ 0 ∧ T v = 0 := by
      induction n with
      | zero => exact (hw (by simpa using e)).elim
      | succ n ih =>
        by_cases he : (T^n) w = 0
        · exact ih he
        have mem (i : ℕ) : (T^i) w ∈ W := by
          induction i with
          | zero => rw [pow_zero]; exact (mem_maxTrivSubmodule K H V w).mpr hw'
          | succ i hi => rw [pow_succ']; exact stable _ hi
        rw [pow_succ'] at e
        exact ⟨_,mem n,he,e⟩
    obtain ⟨n,en⟩ := hn y
    obtain ⟨v,hv,vn,vy⟩ := kill n (by change ((toEnd K L V y)^n) w = 0; rw [en]; rfl)
    refine ⟨v,vn,fun x => ?_⟩
    have hx : x ∈ B := by rw [hB]; trivial
    obtain ⟨a,ha',b,hb,rfl⟩ := mem_sup.mp (show x ∈ K ∙ y ⊔ H.toSubmodule from hx)
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp ha'
    rw [add_lie, smul_lie, show ⁅y,v⁆ = 0 from vy, smul_zero, zero_add]
    exact (mem_maxTrivSubmodule K H V v).mp hv ⟨b,hb⟩
termination_by finrank K L
decreasing_by
  all_goals
    rw [← finrank_top K L]
    exact Submodule.finrank_lt_finrank_of_lt (show H.toSubmodule < ⊤ from lt_top_iff_ne_top.mpr (by simpa))

variable (L : Type u) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- ring.lie.engel.proof, step 3. Strict triangularisation in a numbered basis. -/
theorem triangular (ha : ∀ x : L, _root_.IsNilpotent (ad K L x))
    (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule L V] [LieModule K L V]
    (hn : ∀ x : L, _root_.IsNilpotent (toEnd K L V x)) :
    ∃ (ι : Type) (b : Basis ι K V) (r : ι → ℕ), Function.Injective r ∧ (∀ i, r i < finrank K V) ∧
      ∀ (x : L) i j, r j ≤ r i → b.repr ⁅x, b j⁆ i = 0 := by
  cases subsingleton_or_nontrivial V with
  | inl h =>
    refine ⟨_, finBasis K V, Fin.val, Fin.val_injective, Fin.isLt, ?_⟩
    intro x i j _
    rw [Subsingleton.elim ⁅x, _⁆ (0 : V), map_zero, Finsupp.zero_apply]
  | inr h =>
    obtain ⟨v,vn,hv⟩ := common K L ha V hn
    let W : LieSubmodule K L V :=
      { toSubmodule := K ∙ v
        lie_mem := by
          intro x w hw
          obtain ⟨a,rfl⟩ := mem_span_singleton.mp hw
          rw [lie_smul, hv]
          simp }
    let b₁ : Basis Unit K W := (Basis.singleton Unit K).map
      (LinearEquiv.toSpanNonzeroSingleton K V v vn)
    have qn (x : L) : _root_.IsNilpotent (toEnd K L (V ⧸ W) x) := by
      apply Module.End.IsNilpotent.mapQ ?_ (hn x)
      exact fun _ hw => W.lie_mem hw
    obtain ⟨ι,b,r,hr,hrb,ht⟩ := triangular ha (V ⧸ W) qn
    let d := b₁.sumQuot b
    refine ⟨Unit ⊕ ι, d, Sum.elim (fun _ => 0) (fun i => r i + 1), ?_, ?_, ?_⟩
    · rintro (a|a) (c|c) <;> simp [hr.eq_iff]
    · have e := W.toSubmodule.finrank_quotient_add_finrank
      have one : finrank K W.toSubmodule = 1 := finrank_span_singleton vn
      change finrank K (V ⧸ W) + _ = _ at e
      rintro (_|i)
      · change 0 < _
        omega
      · change r i + 1 < _
        specialize hrb i
        omega
    · intro x i j hij
      cases i with
      | inl i =>
        cases j with
        | inr j => simp at hij
        | inl j =>
          have hz : ⁅x,d (Sum.inl j)⁆ = 0 := by
            rw [show d = b₁.sumQuot b from rfl, Basis.sumQuot_inl]
            obtain ⟨a,e⟩ := mem_span_singleton.mp (show (b₁ j).val ∈ K ∙ v from (b₁ j).property)
            rw [← e, lie_smul, hv, smul_zero]
          rw [hz,map_zero,Finsupp.zero_apply]
      | inr i =>
        rw [show d = b₁.sumQuot b from rfl, Basis.sumQuot_repr_inr]
        have eq (w : V) : W.toSubmodule.mkQ ⁅x,w⁆ = @Bracket.bracket L (V ⧸ W) _ x (W.toSubmodule.mkQ w) := rfl
        rw [eq]
        cases j with
        | inl j =>
          rw [Basis.sumQuot_inl, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr (b₁ j).property]
          simp
        | inr j =>
          rw [Submodule.mkQ_apply, Basis.sumQuot_inr]
          exact ht x i j (by simpa using hij)
termination_by finrank K V
decreasing_by
  have e := W.toSubmodule.finrank_quotient_add_finrank
  have one : finrank K W.toSubmodule = 1 := finrank_span_singleton vn
  change finrank K (V ⧸ W.toSubmodule) < _
  omega


/-- ring.lie.engel.proof (a), applied to the given algebra of operators. -/
theorem operators (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nontrivial V] (A : LieSubalgebra K (End K V))
    (h : ∀ x : A, _root_.IsNilpotent x.val) :
    (∃ v : V, v ≠ 0 ∧ ∀ x : A, x.val v = 0) ∧
    ∃ (ι : Type) (b : Basis ι K V) (r : ι → ℕ), Function.Injective r ∧
      (∀ i, r i < finrank K V) ∧ ∀ (x : A) i j, r j ≤ r i → b.repr (x.val (b j)) i = 0 := by
  have ha (x : A) : _root_.IsNilpotent (ad K A x) := by
    apply A.isNilpotent_ad_of_isNilpotent_ad
    rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right]
    -- Binomial expansion in the commuting left and right multiplications.
    have hl := (LinearMap.isNilpotent_mulLeft_iff K x.val).mpr (h x)
    have hr := (LinearMap.isNilpotent_mulRight_iff K x.val).mpr (h x)
    exact (LinearMap.commute_mulLeft_right x.val x.val).isNilpotent_sub hl hr
  exact ⟨common K A ha V h, triangular K A ha V h⟩

/-- ring.lie.engel.proof (b). Each bracket lowers the basis index. -/
theorem nilpotent (h : ∀ x : L, _root_.IsNilpotent (ad K L x)) :
    LieRing.IsNilpotent L := by
  classical
  obtain ⟨ι,b,r,_,hr,ht⟩ := triangular K L h L h
  let _ := FiniteDimensional.fintypeBasisIndex b
  let Z : LieSubmodule K L L := ⊥
  have step (n : ℕ) (j : ι) (hj : r j < n) : b j ∈ Z.ucs n := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      rw [LieSubmodule.ucs_succ, LieSubmodule.mem_normalizer]
      intro x
      rw [← b.sum_repr ⁅x,b j⁆]
      apply sum_mem
      intro i _
      by_cases e : r j ≤ r i
      · rw [ht x i j e, zero_smul]
        exact zero_mem _
      exact Submodule.smul_mem _ _ (ih i (by omega))
  apply (LieModule.isNilpotent_iff_exists_ucs_eq_top K).mpr
  refine ⟨finrank K L, eq_top_iff.mpr ?_⟩
  intro v _
  rw [← b.sum_repr v]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (step _ i (hr i))

/-- ring.lie.engel.proof. Both assertions with independently quantified spaces. -/
theorem engel :
    (∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
      (A : LieSubalgebra K (End K V)), (∀ x : A, _root_.IsNilpotent x.val) →
        (∃ v : V, v ≠ 0 ∧ ∀ x : A, x.val v = 0) ∧
        ∃ (ι : Type) (b : Basis ι K V) (r : ι → ℕ), Function.Injective r ∧
          (∀ i, r i < finrank K V) ∧ ∀ (x : A) i j, r j ≤ r i → b.repr (x.val (b j)) i = 0) ∧
    (∀ (G : Type u) [LieRing G] [LieAlgebra K G] [FiniteDimensional K G],
      (∀ x : G, _root_.IsNilpotent (ad K G x)) → LieRing.IsNilpotent G) :=
  ⟨fun V _ _ _ _ => operators K V, fun G _ _ _ => nilpotent K G⟩

end Arche.Lessons.LieAlgebras.Engel
