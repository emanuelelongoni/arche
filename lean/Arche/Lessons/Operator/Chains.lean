import Mathlib
namespace Arche.Lessons.Operator.Chains
open Module LinearMap
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
abbrev Idx {I : Type*} (m : I → ℕ) := Σ i, Fin (m i)

lemma tailRank {I : Type*} [Fintype I] (N : End K V) (m : I → ℕ) (v : I → V)
    (endv : ∀ i, (N^m i) (v i) = 0)
    (b : Basis (Idx m) K V) (hb : ∀ i j, b ⟨i,j⟩ = (N^j.val) (v i)) (k : ℕ) :
    finrank K (range (N^k)) = ∑ i, (m i - k) := by
  let t (a : Idx (fun i => m i-k)) : Idx m :=
    ⟨a.1,⟨k+a.2.val,by have : a.2.val < m a.1 - k := a.2.isLt; omega⟩⟩
  have inj : Function.Injective t := by
    rintro ⟨i,j⟩ ⟨l,r⟩ h
    obtain rfl : i = l := congrArg Sigma.fst h
    have := congrArg (fun x : Idx m => x.2.val) h
    simp [t] at this
    simp [Fin.ext this]
  have span : range (N^k) = Submodule.span K (Set.range (b ∘ t)) := by
    apply le_antisymm
    · rw [range_eq_map,← b.span_eq,Submodule.map_span,Submodule.span_le]
      rintro _ ⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩
      rw [hb,← mul_apply_eq_comp,← pow_add]
      by_cases h : k+j.val < m i
      · apply Submodule.subset_span
        exact ⟨⟨i,⟨j.val,by dsimp; omega⟩⟩,hb _ _⟩
      · rw [show k+j.val = k+j.val-m i + m i by omega,pow_add,mul_apply_eq_comp,endv,map_zero]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i,j⟩,rfl⟩
      exact ⟨(N^j.val) (v i), by simp [t,hb,pow_add,mul_apply_eq_comp]⟩
  rw [span,finrank_span_eq_card (b.linearIndependent.comp t inj)]
  simp [Idx,Fintype.card_sigma]

def count {I : Type*} [Fintype I] (m : I → ℕ) (k : ℕ) :=
  ∑ i, if k ≤ m i then 1 else 0

/-- lin.operator.chain-lengths.proof -/
theorem lengths {I : Type*} [Fintype I] (N : End K V) (m : I → ℕ) (v : I → V)
    (endv : ∀ i, (N^m i) (v i) = 0)
    (b : Basis (Idx m) K V) (hb : ∀ i j, b ⟨i,j⟩ = (N^j.val) (v i)) :
    let r := fun k : ℕ => finrank K (range (N^k))
    ∀ k : ℕ, count m (k+1) = r k - r (k+1) ∧
      (∑ i, if k+1 = m i then 1 else 0) = r k + r (k+1+1) - 2*r (k+1) := by
  intro r k
  have drop (l : ℕ) : count m (l+1) + r (l+1) = r l := by
    simp only [r,tailRank N m v endv b hb,count,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> omega
  have diff : (∑ i, if k+1 = m i then 1 else 0) + count m (k+1+1) = count m (k+1) := by
    unfold count
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega
  have := drop k
  have := drop (k+1)
  constructor <;> omega

def HasChains (N : End K V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (m : I → ℕ) (v : I → V), (∀ i, 0 < m i) ∧
    (∀ i, (N^m i) (v i) = 0) ∧
    ∃ b : Basis (Idx m) K V, ∀ i j, b ⟨i,j⟩ = (N^j.val) (v i)

lemma emptyChains (N : End K V) [Subsingleton V] : HasChains N :=
  ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,by simp,by simp,Basis.empty _,by simp⟩

lemma restricted (N : End K V) (h : IsNilpotent N) (W : Submodule K V)
    (inv : ∀ x ∈ W, N x ∈ W) : IsNilpotent (N.restrict inv) := by
  obtain ⟨n,e⟩ := h
  refine ⟨n,?_⟩
  rw [End.pow_restrict]
  exact LinearMap.ext fun x => Subtype.ext (show (N^n) x.val = 0 by rw [e]; rfl)

variable [FiniteDimensional K V]

lemma join {I J : Type} [Fintype I] [Fintype J] (N : End K V)
    (m : I → ℕ) (v : I → V) (l : J → ℕ) (w : J → V)
    (pm : ∀ i, 0 < m i) (pl : ∀ j, 0 < l j)
    (em : ∀ i, (N^m i) (v i) = 0) (el : ∀ j, (N^l j) (w j) = 0)
    (li : ∀ (c : Idx m → K) (d : Idx l → K),
      (∑ a, c a • (N^a.2.val) (v a.1)) + (∑ a, d a • (N^a.2.val) (w a.1)) = 0 →
      (∀ a, c a = 0) ∧ ∀ a, d a = 0)
    (dim : Fintype.card (Idx m) + Fintype.card (Idx l) = finrank K V) : HasChains N := by
  let f : Idx m ⊕ Idx l → V := Sum.elim (fun a => (N^a.2.val) (v a.1))
    (fun a => (N^a.2.val) (w a.1))
  have hi : LinearIndependent K f := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h
    rw [Fintype.sum_sum_type] at h
    obtain ⟨a,b⟩ := li (g ∘ Sum.inl) (g ∘ Sum.inr) h
    exact Sum.forall.mpr ⟨a,b⟩
  let b := Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' (by rwa [Fintype.card_sum])).ge
  let e : Idx (Sum.elim m l) ≃ Idx m ⊕ Idx l :=
    Equiv.sumSigmaDistrib (fun i => Fin (Sum.elim m l i))
  refine ⟨I ⊕ J,inferInstance,Sum.elim m l,Sum.elim v w,Sum.forall.mpr ⟨pm,pl⟩,
    Sum.forall.mpr ⟨em,el⟩,b.reindex e.symm,?_⟩
  rintro (i|j) a <;> rw [Basis.reindex_apply,Equiv.symm_symm] <;> simp only [b,Basis.coe_mk] <;> rfl

lemma extendEnds {I : Type} [Fintype I] (x : I → V) (h : LinearIndependent K x) :
    ∃ (q : ℕ) (b : Basis (I ⊕ Fin q) K V), ∀ i, b (.inl i) = x i := by
  classical
  let s := h.linearIndepOn_id
  let A := s.extend (Set.subset_univ _)
  let f : I → A := fun i => ⟨x i,s.subset_extend _ (Set.mem_range_self i)⟩
  have hf : Function.Injective f := fun _ _ e => h.injective (congrArg Subtype.val e)
  let b := Basis.extend s
  let : Fintype A := Fintype.ofFinite A
  let C := {a : A // a ∉ Set.range f}
  let e : I ⊕ Fin (Fintype.card C) ≃ A :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Fintype.equivFin C).symm).trans
      (Equiv.sumCompl (· ∈ Set.range f))
  refine ⟨_,b.reindex e.symm,fun i => ?_⟩
  rw [Basis.reindex_apply,Equiv.symm_symm,Basis.extend_apply_self]
  rfl

lemma liftImage (N : End K V) (inv : ∀ x ∈ range N, N x ∈ range N)
    (ih : HasChains (N.restrict inv)) : HasChains N := by
  classical
  obtain ⟨I,fi,m,w,pm,ew,b,hb⟩ := ih
  choose v hv using fun i => show ∃ x, N x = (w i).val from (w i).property
  have shift (i) (j : ℕ) : N ((N^j) (v i)) = ((N.restrict inv)^j) (w i) := by
    rw [← mul_apply_eq_comp,← pow_succ',pow_succ,mul_apply_eq_comp,hv,End.pow_restrict]
    rfl
  have stop (i) : N ((N^m i) (v i)) = 0 := by rw [shift,ew]; rfl
  let x (i) : ker N := ⟨(N^m i) (v i),stop i⟩
  let last (i) : Idx m := ⟨i,⟨m i-1,by have := pm i; omega⟩⟩
  have hi := b.linearIndependent.map' (range N).subtype (Submodule.ker_subtype _)
  have hx : LinearIndependent K x := by
    apply LinearIndependent.of_comp (ker N).subtype
    have e : (ker N).subtype ∘ x = ((range N).subtype ∘ b) ∘ last := by
      funext i
      simp only [Function.comp_apply,x,last,hb,Submodule.subtype_apply]
      rw [← shift,← mul_apply_eq_comp,← pow_succ',Nat.sub_add_cancel (pm i)]
    rw [e]
    exact hi.comp last (fun _ _ h => congrArg Sigma.fst h)
  obtain ⟨q,B,hB⟩ := extendEnds x hx
  let u (j : Fin q) := (B (.inr j)).val
  refine join N (fun i => m i+1) v (fun _ : Fin q => 1) u (by simp) (by simp)
    (fun i => by rw [pow_succ',mul_apply_eq_comp,stop])
    (fun j => by rw [pow_one]; exact (B (.inr j)).property) ?_ ?_
  · intro c d h
    rw [Fintype.sum_sigma,Fintype.sum_sigma] at h
    simp only [Fin.sum_univ_one,Fin.val_zero,pow_zero,one_apply_eq_self] at h
    simp only [Fin.sum_univ_castSucc,Finset.sum_add_distrib,Fin.val_castSucc,Fin.val_last] at h
    have vanish : ∀ a : Idx m, c ⟨a.1,a.2.castSucc⟩ = 0 := by
      apply Fintype.linearIndependent_iff.mp hi (fun a => c ⟨a.1,a.2.castSucc⟩)
      have e := congrArg N h
      simp only [map_add,map_sum,map_smul,stop,show ∀ j, N (u j) = 0 from
        fun j => (B (.inr j)).property,smul_zero,Finset.sum_const_zero,add_zero,map_zero] at e
      rw [Fintype.sum_sigma]
      simpa only [Function.comp_apply,hb,Submodule.subtype_apply,← shift] using e
    have rem := B.linearIndependent.map' (ker N).subtype (Submodule.ker_subtype _)
    have rest : ∀ a, Sum.elim (fun i => c ⟨i,Fin.last (m i)⟩) (fun j => d ⟨j,0⟩) a = 0 := by
      apply Fintype.linearIndependent_iff.mp rem
      rw [Fintype.sum_sum_type]
      have z (i) (j : Fin (m i)) := vanish ⟨i,j⟩
      simp only [z,zero_smul,Finset.sum_const_zero,zero_add] at h
      simpa only [Function.comp_apply,Sum.elim_inl,Sum.elim_inr,hB,x,u,Submodule.subtype_apply] using h
    constructor
    · rintro ⟨i,j⟩
      exact Fin.lastCases (rest (.inl i)) (fun k => vanish ⟨i,k⟩) j
    · rintro ⟨j,k⟩
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact rest (.inr j)
  · have e := N.finrank_range_add_finrank_ker
    rw [finrank_eq_card_basis b,finrank_eq_card_basis B] at e
    simpa [Idx,Fintype.card_sigma,Finset.sum_add_distrib,add_assoc] using e

/-- lin.operator.nilpotent-form.proof-through-the-image -/
theorem throughImage {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (N : End K V) (hn : IsNilpotent N) : HasChains N := by
  cases subsingleton_or_nontrivial V with
  | inl h => exact emptyChains N
  | inr h =>
    have small : finrank K (range N) < finrank K V := by
      by_contra! hle
      have e := Submodule.eq_top_of_finrank_eq (le_antisymm (range N).finrank_le hle)
      have sur := range_eq_top.mp e
      obtain ⟨n,en⟩ := hn
      obtain ⟨x,hx⟩ := exists_ne (0 : V)
      have s : Function.Surjective ⇑(N^n) := by
        rw [FunLike.coe_pow_eq_iterate]
        exact sur.iterate n
      obtain ⟨y,hy⟩ := s x
      exact hx (by rw [← hy,en]; rfl)
    have inv : ∀ x ∈ range N, N x ∈ range N := fun x _ => ⟨x,rfl⟩
    exact liftImage N inv (throughImage (V := range N) (N.restrict inv) (restricted N hn _ inv))
termination_by finrank K V

/-- x.lin.operator.ranks.solution -/
theorem ranks (N : End K V) (hn : IsNilpotent N) (dim : finrank K V = 7) :
    let r := fun k : ℕ => finrank K (range (N^k))
    (r 1 = 4 → r 2 = 2 → r 3 = 1 → r 4 = 0 →
      ∀ (I : Type) [Fintype I] (m : I → ℕ) (v : I → V), (∀ i, 0 < m i) →
        (∀ i, (N^m i) (v i) = 0) →
        ∀ b : Basis (Idx m) K V, (∀ i j, b ⟨i,j⟩ = (N^j.val) (v i)) →
        Fintype.card I = 3 ∧ (∑ i, if 1 = m i then 1 else 0) = 1 ∧
        (∑ i, if 2 = m i then 1 else 0) = 1 ∧ (∑ i, if 4 = m i then 1 else 0) = 1) ∧
    ¬ (r 1 = 5 ∧ r 2 = 2) := by
  intro r
  have h0 : r 0 = 7 := by unfold r; rw [pow_zero,show range (1 : End K V) = ⊤ from range_eq_top.mpr (fun x => ⟨x,rfl⟩),finrank_top,dim]
  have first {I : Type} [Fintype I] {m : I → ℕ} (p : ∀ i, 0 < m i) :
      count m 1 = Fintype.card I := by simp [count,show ∀ i, 1 ≤ m i from p]
  constructor
  · intro h1 h2 h3 h4 I fi m v p e b hb
    have d := lengths N m v e b hb
    have h5 : r 5 = 0 := by
      have z := (Submodule.finrank_eq_zero.mp h4)
      have f := range_eq_bot.mp z
      simp [r,show N^5 = 0 by rw [show 5 = 4+1 by decide,pow_succ,f,zero_mul]]
    have a := d 0
    have g := d 1
    have u := d 3
    rw [first p] at a
    exact ⟨a.1.trans (by change r 0 - r 1 = 3; omega),a.2.trans (by change r 0 + r 2 - 2*r 1 = 1; omega),g.2.trans (by change r 1 + r 3 - 2*r 2 = 1; omega),u.2.trans (by change r 3 + r 5 - 2*r 4 = 1; omega)⟩
  · rintro ⟨h1,h2⟩
    obtain ⟨I,fi,m,v,p,e,b,hb⟩ := throughImage N hn
    have a := (lengths N m v e b hb 0).1
    have g := (lengths N m v e b hb 1).1
    have le : count m 2 ≤ count m 1 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> omega
    change count m 1 = r 0 - r 1 at a
    change count m 2 = r 1 - r 2 at g
    omega
omit [FiniteDimensional K V] in
lemma detects (N : End K V) (m : ℕ) (v : V) (φ : Dual K V)
    (zero : N^m = 0) (one : φ ((N^(m-1)) v) = 1)
    (c : Fin m → K) (h : ∀ j : Fin m, φ ((N^j.val) (∑ i : Fin m, c i • (N^i.val) v)) = 0) :
    ∀ i, c i = 0 := by
  classical
  by_contra! bad
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have ne : s.Nonempty := by obtain ⟨j,hj⟩ := bad; exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := s.min' ne
  have ci : c i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem ne)).2
  have hi := i.isLt
  have e := h ⟨m-1-i.val,by omega⟩
  simp only [map_sum,map_smul,← mul_apply_eq_comp,← pow_add] at e
  rw [Finset.sum_eq_single i] at e
  · rw [show m-1-i.val+i.val = m-1 by omega,one,smul_eq_mul,mul_one] at e
    exact ci e
  · intro j hj hji
    rcases lt_or_gt_of_ne hji with lt|gt
    · have cj : c j = 0 := by
        by_contra hn
        exact lt.not_ge (s.min'_le j (Finset.mem_filter.mpr ⟨hj,hn⟩))
      rw [cj,zero_smul]
    · rw [pow_eq_zero_of_le (show m ≤ m-1-i.val+j.val by omega) zero,LinearMap.zero_apply,map_zero,smul_zero]
  · simp

/-- lin.operator.nilpotent-form.proof-by-duality -/
theorem duality {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (N : End K V) (hn : IsNilpotent N) : HasChains N := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl h => exact emptyChains N
  | inr h =>
    let ex : ∃ n : ℕ, N^n = 0 := hn
    let m := Nat.find ex
    have zero : N^m = 0 := Nat.find_spec ex
    have pm : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [e,pow_zero] at zero; exact one_ne_zero zero)
    obtain ⟨v,hv⟩ : ∃ v, (N^(m-1)) v ≠ 0 := by
      by_contra! bad
      exact Nat.find_min ex (show m-1 < m by omega) (LinearMap.ext bad)
    obtain ⟨φ,one⟩ := Projective.exists_dual_eq_one K hv
    let F : V →ₗ[K] (Fin m → K) := LinearMap.pi fun j => φ.comp (N^j.val)
    have test (c : Fin m → K) (e : F (∑ i : Fin m, c i • (N^i.val) v) = 0) :=
      detects N m v φ zero one c (fun j => congrFun e j)
    have li : LinearIndependent K (fun i : Fin m => F.rangeRestrict ((N^i.val) v)) := by
      apply Fintype.linearIndependent_iff.mpr
      intro c e
      apply test
      simp only [← map_smul F.rangeRestrict,← map_sum] at e
      exact congrArg Subtype.val e
    have dim : finrank K (range F) = m := by
      apply le_antisymm
      · simpa using (range F).finrank_le
      · simpa using li.fintype_card_le_finrank
    have eq := F.finrank_range_add_finrank_ker
    rw [dim] at eq
    have small : finrank K (ker F) < finrank K V := by omega
    have inv : ∀ x ∈ ker F, N x ∈ ker F := by
      intro x hx
      rw [mem_ker]
      funext j
      change φ ((N^j.val) (N x)) = 0
      rw [← mul_apply_eq_comp,← pow_succ]
      by_cases hj : j.val+1 < m
      · exact congrFun (mem_ker.mp hx) ⟨j.val+1,hj⟩
      rw [pow_eq_zero_of_le (not_lt.mp hj) zero,LinearMap.zero_apply,map_zero]
    obtain ⟨I,fi,l,w,pl,ew,b,hb⟩ := duality (N.restrict inv) (restricted N hn _ inv)
    refine join N (fun _ : Unit => m) (fun _ => v) l (fun i => (w i).val)
      (fun _ => pm) pl (by simp [zero]) (fun i => ?_) ?_ ?_
    · have e := ew i
      rw [End.pow_restrict] at e
      exact congrArg Subtype.val e
    · intro c d e
      have be (a : Idx l) : (N^a.2.val) (w a.1).val = (b a).val := by
        rcases a with ⟨i,j⟩
        rw [hb,End.pow_restrict]
        rfl
      simp only [be,Fintype.sum_sigma,Fintype.sum_unique] at e
      have z := congrArg F e
      have kill (a) : F (b a) = 0 := (b a).property
      rw [map_add,map_zero] at z
      have cz : ∀ i : Fin m, c ⟨(),i⟩ = 0 := by
        apply test (fun i => c ⟨(),i⟩)
        simpa only [map_sum,map_smul,kill,smul_zero,Finset.sum_const_zero,add_zero] using z
      refine ⟨fun ⟨(),i⟩ => cz i,?_⟩
      apply Fintype.linearIndependent_iff.mp (b.linearIndependent.map' (ker F).subtype
        (Submodule.ker_subtype _)) d
      simp only [Fintype.sum_sigma,Function.comp_apply,Submodule.subtype_apply]
      simpa only [show (default : Unit) = () from rfl,cz,zero_smul,Finset.sum_const_zero,zero_add] using e
    · rw [← finrank_eq_card_basis b]
      simpa [Idx,Fintype.card_sigma] using eq
termination_by finrank K V
end
end Arche.Lessons.Operator.Chains
