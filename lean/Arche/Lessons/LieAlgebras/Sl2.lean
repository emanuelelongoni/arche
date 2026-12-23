import Mathlib

namespace Arche.Lessons.LieAlgebras.Sl2

open Module.End
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (H E F : Module.End ℂ V)

def chain (A : Module.End ℂ V) (x : V) : ℕ → V
  | 0 => x
  | n+1 => A (chain A x n)

lemma shift (A : Module.End ℂ V) (d : ℂ)
    (comm : ∀ x, H (A x) = A (H x) + d • A x)
    {x : V} {a : ℂ} (hx : H x = a • x) (n : ℕ) :
    H (chain A x n) = (a + n*d) • chain A x n := by
  induction n with
  | zero => simpa [chain]
  | succ n ih =>
    rw [chain, comm, ih, map_smul, Nat.cast_succ]
    module

variable [FiniteDimensional ℂ V]
lemma last (A : Module.End ℂ V) (d : ℂ) (hd : d ≠ 0)
    (comm : ∀ x, H (A x) = A (H x) + d • A x)
    {x : V} {a : ℂ} (hx : H x = a • x) (hn : x ≠ 0) :
    ∃ n, chain A x n ≠ 0 ∧ chain A x (n+1) = 0 := by
  have inj : Function.Injective (fun n : ℕ => a + n*d) := by
    intro i j h
    exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hd (add_left_cancel h))
  have fin : Set.Finite {n | chain A x n ≠ 0} := by
    apply (H.finite_hasEigenvalue.preimage inj.injOn).subset
    intro i hi
    exact hasEigenvalue_of_hasEigenvector
      ⟨mem_eigenspace_iff.mpr (shift H A d comm hx i), hi⟩
  have ne : fin.toFinset.Nonempty := ⟨0,fin.mem_toFinset.mpr hn⟩
  let n := fin.toFinset.max' ne
  refine ⟨n,fin.mem_toFinset.mp (Finset.max'_mem _ ne),?_⟩
  by_contra hp
  exact Nat.not_succ_le_self n (Finset.le_max' _ _ (fin.mem_toFinset.mpr hp))

/-- ring.lie.sl2.proof, step 1. -/
theorem highest [Nontrivial V] (he : ∀ x, H (E x) = E (H x) + (2:ℂ) • E x) :
    ∃ (a : ℂ) (v : V), v ≠ 0 ∧ E v = 0 ∧ H v = a • v := by
  obtain ⟨a,ha⟩ := H.exists_eigenvalue
  obtain ⟨x,hx,hn⟩ := ha.exists_hasEigenvector
  have eq := mem_eigenspace_iff.mp hx
  obtain ⟨n,h,z⟩ := last H E 2 two_ne_zero he eq hn
  exact ⟨_,_,h,z,shift H E 2 he eq n⟩

variable (hf : ∀ x, H (F x) = F (H x) + (-2:ℂ) • F x)
  (ef : ∀ x, E (F x) = F (E x) + H x)
include hf ef in
omit [FiniteDimensional ℂ V] in
lemma raiseStep {v : V} {a : ℂ} (hv : H v = a • v) (he : E v = 0) (k : ℕ) :
    E (chain F v (k+1)) = ((k+1:ℂ)*(a-k)) • chain F v k := by
  induction k with
  | zero => simp [chain, ef, he, hv]
  | succ k ih =>
    rw [chain, ef, ih, shift H F _ hf hv, map_smul, chain, Nat.cast_succ]
    module

include hf ef in
/-- ring.lie.sl2.proof, step 2. The bottom determines the top weight. -/
theorem ladder {v : V} {a : ℂ} (hv : H v = a • v) (he : E v = 0) (hn : v ≠ 0) :
    ∃ m : ℕ, a = m ∧ chain F v m ≠ 0 ∧ chain F v (m+1) = 0 ∧
      (∀ k : ℕ, H (chain F v k) = (a-2*k) • chain F v k) ∧
      (∀ k : ℕ, E (chain F v (k+1)) = ((k+1:ℂ)*(a-k)) • chain F v k) := by
  have r := raiseStep H E F hf ef hv he
  obtain ⟨m,hm,hz⟩ := last H F (-2) (by norm_num) hf hv hn
  have b := r m
  rw [hz, map_zero, eq_comm, smul_eq_zero] at b
  have ne : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp (b.resolve_right hm)).resolve_left ne)
  refine ⟨m,ha,hm,hz,fun k => ?_,r⟩
  rw [shift H F _ hf hv]
  module

def stable (A : Module.End ℂ V) (S : Submodule ℂ V) := S ≤ S.comap A

include hf ef in
/-- ring.lie.sl2.proof, steps 2 and 4. Invariant ladder with a basis of distinct weights. -/
theorem basisSpan {v : V} {a : ℂ} (hv : H v = a • v) (he : E v = 0) (hn : v ≠ 0) :
    ∃ m : ℕ, a = m ∧
      let b := fun i : Fin (m+1) => chain F v i.val
      let S := Submodule.span ℂ (Set.range b)
      LinearIndependent ℂ b ∧ v ∈ S ∧ stable H S ∧ stable E S ∧ stable F S := by
  obtain ⟨m,ha,hm,hz,hh,hr⟩ := ladder H E F hf ef hv he hn
  let b := fun i : Fin (m+1) => chain F v i.val
  let S := Submodule.span ℂ (Set.range b)
  have mem (k : ℕ) (hk : k ≤ m) : chain F v k ∈ S :=
    Submodule.subset_span ⟨⟨k,by omega⟩,rfl⟩
  have nz (k : ℕ) (hk : k ≤ m) : chain F v k ≠ 0 := by
    intro z
    apply hm
    clear hm hz ha mem S b
    induction m, hk using Nat.le_induction with
    | base => exact z
    | succ i _ ih => rw [chain, ih, map_zero]
  refine ⟨m,ha,?_,mem 0 (Nat.zero_le _),?_,?_,?_⟩
  · apply H.eigenvectors_linearIndependent' (fun i : Fin (m+1) => a-2*(i.val:ℂ))
    · intro i j h
      apply Fin.ext
      exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ two_ne_zero (sub_right_inj.mp h))
    · exact fun i => ⟨mem_eigenspace_iff.mpr (hh _), nz _ (Nat.le_of_lt_succ i.isLt)⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    change H (chain F v i) ∈ S
    rw [hh]
    exact S.smul_mem _ (mem i (by omega))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    change E (chain F v i) ∈ S
    cases i with
    | zero => rw [chain,he]; exact S.zero_mem
    | succ k => rw [hr]; exact S.smul_mem _ (mem k (by omega))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    change chain F v (i+1) ∈ S
    by_cases h : i = m
    · rw [h,hz]; exact S.zero_mem
    exact mem _ (by omega)

/-- ring.lie.sl2.proof, step 4. In the irreducible case the ladder is a basis,
so the action formulas identify the model and the dimension determines its index. -/
theorem classification [Nontrivial V]
    (he : ∀ x, H (E x) = E (H x) + (2:ℂ) • E x)
    (hf' : ∀ x, H (F x) = F (H x) + (-2:ℂ) • F x)
    (ef' : ∀ x, E (F x) = F (E x) + H x)
    (ir : ∀ S, stable H S → stable E S → stable F S → S ≠ ⊥ → S = ⊤) :
    ∃ (m : ℕ) (v : V), Module.finrank ℂ V = m+1 ∧
      E v = 0 ∧ chain F v (m+1) = 0 ∧
      (∀ k : ℕ, H (chain F v k) = ((m:ℂ)-2*k) • chain F v k) ∧
      (∀ k : ℕ, E (chain F v (k+1)) = ((k+1:ℂ)*(m-k)) • chain F v k) ∧
      ∃ b : Module.Basis (Fin (m+1)) ℂ V, ∀ i, b i = chain F v i.val := by
  obtain ⟨a,v,hn,hv,hh⟩ := highest H E he
  obtain ⟨m,ha,li,mem,s,t,u⟩ := basisSpan H E F hf' ef' hh hv hn
  have full := ir _ s t u (by
    intro eq
    rw [eq,Submodule.mem_bot] at mem
    exact hn mem)
  let b := Module.Basis.mk li full.ge
  obtain ⟨l,hl,_,hz,hw,hr⟩ := ladder H E F hf' ef' hh hv hn
  have eq : l = m := Nat.cast_injective (R := ℂ) (hl.symm.trans ha)
  subst l
  subst a
  exact ⟨m,v,by simpa using Module.finrank_eq_card_basis b,hv,hz,hw,hr,b,
    fun i => Module.Basis.mk_apply _ _ _⟩

noncomputable section
abbrev Space (m : ℕ) := Fin (m+1) → ℂ

variable (m : ℕ)
def up : Module.End ℂ (Space m) where
  toFun x i := if h : i.val < m then
    ((i.val:ℂ)+1)*(m-i.val) * x ⟨i.val+1,by omega⟩ else 0
  map_add' x y := by ext i; by_cases h : i.val < m <;> simp [h,mul_add]
  map_smul' c x := by ext i; by_cases h : i.val < m <;> simp [h]; ring

def down : Module.End ℂ (Space m) where
  toFun x i := if h : 0 < i.val then x ⟨i.val-1,by omega⟩ else 0
  map_add' x y := by ext i; by_cases h : 0 < i.val <;> simp [h,-Fin.val_pos_iff]
  map_smul' c x := by ext i; by_cases h : 0 < i.val <;> simp [h,-Fin.val_pos_iff]

def wt : Module.End ℂ (Space m) where
  toFun x i := ((m:ℂ)-2*i.val)*x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp; ring

/-- ring.lie.sl2.proof, step 3. Check all three brackets in coordinates. -/
theorem relations (x : Space m) :
    wt m (up m x) = up m (wt m x) + (2:ℂ) • up m x ∧
    wt m (down m x) = down m (wt m x) + (-2:ℂ) • down m x ∧
    up m (down m x) = down m (up m x) + wt m x := by
  refine ⟨?_,?_,?_⟩
  · ext i
    by_cases h : i.val < m <;> simp [wt,up,h]; ring
  · ext i
    by_cases h : 0 < i.val
    · simp [wt,down,-Fin.val_pos_iff,h,Nat.cast_sub h]; ring
    simp [wt,down,-Fin.val_pos_iff,h]
  · ext i
    have a : up m (down m x) i = ((i.val:ℂ)+1)*(m-i.val)*x i := by
      by_cases h : i.val < m
      · simp [up,down,h]
      · simp [up,show i.val = m by omega]
    have b : down m (up m x) i = (i.val:ℂ)*(m-i.val+1)*x i := by
      by_cases h : 0 < i.val
      · simp [down,up,-Fin.val_pos_iff,h,show i.val-1 < m by omega,Nat.sub_add_cancel h,Nat.cast_sub h]
        ring_nf
        simp
      · simp [down,-Fin.val_pos_iff,show i.val = 0 by omega]
    rw [Pi.add_apply,a,b]
    simp [wt]
    ring

lemma coeff (i : ℕ) (h : i < m) : ((i:ℂ)+1)*(m-i) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i)
    (sub_ne_zero.mpr (by exact_mod_cast h.ne'))

def unitVec (i : Fin (m+1)) : Space m := Pi.single i 1

lemma nextVec (i : ℕ) (hi : i < m) :
    down m (unitVec m ⟨i,by omega⟩) = unitVec m ⟨i+1,by omega⟩ := by
  ext j
  simp [down,-Fin.val_pos_iff,unitVec,Pi.single_apply,Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- ring.lie.sl2.proof, step 3. Raise a nonzero vector as far as possible,
then generate the whole standard basis by lowering. -/
theorem irreducible (S : Submodule ℂ (Space m)) (se : stable (up m) S)
    (sf : stable (down m) S) (sn : S ≠ ⊥) : S = ⊤ := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot sn
  have topVec : ∃ y ∈ S, y ≠ 0 ∧ up m y = 0 := by
    suffices ∀ k : ℕ, ∀ z ∈ S, z ≠ 0 → (∀ i : Fin (m+1), k ≤ i.val → z i = 0) →
        ∃ y ∈ S, y ≠ 0 ∧ up m y = 0 from this (m+1) x hx nx (by intros; omega)
    intro k
    induction k with
    | zero =>
      intro z _ nz hz
      exact (nz (funext fun i => hz i (Nat.zero_le _))).elim
    | succ k ih =>
      intro z h nz hz
      by_cases eq : up m z = 0
      · exact ⟨z,h,nz,eq⟩
      apply ih _ (se h) eq
      intro i hi
      by_cases lt : i.val < m
      · simp [up,lt,hz ⟨i.val+1,by omega⟩ (by simp; omega)]
      simp [up,lt]
  obtain ⟨y,hy,ny,ey⟩ := topVec
  have eq : y = y 0 • unitVec m 0 := by
    ext ⟨i,hi⟩
    cases i with
    | zero => simp [unitVec]
    | succ i =>
      have lt : i < m := by omega
      have z := congrFun ey ⟨i,by omega⟩
      simp [up,lt,coeff m i lt] at z
      simpa [unitVec,Pi.single_apply,Fin.ext_iff] using z
  have n : y 0 ≠ 0 := fun h => ny (eq.trans (by rw [h,zero_smul]))
  have base : unitVec m 0 ∈ S := (S.smul_mem_iff n).mp (by rw [← eq]; exact hy : y 0 • unitVec m 0 ∈ S)
  have allVec (i : Fin (m+1)) : unitVec m i ∈ S := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => exact base
    | succ i ih =>
      rw [← nextVec m i (by omega)]
      exact sf (ih (by omega))
  apply top_unique
  intro z _
  have sum : z = ∑ i, z i • unitVec m i := by
    ext j
    simp [Finset.sum_apply,unitVec,Pi.single_apply]
  rw [sum]
  exact S.sum_mem fun i _ => S.smul_mem _ (allVec i)

/-- ring.lie.sl2.proof, step 3. Action on the coordinate basis, including both ends. -/
theorem model :
    (∀ i, wt m (unitVec m i) = ((m:ℂ)-2*i.val) • unitVec m i) ∧
    up m (unitVec m 0) = 0 ∧ down m (unitVec m (Fin.last m)) = 0 ∧
    (∀ i : ℕ, ∀ h : i < m,
      up m (unitVec m ⟨i+1,by omega⟩) = ((i+1:ℂ)*(m-i)) • unitVec m ⟨i,by omega⟩ ∧
      down m (unitVec m ⟨i,by omega⟩) = unitVec m ⟨i+1,by omega⟩) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    ext j
    by_cases h : j = i
    · subst j; simp [wt]
    simp [wt,unitVec,h]
  · ext j
    simp only [up,LinearMap.coe_mk,AddHom.coe_mk,unitVec,Pi.single_apply,Fin.ext_iff,Fin.val_zero,Pi.zero_apply]
    split_ifs <;> simp_all only [mul_zero]
  · ext j
    simp only [down,LinearMap.coe_mk,AddHom.coe_mk,unitVec,Pi.single_apply,Fin.ext_iff,Fin.val_last,Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  · intro i hi
    refine ⟨?_,nextVec m i hi⟩
    ext j
    by_cases h : j.val = i
    · simp [up,unitVec,Pi.single_apply,Fin.ext_iff,h,hi]
    simp [up,unitVec,Fin.ext_iff,h]

/-- ring.lie.sl2.proof, steps 2 and 4. The model embeds by sending the
coordinate vectors to the ladder. Its image is the invariant span. -/
theorem embedding {v : V} {a : ℂ} (hv : H v = a • v) (he : E v = 0) (hn : v ≠ 0)
    (hf' : ∀ x, H (F x) = F (H x) + (-2:ℂ) • F x)
    (ef' : ∀ x, E (F x) = F (E x) + H x) :
    ∃ (l : ℕ) (T : Space l →ₗ[ℂ] V), a = l ∧ Function.Injective T ∧
      (∀ i, T (unitVec l i) = chain F v i.val) ∧
      T.comp (wt l) = H.comp T ∧ T.comp (up l) = E.comp T ∧ T.comp (down l) = F.comp T := by
  obtain ⟨l,ha,li,_,_,_,_⟩ := basisSpan H E F hf' ef' hv he hn
  obtain ⟨j,hj,_,hz,hw,hr⟩ := ladder H E F hf' ef' hv he hn
  have eq : j = l := Nat.cast_injective (R := ℂ) (hj.symm.trans ha)
  subst j
  subst a
  let b := Pi.basisFun ℂ (Fin (l+1))
  let T := b.constr ℂ (fun i => chain F v i.val)
  have tb (i) : T (b i) = chain F v i.val := b.constr_basis _ _ _
  have bu (i) : b i = unitVec l i := Pi.basisFun_apply _ _ _
  have tu (i) : T (unitVec l i) = chain F v i.val := by rw [← bu,tb]
  have inj : Function.Injective T := by
    exact b.injective_constr_of_linearIndependent li
  obtain ⟨h,e,f,r⟩ := model l
  refine ⟨l,T,rfl,inj,tu,?_,?_,?_⟩ <;> apply b.ext
  · intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,bu,h,map_smul,tu,hw]
  · rintro ⟨i,hi⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,bu,tu]
    cases i with
    | zero => rw [show (⟨0,hi⟩ : Fin (l+1)) = 0 from rfl,e,map_zero]; exact he.symm
    | succ i => rw [(r i (by omega)).1,map_smul,tu]; exact (hr i).symm
  · rintro ⟨i,hi⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,bu,tu]
    by_cases lt : i < l
    · rw [(r i lt).2,tu]; rfl
    have eqi : i = l := by omega
    subst i
    rw [show (⟨l,hi⟩ : Fin (l+1)) = Fin.last l from rfl,f,map_zero]
    exact hz.symm

end

end Arche.Lessons.LieAlgebras.Sl2
