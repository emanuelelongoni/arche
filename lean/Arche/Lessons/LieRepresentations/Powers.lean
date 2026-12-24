import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Nat.Choose.Basic
import Arche.Lessons.LieRepresentations.Reducible

namespace Arche.Lessons.LieRepresentations.Powers
open LieAlgebras.Sl2 Sl2Model LieModule Module
open scoped DirectSum TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-- V_1 is ℂ² with the multiplication of matrices and vectors. -/
abbrev Plane := Fin 2 → ℂ
lemma plane (x : L) (w : Plane) : ⁅x,w⁆ = x.val.mulVec w := rfl

/-- The basis u, w of V_1. -/
abbrev uw : Basis (Fin 2) ℂ Plane := Pi.basisFun ℂ (Fin 2)
lemma h_uw (i : Fin 2) : ⁅h,uw i⁆ = ((1:ℂ)-2*i.val) • uw i := by
  rw [plane]
  ext j
  fin_cases i <;> fin_cases j <;> simp [h]
  norm_num

/-- A representation of finite dimension together with its space. -/
structure Rep where
  V : Type
  [group : AddCommGroup V]
  [module : Module ℂ V]
  [ring : LieRingModule L V]
  [lie : LieModule ℂ L V]
  [finite : FiniteDimensional ℂ V]
attribute [instance] Rep.group Rep.module Rep.ring Rep.lie Rep.finite

/-- ℂ with the action zero, used only for n = 0. -/
def trivialRep : Rep :=
  letI := Maps.zeroRing L
  letI := Maps.zeroModule L
  { V := ℂ }

/-- The tensor product of n copies of V_1, with x(v ⊗ w) = xv ⊗ w + v ⊗ xw. -/
def pow : ℕ → Rep
  | 0 => trivialRep
  | 1 => { V := Plane }
  | n+2 => { V := Plane ⊗[ℂ] (pow (n+1)).V }

/-- The number of the factors w in a product of basis vectors u and w. -/
def count {n : ℕ} (s : Fin n → Fin 2) : ℕ := ∑ i, (s i).val

/-- Step 1. The 2^n products of n factors u or w are a basis, and a product with k
factors w is an eigenvector of h for n-2k. -/
lemma products (n : ℕ) : ∃ b : Basis (Fin (n+1) → Fin 2) ℂ (pow (n+1)).V,
    ∀ s, ⁅h,b s⁆ = (((n+1:ℕ):ℂ)-2*count s) • b s := by
  induction n with
  | zero =>
    let b : Basis (Fin 1 → Fin 2) ℂ (Plane) := uw.reindex (Equiv.funUnique (Fin 1) (Fin 2)).symm
    refine ⟨b,fun s => ?_⟩
    have q : b s = uw (s 0) := by simp [b]
    change ⁅h,b s⁆ = (((0+1:ℕ):ℂ)-2*count s) • b s
    rw [q,h_uw]
    simp [count]
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    let c : Basis (Fin (n+2) → Fin 2) ℂ (Plane ⊗[ℂ] (pow (n+1)).V) :=
      (uw.tensorProduct b).reindex (Fin.consEquiv fun _ => Fin 2)
    refine ⟨c,fun s => ?_⟩
    have q : c s = uw (s 0) ⊗ₜ b (Fin.tail s) := by
      rw [Basis.reindex_apply,Basis.tensorProduct_apply']
      rfl
    change ⁅h,c s⁆ = (((n+1+1:ℕ):ℂ)-2*count s) • c s
    rw [q,TensorProduct.LieModule.lie_tmul_right,h_uw,hb,← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul,← add_smul]
    congr 1
    have t : count s = (s 0).val + count (Fin.tail s) := Fin.sum_univ_succ _
    rw [t]
    push_cast
    ring

/-- There are n choose k products with k factors w. -/
lemma choices (n k : ℕ) : Nat.card {s : Fin n → Fin 2 // count s = k} = n.choose k := by
  classical
  have t : Nat.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
    rw [Nat.card_eq_fintype_card,Fintype.card_finset_len,Fintype.card_fin]
  rw [← t]
  have c (s : Fin n → Fin 2) : count s = (Finset.univ.filter fun i => s i = 1).card := by
    rw [count,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    generalize s i = a
    fin_cases a <;> rfl
  let E : (Fin n → Fin 2) ≃ Finset (Fin n) :=
    { toFun := fun s => Finset.univ.filter fun i => s i = 1
      invFun := fun S i => if i ∈ S then 1 else 0
      left_inv := fun s => by
        funext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        generalize s i = a
        fin_cases a <;> rfl
      right_inv := fun S => by ext i; simp }
  exact Nat.card_congr (E.subtypeEquiv fun s => by rw [c]; rfl)

/-- The eigenspace of h for the number c. -/
abbrev eig (n : ℕ) (c : ℂ) := (toEnd ℂ L (pow n).V h).eigenspace c

/-- Step 1, the dimensions of the eigenspaces, and that there are no others. -/
lemma dims (n : ℕ) (hn : 1 ≤ n) :
    (∀ k : ℕ, finrank ℂ (eig n ((n:ℂ)-2*k)) = n.choose k) ∧
    (∀ c : ℂ, (∀ k ≤ n, c ≠ (n:ℂ)-2*k) → finrank ℂ (eig n c) = 0) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨b,hb⟩ := products n
  refine ⟨fun k => ?_,fun c hc => ?_⟩
  · rw [Reducible.diagonal b _ _ hb,← choices]
    apply Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
    rw [sub_right_inj,mul_right_inj' two_ne_zero,Nat.cast_inj]
  · rw [Reducible.diagonal b _ _ hb]
    have : IsEmpty {s : Fin (n+1) → Fin 2 // ((n+1:ℕ):ℂ)-2*count s = c} := by
      refine ⟨fun s => hc (count s.val) ?_ s.property.symm⟩
      calc count s.val ≤ ∑ _i : Fin (n+1), 1 := Finset.sum_le_sum fun i _ => by omega
        _ = n+1 := by simp
    exact Nat.card_of_isEmpty

/-- The number of the copies of V_{n-2k}. -/
def mult (n k : ℕ) : ℕ := n.choose k - if k = 0 then 0 else n.choose (k-1)

/-- Exchange of the index set of a direct sum of ladders. -/
lemma reindex {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (m : ι → ℕ) (g : κ → ℕ) (σ : κ ≃ ι)
    (hg : ∀ p, g p = m (σ p)) :
    Nonempty ((⨁ i, Lad (m i)) ≃ₗ⁅ℂ,L⁆ ⨁ p, Lad (g p)) := by
  obtain rfl : g = fun p => m (σ p) := funext hg
  let T := DirectSum.lequivCongrLeft ℂ (M := fun i => Lad (m i)) σ.symm
  have ta (x : ⨁ i, Lad (m i)) (p) : T x p = x (σ p) :=
    DirectSum.lequivCongrLeft_apply ℂ σ.symm x p
  refine ⟨{ T with map_lie' := ?_ }⟩
  intro y x
  apply DFinsupp.ext
  intro p
  change T ⁅y,x⁆ p = (⁅y,T x⁆ : ⨁ p, Lad (m (σ p))) p
  rw [ta,DirectSum.lie_module_bracket_apply,DirectSum.lie_module_bracket_apply,ta]

/-- Step 3 for one ladder of the dimension larger than 1: no vector except 0 has action zero. -/
lemma no_invariants {m : ℕ} (hm : m ≠ 0) (x : Lad m) (hx : ∀ y : L, ⁅y,x⁆ = 0) : x = 0 := by
  have mem : x ∈ maxTrivSubmodule ℂ L (Lad m) := hx
  rcases eq_bot_or_eq_top (maxTrivSubmodule ℂ L (Lad m)) with q | q
  · rw [q] at mem; exact (LieSubmodule.mem_bot _).mp mem
  · have t : vec m 0 ∈ maxTrivSubmodule ℂ L (Lad m) := by rw [q]; trivial
    have u := h_vec m 0
    rw [t h,eq_comm,smul_eq_zero] at u
    rcases u with u | u
    · exact (hm (by simpa using u)).elim
    · exact ((ladBasis m).ne_zero 0 ((basis_vec m 0).trans u)).elim

/-- Step 3. The space of the vectors with action zero has as its dimension the number of
the copies of V_0. -/
lemma invariants {ι V : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) [AddCommGroup V] [Module ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] (T : (⨁ i, Lad (m i)) ≃ₗ⁅ℂ,L⁆ V) :
    finrank ℂ (maxTrivSubmodule ℂ L V) = Nat.card {i // m i = 0} := by
  classical
  let e : maxTrivSubmodule ℂ L V →ₗ[ℂ] ({i // m i = 0} → ℂ) :=
    { toFun := fun x i => T.symm x.val i.val 0
      map_add' := fun x y => by
        funext i
        change T.symm (x.val+y.val) i.val 0 = _
        rw [map_add]; rfl
      map_smul' := fun c x => by
        funext i
        change T.symm (c • x.val) i.val 0 = _
        rw [map_smul]; rfl }
  have tr (x : maxTrivSubmodule ℂ L V) (i) (y : L) : ⁅y,T.symm x.val i⁆ = 0 := by
    rw [← DirectSum.lie_module_bracket_apply,← LieModuleEquiv.coe_coe,← LieModuleHom.map_lie,
      x.property y,map_zero]
    rfl
  have bij : Function.Bijective e := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      apply Subtype.ext
      apply T.symm.injective
      refine Eq.trans ?_ (map_zero T.symm).symm
      apply DFinsupp.ext
      intro i
      by_cases q : m i = 0
      · funext j
        have : j = 0 := Fin.ext (by omega)
        rw [this]
        exact congrFun hx ⟨i,q⟩
      · exact no_invariants q _ (tr x i)
    · intro c
      let z : ⨁ i, Lad (m i) := DFinsupp.equivFunOnFintype.symm fun i =>
        if q : m i = 0 then c ⟨i,q⟩ • vec (m i) 0 else 0
      have za (i) : z i = if q : m i = 0 then c ⟨i,q⟩ • vec (m i) 0 else 0 := rfl
      have zt (y : L) : ⁅y,z⁆ = 0 := by
        apply DFinsupp.ext
        intro i
        rw [DirectSum.lie_module_bracket_apply,za]
        split_ifs with q
        · rw [lie_smul,lie_expand,h_vec,e_vec_zero,f_vec,vec_gt (m i) (k := 0+1) (by omega)]
          have w : ((m i:ℂ)-2*(0:ℕ)) = 0 := by rw [q]; simp
          rw [w,zero_smul]
          simp only [smul_zero,add_zero]
          rfl
        · exact lie_zero y
      refine ⟨⟨T z,fun y => ?_⟩,?_⟩
      · rw [← LieModuleEquiv.coe_coe,← LieModuleHom.map_lie,zt,map_zero]
      · funext i
        change T.symm (T z) i.val 0 = c i
        rw [LieModuleEquiv.symm_apply_apply,za,dite_eq_left i.property,vec_le _ (Nat.zero_le _)]
        simp [unitVec]
  rw [(LinearEquiv.ofBijective e bij).finrank_eq,finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]

/-- C(2k,k) is k+1 times the number of the copies of V_0. -/
lemma catalan (k : ℕ) (hk : 1 ≤ k) : (k+1)*(2*k).choose (k-1) = k*(2*k).choose k := by
  have t := Nat.choose_succ_right_eq (2*k) (k-1)
  rw [Nat.sub_add_cancel hk,show 2*k-(k-1) = k+1 by omega] at t
  linarith

/-- ring.lie-representations.powers.proof. The decomposition with its multiplicities, and the
dimension of the space of the vectors with action zero. -/
theorem powers (n : ℕ) (hn : 1 ≤ n) :
    (∀ (x : L) (w : Plane), ⁅x,w⁆ = x.val.mulVec w) ∧
    Nonempty ((pow n).V ≃ₗ⁅ℂ,L⁆
      ⨁ p : Σ k : Fin (n/2+1), Fin (mult n k), Lad (n-2*p.1)) ∧
    (∀ k ≤ n/2, (mult n k : ℤ) = n.choose k - if k = 0 then 0 else (n.choose (k-1) : ℤ)) ∧
    (Even n → (finrank ℂ (maxTrivSubmodule ℂ L (pow n).V) : ℚ) =
        n.choose (n/2) - n.choose (n/2-1) ∧
      (finrank ℂ (maxTrivSubmodule ℂ L (pow n).V) : ℚ) = 1/((n/2:ℕ)+1) * n.choose (n/2)) ∧
    (Odd n → finrank ℂ (maxTrivSubmodule ℂ L (pow n).V) = 0) := by
  classical
  obtain ⟨d,dz⟩ := dims n hn
  obtain ⟨ι,_,_,m,⟨T⟩,cnt⟩ := Reducible.split_count (V := (pow n).V)
  -- Step 2. The number of the ladders with the top n-2k
  have num (k : ℕ) (hk : k ≤ n/2) :
      n.choose k = Nat.card {i // m i = n-2*k} + if k = 0 then 0 else n.choose (k-1) := by
    have t := cnt (n-2*k)
    rw [show ((n-2*k:ℕ):ℂ) = (n:ℂ)-2*k by rw [Nat.cast_sub (by omega)]; push_cast; rfl,d] at t
    rw [t]
    congr 1
    split_ifs with q
    · apply dz
      intro j _ e
      have : (n:ℂ)+2+2*j = n := by rw [q] at e; push_cast at e; linear_combination e
      have : n+2+2*j = n := by exact_mod_cast this
      omega
    · rw [← d,show (n:ℂ)-2*(k-1:ℕ) = (n:ℂ)-2*k+2 by
        rw [Nat.cast_sub (by omega)]; push_cast; ring]
  have mul (k : ℕ) (hk : k ≤ n/2) : Nat.card {i // m i = n-2*k} = mult n k := by
    rw [mult,num k hk]; omega
  -- no other ladders occur
  have only (i : ι) : ∃ k ≤ n/2, m i = n-2*k := by
    by_contra c
    push Not at c
    have t := cnt (m i)
    rw [dz (m i)] at t
    · have : Nonempty {j // m j = m i} := ⟨⟨i,rfl⟩⟩
      have := Nat.card_pos (α := {j // m j = m i})
      omega
    · intro k _ e
      have e : m i + 2*k = n := by
        have : (m i:ℂ)+2*k = n := by rw [e]; ring
        exact_mod_cast this
      exact c k (by omega) (by omega)
  have inv := invariants m T
  refine ⟨plane,?_,?_,?_,?_⟩
  · let g (i : ι) : Fin (n/2+1) := ⟨(n-m i)/2,by omega⟩
    have hg (i : ι) (k : Fin (n/2+1)) : g i = k ↔ m i = n-2*k := by
      obtain ⟨l,hl,e⟩ := only i
      rw [Fin.ext_iff]
      simp only [g,e]
      omega
    let F (k : Fin (n/2+1)) : {i // g i = k} ≃ Fin (mult n k) :=
      (Equiv.subtypeEquivRight fun i => hg i k).trans (Finite.equivFinOfCardEq (mul k (by omega)))
    let σ : (Σ k : Fin (n/2+1), Fin (mult n k)) ≃ ι :=
      (Equiv.sigmaCongrRight fun k => (F k).symm).trans (Equiv.sigmaFiberEquiv g)
    obtain ⟨R⟩ := reindex m (fun p : Σ k : Fin (n/2+1), Fin (mult n k) => n-2*p.1) σ (fun p =>
      ((hg _ p.1).mp ((F p.1).symm p.2).property).symm)
    exact ⟨T.symm.trans R⟩
  · intro k hk
    have t := num k hk
    rw [mul k hk] at t
    rw [t]
    split_ifs <;> push_cast <;> ring
  · rintro ⟨k,rfl⟩
    have h2 : (k+k)/2 = k := by omega
    have t := num k (by omega)
    rw [show k+k-2*k = 0 by omega,← inv,ite_eq_right (by omega)] at t
    have c := catalan k (by omega)
    rw [two_mul] at c
    rw [h2]
    have t' : ((k+k).choose k:ℚ) = finrank ℂ (maxTrivSubmodule ℂ L (pow (k+k)).V) +
      (k+k).choose (k-1) := by exact_mod_cast t
    have c' : ((k:ℚ)+1)*(k+k).choose (k-1) = k*(k+k).choose k := by exact_mod_cast c
    have p : (k:ℚ)+1 ≠ 0 := by positivity
    refine ⟨by linarith,?_⟩
    rw [one_div,eq_inv_mul_iff_mul_eq₀ p]
    linear_combination (-(k:ℚ)-1) * t' - c'
  · rintro ⟨k,rfl⟩
    rw [inv]
    have : IsEmpty {i // m i = 0} := by
      refine ⟨fun i => ?_⟩
      obtain ⟨l,hl,e⟩ := only i.val
      have := i.property
      omega
    exact Nat.card_of_isEmpty
end
end Arche.Lessons.LieRepresentations.Powers
