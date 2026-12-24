import Arche.Lessons.LieRepresentations.Maps
import Arche.Lessons.LieRepresentations.Sl2Model

namespace Arche.Lessons.LieRepresentations.Verma
open LieAlgebras.Sl2 Sl2Model LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-- The space with the basis v_0, v_1, … . The parameter l names the action. -/
def VM (_ : ℂ) := ℕ →₀ ℂ
variable (l : ℂ)
instance : AddCommGroup (VM l) := inferInstanceAs (AddCommGroup (ℕ →₀ ℂ))
instance : Module ℂ (VM l) := inferInstanceAs (Module ℂ (ℕ →₀ ℂ))

/-- The basis v_0, v_1, … of M(l). -/
def basis : Module.Basis ℕ ℂ (VM l) := Finsupp.basisSingleOne
abbrev v (k : ℕ) : VM l := basis l k

def opH : Module.End ℂ (VM l) := (basis l).constr ℂ fun k => (l-2*k) • v l k
def opF : Module.End ℂ (VM l) := (basis l).constr ℂ fun k => v l (k+1)
def opE : Module.End ℂ (VM l) := (basis l).constr ℂ fun k => (k*(l-k+1)) • v l (k-1)
lemma opH_v (k) : opH l (v l k) = (l-2*k) • v l k := Module.Basis.constr_basis _ _ _ _
lemma opF_v (k) : opF l (v l k) = v l (k+1) := Module.Basis.constr_basis _ _ _ _
lemma opE_v (k) : opE l (v l k) = (k*(l-k+1)) • v l (k-1) := Module.Basis.constr_basis _ _ _ _

/-! ### Step 1. The three brackets, checked on v_k -/
lemma relH (x) : opH l (opE l x) = opE l (opH l x) + (2:ℂ) • opE l x := by
  suffices opH l ∘ₗ opE l = opE l ∘ₗ opH l + (2:ℂ) • opE l from DFunLike.congr_fun this x
  apply (basis l).ext
  intro k
  change opH l (opE l (v l k)) = opE l (opH l (v l k)) + (2:ℂ) • opE l (v l k)
  cases k with
  | zero => simp [opH_v,opE_v]
  | succ k => simp only [opH_v,opE_v,map_smul,Nat.add_sub_cancel,Nat.cast_succ]; module

lemma relF (x) : opH l (opF l x) = opF l (opH l x) + (-2:ℂ) • opF l x := by
  suffices opH l ∘ₗ opF l = opF l ∘ₗ opH l + (-2:ℂ) • opF l from DFunLike.congr_fun this x
  apply (basis l).ext
  intro k
  change opH l (opF l (v l k)) = opF l (opH l (v l k)) + (-2:ℂ) • opF l (v l k)
  simp only [opH_v,opF_v,map_smul,Nat.cast_succ]; module

lemma relE (x) : opE l (opF l x) = opF l (opE l x) + opH l x := by
  suffices opE l ∘ₗ opF l = opF l ∘ₗ opE l + opH l from DFunLike.congr_fun this x
  apply (basis l).ext
  intro k
  change opE l (opF l (v l k)) = opF l (opE l (v l k)) + opH l (v l k)
  cases k with
  | zero => simp [opH_v,opF_v,opE_v]
  | succ k => simp only [opH_v,opF_v,opE_v,map_smul,Nat.add_sub_cancel,Nat.cast_succ]; module

def rep : L →ₗ⁅ℂ⁆ Module.End ℂ (VM l) := act (opH l) (opE l) (opF l) (relH l) (relF l) (relE l)
instance : LieRingModule L (VM l) := LieRingModule.compLieHom _ (rep l)
instance : LieModule ℂ L (VM l) := LieModule.compLieHom _ (rep l)

lemma h_v (k) : ⁅h,v l k⁆ = (l-2*k) • v l k := by
  change rep l h (v l k) = _
  rw [rep,act_h,opH_v]
lemma f_v (k) : ⁅f,v l k⁆ = v l (k+1) := by
  change rep l f (v l k) = _
  rw [rep,act_f,opF_v]
lemma e_v (k) : ⁅e,v l k⁆ = (k*(l-k+1)) • v l (k-1) := by
  change rep l e (v l k) = _
  rw [rep,act_e,opE_v]

/-! ### Step 2. The universal property -/
section Universal
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
/-- The vectors f^k x. -/
abbrev iter (x : V) (k : ℕ) : V := chain (toEnd ℂ L V f) x k

lemma iter_h {x : V} (hx : ⁅h,x⁆ = l • x) (k : ℕ) : ⁅h,iter x k⁆ = (l-2*k) • iter x k := by
  have s := shift (toEnd ℂ L V h) (toEnd ℂ L V f) (-2) relHF hx k
  rw [toEnd_apply_apply] at s
  rw [s]
  module

lemma iter_e {x : V} (ex : ⁅e,x⁆ = 0) (hx : ⁅h,x⁆ = l • x) (k : ℕ) :
    ⁅e,iter x (k+1)⁆ = ((k+1:ℂ)*(l-k)) • iter x k :=
  raiseStep (toEnd ℂ L V h) (toEnd ℂ L V e) (toEnd ℂ L V f) relHF relEF hx ex k

/-- Existence: the map v_k ↦ f^k x commutes with h, e and f. -/
def lift (x : V) (ex : ⁅e,x⁆ = 0) (hx : ⁅h,x⁆ = l • x) : VM l →ₗ⁅ℂ,L⁆ V :=
  have c (k) : (basis l).constr ℂ (iter x) (v l k) = iter x k := Module.Basis.constr_basis _ _ _ _
  have onBasis (y : L) (t : ∀ k, (basis l).constr ℂ (iter x) ⁅y,v l k⁆ = ⁅y,iter x k⁆) (w) :
      (basis l).constr ℂ (iter x) ⁅y,w⁆ = ⁅y,(basis l).constr ℂ (iter x) w⁆ := by
    suffices ((basis l).constr ℂ (iter x)) ∘ₗ toEnd ℂ L (VM l) y =
      toEnd ℂ L V y ∘ₗ ((basis l).constr ℂ (iter x)) from DFunLike.congr_fun this w
    apply (basis l).ext
    intro k
    change (basis l).constr ℂ (iter x) ⁅y,v l k⁆ = ⁅y,(basis l).constr ℂ (iter x) (v l k)⁆
    rw [t,c]
  homOf ((basis l).constr ℂ (iter x))
    (onBasis h fun k => by rw [h_v,map_smul,c,iter_h l hx])
    (onBasis e fun k => by
      rw [e_v,map_smul,c]
      cases k with
      | zero => simpa [chain] using ex.symm
      | succ k =>
        rw [iter_e l ex hx,Nat.add_sub_cancel,Nat.cast_succ]
        module)
    (onBasis f fun k => by rw [f_v,c]; rfl)

lemma lift_v (x : V) (ex : ⁅e,x⁆ = 0) (hx : ⁅h,x⁆ = l • x) (k) :
    lift l x ex hx (v l k) = iter x k := Module.Basis.constr_basis _ _ _ _

/-- Uniqueness: φ(v_k) = φ(f^k v_0) = f^k x. -/
lemma image_v (φ : VM l →ₗ⁅ℂ,L⁆ V) (k) : φ (v l k) = iter (φ (v l 0)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← f_v,LieModuleHom.map_lie,ih]; rfl

theorem universal (x : V) (ex : ⁅e,x⁆ = 0) (hx : ⁅h,x⁆ = l • x) :
    ∃! φ : VM l →ₗ⁅ℂ,L⁆ V, φ (v l 0) = x := by
  refine ⟨lift l x ex hx,lift_v l x ex hx 0,fun ψ hψ => ?_⟩
  suffices (ψ : VM l →ₗ[ℂ] V) = (lift l x ex hx : VM l →ₗ[ℂ] V) from
    LieModuleHom.ext fun w => DFunLike.congr_fun this w
  apply (basis l).ext
  intro k
  change ψ (v l k) = lift l x ex hx (v l k)
  rw [image_v,hψ,lift_v]
end Universal

/-! ### Step 3. Invariant subspaces -/
/-- With a vector an invariant subspace contains each v_j that occurs in it:
the eigenvalues l-2j of h are different. -/
lemma component (N : LieSubmodule ℂ L (VM l)) (s : Finset ℕ) :
    ∀ c : ℕ → ℂ, ∑ j ∈ s, c j • v l j ∈ N → ∀ j ∈ s, c j ≠ 0 → v l j ∈ N := by
  induction s using Finset.induction_on with
  | empty => intro _ _ j hj; simp at hj
  | insert a s ha ih =>
    intro c hc
    -- (h - (l-2a)) x has no component at a
    have shifted : ∑ j ∈ s, (c j*(2*a-2*j)) • v l j ∈ N := by
      have m := N.sub_mem (N.lie_mem (x := h) hc) (N.smul_mem (l-2*a) hc)
      suffices q : ⁅h, ∑ j ∈ insert a s, c j • v l j⁆ -
          (l-2*a) • ∑ j ∈ insert a s, c j • v l j = ∑ j ∈ s, (c j*(2*a-2*j)) • v l j by
        rw [← q]; exact m
      rw [lie_sum,Finset.smul_sum,← Finset.sum_sub_distrib,Finset.sum_insert ha]
      have z : ⁅h,c a • v l a⁆ - (l-2*a) • c a • v l a = 0 := by rw [lie_smul,h_v]; module
      rw [z,zero_add]
      apply Finset.sum_congr rfl
      intro j _
      rw [lie_smul,h_v]; module
    have rest : ∀ j ∈ s, c j ≠ 0 → v l j ∈ N := by
      intro j hj cj
      apply ih _ shifted j hj
      apply mul_ne_zero cj
      rw [← mul_sub]
      apply mul_ne_zero two_ne_zero
      rw [sub_ne_zero]
      intro q
      exact ha (Nat.cast_injective (R := ℂ) q ▸ hj)
    intro j hj cj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [Finset.sum_insert ha] at hc
      have r : ∑ i ∈ s, c i • v l i ∈ N := by
        apply sum_mem
        intro i hi
        by_cases q : c i = 0
        · rw [q,zero_smul]; exact N.zero_mem
        · exact N.smul_mem _ (rest i hi q)
      have t := N.sub_mem hc r
      rw [add_sub_cancel_right] at t
      exact (N.toSubmodule.smul_mem_iff cj).mp t
    · exact rest j hj cj

lemma mem_of_coord (N : LieSubmodule ℂ L (VM l)) {x} (hx : x ∈ N) (j : ℕ)
    (hj : (basis l).repr x j ≠ 0) : v l j ∈ N := by
  apply component l N ((basis l).repr x).support (fun j => (basis l).repr x j) _ j
    (Finsupp.mem_support_iff.mpr hj) hj
  have t := (basis l).linearCombination_repr x
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at t
  rw [t]; exact hx

/-- A nonzero invariant subspace is the span of v_k, v_{k+1}, …, and l = k-1 if k ≥ 1. -/
lemma invariant (N : LieSubmodule ℂ L (VM l)) (hN : N ≠ ⊥) :
    ∃ k : ℕ, N.toSubmodule = Submodule.span ℂ (v l '' Set.Ici k) ∧ (1 ≤ k → l = k-1) := by
  classical
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun z => hN ((LieSubmodule.toSubmodule_eq_bot N).mp z))
  have ex : ∃ j, v l j ∈ N := by
    by_contra c
    push Not at c
    apply nx
    apply (basis l).repr.map_eq_zero_iff.mp
    ext j
    by_contra q
    exact c j (mem_of_coord l N hx j q)
  let k := Nat.find ex
  have hk : v l k ∈ N := Nat.find_spec ex
  have later (j : ℕ) (hj : k ≤ j) : v l j ∈ N := by
    induction j, hj using Nat.le_induction with
    | base => exact hk
    | succ j _ ih => rw [← f_v]; exact N.lie_mem ih
  refine ⟨k,le_antisymm ?_ ?_,?_⟩
  · intro y hy
    rw [← (basis l).linearCombination_repr y,Finsupp.linearCombination_apply,Finsupp.sum]
    apply Submodule.sum_mem
    intro j hj
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,?_,rfl⟩)
    exact Nat.find_min' ex (mem_of_coord l N hy j (Finsupp.mem_support_iff.mp hj))
  · rw [Submodule.span_le]
    rintro _ ⟨j,hj,rfl⟩
    exact later j hj
  · intro one
    have m := N.lie_mem (x := e) hk
    rw [e_v] at m
    have less : v l (k-1) ∉ N := Nat.find_min ex (by omega)
    have z : (k:ℂ)*(l-k+1) = 0 := by
      by_contra q
      exact less ((N.toSubmodule.smul_mem_iff q).mp m)
    have nk : (k:ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    linear_combination (mul_eq_zero.mp z).resolve_left nk

instance : Nontrivial (VM l) := ⟨v l 0,0,(basis l).ne_zero 0⟩

lemma span_all : Submodule.span ℂ (v l '' Set.Ici 0) = ⊤ := by
  rw [show Set.Ici (0:ℕ) = Set.univ by ext; simp,Set.image_univ]
  exact (basis l).span_eq

/-- Part (b). -/
theorem irreducible_of (hl : ∀ m : ℕ, l ≠ m) : IsIrreducible ℂ L (VM l) := by
  apply IsIrreducible.mk
  intro N hN
  obtain ⟨k,s,t⟩ := invariant l N hN
  cases k with
  | zero => rw [← LieSubmodule.toSubmodule_eq_top,s,span_all]
  | succ k => exact (hl k (by rw [t (by omega)]; push_cast; ring)).elim

/-! ### Step 4. The case l = m -/
variable (m : ℕ)
lemma span_stable (y : L) (S : Submodule ℂ (VM l)) (s : Set (VM l)) (hs : S = Submodule.span ℂ s)
    (t : ∀ x ∈ s, ⁅y,x⁆ ∈ S) : ∀ x ∈ S, ⁅y,x⁆ ∈ S := by
  subst hs
  have q : Submodule.span ℂ s ≤ (Submodule.span ℂ s).comap (toEnd ℂ L (VM l) y) :=
    Submodule.span_le.mpr t
  exact q

/-- The span S of v_{m+1}, v_{m+2}, … is invariant, because e v_{m+1} = 0. -/
def tail : LieSubmodule ℂ L (VM (m:ℂ)) :=
  ofStable (Submodule.span ℂ (v m '' Set.Ici (m+1)))
    (span_stable _ h _ _ rfl (by
      rintro _ ⟨k,hk,rfl⟩
      rw [h_v]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,hk,rfl⟩)))
    (span_stable _ e _ _ rfl (by
      rintro _ ⟨k,hk,rfl⟩
      rw [e_v]
      by_cases q : k = m+1
      · subst k; simp
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨k-1,by simp only [Set.mem_Ici] at *; omega,rfl⟩)))
    (span_stable _ f _ _ rfl (by
      rintro _ ⟨k,hk,rfl⟩
      rw [f_v]; exact Submodule.subset_span ⟨k+1,Set.mem_Ici.mpr (Nat.le_succ_of_le hk),rfl⟩))

lemma tail_sub : (tail m).toSubmodule = Submodule.span ℂ (v m '' Set.Ici (m+1)) := rfl

lemma mem_tail (x : VM (m:ℂ)) : x ∈ tail m ↔ ∀ k ≤ m, (basis m).repr x k = 0 := by
  rw [← LieSubmodule.mem_toSubmodule,tail_sub,Module.Basis.mem_span_image]
  constructor
  · intro s k hk
    by_contra q
    have := s (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr q))
    simp only [Set.mem_Ici] at this
    omega
  · intro s k hk
    by_contra q
    simp only [Set.mem_Ici] at q
    exact Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hk) (s k (by omega))

lemma tail_only (N : LieSubmodule ℂ L (VM (m:ℂ))) : N = ⊥ ∨ N = ⊤ ∨ N = tail m := by
  by_cases hN : N = ⊥
  · exact .inl hN
  obtain ⟨k,s,t⟩ := invariant _ N hN
  cases k with
  | zero => right; left; rw [← LieSubmodule.toSubmodule_eq_top,s,span_all]
  | succ k =>
    have q : m = k := by
      have := t (by omega)
      push_cast at this
      exact_mod_cast this.trans (add_sub_cancel_right (k:ℂ) 1)
    subst k
    right; right
    exact LieSubmodule.toSubmodule_injective (s.trans (tail_sub m).symm)

lemma iter_v (l : ℂ) (j k : ℕ) : iter (v l j) k = v l (j+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,chain,toEnd_apply_apply]; exact (congrArg _ ih).trans (f_v l (j+k))

/-- S ≅ M(-m-2) by v_k ↦ v_{m+1+k}. -/
lemma tail_iso : Nonempty (VM (-(m:ℂ)-2) ≃ₗ⁅ℂ,L⁆ tail m) := by
  let T := lift (-(m:ℂ)-2) (v (m:ℂ) (m+1)) (by rw [e_v]; simp) (by
    rw [h_v]; congr 1; push_cast; ring)
  have tv (k) : T (v _ k) = v (m:ℂ) (m+1+k) := by rw [lift_v,iter_v]
  apply Maps.image T
  · rw [← LieModuleHom.coe_toLinearMap,← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot_of_injective
    have e : (T : VM (-(m:ℂ)-2) →ₗ[ℂ] VM (m:ℂ)) =
        (basis (-(m:ℂ)-2)).constr ℂ (fun k => v (m:ℂ) (m+1+k)) := by
      apply (basis _).ext
      intro k
      rw [Module.Basis.constr_basis]
      exact tv k
    rw [e]
    apply Module.Basis.injective_constr_of_linearIndependent
    exact (basis (m:ℂ)).linearIndependent.comp _ (add_right_injective (m+1))
  · intro y
    have r : (tail m).toSubmodule = LinearMap.range (T : VM (-(m:ℂ)-2) →ₗ[ℂ] VM (m:ℂ)) := by
      rw [LinearMap.range_eq_map,← (basis (-(m:ℂ)-2)).span_eq,Submodule.map_span,tail_sub]
      congr 1
      ext z
      constructor
      · rintro ⟨k,hk,rfl⟩
        refine ⟨_,⟨k-(m+1),rfl⟩,(tv _).trans ?_⟩
        rw [Nat.add_sub_cancel' hk]
      · rintro ⟨_,⟨k,rfl⟩,rfl⟩
        exact ⟨m+1+k,by simp,(tv k).symm⟩
    rw [← LieSubmodule.mem_toSubmodule,r]
    rfl

lemma iter_lad (k : ℕ) : iter (vec m 0) k = vec m k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ⁅f,iter (vec m 0) k⁆ = _
    rw [ih,f_vec]

/-- M(m)/S ≅ V_m: the images of v_0, …, v_m are the basis of the ladder. -/
lemma quotient_iso : Nonempty ((VM (m:ℂ) ⧸ tail m) ≃ₗ⁅ℂ,L⁆ Lad m) := by
  let T := lift (m:ℂ) (vec m 0) (e_vec_zero m) (by rw [h_vec]; simp)
  have tv (k) : T (v _ k) = if q : k ≤ m then unitVec m ⟨k,by omega⟩ else 0 := by
    rw [lift_v,iter_lad,vec]
  have coord (x : VM (m:ℂ)) (i : Fin (m+1)) : T x i = (basis (m:ℂ)).repr x i.val := by
    suffices LinearMap.proj i ∘ₗ (T : VM (m:ℂ) →ₗ[ℂ] Lad m) =
      FunLike.evalLinearMap ℂ (ℕ →₀ ℂ) i.val ∘ₗ ((basis (m:ℂ)).repr : VM (m:ℂ) →ₗ[ℂ] _) from
        DFunLike.congr_fun this x
    apply (basis _).ext
    intro k
    change T (v _ k) i = (basis (m:ℂ)).repr (basis _ k) i.val
    rw [tv,Module.Basis.repr_self,Finsupp.single_apply]
    split_ifs with a b b
    · subst k; simp [unitVec]
    · simp [unitVec,Fin.ext_iff,Ne.symm b]
    · omega
    · rfl
  apply Maps.quotient T (tail m)
  · apply Maps.surjective_of_ne T (x := v _ 0)
    rw [tv]
    intro z
    have := congrFun z 0
    simp [unitVec] at this
  · intro x
    rw [mem_tail]
    constructor
    · intro z k hk
      rw [← coord x ⟨k,by omega⟩,z]; rfl
    · intro z
      funext i
      rw [coord,z _ (by omega)]; rfl

lemma tail_ne_bot : tail m ≠ ⊥ := by
  intro c
  have t : v (m:ℂ) (m+1) ∈ tail m := Submodule.subset_span ⟨m+1,by simp,rfl⟩
  rw [c] at t
  exact (basis (m:ℂ)).ne_zero _ ((LieSubmodule.mem_bot _).mp t)
lemma tail_ne_top : tail m ≠ ⊤ := by
  intro c
  have t : v (m:ℂ) 0 ∈ tail m := by rw [c]; trivial
  have := (mem_tail m _).mp t 0 (by omega)
  simp at this

/-- ring.lie-representations.verma.proof. All parts: the formulas, the universal property,
the irreducible case, and the complete list of invariant subspaces for l = m. -/
theorem verma :
    (∀ (l : ℂ) (k : ℕ), ⁅h,v l k⁆ = (l-2*k) • v l k ∧ ⁅f,v l k⁆ = v l (k+1) ∧
      ⁅e,v l k⁆ = (k*(l-k+1)) • v l (k-1)) ∧
    (∀ (l : ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
      (x : V), ⁅e,x⁆ = 0 → ⁅h,x⁆ = l • x → ∃! φ : VM l →ₗ⁅ℂ,L⁆ V, φ (v l 0) = x) ∧
    (∀ l : ℂ, (∀ m : ℕ, l ≠ m) → IsIrreducible ℂ L (VM l)) ∧
    (∀ m : ℕ, ∃ S : LieSubmodule ℂ L (VM (m:ℂ)),
      S.toSubmodule = Submodule.span ℂ (v m '' Set.Ici (m+1)) ∧ S ≠ ⊥ ∧ S ≠ ⊤ ∧
      (∀ N : LieSubmodule ℂ L (VM (m:ℂ)), N = ⊥ ∨ N = ⊤ ∨ N = S) ∧
      Nonempty (S ≃ₗ⁅ℂ,L⁆ VM (-(m:ℂ)-2)) ∧
      Nonempty ((VM (m:ℂ) ⧸ S) ≃ₗ⁅ℂ,L⁆ Lad m) ∧
      IsIrreducible ℂ L (Lad m) ∧ Module.finrank ℂ (Lad m) = m+1 ∧
      ¬ ∃ N : LieSubmodule ℂ L (VM (m:ℂ)), IsCompl S N) := by
  refine ⟨fun l k => ⟨h_v l k,f_v l k,e_v l k⟩,fun l {V} _ _ _ _ x => universal l x,
    irreducible_of,fun m => ⟨tail m,rfl,tail_ne_bot m,tail_ne_top m,tail_only m,
      (tail_iso m).map LieModuleEquiv.symm,quotient_iso m,inferInstance,lad_finrank m,?_⟩⟩
  rintro ⟨N,c⟩
  rcases tail_only m N with rfl | rfl | rfl
  · exact tail_ne_top m (by simpa using c.sup_eq_top)
  · exact tail_ne_bot m (by simpa using c.inf_eq_bot)
  · exact tail_ne_bot m (by simpa using c.inf_eq_bot)
end
end Arche.Lessons.LieRepresentations.Verma
