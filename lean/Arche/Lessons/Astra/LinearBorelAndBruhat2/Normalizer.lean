import Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags

namespace Arche.Lessons.Astra.LinearBorelAndBruhat2.Normalizer
open Arche.Lessons.Catalogue.Sylow Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags
open Matrix Subgroup Module
noncomputable section

variable {F : Type*} [Field F] {n : ℕ}

lemma invariant (X : Submodule F (Fin n → F))
    (h : ∀ g ∈ U F n, ∀ x ∈ X, g.val *ᵥ x ∈ X) :
    ∃ j : Fin (n+1), X = stdSpace F n j := by
  classical
  let S := Finset.univ.filter fun i : Fin n => ∃ x ∈ X, x i ≠ 0
  by_cases ne : S.Nonempty
  · let k := S.max' ne
    obtain ⟨x,hx,hk⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ne)).2
    have le : X ≤ stdSpace F n (k.val+1) := by
      intro v hv
      refine mem_stdSpace.mpr fun i hi => Classical.byContradiction fun nz => ?_
      have : i ≤ k := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,nz⟩)
      omega
    have pre : stdSpace F n k.val ≤ X := by
      rw [stdSpace, Submodule.span_le]
      rintro _ ⟨i,hi,rfl⟩
      change i < k at hi
      have strict : GeneralLinearByOrder.Strict (Matrix.single i k (1:F)) := by
        intro a b hb
        apply Matrix.single_apply_of_ne
        rintro ⟨rfl,rfl⟩
        exact hi.not_ge hb
      obtain ⟨g,hg,e⟩ := GeneralLinearByOrder.strict_iff.mp strict
      have m := X.sub_mem (h _ hg x hx) hx
      have m' : (g.val - 1) *ᵥ x ∈ X := by
        rw [sub_mulVec, one_mulVec]
        exact m
      rw [← e, Matrix.single_mulVec, one_mul] at m'
      have eq : Pi.single i (x k) = x k • (Pi.single i 1 : Fin n → F) := by
        ext a
        by_cases ha : a = i <;> simp [ha]
      change Pi.single i (x k) ∈ X at m'
      rw [eq] at m'
      exact (Submodule.smul_mem_iff _ hk).mp m'
    have tail : x - x k • Pi.single k 1 ∈ stdSpace F n k.val := by
      refine mem_stdSpace.mpr fun i hi => ?_
      by_cases e : i = k
      · simp [e]
      · simp [e,mem_stdSpace.mp (le hx) i (by omega)]
    have last : (Pi.single k 1 : Fin n → F) ∈ X :=
      (Submodule.smul_mem_iff _ hk).mp (by simpa using X.sub_mem hx (pre tail))
    refine ⟨⟨k.val+1,by omega⟩,le_antisymm le ?_⟩
    rw [stdSpace, Submodule.span_le]
    rintro _ ⟨i,hi,rfl⟩
    change i.val < k.val + 1 at hi
    by_cases eq : i = k
    · exact eq.symm ▸ last
    · exact pre (single_mem_stdSpace (by omega))
  · refine ⟨0,le_antisymm ?_ ?_⟩
    · intro x hx
      exact mem_stdSpace.mpr fun i _ => Classical.byContradiction fun nz =>
        ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,nz⟩⟩
    · intro x hx
      have z : x = 0 := funext fun i => mem_stdSpace.mp hx i (Nat.zero_le _)
      exact z.symm ▸ X.zero_mem

lemma only (W : Flag F n) (h : Fixes (U F n) W) : W = std F n := by
  refine CompleteFlag.ext (funext fun j => ?_)
  obtain ⟨k,e⟩ := invariant (W.space j) (fun g hg _ hx => mulVec_mem_of_smul_eq (h g hg) j hx)
  have eq := W.finrank_space j
  rw [e, finrank_stdSpace (by omega)] at eq
  exact e.trans (congrArg (stdSpace F n) eq)

lemma recovers (H : Subgroup (GL (Fin n) F)) (l : U F n ≤ H) (u : H ≤ B F n) :
    normalizer (H : Set (GL (Fin n) F)) ≤ B F n := by
  intro g hg
  apply smul_std_iff.mp
  apply only
  intro v hv
  have mem := (mem_normalizer_iff.mp ((normalizer (H : Set (GL (Fin n) F))).inv_mem hg) v).mp (l hv)
  have eq := smul_std_iff.mpr (u mem)
  rw [inv_inv,mul_smul,mul_smul,inv_smul_eq_iff] at eq
  exact eq

lemma nu : normalizer (U F n : Set (GL (Fin n) F)) = B F n := by
  apply le_antisymm (recovers _ le_rfl U_le_B)
  intro g hg
  refine mem_normalizer_iff.2 fun u => ⟨conj_mem_U hg, fun hu => ?_⟩
  simpa [mul_assoc] using conj_mem_U ((B F n).inv_mem hg) hu

lemma residues [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] (m : ℕ) :
    (∏ i ∈ Finset.range m, ∑ j ∈ Finset.range (i+1), Nat.card F ^ j) ≡ 1 [MOD p] := by
  have term (i : ℕ) : (∑ j ∈ Finset.range (i+1), Nat.card F ^ j) ≡ 1 [MOD p] := by
    induction i with
    | zero => simp; rfl
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have h : Nat.card F ^ (i+1) ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_pow (dvd_card (F := F) (p := p)) (by omega))
      simpa using ih.add h
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    rw [Finset.prod_range_succ]
    simpa using ih.mul (term m)

theorem certificate (F : Type*) [Field F] (n : ℕ) :
    (∀ X : Submodule F (Fin n → F),
      (∀ g ∈ U F n, X.map (mulVecLin g.val) = X) ↔ ∃ j : Fin (n+1), X = stdSpace F n j) ∧
    (∀ W : Flag F n, (Fixes (U F n) W ↔ W = std F n) ∧
      (Fixes (B F n) W ↔ W = std F n)) ∧
    normalizer (U F n : Set (GL (Fin n) F)) = B F n ∧
    normalizer (B F n : Set (GL (Fin n) F)) = B F n ∧
    ∀ [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p],
      SylowOfGL F n p ∧ Nat.card (Sylow p (GL (Fin n) F)) ≡ 1 [MOD p] := by
  refine ⟨?_,?_,nu,le_antisymm (recovers _ U_le_B le_rfl) le_normalizer,?_⟩
  · intro X
    constructor
    · intro h
      exact invariant X fun g hg x hx => by
        rw [← h g hg]; exact ⟨x,hx,rfl⟩
    · rintro ⟨j,rfl⟩ g hg
      exact congrArg (fun W : Flag F n => W.space j) (U_fixes_std g hg)
  · intro W
    exact ⟨⟨only W, fun e => e.symm ▸ U_fixes_std⟩,
      ⟨fun h => only W (fun g hg => h g (U_le_B hg)), fun e => by
        subst W; exact fun _ hg => smul_std_iff.mpr hg⟩⟩
  · intro _ p _ _
    obtain ⟨S,hS⟩ := exists_sylow_U (F := F) (n := n) (p := p) GeneralLinearByOrder.card_GL
    obtain ⟨unique,bij⟩ := flags_of_sylow S hS (fun P => by
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (GL (Fin n) F) S P
      exact ⟨g,hg.symm⟩) only
    have count := Nat.card_congr bij.choose
    have idx := Nat.card_congr (cosets (F := F) (n := n)).choose.symm
    change Nat.card (Flag F n) = (B F n).index at idx
    have sum := count.trans (idx.trans index_B)
    refine ⟨⟨GeneralLinearByOrder.card_GL,not_dvd_prod,card_U,⟨S,hS⟩,nu,unique,U_fixes_std,
      bij,count.trans (idx.trans index_quot),sum,count.symm⟩,?_⟩
    rw [sum]; exact residues p n

end
end Arche.Lessons.Astra.LinearBorelAndBruhat2.Normalizer
