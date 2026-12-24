import Mathlib
import Arche.Lessons.Singular.Chains

/-! top.singular.homotopy.proof: the prism. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Homotopy
open Pairs Chains Function
universe u v w

section formal
variable {R : Type v} [CommRing R] {E : Type u} {k : ℕ}

/-- The corners `v_0, …, v_i, w_i, …` of the `i`-th simplex of the prism. -/
def mix (v w : Fin k → E) (i : Fin k) : Fin (k+1) → E := fun j =>
  if h : i.1 < j.1 then w ⟨j.1-1,by omega⟩ else v ⟨j.1,by omega⟩

/-- The simplex `v_0, …, v_{m-1}, w_m, …` between the bottom and the top. -/
def cut (v w : Fin k → E) (m : ℕ) : Fin k → E := fun j => if j.1 < m then v j else w j

variable (R) in
/-- The chain `p_n = Σ (-1)^i [v_0, …, v_i, w_i, …, w_n]`. -/
def prism (v w : Fin k → E) : (Fin (k+1) → E) →₀ R :=
  ∑ i : Fin k, (-1 : R)^(i:ℕ) • Finsupp.single (mix v w i) 1

/-- Leaving out `v_i`. -/
lemma omit_v (v w : Fin k → E) (i : Fin k) :
    mix v w i ∘ i.castSucc.succAbove = cut v w i := by
  funext j
  simp only [comp_apply,mix,cut,Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  by_cases h : j.1 < i.1
  · simp [h,not_lt.mpr h.le]
  · simp [h,Nat.lt_succ_of_le (not_lt.mp h)]

/-- Leaving out `w_i`. -/
lemma omit_w (v w : Fin k → E) (i : Fin k) :
    mix v w i ∘ (i.castSucc.succAbove i).succAbove = cut v w (i+1) := by
  funext j
  simp only [comp_apply,mix,cut,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,lt_irrefl,ite_false,
    Fin.val_succ]
  by_cases h : j.1 < i.1+1
  · simp only [h,ite_true,Fin.val_castSucc]
    rw [dite_eq_right (by omega)]
  · simp [h,show i.1 < j.1+1 by omega]

lemma sav (p : Fin (k+1)) (q : Fin k) :
    ((p.succAbove q : Fin (k+1)) : ℕ) = if q.1 < p.1 then q.1 else q.1+1 := by
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split_ifs <;> simp

/-- Leaving out the corner with another number `j` gives a simplex of the prism over the
`j`-th face. -/
lemma omit_other (v w : Fin (k+1) → E) (j : Fin (k+1)) (i : Fin k) :
    mix v w (j.succAbove i) ∘ ((j.succAbove i).castSucc.succAbove j).succAbove =
      mix (v ∘ j.succAbove) (w ∘ j.succAbove) i := by
  funext l
  simp only [comp_apply,mix]
  split_ifs with h₁ h₂ h₂
  · congr 1; apply Fin.ext
    simp only [sav,Fin.val_castSucc] at *
    split_ifs at * <;> omega
  · exfalso
    simp only [sav,Fin.val_castSucc] at *
    split_ifs at * <;> omega
  · exfalso
    simp only [sav,Fin.val_castSucc] at *
    split_ifs at * <;> omega
  · congr 1; apply Fin.ext
    simp only [sav,Fin.val_castSucc] at *
    split_ifs at * <;> omega

lemma sign_other (j : Fin (k+1)) (i : Fin k) :
    (-1 : R)^((j.succAbove i : Fin (k+1)) : ℕ) *
      (-1)^(((j.succAbove i).castSucc.succAbove j : Fin (k+2)) : ℕ) = -((-1)^(j:ℕ) * (-1)^(i:ℕ)) := by
  rw [← pow_add,← pow_add]
  by_cases h : i.1 < j.1
  · have e : ((j.succAbove i : Fin (k+1)) : ℕ) = i := by simp [Fin.succAbove,Fin.lt_def,h]
    have e' : (((j.succAbove i).castSucc.succAbove j : Fin (k+2)) : ℕ) = j+1 := by
      rw [Fin.succAbove]; simp [Fin.lt_def,e,not_lt.mpr h.le]
    rw [e,e',← add_assoc,pow_succ,mul_neg_one,add_comm]
  · have e : ((j.succAbove i : Fin (k+1)) : ℕ) = i+1 := by simp [Fin.succAbove,Fin.lt_def,h]
    have e' : (((j.succAbove i).castSucc.succAbove j : Fin (k+2)) : ℕ) = j := by
      rw [Fin.succAbove]; simp [Fin.lt_def,e,show j.1 < i.1+1 by omega]
    rw [e,e',add_right_comm,pow_succ,mul_neg_one,add_comm (i:ℕ)]

lemma swap {M : Type*} [AddCommGroup M] (F : Fin (k+1) → Fin (k+1) → M) :
    ∑ i, ∑ j, F i (i.succAbove j) = ∑ j, ∑ i, F (j.succAbove i) j := by
  have h₁ : ∑ i, ∑ j, F i j = ∑ i, F i i + ∑ i, ∑ j, F i (i.succAbove j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_succAbove _ i
  have h₂ : ∑ j, ∑ i, F i j = ∑ i, F i i + ∑ j, ∑ i, F (j.succAbove i) j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_succAbove _ i
  rw [Finset.sum_comm] at h₂
  exact add_left_cancel (h₁.symm.trans h₂)

/-- Step 1: `∂p_n = [w] - [v] - Σ (-1)^j (δ_j × id)_# p_{n-1}`. -/
theorem prism_bd (v w : Fin (k+1) → E) : td R E (k+1) (prism R v w) =
    Finsupp.single w 1 - Finsupp.single v 1 -
      ∑ j : Fin (k+1), (-1 : R)^(j:ℕ) • prism R (v ∘ j.succAbove) (w ∘ j.succAbove) := by
  let F (i j : Fin (k+1)) : (Fin (k+1) → E) →₀ R :=
    ((-1 : R)^(i:ℕ) * (-1)^((i.castSucc.succAbove j : Fin (k+2)) : ℕ)) •
      Finsupp.single (mix v w i ∘ (i.castSucc.succAbove j).succAbove) 1
  let T (m : ℕ) : (Fin (k+1) → E) →₀ R := Finsupp.single (cut v w m) 1
  have one (i : Fin (k+1)) : td R E (k+1) ((-1 : R)^(i:ℕ) • Finsupp.single (mix v w i) 1) =
      (T i - T (i+1)) + ∑ j, F i (i.succAbove j) := by
    rw [map_smul,td_single,Fin.sum_univ_succAbove _ i.castSucc,omit_v,Fin.val_castSucc,smul_add,
      smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul,Finset.smul_sum]
    simp only [smul_smul]
    rw [Fin.sum_univ_succAbove _ i,omit_w,← add_assoc]
    congr 1
    rw [sub_eq_add_neg,← neg_one_smul R (T (i+1))]
    congr 2
    have e : ((i.castSucc.succAbove i : Fin (k+2)) : ℕ) = i+1 := by simp [Fin.succAbove]
    rw [e,pow_succ,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  -- The first two kinds of terms cancel except at the two ends.
  have tele : ∑ i : Fin (k+1), (T i - T (i+1)) = Finsupp.single w 1 - Finsupp.single v 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => T i - T (i+1)),Finset.sum_range_sub']
    congr 2
    exact congrArg (fun z => Finsupp.single z (1:R)) (funext fun j => by simp [cut,j.2])
  rw [prism,map_sum,Finset.sum_congr rfl fun i _ => one i,Finset.sum_add_distrib,tele,swap,
    sub_eq_add_neg _ (∑ j, _),← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prism,Finset.smul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [F]
  rw [omit_other,sign_other,neg_smul,smul_smul]

end formal

open scoped ContinuousMap
local notation "I" => unitInterval
variable {R : Type v} [CommRing R] {X : Type u} {Y : Type w} [TopologicalSpace X]
  [TopologicalSpace Y] {k : ℕ}

/-- The prism `Δ × [0,1]`, a convex set. -/
def box (k : ℕ) : Set ((Fin k → ℝ) × ℝ) := splx k ×ˢ Set.Icc (0:ℝ) 1
lemma convex_box (k : ℕ) : Convex ℝ (box k) := (convex_splx k).prod (convex_Icc 0 1)

/-- The corners `v_i = (e_i,0)` and `w_i = (e_i,1)`. -/
def low (i : Fin k) : box k := ⟨((corner i).1,0),(corner i).2,by simp⟩
def high (i : Fin k) : box k := ⟨((corner i).1,1),(corner i).2,by simp⟩

/-- The map `F ∘ (σ × id)` on the prism. -/
def fill (F : C(I × X,Y)) (σ : C(Δ k,X)) : C(box k,Y) where
  toFun q := F (⟨q.1.2,q.2.2⟩,σ ⟨q.1.1,q.2.1⟩)
  continuous_toFun := by fun_prop

/-- The map `δ_j × id`. -/
def side (j : Fin (k+1)) : C(box k,box (k+1)) where
  toFun q := ⟨((face j ⟨q.1.1,q.2.1⟩).1,q.1.2),(face j _).2,q.2.2⟩
  continuous_toFun := by fun_prop

lemma fill_side (F : C(I × X,Y)) (σ : C(Δ (k+1),X)) (j : Fin (k+1)) :
    (fill F σ).comp (side j) = fill F (σ.comp (face j)) := rfl

lemma side_aff {l : ℕ} (j : Fin (k+1)) (u : Fin l → box k) :
    (side j).comp (aff (convex_box k) u) = aff (convex_box (k+1)) (side j ∘ u) := by
  ext t
  · simp only [ContinuousMap.comp_apply,side,face,aff,ContinuousMap.coe_mk,comp_apply,
      Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
      Finset.mul_sum,mul_assoc]
    exact Finset.sum_comm
  · simp [side,aff,Prod.snd_sum]

lemma side_low (j : Fin (k+1)) : side j ∘ low = low ∘ j.succAbove := by
  funext i
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (aff_corner _ _ i)) rfl)
lemma side_high (j : Fin (k+1)) : side j ∘ high = high ∘ j.succAbove := by
  funext i
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (aff_corner _ _ i)) rfl)

lemma fill_low (F : C(I × X,Y)) (σ : C(Δ k,X)) :
    (fill F σ).comp (aff (convex_box k) low) = ⟨fun t => F (0,σ t),by fun_prop⟩ := by
  ext t
  have h : aff (convex_box k) low t = ⟨(t.1,0),t.2,by simp⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · simpa [aff,low,Prod.fst_sum] using congrArg (fun f => (f t).1) (aff_id k)
    · simp [aff,low,Prod.snd_sum]
  rw [ContinuousMap.comp_apply,h]
  rfl

lemma fill_high (F : C(I × X,Y)) (σ : C(Δ k,X)) :
    (fill F σ).comp (aff (convex_box k) high) = ⟨fun t => F (1,σ t),by fun_prop⟩ := by
  ext t
  have h : aff (convex_box k) high t = ⟨(t.1,1),t.2,by simp⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · simpa [aff,high,Prod.fst_sum] using congrArg (fun f => (f t).1) (aff_id k)
    · simpa [aff,high,Prod.snd_sum] using t.2.2
  rw [ContinuousMap.comp_apply,h]
  rfl

variable (R) in
/-- `P σ = (F ∘ (σ × id))_# p_n`. -/
def P (F : C(I × X,Y)) (k : ℕ) : (C(Δ k,X) →₀ R) →ₗ[R] (C(Δ (k+1),Y) →₀ R) :=
  Finsupp.linearCombination R
    fun σ => psh R (fill F σ) (k+1) (real R (convex_box k) (k+1) (prism R low high))

@[simp] lemma P_single (F : C(I × X,Y)) (σ : C(Δ k,X)) : P R F k (Finsupp.single σ 1) =
    psh R (fill F σ) (k+1) (real R (convex_box k) (k+1) (prism R low high)) := by simp [P]

/-- The prism over the `j`-th face. -/
lemma P_face (F : C(I × X,Y)) (σ : C(Δ (k+1),X)) (j : Fin (k+1)) :
    P R F k (Finsupp.single (σ.comp (face j)) 1) = psh R (fill F σ) (k+1)
      (real R (convex_box (k+1)) (k+1) (prism R (low ∘ j.succAbove) (high ∘ j.succAbove))) := by
  rw [P_single,← fill_side]
  simp only [prism,map_sum,map_smul,real_single,psh_single,ContinuousMap.comp_assoc,side_aff]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 4
  rw [← side_low,← side_high]
  funext l
  simp only [comp_apply,mix]
  split_ifs <;> rfl

/-- Step 2: `∂P + P∂ = g_# - f_#`. -/
theorem P_bd {f g : C(X,Y)} (F : f.Homotopy g) (x : C(Δ (k+1),X) →₀ R) :
    bd R Y (k+1) (P R F.toContinuousMap (k+1) x) + P R F.toContinuousMap k (bd R X k x) =
      psh R g (k+1) x - psh R f (k+1) x := by
  refine hom_ext (f := bd R Y (k+1) ∘ₗ P R F.toContinuousMap (k+1) +
    P R F.toContinuousMap k ∘ₗ bd R X k) (g := psh R g (k+1) - psh R f (k+1)) (fun σ => ?_) x
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,bd_single,map_sum,
    map_smul,P_face]
  rw [P_single,psh_bd,real_bd,prism_bd]
  simp only [map_sub,map_sum,map_smul,real_single,psh_single]
  rw [sub_add_cancel,fill_low,fill_high]
  congr 3
  · ext t; exact F.map_one_left _
  · ext t; exact F.map_zero_left _

lemma P_bd₀ {f g : C(X,Y)} (F : f.Homotopy g) (x : C(Δ 0,X) →₀ R) :
    bd R Y 0 (P R F.toContinuousMap 0 x) = psh R g 0 x - psh R f 0 x := by
  refine hom_ext (f := bd R Y 0 ∘ₗ P R F.toContinuousMap 0)
    (g := psh R g 0 - psh R f 0) (fun σ => ?_) x
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,psh_single]
  rw [show g.comp σ = f.comp σ from ContinuousMap.ext fun t => isEmptyElim t,sub_self,P_single]
  simp [prism]

/-- If `F(A × [0,1]) ⊆ B`, then `P` sends the chains in `A` into the chains in `B`. -/
lemma P_into (F : C(I × X,Y)) {A : Set X} {B : Set Y} (h : ∀ t, ∀ a ∈ A, F (t,a) ∈ B) (k) :
    ∀ x ∈ (within R A).S k, P R F k x ∈ (within R B).S (k+1) :=
  supported_into (f := P R F k) fun σ hσ => by
    rw [P_single]
    simp only [prism,map_sum,map_smul,real_single,psh_single]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Finsupp.single_mem_supported R _ fun t => h _ _ (hσ _))

/-- top.singular.homotopy.proof, part (a). -/
theorem partA {f g : C(X,Y)} {A : Set X} {B : Set Y} (F : f.Homotopy g)
    (hF : ∀ t, ∀ a ∈ A, F (t,a) ∈ B) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (n : ℕ) :
    mapRel R f hf n = mapRel R g hg n :=
  homotopic _ _ _ _ _ _ (P R F.toContinuousMap) (P_bd₀ F) (fun _ => P_bd F)
    (fun _ _ _ => trivial) (P_into _ hF) _

/-- The same homotopy for reduced homology. -/
theorem partA_red {f g : C(X,Y)} (F : f.Homotopy g) (k : ℕ) : mapRed R f k = mapRed R g k :=
  homotopic _ _ _ _ _ _ (P R F.toContinuousMap) (P_bd₀ F) (fun _ => P_bd F)
    (fun _ _ _ => trivial) (fun k _ h => (Submodule.mem_bot R).mpr
      ((congrArg (P R F.toContinuousMap k) ((Submodule.mem_bot R).mp h)).trans (map_zero _))) _

lemma mapRel_comp {W : Type*} [TopologicalSpace W] {A : Set X} {B : Set Y} {C : Set W}
    (g : C(Y,W)) (f : C(X,Y)) (hg : Set.MapsTo g B C) (hf : Set.MapsTo f A B) (n : ℕ) (x) :
    mapRel R g hg n (mapRel R f hf n x) = mapRel R (g.comp f) (hg.comp hf) n x := by
  obtain ⟨z,hz,rfl⟩ := rep x
  simp only [map_cls,push_comp]

lemma mapRel_id {A : Set X} (n : ℕ) (x) :
    mapRel R (ContinuousMap.id X) (Set.mapsTo_id A) n x = x := by
  obtain ⟨z,hz,rfl⟩ := rep x
  simp only [map_cls,push_id]

lemma mapRed_comp {W : Type*} [TopologicalSpace W] (g : C(Y,W)) (f : C(X,Y)) (k : ℕ) (x) :
    mapRed R g k (mapRed R f k x) = mapRed R (g.comp f) k x := by
  obtain ⟨z,hz,rfl⟩ := rep x
  simp only [map_cls,push_comp]

lemma mapRed_id (k : ℕ) (x) : mapRed R (ContinuousMap.id X) k x = x := by
  obtain ⟨z,hz,rfl⟩ := rep x
  simp only [map_cls,push_id]

/-- A homotopy equivalence of pairs gives isomorphisms. -/
theorem pair_equiv {A : Set X} {B : Set Y} (f : C(X,Y)) (h : C(Y,X)) (hf : Set.MapsTo f A B)
    (hh : Set.MapsTo h B A) (F : (h.comp f).Homotopy (ContinuousMap.id X))
    (hF : ∀ t, ∀ a ∈ A, F (t,a) ∈ A) (G : (f.comp h).Homotopy (ContinuousMap.id Y))
    (hG : ∀ t, ∀ b ∈ B, G (t,b) ∈ B) (n : ℕ) : Bijective (mapRel R f hf n) :=
  bijective_iff_has_inverse.mpr ⟨mapRel R h hh n,
    fun x => by rw [mapRel_comp,partA F hF _ (Set.mapsTo_id A),mapRel_id],
    fun x => by rw [mapRel_comp,partA G hG _ (Set.mapsTo_id B),mapRel_id]⟩

/-- top.singular.homotopy.proof, part (b). -/
theorem partB (f : X ≃ₕ Y) (n : ℕ) : Bijective (mapAbs R f.toFun n) :=
  pair_equiv f.toFun f.invFun _ (Set.mapsTo_empty _ _) f.left_inv.some
    (fun _ _ h => False.elim h) f.right_inv.some (fun _ _ h => False.elim h) n

/-- Homotopy equivalences and reduced homology. -/
theorem partB_red (f : X ≃ₕ Y) (k : ℕ) : Bijective (mapRed R f.toFun k) :=
  bijective_iff_has_inverse.mpr ⟨mapRed R f.invFun k,
    fun x => by rw [mapRed_comp,partA_red f.left_inv.some,mapRed_id],
    fun x => by rw [mapRed_comp,partA_red f.right_inv.some,mapRed_id]⟩

/-- The reduced homology of a point is `0`: there is one simplex `c` for each number of
corners, and `∂c` is `c` for an odd and `0` for an even number of terms. -/
theorem point [Unique X] (k : ℕ) : Subsingleton (HRed R X k) := by
  have uniq (k : ℕ) (σ : C(Δ k,X)) : σ = ContinuousMap.const _ default :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  let c (k : ℕ) : C(Δ k,X) →₀ R := Finsupp.single (ContinuousMap.const _ default) 1
  have all (k : ℕ) (z : C(Δ k,X) →₀ R) : ∃ r : R, z = r • c k := by
    refine ⟨z (ContinuousMap.const _ default),?_⟩
    ext σ
    rw [uniq k σ]
    simp [c]
  have dc (k : ℕ) : bd R X k (c (k+1)) = if Even k then c k else 0 := by
    have h : ∀ i : Fin (k+1), Finsupp.single
        ((ContinuousMap.const (Δ (k+1)) (default : X)).comp (face i)) (1:R) = c k := fun i => rfl
    simp only [c,bd_single]
    simp only [h,← Finset.sum_smul]
    rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : R)^i),neg_one_geom_sum]
    by_cases e : Even k
    · simp [e,Nat.even_add_one,c]
    · simp [e,Nat.even_add_one]
  suffices ∀ x : HRed R X k, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  obtain ⟨z,hz,rfl⟩ := rep x
  obtain ⟨r,rfl⟩ := all k z
  refine (cls_zero _).mpr (mem_B.mpr ?_)
  by_cases e : Even k
  · exact ⟨r • c (k+1),trivial,0,Submodule.zero_mem _,by
      change bd R X k _ + 0 = _
      rw [map_smul,dc,ite_eq_left e,add_zero]⟩
  · cases k with
    | zero => simp at e
    | succ k =>
      have e : Even k := by simpa [Nat.even_add_one] using e
      have h : bd R X k (r • c (k+1)) = 0 := (Submodule.mem_bot R).mp hz.2
      rw [map_smul,dc,ite_eq_left e] at h
      have : r = 0 := by
        simpa [c] using congrArg (fun z : C(Δ k,X) →₀ R => z (ContinuousMap.const _ default)) h
      rw [this,zero_smul]
      exact ⟨0,trivial,0,Submodule.zero_mem _,(add_zero _).trans (map_zero _)⟩

/-- top.singular.homotopy.proof, part (c). -/
theorem partC (x : X) (h : (ContinuousMap.id X).Homotopic (ContinuousMap.const X x)) (k : ℕ) :
    Subsingleton (HRed R X k) := by
  let e : ({x} : Set X) ≃ₕ X := {
    toFun := val {x}
    invFun := ContinuousMap.const X ⟨x,rfl⟩
    left_inv := by
      rw [show (ContinuousMap.const X (⟨x,rfl⟩ : ({x} : Set X))).comp (val {x}) =
        ContinuousMap.id _ from ContinuousMap.ext fun y => Subtype.ext y.2.symm]
    right_inv := h.symm }
  have := point (R := R) (X := ({x} : Set X)) k
  exact (partB_red e k).2.subsingleton

/-- A nonempty convex set is contracted along the segments to one of its points. -/
theorem convex_contract {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {Q : Set E} (hQ : Convex ℝ Q) (x : Q) :
    (ContinuousMap.id Q).Homotopic (ContinuousMap.const Q x) :=
  ⟨{ toFun := fun p => ⟨(1 - (p.1:ℝ)) • p.2.1 + (p.1:ℝ) • x.1,
        hQ p.2.2 x.2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun y => by ext; simp
     map_one_left := fun y => by ext; simp }⟩

/-- top.singular.homotopy.proof: parts (a), (b), (c) and the example of a convex set. -/
theorem certificate (R : Type v) [CommRing R] :
    (∀ (X : Type u) (Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
      (f g : C(X,Y)) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (F : f.Homotopy g),
      (∀ t, ∀ a ∈ A, F (t,a) ∈ B) → ∀ n, mapRel R f hf n = mapRel R g hg n) ∧
    (∀ (X : Type u) (Y : Type w) [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₕ Y),
      ∀ n, Bijective (mapAbs R f.toFun n)) ∧
    (∀ (X : Type u) [TopologicalSpace X] (x : X),
      (ContinuousMap.id X).Homotopic (ContinuousMap.const X x) →
      ∀ k, Subsingleton (HRed R X k)) ∧
    (∀ (N : ℕ) (Q : Set (EuclideanSpace ℝ (Fin N))), Convex ℝ Q → Q.Nonempty →
      ∀ k, Subsingleton (HRed R Q k)) :=
  ⟨fun _ _ _ _ _ _ _ _ hf hg F hF n => partA F hF hf hg n,fun _ _ _ _ f n => partB f n,
    fun _ _ x h k => partC x h k,
    fun _ _ hQ hn k => partC ⟨_,hn.some_mem⟩ (convex_contract hQ _) k⟩
end Arche.Lessons.Singular.Homotopy
