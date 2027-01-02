import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Taut
import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Classes

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.RingPS
open Function Arche.Lessons.CharacteristicClasses
open Power ProductPS Cochains Relative Iterate Cohomology Hyper Taut

variable {R X : Type} [CommRing R] [TopologicalSpace X] {d m n : ℕ}

def Truncated (a : HC R X ∅ d) (m : ℕ) : Prop :=
  (∀ i ≤ m, Bijective (fun r : R => r • pw a i)) ∧
  (∀ n : ℕ, (∀ i ≤ m, n ≠ d*i) → ∀ x : HC R X ∅ n, x = 0) ∧
  (∀ i j : ℕ, ab (Nat.left_distrib d i j).symm (pw a i) (pw a j) = pw a (i+j)) ∧
  (∀ i, m < i → pw a i = 0) ∧ pw a (m+1) = 0

private lemma point_coeff {q : ℕ} (hq : q = 0) (e : q + n = n) (π : C(X,PUnit))
    (x : HC R X ∅ n) :
    ∃ E : HC R PUnit ∅ q ≃ₗ[R] R,
      ∀ b, ab e (pul π q b) x = E b • x := by
  subst q
  obtain ⟨E,hE⟩ := (point (R := R) (X := PUnit)).1
  refine ⟨E,fun b => ?_⟩
  have hb : b = E b • one R PUnit := E.injective (by
    rw [map_smul,one,hE,unit,ev_coc,smul_eq_mul,mul_one])
  calc
    _ = ab e (pul π 0 (E b • one R PUnit)) x := by rw [← hb]
    _ = _ := by rw [map_smul,pul_one,map_smul,LinearMap.smul_apply,Classes.unit_ab]

private lemma other (π : C(X,PUnit)) (a : HC R X ∅ d) (n i : ℕ)
    (ne : n ≠ d*i) (b : HC R PUnit ∅ (n-d*i)) : term π a n i b = 0 := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [term,dite_eq_right (not_le.mpr h)]; rfl
  have z : ∀ j : ℕ, 0 < j → ∀ x : HC R PUnit ∅ j, x = 0 := by
    rintro (_|j) hj
    · omega
    exact (point (R := R) (X := PUnit)).2 j
  rw [z _ (by omega) b,map_zero]

private lemma basis_one (π : C(X,PUnit)) (a : HC R X ∅ d) (hd : 0 < d)
    (hf : Free π a (m+1)) (i : Fin (m+1)) : Bijective (fun r : R => r • pw a i.val) := by
  let B (j : Fin (m+1)) := HC R PUnit ∅ (d*i.val - d*j.val)
  obtain ⟨E,hE⟩ := point_coeff (Nat.sub_self (d*i.val)) (Nat.sub_add_cancel le_rfl) π (pw a i)
  have sum (b : ∀ j, B j) :
      ∑ j : Fin (m+1), term π a (d*i) j (b j) = E (b i) • pw a i := by
    rw [Finset.sum_eq_single i,term_eq _ _ le_rfl,hE]
    · intro j _ ne
      exact other _ _ _ _ (fun h => ne (Fin.ext (Nat.eq_of_mul_eq_mul_left hd h.symm))) _
    · simp
  constructor
  · intro r s h
    let b (r : R) : ∀ j, B j := Pi.single i (E.symm r)
    have ev (r : R) : E (b r i) = r := by simp [b]
    have ok (r : R) (j : Fin (m+1)) (h : d*i.val < d*j.val) : b r j = 0 :=
      Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact lt_irrefl _ h) _
    have e : b r = b s := (hf _ (r • pw a i)).unique
      ⟨ok r,by rw [sum,ev]⟩ ⟨ok s,by rw [sum,ev]; exact h⟩
    exact (ev r).symm.trans ((congrArg E (congrFun e i)).trans (ev s))
  · intro x
    obtain ⟨b,⟨_,e⟩,_⟩ := hf (d*i) x
    exact ⟨E (b i),(e.trans (sum b)).symm⟩

private lemma at_point (π : C(X,PUnit)) (a : HC R X ∅ d) (hd : 0 < d)
    (hf : Free π a (m+1)) : Truncated a m := by
  have van (n : ℕ) (hn : ∀ i ≤ m, n ≠ d*i) (x : HC R X ∅ n) : x = 0 := by
    obtain ⟨b,⟨_,e⟩,_⟩ := hf n x
    exact e.trans (Finset.sum_eq_zero fun i _ => other _ _ _ _ (hn i (Nat.le_of_lt_succ i.isLt)) _)
  have high (i : ℕ) (hi : m < i) : pw a i = 0 :=
    van _ (fun j hj => (Nat.mul_lt_mul_of_pos_left (hj.trans_lt hi) hd).ne') _
  exact ⟨fun i hi => basis_one π a hd hf ⟨i,Nat.lt_succ_of_le hi⟩,van,Classes.pw_add a,
    high,high _ m.lt_succ_self⟩

theorem from_product (a : HC R X ∅ d) (hd : 0 < d)
    (hf : Free (ContinuousMap.fst : C(PUnit × X,PUnit)) (pul ContinuousMap.snd d a) (m+1)) :
    Truncated a m := by
  let p : C(PUnit × X,X) := ContinuousMap.snd
  let j : C(X,PUnit × X) := ⟨fun x => (PUnit.unit,x),by fun_prop⟩
  have bij (n : ℕ) : Bijective (pul (R := R) p n) :=
    pull_homeo p j rfl (ContinuousMap.ext fun x => Prod.ext (Subsingleton.elim _ _) rfl) _ (Set.mapsTo_empty _ _) n
  obtain ⟨b,v,_,h,_⟩ := at_point _ _ hd hf
  have high (i : ℕ) (hi : m < i) : pw a i = 0 := by
    apply (bij _).1
    rw [map_zero,pul_pw]
    exact h i hi
  refine ⟨fun i hi => ?_,fun n hn x => ?_,Classes.pw_add a,high,high _ m.lt_succ_self⟩
  · apply (Function.Bijective.of_comp_iff' (bij (d*i)) _).mp
    have comp : pul (R := R) p (d*i) ∘ (fun r : R => r • pw a i) =
        fun r : R => r • pw (pul p d a) i := by
      funext r
      rw [Function.comp_apply,map_smul,pul_pw]
    rw [comp]
    exact b i hi
  · apply (bij n).1
    rw [map_zero]
    exact v n hn _

theorem real_ring (m : ℕ) : Truncated (realA m) m :=
  from_product _ (by decide) (real_product m PUnit)

theorem complex_ring (m : ℕ) : Truncated (complexA m) m :=
  from_product _ (by decide) (complex_product m PUnit)

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.RingPS
