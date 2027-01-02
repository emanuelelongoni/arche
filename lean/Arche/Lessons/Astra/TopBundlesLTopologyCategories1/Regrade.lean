import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Classes
import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Splitting

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Regrade
open Function Classes Splitting
open Finset hiding convolution
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.CharacteristicClasses.Power Arche.Lessons.CharacteristicClasses.Relative
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y] {d k : ℕ}

def extend (c : Coeff R X d) : Coeff R X 1 := fun n =>
  if h : d ∣ n then shift ((Nat.mul_div_cancel' h).trans (one_mul n).symm) (c (n/d)) else 0

lemma on_mul (hd : 0 < d) (c : Coeff R X d) (i : ℕ) :
    extend c (d*i) = shift (one_mul (d*i)).symm (c i) := by
  unfold extend
  rw [dite_eq_left (dvd_mul_right d i)]
  generalize_proofs h
  exact (show ∀ j, j = i → ∀ e : d*j = 1*(d*i), shift e (c j) =
    shift (one_mul (d*i)).symm (c i) from by rintro _ rfl _; rfl) _
      (Nat.mul_div_cancel_left _ hd) _

lemma off (c : Coeff R X d) {n : ℕ} (h : ¬d ∣ n) : extend c n = 0 :=
  dite_eq_right h

lemma shift_zero {i j : ℕ} (h : i = j) : shift (R := R) (X := X) h 0 = 0 := by subst j; rfl

lemma shift_pul {i j : ℕ} (h : i = j) (f : C(Y,X)) (x : HC R X ∅ i) :
    shift h (pul f i x) = pul f j (shift h x) := by subst j; rfl

lemma natural (f : C(Y,X)) (c : Coeff R X d) :
    extend (pullCoeff f c) = pullCoeff f (extend c) := by
  funext n
  by_cases h : d ∣ n
  · simp only [pullCoeff,extend,dite_eq_left h,shift_pul]
  · simp only [pullCoeff,off _ h,map_zero]

lemma finite (c : Coeff R X d) (h : ∀ i, k < i → c i = 0) :
    ∀ n, d*k < n → extend c n = 0 := by
  intro n hn
  unfold extend
  split
  next he =>
    have lt : k < n/d := by
      apply lt_of_not_ge
      intro hle
      exact hn.not_ge ((Nat.mul_div_cancel' he) ▸ Nat.mul_le_mul_left d hle)
    rw [h _ lt,shift_zero]
  · rfl

lemma zero (hd : 0 < d) (c : Coeff R X d) (h : c 0 = one R X) :
    extend c 0 = one R X := by
  have e := on_mul hd c 0
  rw [h] at e
  exact e

private lemma product_shift {i j n i' j' n' : ℕ} (hi : i = i') (hj : j = j') (hn : n = n')
    (e : i+j = n) (e' : i'+j' = n') (x : HC R X ∅ i) (y : HC R X ∅ j) :
    shift hn (ab e x y) = ab e' (shift hi x) (shift hj y) := by subst i' j' n'; rfl

private lemma sum_shift {n n' : ℕ} (e : n = n') (s : Finset (ℕ × ℕ))
    (f : ℕ × ℕ → HC R X ∅ n) :
    shift e (∑ i ∈ s, f i) = ∑ i ∈ s, shift e (f i) := by subst n'; rfl

private lemma pair_off (c b : Coeff R X d) (n : ℕ) (ij : ℕ × ℕ)
    (h : ¬(d ∣ ij.1 ∧ d ∣ ij.2)) : pair (extend c) (extend b) n ij = 0 := by
  unfold pair
  split
  · by_cases hx : d ∣ ij.1
    · rw [off b (fun h' => h ⟨hx,h'⟩),map_zero]
    · rw [off c hx,map_zero]; rfl
  · rfl

set_option maxHeartbeats 700000 in
theorem multiply (hd : 0 < d) (c b : Coeff R X d) :
    extend (convolution c b) = convolution (extend c) (extend b) := by
  funext n
  by_cases hn : d ∣ n
  · obtain ⟨k,rfl⟩ := hn
    rw [on_mul hd,convolution,convolution,sum_shift]
    refine sum_of_injOn (fun ij => (d*ij.1,d*ij.2)) ?_ ?_ ?_ ?_
    · intro i _ j _ h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst h))
        (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd h))
    · intro ij h
      exact mem_antidiagonal.mpr ((Nat.left_distrib _ _ _).symm.trans
        (congrArg (d * ·) (mem_antidiagonal.mp h)))
    · rintro ⟨i,j⟩ h hn
      apply pair_off
      rintro ⟨⟨a,ha⟩,⟨t,ht⟩⟩
      change i = d*a at ha
      change j = d*t at ht
      subst i j
      exact hn ⟨(a,t),mem_antidiagonal.mpr (Nat.eq_of_mul_eq_mul_left hd
        ((Nat.left_distrib _ _ _).trans (mem_antidiagonal.mp h))),rfl⟩
    · intro ij h
      have e := mem_antidiagonal.mp h
      have he : d*ij.1+d*ij.2 = d*k := (Nat.left_distrib _ _ _).symm.trans (congrArg (d * ·) e)
      simp only [pair,dite_eq_left e,dite_eq_left he,on_mul hd]
      exact product_shift (one_mul (d*ij.1)).symm (one_mul (d*ij.2)).symm (one_mul (d*k)).symm he
        (by rw [one_mul,one_mul,one_mul,he]) (c ij.1) (b ij.2)
  · rw [off _ hn,convolution]
    symm
    refine sum_eq_zero fun ij h => pair_off _ _ _ _ (fun he => hn ?_)
    rw [← mem_antidiagonal.mp h]
    exact dvd_add he.1 he.2

def unit (R X : Type) [CommRing R] [TopologicalSpace X] (d : ℕ) : Coeff R X d
  | 0 => one R X
  | _+1 => 0

lemma unit_extend (hd : 0 < d) : extend (unit R X d) = unit R X 1 := by
  funext i
  cases i with
  | zero => exact zero hd _ rfl
  | succ i =>
    exact finite (k := 0) (unit R X d) (by rintro (_|j) hj <;> first | omega | rfl) _ (by simp)

structure GradedRule (K R : Type) [RCLike K] [CommRing R] (d : ℕ) where
  apply : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X],
    VBundle.{0,0} K X → Coeff R X d
  iso : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A B : VBundle.{0,0} K X},
    Isom A B → apply A = apply B
  natural : ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y,X)) (A : VBundle.{0,0} K X),
    apply (A.pull f) = pullCoeff f (apply A)
  sum : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A B : VBundle.{0,0} K X),
    apply (A.sum B) = convolution (apply A) (apply B)

def rule {K : Type} [RCLike K] (hd : 0 < d) (r : GradedRule K R d) : Rule K R where
  apply A := extend (r.apply A)
  iso h := congrArg extend (r.iso h)
  natural f A := by rw [r.natural,natural]
  sum A B := by rw [r.sum,multiply hd]

lemma identity (c : Coeff R X 1) : extend c = c := by
  funext i
  have h := on_mul (by decide : 0 < 1) c i
  have e : ∀ j : ℕ, j = i → ∀ h : 1*i = 1*j, extend c j = shift h (c i) → extend c i = c i := by
    rintro _ rfl _ eq
    exact eq
  exact e _ (one_mul i) _ h

lemma injective (hd : 0 < d) : Injective (extend (R := R) (X := X) (d := d)) := by
  intro a b h
  funext i
  have e := congrFun h (d*i)
  rw [on_mul hd,on_mul hd] at e
  exact (shift_symm (one_mul (d*i)) _).symm.trans
    ((congrArg (shift (one_mul (d*i))) e).trans (shift_symm _ _))

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Regrade
