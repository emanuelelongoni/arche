import Arche.Lessons.CharacteristicClasses.ProductPS

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Classes
open Function Finset
open Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Cup hiding one
open Arche.Lessons.CharacteristicClasses.Cohomology
open Arche.Lessons.CharacteristicClasses.Cross Arche.Lessons.CharacteristicClasses.Iterate
open Arche.Lessons.CharacteristicClasses.Power

variable {R : Type} [CommRing R] {X Y P Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace Q] {d k l : ℕ}

open Arche.Lessons.CharacteristicClasses.ProductPS
/-- Coefficients numbered by the class index, not the exponent of the variable. -/
abbrev Coeff (R X : Type) [CommRing R] [TopologicalSpace X] (d : ℕ) := ∀ i : ℕ, HC R X ∅ (d*i)

lemma unit_ab {n : ℕ} (x : HC R X ∅ n) : ab (zero_add n) (one R X) x = x := by
  refine (prod_comm isOpen_empty isOpen_empty (un ∅) (add_zero n) (zero_add n) (un ∅) x (one R X)).trans ?_
  simp only [mul_zero, pow_zero, one_smul]
  exact ab_one x

def monomial (π : C(P,X)) (a : HC R P ∅ d) (k i : ℕ) : HC R X ∅ (d*i) →ₗ[R] HC R P ∅ (d*k) :=
  if h : i ≤ k then ((ab (show d*i + d*(k-i) = d*k by rw [← Nat.left_distrib,Nat.add_sub_of_le h])).flip
    (pw a (k-i))).comp (pul π _) else 0

lemma mono_eq (π : C(P,X)) (a : HC R P ∅ d) {i : ℕ} (h : i ≤ k) (x : HC R X ∅ (d*i)) :
    monomial π a k i x = ab (show d*i + d*(k-i) = d*k by rw [← Nat.left_distrib,Nat.add_sub_of_le h])
      (pul π _ x) (pw a (k-i)) := by
  rw [monomial, dite_eq_left h]; rfl

def relation (π : C(P,X)) (a : HC R P ∅ d) (k : ℕ) (c : Coeff R X d) :=
  ∑ i ∈ range (k+1), monomial π a k i (c i)

def Characteristic (π : C(P,X)) (a : HC R P ∅ d) (k : ℕ) (c : Coeff R X d) : Prop :=
  c 0 = one R X ∧ (∀ i, k < i → c i = 0) ∧ relation π a k c = 0

def shift {i j : ℕ} (h : i = j) (z : HC R X ∅ i) : HC R X ∅ j := h ▸ z

lemma shift_ab {i j n m : ℕ} (h : i = j) (π : C(P,X)) (b : HC R X ∅ i) (x : HC R P ∅ n)
    (e : j+n = m) : ab e (pul π _ (shift h b)) x = ab (by omega) (pul π _ b) x := by
  subst j; rfl

def reverse (k : ℕ) (c : Coeff R X d) (i : Fin k) : HC R X ∅ (d*k-d*i) :=
  shift (Nat.mul_sub d k i) (c (k-i.val))

lemma rel_eq (π : C(P,X)) (a : HC R P ∅ d) (k : ℕ) (c : Coeff R X d) (hc : c 0 = one R X) :
    relation π a k c = (∑ i : Fin k, term π a (d*k) i (reverse k c i)) + pw a k := by
  rw [relation,← sum_range_reflect,sum_range_succ,← Fin.sum_univ_eq_sum_range]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [show k+1-1=k by omega]
    rw [mono_eq _ _ (Nat.sub_le _ _),term_eq _ _ (Nat.mul_le_mul_left _ i.isLt.le),reverse,shift_ab]
    generalize c (k-i.val) = b
    have e := Nat.sub_sub_self i.isLt.le
    exact (show ∀ (j : ℕ) (_ : j = i.val) (h : d*(k-i.val)+d*j=d*k),
      ab h (pul π _ b) (pw a j) = ab (by rw [← Nat.left_distrib,Nat.sub_add_cancel i.isLt.le])
        (pul π _ b) (pw a i.val) from by rintro j rfl h; rfl) _ e _
  · rw [show k+1-1-k=0 by omega]
    rw [mono_eq _ _ (Nat.zero_le _),hc]
    change ab _ (pul π 0 (one R X)) (pw a k) = _
    rw [pul_one]
    exact unit_ab _

lemma shift_symm {i j : ℕ} (h : i = j) (x : HC R X ∅ j) : shift h (shift h.symm x) = x := by
  subst j; rfl

lemma rev_surj {b : ∀ i : Fin k, HC R X ∅ (d*k-d*i)} :
    ∃ c : Coeff R X d, c 0 = one R X ∧ (∀ i, k < i → c i = 0) ∧ reverse k c = b := by
  let c : Coeff R X d := fun j =>
    if hj : j = 0 then shift (show 0 = d*j by simp [hj]) (one R X)
    else if h : j ≤ k then shift (show d*k - d*(k-j) = d*j by rw [← Nat.mul_sub,Nat.sub_sub_self h])
      (b ⟨k-j,by omega⟩) else 0
  refine ⟨c,by unfold c; rw [dite_eq_left rfl]; rfl,fun i hi => ?_,?_⟩
  · simp [c,show i ≠ 0 by omega,not_le.mpr hi]
  funext i
  unfold reverse c
  rw [dite_eq_right (by omega),dite_eq_left (Nat.sub_le _ _)]
  have aux (j : Fin k) (e : j = i) (h : d*k-d*j=d*(k-i.val)) :
      shift (Nat.mul_sub d k i) (shift h (b j)) = b i := by
    subst j; exact shift_symm _ _
  exact aux _ (Fin.ext (Nat.sub_sub_self i.isLt.le)) _

lemma rev_inj {c c' : Coeff R X d} (hc : c 0 = c' 0) (ho : ∀ i, k < i → c i = c' i)
    (h : reverse k c = reverse k c') : c = c' := by
  funext i
  by_cases hi : i = 0
  · exact hi.symm ▸ hc
  by_cases hl : k < i
  · exact ho _ hl
  let j : Fin k := ⟨k-i,by omega⟩
  have hh := congrFun h j
  unfold reverse at hh
  have aux {n m : ℕ} (e : n = m) : Injective (shift (R := R) (X := X) e) := by
    subst m; exact injective_id
  have hh' := aux _ hh
  rwa [show k-j.val = i from Nat.sub_sub_self (not_lt.mp hl)] at hh'

/-- Step 1, the unique coefficients of the monic relation. -/
theorem unique {π : C(P,X)} {a : HC R P ∅ d} (h : Free π a k) : ∃! c, Characteristic π a k c := by
  obtain ⟨b,⟨_,hb⟩,hu⟩ := h (d*k) (-pw a k)
  obtain ⟨c,hc,ho,hr⟩ := rev_surj (b := b)
  refine ⟨c,⟨hc,ho,?_⟩,?_⟩
  · rw [rel_eq _ _ _ _ hc,hr,← hb,neg_add_cancel]
  rintro c' ⟨hc',ho',he⟩
  apply rev_inj (hc'.trans hc.symm) (fun i hi => (ho' i hi).trans (ho i hi).symm)
  rw [hr]
  refine hu _ ⟨fun i hi => (not_lt.mpr (Nat.mul_le_mul_left d i.isLt.le) hi).elim,?_⟩
  rw [rel_eq _ _ _ _ hc'] at he
  exact (eq_neg_of_add_eq_zero_left he).symm

def pullCoeff (f : C(Y,X)) (c : Coeff R X d) : Coeff R Y d := fun i => pul f _ (c i)

lemma pul_comp (f : C(Y,X)) (g : C(P,Y)) {n : ℕ} (x : HC R X ∅ n) :
    pul g n (pul f n x) = pul (f.comp g) n x := pull_comp g f _ _ (Set.mapsTo_empty _ _) n x

lemma pull_relation (π : C(P,X)) (a : HC R P ∅ d) (c : Coeff R X d) (k : ℕ)
    (φ : C(Q,P)) (ρ : C(Q,Y)) (f : C(Y,X)) (h : π.comp φ = f.comp ρ) :
    pul φ _ (relation π a k c) = relation ρ (pul φ _ a) k (pullCoeff f c) := by
  rw [relation,map_sum,relation]
  refine sum_congr rfl fun i hi => ?_
  have e := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mono_eq _ _ e,mono_eq _ _ e,pul_ab,pul_pw,pul_comp,h,← pul_comp]
  rfl

/-- The same square applies to pullback and to a bundle isomorphism over the identity. -/
theorem natural {π : C(P,X)} {a : HC R P ∅ d} {c : Coeff R X d}
    (hc : Characteristic π a k c) (φ : C(Q,P)) (ρ : C(Q,Y)) (f : C(Y,X))
    (h : π.comp φ = f.comp ρ) : Characteristic ρ (pul φ _ a) k (pullCoeff f c) := by
  refine ⟨?_,fun i hi => ?_,?_⟩
  · unfold pullCoeff
    rw [hc.1]
    exact pul_one _
  · unfold pullCoeff
    rw [hc.2.1 i hi,map_zero]
  rw [← pull_relation π a c k φ ρ f h,hc.2.2,map_zero]

lemma vanish {U V : Set P} (hu : IsOpen U) (hv : IsOpen V) (cov : U ∪ V = Set.univ)
    {p q n : ℕ} (h : p + q = n) {x : HC R P ∅ p} {y : HC R P ∅ q}
    (hx : rest R U p x = 0) (hy : rest R V q y = 0) : ab h x y = 0 := by
  obtain ⟨_,_,u,_⟩ := triple (R := R) (Set.empty_subset U)
  obtain ⟨_,_,v,_⟩ := triple (R := R) (Set.empty_subset V)
  obtain ⟨_,_,all,_⟩ := triple (R := R) (Set.empty_subset (Set.univ : Set P))
  obtain ⟨s,hs⟩ := (u p x).mp hx
  obtain ⟨t,ht⟩ := (v q y).mp hy
  have z : pul (val Set.univ) _ (ab h x y) = 0 := (all n _).mpr
    ⟨prod hu hv cov.symm h s t,(abs_prod hu hv cov.symm h s t).trans (by
      change abs' R U p s = x at hs
      change abs' R V q t = y at ht
      rw [hs,ht])⟩
  let g : C(P,(Set.univ : Set P)) := ⟨fun t => ⟨t,Set.mem_univ t⟩, by fun_prop⟩
  have e := congrArg (pul g n) z
  rw [pul_comp,map_zero] at e
  exact (pull_id (Set.mapsTo_empty (ContinuousMap.id P) ∅) n (ab h x y)).symm.trans e

lemma pw_step (a : HC R P ∅ d) (i j : ℕ) : pw a (i+(j+1)) = ab (show d*(i+j)+d=d*(i+(j+1)) by ring) (pw a (i+j)) a := by
  simp only [pw]; rfl

lemma pw_add (a : HC R P ∅ d) (i j : ℕ) :
    ab (Nat.left_distrib d i j).symm (pw a i) (pw a j) = pw a (i+j) := by
  induction j with
  | zero => exact ab_one _
  | succ j ih =>
    rw [pw_step a i j, show pw a (j+1) = ab (Nat.mul_succ d j).symm (pw a j) a from rfl,← ab_assoc (Nat.left_distrib d i j).symm (Nat.mul_succ d (i+j)).symm,ih]

lemma swap {p q m n r : ℕ} (e : p + q = m) (f : m + r = n) (e' : p + r = l) (f' : l + q = n)
    (x : HC R P ∅ p) (y : HC R P ∅ q) (z : HC R P ∅ r) (s : (-1:R)^(r*q) = 1) :
    ab f (ab e x y) z = ab f' (ab e' x z) y := by
  rw [ab_assoc e f (rfl : q+r=q+r) (by omega),ab_assoc e' f' (Nat.add_comm r q) (by omega)]
  have hh := prod_comm isOpen_empty isOpen_empty (un ∅) (Nat.add_comm r q) rfl (un ∅) z y
  rw [s,one_smul] at hh
  exact congrArg (ab _ x) hh

lemma times {p q m n r t : ℕ} (e : p + q = m) (f : r + t = n) (g : m + n = k)
    (e' : p + r = l) (f' : q + t = d) (g' : l + d = k)
    (x : HC R P ∅ p) (y : HC R P ∅ q) (z : HC R P ∅ r) (w : HC R P ∅ t)
    (s : (-1:R)^(r*q) = 1) : ab g (ab e x y) (ab f z w) = ab g' (ab e' x z) (ab f' y w) := by
  rw [← ab_assoc rfl (show m+r+t=k by omega),swap e rfl e' (by omega) x y z s,ab_assoc _ _ f' g']

def pair (c b : Coeff R X d) (n : ℕ) (ij : ℕ × ℕ) : HC R X ∅ (d*n) :=
  if h : ij.1 + ij.2 = n then ab (by rw [← Nat.left_distrib,h]) (c ij.1) (b ij.2) else 0

def convolution (c b : Coeff R X d) : Coeff R X d := fun n =>
  ∑ ij ∈ antidiagonal n, pair c b n ij

lemma mono_mul (π : C(P,X)) (a : HC R P ∅ d) (hd : (-1:R)^d = 1) (c b : Coeff R X d)
    {i j n : ℕ} (hi : i ≤ k) (hj : j ≤ l) (hn : i+j=n) :
    monomial π a (k+l) n (pair c b n (i,j)) = ab (Nat.left_distrib d k l).symm
      (monomial π a k i (c i)) (monomial π a l j (b j)) := by
  subst n
  rw [mono_eq _ _ (Nat.add_le_add hi hj),mono_eq _ _ hi,mono_eq _ _ hj,pair,dite_eq_left rfl,pul_ab]
  have hs : (-1:R)^(d*j*(d*(k-i))) = 1 := by rw [Nat.mul_assoc,pow_mul,hd,one_pow]
  rw [times _ _ _ (Nat.left_distrib d i j).symm (Nat.left_distrib d (k-i) (l-j)).symm
    (by rw [← Nat.left_distrib]; congr 1; omega) _ _ _ _ hs,pw_add]
  exact (show ∀ t : ℕ, t = k-i+(l-j) → ∀ (h : d*(i+j)+d*t=d*(k+l)),
    ab h (ab (Nat.left_distrib d i j).symm (pul π _ (c i)) (pul π _ (b j))) (pw a t) =
    ab (by rw [← Nat.left_distrib]; congr 1; omega) (ab (Nat.left_distrib d i j).symm
      (pul π _ (c i)) (pul π _ (b j))) (pw a (k-i+(l-j))) from by rintro t rfl h; rfl) _ (by omega) _

lemma pair_out {c b : Coeff R X d} (hc : ∀ i, k < i → c i = 0) (hb : ∀ i, l < i → b i = 0)
    (n : ℕ) (ij : ℕ × ℕ) (hout : k < ij.1 ∨ l < ij.2) : pair c b n ij = 0 := by
  unfold pair
  split
  · rcases hout with h|h
    · rw [hc _ h,map_zero]; rfl
    · rw [hb _ h,map_zero]
  · rfl

lemma relation_mul (π : C(P,X)) (a : HC R P ∅ d) (hd : (-1:R)^d = 1)
    {c b : Coeff R X d} (hc : ∀ i, k < i → c i = 0) (hb : ∀ i, l < i → b i = 0) :
    relation π a (k+l) (convolution c b) = ab (Nat.left_distrib d k l).symm
      (relation π a k c) (relation π a l b) := by
  let s := range (k+1) ×ˢ range (l+1)
  let F := fun ij : ℕ × ℕ => ab (Nat.left_distrib d k l).symm
    (monomial π a k ij.1 (c ij.1)) (monomial π a l ij.2 (b ij.2))
  have e : ∑ ij ∈ s, F ij = ab (Nat.left_distrib d k l).symm
      (relation π a k c) (relation π a l b) := by
    simp only [s,F,relation,sum_product,map_sum,LinearMap.sum_apply]
    exact sum_comm
  have hm : ∀ ij ∈ s, ij.1 + ij.2 ∈ range (k+l+1) := by
    simp only [s,mem_product,mem_range]
    omega
  rw [← e,← sum_fiberwise_of_maps_to (g := fun ij => ij.1+ij.2) hm,relation]
  refine sum_congr rfl fun n _ => ?_
  rw [convolution,map_sum]
  let t := s.filter (fun ij => ij.1+ij.2=n)
  have st : t ⊆ antidiagonal n := fun ij h => mem_antidiagonal.mpr (mem_filter.mp h).2
  rw [← sum_subset st (by
    intro ij hi h
    have hh := mem_antidiagonal.mp hi
    simp only [t,s,mem_filter,mem_product,mem_range,hh,and_true] at h
    rw [pair_out hc hb _ _ (by omega),map_zero])]
  refine sum_congr rfl fun ij h => ?_
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  simp only [s,mem_product,mem_range] at h1
  exact mono_mul π a hd c b (Nat.le_of_lt_succ h1.1) (Nat.le_of_lt_succ h1.2) h2

lemma pull_id' (c : Coeff R X d) : pullCoeff (ContinuousMap.id X) c = c :=
  funext fun i => pull_id (Set.mapsTo_empty _ _) _ (c i)

structure Deform {S : Type} [TopologicalSpace S] (π : C(P,X)) (a : HC R P ∅ d)
    (ρ : C(S,X)) (b : HC R S ∅ d) (U : Set P) where
  incl : C(S,P)
  base : π.comp incl = ρ
  line : pul incl d a = b
  retract : C(U,S)
  deform : (val U).Homotopy (incl.comp retract)

lemma vanishesOn {π : C(P,X)} {a : HC R P ∅ d} {ρ : C(Q,X)} {b : HC R Q ∅ d}
    {U : Set P} (D : Deform π a ρ b U) {c : Coeff R X d} (h : Characteristic ρ b k c) :
    rest R U _ (relation π a k c) = 0 := by
  have e := pull_relation π a c k D.incl ρ (ContinuousMap.id X) D.base
  rw [D.line,pull_id',h.2.2] at e
  have he : pul (val U) (d*k) = (pul (D.incl.comp D.retract) (d*k) :
      HC R P ∅ (d*k) →ₗ[R] HC R U ∅ (d*k)) :=
    Arche.Lessons.CharacteristicClasses.Relative.homotopic (R := R) (A := ∅) (B := ∅) D.deform (fun _ _ h => h) (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _) _
  change pul (val U) _ _ = _
  rw [he,← pul_comp,e,map_zero]

/-- Step 2. The maps from the two summands and the two deformations are explicit inputs. -/
theorem whitney {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {π : C(P,X)} {a : HC R P ∅ d} {ρ : C(S,X)} {b : HC R S ∅ d} {σ : C(T,X)} {z : HC R T ∅ d}
    {U V : Set P} (hu : IsOpen U) (hv : IsOpen V) (cov : U ∪ V = Set.univ)
    (D : Deform π a ρ b U) (E : Deform π a σ z V) (hd : (-1:R)^d = 1)
    {c e f : Coeff R X d} (hc : Characteristic ρ b k c) (he : Characteristic σ z l e)
    (hf : Characteristic π a (k+l) f) (fr : Free π a (k+l)) : f = convolution c e := by
  apply (unique fr).unique hf
  refine ⟨?_,?_,?_⟩
  · have zero : antidiagonal (0:ℕ) = {(0,0)} := by ext ⟨i,j⟩; simp
    simp only [convolution,zero,sum_singleton,pair,hc.1,he.1]
    exact ab_one _
  · intro i hi
    exact sum_eq_zero fun ij hij => pair_out hc.2.1 he.2.1 _ _ (by
      have h := mem_antidiagonal.mp hij
      omega)
  rw [relation_mul π a hd hc.2.1 he.2.1]
  exact vanish hu hv cov _ (vanishesOn D hc) (vanishesOn E he)

/-- A nonempty power basis makes pullback injective in every degree. -/
lemma inject {π : C(P,X)} {a : HC R P ∅ d} (fr : Free π a (k+1)) (n : ℕ) :
    Injective (pul (R := R) π n) := by
  let b (x : HC R X ∅ n) (i : Fin (k+1)) : HC R X ∅ (n-d*i) :=
    if hi : i.val = 0 then shift (show n = n-d*i by simp [hi]) x else 0
  have good (x : HC R X ∅ n) : (∀ i : Fin (k+1), n < d*i → b x i = 0) ∧
      pul π _ x = ∑ i : Fin (k+1), term π a n i (b x i) := by
    constructor
    · intro i hi
      have h : i.val ≠ 0 := fun e => by simp [e] at hi
      unfold b; rw [dite_eq_right h]
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · unfold b
      rw [term_eq _ _ (by simp),dite_eq_left (show (0 : Fin (k+1)).val = 0 from rfl),shift_ab]
      exact (ab_one _).symm
    intro i _ hi
    have h : i.val ≠ 0 := fun e => hi (Fin.ext e)
    unfold b; rw [dite_eq_right h,map_zero]
  intro x y h
  have hh := (fr n (pul π n x)).unique (good x) ⟨(good y).1,h.trans (good y).2⟩
  have e := congrFun hh 0
  unfold b at e
  simp only [Fin.val_zero,dite_eq_left rfl] at e
  exact (shift_symm (show n-d*↑(0 : Fin (k+1)) = n by simp) x).symm.trans
    ((congrArg (shift (show n-d*↑(0 : Fin (k+1)) = n by simp)) e).trans (shift_symm _ _))

lemma pw_one (a : HC R P ∅ d) : pw a 1 = shift (Nat.mul_one d).symm a := by
  have e (m : ℕ) (h : d=m) : ab (show 0+d=m by omega) (one R P) a = shift h a := by
    subst m; exact unit_ab _
  exact e _ _

lemma line {π : C(P,X)} {a : HC R P ∅ d} {c : Coeff R X d} (hc : Characteristic π a 1 c)
    (fr : Free π a 1) (x : HC R X ∅ d) (h : a = -pul π _ x) : c 1 = shift (Nat.mul_one d).symm x := by
  have he := hc.2.2
  rw [relation,sum_range_succ,sum_range_one,mono_eq _ _ (Nat.zero_le _),hc.1,mono_eq _ _ (le_refl _)] at he
  change ab (zero_add (d*1)) (pul π 0 (one R X)) (pw a 1) +
    ab (add_zero (d*1)) (pul π (d*1) (c 1)) (one R P) = 0 at he
  rw [pul_one,unit_ab,ab_one,pw_one,h] at he
  have e (m : ℕ) (hh : d=m) : shift hh (-pul π _ x) = -pul π _ (shift hh x) := by subst m; rfl
  rw [e,neg_add_eq_zero] at he
  exact inject fr _ he.symm

lemma trivial {c : Coeff R P d} [Unique P] (hd : 0 < d) (f : C(X,P)) (i : ℕ) (hi : 0 < i) :
    pullCoeff f c i = 0 := by
  have h : ∀ n : ℕ, 0 < n → ∀ x : HC R P ∅ n, x = 0 := by
    rintro (_|n) hn
    · omega
    exact point.2 n
  unfold pullCoeff
  rw [h _ (Nat.mul_pos hd hi) (c i),map_zero]
end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Classes
