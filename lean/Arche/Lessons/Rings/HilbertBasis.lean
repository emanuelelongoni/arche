import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Arche.Lessons.Rings.IdealChains
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations

open Polynomial TwoSidedIdeal Arche.IdealChains
namespace Arche.HilbertBasis
noncomputable section
variable {R : Type*} [Ring R] (I : TwoSidedIdeal R[X])

/-- Slots of degree k include the zero coefficient even when multiplication drops degree. -/
def slot (k : ℕ) : TwoSidedIdeal R :=
  mk' {a | ∃ p ∈ I, p.natDegree ≤ k ∧ p.coeff k = a}
    ⟨0,I.zero_mem,by simp,by simp⟩
    (by
      rintro _ _ ⟨p,hp,dp,rfl⟩ ⟨q,hq,dq,rfl⟩
      exact ⟨p+q,I.add_mem hp hq,natDegree_add_le _ _ |>.trans (max_le dp dq),coeff_add _ _ _⟩)
    (by
      rintro _ ⟨p,hp,dp,rfl⟩
      exact ⟨-p,I.neg_mem hp,by simpa using dp,by simp⟩)
    (by
      rintro r _ ⟨p,hp,dp,rfl⟩
      exact ⟨C r*p,I.mul_mem_left _ _ hp,(natDegree_C_mul_le _ _).trans dp,coeff_C_mul _⟩)
    (by
      rintro _ r ⟨p,hp,dp,rfl⟩
      exact ⟨p*C r,I.mul_mem_right _ _ hp,(natDegree_mul_C_le _ _).trans dp,coeff_mul_C _ _ _⟩)

theorem memSlot (k : ℕ) (a : R) :
    a ∈ slot I k ↔ ∃ p ∈ I, p.natDegree ≤ k ∧ p.coeff k = a := by
  simp only [slot, mem_mk', Set.mem_ofPred_eq]

theorem fixed (k : ℕ) (a : R) :
    a ∈ slot I k ↔ a = 0 ∨ ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = k ∧ p.leadingCoeff = a := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact .inl ha
    obtain ⟨p,hp,dp,e⟩ := (memSlot I k a).mp h
    have d := dp.antisymm (le_natDegree_of_ne_zero (show p.coeff k ≠ 0 by rwa [e]))
    exact .inr ⟨p,hp,by rintro rfl; simp at e; exact ha e.symm,d,by rwa [leadingCoeff,d]⟩
  · rintro (rfl | ⟨p,hp,_,rfl,rfl⟩)
    · exact (slot I k).zero_mem
    exact (memSlot I _ _).mpr ⟨p,hp,le_rfl,rfl⟩

theorem shift : Monotone (slot I) := by
  intro k n h a ha
  rcases (fixed I k a).mp ha with rfl | ⟨p,hp,hz,dp,rfl⟩
  · exact (slot I n).zero_mem
  have : Nontrivial R := ⟨p.leadingCoeff,0,fun h => hz (leadingCoeff_eq_zero.mp h)⟩
  have e : (p * X ^ (n-k)).leadingCoeff = p.leadingCoeff := leadingCoeff_mul_X_pow
  exact (fixed I n _).mpr (.inr ⟨p*X^(n-k),I.mul_mem_right _ _ hp,
    fun z => hz (leadingCoeff_eq_zero.mp (e.symm.trans (by rw [z,leadingCoeff_zero]))),
    by rw [natDegree_mul_X_pow _ hz,dp,Nat.add_sub_of_le h],e⟩)

def allLeads : TwoSidedIdeal R :=
  mk' {a | ∃ k, a ∈ slot I k}
    ⟨0,(slot I 0).zero_mem⟩
    (by
      rintro a b ⟨k,hk⟩ ⟨n,hn⟩
      exact ⟨max k n,(slot I _).add_mem (shift I (le_max_left _ _) hk)
        (shift I (le_max_right _ _) hn)⟩)
    (by rintro a ⟨k,hk⟩; exact ⟨k,(slot I k).neg_mem hk⟩)
    (by rintro r a ⟨k,hk⟩; exact ⟨k,(slot I k).mul_mem_left _ _ hk⟩)
    (by rintro a r ⟨k,hk⟩; exact ⟨k,(slot I k).mul_mem_right _ _ hk⟩)

theorem memAll (a : R) : a ∈ allLeads I ↔ ∃ k, a ∈ slot I k := by
  simp only [allLeads, mem_mk', Set.mem_ofPred_eq]

theorem leading (a : R) : a ∈ allLeads I ↔
    a = 0 ∨ ∃ p ∈ I, p ≠ 0 ∧ p.leadingCoeff = a := by
  rw [memAll]
  constructor
  · rintro ⟨k,hk⟩
    rcases (fixed I k a).mp hk with h | ⟨p,hp,hz,_,e⟩
    · exact .inl h
    exact .inr ⟨p,hp,hz,e⟩
  · rintro (rfl | ⟨p,hp,hz,rfl⟩)
    · exact ⟨0,(slot I 0).zero_mem⟩
    exact ⟨p.natDegree,(fixed I _ _).mpr (.inr ⟨p,hp,hz,rfl,rfl⟩)⟩

theorem cutoff (h : ACC R) : ∃ d, allLeads I ≤ slot I d := by
  obtain ⟨s,hs⟩ := finish h (allLeads I)
  obtain ⟨d,hd⟩ := commonStage (shift I) s (by
    intro x hx
    apply (gathered _ _).mpr
    apply (memAll I x).mp
    rw [← hs]
    exact subset_span hx)
  exact ⟨d,hs ▸ (span_le.mpr hd)⟩

theorem lifts (h : ACC R) (k : ℕ) :
    ∃ t : Finset R[X], (t : Set R[X]) ⊆ I ∧
      ∀ J : TwoSidedIdeal R[X], (t : Set R[X]) ⊆ J → slot I k ≤ slot J k := by
  classical
  obtain ⟨s,hs⟩ := finish h (slot I k)
  have pick : ∀ a : s, ∃ p ∈ I, p.natDegree ≤ k ∧ p.coeff k = a.val := by
    intro a
    apply (memSlot I _ _).mp
    rw [← hs]
    exact subset_span a.property
  choose p hp dp ep using pick
  refine ⟨Finset.univ.image p, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact hp a
  · intro J hJ
    rw [← hs,span_le]
    intro a ha
    let i : s := ⟨a,ha⟩
    exact (memSlot J _ _).mpr ⟨p i,hJ (Finset.mem_image_of_mem p (Finset.mem_univ _)),dp i,ep i⟩

theorem cancel (J : TwoSidedIdeal R[X]) (incl : J ≤ I)
    (matchTop : ∀ k, slot I k ≤ slot J k) : I ≤ J := by
  intro p hp
  generalize he : p.natDegree = k
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    by_cases hz : p = 0
    · rw [hz]; exact J.zero_mem
    have ha := matchTop k ((fixed I k p.leadingCoeff).mpr (.inr ⟨p,hp,hz,he,rfl⟩))
    rcases (fixed J _ _).mp ha with e | ⟨q,hq,qz,dq,eq⟩
    · exact (hz (leadingCoeff_eq_zero.mp e)).elim
    have lt := degree_sub_lt_left
      (show p.degree = q.degree by rw [degree_eq_natDegree hz,degree_eq_natDegree qz,he,dq]) hz eq.symm
    have diff : p-q ∈ J := by
      by_cases z : p-q = 0
      · rw [z]; exact J.zero_mem
      rw [degree_eq_natDegree z, degree_eq_natDegree hz, he] at lt
      exact ih _ (WithBot.coe_lt_coe.mp lt) (I.sub_mem hp (incl hq)) rfl
    simpa using J.add_mem diff hq

open scoped Classical in
theorem generators (h : ACC R) :
    ∃ d : ℕ, ∃ t : ℕ → Finset R[X], span (↑((Finset.range (d+1)).biUnion t) : Set R[X]) = I := by
  classical
  obtain ⟨d,hd⟩ := cutoff I h
  choose t ht captures using lifts I h
  let U := (Finset.range (d+1)).biUnion t
  let J := span (U : Set R[X])
  have incl : J ≤ I := by
    apply span_le.mpr
    intro x hx
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hx
    exact ht k hk
  have low : ∀ k ≤ d, slot I k ≤ slot J k := by
    intro k hk
    apply captures k
    intro x hx
    exact subset_span (Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),hx⟩)
  refine ⟨d,t,le_antisymm incl (cancel I J incl ?_)⟩
  intro k
  rcases le_total k d with hkd | hdk
  · exact low k hkd
  · intro x hx
    exact shift J hdk (low d le_rfl (hd ((memAll I x).mpr ⟨k,hx⟩)))

theorem hilbert (h : ACC R) : ACC R[X] := by
  apply reverseChain
  intro J
  obtain ⟨d,t,e⟩ := generators J h
  exact ⟨_,e⟩

universe u
def iterate (A : Type u) [Ring A] : ℕ → Σ T : Type u, Ring T
  | 0 => ⟨A,inferInstance⟩
  | n+1 =>
    let B := iterate A n
    let _ := B.2
    ⟨B.1[X], inferInstance⟩

theorem finiteVariables (h : ACC R) (n : ℕ) :
    @ACC (iterate R n).1 (iterate R n).2 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let _ := (iterate R n).2
    exact hilbert ih

theorem fieldACC (K : Type*) [Field K] : ACC K := by
  intro c hc
  by_cases h : ∃ n, ∃ a : K, a ∈ c n ∧ a ≠ 0
  · obtain ⟨n,a,ha,ne⟩ := h
    refine ⟨n,fun m hm => le_antisymm ?_ (hc hm)⟩
    intro x _
    have one : (1:K) ∈ c n := by simpa [ne] using (c n).mul_mem_left a⁻¹ a ha
    simpa using (c n).mul_mem_left x 1 one
  · push Not at h
    refine ⟨0,fun m hm => le_antisymm ?_ (hc hm)⟩
    intro a ha
    rw [h m a ha]
    exact (c 0).zero_mem

theorem comparison (R : Type*) [Ring R] (K : Type*) [Field K] :
    (ACC R → ∀ n : ℕ, @ACC (iterate R n).1 (iterate R n).2) ∧
    ACC K ∧ ¬ ACC (MvPolynomial ℕ K) :=
  ⟨finiteVariables, fieldACC K, (chainFailures K).1⟩

theorem pieces (A B D : TwoSidedIdeal R) (h : A ≤ B)
    (cut : A ⊓ D = B ⊓ D) (sum : A ⊔ D = B ⊔ D) : A = B := by
  apply le_antisymm h
  intro b hb
  obtain ⟨a,ha,i,hi,rfl⟩ := mem_sup.mp (show b ∈ A ⊔ D by rw [sum]; exact mem_sup_left hb)
  have ib : i ∈ B := by simpa using B.sub_mem hb (h ha)
  have ia : i ∈ A ⊓ D := by rw [cut]; exact ⟨ib,hi⟩
  exact A.add_mem ha ia.1
end
end Arche.HilbertBasis

namespace Arche.HilbertBasis
open Ideal.Quotient
noncomputable section
variable {R : Type*} [Ring R] (D : TwoSidedIdeal R)

def image (A : TwoSidedIdeal R) : TwoSidedIdeal (R ⧸ D.asIdeal) :=
  (A.asIdeal.map (mk D.asIdeal)).toTwoSided

theorem upper (A : TwoSidedIdeal R) :
    (image D A).comap (mk D.asIdeal) = A ⊔ D := by
  apply SetLike.ext
  intro x
  rw [mem_comap,image,Ideal.mem_toTwoSided,Ideal.mem_map_iff_of_surjective _ mk_surjective,mem_sup]
  constructor
  · rintro ⟨a,ha,e⟩
    exact ⟨a,ha,x-a,Ideal.Quotient.eq.mp e.symm,by abel⟩
  · rintro ⟨a,ha,i,hi,rfl⟩
    exact ⟨a,ha,by rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (show i ∈ D.asIdeal from hi),add_zero]⟩

def stable (T : Type*) [PartialOrder T] (up : Bool) :=
  ∀ c : ℕ → T, (if up then Monotone c else Antitone c) → ∃ n, ∀ m ≥ n, c m = c n

theorem transfer (up : Bool) : stable (TwoSidedIdeal R) up ↔
    stable (Set.Iic D) up ∧ stable (TwoSidedIdeal (R ⧸ D.asIdeal)) up := by
  constructor
  · intro h
    constructor
    · intro c hc
      obtain ⟨n,hn⟩ := h (fun i => (c i).val) (by cases up <;> exact hc)
      exact ⟨n,fun m hm => Subtype.ext (hn m hm)⟩
    · intro c hc
      obtain ⟨n,hn⟩ := h (fun i => (c i).comap (mk D.asIdeal)) (by
        cases up
        · exact fun _ _ he => (comap (mk D.asIdeal)).monotone ((show Antitone c from hc) he)
        · exact fun _ _ he => (comap (mk D.asIdeal)).monotone ((show Monotone c from hc) he))
      refine ⟨n,fun m hm => SetLike.ext fun z => ?_⟩
      obtain ⟨x,rfl⟩ := mk_surjective z
      rw [← mem_comap, hn m hm, mem_comap]
  · rintro ⟨low,high⟩ c hc
    let L : ℕ → Set.Iic D := fun i => ⟨c i ⊓ D,show c i ⊓ D ≤ D from inf_le_right⟩
    have mono : Monotone (image D) := by
      intro A B h x hx
      rw [image,Ideal.mem_toTwoSided] at hx ⊢
      exact Ideal.map_mono (show A.asIdeal ≤ B.asIdeal from fun _ ha => h ha) hx
    obtain ⟨n,hn⟩ := low L (by
      cases up
      · exact fun _ _ he => inf_le_inf ((show Antitone c from hc) he) le_rfl
      · exact fun _ _ he => inf_le_inf ((show Monotone c from hc) he) le_rfl)
    obtain ⟨k,hk⟩ := high (fun i => image D (c i)) (by
      cases up
      · exact fun _ _ he => mono ((show Antitone c from hc) he)
      · exact fun _ _ he => mono ((show Monotone c from hc) he))
    let N := max n k
    refine ⟨N,fun m hm => ?_⟩
    have l : n ≤ N := le_max_left _ _
    have r : k ≤ N := le_max_right _ _
    have cut : c m ⊓ D = c N ⊓ D :=
      congrArg Subtype.val ((hn m (l.trans hm)).trans (hn N l).symm)
    have sum : c m ⊔ D = c N ⊔ D := by
      rw [← upper,← upper,hk m (r.trans hm), hk N r]
    cases up
    · exact pieces _ _ D ((show Antitone c from hc) hm) cut sum
    · exact (pieces _ _ D ((show Monotone c from hc) hm) cut.symm sum.symm).symm

theorem ascending : ACC R ↔ stable (Set.Iic D) true ∧ ACC (R ⧸ D.asIdeal) := transfer D true
end
end Arche.HilbertBasis

namespace Arche.HilbertBasis
variable {R : Type*} [Ring R]
def Stops {A : Type*} (c : ℕ → A) := ∃ n, ∀ m ≥ n, c m = c n

theorem twoTests (D : TwoSidedIdeal R) (c : ℕ → TwoSidedIdeal R)
    (nested : ∀ i j, c i ≤ c j ∨ c j ≤ c i) :
    Stops c ↔ Stops (fun i => c i ⊓ D) ∧ Stops (fun i => c i ⊔ D) := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨⟨n,fun m hm => congrArg (· ⊓ D) (h m hm)⟩,
      ⟨n,fun m hm => congrArg (· ⊔ D) (h m hm)⟩⟩
  · rintro ⟨⟨n,hn⟩,⟨k,hk⟩⟩
    let N := max n k
    refine ⟨N,fun m hm => ?_⟩
    have l : n ≤ N := le_max_left _ _
    have r : k ≤ N := le_max_right _ _
    have a := (hn m (l.trans hm)).trans (hn N l).symm
    have b := (hk m (r.trans hm)).trans (hk N r).symm
    rcases nested m N with e | e
    · exact pieces _ _ D e a b
    exact (pieces _ _ D e a.symm b.symm).symm

theorem drops :
    (3 * (2 * X + 1) : (ZMod 6)[X]) = 3 ∧ (3:ZMod 6) * 2 = 0 ∧ (3:ZMod 6) ≠ 0 := by
  have h : (3:ZMod 6) * 2 = 0 := by decide
  refine ⟨?_,h,by decide⟩
  have hz : (3 : (ZMod 6)[X])*2 = 0 := by
    simpa only [map_mul,map_ofNat,map_zero] using congrArg (C : ZMod 6 →+* (ZMod 6)[X]) h
  rw [mul_add,←mul_assoc,hz,zero_mul,zero_add,mul_one]

theorem coefficients (I : TwoSidedIdeal R[X]) :
    (∀ a, a ∈ allLeads I ↔ a = 0 ∨ ∃ p ∈ I, p ≠ 0 ∧ p.leadingCoeff = a) ∧
    (∀ k a, a ∈ slot I k ↔ a = 0 ∨ ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = k ∧ p.leadingCoeff = a) ∧
    (∀ k, slot I k ≤ slot I (k+1)) ∧ (∀ a, a ∈ allLeads I ↔ ∃ k, a ∈ slot I k) ∧
    ((3 * (2 * X + 1) : (ZMod 6)[X]) = 3 ∧ (3:ZMod 6) * 2 = 0 ∧ (3:ZMod 6) ≠ 0) :=
  ⟨leading I, fixed I, fun k => shift I (Nat.le_succ k), memAll I, drops⟩

theorem explicitBasis (h : ACC R) :
    ACC R[X] ∧ ∀ I : TwoSidedIdeal R[X], Generated I :=
  ⟨hilbert h,fun I => by obtain ⟨_,_,e⟩ := generators I h; exact ⟨_,e⟩⟩

noncomputable section

def low (p : ℤ[X]) : Prop := 2 ∣ p.coeff 0 ∧ 2 ∣ p.coeff 1

theorem lowMul (p q : ℤ[X]) (h : low q) : low (p*q) := by
  constructor
  · rw [coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
    exact dvd_mul_of_dvd_right h.1 _
  · rw [mul_coeff_one]
    exact dvd_add (dvd_mul_of_dvd_right h.2 _) (dvd_mul_of_dvd_right h.1 _)

def evenLow : TwoSidedIdeal ℤ[X] :=
  mk' {p | low p} (by simp [low])
    (by
      intro p q hp hq
      simp only [Set.mem_ofPred,low,coeff_add] at *
      exact ⟨dvd_add hp.1 hq.1,dvd_add hp.2 hq.2⟩)
    (by intro p hp;simpa [low] using hp)
    (by intro p q h;exact lowMul p q h)
    (by intro p q h; rw [mul_comm];exact lowMul q p h)

theorem memEvenLow (p : ℤ[X]) : p ∈ evenLow ↔ low p := by
  erw [evenLow,TwoSidedIdeal.mem_mk'];rfl

abbrev FourPair := ZMod 4 × ZMod 4
def evenPair (x : FourPair) := (x.1 = 0 ∨ x.1 = 2) ∧ (x.2 = 0 ∨ x.2 = 2)
def diagonal (x : FourPair) := x = 0 ∨ x = (2,2)

theorem internal :
    evenPair 0 ∧ (∀ x y, evenPair x → evenPair y → evenPair (x-y)) ∧
    (∀ x y, evenPair x → evenPair (x*y) ∧ evenPair (y*x)) ∧
    (∀ x y, evenPair x → evenPair y → x*y = 0) ∧
    diagonal 0 ∧ (∀ x, diagonal x → evenPair x) ∧
    (∀ x y, diagonal x → diagonal y → diagonal (x-y)) ∧
    diagonal (2,2) ∧ ((1,0) * (2,2) : FourPair) = (2,0) ∧ ¬ diagonal (2,0) := by
  unfold evenPair diagonal
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

theorem worked :
    (∀ p, p ∈ evenLow ↔ 2 ∣ p.coeff 0 ∧ 2 ∣ p.coeff 1) ∧
    slot evenLow 0 = span ({2} : Set ℤ) ∧ slot evenLow 1 = span ({2} : Set ℤ) ∧
    slot evenLow 2 = span ({1} : Set ℤ) ∧ allLeads evenLow = slot evenLow 2 ∧
    evenLow = span ({2,2*X,X^2} : Set ℤ[X]) ∧ evenLow = span ({2,X^2} : Set ℤ[X]) ∧
    (3*X^3 + 4*X + 6 : ℤ[X]) ∈ evenLow ∧
    (3*X^3 + 4*X + 6 : ℤ[X]) - 3*X*X^2 = 4*X+6 ∧
    (4*X+6 : ℤ[X]) - 2*X*2 = 6 ∧ (6 : ℤ[X]) - 3*2 = 0 := by
  let H := span ({2,2*X,X^2} : Set ℤ[X])
  let J := span ({2,X^2} : Set ℤ[X])
  have incl : J ≤ evenLow := by
    apply span_le.mpr
    rintro p (rfl|hp)
    · rw [SetLike.mem_coe,memEvenLow]; simp [low]
    rw [Set.mem_singleton_iff] at hp
    rw [hp,SetLike.mem_coe,memEvenLow]; norm_num [low,coeff_X_pow]
  have sub : J ≤ H := span_le.mpr (by
    intro p hp
    apply subset_span
    simp at hp ⊢
    tauto)
  have gen : (2:ℤ[X]) ∈ J := subset_span (by simp)
  have sm : H ≤ J := by
    apply span_le.mpr
    intro p hp
    simp at hp
    rcases hp with rfl|rfl|rfl
    · exact gen
    · exact J.mul_mem_right _ _ gen
    exact subset_span (by simp)
  have bounded : slot evenLow 1 ≤ span ({2} : Set ℤ) := by
    intro a ha
    obtain ⟨p,hp,_,rfl⟩ := (memSlot _ _ _).mp ha
    exact (multiples _ _).mpr ((memEvenLow _).mp hp).2
  have two : span ({2} : Set ℤ) ≤ slot H 0 := by
    apply span_le.mpr
    rw [Set.singleton_subset_iff,SetLike.mem_coe,memSlot]
    refine ⟨2,sub gen,?_,?_⟩ <;> simp
  have one : span ({1} : Set ℤ) ≤ slot H 2 := by
    apply span_le.mpr
    rw [Set.singleton_subset_iff,SetLike.mem_coe,memSlot]
    exact ⟨X^2,subset_span (by simp),by simp,by simp⟩
  have full : allLeads evenLow ≤ span ({1} : Set ℤ) :=
    fun a _ => (multiples _ _).mpr (one_dvd a)
  have he : H ≤ evenLow := sm.trans incl
  have eq : evenLow = H := by
    refine le_antisymm (cancel evenLow H he ?_) he
    intro k
    rcases le_or_gt k 1 with h|h
    · exact (shift evenLow h).trans (bounded.trans (two.trans (shift H (Nat.zero_le k))))
    exact fun a ha => shift H h (one (full ((memAll _ _).mpr ⟨k,ha⟩)))
  have a0 := (shift evenLow (show 0 ≤ 1 by decide)).trans bounded
  rw [← eq] at two one
  have all2 : allLeads evenLow ≤ slot evenLow 2 := full.trans one
  have at2 : slot evenLow 2 ≤ allLeads evenLow := fun a ha => (memAll _ _).mpr ⟨2,ha⟩
  have sample : (3*X^3 + 4*X + 6 : ℤ[X]) ∈ evenLow := by
    have top := J.mul_mem_left (3*X) (X^2) (subset_span (by simp))
    have mid := J.mul_mem_left 2 (2*X) (J.mul_mem_right _ _ gen)
    have bot := J.mul_mem_left 3 2 gen
    rw [show (3*X^3+4*X+6 : ℤ[X]) = 3*X*X^2 + 2*(2*X) + 3*2 by ring]
    exact incl (J.add_mem (J.add_mem top mid) bot)
  refine ⟨memEvenLow,a0.antisymm two,bounded.antisymm (two.trans (shift evenLow (by decide))),
    (at2.trans full).antisymm one,all2.antisymm at2,eq,eq.trans (sm.antisymm sub),sample,?_,?_,?_⟩ <;> ring
end
end Arche.HilbertBasis
