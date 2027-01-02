import Mathlib
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Trace
import Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2
namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven
open Subgroup Matrix
open scoped MatrixGroups
variable {G : Type*} [Group G] [Finite G]

noncomputable def size (x : G) := (conjugatesOf x).ncard

omit [Finite G] in
lemma distinct {a b : G} (h : size a ≠ size b) : ¬ IsConj a b :=
  fun e => h (congrArg Set.ncard (isConj_iff_conjugatesOf_eq.mp e))

lemma simple {n : ℕ} (v : Fin n → G) (m : Fin n → ℕ)
    (length : ∀ i, size (v i) = m i)
    (sep : ∀ i j, i ≠ j → ¬IsConj (v i) (v j))
    (card : (∑ i, m i) = Nat.card G) (big : 1 < Nat.card G)
    (test : ∀ s : Finset (Fin n), (∑ i ∈ s, m i) ∣ (∑ i, m i) →
       (∑ i ∈ s, m i) = 1 ∨ (∑ i ∈ s, m i) = ∑ i, m i ∨
       (∀ i ∈ s, m i ≠ 1)) (one : ∃ i, v i = 1 ∧ m i = 1) : IsSimpleGroup G := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp big
  let c (i) := (conjugatesOf (v i)).toFinset
  have mem (i) (x : G) : x ∈ c i ↔ IsConj (v i) x := by unfold c; rw [Set.mem_toFinset];rfl
  have count (s : Finset (Fin n)) : (s.biUnion c).card = ∑ i ∈ s, m i := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro i _
      simpa [c,size,Set.ncard_eq_toFinset_card'] using length i
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun x hi hj => sep i j ne (((mem i x).mp hi).trans ((mem j x).mp hj).symm)
  have all : Finset.univ.biUnion c = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [count,card,Nat.card_eq_fintype_card])
  refine { eq_bot_or_eq_top_of_normal := fun H hn => ?_ }
  let s := Finset.univ.filter fun i => v i ∈ H
  have eq : s.biUnion c = Finset.univ.filter fun x => x ∈ H := by
    ext x
    have cls (i) (e : IsConj (v i) x) : v i ∈ H ↔ x ∈ H := by
      obtain ⟨y,rfl⟩ := isConj_iff.mp e
      exact ⟨fun h => hn.conj_mem _ h _, fun h => by simpa [mul_assoc] using hn.conj_mem _ h y⁻¹⟩
    simp only [s,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and,mem]
    constructor
    · rintro ⟨i,hi,e⟩; exact (cls i e).mp hi
    · intro hx
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (show x ∈ Finset.univ.biUnion c by simp [all])
      exact ⟨i,(cls i ((mem i x).mp hi)).mpr hx,(mem i x).mp hi⟩
  have sum : Nat.card H = ∑ i ∈ s, m i := by rw [← count,eq,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have d := card_subgroup_dvd_card H
  rw [sum, ← card] at d
  rcases test s d with h|h|h
  · exact Or.inl (Subgroup.eq_bot_of_card_eq H (sum.trans h))
  · exact Or.inr (Subgroup.eq_top_of_card_eq H ((sum.trans h).trans card))
  obtain ⟨i,hi,mi⟩ := one
  exact (h i (by simp [s,hi]) mi).elim

variable {p : ℕ} [Fact p.Prime]
abbrev SL (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)
abbrev P (p : ℕ) := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)
def proj (p : ℕ) : SL p →* P p := QuotientGroup.mk' (center _)
lemma onto (p : ℕ) : Function.Surjective (proj p) := QuotientGroup.mk'_surjective _
lemma scalar {A : SL p} : A ∈ center (SL p) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    obtain ⟨r,hr,e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
    rw [Fintype.card_fin, sq_eq_one_iff] at hr
    rcases hr with rfl|rfl
    · left; ext i j; rw [← e]; simp
    · right; ext i j; rw [← e]; fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl|rfl)
    · exact one_mem _
    · exact Subgroup.mem_center_iff.mpr fun B => by simp

lemma peq (A B : SL p) : proj p A = proj p B ↔ A = B ∨ A = -B := by
  change (↑A : P p) = ↑B ↔ _
  rw [QuotientGroup.eq, scalar, inv_mul_eq_one, inv_mul_eq_iff_eq_mul]
  simp only [mul_neg, mul_one]
  exact or_congr Iff.rfl ⟨fun e => by rw [e,neg_neg], fun e => by rw [e,neg_neg]⟩

lemma groupOrder (ne : (1 : SL p) ≠ -1) : Nat.card (P p)*2 = Nat.card (SL p) := by
  have c : Nat.card (center (SL p)) = 2 := by
    rw [Nat.subtype_card ({1,-1} : Finset (SL p)) (fun A => by rw [scalar];simp),Finset.card_pair ne]
  rw [← c]; exact (center (SL p)).index_mul_card

abbrev Q (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p
def ent (A : SL p) : Q p := (A 0 0,A 0 1,A 1 0,A 1 1)
def det (x : Q p) := x.1*x.2.2.2 - x.2.1*x.2.2.1
def mul (x y : Q p) : Q p := (x.1*y.1+x.2.1*y.2.2.1,x.1*y.2.1+x.2.1*y.2.2.2,
  x.2.2.1*y.1+x.2.2.2*y.2.2.1,x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
lemma prod (A B : SL p) : ent (A*B) = mul (ent A) (ent B) := by
  simp [ent,mul,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
omit [Fact p.Prime] in
lemma inj : Function.Injective (ent (p:=p)) := by
  intro A B h
  simp only [ent,Prod.mk.injEq] at h
  ext i j; fin_cases i <;> fin_cases j <;> simp [h]
lemma det1 (A : SL p) : det (ent A) = 1 := by
  have h := A.det_coe
  rw [det_fin_two] at h
  exact h
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
abbrev F := ZMod 7
abbrev S := SL 7
abbrev L := P 7

def W : S := ⟨!![0,-1;1,0], by rw [det_fin_two]; decide⟩
def D : S := ⟨!![0,1;-1,1], by rw [det_fin_two]; decide⟩
def U : S := ⟨!![0,1;-1,3], by rw [det_fin_two]; decide⟩
def T (b : F) : S := ⟨!![1,b;0,1],by simp [det_fin_two]⟩
def R : Fin 6 → S := ![1,W,D,U,T 1,T (-1)]
def v (i : Fin 6) := proj 7 (R i)
def m : Fin 6 → ℕ := ![1,21,56,42,24,24]
def len : Fin 6 → ℕ := ![1,42,56,42,24,24]
def o : Fin 6 → ℕ := ![1,2,3,4,7,7]
def t : Fin 6 → F := ![2,0,1,3,2,2]
lemma tr (i) : (R i).val.trace = t i := by revert i; decide +kernel
lemma sl : Nat.card S = 336 := by rw [Matrix.card_SL_field];simp [Fin.prod_univ_two]
lemma psl : Nat.card L = 168 := by
  have h := groupOrder (p := 7) (by decide)
  rw [sl] at h
  change Nat.card (P 7) = _
  omega

def pairs (s : F) := Finset.univ.filter fun p : F × F =>
  p.1^2 + s*p.1*p.2 + p.2^2 = 1

def lin (x : Q 7) (p : F × F) : Q 7 :=
  (p.1+p.2*x.1,p.2*x.2.1,p.2*x.2.2.1,p.1+p.2*x.2.2.2)
def coeff (x y : Q 7) : F × F :=
  let b := y.2.1/x.2.1
  (y.1-b*x.1,b)

lemma central (i : Fin 6) (hi : i ≠ 0) :
    Nat.card (centralizer {R i}) = (pairs (t i)).card := by
  let x := ent (R i)
  have fwd : ∀ y : Q 7, det y = 1 → mul y x = mul x y →
      coeff x y ∈ pairs (t i) ∧ lin x (coeff x y) = y := by
    unfold x
    fin_cases i
    · exact (hi rfl).elim
    all_goals simp only [← and_imp]; decide +kernel
  have back : ∀ p ∈ pairs (t i), det (lin x p) = 1 ∧ mul (lin x p) x = mul x (lin x p) ∧
      coeff x (lin x p) = p := by
    unfold x
    fin_cases i
    · exact (hi rfl).elim
    all_goals decide +kernel
  let H := centralizer {R i}
  have mem (y : S) : y ∈ H ↔ mul (ent y) x = mul x (ent y) := by
    rw [mem_centralizer_singleton_iff, Commute, SemiconjBy, ← inj.eq_iff (a := y * R i)
      (b := R i * y), prod, prod]
  have aux (y : H) := fwd _ (det1 y.val) ((mem _).mp y.property)
  let f : H → pairs (t i) := fun y => ⟨coeff x (ent y.val),(aux y).1⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      apply Subtype.ext
      apply inj
      exact (aux a).2.symm.trans ((congrArg (lin x) (congrArg Subtype.val e)).trans (aux b).2)
    rintro ⟨p,hp⟩
    obtain ⟨d,c,e⟩ := back p hp
    let y := lin x p
    let B : S := ⟨!![y.1,y.2.1;y.2.2.1,y.2.2.2], by rw [det_fin_two]; exact d⟩
    exact ⟨⟨B,(mem _).mpr c⟩,Subtype.ext e⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card,Fintype.card_coe]

def quad (s : F) := Finset.univ.filter fun p : F × F => p.1^2 - (s^2-4)*p.2^2 = 4
lemma completeSquare (s : F) : (pairs s).card = (quad s).card := by
  apply Finset.card_bij' (fun p _ => (2*p.1+s*p.2,p.2)) (fun p _ => ((p.1-s*p.2)/2,p.2))
  all_goals revert s; decide +kernel

lemma sizes (i : Fin 6) : size (R i) = len i := by
  by_cases hi : i = 0
  · subst i
    have e : conjugatesOf (1 : S) = {1} := by ext; simp [conjugatesOf]
    change (conjugatesOf (1 : S)).ncard = 1
    rw [e,Set.ncard_singleton]
  have h := (centralizer {R i}).index_mul_card
  rw [index_centralizer_eq_ncard,central i hi,completeSquare,sl] at h
  have c : ∀ j : Fin 6, j ≠ 0 → (quad (t j)).card * len j = 336 := by decide +kernel
  exact mul_left_cancel₀ (show (quad (t i)).card ≠ 0 from fun he => by
    rw [he,mul_zero] at h; contradiction) ((mul_comm _ _).trans (h.trans (c i hi).symm))

lemma conjtrace {x y : S} (e : IsConj x y) : x.val.trace = y.val.trace := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp e
  exact (Matrix.trace_units_conj (SpecialLinearGroup.toGL g) x.val).symm

lemma negClass (x : S) : conjugatesOf (-x) = (fun y => -y) '' conjugatesOf x := by
  ext y
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := isConj_iff.mp (show IsConj (-x) y from h)
    exact ⟨g*x*g⁻¹,isConj_iff.mpr ⟨g,rfl⟩,by simp⟩
  · rintro ⟨z,h,rfl⟩
    obtain ⟨g,rfl⟩ := isConj_iff.mp (show IsConj x z from h)
    exact isConj_iff.mpr ⟨g,by simp⟩

lemma liftClass (x : S) : proj 7 ⁻¹' conjugatesOf (proj 7 x) =
    conjugatesOf x ∪ conjugatesOf (-x) := by
  ext y
  change IsConj (proj 7 x) (proj 7 y) ↔ IsConj x y ∨ IsConj (-x) y
  simp only [isConj_iff]
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨z,rfl⟩ := onto 7 g
    rw [← map_inv,← map_mul,← map_mul,peq] at h
    rcases h with h|h
    · exact .inl ⟨z,h⟩
    · exact .inr ⟨z,by simp [h]⟩
  · rintro (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ⟨proj 7 z,by simp⟩
    · exact ⟨proj 7 z,by rw [map_mul,map_mul,map_inv,(peq (-x) x).mpr (.inr rfl)]⟩

lemma liftCard (u : Set L) : (proj 7 ⁻¹' u).ncard = u.ncard * 2 := by
  classical
  let s := (proj 7 ⁻¹' u).toFinset
  have h : Set.MapsTo (proj 7) ↑s ↑u.toFinset := by intro a; simp [s]
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card' u,
    Finset.card_eq_sum_card_fiberwise h, ← Finset.sum_const_nat (s := u.toFinset)
      (f := fun b => (s.filter fun a => proj 7 a = b).card)]
  intro b hb
  obtain ⟨x,rfl⟩ := onto 7 b
  have hmem := Set.mem_toFinset.mp hb
  have ne : x ≠ -x := by
    intro hx
    have e : (1 : S) = -1 := by simpa using congrArg (fun y => x⁻¹*y) hx
    exact (by decide : (1 : S) ≠ -1) e
  have eq : (s.filter fun a => proj 7 a = proj 7 x) = {x,-x} := by
    ext a
    simp only [s,Finset.mem_filter,Set.mem_toFinset,Set.mem_preimage,
      Finset.mem_insert,Finset.mem_singleton]
    rw [and_iff_right_of_imp (fun h => h.symm ▸ hmem),peq]
  rw [eq,Finset.card_pair ne]


-- Cayley–Hamilton reduces every power to two coefficients.
def ab (s : F) : ℕ → F × F
  | 0 => (1,0)
  | k+1 => (-(ab s k).2, (ab s k).1 + (ab s k).2*s)

lemma reducePower (x : S) (k : ℕ) :
    (x^k).val = (ab x.val.trace k).1 • (1 : Matrix (Fin 2) (Fin 2) F) +
      (ab x.val.trace k).2 • x.val := by
  induction k with
  | zero => simp [ab]
  | succ k ih =>
    rw [pow_succ]
    change (x^k).val * x.val = _
    rw [ih,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,
      Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2.squareFormula,
      smul_sub,smul_smul,ab]
    simp only [neg_smul,add_smul]
    abel

lemma powTarget (i : Fin 6) : R i ^ o i = 1 ∨ R i ^ o i = -1 := by
  by_cases hi : i = 0
  · subst i; decide +kernel
  have chk : ∀ j : Fin 6, j ≠ 0 → ab (t j) (o j) = (1,0) ∨ ab (t j) (o j) = (-1,0) := by
    decide +kernel
  rcases chk i hi with h|h
  · left; apply Subtype.ext; rw [reducePower,tr,h]; simp
  · right; apply Subtype.ext; rw [reducePower,tr,h]; simp

lemma orders (i : Fin 6) : orderOf (v i) = o i := by
  have h : ∀ j, 0 < o j := by decide
  rw [orderOf_eq_iff (h i)]
  have pow (k : ℕ) : v i ^ k = 1 ↔ R i ^ k = 1 ∨ R i ^ k = -1 := by
    rw [v,← map_pow,← map_one (proj 7),peq]
  simp only [pow,ne_eq]
  have ex : ∀ j,
      ∀ k : Fin 7, k.val < o j → 0 < k.val → ¬(R j ^ k.val = 1 ∨ R j ^ k.val = -1) := by
    decide +kernel
  exact ⟨powTarget i,fun k hk => ex i ⟨k,lt_of_lt_of_le hk
    ((show ∀ j, o j ≤ 7 by decide) i)⟩ hk⟩

lemma sepT : ¬IsConj (v 4) (v 5) := by
  have ch : ∀ z : Q 7, det z = 1 →
      ¬(mul z (ent (R 4)) = mul (ent (R 5)) z ∨ mul z (ent (R 4)) = -mul (ent (R 5)) z) := by
    decide +kernel
  intro h
  obtain ⟨g,hg⟩ := isConj_iff.mp h
  obtain ⟨z,rfl⟩ := onto 7 g
  unfold v at hg
  rw [mul_inv_eq_iff_eq_mul,← map_mul,← map_mul,peq] at hg
  apply ch _ (det1 z)
  rw [← prod,← prod]
  exact hg.imp (congrArg ent) (congrArg ent)

lemma eqOrder {a b : L} (e : IsConj a b) : orderOf a = orderOf b := by
  obtain ⟨g,h⟩ := isConj_iff.mp e
  exact SemiconjBy.orderOf_eq g (mul_inv_eq_iff_eq_mul.mp h)

lemma sep (i j : Fin 6) (ne : i ≠ j) : ¬ IsConj (v i) (v j) := by
  intro e
  have h := eqOrder e
  rw [orders,orders] at h
  have chk : ∀ a b : Fin 6, a ≠ b → o a = o b → a = 4 ∧ b = 5 ∨ a = 5 ∧ b = 4 := by decide
  rcases chk i j ne h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sepT e
  · exact sepT e.symm

def byTrace (s : F) := {x : S | x.val.trace = s}
def traceSize (s : F) : ℕ := if s = 2 ∨ s = -2 then 49 else if s = 1 ∨ s = -1 then 56 else 42

lemma traces (s : F) : (byTrace s).ncard = traceSize s := by
  change Nat.card {x : S // x.val.trace = s} = _
  rw [Trace.count,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  revert s
  decide +kernel

lemma negtrace (x : S) : (-x).val.trace = -x.val.trace :=
  Matrix.trace_neg x.val

lemma full (i : Fin 6) (hi : i = 1 ∨ i = 2 ∨ i = 3) : conjugatesOf (R i) = byTrace (t i) := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · intro x e
    exact (conjtrace (show IsConj (R i) x from e)).symm.trans (tr i)
  rw [traces,← size,sizes]
  rcases hi with rfl|rfl|rfl <;> decide

lemma quotientSizes (i : Fin 6) : size (v i) = m i := by
  have h := liftCard (conjugatesOf (proj 7 (R i)))
  rw [liftClass] at h
  change _ = size (v i) * 2 at h
  have a : (conjugatesOf (R i)).ncard = len i := sizes i
  by_cases hi : i = 1
  · subst i
    have e : IsConj (R 1) (-(R 1)) := by
      change -(R 1) ∈ conjugatesOf (R 1)
      rw [full _ (by simp)]
      change (-(R 1)).val.trace = t 1
      rw [negtrace,tr];decide
    rw [← isConj_iff_conjugatesOf_eq.mp e,Set.union_self,a] at h
    change 42 = _ at h
    change _ = 21
    omega
  have d : Disjoint (conjugatesOf (R i)) (conjugatesOf (-R i)) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have e := conjtrace ((show IsConj (R i) x from hx).trans (show IsConj (-R i) x from hy).symm)
    rw [negtrace,tr] at e
    exact (show ∀ j, t j = -t j → j = 1 by decide +kernel) i e |> hi
  rw [Set.ncard_union_eq d,negClass,Set.ncard_image_of_injective _ neg_injective,a,
    (show ∀ j : Fin 6, j ≠ 1 → len j = m j by decide) i hi] at h
  omega

lemma unionSize (s : Finset (Fin 6)) :
    {x : L | ∃ i ∈ s, IsConj (v i) x}.ncard = ∑ i ∈ s, m i := by
  classical
  let c (i) := (conjugatesOf (v i)).toFinset
  have mem (i) (x : L) : x ∈ c i ↔ IsConj (v i) x := by unfold c; rw [Set.mem_toFinset];rfl
  have eq : {x : L | ∃ i ∈ s, IsConj (v i) x}.toFinset = s.biUnion c := by
    ext; simp [mem]
  rw [Set.ncard_eq_toFinset_card',eq,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    simpa [c,size,Set.ncard_eq_toFinset_card'] using quotientSizes i
  intro i _ j _ ne
  exact Finset.disjoint_left.mpr fun x hi hj => sep i j ne (((mem i x).mp hi).trans ((mem j x).mp hj).symm)

lemma cover (x : L) : ∃! i, IsConj (v i) x := by
  have h := unionSize Finset.univ
  rw [show (∑ i, m i) = 168 by decide +kernel,← psl,← Set.ncard_univ] at h
  have all := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h.ge
  obtain ⟨i,_,hi⟩ := (show x ∈ {x : L | ∃ i ∈ Finset.univ, IsConj (v i) x} by rw [all];trivial)
  exact ⟨i,hi,fun j e => Classical.byContradiction fun ne => sep j i ne (e.trans hi.symm)⟩

lemma orderCount (k : ℕ) : {x : L | orderOf x = k}.ncard =
    ∑ i ∈ Finset.univ.filter (fun i => o i = k), m i := by
  rw [← unionSize]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨i,e,_⟩ := cover x
    exact ⟨i,(orders i).symm.trans ((eqOrder e).trans h),e⟩
  · rintro ⟨i,hi,e⟩
    exact (eqOrder e).symm.trans ((orders i).trans hi)

def diag (a b : F) (hab : a*b = 1) : S := ⟨!![a,0;0,b],by simp [det_fin_two,hab]⟩
lemma powers :
    IsConj (v 4) (v 4 ^ 1) ∧ IsConj (v 4) (v 4 ^ 2) ∧ IsConj (v 4) (v 4 ^ 4) ∧
    v 5 = (v 4)⁻¹ ∧ IsConj (v 5) (v 4 ^ 3) ∧ IsConj (v 5) (v 4 ^ 5) ∧
    IsConj (v 5) (v 4 ^ 6) := by
  have aux (g : S) (j : Fin 6) (k : ℕ) (h : g * R j = R 4 ^ k * g) :
      IsConj (v j) (v 4 ^ k) := by
    apply isConj_iff.mpr
    refine ⟨proj 7 g,mul_inv_eq_iff_eq_mul.mpr ?_⟩
    simpa only [v,map_mul,map_pow] using congrArg (proj 7) h
  refine ⟨aux 1 4 1 ?_,aux (diag 3 5 (by decide)) 4 2 ?_,aux (diag 2 4 (by decide)) 4 4 ?_,
    ?_,aux (diag 2 4 (by decide)) 5 3 ?_,aux (diag 3 5 (by decide)) 5 5 ?_,aux 1 5 6 ?_⟩
  all_goals try decide +kernel
  rw [v,v,← map_inv]
  exact congrArg (proj 7) (show R 5 = (R 4)⁻¹ by decide +kernel)

lemma traceTag (x : S) (i : Fin 6) (e : IsConj (v i) (proj 7 x)) :
    (x.val.trace = t i ∨ x.val.trace = -t i) ∧ ((x = 1 ∨ x = -1) ↔ i = 0) := by
  constructor
  · have hx : x ∈ proj 7 ⁻¹' conjugatesOf (proj 7 (R i)) := e
    rw [liftClass] at hx
    rcases hx with h|h
    · exact .inl ((conjtrace (show IsConj (R i) x from h)).symm.trans (tr i))
    · right
      rw [← conjtrace (show IsConj (-R i) x from h),negtrace,tr]
  · rw [← peq x 1,map_one]
    constructor
    · intro h
      rw [h] at e
      exact Classical.byContradiction fun ne => sep i 0 ne e
    · rintro rfl
      obtain ⟨g,h⟩ := isConj_iff.mp e
      rw [← h,show v 0 = 1 from rfl]
      simp

lemma test (s : Finset (Fin 6)) (d : (∑ i ∈ s, m i) ∣ ∑ i, m i) :
    (∑ i ∈ s, m i) = 1 ∨ (∑ i ∈ s, m i) = ∑ i, m i ∨ (∀ i ∈ s, m i ≠ 1) := by
  have rest : ∀ r : Finset (Fin 6), 0 ∉ r → 2 ∉ r →
      (∑ i ∈ r, m i) % 3 = 0 ∧ (∑ i ∈ r, m i) ≠ 27 := by decide +kernel
  have sum : ∀ r : Finset (Fin 6), 0 ∈ r →
      (∑ i ∈ r, m i) = 1 + (if 2 ∈ r then 56 else 0) + ∑ i ∈ (r.erase 0).erase 2, m i := by
    decide +kernel
  have div : ∀ k : Fin 169, k.val ∣ 168 → k.val = 1 ∨ k.val = 168 ∨ k.val < 22 ∨
      k.val = 24 ∨ k.val = 28 ∨ k.val = 42 ∨ k.val = 56 ∨ k.val = 84 := by decide +kernel
  have min : ∀ r : Finset (Fin 6), 0 ∈ r → (∑ i ∈ r, m i) = 1 ∨ 22 ≤ ∑ i ∈ r, m i := by
    decide +kernel
  by_cases hs : 0 ∈ s
  · rw [show (∑ i, m i) = 168 by decide +kernel] at d ⊢
    have le := Nat.le_of_dvd (show 0 < 168 by decide) d
    have h := div ⟨_,Nat.lt_succ_of_le le⟩ d
    have b := min s hs
    have c := rest ((s.erase 0).erase 2) (by simp) (by simp)
    have e := sum s hs
    dsimp only at h
    rcases h with h|h|h|h|h|h|h|h <;> split at e <;> omega
  · exact .inr (.inr fun i hi h => hs (((show ∀ j, m j = 1 → j = 0 by decide) i h) ▸ hi))

theorem seven :
    Nat.card L = 168 ∧ (∑ i, m i) = 168 ∧
    (∀ i, size (v i) = m i ∧ orderOf (v i) = o i) ∧
    (∀ x : L, ∃! i, IsConj (v i) x) ∧
    (∀ x : S, ∀ i, IsConj (v i) (proj 7 x) →
      (x.val.trace = t i ∨ x.val.trace = -t i) ∧ ((x = 1 ∨ x = -1) ↔ i = 0)) ∧
    (∀ j : Fin 5, {x : L | orderOf x = ![1,2,3,4,7] j}.ncard = ![1,21,56,42,48] j) ∧
    IsConj (v 4) (v 4 ^ 1) ∧ IsConj (v 4) (v 4 ^ 2) ∧ IsConj (v 4) (v 4 ^ 4) ∧
    v 5 = (v 4)⁻¹ ∧ IsConj (v 5) (v 4 ^ 3) ∧ IsConj (v 5) (v 4 ^ 5) ∧
    IsConj (v 5) (v 4 ^ 6) ∧
    (∀ s : Finset (Fin 6), 0 ∈ s → (∑ i ∈ s, m i) ∣ 168 →
      (∑ i ∈ s, m i) = 1 ∨ (∑ i ∈ s, m i) = 168) ∧ IsSimpleGroup L := by
  obtain ⟨a,b,c,d,e,f,g⟩ := powers
  have sum : (∑ i, m i) = 168 := by decide +kernel
  refine ⟨psl,sum,fun i => ⟨quotientSizes i,orders i⟩,cover,traceTag,?_,a,b,c,d,e,f,g,
    (by decide +kernel), simple v m quotientSizes sep (sum.trans psl.symm) (by rw [psl];decide) test ⟨0,rfl,rfl⟩⟩
  intro j
  rw [orderCount]
  revert j
  decide +kernel

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven
