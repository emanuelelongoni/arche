import Mathlib

namespace Arche.Lessons.Geometric.Growth

abbrev L (k : ℕ) := Fin k → ℤ
def len {k : ℕ} (x : L k) := ∑ i, (x i).natAbs

-- The word ball for the standard basis, allowing signs.
inductive Reach {k : ℕ} : L k → ℕ → Prop where
  | nil : Reach 0 0
  | step {x : L k} {n : ℕ} (i : Fin k) (s : ℤ) (hs : s.natAbs = 1)
      (h : Reach x n) : Reach (x + Pi.single i s) (n+1)

lemma changeOne {k : ℕ} (x : L k) (i : Fin k) (s : ℤ) :
    len (x + Pi.single i s) + (x i).natAbs = len x + (x i + s).natAbs := by
  unfold len
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (x j).natAbs) (Finset.mem_univ i)]
  have e : ∑ j ∈ Finset.univ.erase i, ((x + Pi.single i s : L k) j).natAbs =
      ∑ j ∈ Finset.univ.erase i, (x j).natAbs := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  rw [e]
  simp [add_right_comm]

lemma shortest {k : ℕ} (x : L k) : Reach x (len x) ∧ ∀ n, Reach x n → len x ≤ n := by
  constructor
  · induction x using WellFounded.induction (measure (len (k := k))).wf with
    | h x ih =>
      by_cases hz : x = 0
      · subst x; simpa [len] using (Reach.nil (k := k))
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
      change x i ≠ 0 at hi
      let s : ℤ := if x i > 0 then 1 else -1
      have hs : s.natAbs = 1 := by unfold s; split <;> decide
      let y := x + Pi.single i (-s)
      have e : len y + 1 = len x := by
        have a := changeOne x i (-s)
        unfold y s at *
        split at * <;> omega
      have eq : y + Pi.single i s = x := by simp [y,Pi.single_neg]
      have r := Reach.step i s hs (ih y (show len y < len x by omega))
      rwa [eq,e] at r
  · intro n h
    induction h with
    | nil => simp [len]
    | @step x n i s hs _ ih =>
      have := changeOne x i s
      omega

def cube (k n : ℕ) : Finset (L k) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n:ℤ)) (n:ℤ)

lemma cubeSize (k n : ℕ) : (cube k n).card = (2*n+1)^k := by
  simp [cube,Fintype.card_piFinset,Int.card_Icc]
  congr 1
  omega

lemma cubeMem {k n : ℕ} {x : L k} : x ∈ cube k n ↔ ∀ i, (x i).natAbs ≤ n := by
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]
  exact forall_congr' fun i => by omega

lemma outer {k n : ℕ} {x : L k} (h : len x ≤ n) : x ∈ cube k n :=
  cubeMem.mpr fun i => (Finset.single_le_sum (f := fun j => (x j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

lemma bounds (k n : ℕ) (_hk : 1 ≤ k) :
    (2*(n/k)+1)^k ≤ {x : L k | len x ≤ n}.ncard ∧
    {x : L k | len x ≤ n}.ncard ≤ (2*n+1)^k := by
  have sub : {x : L k | len x ≤ n} ⊆ ↑(cube k n) := fun _ h => outer h
  have small : (cube k (n/k) : Set (L k)) ⊆ {x | len x ≤ n} := by
    intro x hx
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => cubeMem.mp hx i
    change len x ≤ n
    exact h.trans (by simpa using Nat.mul_div_le n k)
  rw [← cubeSize,← cubeSize,← Set.ncard_coe_finset,← Set.ncard_coe_finset]
  exact ⟨Set.ncard_le_ncard small ((Finset.finite_toSet _).subset sub),
    Set.ncard_le_ncard sub (Finset.finite_toSet _)⟩
-- Coordinates (12,23,13) of an upper unitriangular integer matrix.
@[ext] structure U where
  a : ℤ
  b : ℤ
  c : ℤ

instance : One U := ⟨⟨0,0,0⟩⟩
instance : Mul U := ⟨fun p q => ⟨p.a+q.a,p.b+q.b,p.c+q.c+p.a*q.b⟩⟩
instance : Inv U := ⟨fun p => ⟨-p.a,-p.b,-p.c+p.a*p.b⟩⟩
lemma product (p q : U) : p*q = ⟨p.a+q.a,p.b+q.b,p.c+q.c+p.a*q.b⟩ := rfl
lemma inverse (p : U) : p⁻¹ = ⟨-p.a,-p.b,-p.c+p.a*p.b⟩ := rfl
lemma identityU : (1:U) = ⟨0,0,0⟩ := rfl
instance : Group U where
  mul_assoc := by intros; ext <;> simp only [product] <;> ring
  one_mul := by intros; ext <;> simp only [product,identityU] <;> ring
  mul_one := by intros; ext <;> simp only [product,identityU] <;> ring
  inv_mul_cancel := by intros; ext <;> simp only [product,inverse,identityU] <;> ring

def X (a : ℤ) : U := ⟨a,0,0⟩
def Y (b : ℤ) : U := ⟨0,b,0⟩
def Z (c : ℤ) : U := ⟨0,0,c⟩

lemma comm (a b : ℤ) : X a * Y b * (X a)⁻¹ * (Y b)⁻¹ = Z (a*b) := by
  ext <;> simp only [product,inverse,X,Y,Z] <;> ring

lemma decomp (p : U) : Y p.b * X p.a * Z p.c = p := by
  ext <;> simp only [product,X,Y,Z] <;> ring

lemma powers {G : Type} [Group G] (f : ℤ → G) (zero : f 0 = 1)
    (add : ∀ i j, f (i+j) = f i * f j) (i : ℤ) : f 1 ^ i = f i := by
  induction i using Int.induction_on with
  | zero => simp [zero]
  | succ i ih => rw [zpow_add,zpow_one,ih,add]
  | pred i ih =>
    rw [zpow_sub,zpow_one,ih,eq_comm,eq_mul_inv_iff_mul_eq,← add]
    congr 1
    omega

lemma powX (i : ℤ) : X 1 ^ i = X i :=
  powers X rfl (by intros; ext <;> simp only [product,X] <;> ring) i
lemma powY (i : ℤ) : Y 1 ^ i = Y i :=
  powers Y rfl (by intros; ext <;> simp only [product,Y] <;> ring) i
lemma powZ (i : ℤ) : Z 1 ^ i = Z i :=
  powers Z rfl (by intros; ext <;> simp only [product,Z] <;> ring) i
def S : Group.Generators U Bool where
  val b := if b then X 1 else Y 1
  closure_eq_top := by
    let H := Subgroup.closure (Set.range fun b : Bool => if b then X 1 else Y 1)
    have x : X 1 ∈ H := Subgroup.subset_closure ⟨true,rfl⟩
    have y : Y 1 ∈ H := Subgroup.subset_closure ⟨false,rfl⟩
    have z := H.mul_mem (H.mul_mem (H.mul_mem x y) (H.inv_mem x)) (H.inv_mem y)
    rw [comm,one_mul] at z
    apply top_unique
    intro p _
    change p ∈ H
    exact decomp p ▸ (by
      rw [← powY,← powX,← powZ]
      exact H.mul_mem (H.mul_mem (H.zpow_mem y _) (H.zpow_mem x _)) (H.zpow_mem z _) :
      Y p.b * X p.a * Z p.c ∈ H)

lemma unitPower {G I : Type} [Group G] (P : Group.Generators G I) (i : I) (a : ℤ) :
    P.wordLength (P.val i ^ a) ≤ a.natAbs := by
  have one : P.wordLength (P.val i) ≤ 1 := by
    simpa [Group.Generators.wordProd_singleton] using P.wordLength_wordProd_le [(i,true)]
  have pos (n : ℕ) : P.wordLength (P.val i ^ n) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add ih one)
  cases a with
  | ofNat n => simpa using pos n
  | negSucc n => change P.wordLength (P.val i ^ (-((n+1:ℕ):ℤ))) ≤ n+1
                 rw [zpow_neg,P.wordLength_inv,zpow_natCast]
                 exact pos _

lemma cost (a b : ℤ) : S.wordLength (Z (a*b)) ≤ 2*(a.natAbs+b.natAbs) := by
  have x : S.wordLength (X a) ≤ a.natAbs := by rw [← powX]; exact unitPower S true a
  have y : S.wordLength (Y b) ≤ b.natAbs := by rw [← powY]; exact unitPower S false b
  rw [← comm]
  have h := S.wordLength_mul_le (X a) (Y b)
  have j := S.wordLength_mul_le (X a * Y b) (X a)⁻¹
  have k := S.wordLength_mul_le (X a * Y b * (X a)⁻¹) (Y b)⁻¹
  rw [S.wordLength_inv] at j k
  omega

def box (m : ℕ) : Finset U :=
  let t (r : ℕ) := Finset.Icc (-(r:ℤ)) (r:ℤ)
  ((t m) ×ˢ ((t m) ×ˢ (t (m^2)))).map
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,by rintro ⟨a,b,c⟩ ⟨d,e,f⟩; simp⟩

lemma size (m : ℕ) : (box m).card = (2*m+1)^2*(2*m^2+1) := by
  have t (r : ℕ) : (Finset.Icc (-(r:ℤ)) (r:ℤ)).card = 2*r+1 := by
    rw [Int.card_Icc]; omega
  simp only [box,Finset.card_map,Finset.card_product,t]
  ring

lemma inBox (m : ℕ) (p : U) : p ∈ box m ↔
    p.a.natAbs ≤ m ∧ p.b.natAbs ≤ m ∧ p.c.natAbs ≤ m^2 := by
  obtain ⟨a,b,c⟩ := p
  have coord (x : ℤ) (r : ℕ) : x ∈ Finset.Icc (-(r:ℤ)) (r:ℤ) ↔ x.natAbs ≤ r := by
    rw [Finset.mem_Icc]; omega
  simp only [box,Finset.mem_map,Finset.mem_product,coord]
  constructor
  · rintro ⟨⟨d,e,f⟩,h,eq⟩
    change U.mk d e f = U.mk a b c at eq
    cases eq
    exact h
  · exact fun h => ⟨(a,b,c),h,rfl⟩

def ball (n : ℕ) := {p | S.wordLength p ≤ n}

lemma outside (n : ℕ) : ball n ⊆ ↑(box n) := by
  intro p hp
  obtain ⟨w,hl,rfl⟩ := (S.wordLength_le_iff p).mp hp
  clear hp
  rw [Finset.mem_coe,inBox]
  induction w using List.reverseRecOn generalizing n with
  | nil => simp [identityU]
  | append_singleton w a ih =>
    simp only [List.length_append,List.length_singleton] at hl
    obtain ⟨ha,hb,hc⟩ := ih w.length le_rfl
    have sq : w.length^2 + w.length ≤ n^2 := by nlinarith
    obtain ⟨i,b⟩ := a
    rw [S.wordProd_append,S.wordProd_singleton]
    have x : S.val true = X 1 := rfl
    have y : S.val false = Y 1 := rfl
    cases i <;> cases b <;>
      simp [x,y,product,inverse,X,Y] <;> omega

lemma finiteBall (n : ℕ) : (ball n).Finite := (box n).finite_toSet.subset (outside n)

lemma central (m : ℕ) (hm : 1 ≤ m) (c : ℤ) (hc : c.natAbs ≤ m^2) :
    S.wordLength (Z c) ≤ 6*m := by
  have pos (d : ℕ) (hd : d ≤ m^2) : S.wordLength (Z d) ≤ 6*m := by
    let q := d/m
    let r := d%m
    have hq : q ≤ m := Nat.div_le_of_le_mul (by simpa [sq] using hd)
    have hr : r < m := Nat.mod_lt d hm
    have eq : d = q*m + r := by simpa [q,r,mul_comm,add_comm] using (Nat.mod_add_div d m).symm
    have e : Z d = Z ((q:ℤ)*m) * Z ((r:ℤ)*1) := by
      have a : (d:ℤ) = (q:ℤ)*m + r := by exact_mod_cast eq
      ext <;> simp [product,Z,a]
    have u := cost q m
    have v := cost r 1
    rw [e]
    apply (S.wordLength_mul_le _ _).trans
    simp only [Int.natAbs_natCast,Int.natAbs_one] at u v
    omega
  rcases le_total 0 c with h|h
  · simpa [abs_of_nonneg h] using pos c.natAbs hc
  · have e : Z c = (Z c.natAbs)⁻¹ := by ext <;> simp [Z,inverse,abs_of_nonpos h]
    rw [e,S.wordLength_inv]
    exact pos _ hc

lemma inside (m : ℕ) (hm : 1 ≤ m) : (box m : Set U) ⊆ ball (8*m) := by
  intro p hp
  obtain ⟨a,b,c⟩ := (inBox m p).mp hp
  have x : S.wordLength (X p.a) ≤ m := by rw [← powX]; exact (unitPower S true _).trans a
  have y : S.wordLength (Y p.b) ≤ m := by rw [← powY]; exact (unitPower S false _).trans b
  change S.wordLength p ≤ _
  rw [← decomp p]
  apply (S.wordLength_mul_le _ _).trans
  have := central m hm _ c
  have := S.wordLength_mul_le (Y p.b) (X p.a)
  omega

lemma quartic (n : ℕ) (hn : 1 ≤ n) :
    n^4 ≤ 8192 * (ball n).ncard ∧ (ball n).ncard ≤ 27*n^4 := by
  have upper := Set.ncard_le_ncard (outside n) (box n).finite_toSet
  rw [Set.ncard_coe_finset,size] at upper
  refine ⟨?_,upper.trans ?_⟩
  · by_cases h : 8 ≤ n
    · let m := n/8
      have hm : 1 ≤ m := by unfold m; omega
      have sub : (box m : Set U) ⊆ ball n :=
        (inside m hm).trans fun p hp => le_trans (show S.wordLength p ≤ 8*m from hp)
          (by unfold m; omega)
      have low := Set.ncard_le_ncard sub (finiteBall n)
      rw [Set.ncard_coe_finset,size] at low
      have a : 8*m^4 ≤ (2*m+1)^2*(2*m^2+1) := by
        calc
          _ = (2*m)^2*(2*m^2) := by ring
          _ ≤ _ := by gcongr <;> omega
      have b := Nat.pow_le_pow_left (show n ≤ 16*m by unfold m; omega) 4
      nlinarith [a.trans low]
    · have a : 1 ≤ (ball n).ncard := Set.ncard_pos (finiteBall n) |>.mpr
        ⟨1,by simp [ball]⟩
      have := Nat.pow_le_pow_left (show n ≤ 7 by omega) 4
      norm_num at this
      omega
  · calc
      _ ≤ (3*n)^2*(3*n^2) := by gcongr <;> nlinarith
      _ = _ := by ring

-- Free group in reduced-word normal form.
open FreeGroup
abbrev Letter (k : ℕ) := Fin k × Bool
abbrev Word (k : ℕ) := List (Letter k)
def sphere (k n : ℕ) := {w : Word k | IsReduced w ∧ w.length = n}
def disk (k n : ℕ) := {w : Word k | IsReduced w ∧ w.length ≤ n}
variable {k : ℕ}

def allowed (w : Word k) : Set (Letter k) :=
  match w with
  | [] => Set.univ
  | b :: _ => Set.univ \ {(b.1,!b.2)}

lemma appendRule (a : Letter k) (w : Word k) :
    IsReduced (a::w) ↔ IsReduced w ∧ a ∈ allowed w := by
  cases w with
  | nil => simp [allowed,IsReduced.singleton,IsReduced.nil]
  | cons b w =>
    rw [isReduced_cons_cons]
    obtain ⟨i,u⟩ := a
    obtain ⟨j,v⟩ := b
    cases u <;> cases v <;> simp [allowed] <;> tauto

lemma spheres (n : ℕ) : (sphere k (n+1)).ncard =
    (sphere k n).ncard * (if n = 0 then 2*k else 2*k-1) := by
  let extn (w : Word k) := (fun a => a::w) '' allowed w
  have split : sphere k (n+1) = ⋃ w ∈ sphere k n, extn w := by
    ext l
    simp only [Set.mem_iUnion,extn,Set.mem_image,sphere,Set.mem_ofPred_eq]
    constructor
    · cases l with
      | nil => simp
      | cons a w =>
        rw [appendRule,List.length_cons,Nat.succ.injEq]
        exact fun h => ⟨w,⟨h.1.1,h.2⟩,a,h.1.2,rfl⟩
    · rintro ⟨w,⟨hw,hl⟩,a,ha,rfl⟩
      exact ⟨(appendRule _ _).mpr ⟨hw,ha⟩,by simp [hl]⟩
  have dis : (sphere k n).PairwiseDisjoint extn := by
    intro w _ u _ ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,_,rfl⟩ ⟨b,_,h⟩
    exact ne (List.cons.inj h).2.symm
  have fin : (sphere k n).Finite := (List.finite_length_eq _ n).subset fun _ h => h.2
  have card (w : Word k) (hw : w ∈ sphere k n) :
      (extn w).ncard = if n = 0 then 2*k else 2*k-1 := by
    unfold extn
    rw [Set.ncard_image_of_injective _ (fun _ _ h => (List.cons.inj h).1)]
    rw [← hw.2]
    cases w with
    | nil => simp [allowed,Set.ncard_univ,Nat.card_eq_fintype_card,Letter,mul_comm]
    | cons b w =>
      rw [allowed,Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _)]
      simp [Set.ncard_univ,Nat.card_eq_fintype_card,Letter,mul_comm]
  rw [split,fin.ncard_biUnion (fun w _ => (Set.toFinite _).image _) dis,
    finsum_mem_eq_finite_toFinset_sum _ fin]
  trans ∑ _w ∈ fin.toFinset, (if n = 0 then 2*k else 2*k-1)
  · exact Finset.sum_congr rfl fun w hw => card w (by simpa using hw)
  · simp [Set.ncard_eq_toFinset_card _ fin]

lemma freeGrowth (k n : ℕ) (hk : 2 ≤ k) :
    (disk k n).ncard = 1 + k*((2*k-1)^n-1)/(k-1) := by
  have base : sphere k 0 = {[]} := by ext w; simp [sphere]; rintro rfl; exact IsReduced.nil
  have count (j : ℕ) : (sphere k (j+1)).ncard = 2*k*(2*k-1)^j := by
    induction j with
    | zero => simp [spheres,base]
    | succ j ih => rw [spheres,ih]; simp [pow_succ,mul_assoc]
  have sum (j : ℕ) : (disk k j).ncard*(k-1) = (k-1)+k*((2*k-1)^j-1) := by
    induction j with
    | zero =>
      have e : disk k 0 = {[]} := by ext w; simp [disk]; rintro rfl; exact IsReduced.nil
      simp [e]
    | succ j ih =>
      have e : disk k (j+1) = disk k j ∪ sphere k (j+1) := by
        ext w
        simp only [disk,sphere,Set.mem_ofPred_eq,Set.mem_union]
        grind
      have dis : Disjoint (disk k j) (sphere k (j+1)) := Set.disjoint_left.mpr
        fun _ h g => (Nat.not_succ_le_self j) (g.2.ge.trans h.2)
      rw [e,Set.ncard_union_eq dis ((List.finite_length_le _ j).subset fun _ h => h.2)
        ((List.finite_length_eq _ _).subset fun _ h => h.2),count,add_mul,ih,pow_succ]
      have p : 1 ≤ (2*k-1)^j := Nat.one_le_pow _ _ (by omega)
      have a : 1 ≤ (2*k-1)^j*(2*k-1) := Nat.mul_pos p (by omega)
      zify [p,a,show 1 ≤ 2*k by omega,show 1 ≤ k by omega]
      ring
  have h := sum n
  have pos : 0 < k-1 := by omega
  have ge : 1 ≤ (disk k n).ncard := Nat.le_of_mul_le_mul_right (by rw [one_mul]; omega) pos
  rw [Nat.div_eq_of_eq_mul_left pos (show k*((2*k-1)^n-1) =
    ((disk k n).ncard-1)*(k-1) by rw [Nat.sub_mul,one_mul]; omega)]
  omega

def freeBall (k n : ℕ) := {g : FreeGroup (Fin k) |
  ∃ w : Word k, w.length ≤ n ∧ FreeGroup.mk w = g}

lemma normalForms (k n : ℕ) : (freeBall k n).ncard = (disk k n).ncard := by
  have eq : freeBall k n = FreeGroup.mk '' disk k n := by
    ext g
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨(FreeGroup.mk w).toWord,⟨isReduced_toWord,?_⟩,mk_toWord⟩
      rw [toWord_mk]
      exact reduce.red.length_le.trans hw
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw.2,rfl⟩
  have fin : (disk k n).Finite := (List.finite_length_le _ n).subset fun _ h => h.2
  rw [eq,Set.ncard_image_iff fin]
  intro a ha b hb e
  have h := congrArg FreeGroup.toWord e
  rwa [toWord_mk,toWord_mk,ha.1.reduce_eq,hb.1.reduce_eq] at h

def latticeBall (k n : ℕ) := {x : L k | ∃ j ≤ n, Reach x j}

lemma latticeEq (k n : ℕ) : latticeBall k n = {x : L k | len x ≤ n} := by
  ext x
  exact ⟨fun ⟨j,h,r⟩ => ((shortest x).2 j r).trans h,fun h => ⟨_,h,(shortest x).1⟩⟩

/-- grp.geometric.growth.proof -/
theorem growth :
    (∀ k n : ℕ, 1 ≤ k → (2*(n/k)+1)^k ≤ (latticeBall k n).ncard ∧
      (latticeBall k n).ncard ≤ (2*n+1)^k) ∧
    (∀ n : ℕ, 1 ≤ n → n^4 ≤ 8192 * (ball n).ncard ∧ (ball n).ncard ≤ 27*n^4) ∧
    (∀ k n : ℕ, 2 ≤ k → (freeBall k n).ncard = 1 + k*((2*k-1)^n-1)/(k-1)) :=
  ⟨fun k n hk => by rw [latticeEq]; exact bounds k n hk,
    quartic,fun k n hk => (normalForms k n).trans (freeGrowth k n hk)⟩

end Arche.Lessons.Geometric.Growth
