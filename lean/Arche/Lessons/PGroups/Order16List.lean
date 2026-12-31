import Mathlib
import Arche.Lessons.PGroups.Order16Invariants
import Arche.Lessons.PGroups.Order16Models
import Arche.Lessons.PGroups.Order16WithoutElementOfOrder8

namespace Arche.Lessons.PGroups.Order16List

open Arche.Lessons.PGroups.Order16Models Arche.Lessons.PGroups.Order16Invariants
open Arche.Lessons.PGroups.Order16WithoutElementOfOrder8
open Subgroup
open scoped IsMulCommutative

variable {G H : Type} [Group G] [Group H]

set_option maxHeartbeats 800000

-- Step 1: abelian. Write the primary factors in decreasing order.
/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Cyclic factor of order n, for n > 0. -/
abbrev C (n : ℕ) := Multiplicative (ZMod n)

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Labels for the partitions of four. -/
inductive Partition where
  | four | threeOne | twoTwo | twoOneOne | ones
  deriving Fintype, DecidableEq

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The five abelian products. -/
def Partition.carrier : Partition → Type
  | .four => C 16
  | .threeOne => C 8 × C 2
  | .twoTwo => C 4 × C 4
  | .twoOneOne => C 4 × C 2 × C 2
  | .ones => C 2 × C 2 × C 2 × C 2

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The componentwise commutative groups. -/
instance (p : Partition) : CommGroup p.carrier := by
  cases p <;> unfold Partition.carrier <;> infer_instance

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. An indexed family from the finite abelian structure theorem. -/
structure Factors where
  ι : Type
  [finite : Fintype ι]
  n : ι → ℕ
  large : ∀ i, 1 < n i

attribute [instance] Factors.finite

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The corresponding direct product. -/
abbrev Factors.group (F : Factors) := ∀ i : F.ι, C (F.n i)

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Remove a largest cyclic factor, recording the bound on all remaining factors. -/
theorem Factors.split (F : Factors) {m : ℕ} (hm : 0 < m)
    (card : Nat.card F.group = 2^m) :
    ∃ (i : F.ι) (k : ℕ) (R : Factors), 1 ≤ k ∧ k ≤ m ∧ F.n i = 2^k ∧
      (∀ j, R.n j ≤ 2^k) ∧ Nat.card R.group = 2^(m-k) ∧
      Nonempty (F.group ≃* C (2^k) × R.group) := by
  classical
  have ne : Nonempty F.ι := by
    by_contra empty
    have : IsEmpty F.ι := not_nonempty_iff.mp empty
    have one : Nat.card F.group = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => funext fun i => isEmptyElim i⟩,⟨1⟩⟩
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hm.ne').ne (one.symm.trans card)
  obtain ⟨i,_,maxi⟩ := Finset.univ.exists_max_image F.n Finset.univ_nonempty
  let R : Factors := { ι := {j : F.ι // j ≠ i}, n := fun j => F.n j.val,
                       large := fun j => F.large j.val }
  let e : F.group ≃* C (F.n i) × R.group :=
    { Equiv.piSplitAt i (fun j => C (F.n j)) with map_mul' := fun _ _ => rfl }
  have prod : 2^m = F.n i * Nat.card R.group := by
    rw [← card,Nat.card_congr e.toEquiv,Nat.card_prod]
    exact congrArg (· * Nat.card R.group) (Nat.card_zmod (F.n i))
  obtain ⟨k,le,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show F.n i ∣ 2^m from ⟨_,prod⟩)
  have pos : 1 ≤ k := by
    by_contra! h
    have := F.large i
    rw [hk, show k = 0 by omega,pow_zero] at this
    omega
  refine ⟨i,k,R,pos,le,hk,fun j => (maxi j.val (Finset.mem_univ _)).trans_eq hk,?_,?_⟩
  · rw [hk] at prod
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^k by positivity)
    rw [← prod,← pow_add,Nat.add_sub_of_le le]
  · rw [← hk]
    exact ⟨e⟩

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Drop the empty tail of a partition. -/
theorem lastFactor {n : ℕ} {R : Factors} (e : G ≃* C n × R.group)
    (h : Nat.card R.group = 1) : Nonempty (G ≃* C n) := by
  have sub := (Nat.card_eq_one_iff_unique.mp h).1
  let _ : Unique R.group := ⟨⟨1⟩,fun _ => Subsingleton.elim _ _⟩
  exact ⟨e.trans MulEquiv.prodUnique⟩

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. A remaining exponent sum of one forces one factor of order two. -/
theorem tailOne (F : Factors) (card : Nat.card F.group = 2) :
    Nonempty (F.group ≃* C 2) := by
  obtain ⟨_,k,R,hk,le,_,_,num,⟨e⟩⟩ := F.split (m := 1) (by decide) card
  obtain rfl : k = 1 := by omega
  exact lastFactor e num

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. A remaining exponent sum of two gives 2 or 1+1. -/
theorem tailTwo (F : Factors) (card : Nat.card F.group = 4) :
    ((∃ i, F.n i = 4) ∧ Nonempty (F.group ≃* C 4)) ∨
    Nonempty (F.group ≃* C 2 × C 2) := by
  obtain ⟨i,k,R,hk,le,hi,_,num,⟨e⟩⟩ := F.split (m := 2) (by decide) card
  interval_cases k
  · obtain ⟨f⟩ := tailOne R num
    exact Or.inr ⟨e.trans ((MulEquiv.refl _).prodCongr f)⟩
  · exact Or.inl ⟨⟨i,hi⟩,lastFactor e num⟩

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. A largest exponent of one forces all remaining exponents to be one. -/
theorem tailOnes (F : Factors) (card : Nat.card F.group = 8) (bound : ∀ i, F.n i ≤ 2) :
    Nonempty (F.group ≃* C 2 × C 2 × C 2) := by
  obtain ⟨i,k,R,hk,le,hi,b,num,⟨e⟩⟩ := F.split (m := 3) (by decide) card
  have small := bound i
  rw [hi] at small
  interval_cases k
  · rcases tailTwo R num with ⟨⟨j,hj⟩,_⟩ | hf
    · have := b j
      rw [hj] at this
      contradiction
    · obtain ⟨f⟩ := hf
      exact ⟨e.trans ((MulEquiv.refl _).prodCongr f)⟩
  · contradiction
  · contradiction

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Match the largest exponent and its tail with the five partitions of four. -/
theorem partitions (F : Factors) (card : Nat.card F.group = 16) :
    ∃ p : Partition, Nonempty (F.group ≃* p.carrier) := by
  obtain ⟨_,k,R,hk,le,_,bound,num,⟨e⟩⟩ := F.split (m := 4) (by decide) card
  interval_cases k
  · obtain ⟨f⟩ := tailOnes R num bound
    exact ⟨.ones,⟨e.trans ((MulEquiv.refl _).prodCongr f)⟩⟩
  · rcases tailTwo R num with ⟨_,⟨f⟩⟩ | hf
    · exact ⟨.twoTwo,⟨e.trans ((MulEquiv.refl _).prodCongr f)⟩⟩
    · obtain ⟨f⟩ := hf
      exact ⟨.twoOneOne,⟨e.trans ((MulEquiv.refl _).prodCongr f)⟩⟩
  · obtain ⟨f⟩ := tailOne R num
    exact ⟨.threeOne,⟨e.trans ((MulEquiv.refl _).prodCongr f)⟩⟩
  · exact ⟨.four,lastFactor e num⟩

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The torsion counts |G[2]| and |G[4]| in the uniqueness part of finite-structure. -/
noncomputable def torsion (K : Type) [Group K] (n : ℕ) :=
  Nat.card {x : K // x^n = 1}

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. An isomorphism restricts to a bijection between the sets of solutions of x^n = 1. -/
theorem torsionCongr (e : G ≃* H) (n : ℕ) : torsion G n = torsion H n := by
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv fun x => by
    change x^n = 1 ↔ e x ^ n = 1
    rw [← map_pow,map_eq_one_iff e e.injective]

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The two counts already distinguish the five partitions for order sixteen. -/
def Partition.counts : Partition → ℕ × ℕ
  | .four => (2,4)
  | .threeOne => (4,8)
  | .twoTwo => (4,16)
  | .twoOneOne => (8,16)
  | .ones => (16,16)

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Evaluate the two torsion counts on each explicit direct product. -/
theorem counts (p : Partition) : (torsion p.carrier 2, torsion p.carrier 4) = p.counts := by
  cases p <;> unfold torsion Partition.carrier <;>
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] <;> decide +kernel

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Uniqueness of the elementary divisors in this order. -/
theorem partitionUnique {p q : Partition} (e : p.carrier ≃* q.carrier) : p = q := by
  have inj : ∀ i j : Partition, i.counts = j.counts → i = j := by decide +kernel
  apply inj
  rw [← counts,← counts,torsionCongr e 2,torsionCongr e 4]

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Apply Mathlib's CommGroup.equiv_prod_multiplicative_zmod_of_finite and sort the factors. -/
theorem abelian [Finite G] [IsMulCommutative G] (size : Nat.card G = 16) :
    ∃! p : Partition, Nonempty (G ≃* p.carrier) := by
  obtain ⟨ι,fi,n,large,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let F : Factors := { ι := ι, n := n, large := large }
  obtain ⟨p,⟨f⟩⟩ := partitions F ((Nat.card_congr e.toEquiv).symm.trans size)
  refine ⟨p,⟨e.trans f⟩,?_⟩
  rintro q ⟨g⟩
  exact partitionUnique (g.symm.trans (e.trans f))

-- Step 2: element-of-order-8. Specialize the cyclic-maximal-subgroup
-- proof to p = 2 and n = 4. All residue calculations are modulo eight.
variable {x y : G}

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The order-eight generator identifies its powers with residues modulo eight. -/
theorem residue [Finite G] (ord : orderOf x = 8) {z : G} (h : z ∈ zpowers x) :
    ∃ k : Fin 8, x^k.val = z := by
  obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr h)
  exact ⟨Fin.ofNat 8 i, (pow_eq_pow_mod i (show x^8 = 1 by rw [← ord,pow_orderOf_eq_one])).symm.trans hi⟩

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Index two follows from the element order. -/
theorem indexTwo (size : Nat.card G = 16) (ord : orderOf x = 8) : (zpowers x).index = 2 := by
  have eq := (zpowers x).index_mul_card
  rw [Nat.card_zpowers,ord,size] at eq
  omega

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Data of the outside element, including the two admissibility congruences. -/
theorem admissible [Finite G] (size : Nat.card G = 16) (nc : ¬ IsMulCommutative G)
    (ord : orderOf x = 8) (out : y ∉ zpowers x) :
    ∃ r s : Fin 8, MulAut.conj y x = x^r.val ∧ y^2 = x^s.val ∧
      r.val ≠ 1 ∧ (r.val*r.val)%8 = 1 ∧ (r.val*s.val)%8 = s.val := by
  have idx := indexTwo size ord
  have norm := normal_of_index_eq_two idx
  obtain ⟨τ,sq,o⟩ := outsideElement idx out
  let a : zpowers x := ⟨x,mem_zpowers x⟩
  obtain ⟨r,hr⟩ := residue ord (τ a).property
  obtain ⟨s,hs⟩ := residue ord sq.property
  have act : MulAut.conj y x = x^r.val := (o.act a).trans hr.symm
  have square : y^2 = x^s.val := o.sq.trans hs.symm
  refine ⟨r,s,act,square,?_,?_,?_⟩
  · intro one
    rw [one,pow_one] at act
    obtain ⟨z,hz⟩ := o.moves nc
    obtain ⟨k,hk⟩ := residue ord z.property
    apply hz
    apply Subtype.ext
    rw [← o.act,← hk,map_pow,act]
  · have eq : x^(r.val*r.val) = x^1 := by
      rw [pow_mul,← act,← map_pow,← act,pow_one]
      change MulAut.conj y (MulAut.conj y (a : G)) = a
      rw [o.act,o.act,o.twice]
    rw [pow_eq_pow_iff_modEq,ord] at eq
    exact eq
  · have eq : x^(r.val*s.val) = x^s.val := by
      rw [pow_mul,← act,← map_pow,hs,o.act,o.fixes]
    rw [pow_eq_pow_iff_modEq,ord] at eq
    exact Eq.trans eq (Nat.mod_eq_of_lt s.isLt)

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Changing y to x^c y preserves the action and adds c(1+r) to s. -/
theorem correct {r s c : ℕ} (ord : orderOf x = 8) (out : y ∉ zpowers x)
    (act : MulAut.conj y x = x^r) (square : y^2 = x^s)
    (kill : (c*(1+r)+s)%8 = 0) :
    x^c*y ∉ zpowers x ∧ MulAut.conj (x^c*y) x = x^r ∧ (x^c*y)^2 = x^0 := by
  have mem := (zpowers x).pow_mem (mem_zpowers x) c
  have cross : y * x^c = x^(r*c)*y := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← MulAut.conj_apply,map_pow,act,pow_mul]
  refine ⟨fun h => out (by simpa using (zpowers x).mul_mem ((zpowers x).inv_mem mem) h),?_,?_⟩
  · rw [map_mul,MulAut.mul_apply,act]
    exact fixed.mpr ((Commute.refl x).pow_pow c r)
  · rw [pow_two,mul_assoc,← mul_assoc y,cross,mul_assoc _ y,← pow_two,square,
      ← pow_add,← pow_add,show c+(r*c+s) = c*(1+r)+s by ring]
    rw [pow_eq_pow_mod (c*(1+r)+s) (show x^8 = 1 by rw [← ord,pow_orderOf_eq_one]),kill]

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The four surviving pairs in the same order as the statement. -/
def Listed (r s : ℕ) : Prop :=
  (r = 7 ∧ s = 0) ∨ (r = 7 ∧ s = 4) ∨ (r = 3 ∧ s = 0) ∨ (r = 5 ∧ s = 0)

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Inversion leaves s unchanged. In the other two cases correct the square to one. -/
theorem reduceData [Finite G] (size : Nat.card G = 16) (nc : ¬ IsMulCommutative G)
    (ord : orderOf x = 8) :
    ∃ (y : G) (r s : ℕ), y ∉ zpowers x ∧ MulAut.conj y x = x^r ∧ y^2 = x^s ∧ Listed r s := by
  obtain ⟨y,out⟩ := outside (K := zpowers x) (by rw [Nat.card_zpowers,ord,size]; decide)
  obtain ⟨r,s,act,square,ne,unit,compat⟩ := admissible size nc ord out
  have units : ∀ i : Fin 8, i.val ≠ 1 → (i.val*i.val)%8 = 1 →
      i.val = 7 ∨ i.val = 5 ∨ i.val = 3 := by decide
  rcases units r ne unit with h | h | h
  · rw [h] at act compat
    have choices : s.val = 0 ∨ s.val = 4 := by omega
    exact ⟨y,7,s.val,out,act,square,choices.elim
      (fun z => Or.inl ⟨rfl,z⟩) (fun z => Or.inr (Or.inl ⟨rfl,z⟩))⟩
  · rw [h] at act compat
    -- For s=2t choose c=t, since 3t ≡ -t modulo four.
    have kill : (s.val/2*(1+5)+s.val)%8 = 0 := by omega
    obtain ⟨hy,ha,hq⟩ := correct ord out act square kill
    exact ⟨_,5,0,hy,ha,hq,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  · rw [h] at act compat
    -- Here s=0 or 4, so use c=0 or 1 respectively.
    have kill : (s.val/4*(1+3)+s.val)%8 = 0 := by omega
    obtain ⟨hy,ha,hq⟩ := correct ord out act square kill
    exact ⟨_,3,0,hy,ha,hq,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Coordinates of x^i y^j. -/
abbrev XY := Fin 8 × Fin 2

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The cyclic index-two multiplication rule including the carry when both bits are one. -/
def rule (r s : ℕ) (u v : XY) : XY :=
  if u.2 = 0 then (u.1 + v.1,v.2)
  else if v.2 = 0 then (Fin.ofNat 8 (u.1.val + r*v.1.val),1)
  else (Fin.ofNat 8 (u.1.val + r*v.1.val + s),0)

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Evaluate a normal form at the corrected generators. -/
def evalXY (x y : G) (u : XY) := x^u.1.val * y^u.2.val

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Collect the two words using the action and corrected square. -/
theorem collectXY {r s : ℕ} (ord : orderOf x = 8) (act : MulAut.conj y x = x^r)
    (square : y^2 = x^s) (u v : XY) :
    evalXY x y (rule r s u v) = evalXY x y u * evalXY x y v := by
  have reduce (k : ℕ) : x^(k%8) = x^k := by rw [← ord,pow_mod_orderOf]
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  have cross : y * x^k.val = x^(r*k.val)*y := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← MulAut.conj_apply,map_pow,act,pow_mul]
  fin_cases j
  · change x^((i.val+k.val)%8) * y^l.val =
      x^i.val * y^0 * (x^k.val * y^l.val)
    rw [reduce,pow_add,pow_zero,mul_one,mul_assoc]
  · fin_cases l
    · change x^((i.val+r*k.val)%8) * y^1 = x^i.val * y^1 * (x^k.val * y^0)
      rw [reduce,pow_one,pow_zero,mul_one,mul_assoc,cross,← mul_assoc,← pow_add]
    · change x^((i.val+r*k.val+s)%8) * y^0 = x^i.val * y^1 * (x^k.val * y^1)
      rw [reduce,pow_zero,mul_one,pow_one,mul_assoc,← mul_assoc y,cross,
        mul_assoc _ y,← pow_two,square,← pow_add,← pow_add,add_assoc]

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Equal data yield an isomorphism by sending the model's normal forms to G. -/
theorem recognizeXY [Finite G] [Finite H] {r s : ℕ}
    (size : Nat.card G = 16) (card : Nat.card H = 16) (ord : orderOf x = 8)
    (out : y ∉ zpowers x) (act : MulAut.conj y x = x^r) (square : y^2 = x^s)
    (code : H → XY) (a b : H) (ha : code a = (1,0)) (hb : code b = (0,1))
    (mul : ∀ u v, code (u*v) = rule r s (code u) (code v)) : Nonempty (H ≃* G) := by
  let f : H →* G := MonoidHom.mk' (fun u => evalXY x y (code u)) fun u v => by
    rw [mul,collectXY ord act square]
  have hx : x ∈ f.range := by
    refine ⟨a,?_⟩
    change evalXY x y (code a) = x
    rw [ha]
    simp [evalXY]
  have hy : y ∈ f.range := by
    refine ⟨b,?_⟩
    change evalXY x y (code b) = y
    rw [hb]
    simp [evalXY]
  have sub : zpowers x ≤ f.range := by
    intro z hz
    obtain ⟨k,rfl⟩ := residue ord hz
    exact f.range.pow_mem hx k.val
  apply onto size card f
  apply (eq_top_iff' _).mpr
  intro z
  rcases cosets (indexTwo size ord) out z with hz | ⟨w,hw,rfl⟩
  · exact sub hz
  · exact f.range.mul_mem hy (sub hw)

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The four labels in family (a). -/
def FirstFour (m : Model) : Prop :=
  m = .d8 ∨ m = .q16 ∨ m = .sd16 ∨ m = .m16

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The inherited cyclic-maximal-subgroup theorem, p=2 and n=4. -/
theorem cyclicMaximal16 [Finite G] (size : Nat.card G = 16) (nc : ¬ IsMulCommutative G)
    (has8 : ∃ x : G, orderOf x = 8) :
    ∃! m : Model, FirstFour m ∧ Nonempty (m.carrier ≃* G) := by
  obtain ⟨x,ord⟩ := has8
  obtain ⟨y,r,s,out,act,square,data⟩ := reduceData size nc ord
  have found : ∃ m : Model, FirstFour m ∧ Nonempty (m.carrier ≃* G) := by
    rcases data with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨.d8,by unfold FirstFour; decide,?_⟩
      exact recognizeXY size sizesD8.1 ord out act square (fun u => (u.i,u.j))
        D8.a D8.b rfl rfl (by decide +kernel)
    · refine ⟨.q16,by unfold FirstFour; decide,?_⟩
      exact recognizeXY size sizesQ16.1 ord out act square (fun u => (u.i,u.j))
        Q16.a Q16.b rfl rfl (by decide +kernel)
    · refine ⟨.sd16,by unfold FirstFour; decide,?_⟩
      exact recognizeXY size sizesSD16.1 ord out act square (fun u => (u.i,u.j))
        SD16.a SD16.b rfl rfl (by decide +kernel)
    · refine ⟨.m16,by unfold FirstFour; decide,?_⟩
      exact recognizeXY size sizesM16.1 ord out act square (fun u => (u.i,u.j))
        M16.a M16.b rfl rfl (by decide +kernel)
  obtain ⟨m,hm,⟨e⟩⟩ := found
  refine ⟨m,⟨hm,⟨e⟩⟩,?_⟩
  rintro n ⟨_,⟨f⟩⟩
  by_contra ne
  exact (order16Invariants.2.2 n m ne).false (f.trans e.symm)

-- Step 3: no-element-of-order-8. Use the already certified classification.
/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The other five models, with no conditional subgroup hypothesis. -/
theorem noElementOfOrder8 [Finite G] (size : Nat.card G = 16) (nc : ¬ IsMulCommutative G)
    (no8 : ∀ x : G, orderOf x ≠ 8) :
    ∃! m : Model, Five m ∧ Nonempty (m.carrier ≃* G) :=
  (order16WithoutElementOfOrder8 size nc no8).1

-- Step 4: exactly-once. Combine the two sets of labels, then separate the rows.
/-- grp.pgroups.order-16-list. The five partitions and the nine nonabelian normal forms. -/
abbrev Label := Partition ⊕ Model

/-- grp.pgroups.order-16-list. Underlying type of the listed group. -/
def carrier : Label → Type
  | .inl p => p.carrier
  | .inr m => m.carrier

/-- grp.pgroups.order-16-list. The previously defined group law on each row. -/
instance (l : Label) : Group (carrier l) := by
  cases l <;> unfold carrier <;> infer_instance

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. The list has fourteen labels. -/
theorem fourteen : Nat.card Label = 14 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. All labels are realised by groups of order sixteen. -/
theorem modelSize (l : Label) : Nat.card (carrier l) = 16 := by
  cases l with
  | inl p =>
    cases p <;> unfold carrier Partition.carrier <;>
      rw [Nat.card_eq_fintype_card] <;> decide +kernel
  | inr m => exact (order16Invariants.1 m).1

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. An element of order sixteen generates the whole group. -/
theorem cyclicIfSixteen [Finite G] (size : Nat.card G = 16)
    (ord : orderOf x = 16) : IsMulCommutative G := by
  have cyc : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨x,(zpowers x).eq_top_of_card_eq (by rw [Nat.card_zpowers,ord,size])⟩
  exact IsCyclic.isMulCommutative

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Commutativity separates the two blocks. Use torsion counts and the earlier table within blocks. -/
theorem separate (l k : Label) (e : carrier l ≃* carrier k) : l = k := by
  cases l with
  | inl p =>
    cases k with
    | inl q => exact congrArg Sum.inl (partitionUnique (p := p) (q := q) e)
    | inr n =>
      have ab : IsMulCommutative p.carrier := isMulCommutative_iff.mpr mul_comm
      exact ((order16Invariants.1 n).2.1 (e.isMulCommutative.mp ab)).elim
  | inr m =>
    cases k with
    | inl q =>
      have ab : IsMulCommutative q.carrier := isMulCommutative_iff.mpr mul_comm
      exact ((order16Invariants.1 m).2.1 (e.isMulCommutative.mpr ab)).elim
    | inr n =>
      apply congrArg Sum.inr
      by_contra ne
      exact (order16Invariants.2.2 m n ne).false e

/-- grp.pgroups.order-16-list. Existence and uniqueness of the model, not of the isomorphism. -/
def Classified (G : Type) [Group G] : Prop :=
  ∃! l : Label, Nonempty (G ≃* carrier l)

/-- grp.pgroups.order-16-list.proof-by-largest-element-order. Sort first by commutativity and then by the existence of an element of order eight. -/
theorem byLargestElementOrder (size : Nat.card G = 16) : Classified G := by
  have fin : Finite G := Nat.finite_of_card_ne_zero (by rw [size]; decide)
  have covers : ∃ l : Label, Nonempty (G ≃* carrier l) := by
    by_cases ab : IsMulCommutative G
    · -- abelian
      obtain ⟨p,hp,_⟩ := abelian size
      exact ⟨.inl p,hp⟩
    by_cases full : ∃ x : G, orderOf x = 16
    · obtain ⟨x,hx⟩ := full
      exact (ab (cyclicIfSixteen size hx)).elim
    by_cases eight : ∃ x : G, orderOf x = 8
    · -- element-of-order-8
      obtain ⟨m,⟨_,⟨e⟩⟩,_⟩ := cyclicMaximal16 size ab eight
      exact ⟨.inr m,⟨e.symm⟩⟩
    · -- no-element-of-order-8
      obtain ⟨m,⟨_,⟨e⟩⟩,_⟩ := noElementOfOrder8 size ab (not_exists.mp eight)
      exact ⟨.inr m,⟨e.symm⟩⟩
  -- exactly-once
  obtain ⟨l,⟨e⟩⟩ := covers
  refine ⟨l,⟨e⟩,?_⟩
  rintro k ⟨f⟩
  exact separate k l (f.symm.trans e)

/-- grp.pgroups.order-16-list. Every group of order sixteen occurs exactly once. -/
theorem order16List (size : Nat.card G = 16) : Classified G :=
  byLargestElementOrder size

#print axioms byLargestElementOrder
#print axioms order16List

end Arche.Lessons.PGroups.Order16List
