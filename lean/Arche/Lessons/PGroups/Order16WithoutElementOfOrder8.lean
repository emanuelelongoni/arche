import Mathlib
import Arche.Lessons.PGroups.Order16Models
import Arche.Lessons.PGroups.Order16Invariants

namespace Arche.Lessons.PGroups.Order16WithoutElementOfOrder8

open Arche.Lessons.PGroups.Order16Models Arche.Lessons.PGroups.Order16Invariants
open Subgroup

set_option maxHeartbeats 800000
variable {G H : Type} [Group G] [Group H]

-- Step 1: recognition. Collect a^i b^j t^k, with a,b commuting. The two
-- coordinates of each conjugate and of t² are parameters, not extra relations.
/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Coordinates with the last letter appearing zero or one times. -/
abbrev Coord := Fin 4 × Fin 2 × Fin 2

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Conjugates of a,b and the carry t² in the abelian part. -/
structure Rule where
  p : ℕ
  q : ℕ
  r : ℕ
  u : ℕ
  v : ℕ

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Multiply coordinates by moving t across the second word. -/
def Rule.mul (R : Rule) (x y : Coord) : Coord :=
  let (i,j,k) := x
  let (l,m,n) := y
  if k = 0 then (i+l,j+m,n) else
    (Fin.ofNat 4 (i.val + (R.p*l.val + R.r*m.val) + R.u*n.val),
     Fin.ofNat 2 (j.val + (R.q*l.val + m.val) + R.v*n.val), k+n)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Evaluate the first two letters without reducing exponents. -/
def pair (a b : G) (i j : ℕ) := a ^ i * b ^ j

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Collect commuting powers. -/
theorem pairMul {a b : G} (h : Commute a b) (i j k l : ℕ) :
    pair a b i j * pair a b k l = pair a b (i+k) (j+l) := by
  unfold pair
  rw [pow_add, pow_add, mul_assoc, ← mul_assoc (b ^ j), (h.symm.pow_pow j k).eq]
  simp only [mul_assoc]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Exponentiate a collected pair. -/
theorem pairPow {a b : G} (h : Commute a b) (i j k : ℕ) :
    pair a b i j ^ k = pair a b (i*k) (j*k) := by
  unfold pair
  rw [(h.pow_pow i j).mul_pow, pow_mul, pow_mul]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Evaluation of a normal form. -/
def word (a b t : G) (x : Coord) := pair a b x.1.val x.2.1.val * t ^ x.2.2.val

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The relations imply the coordinate multiplication law in the target. -/
theorem collect (R : Rule) (a b t : G) (ha : a^4 = 1) (hb : b^2 = 1)
    (ab : Commute a b) (ta : MulAut.conj t a = pair a b R.p R.q)
    (tb : MulAut.conj t b = pair a b R.r 1) (tt : t^2 = pair a b R.u R.v)
    (x y : Coord) : word a b t (R.mul x y) = word a b t x * word a b t y := by
  have reduce (i j : ℕ) : pair a b (i%4) (j%2) = pair a b i j := by
    unfold pair
    rw [← pow_eq_pow_mod i ha, ← pow_eq_pow_mod j hb]
  have cross (l m : ℕ) : t * pair a b l m =
      pair a b (R.p*l + R.r*m) (R.q*l + m) * t := by
    have act : MulAut.conj t (pair a b l m) = pair a b (R.p*l + R.r*m) (R.q*l + m) := by
      unfold pair at *
      rw [map_mul, map_pow, map_pow, ta, tb]
      change pair a b R.p R.q ^ l * pair a b R.r 1 ^ m = _
      rw [pairPow ab, pairPow ab, pairMul ab, one_mul]
      rfl
    rw [← act, MulAut.conj_apply, inv_mul_cancel_right]
  obtain ⟨i,j,k⟩ := x
  obtain ⟨l,m,n⟩ := y
  fin_cases k
  · change pair a b ((i.val+l.val)%4) ((j.val+m.val)%2) * t ^ n.val =
      pair a b i.val j.val * t^0 * (pair a b l.val m.val * t^n.val)
    rw [reduce, pow_zero, mul_one, ← mul_assoc, pairMul ab]
  · have carry : t * t ^ n.val = pair a b (R.u*n.val) (R.v*n.val) * t ^ ((1+n.val)%2) := by
      fin_cases n
      · change t * t^0 = pair a b (R.u*0) (R.v*0) * t^1
        simp [pair]
      · change t * t^1 = pair a b (R.u*1) (R.v*1) * t^0
        rw [pow_one, ← pow_two, tt, mul_one, mul_one, pow_zero, mul_one]
    change pair a b ((i.val+(R.p*l.val+R.r*m.val)+R.u*n.val)%4)
      ((j.val+(R.q*l.val+m.val)+R.v*n.val)%2) * t^((1+n.val)%2) =
      pair a b i.val j.val * t^1 * (pair a b l.val m.val * t^n.val)
    rw [reduce, pow_one, mul_assoc, ← mul_assoc t, cross, mul_assoc _ t, carry,
      ← mul_assoc, pairMul ab, ← mul_assoc, pairMul ab]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Build the homomorphism on the given normal forms. -/
def normalMap (R : Rule) (code : H → Coord) (a b t : G) (ha : a^4 = 1) (hb : b^2 = 1)
    (ab : Commute a b) (ta : MulAut.conj t a = pair a b R.p R.q)
    (tb : MulAut.conj t b = pair a b R.r 1) (tt : t^2 = pair a b R.u R.v)
    (mul : ∀ x y, code (x*y) = R.mul (code x) (code y)) : H →* G :=
  MonoidHom.mk' (fun x => word a b t (code x)) fun x y => by
    rw [mul, collect R a b t ha hb ab ta tb tt]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. A subgroup containing the chosen letters is the whole target. -/
def Generates (a b t : G) := ∀ K : Subgroup G, a ∈ K → b ∈ K → t ∈ K → K = ⊤

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The five rows of the earlier table with exponent four. -/
def Five (m : Model) : Prop := m.triple.2.2 = 4

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. A model with the required label and a multiplicative equivalence. -/
def Found (G : Type) [Group G] := ∃ m : Model, Five m ∧ Nonempty (m.carrier ≃* G)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. A surjection on sixteen elements is bijective. -/
theorem onto [Finite H] (size : Nat.card G = 16) (card : Nat.card H = 16)
    (f : H →* G) (gen : f.range = ⊤) : Nonempty (H ≃* G) :=
  ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨fun y => (eq_top_iff' _).mp gen y, card.trans size.symm⟩)⟩

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Inversion of a letter whose fourth power is trivial. -/
theorem cube {a : G} (ha : a^4 = 1) : a⁻¹ = a^3 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ha])

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Split the second exponent j into a central b² power and a b bit. -/
def codeB (x : By4) : Coord := (x.i, Fin.ofNat 2 (x.j.val/2), Fin.ofNat 2 x.j.val)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The normal forms of (c). -/
def codeC (x : Shear) : Coord := (x.i,x.j,x.k)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Mathlib writes sr^i, which is r^(-i)s. -/
def codeD (x : TimesD) : Coord :=
  match x.2 with
  | .r i => (Fin.ofNat 4 i.val, Fin.ofNat 2 x.1.toAdd.val, 0)
  | .sr i => (-Fin.ofNat 4 i.val, Fin.ofNat 2 x.1.toAdd.val, 1)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Mathlib writes BA^i, which is A^(-i)B. -/
def codeQ (x : TimesQ) : Coord :=
  match x.2 with
  | .a i => (Fin.ofNat 4 i.val, Fin.ofNat 2 x.1.toAdd.val, 0)
  | .xa i => (-Fin.ofNat 4 i.val, Fin.ofNat 2 x.1.toAdd.val, 1)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The normal forms of (e). -/
def codeE (x : Central) : Coord := (x.i,x.j,x.k)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Commuting is equivalent to being fixed by conjugation. -/
theorem fixed {t x : G} : MulAut.conj t x = x ↔ Commute t x := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Recognition for By4 by the normal-form map. -/
theorem recognizeBy4 (size : Nat.card G = 16) (a b : G)
    (ha : a^4 = 1) (ht : b^4 = 1) (inv : MulAut.conj b a = a⁻¹)
    (gen : ∀ K : Subgroup G, a ∈ K → b ∈ K → K = ⊤) :
    Nonempty (By4 ≃* G) := by
  have ab : Commute a (b^2) := by
    apply Commute.symm
    apply fixed.mp
    rw [pow_two, map_mul, MulAut.mul_apply, inv, map_inv, inv, inv_inv]
  let f := normalMap ⟨3,0,0,0,1⟩ codeB a (b^2) b ha (by rw [← pow_mul]; exact ht) (by exact ab)
    (by simp [pair, inv, cube ha])
    (by simp [pair, map_pow, show MulAut.conj b b = b from fixed.mpr (Commute.refl b)])
    (by simp [pair]) (by decide +kernel)
  apply onto size sizesBy4.1 f
  apply gen
  · refine ⟨By4.a, ?_⟩
    change a^1 * (b^2)^0 * b^0 = a
    simp
  · refine ⟨By4.b, ?_⟩
    change a^0 * (b^2)^0 * b^1 = b
    simp

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Recognition for Shear by the normal-form map. -/
theorem recognizeShear (size : Nat.card G = 16) (a c d : G)
    (ha : a^4 = 1) (hb : c^2 = 1) (ht : d^2 = 1)
    (ab : Commute a c) (bt : Commute c d) (act : MulAut.conj d a = a*c)
    (gen : Generates a c d) :
    Nonempty (Shear ≃* G) := by
  let f := normalMap ⟨1,1,0,0,0⟩ codeC a c d ha hb ab
    (by simp [pair, act])
    (by simp [pair, fixed.mpr bt.symm])
    (by simp [pair, ht]) (by decide +kernel)
  apply onto size sizesShear.1 f
  apply gen
  · refine ⟨Shear.a, ?_⟩
    change a^1 * c^0 * d^0 = a
    simp
  · refine ⟨Shear.c, ?_⟩
    change a^0 * c^1 * d^0 = c
    simp
  · refine ⟨Shear.d, ?_⟩
    change a^0 * c^0 * d^1 = d
    simp

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Recognition for TimesD by the normal-form map. -/
theorem recognizeTimesD (size : Nat.card G = 16) (u r s : G)
    (hb : u^2 = 1) (ba : Commute u r) (bt : Commute u s)
    (ha : r^4 = 1) (ht : s^2 = 1) (inv : MulAut.conj s r = r⁻¹)
    (gen : Generates u r s) :
    Nonempty (TimesD ≃* G) := by
  let f := normalMap ⟨3,0,0,0,0⟩ codeD r u s ha hb ba.symm
    (by simp [pair, inv, cube ha])
    (by simp [pair, fixed.mpr bt.symm])
    (by simp [pair, ht]) (by decide +kernel)
  apply onto size sizesTimesD.1 f
  apply gen
  · refine ⟨TimesD.u, ?_⟩
    change r^0 * u^1 * s^0 = u
    simp
  · refine ⟨TimesD.r, ?_⟩
    change r^1 * u^0 * s^0 = r
    simp
  · refine ⟨TimesD.s, ?_⟩
    change r^0 * u^0 * s^1 = s
    simp

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Recognition for TimesQ by the normal-form map. -/
theorem recognizeTimesQ (size : Nat.card G = 16) (u A B : G)
    (hb : u^2 = 1) (ba : Commute u A) (bt : Commute u B)
    (ha : A^4 = 1) (ht : B^2 = A^2) (inv : MulAut.conj B A = A⁻¹)
    (gen : Generates u A B) :
    Nonempty (TimesQ ≃* G) := by
  let f := normalMap ⟨3,0,0,2,0⟩ codeQ A u B ha hb ba.symm
    (by simp [pair, inv, cube ha])
    (by simp [pair, fixed.mpr bt.symm])
    (by simp [pair, ht]) (by decide +kernel)
  apply onto size sizesTimesQ.1 f
  apply gen
  · refine ⟨TimesQ.u, ?_⟩
    change A^0 * u^1 * B^0 = u
    simp
  · refine ⟨TimesQ.A, ?_⟩
    change A^1 * u^0 * B^0 = A
    simp
  · refine ⟨TimesQ.B, ?_⟩
    change A^0 * u^0 * B^1 = B
    simp

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Recognition for Central by the normal-form map. -/
theorem recognizeCentral (size : Nat.card G = 16) (w x y : G)
    (ha : w^4 = 1) (hb : x^2 = 1) (ht : y^2 = 1)
    (ab : Commute w x) (atw : Commute w y) (act : y*x = w^2*x*y)
    (gen : Generates w x y) :
    Nonempty (Central ≃* G) := by
  let f := normalMap ⟨1,0,2,0,0⟩ codeE w x y ha hb ab
    (by simp [pair, fixed.mpr atw.symm])
    (by simp [pair, MulAut.conj_apply, act])
    (by simp [pair, ht]) (by decide +kernel)
  apply onto size sizesCentral.1 f
  apply gen
  · refine ⟨Central.w, ?_⟩
    change w^1 * x^0 * y^0 = w
    simp
  · refine ⟨Central.x, ?_⟩
    change w^0 * x^1 * y^0 = x
    simp
  · refine ⟨Central.y, ?_⟩
    change w^0 * x^0 * y^1 = y
    simp

-- Step 2: abelian-subgroup. Specialize the inherited centralizer proof to p = 2.
/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Conjugation on the nonidentity elements of N. There are three of them if N has four elements, as in the use below. -/
def permute (N : Subgroup G) [N.Normal] : G →* Equiv.Perm {x : N // x ≠ 1} where
  toFun g := Equiv.Perm.subtypePerm (MulAut.conjNormal (H := N) g).toEquiv
    (p := fun x => x ≠ 1) (fun x => by
      change MulAut.conjNormal g x ≠ 1 ↔ x ≠ 1
      simp)
  map_one' := by
    ext x
    change 1 * (x.val : G) * (1:G)⁻¹ = x.val
    simp
  map_mul' g h := by
    ext x
    change g*h * (x.val : G) * (g*h)⁻¹ = g * (h * (x.val : G) * h⁻¹) * g⁻¹
    group

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The centralizer is the kernel and its index divides both 16 and 3!. -/
theorem centralizerIndex [Finite G] (size : Nat.card G = 16)
    (N : Subgroup G) [N.Normal] (n : Nat.card N = 4) :
    (centralizer (N : Set G)).index = 1 ∨ (centralizer (N : Set G)).index = 2 := by
  classical
  have ker : (permute N).ker = centralizer (N : Set G) := by
    ext g
    rw [MonoidHom.mem_ker, mem_centralizer_iff]
    constructor
    · intro h x hx
      by_cases he : x = 1
      · simp [he]
      let y : {x : N // x ≠ 1} := ⟨⟨x,hx⟩, fun h => he (congrArg Subtype.val h)⟩
      have eq := congrArg (fun f : Equiv.Perm {x : N // x ≠ 1} => ((f y).val : G)) h
      change g*x*g⁻¹ = x at eq
      exact (mul_inv_eq_iff_eq_mul.mp eq).symm
    · intro h
      apply Equiv.ext
      intro x
      apply Subtype.ext
      apply Subtype.ext
      change g * (x.val : G) * g⁻¹ = x.val
      exact mul_inv_eq_iff_eq_mul.mpr (h _ x.val.property).symm
  have card : Nat.card (Equiv.Perm {x : N // x ≠ 1}) = 6 := by
    let _ := Fintype.ofFinite N
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : N => x = 1),
      Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, n]
    rfl
  rw [← ker, index_ker]
  have dvd := Nat.dvd_gcd (card_range_dvd (permute N)) (permute N).range.card_subgroup_dvd_card
  rw [size, card] at dvd
  exact (Nat.dvd_prime Nat.prime_two).mp dvd

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The inherited order-p-fourth-abelian-subgroup argument for order sixteen. -/
theorem orderFourthAbelian [Finite G] (size : Nat.card G = 16) :
    ∃ A : Subgroup G, Nat.card A = 8 ∧ A.index = 2 ∧ A.Normal ∧ IsMulCommutative A := by
  have nil := (IsPGroup.of_card (p := 2) (n := 4) size).isNilpotent
  obtain ⟨N,n,normal⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card
    (G := G) (n := 4) (by rw [size]; decide)
  let C := centralizer (N : Set G)
  have sub : N ≤ C := by
    have hc := IsPGroup.isMulCommutative_of_card_eq_prime_sq (G := N) (p := 2) n
    intro x hx
    exact mem_centralizer_iff.mpr fun y hy =>
      congrArg Subtype.val (hc.is_comm.comm (⟨y,hy⟩ : N) ⟨x,hx⟩)
  have chooseA : ∃ A : Subgroup G, N ≤ A ∧ A ≤ C ∧ Nat.card A = 8 := by
    rcases centralizerIndex size N n with h | h
    · have cq := N.card_eq_card_quotient_mul_card_subgroup
      rw [size,n] at cq
      obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ N) 2 (by omega)
      let V := zpowers x
      let A := V.comap (QuotientGroup.mk' N)
      refine ⟨A, ?_, by change A ≤ centralizer _; rw [index_eq_one.mp h]; exact le_top, ?_⟩
      · intro y hy
        rw [show A = V.comap (QuotientGroup.mk' N) from rfl, mem_comap,
          QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy]
        exact V.one_mem
      · have card : Nat.card A = Nat.card N * Nat.card V :=
          (Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet N (V : Set (G ⧸ N)))).trans
            (Nat.card_prod _ _)
        rw [card, n, show Nat.card V = 2 from (Nat.card_zpowers x).trans hx]
    · have eq := C.index_mul_card
      change C.index = 2 at h
      rw [h,size] at eq
      exact ⟨C,sub,le_rfl,by omega⟩
  obtain ⟨A,na,ac,card⟩ := chooseA
  have idx : A.index = 2 := by
    have := A.index_mul_card
    rw [card,size] at this
    omega
  refine ⟨A,card,idx,normal_of_index_eq_two idx,?_⟩
  let L := N.subgroupOf A
  have cent : L ≤ center A := by
    intro x hx
    apply mem_center_iff.mpr
    intro y
    exact Subtype.ext (mem_centralizer_iff.mp (ac y.property) x.val hx).symm
  have norm : L.Normal := normal_of_le_center cent
  have lc : Nat.card L = 4 :=
    (Nat.card_congr (subgroupOfEquivOfLe na).toEquiv).trans n
  have cyc : IsCyclic (A ⧸ L) := isCyclic_of_prime_card (p := 2) (by
    have := L.card_eq_card_quotient_mul_card_subgroup
    rw [card, lc] at this
    omega)
  apply (QuotientGroup.mk' L).isMulCommutative_of_isCyclic_of_ker_le_center
  rwa [QuotientGroup.ker_mk']

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Obtain an element outside a proper subgroup by cardinality. -/
theorem outside {K : Subgroup G} (h : Nat.card K ≠ Nat.card G) : ∃ x, x ∉ K := by
  by_contra! all
  exact h (by rw [(eq_top_iff' _).mpr all, card_top])

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The index-two decomposition used in both subgroup arguments. -/
theorem cosets {K : Subgroup G} (idx : K.index = 2) {t : G} (ht : t ∉ K) (x : G) :
    x ∈ K ∨ ∃ y ∈ K, x = t*y := by
  by_cases hx : x ∈ K
  · exact Or.inl hx
  exact Or.inr ⟨t⁻¹*x, (mul_mem_iff_of_index_two idx).mpr (by simp [ht,hx]), by group⟩

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The two-letter basis for the non-elementary case. -/
structure Basis42 (a b : G) : Prop where
  ord : orderOf a = 4
  bit : b^2 = 1
  out : b ∉ zpowers a
  unique : Function.Bijective (fun p : Fin 4 × Fin 2 => a ^ p.1.val * b ^ p.2.val)

variable {D : Type} [CommGroup D]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Reduce any power of a generator of order four to its residue. -/
theorem fourPowers [Finite D] {a x : D} (ord : orderOf a = 4) (hx : x ∈ zpowers a) :
    ∃ i : Fin 4, a ^ i.val = x := by
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hx)
  exact ⟨Fin.ofNat 4 k, (pow_eq_pow_mod k (show a^4 = 1 by rw [← ord, pow_orderOf_eq_one])).symm.trans hk⟩

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Index two supplies all eight words and counting gives uniqueness. -/
theorem basis42 [Finite D] (card : Nat.card D = 8) {a b : D} (ord : orderOf a = 4)
    (bit : b^2 = 1) (out : b ∉ zpowers a) : Basis42 a b := by
  have idx : (zpowers a).index = 2 := by
    have := (zpowers a).index_mul_card
    rw [Nat.card_zpowers,ord,card] at this
    omega
  refine ⟨ord,bit,out,(Nat.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩⟩
  · intro x
    rcases cosets idx out x with hx | ⟨y,hy,rfl⟩
    · obtain ⟨i,rfl⟩ := fourPowers ord hx
      exact ⟨(i,0), by change a^i.val * b^0 = _; simp⟩
    · obtain ⟨i,rfl⟩ := fourPowers ord hy
      exact ⟨(i,1), by change a^i.val * b^1 = _; rw [pow_one,mul_comm]⟩
  · rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,card]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Inherited abelian-order-p-cubed, splitting off an element of largest order. -/
theorem abelianEight [Finite D] (card : Nat.card D = 8) (no8 : ∀ x : D, orderOf x ≠ 8) :
    (∀ x : D, x^2 = 1) ∨ ∃ a b : D, Basis42 a b := by
  have fourth (x : D) : x^4 = 1 := by
    by_contra hn
    have h8 : x^8 = 1 := orderOf_dvd_iff_pow_eq_one.mp (card ▸ orderOf_dvd_natCard x)
    exact no8 x (orderOf_eq_prime_pow (p := 2) (n := 2) hn h8)
  by_cases all : ∀ x : D, x^2 = 1
  · exact Or.inl all
  push Not at all
  obtain ⟨a,ha⟩ := all
  have ord : orderOf a = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) ha (fourth a)
  have idx : (zpowers a).index = 2 := by
    have := (zpowers a).index_mul_card
    rw [Nat.card_zpowers,ord,card] at this
    omega
  obtain ⟨b,hb⟩ := outside (K := zpowers a) (by rw [Nat.card_zpowers,ord,card]; decide)
  have bs : b^2 ∈ zpowers a := by rw [pow_two, mul_mem_iff_of_index_two idx]
  obtain ⟨i,hi⟩ := fourPowers ord bs
  have sq : (a^i.val)^2 = 1 := by rw [hi, ← pow_mul]; exact fourth b
  have poss : b^2 = 1 ∨ b^2 = a^2 := by
    rw [← hi]
    fin_cases i
    · exact Or.inl (pow_zero a)
    · change (a^1)^2 = 1 at sq
      exact (ha (by simpa using sq)).elim
    · exact Or.inr rfl
    · change (a^3)^2 = 1 at sq
      rw [← pow_mul, pow_eq_pow_mod 6 (fourth a)] at sq
      exact (ha sq).elim
  right
  rcases poss with h | h
  · exact ⟨a,b,basis42 card ord h hb⟩
  · refine ⟨a,b*a⁻¹,basis42 card ord ?_ ?_⟩
    · rw [mul_pow,h,inv_pow,mul_inv_cancel]
    · intro bad
      exact hb (by simpa using (zpowers a).mul_mem bad (mem_zpowers a))

-- Step 3: outside-element. Record the data in A and their equations in G.
variable {A : Subgroup G} {t : G} {τ : MulAut A} {s : A}

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Data retained when the outside representative changes. -/
structure Outside (A : Subgroup G) (t : G) (τ : MulAut A) (s : A) : Prop where
  idx : A.index = 2
  out : t ∉ A
  act : ∀ x : A, MulAut.conj t (x : G) = (τ x : G)
  sq : t^2 = (s : G)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Commutation inside the abelian subgroup. -/
theorem inside [IsMulCommutative A] (x y : A) : Commute (x : G) (y : G) :=
  congrArg Subtype.val (IsMulCommutative.is_comm.comm x y)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Fixed points are exactly the letters commuting with t. -/
theorem Outside.comm (o : Outside A t τ s) {x : A} (h : τ x = x) : Commute t (x : G) :=
  fixed.mp (by rw [o.act,h])

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. A and any representative of its other coset generate G. -/
theorem Outside.generate (o : Outside A t τ s) (K : Subgroup G)
    (ht : t ∈ K) (sub : ∀ x : A, (x : G) ∈ K) : K = ⊤ := by
  apply (eq_top_iff' _).mpr
  intro x
  rcases cosets o.idx o.out x with hx | ⟨y,hy,rfl⟩
  · exact sub ⟨x,hx⟩
  · exact K.mul_mem ht (sub ⟨y,hy⟩)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Fact 1. A trivial action would make the two cosets commute. -/
theorem Outside.moves [IsMulCommutative A] (o : Outside A t τ s)
    (nc : ¬ IsMulCommutative G) : ∃ x : A, τ x ≠ x := by
  by_contra! h
  have ct (x : A) := o.comm (h x)
  apply nc
  refine ⟨⟨fun x y => ?_⟩⟩
  rcases cosets o.idx o.out x with hx | ⟨u,hu,rfl⟩ <;>
    rcases cosets o.idx o.out y with hy | ⟨v,hv,rfl⟩
  · exact (inside (⟨x,hx⟩ : A) ⟨y,hy⟩).eq
  · exact ((ct ⟨x,hx⟩).symm.mul_right (inside (⟨x,hx⟩ : A) ⟨v,hv⟩)).eq
  · exact ((ct ⟨y,hy⟩).mul_left (inside (⟨u,hu⟩ : A) ⟨y,hy⟩)).eq
  · exact (((Commute.refl t).mul_right (ct ⟨v,hv⟩)).mul_left
      ((ct ⟨u,hu⟩).symm.mul_right (inside (⟨u,hu⟩ : A) ⟨v,hv⟩))).eq

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Fact 2. Conjugating twice amounts to conjugation by s. -/
theorem Outside.twice [IsMulCommutative A] (o : Outside A t τ s) (x : A) : τ (τ x) = x := by
  apply Subtype.ext
  rw [← o.act, ← o.act, ← MulAut.mul_apply, ← map_mul, ← pow_two, o.sq]
  exact fixed.mpr (inside s x)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Fact 3. Conjugation fixes the square. -/
theorem Outside.fixes (o : Outside A t τ s) : τ s = s := by
  apply Subtype.ext
  rw [← o.act, ← o.sq]
  exact fixed.mpr ((Commute.refl t).pow_right 2)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Fact 4. The square formula (tx)² = s τ(x) x. -/
theorem Outside.squareFormula [IsMulCommutative A] (o : Outside A t τ s) (x : A) :
    (t * (x : G))^2 = ((s * τ x * x : A) : G) := by
  rw [coe_mul, coe_mul, (inside s (τ x)).eq, ← o.act, ← o.sq, MulAut.conj_apply, pow_two, pow_two]
  group

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Fact 4. The new representative stays outside and induces the same action. -/
theorem Outside.replace [IsMulCommutative A] (o : Outside A t τ s) (x : A) {v : A}
    (h : s * τ x * x = v) : Outside A (t * (x : G)) τ v where
  idx := o.idx
  out := by rw [mul_mem_iff_of_index_two o.idx]; simp [o.out,x.property]
  act y := by
    rw [map_mul,MulAut.mul_apply,fixed.mpr (inside x y),o.act]
  sq := by rw [o.squareFormula,h]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Construct the action and square from an element outside A. -/
theorem outsideElement [A.Normal] (idx : A.index = 2) (ht : t ∉ A) :
    ∃ (τ : MulAut A) (s : A), Outside A t τ s := by
  have h : t^2 ∈ A := by rw [pow_two,mul_mem_iff_of_index_two idx]
  exact ⟨MulAut.conjNormal t,⟨t^2,h⟩,idx,ht,fun x => MulAut.conjNormal_apply t x,rfl⟩

-- Step 4: elementary-abelian-case. Write c,b,d for e₁,e₂,e₃.
open scoped IsMulCommutative

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Choose a moved d, then c=dτ(d), and a fixed b outside their four-group. -/
theorem elementaryBasis [Finite D] (card : Nat.card D = 8) (sq : ∀ x : D, x^2 = 1)
    (f : MulAut D) (moves : ∃ x, f x ≠ x) (twice : ∀ x, f (f x) = x) :
    ∃ c b d : D, f c = c ∧ f b = b ∧ f d = c*d ∧
      (∀ K : Subgroup D, c ∈ K → b ∈ K → d ∈ K → K = ⊤) ∧
      (∀ x, f x = x → x = 1 ∨ x = c ∨ x = b ∨ x = c*b) := by
  obtain ⟨d,hd⟩ := moves
  have cancel (x : D) : x*x = 1 := by rw [← pow_two,sq]
  have delta (x : D) : f (x*f x) = x*f x := by rw [map_mul,twice,mul_comm]
  have recover (x : D) : x*f x*x = f x := by
    rw [mul_right_comm,cancel,one_mul]
  let c := d*f d
  have fc : f c = c := delta d
  have fd : f d = c*d := (recover d).symm
  have c1 : c ≠ 1 := fun h => hd (by rw [fd,h,one_mul])
  have d1 : d ≠ 1 := fun h => hd (by rw [h,map_one])
  have cd : c ≠ d := fun h => hd (by rw [← h,fc])
  have swap : f (c*d) = d := by rw [← fd,twice]
  have moved : c*d ≠ d := by rw [← fd]; exact hd
  have nd : c*d ≠ 1 := by rw [← fd]; simpa using d1
  have nc : c*d ≠ c := fun h => cd (by rw [← swap,h,fc])
  obtain ⟨V,hc,hdv,le⟩ := four sq c d
  have num : ({1,c,d,c*d} : Set D).ncard = 4 :=
    Set.ncard_eq_four.mpr ⟨1,c,d,c*d,Ne.symm c1,Ne.symm d1,Ne.symm nd,cd,
      Ne.symm nc,Ne.symm moved,rfl⟩
  have vs : ({1,c,d,c*d} : Set D) = (V : Set D) := by
    apply Set.eq_of_subset_of_ncard_le _ (num.symm ▸ le : (V : Set D).ncard ≤ _)
    rintro x (rfl | rfl | rfl | rfl)
    · exact V.one_mem
    · exact hc
    · exact hdv
    · exact V.mul_mem hc hdv
  have v4 : Nat.card V = 4 := by change (V : Set D).ncard = 4; rwa [← vs]
  have fixedV (x : D) (hx : x ∈ V) (fx : f x = x) : x = 1 ∨ x = c := by
    change x ∈ (V : Set D) at hx
    rw [← vs] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hd fx).elim
    · exact (moved (fx.symm.trans swap)).elim
  obtain ⟨y,hy⟩ := outside (K := V) (by rw [v4,card]; decide)
  have pick : ∃ b : D, f b = b ∧ b ∉ V := by
    by_cases fy : f y = y
    · exact ⟨y,fy,hy⟩
    by_cases eq : y*f y = c
    · refine ⟨y*d,?_,fun h => hy ?_⟩
      · have yy : f y = c*y := by rw [← eq,recover]
        rw [map_mul,yy,fd,mul_mul_mul_comm,cancel,one_mul]
      · simpa only [mul_assoc,cancel,mul_one] using V.mul_mem h hdv
    · refine ⟨y*f y,delta y,fun h => ?_⟩
      rcases fixedV _ h (delta y) with one | same
      · exact fy (by rw [← recover y,one,one_mul])
      · exact eq same
  obtain ⟨b,fb,hb⟩ := pick
  have idx : V.index = 2 := by
    have := V.index_mul_card
    rw [v4,card] at this
    omega
  -- The four elements of V and the four in bV give unique binary coordinates.
  let coords := fun p : Fin 2 × Fin 2 × Fin 2 =>
    c ^ p.1.val * b ^ p.2.1.val * d ^ p.2.2.val
  have rep (z : D) (hz : z ∈ V) : ∃ i j : Fin 2, c^i.val * d^j.val = z := by
    change z ∈ (V : Set D) at hz
    rw [← vs] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨0,0,by simp⟩
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
    · exact ⟨1,1,by simp⟩
  have unique : Function.Bijective coords := by
    apply (Nat.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,by simp [card]⟩
    intro x
    rcases cosets idx hb x with hx | ⟨z,hz,rfl⟩
    · obtain ⟨i,j,rfl⟩ := rep x hx
      exact ⟨(i,0,j),by simp [coords]⟩
    · obtain ⟨i,j,rfl⟩ := rep z hz
      exact ⟨(i,1,j),by simp [coords,mul_comm,mul_left_comm]⟩
  refine ⟨c,b,d,fc,fb,fd,?_,?_⟩
  · intro K h1 h2 h3
    apply (eq_top_iff' _).mpr
    intro x
    obtain ⟨p,rfl⟩ := unique.surjective x
    exact K.mul_mem (K.mul_mem (K.pow_mem h1 p.1.val) (K.pow_mem h2 p.2.1.val))
      (K.pow_mem h3 p.2.2.val)
  · intro x fx
    rcases cosets idx hb x with hx | ⟨z,hz,rfl⟩
    · exact (fixedV x hx fx).imp_right Or.inl
    · rw [map_mul,fb] at fx
      rcases fixedV z hz (mul_left_cancel fx) with rfl | rfl
      · simp
      · exact Or.inr (Or.inr (Or.inr (mul_comm _ _)))

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Lift generation of A to generation of G. -/
theorem Outside.extend (o : Outside A t τ s) {c b d : A}
    (gen : ∀ K : Subgroup A, c ∈ K → b ∈ K → d ∈ K → K = ⊤)
    (K : Subgroup G) (ht : t ∈ K) (hc : (c : G) ∈ K) (hb : (b : G) ∈ K)
    (hd : (d : G) ∈ K) : K = ⊤ :=
  o.generate K ht ((eq_top_iff' _).mp (gen (K.comap A.subtype) hc hb hd))

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The elementary case with square one, using u=b, r=dt and reflection t. -/
theorem elementaryD (size : Nat.card G = 16) [IsMulCommutative A]
    (sq : ∀ x : A, x^2 = 1) (o : Outside A t τ 1) (c b d : A)
    (fb : τ b = b) (fd : τ d = c*d)
    (gen : ∀ K : Subgroup A, c ∈ K → b ∈ K → d ∈ K → K = ⊤) : Found G := by
  have two (x : A) : (x : G)^2 = 1 := by rw [← coe_pow,sq]; rfl
  have tt : t^2 = 1 := o.sq
  have td : t * (d : G) = (c : G) * d * t :=
    mul_inv_eq_iff_eq_mul.mp ((o.act d).trans (congrArg Subtype.val fd))
  have rr : ((d : G)*t)^2 = c := by
    rw [pow_two,mul_assoc,← mul_assoc t,td,mul_assoc _ t,← pow_two,tt,mul_one,
      ← mul_assoc,(inside d c).eq,mul_assoc,← pow_two,two,mul_one]
  refine ⟨.timesd,rfl,recognizeTimesD size b ((d : G)*t) t (two b)
    ((inside b d).mul_right (o.comm fb).symm) (o.comm fb).symm ?_ tt ?_ ?_⟩
  · rw [show 4 = 2*2 from rfl,pow_mul,rr,two]
  · rw [MulAut.conj_apply,mul_assoc t, mul_assoc (d : G),mul_inv_cancel,mul_one,
      mul_inv_rev,inv_eq_of_mul_eq_one_right ((pow_two t).symm.trans tt),
      inv_eq_of_mul_eq_one_right ((pow_two (d : G)).symm.trans (two d))]
  · intro K hb hr ht
    apply o.extend gen K ht _ hb
    · simpa using K.mul_mem hr (K.inv_mem ht)
    · rw [← rr]
      exact K.pow_mem hr 2

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The elementary case with square b, using a=t, c=e₁ and d=e₃. -/
theorem elementaryC (size : Nat.card G = 16) [IsMulCommutative A]
    (sq : ∀ x : A, x^2 = 1) (o : Outside A t τ s) (c d : A)
    (fc : τ c = c) (fd : τ d = c*d)
    (gen : ∀ K : Subgroup A, c ∈ K → s ∈ K → d ∈ K → K = ⊤) : Found G := by
  have two (x : A) : (x : G)^2 = 1 := by rw [← coe_pow,sq]; rfl
  refine ⟨.shear,rfl,recognizeShear size t c d ?_ (two c) (two d)
    (o.comm fc) (inside c d) ?_ ?_⟩
  · rw [show 4 = 2*2 from rfl,pow_mul,o.sq,two]
  · have td : t * (d : G) = (c : G) * d * t :=
      mul_inv_eq_iff_eq_mul.mp ((o.act d).trans (congrArg Subtype.val fd))
    rw [MulAut.conj_apply,inv_eq_of_mul_eq_one_right ((pow_two (d : G)).symm.trans (two d)),
      mul_assoc,td,← mul_assoc,← mul_assoc,(inside d c).eq,mul_assoc (c : G) (d : G),
      ← pow_two,two,mul_one,(o.comm fc).eq]
  · intro K ht hc hd
    exact o.extend gen K ht hc (o.sq ▸ K.pow_mem ht 2) hd

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Reduce the four fixed squares by changing t or changing the second basis vector. -/
theorem elementaryCase [Finite G] (size : Nat.card G = 16) (nc : ¬ IsMulCommutative G)
    [IsMulCommutative A] (card : Nat.card A = 8) (sq : ∀ x : A, x^2 = 1)
    (o : Outside A t τ s) : Found G := by
  obtain ⟨c,b,d,fc,fb,fd,gen,fix⟩ := elementaryBasis card sq τ (o.moves nc) o.twice
  rcases fix s o.fixes with h | h | h | h <;> subst s
  · exact elementaryD size sq o c b d fb fd gen
  · have h : c * τ d * d = 1 := by
      rw [fd,← mul_assoc,← pow_two,sq,one_mul,← pow_two,sq]
    exact elementaryD size sq (o.replace d h) c b d fb fd gen
  · exact elementaryC size sq o c d fc fd gen
  · apply elementaryC size sq o c d fc fd
    intro K hc hcb hd
    exact gen K hc (by simpa using K.mul_mem (K.inv_mem hc) hcb) hd

-- Step 5: actions-on-c4-c2. Separate the eight words by their squares.
variable {a b : D}

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The fourth power of the first letter. -/
theorem Basis42.fourth (B : Basis42 a b) : a^4 = 1 := by rw [← B.ord,pow_orderOf_eq_one]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Its square is nontrivial. -/
theorem Basis42.nontriv (B : Basis42 a b) : a^2 ≠ 1 := by
  rw [Ne,← orderOf_dvd_iff_pow_eq_one,B.ord]
  decide

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Its square is an involution. -/
theorem Basis42.square (B : Basis42 a b) : (a^2)^2 = 1 := by rw [← pow_mul]; exact B.fourth

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The second generator is outside the cyclic subgroup. -/
theorem Basis42.bne (B : Basis42 a b) : b ≠ 1 := fun h =>
  B.out (h.symm ▸ (zpowers a).one_mem)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Membership of the eight words according to their square. -/
theorem Basis42.words (B : Basis42 a b) (x : D) :
    ((x = 1 ∨ x = a^2 ∨ x = b ∨ x = a^2*b) ∧ x^2 = 1) ∨
    ((x = a ∨ x = a⁻¹ ∨ x = a*b ∨ x = a⁻¹*b) ∧ x^2 = a^2) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := B.unique.surjective x
  have inv : (a⁻¹)^2 = a^2 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right ((pow_two (a^2)).symm.trans B.square)
  have last : (a^3)^2 = a^2 := by rw [← cube B.fourth,inv]
  fin_cases i <;> fin_cases j <;>
    simp [mul_pow,B.bit,B.square,last,cube B.fourth]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Replacing b by a²b preserves the basis. -/
theorem Basis42.changeB [Finite D] (B : Basis42 a b) (card : Nat.card D = 8) :
    Basis42 a (a^2*b) := by
  apply basis42 card B.ord (by rw [mul_pow,B.square,B.bit,one_mul])
  intro bad
  have h := (zpowers a).mul_mem ((zpowers a).inv_mem ((zpowers a).pow_mem (mem_zpowers a) 2)) bad
  exact B.out (by simpa using h)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Replacing a by ab preserves the basis because b and ab recover a. -/
theorem Basis42.changeA [Finite D] (B : Basis42 a b) (card : Nat.card D = 8) :
    Basis42 (a*b) b := by
  have same : (a*b)^2 = a^2 := by rw [mul_pow,B.bit,mul_one]
  have ord : orderOf (a*b) = 4 := orderOf_eq_prime_pow (p := 2) (n := 1)
    (same ▸ B.nontriv) (by change (a*b)^4 = 1; rw [show 4 = 2*2 from rfl,pow_mul,same,B.square])
  apply basis42 card ord B.bit
  intro bad
  let K := zpowers (a*b)
  have ha : a ∈ K := by simpa using K.mul_mem (mem_zpowers (a*b)) (K.inv_mem bad)
  have top : K = ⊤ := by
    apply (eq_top_iff' _).mpr
    intro x
    obtain ⟨p,rfl⟩ := B.unique.surjective x
    exact K.mul_mem (K.pow_mem ha _) (K.pow_mem bad _)
  have num : Nat.card K = 4 := (Nat.card_zpowers _).trans ord
  rw [top,card_top,card] at num
  contradiction

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The three reduced actions, in the order I, II, III. -/
def Forms (f : MulAut D) (a b : D) : Prop :=
  (f a = a⁻¹ ∧ f b = b) ∨ (f a = a ∧ f b = a^2*b) ∨ (f a = a*b ∧ f b = b)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Work through the eight rows and change generators in rows four and seven. -/
theorem actions42 [Finite D] (card : Nat.card D = 8) (B : Basis42 a b)
    (f : MulAut D) (moves : ∃ x, f x ≠ x) (twice : ∀ x, f (f x) = x) :
    ∃ a' b', Basis42 a' b' ∧ Forms f a' b' := by
  have possA : (f a = a ∨ f a = a⁻¹ ∨ f a = a*b ∨ f a = a⁻¹*b) ∧ (f a)^2 = a^2 := by
    rcases B.words (f a) with h | h
    · exact (B.nontriv (f.injective (by rw [map_pow,h.2,map_one]))).elim
    · exact h
  have fs : f (a^2) = a^2 := by rw [map_pow,possA.2]
  have possB : f b = b ∨ f b = a^2*b := by
    rcases B.words (f b) with h | h
    · rcases h.1 with h | h | h | h
      · exact (B.bne (f.injective (by rw [h,map_one]))).elim
      · have : b = a^2 := f.injective (h.trans fs.symm)
        exact (B.out (this.symm ▸ (zpowers a).pow_mem (mem_zpowers a) 2)).elim
      · exact Or.inl h
      · exact Or.inr h
    · exact (B.nontriv (by rw [← h.2,← map_pow,B.bit,map_one])).elim
  rcases possA.1 with h | h | h | h <;> rcases possB with k | k
  · obtain ⟨x,hx⟩ := moves
    obtain ⟨p,rfl⟩ := B.unique.surjective x
    exact (hx (by rw [map_mul,map_pow,map_pow,h,k])).elim
  · exact ⟨a,b,B,Or.inr (Or.inl ⟨h,k⟩)⟩
  · exact ⟨a,b,B,Or.inl ⟨h,k⟩⟩
  · refine ⟨a*b,b,B.changeA card,Or.inr (Or.inl ⟨?_,?_⟩)⟩
    · rw [map_mul,h,k,← mul_assoc,pow_two,inv_mul_cancel_left]
    · rw [mul_pow,B.bit,mul_one,k]
  · exact ⟨a,b,B,Or.inr (Or.inr ⟨h,k⟩)⟩
  · have eq := twice a
    rw [h,map_mul,h,k,mul_mul_mul_comm,← pow_two b,B.bit,mul_one] at eq
    exact (B.nontriv (mul_left_cancel (eq.trans (mul_one a).symm))).elim
  · refine ⟨a,a^2*b,B.changeB card,Or.inr (Or.inr ⟨?_,?_⟩)⟩
    · rw [h,cube B.fourth,← mul_assoc,← pow_succ']
    · rw [map_mul,fs,k]
  · have eq := twice a
    have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_right ((pow_two b).symm.trans B.bit)
    rw [h,map_mul,map_inv,h,k,mul_inv_rev,ib,inv_inv,mul_comm b a,
      mul_mul_mul_comm,← pow_two b,B.bit,mul_one] at eq
    exact (B.nontriv (mul_left_cancel (eq.trans (mul_one a).symm))).elim

-- Step 6: squares-on-c4-c2. Work in A for the fixed points and in G for recognition.
section
variable [IsMulCommutative A] {a b : A}

omit [IsMulCommutative A] in
/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Generate A by the basis and adjoin the outside letter. -/
theorem Outside.basisGen (o : Outside A t τ s) (B : Basis42 a b) :
    Generates (a : G) b t := by
  intro K ha hb ht
  apply o.generate K ht
  intro x
  obtain ⟨⟨i,j⟩,rfl⟩ := B.unique.surjective x
  exact K.mul_mem (K.pow_mem ha i.val) (K.pow_mem hb j.val)

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Lift the order-four relation. -/
theorem fourthG (B : Basis42 a b) : (a : G)^4 = 1 := by rw [← coe_pow,B.fourth]; rfl

omit [IsMulCommutative A] in
/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Lift the involution relation. -/
theorem bitG (B : Basis42 a b) : (b : G)^2 = 1 := by rw [← coe_pow,B.bit]; rfl

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Form I with s=b, including the renamed b. -/
theorem inversionB (size : Nat.card G = 16) (B : Basis42 a b)
    (o : Outside A t τ b) (fa : τ a = a⁻¹) : Found G := by
  refine ⟨.by4,rfl,recognizeBy4 size a t (fourthG B) ?_ ?_ ?_⟩
  · rw [show 4 = 2*2 from rfl,pow_mul,o.sq,bitG B]
  · rw [o.act,fa,coe_inv]
  · intro K ha ht
    exact o.basisGen B K ha (o.sq ▸ K.pow_mem ht 2) ht

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Form I acts by inversion. The four possible squares give three cases. -/
theorem formI [Finite G] (size : Nat.card G = 16) (card : Nat.card A = 8)
    (B : Basis42 a b) (o : Outside A t τ s) (fa : τ a = a⁻¹) (fb : τ b = b) :
    Found G := by
  have inv (x : A) : τ x = x⁻¹ := by
    obtain ⟨⟨i,j⟩,rfl⟩ := B.unique.surjective x
    have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_right ((pow_two b).symm.trans B.bit)
    dsimp
    rw [map_mul,map_pow,map_pow,fa,fb,mul_inv_rev,← inv_pow,← inv_pow,ib,mul_comm]
  have small : s^2 = 1 := by
    have eq := (inv s).symm.trans o.fixes
    rw [pow_two,← inv_mul_cancel s,eq]
  have options : s = 1 ∨ s = a^2 ∨ s = b ∨ s = a^2*b := by
    rcases B.words s with h | h
    · exact h.1
    · exact (B.nontriv (h.2.symm.trans small)).elim
  have ta : MulAut.conj t (a : G) = (a : G)⁻¹ := by rw [o.act,fa,coe_inv]
  have gen : Generates (b : G) a t := fun K hb ha ht => o.basisGen B K ha hb ht
  rcases options with h | h | h | h <;> subst s
  · exact ⟨.timesd,rfl,recognizeTimesD size b a t (bitG B) (inside b a)
      (o.comm fb).symm (fourthG B) o.sq ta gen⟩
  · exact ⟨.timesq,rfl,recognizeTimesQ size b a t (bitG B) (inside b a)
      (o.comm fb).symm (fourthG B) (by rw [o.sq,coe_pow]) ta gen⟩
  · exact inversionB size B o fa
  · exact inversionB size (B.changeB card) o fa

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Form II with square one, using w=a, x=b and y=t. -/
theorem centralCase (size : Nat.card G = 16) (B : Basis42 a b)
    (o : Outside A t τ 1) (fa : τ a = a) (fb : τ b = a^2*b) : Found G := by
  refine ⟨.central,rfl,recognizeCentral size a b t (fourthG B) (bitG B) o.sq
    (inside a b) (o.comm fa).symm ?_ (o.basisGen B)⟩
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← MulAut.conj_apply,o.act,fb,coe_mul,coe_pow]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Form II fixes exactly the powers of a. Exclude odd powers before replacing t by tb. -/
theorem formII (size : Nat.card G = 16) (no8 : ∀ x : G, orderOf x ≠ 8)
    (B : Basis42 a b) (o : Outside A t τ s) (fa : τ a = a) (fb : τ b = a^2*b) :
    Found G := by
  have fixedPow : ∃ i : Fin 4, s = a^i.val := by
    obtain ⟨⟨i,j⟩,h⟩ := B.unique.surjective s
    change a^i.val * b^j.val = s at h
    fin_cases j
    · exact ⟨i,by simpa using h.symm⟩
    · change a^i.val * b^1 = s at h
      rw [pow_one] at h
      have eq := o.fixes
      rw [← h,map_mul,map_pow,fa,fb] at eq
      exact (B.nontriv (mul_right_cancel ((mul_left_cancel eq).trans (one_mul b).symm))).elim
  obtain ⟨i,hi⟩ := fixedPow
  have s4 : s^4 = 1 := by rw [hi,← pow_mul,Nat.mul_comm,pow_mul,B.fourth,one_pow]
  have s2 : s^2 = 1 := by
    by_contra hn
    apply no8 t
    apply orderOf_eq_prime_pow (p := 2) (n := 2)
    · change t^4 ≠ 1
      rw [show 4 = 2*2 from rfl,pow_mul,o.sq,← coe_pow]
      exact fun he => hn (Subtype.ext he)
    · change t^8 = 1
      rw [show 8 = 2*4 from rfl,pow_mul,o.sq,← coe_pow,s4]; rfl
  have options : s = 1 ∨ s = a^2 := by
    rw [hi] at s2 ⊢
    fin_cases i
    · exact Or.inl (pow_zero a)
    · exact (B.nontriv (by simpa using s2)).elim
    · exact Or.inr rfl
    · change (a^3)^2 = 1 at s2
      rw [← pow_mul,pow_eq_pow_mod 6 B.fourth] at s2
      exact (B.nontriv s2).elim
  clear hi
  rcases options with h | h <;> subst s
  · exact centralCase size B o fa fb
  · have eq : a^2 * τ b * b = 1 := by
      rw [fb,← mul_assoc,← pow_two,B.square,one_mul,← pow_two,B.bit]
    exact centralCase size B (o.replace b eq) fa fb

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Form III with square one, using a, c=b and d=t. -/
theorem shearCase (size : Nat.card G = 16) (B : Basis42 a b) (o : Outside A t τ 1)
    (fa : τ a = a*b) (fb : τ b = b) : Found G := by
  refine ⟨.shear,rfl,recognizeShear size a b t (fourthG B) (bitG B) o.sq
    (inside a b) (o.comm fb).symm ?_ (o.basisGen B)⟩
  rw [o.act,fa,coe_mul]

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Form III with square b. The letters t,a now satisfy the relations of (b). -/
theorem reversedCase (size : Nat.card G = 16) (B : Basis42 a b) (o : Outside A t τ b)
    (fa : τ a = a*b) : Found G := by
  have t4 : t^4 = 1 := by rw [show 4 = 2*2 from rfl,pow_mul,o.sq,bitG B]
  have ta : t * (a : G) = (a : G)*b*t := by
    apply mul_inv_eq_iff_eq_mul.mp
    rw [← MulAut.conj_apply,o.act,fa,coe_mul]
  have eq : (b : G) * MulAut.conj (a : G) t = t := by
    rw [MulAut.conj_apply,← mul_assoc,← mul_assoc,(inside b a).eq,← ta,mul_inv_cancel_right]
  refine ⟨.by4,rfl,recognizeBy4 size t a t4 (fourthG B) ?_ ?_⟩
  · rw [← inv_mul_eq_iff_eq_mul.mpr eq.symm]
    have ib : (b : G)⁻¹ = b := inv_eq_of_mul_eq_one_right ((pow_two _).symm.trans (bitG B))
    rw [ib,← o.sq,cube t4,← pow_succ]
  · intro K ht ha
    exact o.basisGen B K ha (o.sq ▸ K.pow_mem ht 2) ht

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Form III fixes the words with even a-exponent. Multiplying t by a toggles a²b. -/
theorem formIII (size : Nat.card G = 16) (B : Basis42 a b) (o : Outside A t τ s)
    (fa : τ a = a*b) (fb : τ b = b) : Found G := by
  have options : s = 1 ∨ s = a^2 ∨ s = b ∨ s = a^2*b := by
    rcases B.words s with h | h
    · exact h.1
    have eq := o.fixes
    have bad : τ a ≠ a := fun e => B.bne (mul_left_cancel (fa.symm.trans (e.trans (mul_one a).symm)))
    rcases h.1 with h | h | h | h
    · exact (bad (by rwa [h] at eq)).elim
    · rw [h,map_inv,inv_inj] at eq
      exact (bad eq).elim
    · rw [h,map_mul,fb] at eq
      exact (bad (mul_right_cancel eq)).elim
    · rw [h,map_mul,map_inv,fb] at eq
      exact (bad (inv_injective (mul_right_cancel eq))).elim
  have shift : τ a * a = a^2*b := by rw [fa,mul_right_comm,← pow_two]
  rcases options with h | h | h | h <;> subst s
  · exact shearCase size B o fa fb
  · have eq : a^2 * τ a * a = b := by
      rw [mul_assoc,shift,← mul_assoc,← pow_two,B.square,one_mul]
    exact reversedCase size B (o.replace a eq) fa
  · exact reversedCase size B o fa
  · have eq : a^2*b * τ a * a = 1 := by
      rw [mul_assoc,shift,← pow_two,mul_pow,B.square,B.bit,one_mul]
    exact shearCase size B (o.replace a eq) fa fb

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Dispatch the three reduced actions to the six final cases. -/
theorem squares42 [Finite G] (size : Nat.card G = 16) (no8 : ∀ x : G, orderOf x ≠ 8)
    (card : Nat.card A = 8) (B : Basis42 a b) (o : Outside A t τ s)
    (forms : Forms τ a b) : Found G := by
  rcases forms with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact formI size card B o ha hb
  · exact formII size no8 B o ha hb
  · exact formIII size B o ha hb

end

-- Step 7: exactly-one. Use the earlier table only for separation and the converse.
/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The exponent-four labels are exactly the five models (b) through (e). -/
theorem fiveLabels (m : Model) : Five m ↔
    m = .by4 ∨ m = .shear ∨ m = .timesd ∨ m = .timesq ∨ m = .central := by
  unfold Five
  cases m <;> decide

/-- grp.pgroups.order-16-without-element-of-order-8. The forward assertion and the converse for each of the five labels. -/
def Conclusion (G : Type) [Group G] : Prop :=
  (∃! m : Model, Five m ∧ Nonempty (m.carrier ≃* G)) ∧
  ∀ m : Model, Five m → Nat.card m.carrier = 16 ∧ ¬ IsMulCommutative m.carrier ∧
    ∀ x : m.carrier, orderOf x ≠ 8

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. Separation by the previous table, and the exponent-four converse. -/
theorem exactlyOne (existence : Found G) : Conclusion G := by
  obtain ⟨tab,_,sep⟩ := order16Invariants
  obtain ⟨m,hm,⟨e⟩⟩ := existence
  constructor
  · refine ⟨m,⟨hm,⟨e⟩⟩,?_⟩
    rintro n ⟨_,⟨f⟩⟩
    by_contra ne
    exact (sep n m ne).false (f.trans e.symm)
  · intro n hn
    obtain ⟨card,nc,triple,_⟩ := tab n
    have exp : Monoid.exponent n.carrier = 4 :=
      (congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) triple).trans hn
    refine ⟨card,nc,fun x hx => ?_⟩
    have dvd := Monoid.order_dvd_exponent x
    rw [exp,hx] at dvd
    exact (by decide : ¬ 8 ∣ 4) dvd

/-- grp.pgroups.order-16-without-element-of-order-8.proof-act-on-an-abelian-subgroup-of-index-2. The full argument, acting on an abelian subgroup of index two. -/
theorem actOnAbelianSubgroup [Finite G] (size : Nat.card G = 16)
    (nc : ¬ IsMulCommutative G) (no8 : ∀ x : G, orderOf x ≠ 8) : Conclusion G := by
  -- recognition is used at the leaves of the elementary and C₄ × C₂ splits.
  -- abelian-subgroup
  obtain ⟨A,card,idx,normal,comm⟩ := orderFourthAbelian size
  have shape := abelianEight (D := A) card (fun x => by rw [← orderOf_coe]; exact no8 x)
  -- outside-element
  obtain ⟨t,ht⟩ := outside (K := A) (by rw [card,size]; decide)
  obtain ⟨τ,s,o⟩ := outsideElement idx ht
  have existence : Found G := by
    rcases shape with sq | ⟨a,b,B⟩
    · -- elementary-abelian-case
      exact elementaryCase size nc card sq o
    · -- actions-on-c4-c2
      obtain ⟨a',b',B',forms⟩ := actions42 card B τ (o.moves nc) o.twice
      -- squares-on-c4-c2
      exact squares42 size no8 card B' o forms
  -- exactly-one
  exact exactlyOne existence

/-- grp.pgroups.order-16-without-element-of-order-8. Classification with no further subgroup or action hypotheses. -/
theorem order16WithoutElementOfOrder8 [Finite G] (size : Nat.card G = 16)
    (nc : ¬ IsMulCommutative G) (no8 : ∀ x : G, orderOf x ≠ 8) : Conclusion G :=
  actOnAbelianSubgroup size nc no8

/-- The order criterion in the statement applies also to abelian groups. -/
theorem classificationAndFourthPowers [Finite G] (size : Nat.card G = 16) :
    (¬ IsMulCommutative G → (∀ x : G, orderOf x ≠ 8) → Conclusion G) ∧
    ((∀ x : G, orderOf x ≠ 8 ∧ orderOf x ≠ 16) ↔ ∀ x : G, x^4 = 1) := by
  refine ⟨order16WithoutElementOfOrder8 size, ?_, ?_⟩
  · intro h x
    have d := orderOf_dvd_natCard x
    rw [size] at d
    have small : ∀ k : ℕ, k ∣ 16 → k ≠ 8 → k ≠ 16 → k ∣ 4 := by
      intro k hk
      have := Nat.le_of_dvd (by decide : 0 < 16) hk
      interval_cases k <;> norm_num at *
    exact orderOf_dvd_iff_pow_eq_one.mp (small _ d (h x).1 (h x).2)
  · intro h x
    have := Nat.le_of_dvd (by decide : 0 < 4) (orderOf_dvd_iff_pow_eq_one.mpr (h x))
    omega

#print axioms classificationAndFourthPowers
#print axioms actOnAbelianSubgroup
#print axioms order16WithoutElementOfOrder8

end Arche.Lessons.PGroups.Order16WithoutElementOfOrder8
