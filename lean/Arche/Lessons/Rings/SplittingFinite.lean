import Mathlib

namespace Arche.RingSplitting.FiniteFamily
noncomputable section
open Finset
variable {R : Type*} [Ring R] {n m : ℕ}

def piece (e : R) : Ideal R where
  carrier := {x | ∃ r, r * e = x}
  zero_mem' := ⟨0, zero_mul _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y, add_mul ..⟩
  smul_mem' := by
    rintro x _ ⟨y,rfl⟩
    exact ⟨x*y, mul_assoc ..⟩

def Direct (I : Fin n → Ideal R) :=
  (∀ i, (I i).IsTwoSided) ∧ ∀ r : R, ∃! x : Fin n → R, (∀ i, x i ∈ I i) ∧ ∑ i, x i = r

structure Frame (e : Fin n → R) : Prop where
  central : ∀ i r, e i * r = r * e i
  idem : ∀ i, e i * e i = e i
  orth : ∀ i j, i ≠ j → e i * e j = 0
  total : ∑ i, e i = 1

variable {e : Fin n → R}

-- Step 1. Recover a component by multiplying the sum.
theorem read (h : Frame e) (x : Fin n → R) (hx : ∀ i, x i ∈ piece (e i)) (j : Fin n) :
    (∑ i, x i) * e j = x j := by
  rw [sum_mul, sum_eq_single j]
  · obtain ⟨a,ha⟩ := hx j
    rw [← ha, mul_assoc, h.idem]
  · intro i _ ne
    obtain ⟨a,ha⟩ := hx i
    rw [← ha, mul_assoc, h.orth i j ne, mul_zero]
  · simp

theorem forward (h : Frame e) : Direct (fun i => piece (e i)) := by
  constructor
  · intro i
    constructor
    rintro _ s ⟨r,rfl⟩
    exact ⟨r*s, by rw [mul_assoc, mul_assoc, h.central]⟩
  · intro r
    refine ⟨fun i => r * e i, ⟨fun i => ⟨r,rfl⟩, by rw [← mul_sum,h.total,mul_one]⟩, ?_⟩
    rintro x ⟨hx,rfl⟩
    exact funext fun i => (read h x hx i).symm

-- Step 2. Uniqueness applied to the two products of 1's components with r
-- gives centrality directly, and comparison with a singleton gives mixed vanishing.
theorem backward {I : Fin n → Ideal R} (d : Direct I) :
    ∃ e, Frame e ∧ (fun i => piece (e i)) = I := by
  obtain ⟨u,⟨hu,s⟩,_⟩ := d.2 1
  have uniq (r : R) (x : Fin n → R) (hx : ∀ i, x i ∈ I i) (sx : ∑ i, x i = r) :
      x = fun i => r * u i :=
    (d.2 r).unique ⟨hx,sx⟩ ⟨fun i => Ideal.mul_mem_left _ _ (hu i), by rw [← mul_sum,s,mul_one]⟩
  have single (i : Fin n) (r : R) (hr : r ∈ I i) (j : Fin n) :
      r * u j = if j = i then r else 0 := by
    symm
    apply congrFun (uniq r (fun k => if k = i then r else 0) ?_ (by simp)) j
    intro k
    split
    · subst k; exact hr
    · exact zero_mem _
  refine ⟨u, ⟨?_, fun i => by simpa using single i _ (hu i) i,
    fun i j ne => by simpa [Ne.symm ne] using single i _ (hu i) j, s⟩, ?_⟩
  · intro i r
    have := d.1
    exact congrFun (uniq r (fun k => u k * r) (fun k => Ideal.mul_mem_right _ _ (hu k))
      (by rw [← sum_mul,s,one_mul])) i
  · funext i
    ext x
    constructor
    · rintro ⟨a,rfl⟩; exact Ideal.mul_mem_left _ _ (hu i)
    · intro hx; exact ⟨x, by simpa using single i x hx i⟩

-- Step 3. The generator is the unique component of 1.
def families (R : Type*) [Ring R] (n : ℕ) :
    {e : Fin n → R // Frame e} ≃ {I : Fin n → Ideal R // Direct I} :=
  Equiv.ofBijective (fun e => ⟨_, forward e.property⟩) (by
    constructor
    · rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
      have eq' : (fun i => piece (a i)) = fun i => piece (b i) := congrArg Subtype.val eq
      apply Subtype.ext
      exact ((forward ha).2 1).unique ⟨fun i => ⟨1,one_mul _⟩,ha.total⟩
        ⟨fun i => by rw [eq']; exact ⟨1,one_mul _⟩,hb.total⟩
    · rintro ⟨I,d⟩
      obtain ⟨a,ha,eq⟩ := backward d
      exact ⟨⟨a,ha⟩,Subtype.ext eq⟩)

-- Step 4. Ideal multiplication and addition are inherited.
@[instance_reducible] def unital (a : R) (ha : a*a=a) (c : ∀ r, a*r=r*a) :
    Ring (piece a) where
  __ : NonUnitalRing (piece a) := inferInstance
  one := ⟨a,1,one_mul _⟩
  mul_one := by rintro ⟨_,r,rfl⟩; exact Subtype.ext (show r*a*a=r*a by rw [mul_assoc,ha])
  one_mul := by rintro ⟨_,r,rfl⟩; exact Subtype.ext (show a*(r*a)=r*a by rw [c,mul_assoc,ha])

def assemble (h : Frame e) : R ≃+* (∀ i, piece (e i)) where
  toFun r i := ⟨r*e i,r,rfl⟩
  invFun x := ∑ i, (x i).val
  left_inv r := by change ∑ i, r*e i = r; rw [← mul_sum,h.total,mul_one]
  right_inv x := funext fun i => Subtype.ext (read h _ (fun j => (x j).property) i)
  map_add' r s := funext fun i => Subtype.ext (add_mul r s (e i))
  map_mul' r s := by
    funext i
    apply Subtype.ext
    change r*s*e i = r*e i*(s*e i)
    rw [mul_assoc, mul_assoc, h.central, mul_assoc, h.idem]

theorem orthogonalFamily (R : Type*) [Ring R] (n : ℕ) :
    (∃ p : {a : Fin n → R // Frame a} ≃ {I : Fin n → Ideal R // Direct I},
      ∀ a i, (p a).val i = piece (a.val i)) ∧
    (∀ I : Fin n → Ideal R, Direct I → ∀ u : Fin n → R, (∀ i, u i ∈ I i) →
      ∑ i, u i = 1 → Frame u ∧ (fun i => piece (u i)) = I) ∧
    ∀ a : Fin n → R, Frame a → Direct (fun i => piece (a i)) ∧
      (∀ i, Nonempty (Ring (piece (a i))) ∧ a i ∈ piece (a i) ∧
        ∀ x ∈ piece (a i), x*a i=x ∧ a i*x=x) ∧
      ∃ p : R ≃+* (∀ i, piece (a i)), (∀ r i, (p r i).val = r*a i) ∧
        (∀ x, p.symm x = ∑ i, (x i).val) ∧ (∀ i, (p 1 i).val = a i) :=
  by
    refine ⟨⟨families R n,fun _ _ => rfl⟩, ?_, fun a (h : Frame a) => ⟨forward h,?_,
      assemble h,fun _ _ => rfl,fun _ => rfl,fun _ => one_mul _⟩⟩
    · intro I d u hu s
      obtain ⟨v,hv,rfl⟩ := backward d
      have eq : u=v := (d.2 1).unique ⟨hu,s⟩ ⟨fun _ => ⟨1,one_mul _⟩,hv.total⟩
      subst u
      exact ⟨hv,rfl⟩
    · intro i
      refine ⟨⟨unital _ (h.idem i) (h.central i)⟩,⟨1,one_mul _⟩,?_⟩
      rintro _ ⟨r,rfl⟩
      have t : r*a i*a i=r*a i := by rw [mul_assoc,h.idem]
      exact ⟨t,(h.central i _).trans t⟩

section Local
variable {A : Type*} [CommRing A]

def TrivialIdem (A : Type*) [Mul A] [Zero A] [One A] :=
  ∀ x : A, x*x=x → x=0 ∨ x=1

-- Step 1. Cancel whichever factor is invertible.
theorem cancel [IsLocalRing A] : TrivialIdem A := by
  intro x hx
  have z : x*(1-x)=0 := by rw [mul_sub,mul_one,hx,sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self x with u|u
  · exact Or.inr (sub_eq_zero.mp (u.mul_right_eq_zero.mp z)).symm
  · exact Or.inl (u.mul_left_eq_zero.mp z)

-- Step 2. Encode the distinct choices by Boolean functions.
theorem localIdempotents (B : Fin n → Type*) [∀ i, CommRing (B i)] [∀ i, IsLocalRing (B i)] :
    (∀ (C : Type*) [CommRing C] [IsLocalRing C], (0 : C) ≠ 1 ∧ TrivialIdem C) ∧
    (∀ x : ∀ i, B i, x*x=x ↔ ∀ i, x i=0 ∨ x i=1) ∧
    Nat.card {x : ∀ i, B i // x*x=x} = 2^n := by
  classical
  have test (x : ∀ i, B i) : x*x=x ↔ ∀ i, x i=0 ∨ x i=1 := by
    refine ⟨fun h i => cancel _ (congrFun h i), fun h => funext fun i => ?_⟩
    change x i*x i=x i
    rcases h i with z|z <;> simp [z]
  refine ⟨fun _ _ _ => ⟨zero_ne_one,cancel⟩, test, ?_⟩
  let p : {x : ∀ i, B i // x*x=x} ≃ (Fin n → Bool) :=
    { toFun := fun x i => decide (x.val i = 1)
      invFun := fun b => ⟨fun i => if b i then 1 else 0, (test _).mpr (by intro i; split <;> simp)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        rcases (test _).mp x.property i with h|h <;> simp [h]
      right_inv := by intro b; funext i; cases h : b i <;> simp [h] }
  rw [Nat.card_congr p,Nat.card_fun]
  simp

-- Finite-local, steps 1–3. Apply the compact semigroup lemma with discrete
-- topology to implement the cited finite semigroup lemma on positive powers.
theorem finiteLocal (A : Type*) [CommRing A] [Finite A] [Nontrivial A] :
    List.TFAE [IsLocalRing A, TrivialIdem A, ∀ a : A, IsUnit a ∨ IsNilpotent a] := by
  tfae_have 1 → 2 := fun _ => cancel
  tfae_have 2 → 3 := by
    intro h a
    let : TopologicalSpace A := ⊥
    let : DiscreteTopology A := ⟨rfl⟩
    let P : Set A := {x | ∃ k : ℕ, 0 < k ∧ a^k=x}
    obtain ⟨_,⟨k,hk,rfl⟩,idp⟩ := exists_idempotent_in_compact_subsemigroup
      (fun _ => continuous_of_discreteTopology) P ⟨_,1,by decide,rfl⟩
      (Set.toFinite P).isCompact (by
        rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
        exact ⟨i+j,by omega,pow_add ..⟩)
    rcases h _ idp with z|o
    · exact Or.inr ⟨k,z⟩
    · cases k with
      | zero => omega
      | succ k => exact Or.inl ⟨⟨a,a^k, (pow_succ' a k).symm.trans o,
          (pow_succ a k).symm.trans o⟩,rfl⟩
  tfae_have 3 → 1 := fun h => IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    fun a => (h a).imp_right IsNilpotent.isUnit_one_sub
  tfae_finish

-- Witness, steps 1 and 2. Domain cancellation and the pair 3, -2.
theorem integers : TrivialIdem ℤ ∧ ¬ IsLocalRing ℤ := by
  constructor
  · intro x h
    have z : x*(1-x)=0 := by rw [mul_sub,mul_one,h,sub_self]
    exact (mul_eq_zero.mp z).imp_right fun t => (sub_eq_zero.mp t).symm
  · intro h
    have t := IsLocalRing.isUnit_or_isUnit_one_sub_self (3 : ℤ)
    norm_num [Int.isUnit_iff] at t
end Local


-- Sequence example. The forward shift has image precisely the tail ideal.
abbrev Seq₂ := ℕ → ZMod 2
def tailId (k : ℕ) : Seq₂ := fun i => if k ≤ i then 1 else 0
def shift (k : ℕ) (x : Seq₂) : Seq₂ := fun i => if k ≤ i then x (i-k) else 0

def tailIso (k : ℕ) : Seq₂ ≃+* piece (tailId k) where
  toFun x := ⟨shift k x,shift k x,by
    funext i; simp [tailId,shift]; omega⟩
  invFun x i := x.val (i+k)
  left_inv x := by ext i; simp [shift]
  right_inv := by
    rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    funext i
    by_cases h : k ≤ i
    · simp [shift,h,Nat.sub_add_cancel h]
    · simp [shift,h,tailId]
  map_mul' x y := by
    apply Subtype.ext
    change shift k (x*y) = shift k x * shift k y
    funext i; simp [shift]; omega
  map_add' x y := by
    apply Subtype.ext
    change shift k (x+y) = shift k x + shift k y
    funext i; simp [shift]; split <;> simp

-- The distinct spikes inject ℕ into the product's idempotents.
theorem sequences (B : Fin n → Type*) [∀ i, CommRing (B i)] [∀ i, IsLocalRing (B i)] :
    (∀ k, ∃ p : Seq₂ ≃+* piece (tailId k), (p 1).val = tailId k) ∧
    ¬ Nonempty (Seq₂ ≃+* (∀ i, B i)) := by
  refine ⟨fun k => ⟨tailIso k,by change shift k 1 = _; rfl⟩, ?_⟩
  rintro ⟨p⟩
  let d (j : ℕ) : Seq₂ := fun i => if i=j then 1 else 0
  let f (j : ℕ) : {x : ∀ i, B i // x*x=x} :=
    ⟨p (d j),by rw [← map_mul]; congr 1; funext i; simp [d]⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : d i = d j := p.injective (congrArg Subtype.val h)
    by_contra ne
    simpa [d,ne] using congrFun eq i
  have pos := (localIdempotents.{_,0} B).2.2.symm ▸ (show 0 < 2^n by positivity)
  have := Nat.finite_of_card_ne_zero (ne_of_gt pos)
  have : Finite ℕ := Finite.of_injective f inj
  exact (not_finite ℕ)

section Comm
variable {A : Type*} [CommRing A]

def UnitOn (I : Ideal A) (u : A) := u ∈ I ∧ ∀ x ∈ I, x*u=x

@[instance_reducible] def internal (I : Ideal A) (u : A) (h : UnitOn I u) : CommRing I where
  __ : NonUnitalCommRing I := inferInstance
  one := ⟨u,h.1⟩
  mul_one x := Subtype.ext (h.2 _ x.property)
  one_mul x := Subtype.ext ((mul_comm u x.val).trans (h.2 _ x.property))

def LocalIdeal (I : Ideal A) : Prop :=
  ∃ u, ∃ h : UnitOn I u, letI := internal I u h; IsLocalRing I

theorem unitPiece {u : A} (hu : u*u=u) : UnitOn (piece u) u := by
  refine ⟨⟨1,one_mul _⟩,?_⟩
  rintro _ ⟨r,rfl⟩
  rw [mul_assoc,hu]

-- Uniqueness step 1. The local identity is necessarily the component of 1.
theorem localTest {u : A} (hu : u*u=u) (l : LocalIdeal (piece u)) :
    u ≠ 0 ∧ ∀ x ∈ piece u, x*x=x → x=0 ∨ x=u := by
  obtain ⟨v,hv,loc⟩ := l
  let := internal _ v hv
  have eq : u=v := (hv.2 u (unitPiece hu).1).symm.trans
    ((mul_comm u v).trans ((unitPiece hu).2 v hv.1))
  constructor
  · intro z
    exact one_ne_zero (α := piece u) (Subtype.ext (eq.symm.trans z))
  · intro x hx h
    rcases cancel (⟨x,hx⟩ : piece u) (Subtype.ext h) with t|t
    · exact Or.inl (congrArg Subtype.val t)
    · exact Or.inr ((congrArg Subtype.val t).trans eq.symm)

-- Steps 2–3. One nonzero entry per row. Transposition gives the columns.
theorem row {a : Fin m → A} {b : Fin n → A} (ha : Frame a) (hb : Frame b)
    (la : ∀ i, LocalIdeal (piece (a i))) (i : Fin m) :
    (∃! j, a i*b j ≠ 0) ∧ ∀ j, a i*b j ≠ 0 → a i*b j = a i := by
  obtain ⟨nz,test⟩ := localTest (ha.idem i) (la i)
  have same (j) (ne : a i*b j ≠ 0) : a i*b j=a i :=
    (test _ ⟨b j,mul_comm ..⟩ (by rw [mul_mul_mul_comm,ha.idem,hb.idem])).resolve_left ne
  refine ⟨?_,same⟩
  have ex : ∃ j, a i*b j ≠ 0 := by
    by_contra! h
    apply nz
    calc
      a i = ∑ j, a i*b j := by rw [← mul_sum,hb.total,mul_one]
      _ = 0 := sum_eq_zero fun j _ => h j
  obtain ⟨j,hj⟩ := ex
  refine ⟨j,hj,fun k hk => ?_⟩
  by_contra ne
  apply nz
  calc
    a i = (a i*b k)*b j := by rw [same k hk,same j hj]
    _ = 0 := by rw [mul_assoc,hb.orth _ _ ne,mul_zero]

-- Step 4. A bijection of the two Fin types is the requested permutation.
theorem finiteUnique {I : Fin m → Ideal A} {J : Fin n → Ideal A}
    (d : Direct I) (t : Direct J) (l : ∀ i, LocalIdeal (I i)) (q : ∀ j, LocalIdeal (J j)) :
    m=n ∧ ∃ p : Fin m ≃ Fin n, ∀ i, I i = J (p i) := by
  obtain ⟨a,ha,rfl⟩ := backward d
  obtain ⟨b,hb,rfl⟩ := backward t
  choose f hf using fun i => (row ha hb l i).1.exists
  choose g hg using fun j => (row hb ha q j).1.exists
  let p : Fin m ≃ Fin n :=
    ⟨f,g,fun i => (row hb ha q (f i)).1.unique (hg _) (by rw [mul_comm]; exact hf i),
      fun j => (row ha hb l (g j)).1.unique (hf _) (by rw [mul_comm]; exact hg j)⟩
  refine ⟨Fin.equiv_iff_eq.mp ⟨p⟩,p,fun i => congrArg piece ?_⟩
  exact ((row ha hb l i).2 _ (hf i)).symm.trans ((mul_comm ..).trans
    ((row hb ha q (f i)).2 i (by rw [mul_comm]; exact hf i)))

-- Finite product. Induct inside A on the size of Au. This keeps the
-- ambient multiplication visible throughout the two recursive calls.
structure Parts (u : A) (a : Fin n → A) : Prop where
  total : ∑ i, a i = u
  inside : ∀ i, a i*u=a i
  idem : ∀ i, a i*a i=a i
  orth : ∀ i j, i ≠ j → a i*a j=0
  loc : ∀ i, LocalIdeal (piece (a i))

-- Step 3. If x belongs to Au then all ambient multiples belong to Au,
-- since (ru)x=rx. Thus the ideal generated there is exactly Ax.
theorem nested {u x : A} (h : x*u=x) : piece x ≤ piece u := by
  rintro _ ⟨r,rfl⟩
  exact ⟨r*x,by rw [mul_assoc,h]⟩

-- Step 4. Concatenate the components. Cross terms vanish.
theorem joinParts {u v : A} {a : Fin m → A} {b : Fin n → A}
    (p : Parts u a) (q : Parts v b) (z : u*v=0) :
    Parts (u+v) (Fin.append a b) := by
  have cross (x y : A) (h : x*u=x) (g : y*v=y) : x*y=0 := by
    calc
      x*y = x*u*(y*v) := by rw [h,g]
      _ = 0 := by rw [mul_mul_mul_comm,z,mul_zero]
  constructor
  · simp [Fin.sum_univ_add,p.total,q.total]
  · intro i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left,mul_add,p.inside,← q.total,mul_sum]
      exact add_eq_left.mpr (sum_eq_zero fun j _ => cross _ _ (p.inside i) (q.inside j))
    | right i =>
      rw [Fin.append_right,mul_add,q.inside,← p.total,mul_sum]
      exact add_eq_right.mpr (sum_eq_zero fun j _ => (mul_comm ..).trans
        (cross _ _ (p.inside j) (q.inside i)))
  · intro i
    induction i using Fin.addCases <;> simp [p.idem,q.idem]
  · intro i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.append_left]; exact fun ne => p.orth i j (ne ∘ congrArg _)
      | right j => simp only [Fin.append_left,Fin.append_right]; exact fun _ => cross _ _ (p.inside i) (q.inside j)
    | right i =>
      induction j using Fin.addCases with
      | left j => simp only [Fin.append_left,Fin.append_right]; exact fun _ => (mul_comm ..).trans (cross _ _ (p.inside j) (q.inside i))
      | right j => simp only [Fin.append_right]; exact fun ne => q.orth i j (ne ∘ congrArg _)
  · intro i
    induction i using Fin.addCases <;> simp [p.loc,q.loc]

theorem decompose [Finite A] (u : A) (hu : u*u=u) : ∃ n, ∃ a : Fin n → A, Parts u a := by
  classical
  let size (x : A) := (piece x : Set A).ncard
  induction hk : size u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    -- Step 1. Empty and singleton decompositions.
    by_cases zero : u=0
    · exact ⟨0,Fin.elim0,by constructor <;> simp [zero]⟩
    by_cases l : LocalIdeal (piece u)
    · exact ⟨1,fun _ => u,⟨by simp,fun _ => hu,fun _ => hu,
        fun i j ne => (ne (Subsingleton.elim i j)).elim,fun _ => l⟩⟩
    -- Step 2. Split u by a nontrivial idempotent inside Au.
    let U := unitPiece hu
    let inst := internal _ u U
    have nz : (1 : piece u) ≠ 0 := fun h => zero (congrArg Subtype.val h)
    have nt : Nontrivial (piece u) := ⟨1,0,nz⟩
    have bad : ¬ TrivialIdem (piece u) := fun h =>
      l ⟨u,U,((finiteLocal (piece u)).out 2 1).mp h⟩
    unfold TrivialIdem at bad
    push Not at bad
    obtain ⟨x,hx,h0,h1⟩ := bad
    let v := x.val
    have vv : v*v=v := congrArg Subtype.val hx
    have vu : v*u=v := U.2 _ x.property
    have w : (u-v)*u=u-v := by rw [sub_mul,hu,vu]
    have z : v*(u-v)=0 := by rw [mul_sub,vu,vv,sub_self]
    have ww : (u-v)*(u-v)=u-v := by rw [mul_sub,w,mul_comm _ v,z,sub_zero]
    -- Strict containment measures the drop instead of multiplying cardinalities.
    have smaller (y : A) (hy : y*u=y) (yy : y*y=y) (ne : y ≠ u) : size y < k := by
      rw [← hk]
      refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
      refine ⟨nested hy,fun h => ne ?_⟩
      exact ((mul_comm u y).trans hy).symm.trans ((unitPiece yy).2 u (h U.1))
    obtain ⟨m,a,p⟩ := ih _ (smaller v vu vv (fun eq => h1 (Subtype.ext eq))) v vv rfl
    obtain ⟨n,b,q⟩ := ih _ (smaller _ w ww (fun eq => h0 (Subtype.ext
      (show v=0 from sub_eq_self.mp eq)))) _ ww rfl
    exact ⟨m+n,Fin.append a b,by simpa using joinParts p q z⟩

-- Step 5. Apply the family isomorphism to the resulting ideals.
theorem finiteProduct (A : Type*) [CommRing A] [Finite A] :
    ∃ n, ∃ I : Fin n → Ideal A, Direct I ∧ (∀ i, LocalIdeal (I i)) ∧
      Nonempty (A ≃+* (∀ i, I i)) ∧ (n=0 ↔ (1:A)=0) := by
  obtain ⟨n,a,p⟩ := decompose (1:A) (one_mul _)
  have h : Frame a := ⟨fun _ _ => mul_comm ..,p.idem,p.orth,p.total⟩
  refine ⟨n,_,forward h,p.loc,⟨assemble h⟩,?_⟩
  constructor
  · intro eq; subst n; simpa using p.total.symm
  · intro eq
    by_contra ne
    let i : Fin n := ⟨0,Nat.pos_of_ne_zero ne⟩
    exact (localTest (p.idem i) (p.loc i)).1 (by simpa [eq] using (p.inside i).symm)
end Comm

namespace Four
open Polynomial
abbrev F := ZMod 2
abbrev D := AdjoinRoot (X^2 : F[X])
abbrev K := AdjoinRoot (X^2+X+1 : F[X])
abbrev P := F × F

-- Step 1. The quadratic power basis counts the two coefficients.
theorem quadCard {f : F[X]} (deg : f.natDegree=2) : Nat.card (AdjoinRoot f)=4 := by
  have ne : f ≠ 0 := by intro h; simp [h] at deg
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux ne).equivFun.toEquiv,Nat.card_fun]
  simp [deg,F,Nat.card_eq_fintype_card,ZMod.card]

theorem degK : (X^2+X+1 : F[X]).natDegree=2 := by compute_degree!
theorem degD : (X^2 : F[X]).natDegree=2 := by simp

-- Step 3. In characteristic two any third element completes the table.
theorem four [Nontrivial R] [CharP R 2] (c : Nat.card R=4) {a : R}
    (h : a ≠ 0) (g : a ≠ 1) (x : R) : x=0 ∨ x=1 ∨ x=a ∨ x=1+a := by
  have nz : 1+a ≠ 0 := by
    intro e
    exact g (add_left_cancel (e.trans (CharTwo.add_self_eq_zero 1).symm))
  let t : Fin 4 → R := ![0,1,a,1+a]
  have inj : Function.Injective t := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [t,h,g,nz,Ne.symm h,Ne.symm g,Ne.symm nz]
  have fin : Finite R := Nat.finite_of_card_ne_zero (by omega)
  have bij := (Nat.bijective_iff_injective_and_card t).mpr ⟨inj,by simp [c]⟩
  obtain ⟨i,rfl⟩ := bij.2 x
  fin_cases i <;> simp [t]

theorem third (c : Nat.card R=4) : ∃ a : R, a ≠ 0 ∧ a ≠ 1 := by
  by_contra! h
  have le := Nat.card_le_card_of_surjective (fun b : Bool => if b then (1:R) else 0)
    (by intro x; by_cases z : x=0; exact ⟨false,z.symm⟩; exact ⟨true,(h x z).symm⟩)
  simp [c] at le

-- Step 4. Evaluation is the coefficient map on linear representatives.
theorem evaluate {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]
    (c : Nat.card A=4) {a : A} (h : a ≠ 0) (g : a ≠ 1)
    {f : F[X]} (deg : f.natDegree=2)
    (root : eval₂ (ZMod.castHom (dvd_refl 2) A) a f = 0) :
    Nonempty (AdjoinRoot f ≃+* A) := by
  have fin := Nat.finite_of_card_ne_zero (show Nat.card (AdjoinRoot f) ≠ 0 by rw [quadCard deg]; decide)
  let p := AdjoinRoot.lift _ a root
  refine ⟨RingEquiv.ofBijective p ((Nat.bijective_iff_surjective_and_card p).mpr
    ⟨?_,(quadCard deg).trans c.symm⟩)⟩
  have r : p (AdjoinRoot.root f)=a := AdjoinRoot.lift_root root
  intro x
  rcases four c h g x with rfl|rfl|rfl|rfl
  · exact ⟨0,map_zero p⟩
  · exact ⟨1,map_one p⟩
  · exact ⟨_,r⟩
  · exact ⟨1+AdjoinRoot.root f,by rw [map_add,map_one,r]⟩

-- Idempotent case. The two projections give the product. Count each
-- ideal directly using the four entries rather than factoring the size.
theorem pairCase {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]
    (c : Nat.card A=4) {a : A} (h : a ≠ 0) (g : a ≠ 1) (aa : a*a=a) :
    Nonempty (P ≃+* A) := by
  let b := 1-a
  have ab : a*b=0 := by unfold b; rw [mul_sub,mul_one,aa,sub_self]
  have bb : b*b=b := by unfold b at *; rw [sub_mul,one_mul,ab,sub_zero]
  have two (x : A) (z : x ≠ 0) (o : x ≠ 1) (xx : x*x=x) :
      Nonempty (F ≃+* piece x) := by
    let inst := internal _ x (unitPiece xx)
    let f (t : Bool) : piece x := if t then 1 else 0
    have bij : Function.Bijective f := by
      constructor
      · have nz : (1:piece x) ≠ 0 := fun e => z (congrArg Subtype.val e)
        intro i j
        cases i <;> cases j <;> simp [f,nz,Ne.symm nz]
      · rintro ⟨_,r,rfl⟩
        rcases four c z o r with rfl|rfl|rfl|rfl
        · exact ⟨false,Subtype.ext (zero_mul x).symm⟩
        · exact ⟨true,Subtype.ext (one_mul x).symm⟩
        · exact ⟨true,Subtype.ext xx.symm⟩
        · exact ⟨false,Subtype.ext (show 0=(1+x)*x by rw [add_mul,one_mul,xx,CharTwo.add_self_eq_zero])⟩
    let ft := Fintype.ofEquiv Bool (Equiv.ofBijective f bij)
    exact ⟨ZMod.ringEquivOfPrime _ Nat.prime_two (by
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_of_bijective f bij]; simp)⟩
  obtain ⟨u⟩ := two a h g aa
  obtain ⟨v⟩ := two b (sub_ne_zero.mpr (Ne.symm g)) (fun e => h (sub_eq_self.mp e)) bb
  let p : A ≃+* piece a × piece b :=
    { toFun := fun r => (⟨r*a,r,rfl⟩,⟨r*b,r,rfl⟩)
      invFun := fun t => t.1.val+t.2.val
      left_inv := fun r => show r*a+r*b=r by unfold b; ring
      right_inv := by
        rintro ⟨⟨_,r,rfl⟩,⟨_,s,rfl⟩⟩
        apply Prod.ext <;> apply Subtype.ext
        · change (r*a+s*b)*a=r*a
          rw [add_mul,mul_assoc,aa,mul_assoc,mul_comm b a,ab,mul_zero,add_zero]
        · change (r*a+s*b)*b=s*b
          rw [add_mul,mul_assoc,ab,mul_zero,zero_add,mul_assoc,bb]
      map_add' := fun r s => Prod.ext (Subtype.ext (add_mul r s a)) (Subtype.ext (add_mul r s b))
      map_mul' := by
        intro r s
        apply Prod.ext <;> apply Subtype.ext
        · change r*s*a=r*a*(s*a); rw [mul_mul_mul_comm r a,aa]
        · change r*s*b=r*b*(s*b); rw [mul_mul_mul_comm r b,bb] }
  exact ⟨(RingEquiv.prodCongr u v).trans p.symm⟩

theorem exhaustive (c : Nat.card R=4) :
    Nonempty (ZMod 4 ≃+* R) ∨ Nonempty (D ≃+* R) ∨ Nonempty (K ≃+* R) ∨ Nonempty (P ≃+* R) := by
  classical
  have fin : Finite R := Nat.finite_of_card_ne_zero (by omega)
  let ft := Fintype.ofFinite R
  have nt : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card,c]; decide)
  -- Step 2. Additive order and the canonical map from Z/4.
  have dvd := addOrderOf_dvd_natCard (1:R)
  rw [c] at dvd
  have ne : addOrderOf (1:R) ≠ 1 := fun e => one_ne_zero (AddMonoid.addOrderOf_eq_one_iff.mp e)
  have cp := CharP.addOrderOf_one R
  have cases' : addOrderOf (1:R)=4 ∨ addOrderOf (1:R)=2 := by
    have bound := Nat.le_of_dvd (by decide : 0<4) dvd
    interval_cases x : addOrderOf (1:R) <;> simp_all
  rcases cases' with h|h
  · rw [h] at cp
    exact Or.inl ⟨(ZMod.ringEquiv R (by rw [← Nat.card_eq_fintype_card,c]))⟩
  rw [h] at cp
  obtain ⟨a,z,o⟩ := third c
  -- Step 3. Establish commutativity before using polynomial evaluation.
  have comm (x y : R) : x*y=y*x := by
    rcases four c z o x with rfl|rfl|rfl|rfl <;>
      rcases four c z o y with rfl|rfl|rfl|rfl <;> simp [add_mul,mul_add]
  let cr : CommRing R := { ‹Ring R› with mul_comm := comm }
  right
  -- Step 4. The four squares, including the translated generator.
  have dual (b : R) (bz : b ≠ 0) (bo : b ≠ 1) (bb : b*b=0) : Nonempty (D ≃+* R) :=
    evaluate c bz bo degD (by simp [pow_two,bb])
  rcases four c z o (a*a) with aa|aa|aa|aa
  · exact Or.inl (dual a z o aa)
  · left
    apply dual (1+a)
    · exact fun eq => o (add_left_cancel (eq.trans (CharTwo.add_self_eq_zero 1).symm))
    · simpa using z
    · rw [add_mul,one_mul,mul_add,mul_one,aa,add_comm a,CharTwo.add_self_eq_zero]
  · exact Or.inr (Or.inr (pairCase c z o aa))
  · exact Or.inr (Or.inl (evaluate c z o degK (by
      simp only [eval₂_add,eval₂_mul,eval₂_X,eval₂_one,pow_two,aa]
      rw [add_assoc 1 a a,CharTwo.add_self_eq_zero,add_zero,CharTwo.add_self_eq_zero])))

-- Step 5. Compute the distinguishing entries of the table. Use a
-- nonzero square-zero element versus field cancellation for D and K,
-- without enumerating all nilpotents. For Z/4 use kernel reduction.
theorem nonzeroRoot {f : F[X]} (deg : f.natDegree=2) (mon : f.Monic) :
    AdjoinRoot.root f ≠ 0 :=
  AdjoinRoot.mk_ne_zero_of_natDegree_lt mon X_ne_zero (by simp [deg])

theorem dualTable : TrivialIdem D ∧ ∃ x : D, x ≠ 0 ∧ x*x=0 := by
  let f := (X^2 : F[X])
  let a := AdjoinRoot.root f
  have c : Nat.card D=4 := quadCard degD
  have fin : Finite D := Nat.finite_of_card_ne_zero (by omega)
  have nt : Nontrivial D := by
    let ft := Fintype.ofFinite D
    exact Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card,c]; decide)
  have cp : CharP D 2 := CharP.of_ringHom_of_ne_zero (AdjoinRoot.of f) 2 (by decide)
  have z : a ≠ 0 := nonzeroRoot degD (monic_X_pow _)
  have aa : a*a=0 := by
    have eq := AdjoinRoot.mk_self (f := f)
    change AdjoinRoot.mk f (X^2)=0 at eq
    rw [map_pow,AdjoinRoot.mk_X,pow_two] at eq
    exact eq
  have o : a ≠ 1 := by intro e; rw [e,one_mul] at aa; exact one_ne_zero aa
  refine ⟨?_,a,z,aa⟩
  intro x hx
  rcases four c z o x with rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl (hx.symm.trans aa)
  · right
    rw [← hx,add_mul,one_mul,mul_add,mul_one,aa,add_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem fieldTable : IsField K ∧ TrivialIdem K := by
  let f := (X^2+X+1 : F[X])
  let a := AdjoinRoot.root f
  have c : Nat.card K=4 := quadCard degK
  have fin : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have nt : Nontrivial K := by
    let ft := Fintype.ofFinite K
    exact Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card,c]; decide)
  have cp : CharP K 2 := CharP.of_ringHom_of_ne_zero (AdjoinRoot.of f) 2 (by decide)
  have z : a ≠ 0 := nonzeroRoot degK (by unfold f; rw [add_assoc]; apply monic_X_pow_add; compute_degree!)
  have inv : a*(1+a)=1 := by
    have eq := AdjoinRoot.mk_self (f := f)
    change AdjoinRoot.mk f (X^2+X+1)=0 at eq
    rw [map_add,map_add,map_pow,AdjoinRoot.mk_X,map_one,pow_two] at eq
    suffices t : a*(1+a)+1 = (1:K)+1 from add_right_cancel t
    rw [CharTwo.add_self_eq_zero,mul_add,mul_one,add_comm a]
    exact eq
  have o : a ≠ 1 := by
    intro e
    rw [e,CharTwo.add_self_eq_zero,mul_zero] at inv
    exact zero_ne_one inv
  have field : IsField K := by
    refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
    intro x hx
    rcases four c z o x with rfl|rfl|rfl|rfl
    · contradiction
    · exact ⟨1,one_mul _⟩
    · exact ⟨_,inv⟩
    · exact ⟨_,(mul_comm ..).trans inv⟩
  refine ⟨field,?_⟩
  intro x h
  by_cases e : x=0
  · exact Or.inl e
  obtain ⟨y,hy⟩ := field.mul_inv_cancel e
  right
  calc
    x = x*(x*y) := by rw [hy,mul_one]
    _ = 1 := by rw [← mul_assoc,h,hy]

-- Step 6. A product always has the nontrivial idempotent (1,0).
def Indecomp (A : Type*) [Ring A] :=
  ∀ (B : Type*) (C : Type*) [Ring B] [Ring C] [Nontrivial B] [Nontrivial C],
    ¬ Nonempty (A ≃+* B × C)

theorem noProduct {A : Type*} [Ring A] (h : TrivialIdem A) : Indecomp A := by
  intro B C _ _ _ _
  rintro ⟨p⟩
  let x : B × C := (1,0)
  have idp : x*x=x := by simp [x]
  rcases h (p.symm x) (by rw [← map_mul,idp]) with e|e
  · have eq : x=0 := by simpa using congrArg p e
    exact one_ne_zero (α := B) (congrArg Prod.fst eq)
  · have eq : x=1 := by simpa using congrArg p e
    exact zero_ne_one (α := C) (congrArg Prod.snd eq)

theorem good {A : Type*} [CommRing A] (c : Nat.card A=4) (h : TrivialIdem A) :
    IsLocalRing A ∧ Indecomp A := by
  have fin : Finite A := Nat.finite_of_card_ne_zero (by omega)
  let ft := Fintype.ofFinite A
  have nt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card,c]; decide)
  exact ⟨((finiteLocal A).out 2 1).mp h,noProduct h⟩

theorem differentChar {A : Type*} [Ring A] (h : (1:A)+1=0) :
    ¬ Nonempty (ZMod 4 ≃+* A) := by
  rintro ⟨p⟩
  exact (by decide : (1:ZMod 4)+1 ≠ 0) (p.injective (by rw [map_add,map_one,map_zero,h]))

theorem commuteOfIso {A : Type*} [CommRing A] (p : A ≃+* R) (x y : R) : x*y=y*x := by
  apply p.symm.injective
  rw [map_mul,map_mul,mul_comm]

-- Completeness and all six pairwise exclusions express "exactly one".
theorem orderFour (R : Type*) [Ring R] (c : Nat.card R=4) :
    (Nonempty (ZMod 4 ≃+* R) ∨ Nonempty (D ≃+* R) ∨ Nonempty (K ≃+* R) ∨ Nonempty (P ≃+* R)) ∧
    (Nat.card (ZMod 4)=4 ∧ Nat.card D=4 ∧ Nat.card K=4 ∧ Nat.card P=4) ∧
    (¬ Nonempty (ZMod 4 ≃+* D)) ∧ (¬ Nonempty (ZMod 4 ≃+* K)) ∧
    (¬ Nonempty (ZMod 4 ≃+* P)) ∧ (¬ Nonempty (D ≃+* K)) ∧
    (¬ Nonempty (D ≃+* P)) ∧ (¬ Nonempty (K ≃+* P)) ∧
    (IsLocalRing (ZMod 4) ∧ Indecomp (ZMod 4)) ∧ (IsLocalRing D ∧ Indecomp D) ∧
    (IsLocalRing K ∧ Indecomp K) ∧ IsField K ∧
    (¬ IsLocalRing P) ∧ Nonempty (P ≃+* F × F) ∧ ∀ x y : R, x*y=y*x := by
  have cz : Nat.card (ZMod 4)=4 := by simp [Nat.card_eq_fintype_card,ZMod.card]
  have dz : (1:D)+1=0 := by
    simpa using congrArg (AdjoinRoot.of (X^2 : F[X])) (by decide : (1:F)+1=0)
  have kz : (1:K)+1=0 := by
    simpa using congrArg (AdjoinRoot.of (X^2+X+1 : F[X])) (by decide : (1:F)+1=0)
  have z : TrivialIdem (ZMod 4) := by unfold TrivialIdem; decide
  refine ⟨exhaustive c,⟨cz,quadCard degD,quadCard degK,by simp [P,F,Nat.card_eq_fintype_card]⟩,
    differentChar dz,differentChar kz,differentChar (by decide),
    ?_,noProduct dualTable.1 F F,noProduct fieldTable.2 F F,good cz z,good (quadCard degD) dualTable.1,
    good (quadCard degK) fieldTable.2,fieldTable.1,?_,⟨RingEquiv.refl _⟩,?_⟩
  · rintro ⟨p⟩
    obtain ⟨x,nz,hx⟩ := dualTable.2
    have ne : p x ≠ 0 := fun e => nz (p.injective (e.trans (map_zero p).symm))
    obtain ⟨y,hy⟩ := fieldTable.1.mul_inv_cancel ne
    apply ne
    calc
      p x = p x*(p x*y) := by rw [hy,mul_one]
      _ = 0 := by rw [← mul_assoc,← map_mul,hx,map_zero,zero_mul]
  · intro l
    exact noProduct (cancel (A := P)) F F ⟨RingEquiv.refl _⟩

  · rcases exhaustive c with p|p|p|p <;> exact commuteOfIso (Classical.choice p)

end Four

#print axioms orthogonalFamily
#print axioms backward
#print axioms localIdempotents
#print axioms finiteLocal
#print axioms finiteProduct
#print axioms finiteUnique
#print axioms integers
#print axioms sequences
#print axioms Four.orderFour

end
end Arche.RingSplitting.FiniteFamily

