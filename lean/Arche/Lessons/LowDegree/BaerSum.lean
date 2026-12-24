import Arche.Lessons.Sections
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! The Baer sum of two group extensions with the same module as kernel. The kernel is written
additively; `inc S a` is the prose `i(a)`, `S.rightHom` the prose `p`, and `factor s` is the factor
set of a section `s` with the correction on the left. -/

namespace Arche.Lessons.LowDegree.BaerSum
open Arche.Sections Multiplicative
noncomputable section

set_option linter.unusedSectionVars false

universe u v w
variable {Q : Type u} {A : Type v} {E : Type w} {E' : Type*} [Group Q] [AddCommGroup A]
  [DistribMulAction Q A] [Group E] [Group E']

/-- The extension induces the given action of `Q` on `A`. -/
class Acts (S : GroupExtension (Multiplicative A) E Q) : Prop where
  conj : ∀ (e : E) (a : A), e * inc S a * e⁻¹ = inc S (S.rightHom e • a)

variable (S : GroupExtension (Multiplicative A) E Q) (S' : GroupExtension (Multiplicative A) E' Q)

lemma below (a : A) : S.rightHom (inc S a) = 1 := S.rightHom_inl _
lemma inc_neg (a : A) : inc S (-a) = (inc S a)⁻¹ := map_inv S.inl (ofAdd a)
lemma kernel {e : E} (h : S.rightHom e = 1) : ∃ a, inc S a = e := by
  have : e ∈ S.inl.range := by rw [S.range_inl_eq_ker_rightHom]; exact h
  obtain ⟨a, ha⟩ := this
  exact ⟨a.toAdd, ha⟩
/-- `E ×_Q E'`. -/
def Pairs : Subgroup (E × E') where
  carrier := {z | S.rightHom z.1 = S'.rightHom z.2}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; simp_all
  inv_mem' := by intro a ha; simp_all

variable {S S'} in
/-- A pair as an element of the fibre product. -/
def pr (e : E) (e' : E') (h : S.rightHom e = S'.rightHom e') : Pairs S S' := ⟨(e, e'), h⟩

/-- Step 1, first half: `D` is a subgroup, because `a ↦ (i(a), i'(-a))` is a homomorphism. -/
def D : Subgroup (Pairs S S') where
  carrier := {z | ∃ a, z.1 = (inc S a, inc S' (-a))}
  one_mem' := ⟨0, by rw [neg_zero, inc_zero, inc_zero]; rfl⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [Subgroup.coe_mul, ha, hb, Prod.mk_mul_mk, neg_add, inc_add, inc_add]
  inv_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨-a, by rw [Subgroup.coe_inv, ha, Prod.inv_mk, ← inc_neg, ← inc_neg]⟩

/-- Step 1. Conjugation by a pair over `x` sends the element of `a` to the element of `x • a`;
both extensions must induce the same action. -/
instance normal [hS : Acts S] [hS' : Acts S'] : (D S S').Normal where
  conj_mem := by
    rintro n ⟨a, ha⟩ g
    refine ⟨S.rightHom g.1.1 • a, ?_⟩
    have same : S.rightHom g.1.1 = S'.rightHom g.1.2 := g.2
    have second := hS'.conj g.1.2 (-a)
    rw [← same, smul_neg] at second
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ha]
    exact Prod.ext (hS.conj g.1.1 a) second

variable [Acts S] [Acts S']

/-- The middle group of `E + E'`. -/
abbrev Mid := Pairs S S' ⧸ D S S'

/-- The two copies of the kernel are glued. -/
lemma glue (a : A) :
    (QuotientGroup.mk (pr (inc S a) 1 (by simp [below])) : Mid S S') =
      QuotientGroup.mk (pr 1 (inc S' a) (by simp [below])) := by
  rw [QuotientGroup.eq]
  exact ⟨-a, by simp [pr, inc_neg]⟩

/-- Step 2. The kernel `i(A) × i'(A)` of the projection, modulo `D`, is `A`: the class of
`(i(a), i'(b))` is that of `a + b`. -/
lemma add (a b : A) :
    (QuotientGroup.mk (pr (inc S a) (inc S' b) (by simp [below])) : Mid S S') =
      QuotientGroup.mk (pr (inc S (a + b)) 1 (by simp [below])) := by
  rw [QuotientGroup.eq]
  refine ⟨b, Prod.ext ?_ ?_⟩
  · change (inc S a)⁻¹ * inc S (a + b) = inc S b
    rw [inc_add, inv_mul_cancel_left]
  · change (inc S' b)⁻¹ * 1 = inc S' (-b)
    rw [inc_neg, mul_one]

def into : Multiplicative A →* Mid S S' where
  toFun a := QuotientGroup.mk (pr (inc S a.toAdd) 1 (by simp [below]))
  map_one' := by
    rw [← QuotientGroup.mk_one]
    exact congrArg _ (Subtype.ext (Prod.ext (inc_zero (S := S)) rfl))
  map_mul' a b := by
    rw [← QuotientGroup.mk_mul]
    exact congrArg _ (Subtype.ext (Prod.ext (inc_add (S := S) a.toAdd b.toAdd) (one_mul 1).symm))

def onto : Mid S S' →* Q :=
  QuotientGroup.lift _ (S.rightHom.comp ((MonoidHom.fst E E').comp (Pairs S S').subtype)) (by
    rintro z ⟨a, ha⟩
    change S.rightHom z.1.1 = 1
    rw [ha]
    exact below S a)

/-- Step 2. `E + E'` is an extension of `Q` by `A`. -/
def sum : GroupExtension (Multiplicative A) (Mid S S') Q where
  inl := into S S'
  rightHom := onto S S'
  inl_injective := by
    apply (injective_iff_map_eq_one _).2
    intro a h
    obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff _).mp h
    have second : inc S' 0 = inc S' (-b) := (inc_zero (S := S')).trans (congrArg Prod.snd hb)
    have zero : b = 0 := by have := inj second; simpa using this.symm
    have first : inc S a.toAdd = inc S b := congrArg Prod.fst hb
    exact toAdd.injective ((inj first).trans zero)
  range_inl_eq_ker_rightHom := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact below S a.toAdd
    · obtain ⟨⟨⟨e, e'⟩, h⟩, rfl⟩ := QuotientGroup.mk_surjective z
      intro k
      have k1 : S.rightHom e = 1 := k
      have h' : S.rightHom e = S'.rightHom e' := h
      obtain ⟨a, rfl⟩ := kernel S k1
      obtain ⟨b, rfl⟩ := kernel S' (h'.symm.trans k1)
      exact ⟨ofAdd (a + b), (add S S' a b).symm⟩
  rightHom_surjective := by
    intro x
    obtain ⟨e, he⟩ := S.rightHom_surjective x
    obtain ⟨e', he'⟩ := S'.rightHom_surjective x
    exact ⟨QuotientGroup.mk (pr e e' (he.trans he'.symm)), he⟩

/-- Step 2, the action. -/
instance sumActs : Acts (sum S S') where
  conj z a := by
    obtain ⟨⟨⟨e, e'⟩, h⟩, rfl⟩ := QuotientGroup.mk_surjective z
    change (QuotientGroup.mk _ : Mid S S') * QuotientGroup.mk _ * (QuotientGroup.mk _)⁻¹ =
      QuotientGroup.mk _
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    refine congrArg _ (Subtype.ext (Prod.ext (Acts.conj e a) ?_))
    change e' * 1 * e'⁻¹ = 1
    simp

/-- grp.cohomology.baer-sum.proof, part (a). -/
theorem extension : (D S S').Normal ∧ Acts (sum S S') ∧
    (∀ a, inc (sum S S') a = QuotientGroup.mk (pr (inc S a) 1 (by simp [below])) ∧
      inc (sum S S') a = QuotientGroup.mk (pr 1 (inc S' a) (by simp [below]))) ∧
    ∀ z : Pairs S S', (sum S S').rightHom (QuotientGroup.mk z) = S.rightHom z.1.1 :=
  ⟨inferInstance, inferInstance, fun a => ⟨rfl, glue S S' a⟩, fun _ => rfl⟩

variable {S S'}

/-- The section `x ↦ [(s(x), s'(x))]`. -/
def side (s : S.Section) (s' : S'.Section) : (sum S S').Section where
  toFun x := QuotientGroup.mk (pr (s x) (s' x) (by simp))
  rightInverse_rightHom x := s.rightHom_section x

/-- grp.cohomology.baer-sum.proof, part (b), Step 3. -/
theorem factors (s : S.Section) (s' : S'.Section) (h : s 1 = 1) (h' : s' 1 = 1) :
    (∀ x, side s s' x = QuotientGroup.mk (pr (s x) (s' x) (by simp))) ∧ side s s' 1 = 1 ∧
    ∀ x y, factor (side s s') x y = factor s x y + factor s' x y := by
  refine ⟨fun _ => rfl, ?_, fun x y => ?_⟩
  · rw [← QuotientGroup.mk_one]
    exact congrArg _ (Subtype.ext (Prod.ext h h'))
  · apply inj (S := sum S S')
    apply mul_right_cancel (b := side s s' (x * y))
    rw [← pair]
    have e : side s s' x * side s s' y =
        QuotientGroup.mk (pr (inc S (factor s x y)) (inc S' (factor s' x y)) (by simp [below])) *
          side s s' (x * y) := by
      change (QuotientGroup.mk _ : Mid S S') * QuotientGroup.mk _ =
        QuotientGroup.mk _ * QuotientGroup.mk _
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      exact congrArg _ (Subtype.ext (Prod.ext (pair s x y) (pair s' x y)))
    rw [e, add]
    rfl

/-! The group `H²(Q, A)` of normalised cocycles, and the cited theorem on factor sets. -/

variable (Q A) in
/-- Normalised two-cocycles. -/
def Z2 : AddSubgroup (Q → Q → A) where
  carrier := {f | (∀ x, f 1 x = 0 ∧ f x 1 = 0) ∧
    ∀ x y z, x • f y z + f x (y * z) = f x y + f (x * y) z}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨f1, hf⟩ ⟨g1, hg⟩
    refine ⟨fun x => by simp [f1 x, g1 x], fun x y z => ?_⟩
    simp only [Pi.add_apply, smul_add]
    rw [add_add_add_comm, hf, hg, add_add_add_comm]
  neg_mem' := by
    rintro f ⟨f1, hf⟩
    refine ⟨fun x => by simp [f1 x], fun x y z => ?_⟩
    simp only [Pi.neg_apply, smul_neg]
    rw [← neg_add, hf, neg_add]

variable (Q A) in
/-- Coboundaries of normalised one-cochains. -/
def B2 : AddSubgroup (Z2 Q A) where
  carrier := {f | ∃ c : Q → A, c 1 = 0 ∧ ∀ x y, f.1 x y = c x + x • c y - c (x * y)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨c, c1, hc⟩ ⟨d, d1, hd⟩
    refine ⟨c + d, by simp [c1, d1], fun x y => ?_⟩
    change f.1 x y + g.1 x y = _
    rw [hc, hd]
    simp only [Pi.add_apply, smul_add]
    abel
  neg_mem' := by
    rintro f ⟨c, c1, hc⟩
    refine ⟨-c, by simp [c1], fun x y => ?_⟩
    change -f.1 x y = _
    rw [hc]
    simp only [Pi.neg_apply, smul_neg]
    abel

variable (Q A) in
abbrev H2 := Z2 Q A ⧸ B2 Q A

omit [Acts S'] in
lemma act_eq (s : S.Section) (x : Q) (a : A) : act s x a = x • a := by
  apply inj (S := S)
  have h := Acts.conj (S := S) (s x) a
  rw [s.rightHom_section] at h
  exact (lift s (s.rightHom_section x) a).trans h

/-- The factor set of a normalised section, as a cocycle. -/
def cocyc (s : S.Section) (h : s 1 = 1) : Z2 Q A :=
  ⟨factor s, fun x => ⟨(margins s h 1 x).1, (margins s h x 1).2⟩, fun x y z => by
    rw [← act_eq s]; exact (cocycle s h x y z).2.2.2⟩

variable (S) in
lemma normalised : ∃ s : S.Section, s 1 = 1 := by
  classical
  refine ⟨⟨fun x => if x = 1 then 1 else (S.rightHom_surjective x).choose, fun x => ?_⟩, ?_⟩
  · dsimp only
    split_ifs with h
    · rw [h, map_one]
    · exact (S.rightHom_surjective x).choose_spec
  · exact ite_eq_left rfl

variable (S) in
/-- The class of an extension. -/
def cls : H2 Q A := QuotientAddGroup.mk (cocyc (normalised S).choose (normalised S).choose_spec)

/-- The class can be read from any normalised section. -/
lemma anySection (s : S.Section) (h : s 1 = 1) : cls S = QuotientAddGroup.mk (cocyc s h) := by
  rw [cls, QuotientAddGroup.eq]
  obtain ⟨c, ⟨c1, _, hc⟩, _⟩ := change (normalised S).choose s (normalised S).choose_spec h
  refine ⟨c, c1, fun x y => ?_⟩
  change -factor _ x y + factor s x y = _
  rw [hc, act_eq, neg_add_cancel_left]

/-- Equivalent extensions have the same class. -/
lemma invariant (e : S.Equiv S') : cls S = cls S' := by
  obtain ⟨s, h⟩ := normalised S
  let t : S'.Section := ⟨fun x => e (s x), fun x => by simp⟩
  have ht : t 1 = 1 := by change e (s 1) = 1; rw [h, map_one]
  rw [anySection s h, anySection t ht]
  refine congrArg _ (Subtype.ext (funext fun x => funext fun y => ?_))
  apply inj (S := S')
  have key : e (inc S (factor s x y)) = inc S' (factor s x y) := e.map_inl _
  change inc S' (factor s x y) = inc S' (factor t x y)
  rw [entry t, ← key, entry s, map_mul, map_mul, map_inv]
  rfl

omit [Acts S'] in
lemma prod (r : S.Section) (b d : A) (x y : Q) :
    inc S b * r x * (inc S d * r y) = inc S (b + x • d + factor r x y) * r (x * y) := by
  rw [mul_assoc, ← mul_assoc (r x), move, act_eq, mul_assoc, pair, inc_add, inc_add]
  simp only [mul_assoc]

/-- Extensions with the same class are equivalent: match normalised sections with equal factor
sets, and send `i(a) s(x)` to `i'(a) t(x)`. -/
lemma equivalent (h : cls S = cls S') : Nonempty (S.Equiv S') := by
  obtain ⟨s, hs⟩ := normalised S
  obtain ⟨u, hu⟩ := normalised S'
  rw [anySection s hs, anySection u hu, eq_comm, QuotientAddGroup.eq] at h
  obtain ⟨c, c1, hc⟩ := h
  obtain ⟨t, ht, htc⟩ := make u hu c c1
  have same (x y : Q) : factor t x y = factor s x y := by
    have := hc x y
    change -factor u x y + factor s x y = _ at this
    rw [expand u t c htc, act_eq, ← this, add_neg_cancel_left]
  have read (e : E) : ∃ a, inc S a * s (S.rightHom e) = e := by
    obtain ⟨a, ha⟩ := kernel S (e := e * (s (S.rightHom e))⁻¹) (by simp)
    exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩
  choose a ha using read
  have uniq (e : E) (b : A) (x : Q) (hb : inc S b * s x = e) : S.rightHom e = x ∧ a e = b := by
    have hx : S.rightHom e = x := by rw [← hb, map_mul, below, one_mul, s.rightHom_section]
    refine ⟨hx, inj (S := S) (mul_right_cancel (b := s x) ?_)⟩
    rw [hb, ← hx, ha]
  let F (e : E) : E' := inc S' (a e) * t (S.rightHom e)
  have val (b : A) (x : Q) : F (inc S b * s x) = inc S' b * t x := by
    obtain ⟨hx, hb⟩ := uniq _ b x rfl
    change inc S' (a _) * t (S.rightHom _) = _
    rw [hx, hb]
  have hom (e f : E) : F (e * f) = F e * F f := by
    rw [← ha e, ← ha f, prod s, val, val, val, prod t, same]
  have left (b : A) : F (inc S b) = inc S' b := by
    have := val b 1
    rwa [hs, ht, mul_one, mul_one] at this
  let φ : E →* E' := MonoidHom.mk' F hom
  have right (e : E) : S'.rightHom (F e) = S.rightHom e := by
    change S'.rightHom (inc S' (a e) * t _) = _
    rw [map_mul, below, one_mul, t.rightHom_section]
  have bij : Function.Bijective φ := by
    constructor
    · apply (injective_iff_map_eq_one φ).2
      intro e he
      have : S.rightHom e = 1 := by rw [← right, show F e = 1 from he, map_one]
      obtain ⟨b, rfl⟩ := kernel S this
      have := (left b).symm.trans he
      rw [← inc_zero (S := S')] at this
      rw [inj this, inc_zero]
    · intro e'
      obtain ⟨b, hb⟩ := kernel S' (e := e' * (t (S'.rightHom e'))⁻¹) (by simp)
      exact ⟨inc S b * s (S'.rightHom e'), (val _ _).trans (by rw [hb, inv_mul_cancel_right])⟩
  exact ⟨{ MulEquiv.ofBijective φ bij with
    inl_comm := funext fun b => left b.toAdd
    rightHom_comm := funext right }⟩

/-- The group of a normalised cocycle, on pairs `(a, x)`. -/
structure Twist (f : Z2 Q A) where
  fst : A
  snd : Q

namespace Twist
variable (f : Z2 Q A)
variable {f} in
@[ext] lemma ext {u v : Twist f} (h : u.fst = v.fst) (k : u.snd = v.snd) : u = v := by
  cases u; cases v; simp_all

instance : Mul (Twist f) := ⟨fun u v => ⟨u.fst + u.snd • v.fst + f.1 u.snd v.snd, u.snd * v.snd⟩⟩
instance : One (Twist f) := ⟨⟨0, 1⟩⟩
instance : Inv (Twist f) := ⟨fun u => ⟨-(u.snd⁻¹ • u.fst) - f.1 u.snd⁻¹ u.snd, u.snd⁻¹⟩⟩
lemma mul_def (u v : Twist f) :
    u * v = ⟨u.fst + u.snd • v.fst + f.1 u.snd v.snd, u.snd * v.snd⟩ := rfl
lemma one_def : (1 : Twist f) = ⟨0, 1⟩ := rfl

instance : Group (Twist f) := Group.ofLeftAxioms
  (by
    intro u v w
    refine Twist.ext ?_ (mul_assoc _ _ _)
    simp only [mul_def, smul_add, mul_smul]
    have h := f.2.2 u.snd v.snd w.snd
    rw [← sub_eq_zero] at h ⊢
    rw [← neg_eq_zero, ← h]
    abel)
  (by
    intro u
    refine Twist.ext ?_ (one_mul _)
    change 0 + (1 : Q) • u.fst + f.1 1 u.snd = u.fst
    rw [(f.2.1 _).1, one_smul, zero_add, add_zero])
  (by
    intro u
    refine Twist.ext ?_ (inv_mul_cancel _)
    change -(u.snd⁻¹ • u.fst) - f.1 u.snd⁻¹ u.snd + u.snd⁻¹ • u.fst + f.1 u.snd⁻¹ u.snd = 0
    abel)

def ext' : GroupExtension (Multiplicative A) (Twist f) Q where
  inl :=
    { toFun := fun a => ⟨a.toAdd, 1⟩
      map_one' := rfl
      map_mul' := fun a b => Twist.ext (by
        change a.toAdd + b.toAdd = a.toAdd + (1 : Q) • b.toAdd + f.1 1 1
        rw [(f.2.1 1).1, one_smul, add_zero]) (one_mul 1).symm }
  rightHom := { toFun := Twist.snd, map_one' := rfl, map_mul' := fun _ _ => rfl }
  inl_injective a b h := toAdd.injective (congrArg Twist.fst h)
  range_inl_eq_ker_rightHom := by
    ext u
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · intro h
      exact ⟨ofAdd u.fst, Twist.ext rfl (Eq.symm h)⟩
  rightHom_surjective x := ⟨⟨0, x⟩, rfl⟩

instance : Acts (ext' f) where
  conj u a := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Twist.ext ?_ ?_
    · change u.fst + u.snd • a + f.1 u.snd 1 = u.snd • a + (1 : Q) • u.fst + f.1 1 u.snd
      rw [(f.2.1 _).1, (f.2.1 _).2, one_smul, add_comm u.fst]
    · exact (mul_one _).trans (one_mul _).symm

def sect : (ext' f).Section := ⟨fun x => ⟨0, x⟩, fun _ => rfl⟩

lemma factor_eq (x y : Q) : factor (sect f) x y = f.1 x y := by
  apply inj (S := ext' f)
  apply mul_right_cancel (b := sect f (x * y))
  rw [← pair]
  refine Twist.ext ?_ (one_mul _).symm
  change (0 : A) + x • (0 : A) + f.1 x y = f.1 x y + (1 : Q) • (0 : A) + f.1 1 (x * y)
  rw [(f.2.1 _).1]
  simp

end Twist

/-- Every class belongs to an extension. -/
lemma realised (c : H2 Q A) :
    ∃ (G : Type max u v) (_ : Group G) (T : GroupExtension (Multiplicative A) G Q) (_ : Acts T),
      cls T = c := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine ⟨Twist f, inferInstance, Twist.ext' f, inferInstance, ?_⟩
  rw [anySection (Twist.sect f) rfl]
  exact congrArg _ (Subtype.ext (funext fun x => funext fun y => Twist.factor_eq f x y))

variable (S S') in
/-- grp.cohomology.baer-sum.proof, part (c), Step 4. The class is computed from the sections of
Step 3. The other clauses recall that classes are in bijection with extensions up to equivalence. -/
theorem classes : cls (sum S S') = cls S + cls S' ∧
    (Nonempty (S.Equiv S') ↔ cls S = cls S') ∧
    ∀ c : H2 Q A, ∃ (G : Type max u v) (_ : Group G) (T : GroupExtension (Multiplicative A) G Q)
      (_ : Acts T), cls T = c := by
  refine ⟨?_, ⟨fun ⟨e⟩ => invariant e, equivalent⟩, realised⟩
  obtain ⟨s, h⟩ := normalised S
  obtain ⟨s', h'⟩ := normalised S'
  obtain ⟨_, one, add⟩ := factors s s' h h'
  rw [anySection s h, anySection s' h', anySection (side s s') one, ← QuotientAddGroup.mk_add]
  exact congrArg _ (Subtype.ext (funext fun x => funext fun y => add x y))

variable (S S') in
/-- grp.cohomology.baer-sum.proof, parts (a), (b) and (c) together. -/
theorem baerSum :
    ((D S S').Normal ∧ Acts (sum S S') ∧
      (∀ a, inc (sum S S') a = QuotientGroup.mk (pr (inc S a) 1 (by simp [below])) ∧
        inc (sum S S') a = QuotientGroup.mk (pr 1 (inc S' a) (by simp [below]))) ∧
      ∀ z : Pairs S S', (sum S S').rightHom (QuotientGroup.mk z) = S.rightHom z.1.1) ∧
    (∀ (s : S.Section) (s' : S'.Section), s 1 = 1 → s' 1 = 1 →
      (∀ x, side s s' x = QuotientGroup.mk (pr (s x) (s' x) (by simp))) ∧ side s s' 1 = 1 ∧
      ∀ x y, factor (side s s') x y = factor s x y + factor s' x y) ∧
    cls (sum S S') = cls S + cls S' ∧ (Nonempty (S.Equiv S') ↔ cls S = cls S') ∧
    ∀ c : H2 Q A, ∃ (G : Type max u v) (_ : Group G) (T : GroupExtension (Multiplicative A) G Q)
      (_ : Acts T), cls T = c :=
  ⟨extension S S', fun s s' h h' => factors s s' h h', classes S S'⟩

end
end Arche.Lessons.LowDegree.BaerSum
