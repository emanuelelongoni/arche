import Arche.Lessons.LowDegree.BaerSum
import Arche.Lessons.Homological.BaerSum

/-! Central extensions of an abelian group by an abelian group, both written additively: the
alternating map of a class, and the class of an extension of `ℤ`-modules. The group `H²`, the class
`cls` of an extension and the sums of extensions are those of the two certified files on the Baer
sum. -/

noncomputable section

namespace Arche.Lessons.Next.N9Extensions.SharedGroups

open Function Multiplicative Arche.Sections Arche.Lessons.LowDegree.BaerSum

universe u v w

/-- The additive group `Q`, written multiplicatively, with the trivial action on every `A`. -/
def Up (Q : Type u) : Type u := Multiplicative Q

instance (Q : Type u) [AddCommGroup Q] : CommGroup (Up Q) :=
  inferInstanceAs (CommGroup (Multiplicative Q))

instance (Q : Type u) [AddCommGroup Q] (A : Type v) [AddCommGroup A] :
    DistribMulAction (Up Q) A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

section

variable {Q : Type u} {A : Type v} [AddCommGroup Q] [AddCommGroup A]

/-- An element of `Q` as an element of `Up Q`. -/
def up (x : Q) : Up Q := ofAdd x

theorem up_add (x y : Q) : up (x + y) = up x * up y := rfl
theorem up_zero : up (0 : Q) = 1 := rfl
theorem triv (x : Up Q) (a : A) : x • a = a := rfl

variable (Q A) in
/-- `H²(Q, A)` for the trivial action. -/
abbrev H := H2 (Up Q) A

variable (Q A) in
/-- `Alt(Q, A)`: the bilinear maps with `β(x, x) = 0`. -/
def Alt : AddSubgroup (Q →+ Q →+ A) where
  carrier := {β | ∀ x, β x x = 0}
  zero_mem' _ := rfl
  add_mem' {β γ} h k x := by
    change β x x + γ x x = 0
    rw [h, k, add_zero]
  neg_mem' {β} h x := by
    change -β x x = 0
    rw [h, neg_zero]

/-- `β(y, x) = -β(x, y)`, from `β(x + y, x + y) = 0`. -/
theorem Alt.swap (β : Alt Q A) (x y : Q) : β.1 y x = -β.1 x y := by
  have h := β.2 (x + y)
  rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, β.2 x, β.2 y, zero_add,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem cocycle_eq (f : Z2 (Up Q) A) (x y z : Up Q) :
    f.1 y z + f.1 x (y * z) = f.1 x y + f.1 (x * y) z := f.2.2 x y z

/-- `f(x, y) - f(y, x)` is additive in `x`: use the cocycle identity for `(x, y, z)`, `(x, z, y)`
and `(z, x, y)`. -/
theorem skew_add (f : Z2 (Up Q) A) (x y z : Up Q) :
    f.1 (x * y) z - f.1 z (x * y) = (f.1 x z - f.1 z x) + (f.1 y z - f.1 z y) := by
  have h₁ := cocycle_eq f x y z
  have h₂ := cocycle_eq f x z y
  have h₃ := cocycle_eq f z x y
  rw [mul_comm z y, mul_comm x z] at h₂
  rw [← sub_eq_zero] at h₁ h₂ h₃ ⊢
  calc _ = -(f.1 y z + f.1 x (y * z) - (f.1 x y + f.1 (x * y) z))
      + (f.1 z y + f.1 x (y * z) - (f.1 x z + f.1 (z * x) y))
      - (f.1 x y + f.1 z (x * y) - (f.1 z x + f.1 (z * x) y)) := by abel
    _ = 0 := by rw [h₁, h₂, h₃]; simp

/-- The alternating map `(x, y) ↦ f(x, y) - f(y, x)` of a normalised cocycle. -/
def skewZ : Z2 (Up Q) A →+ Alt Q A where
  toFun f := ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => f.1 (up x) (up y) - f.1 (up y) (up x))
      fun y z => by
        have := skew_add f (up y) (up z) (up x)
        rw [up_add, ← neg_inj, neg_sub, this]; abel)
      fun x y => by ext z; exact skew_add f (up x) (up y) (up z), fun x => sub_self _⟩
  map_zero' := by ext; exact sub_self _
  map_add' f g := by ext x y; exact add_sub_add_comm _ _ _ _

/-- The map `H²(Q, A) → Alt(Q, A)` that sends the class of `f` to `f(x, y) - f(y, x)`. -/
def skew : H Q A →+ Alt Q A :=
  QuotientAddGroup.lift _ skewZ (by
    rintro f ⟨c, -, hc⟩
    ext x y
    change f.1 (up x) (up y) - f.1 (up y) (up x) = 0
    rw [hc, hc, triv, triv, mul_comm (up y)]
    abel)

theorem skew_mk (f : Z2 (Up Q) A) (x y : Q) :
    (skew (QuotientAddGroup.mk f : H Q A)).1 x y = f.1 (up x) (up y) - f.1 (up y) (up x) := rfl

end

section Group

variable {Q : Type u} {A : Type v} [AddCommGroup Q] [AddCommGroup A] {G : Type w} [Group G]
  (T : GroupExtension (Multiplicative A) G (Up Q)) [Acts T]

/-- The trivial action means that the kernel is central. -/
theorem central (a : A) (g : G) : g * inc T a = inc T a * g := by
  have := Acts.conj (S := T) g a
  rwa [triv, mul_inv_eq_iff_eq_mul] at this

omit [Acts T] in
variable {T} in
theorem decompose (s : T.Section) (g : G) : ∃ a, g = inc T a * s (T.rightHom g) := by
  obtain ⟨a, ha⟩ := kernel T (e := g * (s (T.rightHom g))⁻¹) (by simp)
  exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

/-- The commutator of two lifts of `x` and `y` is the value of the alternating map of the class. -/
theorem commutator (g h : G) (x y : Q) (hg : T.rightHom g = up x) (hh : T.rightHom h = up y) :
    g * h = inc T ((skew (cls T)).1 x y) * (h * g) := by
  obtain ⟨s, s1⟩ := normalised T
  obtain ⟨a, ha⟩ := decompose s g
  obtain ⟨b, hb⟩ := decompose s h
  rw [hg] at ha
  rw [hh] at hb
  rw [anySection s s1, skew_mk]
  change _ = inc T (factor s _ _ - factor s _ _) * _
  rw [ha, hb, Arche.Lessons.LowDegree.BaerSum.prod, Arche.Lessons.LowDegree.BaerSum.prod, triv, triv,
    ← mul_assoc, ← inc_add, mul_comm (up y)]
  congr 2
  abel

/-- The alternating map is `0` exactly if the middle group is commutative. -/
theorem skew_eq_zero_iff : skew (cls T) = 0 ↔ ∀ g h : G, g * h = h * g := by
  constructor
  · intro H g h
    rw [commutator T g h (T.rightHom g) (T.rightHom h) rfl rfl, H]
    exact (congrArg (· * (h * g)) (inc_zero (S := T))).trans (one_mul _)
  · intro H
    ext x y
    obtain ⟨g, hg⟩ := T.rightHom_surjective (up x)
    obtain ⟨h, hh⟩ := T.rightHom_surjective (up y)
    apply inj (S := T)
    have := commutator T g h x y hg hh
    rw [H g h, eq_comm, mul_eq_right] at this
    exact this.trans (inc_zero (S := T)).symm

end Group

/-! ### Extensions of `ℤ`-modules -/

section Modules

open Arche.Lessons.Homological.BaerSum
open Arche.Lessons.Homological.BaerSum.Extension (pairs anti)

variable {Q A : Type w} [AddCommGroup Q] [AddCommGroup A]

/-- An extension of `ℤ`-modules is an extension of groups. -/
def toGroup (S : Extension ℤ A Q) :
    GroupExtension (Multiplicative A) (Multiplicative S.E) (Up Q) where
  inl := AddMonoidHom.toMultiplicative S.i.toAddMonoidHom
  rightHom := AddMonoidHom.toMultiplicative S.p.toAddMonoidHom
  inl_injective := S.inj
  range_inl_eq_ker_rightHom := by
    ext g
    exact (S.exact g).symm
  rightHom_surjective := S.surj

instance (S : Extension ℤ A Q) : Acts (toGroup S) where
  conj e _ := mul_inv_cancel_comm e _

/-- An additive bijection is linear over `ℤ`, for all structures of `ℤ`-modules. -/
theorem linear {M N : Type*} [AddCommGroup M] [AddCommGroup N] (_ : Module ℤ M) (_ : Module ℤ N)
    (h : M ≃+ N) : ∃ l : M ≃ₗ[ℤ] N, ∀ x, l x = h x :=
  ⟨h.toLinearEquiv fun n x => by simpa using map_intCast_smul h ℤ ℤ n x, fun _ => rfl⟩

/-- The additive bijection below a linear one. -/
def additive {M N : Type*} [AddCommGroup M] [AddCommGroup N] (_ : Module ℤ M) (_ : Module ℤ N)
    (h : M ≃ₗ[ℤ] N) : M ≃+ N := h.toAddEquiv

/-- Step 1. Two extensions of modules are equivalent as groups exactly if they are equivalent as
`ℤ`-modules, since additive maps are linear over `ℤ`. -/
theorem equivalent_iff (S T : Extension ℤ A Q) :
    Nonempty ((toGroup S).Equiv (toGroup T)) ↔ S ≈ T := by
  constructor
  · rintro ⟨e⟩
    let h : S.E ≃+ T.E := AddEquiv.toMultiplicative.symm e.toMulEquiv
    obtain ⟨l, hl⟩ := linear S.mod T.mod h
    exact ⟨l, fun a => (hl _).trans (e.map_inl (ofAdd a)),
      fun x => by rw [hl]; exact e.rightHom_map (ofAdd x)⟩
  · rintro ⟨h, l, r⟩
    exact ⟨{ AddEquiv.toMultiplicative (additive S.mod T.mod h) with
      inl_comm := funext l
      rightHom_comm := funext r }⟩

/-- Step 1. Both recipes for the sum take the pairs over the same element of `Q` modulo all
`(a, -a)`. -/
theorem sum_equiv (S T : Extension ℤ A Q) :
    Nonempty ((sum (toGroup S) (toGroup T)).Equiv (toGroup (S.add T))) := by
  let π : Pairs (toGroup S) (toGroup T) →* Multiplicative (S.add T).E :=
    { toFun := fun z => ofAdd (Extension.pair S T z.1.1 z.1.2 z.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hπ : D (toGroup S) (toGroup T) ≤ π.ker := by
    rintro z ⟨a, ha⟩
    have h₁ : z.1.1 = S.i a := congrArg Prod.fst ha
    have h₂ : z.1.2 = T.i (-a) := congrArg Prod.snd ha
    refine ((Extension.pair_eq_iff S T (h₁ := z.2) (e₂ := 0) (e₂' := 0)
      (h₂ := (map_zero S.p).trans (map_zero T.p).symm)).mpr ⟨a, ?_, ?_⟩).trans rfl
    · exact h₁.symm.trans (sub_zero (G := S.E) _).symm
    · exact (map_neg T.i a).symm.trans (h₂.symm.trans (sub_zero (G := T.E) _).symm)
  exact ⟨GroupExtension.Equiv.ofMonoidHom (QuotientGroup.lift _ π hπ) rfl
    (MonoidHom.ext fun z => by obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z; rfl)⟩

variable (Q A) in
/-- `Ext(Q, A)`: the classes of extensions of `ℤ`-modules. -/
abbrev Ext := Quotient (Extension.setoid (R := ℤ) (A := A) (C := Q))

variable (Q A) in
theorem exists_group : ∃ _ : AddCommGroup (Ext Q A),
    ∀ S T : Extension ℤ A Q, (⟦S⟧ + ⟦T⟧ : Ext Q A) = ⟦S.add T⟧ := by
  let π := Finsupp.linearCombination ℤ (id : Q → Q)
  have sp : Surjective π := fun x => ⟨Finsupp.single x 1, by simp [π]⟩
  obtain ⟨-, ⟨i, -, -, h, -⟩, -⟩ := certificate.{0, w} (A := A) (LinearMap.ker π).injective_subtype (LinearMap.exact_subtype_ker_map π) sp
    (Arche.Lessons.Homological.SharedA.freeResolution.{0, w} ℤ Q)
  exact ⟨i, h⟩

/-- The sum of `mod.homological.baer-sum` makes `Ext(Q, A)` a commutative group. -/
instance : AddCommGroup (Ext Q A) := (exists_group Q A).choose

theorem add_mk (S T : Extension ℤ A Q) : (⟦S⟧ + ⟦T⟧ : Ext Q A) = ⟦S.add T⟧ :=
  (exists_group Q A).choose_spec S T

variable (Q A) in
/-- The map of part (a): the class of an extension of modules goes to its class as an extension of
groups. Well defined and additive by Step 1. -/
def toH : Ext Q A →+ H Q A :=
  AddMonoidHom.mk' (Quotient.lift (fun S => cls (toGroup S)) fun S T h =>
      let ⟨e⟩ := (equivalent_iff S T).mpr h
      invariant e) (by
    rintro ⟨S⟩ ⟨T⟩
    change _ = cls (toGroup S) + cls (toGroup T)
    refine (congrArg _ (add_mk S T)).trans ?_
    obtain ⟨e⟩ := sum_equiv S T
    exact (invariant e).symm.trans (classes (toGroup S) (toGroup T)).1)

theorem toH_mk (S : Extension ℤ A Q) : toH Q A ⟦S⟧ = cls (toGroup S) := rfl

/-- Step 1. The map is injective. -/
theorem toH_injective : Injective (toH Q A) := by
  rintro ⟨S⟩ ⟨T⟩ h
  exact Quotient.sound ((equivalent_iff S T).mp (equivalent h))

/-- An extension of groups with a commutative middle group is one of modules. -/
theorem of_commutative {G : Type w} [Group G] (T : GroupExtension (Multiplicative A) G (Up Q))
    [Acts T] (H : ∀ g h : G, g * h = h * g) :
    ∃ S : Extension ℤ A Q, Nonempty ((toGroup S).Equiv T) := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := H }
  let i : A →+ Additive G := AddMonoidHom.mk' (fun a => .ofMul (inc T a)) (inc_add (S := T))
  let p : Additive G →+ Q := AddMonoidHom.mk' (fun g => toAdd (T.rightHom g.toMul))
    fun g h => map_mul T.rightHom g.toMul h.toMul
  let S : Extension ℤ A Q :=
    { E := Additive G
      i := i.toIntLinearMap
      p := p.toIntLinearMap
      inj := T.inl_injective
      exact := fun g => (SetLike.ext_iff.mp T.range_inl_eq_ker_rightHom g).symm
      surj := T.rightHom_surjective }
  exact ⟨S, ⟨{ MulEquiv.refl G with
    inl_comm := rfl
    rightHom_comm := rfl }⟩⟩

/-- Step 2. The image consists of the classes whose alternating map is `0`. -/
theorem range_toH : (toH Q A).range = (skew (Q := Q) (A := A)).ker := by
  ext c
  constructor
  · rintro ⟨⟨S⟩, rfl⟩
    exact (skew_eq_zero_iff (toGroup S)).mpr fun g h => mul_comm g h
  · intro hc
    obtain ⟨G, _, T, _, rfl⟩ := realised c
    obtain ⟨S, ⟨e⟩⟩ := of_commutative T ((skew_eq_zero_iff T).mp hc)
    exact ⟨⟦S⟧, invariant e⟩

end Modules

end Arche.Lessons.Next.N9Extensions.SharedGroups
