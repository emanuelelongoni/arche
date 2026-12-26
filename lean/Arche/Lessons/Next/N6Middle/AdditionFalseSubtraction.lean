import Arche.Lessons.Next.N6Middle.AdditionForced
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.GroupTheory.Congruence.Basic

/-!
The category of commutative monoids: sum and product agree, and there is no subtraction.
`compare`, `plus` and `Middle` are the words of `AdditionForced`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Middle.AdditionFalseSubtraction

open CategoryTheory Limits AdditionForced

/-- The refuted claim: all hypotheses except (ii) give an abelian group under `plus`. -/
def Claim : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [HasZeroObject C] [HasZeroMorphisms C] [HasBinaryProducts C]
    [HasBinaryCoproducts C] [HasKernels C] [HasCokernels C] [∀ A B : C, IsIso (compare A B)]
    (X Y : C), ∃ G : AddCommGroup (X ⟶ Y), ∀ f g : X ⟶ Y, (letI := G; f + g) = plus f g

/-! ### Step 1: the hypotheses -/

abbrev M := AddCommMonCat.{0}

abbrev arrow {A B : Type} [AddCommMonoid A] [AddCommMonoid B] (f : A →+ B) :
    AddCommMonCat.of A ⟶ AddCommMonCat.of B := AddCommMonCat.ofHom f

theorem isZero : IsZero (AddCommMonCat.of PUnit.{1}) where
  unique_to Y := ⟨⟨⟨arrow 0⟩, fun f => by
    ext x; rw [Subsingleton.elim x 0]
    exact (map_zero f.hom).trans (map_zero (AddCommMonCat.Hom.hom _)).symm⟩⟩
  unique_from Y := ⟨⟨⟨AddCommMonCat.ofHom 0⟩, fun f => by ext x⟩⟩

instance : HasZeroObject M := ⟨_, isZero⟩

instance : HasZeroMorphisms M where
  zero X Y := ⟨AddCommMonCat.ofHom 0⟩
  comp_zero _ _ := rfl
  zero_comp X _ _ f := by ext x; exact map_zero f.hom

theorem zero_apply {A B : M} (x : A) : (0 : A ⟶ B).hom x = 0 := rfl

abbrev fst (A B : M) : AddCommMonCat.of (A × B) ⟶ A := AddCommMonCat.ofHom (AddMonoidHom.fst A B)
abbrev snd (A B : M) : AddCommMonCat.of (A × B) ⟶ B := AddCommMonCat.ofHom (AddMonoidHom.snd A B)
abbrev inl (A B : M) : A ⟶ AddCommMonCat.of (A × B) := AddCommMonCat.ofHom (AddMonoidHom.inl A B)
abbrev inr (A B : M) : B ⟶ AddCommMonCat.of (A × B) := AddCommMonCat.ofHom (AddMonoidHom.inr A B)

/-- The set of pairs is a product. -/
def product (A B : M) : IsLimit (BinaryFan.mk (fst A B) (snd A B)) :=
  BinaryFan.IsLimit.mk _ (fun f g => AddCommMonCat.ofHom (f.hom.prod g.hom))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun f g m h₁ h₂ => by
      subst h₁ h₂; rfl)

/-- It is also a sum: `f` and `g` give `(a, b) ↦ f(a) + g(b)` and no other. -/
def sum (A B : M) : IsColimit (BinaryCofan.mk (inl A B) (inr A B)) :=
  BinaryCofan.IsColimit.mk _ (fun f g => AddCommMonCat.ofHom (f.hom.coprod g.hom))
    (fun f g => by ext a; change f.hom a + g.hom 0 = _; rw [map_zero, add_zero])
    (fun f g => by ext b; change f.hom 0 + g.hom b = _; rw [map_zero, zero_add])
    (fun f g m h₁ h₂ => by
      subst h₁ h₂
      ext ⟨a, b⟩
      change m.hom (a, b) = m.hom (a, 0) + m.hom (0, b)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add])

instance : HasBinaryProducts M :=
  have (A B : M) : HasLimit (pair A B) := ⟨⟨_, product A B⟩⟩
  hasBinaryProducts_of_hasLimit_pair M

instance : HasBinaryCoproducts M :=
  have (A B : M) : HasColimit (pair A B) := ⟨⟨_, sum A B⟩⟩
  hasBinaryCoproducts_of_hasColimit_pair M

/-- With this product and this sum `c` is the identity. -/
instance compare_iso (A B : M) : IsIso (compare A B) :=
  (compare_iff (sum A B) (product A B) (𝟙 _) rfl rfl rfl rfl).2 inferInstance

/-- The inclusion of the set of all `a` with `f(a) = 0`. -/
abbrev ker {A B : M} (f : A ⟶ B) : AddCommMonCat.of (AddMonoidHom.mker f.hom) ⟶ A :=
  AddCommMonCat.ofHom (AddMonoidHom.mker f.hom).subtype

theorem ker_comp {A B : M} (f : A ⟶ B) : ker f ≫ f = 0 := by ext x; exact x.2

def kernelLimit {A B : M} (f : A ⟶ B) : IsLimit (KernelFork.ofι (ker f) (ker_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun a ha => AddCommMonCat.ofHom (a.hom.codRestrict _ fun x =>
      congrArg (fun t => AddCommMonCat.Hom.hom t x) ha))
    (fun _ _ => rfl)
    (fun a ha b hb => by subst hb; rfl)

/-- The smallest congruence with `f(a) ∼ 0` for all `a`. -/
abbrev con {A B : M} (f : A ⟶ B) : AddCon B := addConGen fun x y => ∃ a, f.hom a = x ∧ y = 0

abbrev coker {A B : M} (f : A ⟶ B) : B ⟶ AddCommMonCat.of (con f).Quotient :=
  AddCommMonCat.ofHom (con f).mk'

theorem comp_coker {A B : M} (f : A ⟶ B) : f ≫ coker f = 0 := by
  ext a
  exact (AddCon.eq (con f)).2 (AddConGen.Rel.of _ _ ⟨a, rfl, rfl⟩)

def cokernelColimit {A B : M} (f : A ⟶ B) :
    IsColimit (CokernelCofork.ofπ (coker f) (comp_coker f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => AddCommMonCat.ofHom ((con f).lift g.hom (AddCon.addConGen_le.2 (by
      rintro x y ⟨a, rfl, rfl⟩
      exact (congrArg (fun t => AddCommMonCat.Hom.hom t a) hg).trans (map_zero g.hom).symm))))
    (fun _ _ => rfl)
    (fun g hg b hb => by
      subst hb
      ext x
      rfl)

instance : HasKernels M := ⟨fun f => ⟨⟨_, kernelLimit f⟩⟩⟩
instance : HasCokernels M := ⟨fun f => ⟨⟨_, cokernelColimit f⟩⟩⟩

/-! ### Step 2: no minus -/

theorem plus_apply {X Y : M} (f g : X ⟶ Y) (x : X) : (plus f g).hom x = f.hom x + g.hom x := by
  have e : plus f g = AddCommMonCat.ofHom (f.hom.prod g.hom) ≫
      AddCommMonCat.ofHom ((AddMonoidHom.id Y).coprod (AddMonoidHom.id Y)) :=
    plus_concrete (sum Y Y) (p := fst Y Y) (q := snd Y Y) rfl rfl rfl rfl
      (AddCommMonCat.ofHom (f.hom.prod g.hom)) rfl rfl
      (AddCommMonCat.ofHom ((AddMonoidHom.id Y).coprod (AddMonoidHom.id Y)))
      (by ext y; exact add_zero y) (by ext y; exact zero_add y)
  rw [e]
  rfl

abbrev N : M := AddCommMonCat.of ℕ

theorem no_negative (g : N ⟶ N) : plus (𝟙 N) g ≠ 0 := by
  intro h
  have h1 := congrArg (fun t => AddCommMonCat.Hom.hom t (1 : ℕ)) h
  have h2 : (1 : ℕ) + (g.hom (1 : ℕ) : ℕ) = 0 := (plus_apply (𝟙 N) g (1 : ℕ)).symm.trans h1
  omega

theorem no_group : ¬ ∃ G : AddCommGroup (N ⟶ N), ∀ f g : N ⟶ N, (letI := G; f + g) = plus f g := by
  rintro ⟨G, hG⟩
  -- the neutral element is the arrow `0`
  have e : (0 : N ⟶ N) = G.zero := (zero_plus _).symm.trans ((hG _ _).symm.trans (G.add_zero _)) |>.symm
  exact no_negative (G.neg (𝟙 N)) ((hG _ _).symm.trans
    ((G.add_comm _ _).trans ((G.neg_add_cancel _).trans e.symm)))

/-! ### Step 3: where (ii) fails -/

/-- `s(a, b) = (a + b, b)`. -/
def s : AddCommMonCat.of (ℕ × ℕ) ⟶ AddCommMonCat.of (ℕ × ℕ) :=
  arrow { toFun := fun x => (x.1 + x.2, x.2)
          map_zero' := rfl
          map_add' := fun x y => Prod.ext (by change _ + _ = _ + _ + (_ + _); simp; omega) rfl }

theorem s_apply (a b : ℕ) : s.hom (a, b) = (a + b, b) := rfl

theorem s_kernel : kernel.ι s = 0 := by
  refine AddCommMonCat.hom_ext (AddMonoidHom.ext fun x => ?_)
  have h : s.hom ((kernel.ι s).hom x) = 0 :=
    congrArg (fun t => AddCommMonCat.Hom.hom t x) (kernel.condition s)
  change (kernel.ι s).hom x = 0
  generalize (kernel.ι s).hom x = y at h ⊢
  obtain ⟨a, b⟩ := y
  have h₁ : a + b = 0 := congrArg Prod.fst h
  exact Prod.ext (by change a = 0; omega) (by change b = 0; omega)

theorem s_out {T : M} (t : AddCommMonCat.of (ℕ × ℕ) ⟶ T) (h : s ≫ t = 0) : t = 0 := by
  have val (x : ℕ × ℕ) : t.hom (s.hom x) = 0 := congrArg (fun u => AddCommMonCat.Hom.hom u x) h
  have h₁ : t.hom ((1, 0) : ℕ × ℕ) = 0 := val (1, 0)
  have h₂ : t.hom ((1, 1) : ℕ × ℕ) = 0 := val (0, 1)
  have h₃ : t.hom ((0, 1) : ℕ × ℕ) = 0 := by
    calc t.hom ((0, 1) : ℕ × ℕ) = t.hom ((1, 0) : ℕ × ℕ) + t.hom ((0, 1) : ℕ × ℕ) := by
          rw [h₁, zero_add]
      _ = t.hom ((1, 1) : ℕ × ℕ) := (map_add t.hom ((1, 0) : ℕ × ℕ) (0, 1)).symm
      _ = 0 := h₂
  ext ⟨a, b⟩
  have e : ((a, b) : ℕ × ℕ) = a • ((1, 0) : ℕ × ℕ) + b • ((0, 1) : ℕ × ℕ) := by simp
  change t.hom ((a, b) : ℕ × ℕ) = 0
  rw [e]
  refine (map_add t.hom _ _).trans ?_
  rw [map_nsmul, map_nsmul, h₁, h₃, nsmul_zero, nsmul_zero, add_zero]

theorem s_not_onto : ¬ ∃ x, s.hom x = ((0, 1) : ℕ × ℕ) := by
  rintro ⟨⟨a, b⟩, h⟩
  have h₁ : a + b = 0 := congrArg Prod.fst h
  have h₂ : b = 1 := congrArg Prod.snd h
  omega

theorem s_not_iso : ¬ IsIso s := fun _ => s_not_onto ⟨(inv s).hom ((0, 1) : ℕ × ℕ),
  congrArg (fun t => AddCommMonCat.Hom.hom t ((0, 1) : ℕ × ℕ)) (IsIso.inv_hom_id s)⟩

/-- `cat.middle.false-subtraction.witness`. The claim is false, and commutative monoids show it. They
have the zero object `{0}`, the pairs as product and as sum, `c` an isomorphism, the kernels and
cokernels of the prose. The sum of the definition is `f(x) + g(x)`, and the identity of `ℕ` has no
negative. Hypothesis (ii) fails for `s(a, b) = (a + b, b)`. -/
theorem falseSubtraction :
    ¬ Claim ∧
    -- step 1
    IsZero (AddCommMonCat.of PUnit.{1}) ∧
    (∀ A B : M, Nonempty (IsLimit (BinaryFan.mk (fst A B) (snd A B))) ∧
      Nonempty (IsColimit (BinaryCofan.mk (inl A B) (inr A B))) ∧ IsIso (compare A B)) ∧
    (∀ {A B : M} (f : A ⟶ B), Nonempty (IsLimit (KernelFork.ofι (ker f) (ker_comp f))) ∧
      Nonempty (IsColimit (CokernelCofork.ofπ (coker f) (comp_coker f)))) ∧
    -- step 2
    (∀ {X Y : M} (f g : X ⟶ Y) (x : X), (plus f g).hom x = f.hom x + g.hom x) ∧
    (∀ g : N ⟶ N, plus (𝟙 N) g ≠ 0) ∧
    -- step 3
    (kernel.ι s = 0 ∧ cokernel.π s = 0 ∧ (¬ ∃ x, s.hom x = ((0, 1) : ℕ × ℕ)) ∧
      ∀ h, Middle s h → ¬ IsIso h) :=
  ⟨fun claim => no_group (claim M N N), isZero,
    fun A B => ⟨⟨product A B⟩, ⟨sum A B⟩, inferInstance⟩,
    fun f => ⟨⟨kernelLimit f⟩, ⟨cokernelColimit f⟩⟩, plus_apply, no_negative,
    s_kernel, s_out _ (cokernel.condition s), s_not_onto, fun _ hh iso =>
      s_not_iso ((iso_iff_middle s_kernel (s_out _ (cokernel.condition s)) hh).2 iso)⟩

end Arche.Lessons.Next.N6Middle.AdditionFalseSubtraction
