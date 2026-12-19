import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Modules.TensorHom

noncomputable section
open MulOpposite
universe u v w x y z

/-- mod.tensor.balanced, the three relations with an arbitrary additive target. -/
structure Balanced (R : Type u) (M : Type w) (N : Type x) (G : Type z)
    [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module R N]
    [AddCommGroup G] where
  toFun : M → N → G
  left : ∀ a b n, toFun (a + b) n = toFun a n + toFun b n
  right : ∀ m a b, toFun m (a + b) = toFun m a + toFun m b
  balance : ∀ m (r : R) n, toFun (op r • m) n = toFun m (r • n)

/-- mod.tensor.balanced, compatibility with the second ring. -/
structure Bal (R : Type u) (S : Type v) (M : Type w) (N : Type x) (P : Type y)
    [Ring R] [Ring S] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module R N]
    [Module Sᵐᵒᵖ N] [AddCommGroup P] [Module Sᵐᵒᵖ P] extends Balanced R M N P where
  linear : ∀ m (s : S) n, toFun m (op s • n) = op s • toFun m n

/-- mod.tensor.balanced, turn any left module over a commutative ring around. -/
abbrev asRight (R : Type u) (M : Type w) [CommRing R] [AddCommGroup M] [Module R M] :
    Module Rᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite R).symm.toRingHom

/-- mod.tensor.balanced, commutative sides and the commuting actions. -/
theorem commutative_sides {R : Type u} {S : Type v} {M : Type w} {N : Type x}
    [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module S N] [SMulCommClass R S N] :
    letI := asRight R M
    letI := asRight S N
    (∀ (m : M) (r : R), op r • m = r • m) ∧
    (∀ (n : N) (s : S), op s • n = s • n) ∧
    ∀ (r : R) (n : N) (s : S), op s • (r • n) = r • (op s • n) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun r n s => (smul_comm r s n).symm⟩

/-- mod.tensor.curry.proof step 1, keep precomposition separate from value scalars. -/
def RightHom (S : Type v) (N : Type x) (P : Type y) [Ring S] [AddCommGroup N]
    [Module Sᵐᵒᵖ N] [AddCommGroup P] [Module Sᵐᵒᵖ P] := N →ₗ[Sᵐᵒᵖ] P

section Rings
variable {R : Type u} {S : Type v} {M : Type w} {N : Type x} {P : Type y} {G : Type z}
  [Ring R] [Ring S] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module R N]
  [Module Sᵐᵒᵖ N] [SMulCommClass R Sᵐᵒᵖ N] [AddCommGroup P] [Module Sᵐᵒᵖ P]
  [AddCommGroup G]

/-- mod.tensor.balanced, bimodule law. -/
theorem bimodule_law (r : R) (s : S) (n : N) :
    op s • (r • n) = r • (op s • n) := (smul_comm r (op s) n).symm

/-- mod.tensor.curry.proof step 1, pointwise group. -/
instance : AddCommGroup (RightHom S N P) := inferInstanceAs (AddCommGroup (N →ₗ[Sᵐᵒᵖ] P))

/-- mod.tensor.curry.proof step 1, recover the linear map. -/
def val (a : RightHom S N P) : N →ₗ[Sᵐᵒᵖ] P := a

/-- mod.tensor.curry.proof step 1, evaluation. -/
instance : CoeFun (RightHom S N P) (fun _ => N → P) := ⟨fun a => val a⟩

/-- mod.tensor.curry.proof step 1, equality by values. -/
theorem right_ext {a b : RightHom S N P} (h : ∀ n, a n = b n) : a = b :=
  LinearMap.ext (f := val a) (g := val b) h

/-- mod.tensor.curry.proof step 1, precomposition preserves S-linearity. -/
theorem pre_linear (a : RightHom S N P) (r : R) (s : S) (n : N) :
    a (r • (op s • n)) = op s • a (r • n) := by
  rw [← bimodule_law]
  exact map_smul (val a) _ _

/-- mod.tensor.curry.proof step 1, scalar on the argument. -/
instance : SMul Rᵐᵒᵖ (RightHom S N P) where
  smul r a := show N →ₗ[Sᵐᵒᵖ] P from
    { toFun := fun n => a (r.unop • n)
      map_add' := fun n n' => by rw [smul_add]; exact map_add (val a) _ _
      map_smul' := fun s n => pre_linear a r.unop s.unop n }

/-- mod.tensor.curry.proof step 1, product in its original order. -/
theorem pre_mul (a : RightHom S N P) (r r' : R) :
    op r' • (op r • a) = op (r * r') • a := by
  apply right_ext
  intro n
  change a (r • (r' • n)) = a ((r * r') • n)
  rw [mul_smul]

/-- mod.tensor.curry.proof step 1, right module by precomposition. -/
instance : Module Rᵐᵒᵖ (RightHom S N P) where
  one_smul a := right_ext fun n => congrArg (val a) (one_smul R n)
  mul_smul r s a := (pre_mul a s.unop r.unop).symm
  smul_zero _ := right_ext fun _ => rfl
  smul_add _ _ _ := right_ext fun _ => rfl
  add_smul r s a := right_ext fun n =>
    (congrArg (val a) (add_smul r.unop s.unop n)).trans (map_add (val a) _ _)
  zero_smul a := right_ext fun n =>
    (congrArg (val a) (zero_smul R n)).trans (map_zero (val a))

omit [SMulCommClass R Sᵐᵒᵖ N] in
/-- mod.tensor.curry.proof step 4, equality on pairs. -/
theorem bal_ext {a b : Bal R S M N P} (h : ∀ m n, a.toFun m n = b.toFun m n) :
    a = b := by
  obtain ⟨⟨f, _, _, _⟩, _⟩ := a
  obtain ⟨⟨g, _, _, _⟩, _⟩ := b
  have e : f = g := funext fun m => funext (h m)
  subst g
  rfl

/-- mod.tensor.curry.proof step 5, pointwise operations preserve all four rules. -/
instance : Zero (Bal R S M N P) where
  zero := ⟨⟨fun _ _ => 0, by intros; simp, by intros; simp, by intros; rfl⟩,
    by intros; simp⟩

/-- mod.tensor.curry.proof step 5, pointwise Add. -/
instance : Add (Bal R S M N P) where
  add a b :=
    { toFun := fun m n => a.toFun m n + b.toFun m n
      left := by intros; rw [a.left, b.left, add_add_add_comm]
      right := by intros; rw [a.right, b.right, add_add_add_comm]
      balance := by intros; rw [a.balance, b.balance]
      linear := by intros; rw [a.linear, b.linear, smul_add] }

/-- mod.tensor.curry.proof step 5, pointwise Neg. -/
instance : Neg (Bal R S M N P) where
  neg a :=
    { toFun := fun m n => -a.toFun m n
      left := by intros; rw [a.left, neg_add]
      right := by intros; rw [a.right, neg_add]
      balance := by intros; rw [a.balance]
      linear := by intros; rw [a.linear, smul_neg] }

/-- mod.tensor.curry.proof step 5, pointwise AddCommGroup. -/
instance : AddCommGroup (Bal R S M N P) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := bal_ext fun m n => add_assoc (a.toFun m n) (b.toFun m n) (c.toFun m n)
  add_comm a b := bal_ext fun m n => add_comm (a.toFun m n) (b.toFun m n)
  zero_add a := bal_ext fun m n => zero_add (a.toFun m n)
  add_zero a := bal_ext fun m n => add_zero (a.toFun m n)
  neg_add_cancel a := bal_ext fun m n => neg_add_cancel (a.toFun m n)

local notation "B" => Bal R S M N P
local notation "H" => (M →ₗ[Rᵐᵒᵖ] RightHom S N P)

/-- mod.tensor.curry.proof step 2, balance gives linearity in M. -/
def curry (f : B) : H where
  toFun m := show N →ₗ[Sᵐᵒᵖ] P from
    { toFun := f.toFun m
      map_add' := f.right m
      map_smul' := fun s n => f.linear m s.unop n }
  map_add' a b := right_ext (f.left a b)
  map_smul' r m := right_ext (f.balance m r.unop)

/-- mod.tensor.curry.proof step 3, linearity in M gives balance. -/
def uncurry (g : H) : B where
  toFun m n := g m n
  left a b n := by rw [map_add]; rfl
  right m := map_add (val (g m))
  balance m r n := by rw [map_smul]; rfl
  linear m s n := map_smul (val (g m)) (op s) n

/-- mod.tensor.curry.proof step 4, return to pairs. -/
theorem uncurry_curry (f : B) : uncurry (curry f) = f := bal_ext fun _ _ => rfl

/-- mod.tensor.curry.proof step 4, return to iterated Hom. -/
theorem curry_uncurry (g : H) : curry (uncurry g) = g :=
  LinearMap.ext fun _ => right_ext fun _ => rfl

/-- mod.tensor.curry.proof step 5, inverse preserves sums directly. -/
theorem uncurry_add (g h : H) : uncurry (g + h) = uncurry g + uncurry h :=
  bal_ext fun _ _ => rfl

/-- mod.tensor.curry.proof steps 4–5, additive equivalence. -/
def curryEquiv : B ≃+ H where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry
  map_add' _ _ := LinearMap.ext fun _ => right_ext fun _ => rfl

/-- mod.tensor.curry.proof step 6, vanishing on a zero argument. -/
theorem curry_zero (e : Subsingleton M ∨ Subsingleton N ∨ Subsingleton P) :
    Subsingleton B ∧ Subsingleton H := by
  have hz (f : B) (m : M) (n : N) : f.toFun m n = 0 := by
    rcases e with h | h | h
    · rw [h.elim m 0]
      exact add_left_cancel ((f.left 0 0 n).symm.trans (by rw [zero_add, add_zero]))
    · rw [h.elim n 0]
      exact add_left_cancel ((f.right m 0 0).symm.trans (by rw [zero_add, add_zero]))
    · exact h.elim _ _
  have : Subsingleton B := ⟨fun f g => bal_ext fun m n => (hz f m n).trans (hz g m n).symm⟩
  exact ⟨inferInstance, (curryEquiv : B ≃+ H).symm.injective.subsingleton⟩

/-- mod.tensor.curry.proof steps 1–6, all claims of mod.tensor.curry. -/
theorem curry_iso :
    (∀ (a : RightHom S N P) (r : R) n, (op r • a) n = a (r • n)) ∧
    (∀ (a : RightHom S N P) (r s : R), op s • (op r • a) = op (r * s) • a) ∧
    (∀ (f g : B) m n, (f + g).toFun m n = f.toFun m n + g.toFun m n) ∧
    (∀ (f : B) m n, curryEquiv f m n = f.toFun m n) ∧
    (∀ (g : H) m n, (curryEquiv.symm g).toFun m n = g m n) ∧
    (∀ f : B, curryEquiv.symm (curryEquiv f) = f) ∧
    (∀ g : H, curryEquiv (curryEquiv.symm g) = g) ∧
    (∀ f g : B, curryEquiv (f + g) = curryEquiv f + curryEquiv g) ∧
    (∀ g h : H, curryEquiv.symm (g + h) = curryEquiv.symm g + curryEquiv.symm h) ∧
    (Subsingleton M ∨ Subsingleton N ∨ Subsingleton P → Subsingleton B ∧ Subsingleton H) :=
  ⟨fun _ _ _ => rfl, pre_mul, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, uncurry_curry, curry_uncurry, map_add curryEquiv, uncurry_add, curry_zero⟩

open FreeAddCommGroup (of)
variable (R M N)

/-- mod.tensor.product, subgroup generated by exactly the three families. -/
def relations : AddSubgroup (FreeAddCommGroup (M × N)) :=
  AddSubgroup.closure (
    Set.range (fun p : M × M × N =>
      of (p.1 + p.2.1, p.2.2) - of (p.1, p.2.2) - of (p.2.1, p.2.2)) ∪
    Set.range (fun p : M × N × N =>
      of (p.1, p.2.1 + p.2.2) - of (p.1, p.2.1) - of (p.1, p.2.2)) ∪
    Set.range (fun p : M × R × N =>
      of (op p.2.1 • p.1, p.2.2) - of (p.1, p.2.1 • p.2.2)))

/-- mod.tensor.product, additive quotient. -/
def Tensor := FreeAddCommGroup (M × N) ⧸ relations R M N

/-- mod.tensor.product, inherited group. -/
instance : AddCommGroup (Tensor R M N) :=
  inferInstanceAs (AddCommGroup (FreeAddCommGroup (M × N) ⧸ relations R M N))

variable {M N}
/-- mod.tensor.product, class of a basis pair. -/
def pure (m : M) (n : N) : Tensor R M N := QuotientAddGroup.mk' (relations R M N) (of (m,n))

/-- mod.tensor.product, each generator vanishes in the quotient. -/
theorem pure_rules :
    (∀ (a b : M) (n : N), pure R (a + b) n = pure R a n + pure R b n) ∧
    (∀ (m : M) (a b : N), pure R m (a + b) = pure R m a + pure R m b) ∧
    (∀ (m : M) (r : R) (n : N), pure R (op r • m) n = pure R m (r • n)) := by
  let q : FreeAddCommGroup (M × N) →+ Tensor R M N := QuotientAddGroup.mk' (relations R M N)
  have kill (a) (h : a ∈ relations R M N) : q a = 0 :=
    (QuotientAddGroup.eq_zero_iff a).mpr h
  refine ⟨fun a b n => ?_, fun m a b => ?_, fun m r n => ?_⟩
  · have h := kill _ (AddSubgroup.subset_closure (Or.inl (Or.inl ⟨(a,b,n), rfl⟩)))
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm (q _) (q _)] at h
    exact h
  · have h := kill _ (AddSubgroup.subset_closure (Or.inl (Or.inr ⟨(m,a,b), rfl⟩)))
    rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm (q _) (q _)] at h
    exact h
  · have h := kill _ (AddSubgroup.subset_closure (Or.inr ⟨(m,r,n), rfl⟩))
    rw [map_sub, sub_eq_zero] at h
    exact h

/-- mod.tensor.product, balanced pairing. -/
def pureBalanced : Balanced R M N (Tensor R M N) :=
  ⟨pure R, (pure_rules R).1, (pure_rules R).2.1, (pure_rules R).2.2⟩

variable {R}
/-- mod.tensor.hom.proof step 1, kill the generators before passing to the quotient. -/
def descend (f : Balanced R M N G) : Tensor R M N →+ G := by
  let l := FreeAddCommGroup.lift (fun p : M × N => f.toFun p.1 p.2)
  refine QuotientAddGroup.lift (relations R M N) l ?_
  unfold relations
  rw [AddSubgroup.closure_le]
  rintro _ ((⟨⟨a,b,n⟩, rfl⟩ | ⟨⟨m,a,b⟩, rfl⟩) | ⟨⟨m,r,n⟩, rfl⟩)
  · simp [AddMonoidHom.mem_ker, l, f.left, add_sub_cancel_left]
  · simp [AddMonoidHom.mem_ker, l, f.right, add_sub_cancel_left]
  · simp [AddMonoidHom.mem_ker, l, f.balance]

/-- mod.tensor.hom.proof step 1, evaluation on a generator. -/
theorem descend_pure (f : Balanced R M N G) (m : M) (n : N) :
    descend f (pure R m n) = f.toFun m n :=
  FreeAddCommGroup.lift_apply_of (fun p : M × N => f.toFun p.1 p.2) (m,n)

/-- mod.tensor.hom.proof step 1, generation descends from the free group. -/
theorem pure_generates :
    AddSubgroup.closure (Set.range fun p : M × N => pure R p.1 p.2) = ⊤ := by
  let q : FreeAddCommGroup (M × N) →+ Tensor R M N := QuotientAddGroup.mk' (relations R M N)
  apply top_unique
  intro t ht
  clear ht
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (relations R M N) t
  change q a ∈ AddSubgroup.closure (Set.range fun p : M × N => pure R p.1 p.2)
  induction a using FreeAddCommGroup.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of p => exact AddSubgroup.subset_closure ⟨p, rfl⟩
  | neg _ ih => rw [map_neg]; exact neg_mem ih
  | add _ _ h k => rw [map_add]; exact add_mem h k

/-- mod.tensor.hom.proof step 1, compare maps on generators. -/
theorem hom_ext {f g : Tensor R M N →+ G}
    (h : ∀ m n, f (pure R m n) = g (pure R m n)) : f = g := by
  apply AddMonoidHom.eq_of_eqOn_dense pure_generates
  rintro _ ⟨⟨m,n⟩, rfl⟩
  exact h m n

/-- mod.tensor.hom.proof step 1, universal property with arbitrary target group. -/
theorem descend_unique (f : Balanced R M N G) :
    ∃! h : Tensor R M N →+ G, ∀ m n, h (pure R m n) = f.toFun m n :=
  ⟨descend f, descend_pure f, fun _ h =>
    hom_ext fun m n => (h m n).trans (descend_pure f m n).symm⟩

variable (R)
/-- mod.tensor.hom.proof step 2, descend the action in the second variable. -/
def rho (s : S) : Tensor R M N →+ Tensor R M N :=
  descend (R := R) (M := M) (N := N)
    { toFun := fun m n => pure R m (op s • n)
      left := fun a b n => (pure_rules R).1 a b _
      right := fun m a b => by rw [smul_add, (pure_rules R).2.1]
      balance := fun m r n => by rw [(pure_rules R).2.2, bimodule_law] }

/-- mod.tensor.hom.proof step 2, action on pure tensors. -/
theorem rho_pure (s : S) (m : M) (n : N) :
    rho R s (pure R m n) = pure R m (op s • n) := by
  unfold rho
  rw [descend_pure]

/-- mod.tensor.hom.proof step 2, right multiplication order. -/
theorem rho_mul (s t : S) :
    (rho R t).comp (rho R s) = (rho R (s * t) : Tensor R M N →+ _) := by
  apply hom_ext
  intro m n
  rw [AddMonoidHom.comp_apply, rho_pure, rho_pure, rho_pure, ← mul_smul, op_mul]

/-- mod.tensor.hom.proof step 2, unit. -/
theorem rho_one : rho R (1 : S) = AddMonoidHom.id (Tensor R M N) := by
  apply hom_ext
  intro m n
  rw [rho_pure, op_one, one_smul, AddMonoidHom.id_apply]

/-- mod.tensor.hom.proof step 2, distributivity in the scalar. -/
theorem rho_add (s t : S) :
    rho R (s + t) = (rho R s + rho R t : Tensor R M N →+ _) := by
  apply hom_ext
  intro m n
  rw [AddMonoidHom.add_apply, rho_pure, rho_pure, rho_pure, op_add, add_smul,
    (pure_rules R).2.1]

variable {R}
/-- mod.tensor.hom.proof step 2, assemble the right action. -/
instance : Module Sᵐᵒᵖ (Tensor R M N) where
  smul s t := rho R s.unop t
  smul_zero s := map_zero (rho R s.unop)
  smul_add s := map_add (rho R s.unop)
  one_smul t := DFunLike.congr_fun (rho_one (S := S) R) t
  mul_smul s t a := DFunLike.congr_fun (rho_mul R t.unop s.unop).symm a
  add_smul s t a := DFunLike.congr_fun (rho_add R s.unop t.unop) a
  zero_smul a := by
    have h := DFunLike.congr_fun (rho_add R (0 : S) 0) a
    rw [zero_add, AddMonoidHom.add_apply] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

local notation "L" => (Tensor R M N →ₗ[Sᵐᵒᵖ] P)

/-- mod.tensor.hom.proof step 3, restrict to pairs. -/
def restrict (t : L) : B where
  toFun m n := t (pure R m n)
  left a b n := by rw [(pure_rules R).1, map_add]
  right m a b := by rw [(pure_rules R).2.1, map_add]
  balance m r n := by rw [(pure_rules R).2.2]
  linear m s n := by rw [← rho_pure]; exact map_smul t (op s) _

/-- mod.tensor.hom.proof step 4, compare the two additive composites on generators. -/
def extend (f : B) : L where
  toFun := descend f.toBalanced
  map_add' := map_add (descend f.toBalanced)
  map_smul' s a := by
    let d := descend f.toBalanced
    have h : d.comp (rho R s.unop) = (DistribSMul.toAddMonoidHom P s).comp d := by
      apply hom_ext
      intro m n
      change descend f.toBalanced (rho R s.unop (pure R m n)) =
        s • descend f.toBalanced (pure R m n)
      rw [rho_pure, descend_pure, descend_pure]
      exact f.linear m s.unop n
    exact DFunLike.congr_fun h a

/-- mod.tensor.hom.proof step 5, return to pairs. -/
theorem restrict_extend (f : B) : restrict (extend f) = f :=
  bal_ext (descend_pure f.toBalanced)

/-- mod.tensor.hom.proof step 5, return to the tensor product by uniqueness. -/
theorem extend_restrict (t : L) : extend (restrict t) = t := by
  have h : descend (restrict t).toBalanced = t.toAddMonoidHom :=
    hom_ext (descend_pure (restrict t).toBalanced)
  exact LinearMap.ext fun a => DFunLike.congr_fun h a

/-- mod.tensor.hom.proof step 5, sums restrict pointwise. -/
theorem restrict_add (t u : L) : restrict (t + u) = restrict t + restrict u :=
  bal_ext fun _ _ => rfl

/-- mod.tensor.hom.proof step 5, restriction equivalence. -/
def restrictEquiv : L ≃+ B where
  toFun := restrict
  invFun := extend
  left_inv := extend_restrict
  right_inv := restrict_extend
  map_add' := restrict_add

/-- mod.tensor.hom.proof step 6, compose with currying. -/
def tensorHom : L ≃+ H := restrictEquiv.trans curryEquiv

/-- mod.tensor.hom.proof step 6, inverse evaluated on generators. -/
theorem inverse_pure (g : H) (m : M) (n : N) :
    tensorHom.symm g (pure R m n) = g m n :=
  descend_pure (uncurry g).toBalanced m n

variable (R S M N P)
/-- mod.tensor.hom.proof steps 1–6, mod.tensor.hom parts 1 and 2. -/
abbrev GeneralClaim : Prop :=
    (∀ (m : M) (n : N) (s : S), op s • pure R m n = pure R m (op s • n)) ∧
    (∀ (t : L) m n, tensorHom t m n = t (pure R m n)) ∧
    (∀ (g : H) m n, tensorHom.symm g (pure R m n) = g m n) ∧
    (∀ (g : H) (h : Tensor R M N →+ P), (∀ m n, h (pure R m n) = g m n) →
      h = (tensorHom.symm g).toAddMonoidHom) ∧
    (∀ t : L, tensorHom.symm (tensorHom t) = t) ∧
    (∀ g : H, tensorHom (tensorHom.symm g) = g) ∧
    (∀ t u : L, tensorHom (t + u) = tensorHom t + tensorHom u) ∧
    (∀ g h : H, tensorHom.symm (g + h) = tensorHom.symm g + tensorHom.symm h) ∧
    (Subsingleton M ∨ Subsingleton N ∨ Subsingleton P → Subsingleton L ∧ Subsingleton H)

variable {R S M N P}
/-- mod.tensor.hom.proof steps 1–6, packaged conclusions. -/
theorem tensor_hom : GeneralClaim R S M N P := by
  refine ⟨fun m n s => rho_pure R s m n, fun _ _ _ => rfl, inverse_pure,
    fun g _ h => hom_ext fun m n => (h m n).trans (inverse_pure g m n).symm,
    tensorHom.symm_apply_apply, tensorHom.apply_symm_apply, map_add tensorHom,
    map_add tensorHom.symm, ?_⟩
  intro e
  have : Subsingleton H := (curry_zero (R := R) (S := S) e).2
  exact ⟨(tensorHom : L ≃+ H).injective.subsingleton, this⟩

end Rings

section Commutative
variable {R : Type u} {M : Type w} {N : Type x} {P : Type y} [CommRing R]
  [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
  [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P] [IsCentralScalar R P]

/-- mod.tensor.hom.proof step 7, centrality gives the bimodule law. -/
theorem central_law (r s : R) (n : N) : op s • (r • n) = r • (op s • n) := by
  rw [op_smul_eq_smul, op_smul_eq_smul, smul_comm]

/-- mod.tensor.hom.proof step 7, scale a right-linear map and check the laws on values. -/
@[instance_reducible] def valueModule {A : Type w} {B : Type y} [AddCommGroup A] [Module Rᵐᵒᵖ A]
    [AddCommGroup B] [Module Rᵐᵒᵖ B] [Module R B]
    (commute : ∀ (r s : R) (b : B), op s • (r • b) = r • (op s • b)) :
    Module R (A →ₗ[Rᵐᵒᵖ] B) where
  smul r t := {
    toFun := fun a => r • t a
    map_add' := fun a b => by rw [map_add, smul_add]
    map_smul' := fun s a => (congrArg (r • ·) (map_smul t s a)).trans
      (commute r s.unop (t a)).symm }
  one_smul t := LinearMap.ext fun a => one_smul R (t a)
  mul_smul r s t := LinearMap.ext fun a => mul_smul r s (t a)
  smul_zero r := LinearMap.ext fun _ => smul_zero r
  smul_add r t u := LinearMap.ext fun a => smul_add r (t a) (u a)
  add_smul r s t := LinearMap.ext fun a => add_smul r s (t a)
  zero_smul t := LinearMap.ext fun a => zero_smul R (t a)

/-- mod.tensor.hom.proof step 7, scale values using centrality in P. -/
instance : Module R (RightHom R N P) :=
  valueModule (A := N) (B := P) central_law

/-- mod.tensor.hom.proof step 7, value scaling commutes with argument scaling. -/
instance : SMulCommClass Rᵐᵒᵖ R (RightHom R N P) :=
  ⟨fun _ _ _ => right_ext fun _ => rfl⟩

omit [Module R N] [IsCentralScalar R N] in
/-- mod.tensor.hom.proof step 7, evaluation of value scaling. -/
theorem value_smul (r : R) (a : RightHom R N P) (n : N) : (r • a) n = r • a n := rfl

/-- mod.tensor.hom.proof step 7, precomposition agrees with scaling the output. -/
theorem pre_eq_value (r : R) (a : RightHom R N P) : op r • a = r • a := by
  apply right_ext
  intro n
  calc
    _ = a (r • n) := rfl
    _ = a (op r • n) := by rw [op_smul_eq_smul]
    _ = op r • a n := map_smul (val a) _ _
    _ = r • a n := op_smul_eq_smul _ _
    _ = _ := (value_smul r a n).symm

local notation "D" => (Tensor R M N →ₗ[Rᵐᵒᵖ] P)
local notation "C" => (M →ₗ[Rᵐᵒᵖ] RightHom R N P)

/-- mod.tensor.hom.proof step 7, scaling ψ(m) commutes with precomposition by s. -/
theorem scale_pre (r s : R) (a : RightHom R N P) :
    op s • (r • a) = r • (op s • a) :=
  right_ext fun n => value_smul r a (s • n)

local notation "domainAction" => valueModule (A := Tensor R M N) (B := P) central_law
local notation "targetAction" => valueModule (A := M) (B := RightHom R N P) scale_pre

/-- mod.tensor.hom.proof step 7, the same equivalence respects value scaling. -/
def tensorHomLinear [Module R M] [IsCentralScalar R M] :
    letI : Module R D := domainAction
    letI : Module R C := targetAction
    D ≃ₗ[R] C :=
  letI : Module R D := domainAction
  letI : Module R C := targetAction
  { toAddEquiv := tensorHom
    map_smul' := fun _ _ => LinearMap.ext fun _ => right_ext fun _ => rfl }

variable (R M N P) [Module R M] [IsCentralScalar R M]
/-- mod.tensor.hom.proof step 7, mod.tensor.hom part 3. -/
abbrev CentralClaim : Prop :=
    letI : Module R D := domainAction
    letI : Module R C := targetAction
    (∀ (r : R) (a : RightHom R N P), op r • a = r • a) ∧
    (∀ (r : R) (t : D) a, (r • t) a = r • t a) ∧
    (∀ (r : R) (g : C) m n, (r • g) m n = r • g m n) ∧
    (∀ t : D, tensorHomLinear t = tensorHom t) ∧
    (∀ (t : D) m n, tensorHomLinear t m n = t (pure R m n)) ∧
    (∀ (r : R) (t : D), tensorHomLinear (r • t) = r • tensorHomLinear t) ∧
    (∀ t : D, tensorHomLinear.symm (tensorHomLinear t) = t) ∧
    (∀ g : C, tensorHomLinear (tensorHomLinear.symm g) = g)

variable {R M N P}
/-- mod.tensor.hom.proof step 7, packaged conclusions. -/
theorem tensor_hom_commutative : CentralClaim R M N P :=
  letI : Module R D := domainAction
  letI : Module R C := targetAction
  ⟨pre_eq_value, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun r t => map_smul tensorHomLinear r t, tensorHomLinear.symm_apply_apply,
    tensorHomLinear.apply_symm_apply⟩
end Commutative

/-- mod.tensor.hom.proof steps 1–7, all three parts with independent quantifiers. -/
theorem tensor_hom_all :
    (∀ (R : Type u) (S : Type v) (M : Type w) (N : Type x) (P : Type y)
      [Ring R] [Ring S] [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module R N]
      [Module Sᵐᵒᵖ N] [SMulCommClass R Sᵐᵒᵖ N] [AddCommGroup P] [Module Sᵐᵒᵖ P],
      GeneralClaim R S M N P) ∧
    (∀ (R : Type u) (M : Type w) (N : Type x) (P : Type y) [CommRing R]
      [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
      [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
      [AddCommGroup P] [Module R P] [Module Rᵐᵒᵖ P] [IsCentralScalar R P],
      CentralClaim R M N P) := by
  constructor
  · intros; exact tensor_hom
  · intros; exact tensor_hom_commutative

/-- mod.tensor.hom.proof, Where the hypotheses enter. The twisted right action
commutes with left multiplication but disagrees with it on a coordinate idempotent. -/
theorem twisted_sides :
    let R := ℤ × ℤ
    ∃ m : Module Rᵐᵒᵖ R,
      let act := @SMul.smul Rᵐᵒᵖ R m.toSMul
      (∀ r n : R, act (op r) n = n * r.swap) ∧
      (∀ r s n : R, act (op s) (r • n) = r • act (op s) n) ∧
      (let a : R := (1, 1)
       let r : R := (1, 0)
       act (op r) a = (0, 1) ∧ r • a = (1, 0) ∧ act (op r) a ≠ r • a) := by
  let R := ℤ × ℤ
  let m : Module Rᵐᵒᵖ R := {
    smul := fun s n => n * s.unop.swap
    one_smul := fun n => mul_one n
    mul_smul := fun a b n => (mul_assoc n b.unop.swap a.unop.swap).symm
    smul_zero := fun s => zero_mul s.unop.swap
    smul_add := fun s a b => add_mul a b s.unop.swap
    add_smul := fun a b n => mul_add n a.unop.swap b.unop.swap
    zero_smul := fun n => mul_zero n }
  let act := @SMul.smul Rᵐᵒᵖ R m.toSMul
  have formula (r n : R) : act (op r) n = n * r.swap := rfl
  have law (r s n : R) : act (op s) (r • n) = r • act (op s) n :=
    mul_assoc r n s.swap
  let a : R := (1, 1)
  let r : R := (1, 0)
  have xr : act (op r) a = (0, 1) := rfl
  have rx : r • a = (1, 0) := rfl
  have different : act (op r) a ≠ r • a := fun h =>
    (zero_ne_one : (0 : ℤ) ≠ 1) (congrArg Prod.fst (xr.symm.trans (h.trans rx)))
  exact ⟨m, formula, law, xr, rx, different⟩

end
end Arche.Lessons.Modules.TensorHom
