import Arche.Lessons.KTheory.Tensor
import Arche.Lessons.VectorBundles.Complement
import Mathlib.Algebra.Ring.MinimalAxioms

/-! `top.bundles.k-ring.proof`: the ring `K(X)`.  The fibres are in `Type`, the base in any
universe. -/

namespace Arche.Lessons.KTheory.Ring

open Set Topology
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Shared Tensor

universe u v

noncomputable section

variable {X : Type u} [TopologicalSpace X]

/-- The complex vector bundles over `X`. -/
abbrev Bun (X : Type u) [TopologicalSpace X] := VBundle.{u, 0} ℂ X

/-- The trivial bundle of rank `n`. -/
abbrev triv (X : Type u) [TopologicalSpace X] (n : ℕ) : Bun X := trivial ℂ X n

/-! ### The rules for isomorphism classes -/

/-- Sums, on given fibres: these maps are clear. -/
def sumComm (E F : Bun X) : Iso (E.sum F) (F.sum E) where
  lin x := LinearEquiv.prodComm ℂ (E.Fib x) (F.Fib x)
  cont := by
    have h := sum_continuous_iff (E := E) (F := F).1 continuous_id
    exact sum_continuous_iff.2 ⟨h.2, h.1⟩
  cont_symm := by
    have h := sum_continuous_iff (E := F) (F := E).1 continuous_id
    exact sum_continuous_iff.2 ⟨h.2, h.1⟩

def sumAssoc (E F G : Bun X) : Iso ((E.sum F).sum G) (E.sum (F.sum G)) where
  lin x := LinearEquiv.prodAssoc ℂ (E.Fib x) (F.Fib x) (G.Fib x)
  cont := by
    have h := sum_continuous_iff (E := E.sum F) (F := G).1 continuous_id
    have h' := sum_continuous_iff.1 h.1
    exact sum_continuous_iff.2 ⟨h'.1, sum_continuous_iff.2 ⟨h'.2, h.2⟩⟩
  cont_symm := by
    have h := sum_continuous_iff (E := E) (F := F.sum G).1 continuous_id
    have h' := sum_continuous_iff.1 h.2
    exact sum_continuous_iff.2 ⟨sum_continuous_iff.2 ⟨h.1, h'.1⟩, h'.2⟩

lemma zeroSum (E : Bun X) : Isom ((triv X 0).sum E) E :=
  VectorBundles.Cocycles.isom_of_bijective ⟨fun x => LinearMap.snd ℂ (Fin 0 → ℂ) (E.Fib x),
    (sum_continuous_iff (E := triv X 0) (F := E).1 continuous_id).2⟩ fun _ =>
    ⟨fun _ _ h => Prod.ext (Subsingleton.elim (α := Fin 0 → ℂ) _ _) h, fun b => ⟨(0, b), rfl⟩⟩

/-- `0 ⊗ E ≅ 0`: the fibres are `0`. -/
lemma zeroTensor (E : Bun X) : Isom (tensor (triv X 0) E) (triv X 0) := by
  have hs : ∀ x, Subsingleton (TensorProduct ℂ (Fin 0 → ℂ) (E.Fib x)) := fun _ => inferInstance
  refine VectorBundles.Cocycles.isom_of_bijective ⟨fun _ => 0, ?_⟩ fun x =>
    ⟨fun a b _ => (hs x).elim a b, fun b => ⟨0, Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩⟩
  exact trivial_continuous_iff.2 ⟨(tensor (triv X 0) E).cont_base, continuous_const⟩

/-- `k + l`, the trivial bundle, is the sum of `k` and `l`. -/
lemma trivSum (k l : ℕ) : Isom ((triv X k).sum (triv X l)) (triv X (k + l)) :=
  Isom.symm ⟨isoOfFrame (sumFrame (trivialFrame ℂ X k) (trivialFrame ℂ X l))⟩

/-- Isomorphism of bundles. -/
@[instance_reducible] def isoSetoid (X : Type u) [TopologicalSpace X] : Setoid (Bun X) :=
  ⟨Isom, ⟨Isom.refl, Isom.symm, Isom.trans⟩⟩

/-- The isomorphism classes of bundles. -/
def Cl (X : Type u) [TopologicalSpace X] := Quotient (isoSetoid X)

/-- The isomorphism class of `E`. -/
def cl (E : Bun X) : Cl X := Quotient.mk (isoSetoid X) E

lemma cl_eq {E F : Bun X} : cl E = cl F ↔ Isom E F := Quotient.eq (r := isoSetoid X)

instance : Zero (Cl X) := ⟨cl (triv X 0)⟩
instance : Add (Cl X) := ⟨Quotient.map₂ VBundle.sum fun _ _ h _ _ h' => Isom.sum h h'⟩

/-- The isomorphism classes satisfy the rules of a commutative ring, except that there are no
negative elements. -/
instance : CommSemiring (Cl X) where
  nsmul := nsmulRec
  mul := Quotient.map₂ tensor fun _ _ h _ _ h' => isom_tensor h h'
  one := cl (triv X 1)
  add_assoc := by
    rintro ⟨E⟩ ⟨F⟩ ⟨G⟩; exact cl_eq.2 ⟨sumAssoc E F G⟩
  add_comm := by rintro ⟨E⟩ ⟨F⟩; exact cl_eq.2 ⟨sumComm E F⟩
  zero_add := by rintro ⟨E⟩; exact cl_eq.2 (zeroSum E)
  add_zero := by rintro ⟨E⟩; exact cl_eq.2 (Isom.trans ⟨sumComm E _⟩ (zeroSum E))
  mul_assoc := by
    rintro ⟨E⟩ ⟨F⟩ ⟨G⟩; exact cl_eq.2 ⟨tensorAssoc E F G⟩
  mul_comm := by rintro ⟨E⟩ ⟨F⟩; exact cl_eq.2 ⟨tensorComm E F⟩
  one_mul := by rintro ⟨E⟩; exact cl_eq.2 ⟨oneTensor E⟩
  mul_one := by rintro ⟨E⟩; exact cl_eq.2 (Isom.trans ⟨tensorComm E _⟩ ⟨oneTensor E⟩)
  zero_mul := by rintro ⟨E⟩; exact cl_eq.2 (zeroTensor E)
  mul_zero := by rintro ⟨E⟩; exact cl_eq.2 (Isom.trans ⟨tensorComm E _⟩ (zeroTensor E))
  left_distrib := by
    rintro ⟨E⟩ ⟨F⟩ ⟨G⟩; exact cl_eq.2 ⟨tensorSum E F G⟩
  right_distrib := by
    rintro ⟨E⟩ ⟨F⟩ ⟨G⟩
    exact cl_eq.2 ((Isom.trans ⟨tensorComm (E.sum F) G⟩ ⟨tensorSum G E F⟩).trans
      (Isom.sum ⟨tensorComm G E⟩ ⟨tensorComm G F⟩))

lemma cl_sum (E F : Bun X) : cl (E.sum F) = cl E + cl F := rfl
lemma cl_tensor (E F : Bun X) : cl (tensor E F) = cl E * cl F := rfl

/-- The isomorphism classes form a set: over a compact Hausdorff space each bundle is given by a map
to `M_N(ℂ)`. -/
theorem small_Cl [CompactSpace X] [T2Space X] : Small.{u} (Cl X) := by
  let f : (Σ N : ℕ, {p : C(X, Matrix (Fin N) (Fin N) ℂ) // ∀ x, p x * p x = p x}) → Cl X :=
    fun a => cl (VectorBundles.Projections.proj a.2.1 a.2.2)
  refine small_of_surjective (f := f) ?_
  rintro ⟨E⟩
  obtain ⟨N, ⟨p, hp, -, hE⟩, -⟩ := VectorBundles.Complement.complement.{u, 0, 0} E
  exact ⟨⟨N, p, hp⟩, cl_eq.2 hE.symm⟩

/-! ### Step 1: the relation and the sum -/

/-- `(E, F)` and `(E', F')` are equivalent if `E ⊕ F' ⊕ G ≅ E' ⊕ F ⊕ G` for some `G`. -/
def Rel (p q : Bun X × Bun X) : Prop :=
  ∃ G : Bun X, Isom ((p.1.sum q.2).sum G) ((q.1.sum p.2).sum G)

lemma rel_iff {p q : Bun X × Bun X} :
    Rel p q ↔ ∃ G : Bun X, cl p.1 + cl q.2 + cl G = cl q.1 + cl p.2 + cl G :=
  exists_congr fun _ => cl_eq.symm

lemma rel_equivalence : Equivalence (Rel (X := X)) where
  refl p := ⟨triv X 0, Isom.refl _⟩
  symm := fun ⟨G, h⟩ => ⟨G, h.symm⟩
  trans := by
    rintro ⟨E, F⟩ ⟨E', F'⟩ ⟨E'', F''⟩ h h'
    obtain ⟨G, h⟩ := rel_iff.1 h
    obtain ⟨H, h'⟩ := rel_iff.1 h'
    refine rel_iff.2 ⟨(F'.sum G).sum H, ?_⟩
    dsimp only at *
    simp only [cl_sum]
    calc cl E + cl F'' + (cl F' + cl G + cl H)
        = (cl E + cl F' + cl G) + (cl F'' + cl H) := by ring
      _ = (cl E' + cl F'' + cl H) + (cl F + cl G) := by rw [h]; ring
      _ = cl E'' + cl F + (cl F' + cl G + cl H) := by rw [h']; ring

/-- The equivalence relation on the pairs. -/
@[instance_reducible] def pairSetoid (X : Type u) [TopologicalSpace X] : Setoid (Bun X × Bun X) :=
  ⟨Rel, rel_equivalence⟩

/-- `top.bundles.k-ring`: the set `K(X)` of the classes of pairs. -/
def KRing (X : Type u) [TopologicalSpace X] := Quotient (pairSetoid X)

/-- The class `[E] - [F]` of a pair. -/
def diff (E F : Bun X) : KRing X := Quotient.mk (pairSetoid X) (E, F)

/-- `[E] = [E] - [0]`. -/
def cls (E : Bun X) : KRing X := diff E (triv X 0)

lemma diff_eq {E F E' F' : Bun X} :
    diff E F = diff E' F' ↔ ∃ G : Bun X, cl E + cl F' + cl G = cl E' + cl F + cl G :=
  (Quotient.eq (r := pairSetoid X)).trans rel_iff

lemma diff_surjective (ξ : KRing X) : ∃ E F, ξ = diff E F := by
  obtain ⟨⟨E, F⟩⟩ := ξ; exact ⟨E, F, rfl⟩

/-- The sum of pairs respects the relation. -/
def add : KRing X → KRing X → KRing X :=
  Quotient.map₂ (fun p q => (p.1.sum q.1, p.2.sum q.2)) (by
    rintro ⟨E, F⟩ ⟨E', F'⟩ h ⟨H, J⟩ ⟨H', J'⟩ h'
    obtain ⟨G, h⟩ := rel_iff.1 h
    obtain ⟨G', h'⟩ := rel_iff.1 h'
    refine rel_iff.2 ⟨G.sum G', ?_⟩
    dsimp only at *
    simp only [cl_sum]
    calc cl E + cl H + (cl F' + cl J') + (cl G + cl G')
        = (cl E + cl F' + cl G) + (cl H + cl J' + cl G') := by ring
      _ = _ := by rw [h, h']; ring)

/-- The negative of `[E] - [F]` is `[F] - [E]`. -/
def neg : KRing X → KRing X := Quotient.map (fun p => (p.2, p.1)) (by
  rintro ⟨E, F⟩ ⟨E', F'⟩ h
  obtain ⟨G, h⟩ := rel_iff.1 h
  refine rel_iff.2 ⟨G, ?_⟩
  dsimp only at *
  rw [add_comm (cl F), add_comm (cl F'), h])

/-! ### Step 2: the product -/

/-- The product of pairs. -/
def mulPair (p q : Bun X × Bun X) : Bun X × Bun X :=
  ((tensor p.1 q.1).sum (tensor p.2 q.2), (tensor p.1 q.2).sum (tensor p.2 q.1))

/-- The class of the product does not change if the first factor is replaced. -/
lemma mulPair_left {p p' : Bun X × Bun X} (h : Rel p p') (q : Bun X × Bun X) :
    Rel (mulPair p q) (mulPair p' q) := by
  obtain ⟨E, F⟩ := p
  obtain ⟨E', F'⟩ := p'
  obtain ⟨H, J⟩ := q
  obtain ⟨G, h⟩ := rel_iff.1 h
  refine rel_iff.2 ⟨(tensor G H).sum (tensor G J), ?_⟩
  dsimp only [mulPair] at *
  simp only [cl_sum, cl_tensor]
  calc cl E * cl H + cl F * cl J + (cl E' * cl J + cl F' * cl H) + (cl G * cl H + cl G * cl J)
      = (cl E + cl F' + cl G) * cl H + (cl E' + cl F + cl G) * cl J := by ring
    _ = (cl E' + cl F + cl G) * cl H + (cl E + cl F' + cl G) * cl J := by rw [h]
    _ = _ := by ring

/-- The product of pairs is commutative. -/
lemma mulPair_comm (p q : Bun X × Bun X) : Rel (mulPair p q) (mulPair q p) := by
  refine rel_iff.2 ⟨triv X 0, ?_⟩
  simp only [mulPair, cl_sum, cl_tensor]
  ring

def mul : KRing X → KRing X → KRing X :=
  Quotient.map₂ mulPair fun _ p' h q q' h' =>
    rel_equivalence.trans (mulPair_left h q) (rel_equivalence.trans (mulPair_comm p' q)
      (rel_equivalence.trans (mulPair_left h' p') (mulPair_comm q' p')))

instance : Add (KRing X) := ⟨add⟩
instance : Neg (KRing X) := ⟨neg⟩
instance : Zero (KRing X) := ⟨cls (triv X 0)⟩
instance : Mul (KRing X) := ⟨mul⟩
instance : One (KRing X) := ⟨cls (triv X 1)⟩

lemma diff_add (E F E' F' : Bun X) :
    diff E F + diff E' F' = diff (E.sum E') (F.sum F') := rfl

lemma diff_mul (E F E' F' : Bun X) : diff E F * diff E' F' =
    diff ((tensor E E').sum (tensor F F')) ((tensor E F').sum (tensor F E')) := rfl

lemma neg_diff (E F : Bun X) : -diff E F = diff F E := rfl

lemma cl_zero : cl (triv X 0) = 0 := rfl
lemma cl_one : cl (triv X 1) = 1 := rfl

/-- Pairs whose classes satisfy the relation with `G = 0`. -/
lemma diff_eq_of {E F E' F' : Bun X} (h : cl E + cl F' = cl E' + cl F) : diff E F = diff E' F' :=
  diff_eq.2 ⟨triv X 0, by rw [h]⟩

/-- `top.bundles.k-ring.proof`, part (a): `K(X)` is a commutative ring. -/
instance : CommRing (KRing X) :=
  CommRing.ofMinimalAxioms
    (by
      rintro ⟨E, F⟩ ⟨E', F'⟩ ⟨E'', F''⟩
      refine diff_eq_of ?_
      simp only [cl_sum]; ring)
    (by
      rintro ⟨E, F⟩
      refine diff_eq_of ?_
      simp only [cl_sum, cl_zero]; ring)
    (by
      rintro ⟨E, F⟩
      refine diff_eq_of ?_
      simp only [cl_sum, cl_zero]; ring)
    (by
      rintro ⟨E, F⟩ ⟨E', F'⟩ ⟨E'', F''⟩
      refine diff_eq_of ?_
      simp only [mulPair, cl_sum, cl_tensor]; ring)
    (by
      rintro ⟨E, F⟩ ⟨E', F'⟩
      refine diff_eq_of ?_
      simp only [cl_sum, cl_tensor]; ring)
    (by
      rintro ⟨E, F⟩
      refine diff_eq_of ?_
      simp only [cl_sum, cl_tensor, cl_zero, cl_one]; ring)
    (by
      rintro ⟨E, F⟩ ⟨E', F'⟩ ⟨E'', F''⟩
      refine diff_eq_of ?_
      simp only [mulPair, cl_sum, cl_tensor]; ring)

lemma cls_isom {E F : Bun X} (h : Isom E F) : cls E = cls F :=
  diff_eq_of (by rw [cl_eq.2 h])

lemma cls_sum (E F : Bun X) : cls (E.sum F) = cls E + cls F :=
  diff_eq_of (by simp only [cl_sum, cl_zero]; ring)

lemma cls_tensor (E F : Bun X) : cls (tensor E F) = cls E * cls F :=
  diff_eq_of (by simp only [cl_sum, cl_tensor, cl_zero]; ring)

lemma cls_one : cls (triv X 1) = 1 := rfl
lemma cls_zero : cls (triv X 0) = 0 := rfl

/-- `[n] = n [1]`. -/
lemma cls_triv (n : ℕ) : cls (triv X n) = n := by
  induction n with
  | zero => rw [cls_zero, Nat.cast_zero]
  | succ n ih => rw [← cls_isom (trivSum n 1), cls_sum, ih, cls_one, Nat.cast_succ]

/-- The class of `(E, F)` is the difference of `[E]` and `[F]`. -/
lemma diff_eq_sub (E F : Bun X) : diff E F = cls E - cls F := by
  rw [sub_eq_add_neg]
  exact diff_eq_of (by simp only [cl_sum, cl_zero]; ring)

/-! ### Step 3: trivial bundles are enough -/

/-- Every element of `K(X)` is `[E] - [n]`. -/
theorem exists_sub_triv [CompactSpace X] [T2Space X] (ξ : KRing X) :
    ∃ (E : Bun X) (n : ℕ), ξ = cls E - cls (triv X n) := by
  obtain ⟨E, F, rfl⟩ := diff_surjective ξ
  obtain ⟨n, -, F', h⟩ := VectorBundles.Complement.complement.{u, 0, 0} F
  refine ⟨E.sum F', n, ?_⟩
  rw [diff_eq_sub, ← cls_isom h, cls_sum, cls_sum]; abel

lemma cls_eq_iff_sum {E F : Bun X} : cls E = cls F ↔ ∃ G : Bun X, Isom (E.sum G) (F.sum G) := by
  refine diff_eq.trans (exists_congr fun G => ?_)
  rw [cl_zero, add_zero, add_zero]; exact cl_eq (E := E.sum G) (F := F.sum G)

/-- `[E] = [F]` if and only if `E ⊕ n ≅ F ⊕ n` for some `n`. -/
theorem cls_eq_iff [CompactSpace X] [T2Space X] {E F : Bun X} :
    cls E = cls F ↔ ∃ n : ℕ, Isom (E.sum (triv X n)) (F.sum (triv X n)) := by
  refine cls_eq_iff_sum.trans ⟨?_, fun ⟨n, h⟩ => ⟨_, h⟩⟩
  rintro ⟨G, h⟩
  obtain ⟨n, -, G', hG⟩ := VectorBundles.Complement.complement.{u, 0, 0} G
  refine ⟨n, cl_eq.1 ?_⟩
  have h := cl_eq.2 h
  have hG := cl_eq.2 hG
  rw [cl_sum, cl_sum] at h
  rw [cl_sum] at hG
  rw [cl_sum, cl_sum, ← hG, ← add_assoc, ← add_assoc, h]

/-! ### Step 4: homomorphisms -/

section Lift

variable {A : Type v}

/-- `α([E] - [F]) = a(E) - a(F)`. -/
def lift [AddCommGroup A] (a : Bun X → A) (hi : ∀ E F, Isom E F → a E = a F)
    (hs : ∀ E F, a (E.sum F) = a E + a F) : KRing X →+ A where
  toFun := Quotient.lift (fun p => a p.1 - a p.2) (by
    rintro ⟨E, F⟩ ⟨E', F'⟩ ⟨G, h⟩
    have h := hi _ _ h
    simp only [hs] at h
    exact sub_eq_sub_iff_add_eq_add.2 (add_right_cancel h))
  map_zero' := sub_self _
  map_add' := by
    rintro ⟨E, F⟩ ⟨E', F'⟩
    change a (E.sum E') - a (F.sum F') = a E - a F + (a E' - a F')
    rw [hs, hs]; abel

lemma lift_diff [AddCommGroup A] (a : Bun X → A) (hi : ∀ E F, Isom E F → a E = a F)
    (hs : ∀ E F, a (E.sum F) = a E + a F) (E F : Bun X) : lift a hi hs (diff E F) = a E - a F := rfl

lemma lift_cls [AddCommGroup A] (a : Bun X → A) (hi : ∀ E F, Isom E F → a E = a F)
    (hs : ∀ E F, a (E.sum F) = a E + a F) (E : Bun X) : lift a hi hs (cls E) = a E := by
  have h0 : a (triv X 0) = 0 := by
    have := (hs (triv X 0) (triv X 0)).symm.trans (hi _ _ (zeroSum _))
    exact add_eq_left.1 this
  rw [cls, lift_diff, h0, sub_zero]

/-- A homomorphism of groups on `K(X)` is determined by its values on bundles. -/
lemma hom_ext [AddCommGroup A] {α β : KRing X →+ A} (h : ∀ E, α (cls E) = β (cls E)) : α = β := by
  ext ξ
  obtain ⟨E, F, rfl⟩ := diff_surjective ξ
  rw [diff_eq_sub, map_sub, map_sub, h, h]

/-- If `a` respects tensor products, `α` is a homomorphism of rings. -/
def liftRing [Ring A] (a : Bun X → A) (hi : ∀ E F, Isom E F → a E = a F)
    (hs : ∀ E F, a (E.sum F) = a E + a F) (ht : ∀ E F, a (tensor E F) = a E * a F)
    (h1 : a (triv X 1) = 1) : KRing X →+* A :=
  { lift a hi hs with
    map_one' := (lift_cls a hi hs _).trans h1
    map_mul' := by
      rintro ⟨E, F⟩ ⟨E', F'⟩
      change a ((tensor E E').sum (tensor F F')) - a ((tensor E F').sum (tensor F E')) =
        (a E - a F) * (a E' - a F')
      rw [hs, hs, ht, ht, ht, ht]; noncomm_ring }

lemma liftRing_cls [Ring A] (a : Bun X → A) (hi : ∀ E F, Isom E F → a E = a F)
    (hs : ∀ E F, a (E.sum F) = a E + a F) (ht : ∀ E F, a (tensor E F) = a E * a F)
    (h1 : a (triv X 1) = 1) (E : Bun X) : liftRing a hi hs ht h1 (cls E) = a E :=
  lift_cls a hi hs E

lemma ringHom_ext [Ring A] {α β : KRing X →+* A} (h : ∀ E, α (cls E) = β (cls E)) : α = β :=
  RingHom.toAddMonoidHom_injective (hom_ext h)

end Lift

/-- `top.bundles.k-ring.proof`: parts (a), (b) and (c).  The ring structure is the instance above. -/
theorem kRing (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    (Equivalence (Rel (X := X)) ∧
      (∀ E F E' F' : Bun X, diff E F = diff E' F' ↔
        ∃ G : Bun X, Isom ((E.sum F').sum G) ((E'.sum F).sum G)) ∧
      (∀ E F E' F' : Bun X, diff E F + diff E' F' = diff (E.sum E') (F.sum F')) ∧
      (∀ E F E' F' : Bun X, diff E F * diff E' F' =
        diff ((tensor E E').sum (tensor F F')) ((tensor E F').sum (tensor F E'))) ∧
      (∀ E F : Bun X, diff E F = cls E - cls F) ∧
      cls (triv X 0) = 0 ∧ cls (triv X 1) = 1) ∧
    ((∀ ξ : KRing X, ∃ (E : Bun X) (n : ℕ), ξ = cls E - cls (triv X n)) ∧
      ∀ E F : Bun X, cls E = cls F ↔ ∃ n : ℕ, Isom (E.sum (triv X n)) (F.sum (triv X n))) ∧
    (∀ (A : Type v) [AddCommGroup A] (a : Bun X → A), (∀ E F, Isom E F → a E = a F) →
      (∀ E F, a (E.sum F) = a E + a F) → ∃! α : KRing X →+ A, ∀ E, α (cls E) = a E) ∧
    ∀ (A : Type v) [Ring A] (a : Bun X → A), (∀ E F, Isom E F → a E = a F) →
      (∀ E F, a (E.sum F) = a E + a F) → (∀ E F, a (tensor E F) = a E * a F) →
      a (triv X 1) = 1 → ∀ α : KRing X →+ A, (∀ E, α (cls E) = a E) →
        α 1 = 1 ∧ ∀ ξ η, α (ξ * η) = α ξ * α η := by
  refine ⟨⟨rel_equivalence, fun _ _ _ _ => Quotient.eq (r := pairSetoid X), diff_add, diff_mul,
    diff_eq_sub, cls_zero, cls_one⟩, ⟨exists_sub_triv, fun _ _ => cls_eq_iff⟩,
    fun A _ a hi hs => ⟨lift a hi hs, lift_cls a hi hs, fun β hβ => hom_ext fun E => ?_⟩,
    fun A _ a hi hs ht h1 α hα => ?_⟩
  · rw [hβ, lift_cls]
  · obtain rfl : α = (liftRing a hi hs ht h1 : KRing X →+ A) :=
      hom_ext fun E => (hα E).trans (liftRing_cls a hi hs ht h1 E).symm
    exact ⟨map_one (liftRing a hi hs ht h1), map_mul (liftRing a hi hs ht h1)⟩

end

end Arche.Lessons.KTheory.Ring
