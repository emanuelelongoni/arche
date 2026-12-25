import Arche.Lessons.First.W1Types.Paths
import Arche.Lessons.First.W1Types.Univalence

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.logic.objects.univalence.strokes-and-digits`, stated in the
section "Once for all".

What needs only the rule J is proved for `A ≐ B`, the type of an equation between Lean types that is
used only through its recursor. Univalence cannot be a hypothesis on that type: Lean's recursor also
gives that any two of its elements are equal, so the hypothesis would be false (`not_univalent`), and
everything would follow from it. So univalence is a hypothesis on a `Reading` of
`logic.typed.univalence`: a universe whose type of equations has the rule J for the families that
belong to the reading. There a family `C(X, m)` has to belong to the reading as well (`Carries`), and
in the universe of the sets of natural numbers each family on which the bijections act does
(`carriesSmall`).
-/

namespace Arche.Developments.StrokesAndDigits.Claim2
open Arche.Lessons.First.W1Types Paths
open Univalence (Eqv Op IsEqv Reading SmallSets.reading)

universe u v w t

/-! ### The rule J alone -/

noncomputable section

/-- An element of `m' (p_* a, p_* a') = p_* (m (a, a'))`, where `m'` is `m`, carried along `p` -/
def formula {A B : Type u} (p : A ≐ B) : ∀ (m : Op A) (a a' : A),
    transport Op p m (transport (fun X => X) p a, transport (fun X => X) p a') ≐
      transport (fun X => X) p (m (a, a')) :=
  J (C := fun A _ p => ∀ (m : Op A) (a a' : A),
      transport Op p m (transport (fun X => X) p a, transport (fun X => X) p a') ≐
        transport (fun X => X) p (m (a, a')))
    (fun _ m a a' => refl (m (a, a'))) p

/-- From an element of `C(A, m)` one gets one of `C(B, m')`: for `refl` there is nothing to do. -/
def carry (C : (X : Type u) → Op X → Type v) {A B : Type u} (p : A ≐ B) :
    ∀ m : Op A, C A m → C B (transport Op p m) :=
  J (C := fun A B p => ∀ m : Op A, C A m → C B (transport Op p m)) (fun _ _ c => c) p

/-- The equivalence that belongs to `p` -/
def eqv {A B : Type u} (p : A ≐ B) : Eqv A B := J (C := fun A B _ => Eqv A B) (fun A => Eqv.id A) p

end

/-- Lean's own universe is not univalent for this type of equations. So univalence is not assumed
for it anywhere in these files. -/
theorem not_univalent : ¬ ∀ A B : Type, IsEqv (eqv (A := A) (B := B)) := by
  intro ua
  obtain ⟨_, k, hk⟩ := ua Bool Bool
  have one (p : Bool ≐ Bool) : p = refl Bool := by cases p; rfl
  have h := (hk (Reading.swap (Equiv.refl Bool))).symm.trans
    ((congrArg eqv ((one _).trans (one (k (Eqv.id Bool))).symm)).trans (hk (Eqv.id Bool)))
  exact absurd (congrArg (fun e => e.f true) h) (by simp [Reading.swap, Eqv.id])

/-! ### A univalent universe -/

section Univalent
variable (R : Reading.{u, v, w, t})

/-- The operation `m`, carried along `p` -/
def op {A B : R.U} (p : R.Id A B) (m : Op (R.El A)) : Op (R.El B) := R.tr (R.opFam R.elFam) p m

theorem op_refl {A : R.U} (m : Op (R.El A)) : op R (R.refl A) m = m :=
  R.tr_refl (R.opFam R.elFam) A m

/-- The family `C(X, m)` belongs to the reading: the rule J may be used for the types
`∏ m, (C(A, m) → C(B, p_* m))` with the elements `λ m. λ c. c` at `refl_A`. -/
abbrev Carries (C : ∀ X : R.U, Op (R.El X) → Type v) : Type t :=
  R.Adm (fun A B p => ∀ m : Op (R.El A), C A m → C B (op R p m))
    fun _ m c => (op_refl R m).symm ▸ c

variable {R}

/-- An operation on `B` that fits the dictionary `e` is the one that is carried along `p`. -/
theorem op_unique {A B : R.U} {e : Eqv (R.El A) (R.El B)} {p : R.Id A B}
    (hp : ∀ a, R.tr R.elFam p a = e.f a) {m : Op (R.El A)} {m' : Op (R.El B)}
    (h : ∀ a a', m' (e.f a, e.f a') = e.f (m (a, a'))) : m' = op R p m := by
  funext ⟨b, b'⟩
  rw [← e.fh b, ← e.fh b', h, op, Reading.step2_eq m e p hp]

end Univalent

/-! ### The sets of natural numbers -/

/-- A family of sets over the pairs `(X, m)` of a set of natural numbers and an operation on it, on
which the bijections act that carry one operation to the other -/
structure OpFamily (C : ∀ X : Set ℕ, Op X → Type) where
  map : ∀ {X Y : Set ℕ} (q : X ≃ Y) {m : Op X} {m' : Op Y},
    (∀ a a', m' (q a, q a') = q (m (a, a'))) → C X m → C Y m'
  map_id : ∀ {X : Set ℕ} {m : Op X} (h : ∀ a a', m (a, a') = m (a, a')) (c : C X m),
    map (Equiv.refl X) h c = c
  map_comp : ∀ {X Y Z : Set ℕ} (q : X ≃ Y) (r : Y ≃ Z) {m : Op X} {m' : Op Y} {m'' : Op Z}
    (h : ∀ a a', m' (q a, q a') = q (m (a, a'))) (h' : ∀ a a', m'' (r a, r a') = r (m' (a, a')))
    (h'' : ∀ a a', m'' ((q.trans r) a, (q.trans r) a') = (q.trans r) (m (a, a'))) (c : C X m),
    map (q.trans r) h'' c = map r h' (map q h c)

/-- There the operation is carried by the formula of the page. -/
theorem op_small {A B : Set ℕ} (q : A ≃ B) (m : Op A) :
    op SmallSets.reading (A := A) (B := B) q m = fun x => q (m (q.symm x.1, q.symm x.2)) := rfl

theorem fits {A B A' B' : Set ℕ} {q : A ≃ B} {q' : A' ≃ B'} (r : A ≃ A') (s : B ≃ B')
    (h : q.trans s = r.trans q') (m : Op A') (a a' : B) :
    op SmallSets.reading (A := A') (B := B') q' m (s a, s a') =
      s (op SmallSets.reading (A := A) (B := B) q (fun x => r.symm (m (r x.1, r x.2))) (a, a')) := by
  have h1 (x : A) : s (q x) = q' (r x) := congrArg (fun e : A ≃ B' => e x) h
  have h2 (b : B) : q'.symm (s b) = r (q.symm b) := by
    rw [Equiv.symm_apply_eq, ← h1, Equiv.apply_symm_apply]
  change q' (m (q'.symm (s a), q'.symm (s a'))) =
    s (q (r.symm (m (r (q.symm a), r (q.symm a')))))
  rw [h1, h2, h2, Equiv.apply_symm_apply]

/-- In the universe of the sets of natural numbers such a family belongs to the reading. -/
def carriesSmall {C : ∀ X : Set ℕ, Op X → Type} (F : OpFamily C) : Carries SmallSets.reading C where
  act := fun {A B A' B' q q'} r s h f (m : Op A') (c : C A' m) =>
    F.map s (m := op SmallSets.reading (A := A) (B := B) q (fun x => r.symm (m (r x.1, r x.2))))
      (m' := op SmallSets.reading (A := A') (B := B') q' m) (fits r s h m)
      (f _ (F.map r.symm (fun a a' => by simp only [Equiv.apply_symm_apply]) c))
  act_id := fun q f => by
    funext m c
    exact (F.map_id _ _).trans (congrArg (f m) (F.map_id _ c))
  act_comp := fun r s r' s' h h' h'' f => by
    funext m c
    refine (F.map_comp s s' (fits r s h _) (fits r' s' h' m) _ _).trans (congrArg (F.map s' _) ?_)
    exact congrArg (fun c => F.map s _ (f _ c)) (F.map_comp r'.symm r.symm _ _ _ c)
  elt := fun {A A'} r => by
    funext m c
    -- `r⁻¹` and then `r` is the bijection that does nothing
    have key : ∀ (q : A' ≃ A') (h : ∀ a a', m (q a, q a') = q (m (a, a'))), q = Equiv.refl _ →
        F.map q h c = c := by
      rintro _ h rfl
      exact F.map_id h c
    have back (a a' : A') : r.symm (m (r (r.symm a), r (r.symm a'))) = r.symm (m (a, a')) := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have all (a a' : A') : m (r (r.symm a), r (r.symm a')) = r (r.symm (m (a, a'))) := by
      simp only [Equiv.apply_symm_apply]
    exact (F.map_comp r.symm r (m' := fun x => r.symm (m (r x.1, r x.2))) back
      (fits (q := Equiv.refl A) (q' := Equiv.refl A') r r rfl m) all c).symm.trans
      (key _ _ (Equiv.symm_trans_self r))

/-- The claim `m2`. -/
theorem certificate :
    -- the rule J alone, for an equation `p : A = B` between types: the formula for `m' = p_* m`, and
    -- for each `C` an element of `C(A, m)` gives one of `C(B, m')`
    (Nonempty (∀ (A B : Type u) (p : A ≐ B) (m : Op A) (a a' : A),
        transport Op p m (transport (fun X => X) p a, transport (fun X => X) p a') ≐
          transport (fun X => X) p (m (a, a'))) ∧
      ∀ C : (X : Type u) → Op X → Type v,
        Nonempty (∀ (A B : Type u) (p : A ≐ B) (m : Op A), C A m → C B (transport Op p m))) ∧
    -- a univalent universe
    (∀ R : Reading.{u, v, w, t}, R.Univalent →
      -- to each equivalence with the function `f` there is `p : A = B` with `p_* a = f a`
      (∀ (A B : R.U) (e : Eqv (R.El A) (R.El B)),
        ∃ p : R.Id A B, ∀ a, R.tr R.elFam p a = e.f a) ∧
      -- the operation carried along such a `p` satisfies `m' (f a, f a') = f (m (a, a'))`, and it is
      -- the only one that does
      (∀ (A B : R.U) (m : Op (R.El A)) (e : Eqv (R.El A) (R.El B)) (p : R.Id A B),
        (∀ a, R.tr R.elFam p a = e.f a) → ∀ m' : Op (R.El B),
          (∀ a a', m' (e.f a, e.f a') = e.f (m (a, a'))) ↔ m' = R.tr (R.opFam R.elFam) p m) ∧
      -- the theorem: for every `C(X, m)`, if `m` is carried to `m'` along the equivalence, then from
      -- an element of `C(A, m)` one gets one of `C(B, m')`
      (∀ C : ∀ X : R.U, Op (R.El X) → Type v, Carries R C →
        ∀ (A B : R.U) (e : Eqv (R.El A) (R.El B)) (m : Op (R.El A)) (m' : Op (R.El B)),
          (∀ a a', m' (e.f a, e.f a') = e.f (m (a, a'))) → Nonempty (C A m → C B m'))) ∧
    -- all this together is possible: the sets of natural numbers, with the bijections as equations,
    -- are a univalent universe, and all families on which the bijections act belong to it
    (SmallSets.reading.Univalent ∧
      ∀ C : ∀ X : Set ℕ, Op X → Type, OpFamily C → Nonempty (Carries SmallSets.reading C)) := by
  refine ⟨⟨⟨fun _ _ p => formula p⟩, fun C => ⟨fun _ _ p => carry C p⟩⟩, fun R ua =>
    ⟨fun _ _ e => Reading.step1 ua e, fun _ _ m e p hp m' => ⟨op_unique hp, ?_⟩, ?_⟩,
    Univalence.SmallSets.univalent, fun _ F => ⟨carriesSmall F⟩⟩
  · rintro rfl
    exact Reading.step2_eq m e p hp
  · intro C c A B e m m' h
    obtain ⟨p, hp⟩ := Reading.step1 ua e
    rw [op_unique hp h]
    exact ⟨R.J c p m⟩

end Arche.Developments.StrokesAndDigits.Claim2
