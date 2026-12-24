import Arche.Lessons.UniversalAlgebra.Birkhoff

/-! # Mal'cev's condition -/

namespace Arche.Lessons.UniversalAlgebra.Malcev
open Free Birkhoff
universe u v
variable {σ : Signature.{u}}

/-- `α ∘ β`: the pairs `(a, c)` with some `b` such that `a α b β c`. -/
def circ {A : Alg.{u,v} σ} (α β : Cong A) (a c : A) : Prop := ∃ b, α.rel a b ∧ β.rel b c

/-- The variables `x, y, z`. -/
inductive Three : Type u | x | y | z

/-- The variables, or generators, `u, v`. -/
inductive Two : Type u | u | v

/-- The map on `x, y, z` with the values `a, b, c`. -/
def triple {S : Type v} (a b c : S) : Three.{u} → S
  | .x => a
  | .y => b
  | .z => c

/-- `p(a, b, c)`. -/
def at3 {A : Alg.{u,v} σ} (p : Term σ Three.{u}) (a b c : A) : A := value (triple a b c) p

/-- The term `p(t, t', t'')`. -/
def sub3 (p : Term σ Three.{u}) (t t' t'' : Term σ Two.{u}) : Term σ Two.{u} :=
  at3 (A := T σ Two) p t t' t''

/-- `p(x,y,y) ≈ x` and `p(x,x,y) ≈ y` hold in `A`. -/
def Identities (A : Alg.{u,v} σ) (p : Term σ Three.{u}) : Prop :=
  Holds A (sub3 p (.var .u) (.var .v) (.var .v)) (.var .u) ∧
    Holds A (sub3 p (.var .u) (.var .u) (.var .v)) (.var .v)

lemma map_at3 {A : Alg.{u,u} σ} {B : Alg.{u,v} σ} (f : Hom A B) (p : Term σ Three.{u}) (a b c : A) :
    f (at3 p a b c) = at3 p (f a) (f b) (f c) := by
  unfold at3
  rw [f.map_value]
  congr 1
  funext i
  cases i <;> rfl

lemma value_sub3 {A : Alg.{u,v} σ} (p : Term σ Three.{u}) (a : Two → A) (t t' t'' : Term σ Two.{u}) :
    value a (sub3 p t t' t'') = at3 p (value a t) (value a t') (value a t'') :=
  map_at3 (evaluation a) p t t' t''

/-- The identities, read as equations between elements. -/
lemma identities_iff (A : Alg.{u,v} σ) (p : Term σ Three.{u}) :
    Identities A p ↔ (∀ a b : A, at3 p a b b = a) ∧ ∀ a b : A, at3 p a a b = b := by
  constructor
  · rintro ⟨h, k⟩
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · simpa [value_sub3, value] using h (fun | .u => a | .v => b)
    · simpa [value_sub3, value] using k (fun | .u => a | .v => b)
  · rintro ⟨h, k⟩
    exact ⟨fun a => (value_sub3 ..).trans (h _ _), fun a => (value_sub3 ..).trans (k _ _)⟩

/-- Congruences respect terms. -/
lemma respects_value {X : Type u} {A : Alg.{u,v} σ} (α : Cong A) {a b : X → A}
    (h : ∀ y, α.rel (a y) (b y)) (t : Term σ X) : α.rel (value a t) (value b t) := by
  induction t with
  | var y => exact h y
  | app c t ih => exact α.respects c _ _ ih

/-- Step 1. Test two congruences on the free algebra with three generators. -/
lemma term_of_permute {V : Alg.{u,u} σ → Prop} (hV : IsVariety V)
    (perm : ∀ A, V A → ∀ α β : Cong A, circ α β = circ β α) :
    ∃ p : Term σ Three.{u}, ∀ A, V A → Identities A p := by
  have c := (birkhoff.{u,u} V).1.mp hV
  have mF : V (F V Three.{u}) := c.free _
  have mG : V (F V Two.{u}) := c.free _
  let g : Three.{u} → F V Three.{u} := fun i => cls V (.var i)
  let e : Two.{u} → F V Two.{u} := fun i => cls V (.var i)
  let f1 : Hom (F V Three.{u}) (F V Two.{u}) := lift (Models.of_mem mG) (triple (e .u) (e .u) (e .v))
  let f2 : Hom (F V Three.{u}) (F V Two.{u}) := lift (Models.of_mem mG) (triple (e .u) (e .v) (e .v))
  have start : circ (ker f1) (ker f2) (g .x) (g .z) := ⟨g .y, rfl, rfl⟩
  rw [perm _ mF] at start
  obtain ⟨w, hb, ha⟩ := start
  obtain ⟨p, rfl⟩ := (sim V Three.{u}).proj_surjective w
  -- in `G`: `u = p(u,v,v)` and `p(u,u,v) = v`
  have e1 : e .u = at3 p (e .u) (e .v) (e .v) := hb
  have e2 : at3 p (e .u) (e .u) (e .v) = e .v := ha
  have back (t t' t'' : Term σ Two.{u}) :
      cls V (sub3 p t t' t'') = at3 p (cls V t) (cls V t') (cls V t'') :=
    map_at3 (sim V Two.{u}).proj p t t' t''
  -- an equation between the generators of `G` holds in all members
  have i1 := (cls_eq V (sub3 p (.var .u) (.var .v) (.var .v)) (.var .u)).mp ((back _ _ _).trans e1.symm)
  have i2 := (cls_eq V (sub3 p (.var .u) (.var .u) (.var .v)) (.var .v)).mp ((back _ _ _).trans e2)
  exact ⟨p, fun A hA => ⟨i1 A hA, i2 A hA⟩⟩

/-- Step 2, one inclusion: `d = p(a, b, c)` is the element in between. -/
lemma permute_le {A : Alg.{u,v} σ} {p : Term σ Three.{u}} (hp : Identities A p) (α β : Cong A)
    {a c : A} (h : circ α β a c) : circ β α a c := by
  obtain ⟨b, ab, bc⟩ := h
  obtain ⟨h1, h2⟩ := (identities_iff A p).mp hp
  refine ⟨at3 p a b c, β.equiv.symm ?_, ?_⟩
  · have r : β.rel (at3 p a b c) (at3 p a b b) := respects_value β (fun
      | .x => β.equiv.refl _
      | .y => β.equiv.refl _
      | .z => β.equiv.symm bc) p
    rwa [h1] at r
  · have r : α.rel (at3 p a b c) (at3 p a a c) := respects_value α (fun
      | .x => α.equiv.refl _
      | .y => α.equiv.symm ab
      | .z => α.equiv.refl _) p
    rwa [h2] at r

/-- Step 2. -/
lemma permute_of_term {A : Alg.{u,v} σ} {p : Term σ Three.{u}} (hp : Identities A p)
    (α β : Cong A) : circ α β = circ β α := by
  funext a c
  exact propext ⟨permute_le hp α β, permute_le hp β α⟩

/-- Step 3. If `α` and `β` permute, `α ∘ β` is a congruence. -/
def join {A : Alg.{u,v} σ} (α β : Cong A) (h : circ α β = circ β α) : Cong A where
  rel := circ α β
  equiv := by
    refine ⟨fun a => ⟨a, α.equiv.refl a, β.equiv.refl a⟩, ?_, ?_⟩
    · -- the reversed relation is `β ∘ α`
      rintro a c ⟨b, ab, bc⟩
      rw [h]
      exact ⟨b, β.equiv.symm bc, α.equiv.symm ab⟩
    · -- `αβαβ = ααββ = αβ`
      rintro a c e ⟨b, ab, bc⟩ ⟨d, cd, de⟩
      have m : circ β α b d := ⟨c, bc, cd⟩
      rw [← h] at m
      obtain ⟨b', bb, bd⟩ := m
      exact ⟨b', α.equiv.trans ab bb, β.equiv.trans bd de⟩
  respects c a b r := by
    choose m am mb using r
    exact ⟨A.op c m, α.respects c _ _ am, β.respects c _ _ mb⟩

/-- `alg.universal.malcev.proof`. In a variety all congruences permute if and only if there is a
term `p` with the two identities; then `α ∘ β` is the smallest congruence that contains both. -/
theorem malcev (V : Alg.{u,u} σ → Prop) (hV : IsVariety V) :
    ((∀ A, V A → ∀ α β : Cong A, circ α β = circ β α) ↔
      ∃ p : Term σ Three.{u}, ∀ A, V A → Identities A p) ∧
    ((∀ A, V A → ∀ α β : Cong A, circ α β = circ β α) → ∀ A, V A → ∀ α β : Cong A,
      ∃ γ : Cong A, γ.rel = circ α β ∧ (∀ a b, α.rel a b → γ.rel a b) ∧
        (∀ a b, β.rel a b → γ.rel a b) ∧
        ∀ δ : Cong A, (∀ a b, α.rel a b → δ.rel a b) → (∀ a b, β.rel a b → δ.rel a b) →
          ∀ a b, γ.rel a b → δ.rel a b) := by
  refine ⟨⟨term_of_permute hV, fun ⟨p, hp⟩ A hA => permute_of_term (hp A hA)⟩, ?_⟩
  intro perm A hA α β
  refine ⟨join α β (perm A hA α β), rfl, fun a b h => ⟨b, h, β.equiv.refl b⟩,
    fun a b h => ⟨a, α.equiv.refl a, h⟩, ?_⟩
  rintro δ hα hβ a c ⟨b, ab, bc⟩
  exact δ.equiv.trans (hα _ _ ab) (hβ _ _ bc)

/-! ## The examples of the statement -/

/-- The symbols `·`, `⁻¹`, `1`. -/
inductive GroupSym | mul | inv | one

def groupSig : Signature where
  Sym := GroupSym
  places | .mul => 2 | .inv => 1 | .one => 0

/-- A group as an algebra. -/
def groupAlg (G : Type) [Group G] : Alg groupSig where
  carrier := G
  op
    | .mul, a => (a (0 : Fin 2) : G) * a (1 : Fin 2)
    | .inv, a => (a (0 : Fin 1) : G)⁻¹
    | .one, _ => (1 : G)

/-- The term `x y⁻¹ z`. -/
def groupTerm : Term groupSig Three :=
  .app .mul ![.app .mul ![.var .x, .app .inv ![.var .y]], .var .z]

/-- `x y⁻¹ z` satisfies the two identities in every group. -/
theorem group_term (G : Type) [Group G] : Identities (groupAlg G) groupTerm := by
  rw [identities_iff]
  exact ⟨fun (a b : G) => inv_mul_cancel_right a b,
    fun (a b : G) => show a * a⁻¹ * b = b by simp⟩

/-- The symbols `∧` (`false`) and `∨` (`true`). -/
def latticeSig : Signature := ⟨Bool, fun _ => 2⟩

/-- The chain `0 < 1 < 2` as an algebra. -/
def chain : Alg latticeSig where
  carrier := Fin 3
  op
    | false, a => (a (0 : Fin 2) : Fin 3) ⊓ a (1 : Fin 2)
    | true, a => (a (0 : Fin 2) : Fin 3) ⊔ a (1 : Fin 2)

/-- The congruence whose classes are the fibres of a lattice homomorphism. -/
def classes (f : Fin 3 → Fin 3) (h : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    (k : ∀ a b, f (a ⊓ b) = f a ⊓ f b) : Cong chain :=
  ker (A := chain) (B := chain) ⟨f, fun
    | false, a => k (a (0 : Fin 2)) (a (1 : Fin 2))
    | true, a => h (a (0 : Fin 2)) (a (1 : Fin 2))⟩

/-- There is no such term for lattices, already for the chain with three elements: `α` identifies
`0` with `1`, `β` identifies `1` with `2`, and `(0,2)` lies in `α ∘ β`, not in `β ∘ α`. -/
theorem no_lattice_term : ¬ ∃ p : Term latticeSig Three, Identities chain p := by
  rintro ⟨p, hp⟩
  let α := classes ![0, 0, 2] (by decide) (by decide)
  let β := classes ![0, 1, 1] (by decide) (by decide)
  have h : circ α β (0 : Fin 3) (2 : Fin 3) := ⟨(1 : Fin 3), rfl, rfl⟩
  obtain ⟨b, hb, ha⟩ := permute_le hp α β h
  have no : ∀ b : Fin 3, (![0, 1, 1] : Fin 3 → Fin 3) 0 = (![0, 1, 1] : Fin 3 → Fin 3) b →
    (![0, 0, 2] : Fin 3 → Fin 3) b = (![0, 0, 2] : Fin 3 → Fin 3) 2 → False := by decide
  exact no b hb ha

end Arche.Lessons.UniversalAlgebra.Malcev
