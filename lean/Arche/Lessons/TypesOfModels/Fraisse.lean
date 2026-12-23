import Mathlib.ModelTheory.Fraisse
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic

namespace Arche.Lessons.TypesOfModels.Fraisse
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory

universe u v w
variable {L : FirstOrder.Language.{u, v}}

/-- The assumptions on the class: nonempty, finite members, closed under isomorphism and
substructures, countably many isomorphism types, and amalgamation. -/
structure Class (K : Set (Bundled.{w} L.Structure)) : Prop where
  nonempty : K.Nonempty
  finite : ∀ A ∈ K, Finite A
  iso : ∀ A ∈ K, ∀ B : Bundled.{w} L.Structure, Nonempty (A ≃[L] B) → B ∈ K
  countable : (Quotient.mk' '' K).Countable
  sub : ∀ B ∈ K, ∀ A : L.Substructure B, (⟨A, inferInstance⟩ : Bundled.{w} L.Structure) ∈ K
  amalgamation : Amalgamation K

/-- The two properties in (a): the finite structures that embed in `F` are exactly those in `K`,
and each isomorphism between finite substructures extends to an automorphism. -/
structure Limit (K : Set (Bundled.{w} L.Structure)) (F : Type w) [L.Structure F] : Prop where
  age : ∀ A : Bundled.{w} L.Structure, Finite A → (Nonempty (A ↪[L] F) ↔ A ∈ K)
  extend : ∀ (S T : L.Substructure F), Finite S → ∀ e : S ≃[L] T,
    ∃ α : F ≃[L] F, ∀ s : S, α s = e s

/-- The extension property. The inclusion of `A` in `B` is given as an embedding. -/
def Extends (K : Set (Bundled.{w} L.Structure)) (F : Type w) [L.Structure F] : Prop :=
  ∀ A ∈ K, ∀ B ∈ K, ∀ (i : A ↪[L] B) (e : A ↪[L] F), ∃ e' : B ↪[L] F, ∀ a, e' (i a) = e a

/-- The finite substructures of `F` are in `K`. -/
def Inside (K : Set (Bundled.{w} L.Structure)) (F : Type w) [L.Structure F] : Prop :=
  ∀ S : L.Substructure F, Finite S → (⟨S, inferInstance⟩ : Bundled.{w} L.Structure) ∈ K

variable {K : Set (Bundled.{w} L.Structure)} {F G : Type w} [L.Structure F] [L.Structure G]

lemma Limit.inside (h : Limit K F) : Inside K F := fun S hS =>
  (h.age ⟨S, inferInstance⟩ hS).mp ⟨S.subtype⟩

/-- Step 1, from the two properties to the extension property. -/
lemma Limit.extends (fin : ∀ A ∈ K, Finite A) (h : Limit K F) : Extends K F := by
  intro A hA B hB i e
  have := fin A hA
  obtain ⟨j⟩ := (h.age B (fin B hB)).mpr hB
  let c := j.comp i
  have : Finite c.toHom.range := Finite.of_equiv A c.equivRange.toEquiv
  obtain ⟨α, hα⟩ := h.extend c.toHom.range e.toHom.range this
    (e.equivRange.comp c.equivRange.symm)
  refine ⟨α.toEmbedding.comp j, fun a => ?_⟩
  have := hα (c.equivRange a)
  rw [Embedding.equivRange_apply, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply,
    Embedding.equivRange_apply] at this
  exact this

variable [L.IsRelational]

/-- The converse of the theorem: a class with a structure as in (a) can be amalgamated. The two
structures are put into `F` over `A`, and what they cover is a finite substructure. -/
theorem Limit.amalgamation (fin : ∀ A ∈ K, Finite A) (h : Limit K F) : Amalgamation K := by
  intro A B C f g hA hB hC
  have := fin B hB
  have := fin C hC
  obtain ⟨b⟩ := (h.age B (fin B hB)).mpr hB
  obtain ⟨c, hc⟩ := h.extends fin A hA C hC g (b.comp f)
  let S := b.toHom.range ⊔ c.toHom.range
  have fS : S.FG := (FG.of_finite.range b.toHom).sup (FG.of_finite.range c.toHom)
  refine ⟨⟨S, inferInstance⟩,
    (Substructure.inclusion le_sup_left).comp b.equivRange.toEmbedding,
    (Substructure.inclusion le_sup_right).comp c.equivRange.toEmbedding, h.inside S fS.finite, ?_⟩
  ext a
  exact (hc a).symm

/-- Step 1. A finite partial isomorphism is extended by one element on the left side. -/
lemma onePoint (hF : Inside K F) (hG : Extends K G) : L.IsExtensionPair F G := by
  classical
  rintro ⟨f, fg⟩ m
  let S := f.dom ⊔ Substructure.closure L {m}
  have le : f.dom ≤ S := le_sup_left
  have fS : S.FG := fg.sup (Substructure.fg_closure_singleton _)
  obtain ⟨g, hg⟩ := hG _ (hF f.dom fg.finite) _ (hF S fS.finite)
    (Substructure.inclusion le) (f.cod.subtype.comp f.toEquiv.toEmbedding)
  refine ⟨⟨⟨S, g.toHom.range, g.equivRange⟩, fS⟩,
    (le_sup_right : _ ≤ S) (Substructure.subset_closure (Set.mem_singleton m)), le, ?_⟩
  ext x
  simpa using hg x

/-- Steps 1 and 2. Going back and forth through enumerations of `F` and `G`. -/
lemma backAndForth [Countable F] [Countable G] (hF : Inside K F) (hG : Inside K G)
    (eF : Extends K F) (eG : Extends K G) (S : L.Substructure F) (T : L.Substructure G)
    (hS : Finite S) (e : S ≃[L] T) : ∃ α : F ≃[L] G, ∀ s : S, α s = e s := by
  obtain ⟨α, le, h⟩ := equiv_between_cg cg_of_countable cg_of_countable
    ⟨⟨S, T, e⟩, Substructure.FG.of_finite⟩ (onePoint hF eG) (onePoint hG eF)
  refine ⟨α, fun s => ?_⟩
  exact DFunLike.congr_fun h s

variable [IsEmpty (L.Relations 0)]

/-- Without relation symbols of zero places there is one empty structure. -/
noncomputable def emptyMap (A B : Type*) [L.Structure A] [L.Structure B] [IsEmpty A] : A ↪[L] B where
  toFun := isEmptyElim
  inj' := fun a => isEmptyElim a
  map_fun' := fun f => isEmptyElim f
  map_rel' := by
    intro n r x
    cases n with
    | zero => exact isEmptyElim r
    | succ n => exact isEmptyElim (x 0)

omit [IsEmpty (L.Relations 0)] in
lemma Class.bot (hK : Class K) : ∃ A ∈ K, IsEmpty A := by
  obtain ⟨B, hB⟩ := hK.nonempty
  refine ⟨_, hK.sub B hB ⊥, ?_⟩
  constructor
  rintro ⟨x, hx⟩
  have : x ∈ ((⊥ : L.Substructure B) : Set B) := hx
  rw [← Substructure.closure_empty, Substructure.closure_eq_of_isRelational] at this
  exact this

/-- Step 1. Every member of the class embeds, beginning with the empty structure. -/
lemma embeds (hK : Class K) (eF : Extends K F) (B) (hB : B ∈ K) : Nonempty (B ↪[L] F) := by
  obtain ⟨A, hA, _⟩ := hK.bot
  obtain ⟨e, _⟩ := eF A hA B hB (emptyMap A B) (emptyMap A F)
  exact ⟨e⟩

/-- Step 1 of logic.types.fraisse.proof. -/
theorem limit_iff [Countable F] (hK : Class K) (hF : Inside K F) :
    Limit K F ↔ Extends K F := by
  refine ⟨fun h => h.extends hK.finite, fun h => ⟨fun A hA => ⟨?_, embeds hK h A⟩, ?_⟩⟩
  · rintro ⟨e⟩
    have : Finite e.toHom.range := Finite.of_equiv A e.equivRange.toEquiv
    exact hK.iso _ (hF _ this) A ⟨e.equivRange.symm⟩
  · exact fun S T hS e => backAndForth hF hF h h S T hS e

/-- Step 2 of logic.types.fraisse.proof, part (b). -/
theorem unique [Countable F] [Countable G] (hK : Class K) (hF : Limit K F) (hG : Limit K G) :
    Nonempty (F ≃[L] G) := by
  have em (H : Type w) [L.Structure H] : IsEmpty (⊥ : L.Substructure H) := by
    constructor
    rintro ⟨x, hx⟩
    have : x ∈ ((⊥ : L.Substructure H) : Set H) := hx
    rw [← Substructure.closure_empty, Substructure.closure_eq_of_isRelational] at this
    exact this
  have := em F
  have := em G
  let e : (⊥ : L.Substructure F) ≃[L] (⊥ : L.Substructure G) :=
    { Equiv.equivOfIsEmpty _ _ with
      map_fun' := fun f => isEmptyElim f
      map_rel' := by
        intro n r x
        cases n with
        | zero => exact isEmptyElim r
        | succ n => exact isEmptyElim (x 0) }
  obtain ⟨α, _⟩ := backAndForth hF.inside hG.inside (hF.extends hK.finite) (hG.extends hK.finite) ⊥ ⊥
    inferInstance e
  exact ⟨α⟩

/-! Step 3. The chain in which every possible extension is carried out at some time. -/

/-- A triple `(A ⊆ B, e : A → D)`, where `B` runs through a list of representatives. -/
def Task (R : ℕ → Bundled.{w} L.Structure) (D : Type w) [L.Structure D] : Type w :=
  Σ n, Σ A : L.Substructure (R n), A ↪[L] D

variable {R : ℕ → Bundled.{w} L.Structure}

def Task.push {D E : Type w} [L.Structure D] [L.Structure E] (g : D ↪[L] E) (t : Task R D) :
    Task R E := ⟨t.1, t.2.1, g.comp t.2.2⟩

def Task.Solved {D E : Type w} [L.Structure D] [L.Structure E] (t : Task R D) (g : D ↪[L] E) :
    Prop := ∃ h : R t.1 ↪[L] E, ∀ a : t.2.1, h a = g (t.2.2 a)

omit [L.IsRelational] [IsEmpty (L.Relations 0)] in
lemma climb {D : ℕ → Type w} [∀ n, L.Structure (D n)] (g : ∀ n, D n ↪[L] D (n + 1))
    {k m : ℕ} (h : k ≤ m) (x : D k) :
    DirectedSystem.natLERec g k (m + 1) (h.trans m.le_succ) x =
      g m (DirectedSystem.natLERec g k m h x) := by
  rw [DirectedSystem.coe_natLERec, DirectedSystem.coe_natLERec]
  exact Nat.leRecOn_succ h x

omit [L.IsRelational] [IsEmpty (L.Relations 0)] in
/-- All triples for all `D k` are put into one list during the construction. The triple treated
in step `m` belongs to some `D k` with `k ≤ m`. -/
lemma chain (enum : ∀ D : K, ∃ s : ℕ → Task R D.val, Function.Surjective s)
    (step : ∀ (D : K) (t : Task R D.val), ∃ (E : K) (g : D.val ↪[L] E.val), t.Solved g)
    (start : K) : ∃ (D : ℕ → K) (g : ∀ n, (D n).val ↪[L] (D (n + 1)).val), D 0 = start ∧
      ∀ k (t : Task R (D k).val), ∃ m, ∃ h : k ≤ m,
        (t.push (DirectedSystem.natLERec g k m h)).Solved (g m) := by
  choose s hs using enum
  choose E g hg using step
  let State := Σ D : K, (ℕ → ℕ → Task R D.val)
  let next (m : ℕ) (S : State) : State := ⟨E S.1 (S.2 m.unpair.1 m.unpair.2),
    fun k j => if k = m + 1 then s _ j else (S.2 k j).push (g _ _)⟩
  let S : ℕ → State := Nat.rec ⟨start, fun _ => s start⟩ next
  let gl (n : ℕ) : (S n).1.val ↪[L] (S (n + 1)).1.val := g _ _
  have fresh (k j) : (S k).2 k j = s _ j := by
    cases k with
    | zero => rfl
    | succ k => exact ite_eq_left rfl
  have later (k j m) (h : k ≤ m) :
      (S m).2 k j = ((S k).2 k j).push (DirectedSystem.natLERec gl k m h) := by
    induction m, h using Nat.le_induction with
    | base =>
      have : DirectedSystem.natLERec gl k k le_rfl = Embedding.refl L _ := by
        ext x
        rw [DirectedSystem.coe_natLERec]
        exact Nat.leRecOn_self (motive := fun n => (S n).1.val) (x : (S k).1.val)
      rw [this]
      rfl
    | succ m h ih =>
      have : (S (m + 1)).2 k j = ((S m).2 k j).push (gl m) := ite_eq_right (by omega)
      rw [this, ih]
      unfold Task.push
      congr 2
      ext x
      exact (climb gl h _).symm
  refine ⟨fun n => (S n).1, gl, rfl, fun k t => ?_⟩
  obtain ⟨j, rfl⟩ := hs _ t
  refine ⟨Nat.pair k j, Nat.left_le_pair k j, ?_⟩
  rw [← fresh k j, ← later]
  have := hg (S (Nat.pair k j)).1
    ((S (Nat.pair k j)).2 (Nat.pair k j).unpair.1 (Nat.pair k j).unpair.2)
  convert this using 2 <;> simp

/-- A map into `D` that is an embedding after an embedding of `D`. -/
def factor {A D : Type*} [L.Structure A] [L.Structure D] (p : D ↪[L] F) (e : A ↪[L] F)
    (y : A → D) (h : ∀ a, p (y a) = e a) : A ↪[L] D where
  toFun := y
  inj' := fun a b hab => e.injective (by rw [← h, ← h, hab])
  map_fun' := fun f => isEmptyElim f
  map_rel' := by
    intro n r x
    rw [← p.map_rel, ← e.map_rel]
    exact iff_of_eq (congrArg _ (funext fun i => h (x i)))

omit [L.IsRelational] [IsEmpty (L.Relations 0)] in
/-- A list of representatives, since there are countably many isomorphism types. -/
lemma Class.list (hK : Class K) : ∃ R : ℕ → Bundled.{w} L.Structure, (∀ n, R n ∈ K) ∧
    ∀ B ∈ K, ∃ n, Nonempty (B ≃[L] R n) := by
  obtain ⟨f, hf⟩ := hK.countable.exists_eq_range (hK.nonempty.image _)
  have (n : ℕ) : ∃ A ∈ K, Quotient.mk' A = f n := by
    have : f n ∈ Set.range f := ⟨n, rfl⟩
    rwa [← hf] at this
  choose R hR e using this
  refine ⟨R, hR, fun B hB => ?_⟩
  have : Quotient.mk' B ∈ Set.range f := by rw [← hf]; exact ⟨B, hB, rfl⟩
  obtain ⟨n, hn⟩ := this
  exact ⟨n, Quotient.exact (hn.symm.trans (e n).symm)⟩

/-- Step 3 of logic.types.fraisse.proof, part (a): the union of the chain. -/
theorem existence (hK : Class K) :
    ∃ F : Bundled.{w} L.Structure, Countable F ∧ Limit K F := by
  obtain ⟨R, hR, cover⟩ := hK.list
  obtain ⟨start, h0, _⟩ := hK.bot
  have enum (D : K) : ∃ s : ℕ → Task R D.val, Function.Surjective s := by
    have := hK.finite _ D.2
    have (n : ℕ) := hK.finite _ (hR n)
    have (n : ℕ) : Finite (L.Substructure (R n)) := Finite.of_injective _ SetLike.coe_injective
    have (n : ℕ) (A : L.Substructure (R n)) : Finite (A ↪[L] D.val) :=
      Finite.of_injective _ DFunLike.coe_injective
    have : Countable (Task R D.val) := by unfold Task; infer_instance
    have : Nonempty (Task R D.val) := by
      obtain ⟨n, ⟨e⟩⟩ := cover start h0
      have : IsEmpty (⊤ : L.Substructure (R n)) := ⟨fun x => isEmptyElim (e.symm x.1)⟩
      exact ⟨⟨n, ⊤, emptyMap _ _⟩⟩
    exact exists_surjective_nat _
  have step (D : K) (t : Task R D.val) :
      ∃ (E : K) (g : D.val ↪[L] E.val), t.Solved g := by
    obtain ⟨n, A, e⟩ := t
    obtain ⟨E, g, h, hE, eq⟩ := hK.amalgamation ⟨A, inferInstance⟩ D.val (R n) e A.subtype
      (hK.sub _ (hR n) A) D.2 (hR n)
    exact ⟨⟨E, hE⟩, g, h, fun a => (DFunLike.congr_fun eq a).symm⟩
  obtain ⟨D, g, _, solve⟩ := chain enum step ⟨start, h0⟩
  let G (n : ℕ) : Type w := (D n).val
  let f := DirectedSystem.natLERec (L := L) (G' := G) g
  let p := DirectLimit.of L ℕ G f
  have ct : Countable (Language.DirectLimit G f) := by
    have (n : ℕ) : Countable (G n) := by have := hK.finite _ (D n).2; exact Finite.to_countable
    refine Function.Surjective.countable (f := fun x : Σ n, G n => p x.1 x.2) fun z => ?_
    obtain ⟨n, x, h⟩ := DirectLimit.exists_of z
    exact ⟨⟨n, x⟩, h⟩
  have reach {A : Type w} [L.Structure A] [Finite A] (e : A ↪[L] Language.DirectLimit G f) :
      ∃ k, ∃ y : A ↪[L] G k, ∀ a, p k (y a) = e a := by
    obtain ⟨k, y, hy⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f e
    have h (a) : p k (y a) = e a := (congrFun hy a).symm
    exact ⟨k, factor (p k) e y h, h⟩
  refine ⟨⟨Language.DirectLimit G f, inferInstance⟩, ct, (limit_iff hK ?_).mpr ?_⟩
  · intro S hS
    obtain ⟨k, y, _⟩ := reach S.subtype
    exact hK.iso _ (hK.sub _ (D k).2 y.toHom.range) _ ⟨y.equivRange.symm⟩
  · intro A hA B hB i e
    have := hK.finite A hA
    obtain ⟨k, y, hy⟩ := reach e
    obtain ⟨n, ⟨φ⟩⟩ := cover B hB
    let c := φ.toEmbedding.comp i
    obtain ⟨m, hm, h, hh⟩ := solve k ⟨n, c.toHom.range, y.comp c.equivRange.symm.toEmbedding⟩
    refine ⟨(p (m + 1)).comp (h.comp φ.toEmbedding), fun a => ?_⟩
    have := hh (c.equivRange a)
    calc p (m + 1) (h (φ (i a))) = p (m + 1) (g m (f k m hm (y a))) := by
          congr 1
          refine this.trans ?_
          change g m (f k m hm (y (c.equivRange.symm (c.equivRange a)))) = _
          rw [Language.Equiv.symm_apply_apply]
      _ = p (m + 1) (f k (m + 1) (hm.trans m.le_succ) (y a)) := by
          congr 1
          exact (climb g hm (y a)).symm
      _ = e a := by rw [DirectLimit.of_f]; exact hy a

/-! Step 4. The theory of the limit. -/

section Theory
variable [Finite (Σ n, L.Relations n)]
open scoped Classical in
/-- The formula `δ_A`: the assignment of the variables is an embedding of `A`. -/
noncomputable def diagram (A : Type w) [L.Structure A] [Finite A] : L.Formula A :=
  Formula.iInf (fun p : {p : A × A // p.1 ≠ p.2} =>
      ∼(Term.equal (Term.var p.1.1) (Term.var p.1.2))) ⊓
  Formula.iInf (fun r : Σ s : (Σ n, L.Relations n), (Fin s.1 → A) =>
      if RelMap r.1.2 r.2 then r.1.2.formula (Term.var ∘ r.2)
      else ∼(r.1.2.formula (Term.var ∘ r.2)))

omit [IsEmpty (L.Relations 0)] in
lemma diagram_iff {A M : Type w} [L.Structure A] [Finite A] [L.Structure M] (v : A → M) :
    (diagram (L := L) A).Realize v ↔ ∃ e : A ↪[L] M, ∀ a, e a = v a := by
  have rel (r : Σ s : (Σ n, L.Relations n), (Fin s.1 → A)) :
      (r.1.2.formula (Term.var ∘ r.2) : L.Formula A).Realize v ↔ RelMap r.1.2 (v ∘ r.2) := by
    rw [Formula.realize_rel]; rfl
  unfold diagram
  rw [Formula.realize_inf, Formula.realize_iInf, Formula.realize_iInf]
  constructor
  · rintro ⟨h, k⟩
    refine ⟨⟨⟨v, fun a b hab => ?_⟩, fun f => isEmptyElim f, fun {n} r x => ?_⟩, fun _ => rfl⟩
    · by_contra ne
      have := h ⟨(a, b), ne⟩
      rw [Formula.realize_not, Formula.realize_equal] at this
      exact this hab
    · have := k ⟨⟨n, r⟩, x⟩
      by_cases c : RelMap r x
      · rw [ite_eq_left c, rel] at this
        exact iff_of_true this c
      · rw [ite_eq_right c, Formula.realize_not, rel] at this
        exact iff_of_false this c
  · rintro ⟨e, he⟩
    obtain rfl : ⇑e = v := funext he
    constructor
    · rintro ⟨⟨a, b⟩, ne⟩
      rw [Formula.realize_not, Formula.realize_equal]
      exact fun h => ne (e.injective h)
    · intro r
      split_ifs with c
      · rw [rel, e.map_rel]; exact c
      · rw [Formula.realize_not, rel, e.map_rel]; exact c

/-- "There is a copy of `A`." -/
noncomputable def copy (A : Type w) [L.Structure A] [Finite A] : L.Sentence :=
  Formula.iExs A ((diagram (L := L) A).relabel Sum.inr)

omit [IsEmpty (L.Relations 0)] in
lemma copy_iff {A M : Type w} [L.Structure A] [Finite A] [L.Structure M] :
    M ⊨ copy (L := L) A ↔ Nonempty (A ↪[L] M) := by
  unfold copy Sentence.Realize
  rw [Formula.realize_iExs]
  simp only [Formula.realize_relabel, Sum.elim_comp_inr, diagram_iff]
  exact ⟨fun ⟨_, e, _⟩ => ⟨e⟩, fun ⟨e⟩ => ⟨e, e, fun _ => rfl⟩⟩

/-- The sentence `∀ x (δ_A(x) → ∃ y δ_B(x,y))`. -/
noncomputable def extension {A B : Type w} [L.Structure A] [Finite A] [L.Structure B] [Finite B]
    (i : A → B) : L.Sentence :=
  Formula.iAlls A (((diagram (L := L) A).relabel Sum.inr).imp
    (Formula.iExs B ((diagram (L := L) B).relabel Sum.inr ⊓
      Formula.iInf fun a : A => Term.equal (Term.var (Sum.inr (i a)))
        (Term.var (Sum.inl (Sum.inr a))))))

omit [IsEmpty (L.Relations 0)] in
lemma extension_iff {A B M : Type w} [L.Structure A] [Finite A] [L.Structure B] [Finite B]
    [L.Structure M] (i : A → B) : M ⊨ extension (L := L) i ↔
      ∀ e : A ↪[L] M, ∃ e' : B ↪[L] M, ∀ a, e' (i a) = e a := by
  unfold extension Sentence.Realize
  rw [Formula.realize_iAlls]
  simp only [Formula.realize_imp, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, Sum.elim_comp_inr, diagram_iff, Formula.realize_iInf,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h e
    obtain ⟨w, ⟨e', he⟩, k⟩ := h e ⟨e, fun _ => rfl⟩
    exact ⟨e', fun a => (he _).trans (k a)⟩
  · rintro h v ⟨e, he⟩
    obtain ⟨e', k⟩ := h e
    exact ⟨e', ⟨e', fun _ => rfl⟩, fun a => (k a).trans (he a)⟩

/-- Step 4 of logic.types.fraisse.proof, part (c), for every countable model. -/
theorem categorical [Countable F] (hK : Class K) (hF : Limit K F)
    {M : Type w} [L.Structure M] [Countable M] (hM : M ⊨ L.completeTheory F) :
    Nonempty (M ≃[L] F) := by
  have same (φ : L.Sentence) : M ⊨ φ ↔ F ⊨ φ := realize_iff_of_model_completeTheory F M φ
  have hin : Inside K M := by
    intro S hS
    refine (hF.age ⟨S, inferInstance⟩ hS).mp (copy_iff.mp ((same _).mp (copy_iff.mpr ?_)))
    exact ⟨S.subtype⟩
  have hex : Extends K M := by
    intro A hA B hB i
    have := hK.finite A hA
    have := hK.finite B hB
    exact (extension_iff i).mp ((same _).mpr ((extension_iff i).mpr (hF.extends hK.finite A hA B hB i)))
  exact unique hK ((limit_iff hK hin).mpr hex) hF

end Theory

/-- logic.types.fraisse.proof, all three parts. The language has countably many relation symbols,
each with at least one place, and no function symbols. -/
theorem fraisse [Countable (Σ n, L.Relations n)] (hK : Class K) :
    (∃ F : Bundled.{w} L.Structure, Countable F ∧ Limit K F) ∧
    (∀ F G : Bundled.{w} L.Structure, Countable F → Countable G → Limit K F → Limit K G →
      Nonempty (F ≃[L] G)) ∧
    (Finite (Σ n, L.Relations n) → ∀ F : Bundled.{w} L.Structure, Countable F → Infinite F →
      Limit K F → ∀ M : Bundled.{w} L.Structure, Countable M → Infinite M →
        M ⊨ L.completeTheory F → Nonempty (M ≃[L] F)) :=
  ⟨existence hK, fun _ _ _ _ hF hG => unique hK hF hG,
    fun _ _ _ _ hF _ _ _ hM => categorical hK hF hM⟩

end Arche.Lessons.TypesOfModels.Fraisse
