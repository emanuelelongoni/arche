import Arche.Lessons.Next.N9Corners.SharedA
import Arche.Lessons.First.W2Laws.Clone
import Mathlib.Data.Fintype.Sigma
import Mathlib.Basic.Countable.Basic

/-! # Laws from some point on

The theorem of Eilenberg and Schützenberger on classes of finite algebras. The index `n` of the
sequences starts at `0`, so the free algebra of number `n` has `n + 1` letters. -/

namespace Arche.Lessons.Next.N9Corners.FiniteMembers
open Arche.Lessons.UniversalAlgebra.Free SharedA
open Arche.Lessons.UniversalAlgebra.Birkhoff (rename value_rename holds_sub holds_image)
open Arche.Lessons.First.W2Laws.Clone (maps projs free_iso free_card)
open Arche.Lessons.First.W2Laws.Shared (gen)
universe u
variable {σ : Signature.{u}}

/-- All but finitely many identities of the sequence `e` hold in `A`. -/
def Almost (e : ℕ → Term σ ℕ × Term σ ℕ) (A : Alg.{u,u} σ) : Prop :=
  {n | ¬ Holds A (e n).1 (e n).2}.Finite

/-- Algebras with one element belong to `P`, and with members their subalgebras that are not empty,
their images and the products of any two. -/
structure FinClosed (P : Alg.{u,u} σ → Prop) : Prop where
  one : ∀ A : Alg.{u,u} σ, Nat.card A = 1 → P A
  sub : ∀ (A : Alg.{u,u} σ) (S : Subalg A), P A → Nonempty S.alg → P S.alg
  image : ∀ (A B : Alg.{u,u} σ) (f : Hom A B), Function.Surjective f → P A → P B
  pair : ∀ A B : Alg.{u,u} σ, P A → P B → P (pair A B)

/-- `P` consists of the finite algebras, not empty, in which almost all identities of `e` hold. -/
def ListedBy (P : Alg.{u,u} σ → Prop) (e : ℕ → Term σ ℕ × Term σ ℕ) : Prop :=
  ∀ A : Alg.{u,u} σ, Finite A → Nonempty A → (P A ↔ Almost e A)

/-! ## Step 1 -/

lemma closed_of_list {P : Alg.{u,u} σ → Prop} (fin : ∀ A, P A → Finite A ∧ Nonempty A)
    {e : ℕ → Term σ ℕ × Term σ ℕ} (h : ListedBy P e) : FinClosed P where
  one A hA := by
    have f : Finite A := Nat.finite_of_card_ne_zero (by omega)
    have s : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hA).1
    refine (h A f (Nat.card_eq_one_iff_unique.mp hA).2).mpr ?_
    exact Set.finite_empty.subset fun n hn => hn fun a => Subsingleton.elim _ _
  sub A S hA ne := by
    obtain ⟨f, n⟩ := fin A hA
    have : Finite S.alg := Subtype.finite
    exact (h _ this ne).mpr (((h A f n).mp hA).subset fun n hn k =>
      hn (holds_sub S k))
  image A B f hf hA := by
    obtain ⟨fA, n⟩ := fin A hA
    exact (h _ (Finite.of_surjective f hf) (n.map f)).mpr (((h A fA n).mp hA).subset
      fun n hn k => hn (holds_image f hf k))
  pair A B hA hB := by
    obtain ⟨fA, nA⟩ := fin A hA
    obtain ⟨fB, nB⟩ := fin B hB
    have f : Finite (SharedA.pair A B) := inferInstanceAs (Finite (A × B))
    have n : Nonempty (SharedA.pair A B) := inferInstanceAs (Nonempty (A × B))
    refine (h _ f n).mpr ((((h A fA nA).mp hA).union ((h B fB nB).mp hB)).subset fun n hn => ?_)
    by_contra k
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at k
    exact hn (holds_pair k.1 k.2)

/-! ## Step 2 -/

lemma iso_symm {A B : Alg.{u,u} σ} (h : Isomorphic A B) : Isomorphic B A := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, gf, fg⟩ := Arche.Lessons.First.W2Structures.Basic.exists_inverse f hf
  exact ⟨g, fun a b e => by rw [← fg a, ← fg b, e], fun a => ⟨f a, gf a⟩⟩

/-- There is a sequence of members in which each member occurs up to isomorphism: there are only
finitely many algebras on `{0, …, k-1}` for each `k`. -/
lemma exists_sequence [Finite σ.Sym] {P : Alg.{u,u} σ → Prop} (fin : ∀ A, P A → Finite A)
    (ne : ∃ A, P A) : ∃ A : ℕ → Alg.{u,u} σ, (∀ n, P (A n)) ∧ ∀ B, P B → ∃ n, Isomorphic (A n) B := by
  let Code := Σ k : ℕ, ∀ c : σ.Sym, (Fin (σ.places c) → Fin k) → Fin k
  let alg (c : Code) : Alg.{u,0} σ := ⟨Fin c.1, c.2⟩
  -- the codes of members
  let M := {c : Code // ∃ A, P A ∧ Isomorphic (alg c) A}
  have code (A) (hA : P A) : ∃ c : M, Isomorphic (alg c.1) A := by
    have := fin A hA
    let e := Finite.equivFin A
    let c : Code := ⟨Nat.card A, fun s a => e (A.op s fun i => e.symm (a i))⟩
    have iso : Isomorphic (alg c) A :=
      ⟨⟨e.symm, fun s a => e.symm_apply_apply _⟩, e.symm.bijective⟩
    exact ⟨⟨c, A, hA, iso⟩, iso⟩
  obtain ⟨A0, h0⟩ := ne
  have : Nonempty M := ⟨(code A0 h0).choose⟩
  have : Countable Code := inferInstance
  have : Countable M := inferInstance
  obtain ⟨q, hq⟩ := exists_surjective_nat M
  choose A hA iA using fun c : M => c.2
  refine ⟨fun n => A (q n), fun n => hA _, fun B hB => ?_⟩
  obtain ⟨c, f, hf⟩ := code B hB
  obtain ⟨n, rfl⟩ := hq c
  obtain ⟨g, hg⟩ := iA (q n)
  obtain ⟨g', h1, h2⟩ := Arche.Lessons.First.W2Structures.Basic.exists_inverse g hg
  refine ⟨n, f.comp g', hf.comp ⟨fun a b e => ?_, fun a => ⟨g a, h1 a⟩⟩⟩
  rw [← h2 a, ← h2 b, e]

variable {P : Alg.{u,u} σ → Prop}

/-- Products of finitely many members are members. -/
lemma prod_mem (c : FinClosed P) (I : Type u) [Finite I] :
    ∀ A : I → Alg.{u,u} σ, (∀ i, P (A i)) → P (prod A) := by
  induction I using Finite.induction_empty_option with
  | @of_equiv I J e ih =>
    intro A hA
    refine c.image (prod fun i => A (e i)) _ ⟨e.piCongrLeft fun j => (A j).carrier, ?_⟩
      (Equiv.surjective _) (ih _ fun i => hA _)
    · intro s a
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      refine (Equiv.piCongrLeft_apply_apply (fun j => (A j).carrier) e _ i).trans ?_
      exact congrArg ((A (e i)).op s) (funext fun k =>
        (Equiv.piCongrLeft_apply_apply (fun j => (A j).carrier) e (a k) i).symm)
  | h_empty =>
    intro A _
    have : Unique (prod A) := inferInstanceAs (Unique (∀ i, A i))
    exact c.one _ Nat.card_unique
  | @h_option I _ ih =>
    intro A hA
    let f : Hom (SharedA.pair (A none) (prod fun i => A (some i))) (prod A) :=
      ⟨fun a => fun | none => a.1 | some i => a.2 i, fun s a => funext fun
        | none => rfl
        | some i => rfl⟩
    exact c.image _ _ f (fun b => ⟨(b none, fun i => b (some i)), funext fun
      | none => rfl
      | some i => rfl⟩) (c.pair _ _ (hA _) (ih _ fun i => hA _))

/-- `Pₙ`, the product of `A₀, …, Aₙ`. -/
def Pr (A : ℕ → Alg.{u,u} σ) (n : ℕ) : Alg.{u,u} σ := prod fun i : ULift.{u} (Fin (n + 1)) => A i.down

/-- `Fₙ`, the free algebra of `{Pₙ}` on `n + 1` letters. -/
noncomputable abbrev Fr (A : ℕ → Alg.{u,u} σ) (n : ℕ) : Alg.{u,u} σ := F (· = Pr A n) (Fin (n + 1))

lemma fr_nonempty (A : ℕ → Alg.{u,u} σ) (n : ℕ) : Nonempty (Fr A n) := ⟨cls _ (.var 0)⟩

/-- `Fₙ` belongs to `P`: it is isomorphic to a subalgebra of a product of finitely many copies of
`Pₙ`. -/
lemma fr_mem (c : FinClosed P) (fin : ∀ A, P A → Finite A) {A : ℕ → Alg.{u,u} σ}
    (hA : ∀ n, P (A n)) (n : ℕ) : P (Fr A n) := by
  have p : P (Pr A n) := prod_mem c _ _ fun i => hA _
  have : Finite (Pr A n) := fin _ p
  obtain ⟨f, hf, -⟩ := free_iso (Pr A n) (n + 1)
  obtain ⟨g, hg⟩ := iso_symm ⟨f, hf⟩
  have m : P (maps (Pr A n) (n + 1)) := prod_mem c _ _ fun _ => p
  exact c.image _ _ g hg.2 (c.sub _ _ m ((fr_nonempty A n).map f))

/-! ## Step 3 -/
section
variable (A : ℕ → Alg.{u,u} σ) (n : ℕ)

/-- A term `t_c` that represents `c`. -/
noncomputable def rep (c : Fr A n) : Term σ (Fin (n + 1)) := ((sim (· = Pr A n) _).proj_surjective c).choose

lemma cls_rep (c : Fr A n) : cls (· = Pr A n) (rep A n c) = c :=
  ((sim (· = Pr A n) _).proj_surjective c).choose_spec

/-- The places in the finite set `Eₙ`: a letter, or a symbol with elements of `Fₙ`. -/
abbrev Place : Type u := ULift.{u} (Fin (n + 1)) ⊕ Σ s : σ.Sym, (Fin (σ.places s) → Fr A n)

/-- The identities of `Eₙ`, in the letters of `Fₙ`: `xᵢ ≈ t_c` and `s(t_{c₁},…) ≈ t_c`. -/
noncomputable def E : Place A n → Term σ (Fin (n + 1)) × Term σ (Fin (n + 1))
  | .inl i => (.var i.down, rep A n (cls _ (.var i.down)))
  | .inr ⟨s, c⟩ => (.app s fun i => rep A n (c i), rep A n ((Fr A n).op s c))

/-- In each identity of `Eₙ` both sides represent the same element of `Fₙ`. -/
lemma e_cls (z : Place A n) : cls (· = Pr A n) (E A n z).1 = cls _ (E A n z).2 := by
  match z with
  | .inl i => exact (cls_rep A n _).symm
  | .inr ⟨s, c⟩ =>
    refine ((sim (· = Pr A n) _).proj.map_op s _).trans ?_
    refine Eq.trans ?_ (cls_rep A n _).symm
    exact congrArg ((Fr A n).op s) (funext fun i => cls_rep A n (c i))

/-- So `Eₙ` holds in `Pₙ`, and in its images `A₀, …, Aₙ`. -/
lemma e_holds (ne : ∀ i, Nonempty (A i)) (z : Place A n) {m : ℕ} (h : m ≤ n) :
    Holds (A m) (E A n z).1 (E A n z).2 := by
  have k : Holds (Pr A n) (E A n z).1 (E A n z).2 :=
    (cls_eq _ _ _).mp (e_cls A n z) _ rfl
  classical
  let i : ULift.{u} (Fin (n + 1)) := ⟨⟨m, by omega⟩⟩
  let f : Hom (Pr A n) (A m) := ⟨fun a => a i, fun _ _ => rfl⟩
  refine holds_image f (fun b => ?_) k
  let d : ∀ j : ULift.{u} (Fin (n + 1)), A j.down := fun j => (ne _).some
  exact ⟨Function.update d i b, Function.update_self (β := fun j => A j.down) i b d⟩
end

/-! ## Step 5 -/

/-- If `Eₙ` holds in `B` and the values `b` exhaust `B`, then `B` is an image of `Fₙ`. -/
lemma image_of_free (A : ℕ → Alg.{u,u} σ) (n : ℕ) {B : Alg.{u,u} σ}
    (h : ∀ z, Holds B (E A n z).1 (E A n z).2) (b : Fin (n + 1) → B) (hb : Function.Surjective b) :
    ∃ f : Hom (Fr A n) B, Function.Surjective f := by
  refine ⟨⟨fun c => value b (rep A n c), fun s c => ?_⟩, fun y => ?_⟩
  · exact (h (.inr ⟨s, c⟩) b).symm
  · obtain ⟨i, rfl⟩ := hb y
    exact ⟨_, (h (.inl ⟨i⟩) b).symm⟩

/-! ## The theorem -/

/-- An identity in the letters `x₀, …, xₙ`, read in the letters `x₀, x₁, …`. -/
lemma holds_rename {n : ℕ} (B : Alg.{u,u} σ) (ne : Nonempty B) (t t' : Term σ (Fin (n + 1))) :
    Holds B (rename Fin.val t) (rename Fin.val t') ↔ Holds B t t' := by
  constructor
  · intro h a
    let b : ℕ → B := fun i => if k : i < n + 1 then a ⟨i, k⟩ else ne.some
    have eb : (fun i : Fin (n + 1) => b i.val) = a := funext fun i => dite_eq_left i.2
    have := h b
    rwa [value_rename, value_rename, eb] at this
  · intro h a
    rw [value_rename, value_rename]
    exact h _

lemma list_of_closed [Finite σ.Sym] (fin : ∀ A, P A → Finite A ∧ Nonempty A) (c : FinClosed P) :
    ∃ e, ListedBy P e := by
  have ne : ∃ A, P A := ⟨⟨PUnit, fun _ _ => ⟨⟩⟩, c.one _ (Nat.card_unique (α := PUnit))⟩
  obtain ⟨A, hA, all⟩ := exists_sequence (fun A h => (fin A h).1) ne
  have finF (n : ℕ) : Finite (Fr A n) := (fin _ (fr_mem c (fun A h => (fin A h).1) hA n)).1
  have finPlace (n : ℕ) : Finite (Place A n) := inferInstance
  -- write the sets `E₀, E₁, …` as one sequence
  have : Infinite (Σ n, Place A n) :=
    Infinite.of_injective (fun n => (⟨n, .inl ⟨0⟩⟩ : Σ n, Place A n)) fun m n h => congrArg Sigma.fst h
  have : Countable (Σ n, Place A n) := inferInstance
  obtain ⟨w⟩ : Nonempty (ℕ ≃ Σ n, Place A n) := nonempty_equiv_of_countable
  let e' : (Σ n, Place A n) → Term σ ℕ × Term σ ℕ := fun z =>
    (rename Fin.val (E A z.1 z.2).1, rename Fin.val (E A z.1 z.2).2)
  let e : ℕ → Term σ ℕ × Term σ ℕ := fun k => e' (w k)
  refine ⟨e, fun B fB nB => ⟨fun hB => ?_, fun hB => ?_⟩⟩
  · -- Step 4. `B ≅ A_m`, and `Eₙ` holds in it for `n ≥ m`
    obtain ⟨m, f, hf⟩ := all B hB
    have f1 : (⋃ n ∈ Set.Iio m, Set.range fun z : Place A n => (⟨n, z⟩ : Σ n, Place A n)).Finite :=
      (Set.finite_Iio m).biUnion fun n _ => Set.finite_range _
    refine (f1.preimage w.injective.injOn).subset fun k hk => ?_
    by_contra no
    apply hk
    have le : m ≤ (w k).1 := by
      by_contra lt
      exact no (Set.mem_biUnion (Set.mem_Iio.mpr (not_le.mp lt)) ⟨(w k).2, rfl⟩)
    exact (holds_rename B nB _ _).mpr
      (holds_image f hf.2 (e_holds A _ (fun i => (fin _ (hA i)).2) _ le))
  · -- Step 5. choose `n` large enough
    obtain ⟨N, hN⟩ := (hB.image fun k => (w k).1).bddAbove
    let n := max (N + 1) (Nat.card B)
    have holds (z : Place A n) : Holds B (E A n z).1 (E A n z).2 := by
      by_contra no
      have k : ¬ Holds B (e (w.symm ⟨n, z⟩)).1 (e (w.symm ⟨n, z⟩)).2 := by
        change ¬ Holds B (e' (w (w.symm ⟨n, z⟩))).1 (e' (w (w.symm ⟨n, z⟩))).2
        rw [w.apply_symm_apply]
        exact fun h => no ((holds_rename B nB _ _).mp h)
      have l := hN ⟨_, k, rfl⟩
      simp only [w.apply_symm_apply] at l
      omega
    obtain ⟨b, hb⟩ : ∃ b : Fin (n + 1) → B, Function.Surjective b := by
      let q := Finite.equivFin B
      have pos : 0 < Nat.card B := Nat.card_pos
      refine ⟨fun i => if h : i.1 < Nat.card B then q.symm ⟨i, h⟩ else q.symm ⟨0, pos⟩, fun y => ?_⟩
      have lt := (q y).2
      exact ⟨⟨q y, by omega⟩, (dite_eq_left lt).trans (q.symm_apply_apply y)⟩
    obtain ⟨f, hf⟩ := image_of_free A n holds b hb
    exact c.image _ _ f hf (fr_mem c (fun A h => (fin A h).1) hA n)

/-- `alg.corners.finite-members.proof` (Eilenberg and Schützenberger). A class `P` of finite
algebras, which are not empty, of a signature with finitely many symbols, closed under isomorphism:
it has the closure properties of (a) if and only if there is a sequence of identities such that a
finite algebra belongs to `P` exactly if all but finitely many of them hold in it. -/
theorem finite_members [Finite σ.Sym] (P : Alg.{u,u} σ → Prop)
    (fin : ∀ A, P A → Finite A ∧ Nonempty A) (_iso : ∀ A B, Isomorphic A B → P A → P B) :
    ((∀ A : Alg.{u,u} σ, Nat.card A = 1 → P A) ∧
      (∀ A (S : Subalg A), P A → Nonempty S.alg → P S.alg) ∧
      (∀ A B (f : Hom A B), Function.Surjective f → P A → P B) ∧
      ∀ A B, P A → P B → P (SharedA.pair A B)) ↔
    ∃ e : ℕ → Term σ ℕ × Term σ ℕ, ∀ A : Alg.{u,u} σ, Finite A → Nonempty A →
      (P A ↔ {n | ¬ Holds A (e n).1 (e n).2}.Finite) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => list_of_closed fin ⟨h1, h2, h3, h4⟩, fun ⟨_, h⟩ =>
    have c := closed_of_list fin h
    ⟨c.one, c.sub, c.image, c.pair⟩⟩

end Arche.Lessons.Next.N9Corners.FiniteMembers
