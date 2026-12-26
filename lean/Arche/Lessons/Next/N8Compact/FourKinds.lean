import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Algebra.Field.CharP
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic
import TauCeti.ModelTheory.Algebra.Group.Basic

/-! Classes that one sentence describes, or only a list, or only the complement, or neither. -/

namespace Arche.Lessons.Next.N8Compact.FourKinds

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field BoundedFormula TauCeti
open TauCeti.Group Filter

/-- A class of structures for the language `L`. -/
abbrev Class (L : Language.{0, 0}) := ∀ M : Type, L.Structure M → Prop

variable {L : Language.{0, 0}}

/-- All other structures. -/
def others (K : Class L) : Class L := fun M s => ¬ K M s

/-- One sentence describes the class. -/
def One (K : Class L) : Prop := ∃ φ : L.Sentence, ∀ (M : Type) [s : L.Structure M], M ⊨ φ ↔ K M s

/-- The models of `T` are exactly the structures in the class. -/
def Describes (T : L.Theory) (K : Class L) : Prop :=
  ∀ (M : Type) [s : L.Structure M], M ⊨ T ↔ K M s

def Listed (K : Class L) : Prop := ∃ T : L.Theory, Describes T K

def Kind1 (K : Class L) : Prop := One K
def Kind2 (K : Class L) : Prop := Listed K ∧ ¬ One K
def Kind3 (K : Class L) : Prop := Kind2 (others K)
def Kind4 (K : Class L) : Prop := ¬ Listed K ∧ ¬ Listed (others K)

/-- `logic.compact.one-sentence`, the easy direction: if one sentence describes the complement, its
negation describes the class. -/
theorem listed_of_one_others {K : Class L} (h : One (others K)) : Listed K := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨{φ.not}, fun M s => ?_⟩
  rw [Theory.model_iff]
  simp only [Set.mem_singleton_iff, forall_eq, Sentence.realize_not, hφ M]
  exact not_not

/-- Compactness, as it is used here: a list has a model, if each sentence of it is true in almost
all of the structures `M i`. -/
theorem compact {ι : Type} (l : Filter ι) [NeBot l] (M : ι → Type) [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] (T : L.Theory) (h : ∀ ψ ∈ T, ∀ᶠ i in l, M i ⊨ ψ) :
    T.IsSatisfiable := by
  refine Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr fun s hs => ?_
  obtain ⟨i, hi⟩ := ((eventually_all_finset s).mpr fun ψ hψ => h ψ (hs hψ)).exists
  have : M i ⊨ (s : L.Theory) := (Theory.model_iff _).mpr hi
  exact Theory.Model.isSatisfiable (M i)

instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

theorem large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < (p : ℕ) := by
  have h := (Set.finite_le_nat n).preimage (f := ((↑) : Nat.Primes → ℕ)) Subtype.val_injective.injOn
  filter_upwards [h.compl_mem_cofinite] with p hp
  exact not_le.mp hp

/-! ### Groups -/

attribute [local instance] structureOfGroup

/-- The class of the groups with the property `Q`. -/
def groupsWith (Q : ∀ (G : Type) [Group G], Prop) : Class Language.group :=
  fun M s => ∃ _ : Group M, structureOfGroup M = s ∧ Q M

/-- The conjunction of the group axioms. -/
def γ : Language.group.Sentence :=
  GroupAxiom.mulAssoc.toSentence ⊓ (GroupAxiom.oneMul.toSentence ⊓
    GroupAxiom.invMulCancel.toSentence)

theorem realize_γ (G : Type) [Group G] : G ⊨ γ := by
  have h (a : GroupAxiom) : G ⊨ a.toSentence :=
    Theory.realize_sentence_of_mem Theory.group ⟨a, rfl⟩
  exact Formula.realize_inf.mpr ⟨h _, Formula.realize_inf.mpr ⟨h _, h _⟩⟩

theorem group_of_γ (M : Type) [s : Language.group.Structure M] (h : M ⊨ γ) :
    ∃ _ : Group M, structureOfGroup M = s := by
  have : M ⊨ Theory.group := by
    rw [Theory.model_iff]
    obtain ⟨h1, h2⟩ := Formula.realize_inf.mp h
    obtain ⟨h2, h3⟩ := Formula.realize_inf.mp h2
    rintro _ ⟨_ | _ | _, rfl⟩
    exacts [h1, h2, h3]
  exact ⟨groupOfModel M, structureOfGroup_ofStructure M⟩

/-- The power `x ^ n` as a term. -/
def power {α : Type} (x : Language.group.Term α) : ℕ → Language.group.Term α
  | 0 => 1
  | n + 1 => power x n * x

theorem realize_power {G α : Type} [Group G] (v : α → G) (t : Language.group.Term α) (n : ℕ) :
    (power t n).realize v = t.realize v ^ n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power, realize_mul, ih, pow_succ]

/-! ### Step 1 -/

/-- "`x · x = 1` for all `x`" -/
def squares : Language.group.Sentence :=
  ∀' ((&0 * &0 : Language.group.Term (Empty ⊕ Fin 1)) =' 1)

theorem realize_squares {G : Type} [Group G] : G ⊨ squares ↔ ∀ x : G, x * x = 1 := by
  simp [squares, Sentence.Realize, Formula.Realize, Fin.snoc]

theorem step1 : Kind1 (groupsWith fun G _ => ∀ x : G, x ^ 2 = 1) := by
  refine ⟨γ ⊓ squares, fun M s => ?_⟩
  rw [Sentence.realize_inf]
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨g, rfl⟩ := group_of_γ M h
    exact ⟨g, rfl, fun x => (sq x).trans (realize_squares.mp hs x)⟩
  · rintro ⟨g, rfl, h⟩
    exact ⟨realize_γ M, realize_squares.mpr fun x => (sq x).symm.trans (h x)⟩

/-! ### Step 2 -/

/-- The class of the fields of characteristic `0`. -/
def fieldsZero : Class Language.ring :=
  fun M s => ∃ (_ : Field M) (c : CompatibleRing M), c.toStructure = s ∧ CharZero M

/-- The field axioms and the sentences `¬ (1 + ⋯ + 1 = 0)` with `p` summands describe the class. -/
theorem describes_fieldsZero : Describes (Theory.fieldOfChar 0) fieldsZero := by
  intro M s
  constructor
  · intro h
    have hf : M ⊨ Theory.field := h.mono Set.subset_union_left
    let f := fieldOfModelField M
    let c := compatibleRingOfModelField M
    have : CharP M 0 := charP_of_model_fieldOfChar 0 M
    exact ⟨f, c, rfl, CharP.charP_to_charZero M⟩
  · rintro ⟨f, c, rfl, h⟩
    have : CharP M 0 := CharP.ofCharZero M
    infer_instance

noncomputable instance (p : Nat.Primes) : CompatibleRing (ZMod p) := compatibleRingOfRing _

/-- Each sentence of the list is true in `𝔽_p` for almost all `p`. -/
theorem large_fields {ψ : Language.ring.Sentence} (h : ψ ∈ Theory.fieldOfChar 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ZMod p ⊨ ψ := by
  rcases h with h | h
  · exact .of_forall fun p => Theory.realize_sentence_of_mem Theory.field h
  · rw [ite_eq_left rfl] at h
    obtain ⟨q, hq, rfl⟩ := h
    filter_upwards [large q] with p hp
    rw [Sentence.realize_not]
    intro h0
    have h1 : ((q : ℕ) : ZMod p) = 0 := (realize_eqZero q _).mp h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd (Nat.Prime.pos hq) h1) (by omega)

theorem step2 : Kind2 fieldsZero := by
  refine ⟨⟨_, describes_fieldsZero⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  have follows : Theory.fieldOfChar 0 ⊨ᵇ φ := Theory.models_sentence_iff.mpr fun M =>
    (hφ M).mpr ((describes_fieldsZero M).mp M.is_model)
  obtain ⟨T0, h0, hT0⟩ := Theory.models_iff_finset_models.mp follows
  obtain ⟨p, hp⟩ := ((eventually_all_finset T0).mpr fun ψ hψ => large_fields (h0 hψ)).exists
  have : ZMod p ⊨ (T0 : Language.ring.Theory) := (Theory.model_iff _).mpr hp
  obtain ⟨f, c, _, h⟩ := (hφ (ZMod p)).mp (hT0.realize_sentence (ZMod p))
  exact not_injective_infinite_finite (Nat.cast : ℕ → ZMod p) (@Nat.cast_injective _ _ h)

/-! ### Step 3 -/

/-- "If `x ^ n = 1`, then `x = 1`, for all `x`." -/
def τ (n : ℕ) : Language.group.Sentence :=
  ∀' ((power (&0 : Language.group.Term (Empty ⊕ Fin 1)) n =' 1) ⟹ (&0 =' 1))

theorem realize_τ {G : Type} [Group G] (n : ℕ) : G ⊨ τ n ↔ ∀ x : G, x ^ n = 1 → x = 1 := by
  simp [τ, Sentence.Realize, Formula.Realize, Fin.snoc, realize_power]

/-- The groups that contain an element of finite order other than the neutral element. -/
def someTorsion : Class Language.group := groupsWith fun G _ => ∃ x : G, x ≠ 1 ∧ IsOfFinOrder x

theorem step3_list :
    Describes {ψ | ∃ n, 2 ≤ n ∧ ψ = γ.imp (τ n)} (others someTorsion) := by
  intro M s
  rw [Theory.model_iff]
  constructor
  · rintro h ⟨g, rfl, x, hx, hf⟩
    have h1 := hf.orderOf_pos
    have h2 : orderOf x ≠ 1 := fun e => hx (orderOf_eq_one_iff.mp e)
    have := h _ ⟨orderOf x, by omega, rfl⟩
    exact hx ((realize_τ _).mp (Formula.realize_imp.mp this (realize_γ M)) x (pow_orderOf_eq_one x))
  · rintro h _ ⟨n, hn, rfl⟩
    refine Formula.realize_imp.mpr fun hγ => ?_
    obtain ⟨g, rfl⟩ := group_of_γ M hγ
    refine (realize_τ n).mpr fun x hx => ?_
    by_contra hne
    exact h ⟨g, rfl, x, hne, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, hx⟩⟩

/-- The cyclic group of order `p`. -/
abbrev C (p : Nat.Primes) : Type := Multiplicative (ZMod p)

theorem card_C (p : Nat.Primes) : Nat.card (C p) = p := by simp

theorem not_listed_someTorsion : ¬ Listed someTorsion := by
  rintro ⟨T, hT⟩
  have sat : (T ∪ {ψ | ∃ n, 2 ≤ n ∧ ψ = τ n}).IsSatisfiable := by
    refine compact cofinite C _ ?_
    rintro ψ (hψ | ⟨n, hn, rfl⟩)
    · refine .of_forall fun p => ?_
      have : C p ⊨ T := (hT (C p)).mpr
        ⟨inferInstance, rfl, Multiplicative.ofAdd 1, by simp, isOfFinOrder_of_finite _⟩
      exact Theory.realize_sentence_of_mem T hψ
    · filter_upwards [large n] with p hp
      refine (realize_τ n).mpr fun x hx => ?_
      have h1 : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hx
      have h2 : orderOf x ∣ p := by
        have := orderOf_dvd_natCard x
        rwa [card_C] at this
      rcases (Nat.dvd_prime p.2).mp h2 with h | h
      · exact orderOf_eq_one_iff.mp h
      · have := Nat.le_of_dvd (by omega) h1
        omega
  obtain ⟨N⟩ := sat
  obtain ⟨g, e, x, hx, hf⟩ := (hT N).mp (N.is_model.mono Set.subset_union_left)
  have h1 := hf.orderOf_pos
  have h2 : orderOf x ≠ 1 := fun e => hx (orderOf_eq_one_iff.mp e)
  have h3 : N ⊨ τ (orderOf x) :=
    N.is_model.realize_of_mem _ (.inr ⟨orderOf x, by omega, rfl⟩)
  rw [← e] at h3
  exact hx ((realize_τ _).mp h3 x (pow_orderOf_eq_one x))

theorem step3 : Kind3 someTorsion :=
  ⟨⟨_, step3_list⟩, fun h => not_listed_someTorsion (listed_of_one_others h)⟩

/-! ### Step 4 -/

/-- The groups in which every element has finite order. -/
def allTorsion : Class Language.group := groupsWith fun G _ => ∀ x : G, IsOfFinOrder x

/-- The group `ℚ/ℤ`, written with multiplication. -/
abbrev Q : Type := Multiplicative (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))

/-- The element `1/m + ℤ`. -/
def part (m : ℕ) : Q := Multiplicative.ofAdd (((1 / m : ℚ)) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))

theorem torsion_Q (x : Q) : IsOfFinOrder x := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q.den, q.den_pos, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, ← hq, ← QuotientAddGroup.mk_nsmul, toAdd_one, QuotientAddGroup.eq_zero_iff]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨q.num, ?_⟩
  rw [zsmul_one, nsmul_eq_mul, Rat.den_mul_eq_num]

/-- `1/m + ℤ` has the order `m`: its multiples by `n` are not `0` for `1 ≤ n < m`. -/
theorem part_pow {m n : ℕ} (hn : 1 ≤ n) (h : n < m) : part m ^ n ≠ 1 := by
  intro e
  have e' := congrArg Multiplicative.toAdd e
  rw [toAdd_pow, part, toAdd_ofAdd, ← QuotientAddGroup.mk_nsmul, toAdd_one,
    QuotientAddGroup.eq_zero_iff] at e'
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp e'
  have hm : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [zsmul_one, nsmul_eq_mul, mul_one_div, eq_div_iff hm] at hk
  have hk' : k * m = n := by exact_mod_cast hk
  have : (m : ℤ) ∣ n := ⟨k, by rw [← hk', mul_comm]⟩
  have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp this)
  omega

/-- The formula `¬ (c ^ n = 1)`. -/
def notOne (n : ℕ) : Language.group.Formula Unit := (Term.equal (power (.var ()) n) 1).not

theorem realize_notOne {G : Type} [Group G] (n : ℕ) (v : Unit → G) :
    (notOne n).Realize v ↔ v () ^ n ≠ 1 := by
  simp [notOne, realize_power]

/-- There is a structure `N` with the same true sentences as `ℚ/ℤ` and an element `c` for which all
the formulas `¬ (c ^ n = 1)` with `n ≥ 1` are true. The language with a constant for `c` is
`Language.group[[Unit]]`. -/
theorem larger_relative : ∃ (N : Type) (_ : Language.group.Structure N) (c : N),
    (∀ φ : Language.group.Sentence, N ⊨ φ ↔ Q ⊨ φ) ∧
    ∀ n, 1 ≤ n → (notOne n).Realize fun _ => c := by
  let i := Language.group.lhomWithConstants Unit
  let c (m : ℕ) : (constantsOn Unit).Structure Q := constantsOn.structure fun _ => part m
  let s (m : ℕ) : Language.group[[Unit]].Structure Q :=
    @withConstantsStructure Language.group Q _ Unit (c m)
  have sat : (i.onTheory (Language.group.completeTheory Q) ∪
      {ψ | ∃ n, 1 ≤ n ∧ ψ = Formula.equivSentence (notOne n)}).IsSatisfiable := by
    refine @compact _ ℕ atTop _ (fun _ => Q) s _ _ ?_
    rintro ψ (hψ | ⟨n, hn, rfl⟩)
    · refine .of_forall fun m => ?_
      let := c m
      have h : Q ⊨ i.onTheory (Language.group.completeTheory Q) :=
        (LHom.onTheory_model i _).mpr inferInstance
      exact Theory.realize_sentence_of_mem _ hψ
    · filter_upwards [eventually_gt_atTop n] with m hm
      let := c m
      refine (Formula.realize_equivSentence Q (notOne n)).mpr ((realize_notOne n _).mpr ?_)
      exact part_pow hn hm
  obtain ⟨N⟩ := sat
  let r : Language.group.Structure N := i.reduct N
  have hN : N ⊨ Language.group.completeTheory Q :=
    (LHom.onTheory_model i _).mp (N.is_model.mono Set.subset_union_left)
  refine ⟨N, r, (Language.group.con () : N), fun φ => ?_, fun n hn => ?_⟩
  · have up (φ : Language.group.Sentence) (h : Q ⊨ φ) : N ⊨ φ := hN.realize_of_mem φ h
    refine ⟨fun h => ?_, up φ⟩
    by_contra h0
    exact (Sentence.realize_not N).mp (up φ.not ((Sentence.realize_not Q).mpr h0)) h
  · exact (Formula.realize_equivSentence N (notOne n)).mp
      (N.is_model.realize_of_mem _ (.inr ⟨n, hn, rfl⟩))

theorem step4 : Kind4 allTorsion := by
  obtain ⟨N, r, c, same, hc⟩ := larger_relative
  have inQ : allTorsion Q (structureOfGroup Q) := ⟨inferInstance, rfl, torsion_Q⟩
  have notN : ¬ allTorsion N r := by
    rintro ⟨g, rfl, h⟩
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.mp (h c)
    exact (realize_notOne n _).mp (hc n hn) e
  -- a list that has one of the two as a model has the other one too
  have both (T : Language.group.Theory) : N ⊨ T ↔ Q ⊨ T := by
    simp only [Theory.model_iff, same]
  constructor
  · rintro ⟨T, hT⟩
    exact notN ((hT N).mp ((both T).mpr ((hT Q).mpr inQ)))
  · rintro ⟨T, hT⟩
    exact (hT Q).mp ((both T).mp ((hT N).mpr notN)) inQ

/-- `x.logic.compact.four-kinds.solution`. (a) The groups with `x ^ 2 = 1` for all `x` are of kind
(1), (b) the fields of characteristic `0` of kind (2), (c) the groups with an element of finite order
other than `1` of kind (3), (d) the groups in which every element has finite order of kind (4). -/
theorem four_kinds :
    Kind1 (groupsWith fun G _ => ∀ x : G, x ^ 2 = 1) ∧
    Kind2 fieldsZero ∧
    Kind3 (groupsWith fun G _ => ∃ x : G, x ≠ 1 ∧ IsOfFinOrder x) ∧
    Kind4 (groupsWith fun G _ => ∀ x : G, IsOfFinOrder x) :=
  ⟨step1, step2, step3, step4⟩

end Arche.Lessons.Next.N8Compact.FourKinds
