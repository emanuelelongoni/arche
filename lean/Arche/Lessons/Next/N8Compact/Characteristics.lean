import Arche.Lessons.Next.N8Compact.ComplexVote
import Arche.Lessons.Next.N8Compact.SpaceOfTheories
import Arche.Lessons.TruthInStructures.ClosedFields

/-!
# The primes converge to zero

Certificate for `logic.compact.eg-characteristics`. `K p` is the algebraic closure of the field with `p`
elements from `ComplexVote`.
-/

namespace Arche.Lessons.Next.N8Compact.Characteristics

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field Set Topology
open Arche.Lessons.TruthInStructures SpaceOfTheories ComplexVote

universe w

/-- The language of rings. -/
abbrev R : FirstOrder.Language.{0, 0} := Language.ring

/-! ### The points -/

/-- `t_p` -/
noncomputable def pt (p : Nat.Primes) : Space R := pointOf R (K p)

/-- `t_0` -/
noncomputable def zero : Space R := pointOf R ℂ

theorem point_eq {q : ℕ} (hq : q.Prime ∨ q = 0) (F : Type w) (G : Type) [Field F] [IsAlgClosed F]
    [CompatibleRing F] [CharP F q] [Field G] [IsAlgClosed G] [CompatibleRing G] [CharP G q] :
    pointOf R F = pointOf R G :=
  Subtype.ext <| Set.ext fun φ => (mem_pointOf F φ).trans <|
    (((ClosedFields.complete hq).realize_sentence_iff φ F).trans
      ((ClosedFields.complete hq).realize_sentence_iff φ G).symm).trans (mem_pointOf G φ).symm

/-- Algebraically closed fields of characteristic `p` give the point `t_p`. -/
theorem point_prime (p : Nat.Primes) (F : Type w) [Field F] [IsAlgClosed F] [CompatibleRing F]
    [CharP F p.val] : pointOf R F = pt p := point_eq (Or.inl p.2) F (K p)

/-- Algebraically closed fields of characteristic `0` give the point `t_0`. -/
theorem point_zero (F : Type w) [Field F] [IsAlgClosed F] [CompatibleRing F] [CharP F 0] :
    pointOf R F = zero := point_eq (Or.inr rfl) F ℂ

theorem pt_mem (p : Nat.Primes) (φ : R.Sentence) : pt p ∈ basic φ ↔ Theory.ACF p.val ⊨ᵇ φ :=
  (mem_pointOf (K p) φ).trans ((ClosedFields.complete (Or.inl p.2)).realize_sentence_iff φ (K p))

/-- The sentence `q · 1 = 0` is true in `t_p` only if `p = q`. -/
theorem pt_mem_eqZero (p q : Nat.Primes) : pt p ∈ basic (eqZero q.val) ↔ p = q := by
  refine ((mem_pointOf (K p) _).trans (realize_eqZero q.val _)).trans ?_
  rw [CharP.cast_eq_zero_iff (K p) p.val, Nat.prime_dvd_prime_iff_eq p.2 q.2]
  exact Subtype.ext_iff.symm

theorem zero_notMem_eqZero (q : Nat.Primes) : zero ∉ basic (eqZero q.val) := fun h =>
  q.2.ne_zero (Nat.cast_eq_zero.1 ((realize_eqZero (K := ℂ) q.val _).1 ((mem_pointOf ℂ _).1 h)))

theorem pt_injective : Function.Injective pt := fun _ q h =>
  (pt_mem_eqZero _ q).1 (h ▸ (pt_mem_eqZero q q).2 rfl)

theorem pt_ne_zero (p : Nat.Primes) : pt p ≠ zero := fun h =>
  zero_notMem_eqZero p (h ▸ (pt_mem_eqZero p p).2 rfl)

/-- `X`: the points `t_0` and `t_p`. -/
noncomputable def X : Set (Space R) := insert zero (range pt)

/-- The list of sentences whose models are the algebraically closed fields: the axioms of fields, and
for each `n ≥ 1` "every polynomial of degree `n` with leading coefficient `1` has a root". -/
noncomputable def closedFields : R.Theory := Theory.field ∪ genericMonicPolyHasRoot '' {n | 0 < n}

/-- An algebraically closed field is a model of the list. -/
theorem model_closedFields (F : Type w) [Field F] [IsAlgClosed F] [CompatibleRing F] :
    F ⊨ closedFields := by
  obtain ⟨q, _⟩ := CharP.exists F
  have h : F ⊨ Theory.ACF q := inferInstance
  exact h.mono (union_subset_union_left _ subset_union_left)

/-- A structure that is a model of the list is an algebraically closed field, so its point is in
`X`. -/
theorem mem_X_of_model (M : Type) [Nonempty M] [R.Structure M] (h : M ⊨ closedFields) :
    pointOf R M ∈ X := by
  have : Theory.field.Model M := Theory.Model.mono h subset_union_left
  let _ := fieldOfModelField M
  let _ := compatibleRingOfModelField M
  obtain ⟨q, hq⟩ := CharP.exists M
  have : M ⊨ Theory.ACF q := by
    refine Theory.model_union_iff.2 ⟨inferInstance, Theory.Model.mono h subset_union_right⟩
  have := isAlgClosed_of_model_ACF q M
  rcases CharP.char_is_prime_or_zero M q with h1 | rfl
  · have : CharP M (⟨q, h1⟩ : Nat.Primes).val := hq
    exact Or.inr ⟨⟨q, h1⟩, (point_prime ⟨q, h1⟩ M).symm⟩
  · exact Or.inl (point_zero M)

theorem mem_models (T : R.Theory) (M : Type) [Nonempty M] [R.Structure M] :
    pointOf R M ∈ models T ↔ M ⊨ T :=
  (forall₂_congr fun φ _ => mem_pointOf M φ).trans (Theory.model_iff T).symm

theorem X_eq : X = models closedFields := by
  ext t
  constructor
  · rintro (rfl | ⟨p, rfl⟩)
    · exact (mem_models _ ℂ).2 (model_closedFields ℂ)
    · exact (mem_models _ (K p)).2 (model_closedFields (K p))
  · intro h
    obtain ⟨M, _, _, rfl⟩ := exists_model t
    exact mem_X_of_model M ((mem_models _ M).1 h)

theorem X_closed : IsClosed X := (closed_iff _).2 ⟨_, X_eq⟩

theorem X_compact : IsCompact X :=
  have := compact (L := R)
  X_closed.isCompact

/-! ### The topology -/

/-- `t_p` as a point of `X` -/
noncomputable def xp (p : Nat.Primes) : X := ⟨pt p, Or.inr ⟨p, rfl⟩⟩

/-- `t_0` as a point of `X` -/
noncomputable def x0 : X := ⟨zero, Or.inl rfl⟩

theorem X_cases (x : X) : x = x0 ∨ ∃ p, x = xp p := by
  obtain ⟨_, rfl | ⟨p, rfl⟩⟩ := x
  · exact Or.inl rfl
  · exact Or.inr ⟨p, rfl⟩

theorem xp_injective : Function.Injective xp := fun _ _ h => pt_injective (congrArg Subtype.val h)

theorem xp_ne_x0 (p : Nat.Primes) : xp p ≠ x0 := fun h => pt_ne_zero p (congrArg Subtype.val h)

/-- The sentence `p · 1 = 0` separates `t_p` from all other points of `X`. -/
theorem open_point (p : Nat.Primes) : IsOpen {xp p} := by
  have h : {xp p} = Subtype.val ⁻¹' basic (eqZero p.val) := by
    ext x
    rcases X_cases x with rfl | ⟨q, rfl⟩
    · exact iff_of_false (xp_ne_x0 p).symm (zero_notMem_eqZero p)
    · exact xp_injective.eq_iff.trans (pt_mem_eqZero q p).symm
  rw [h]
  exact (isOpen_basic _).preimage continuous_subtypeVal

/-- By `logic.models.closed-fields` (c). -/
theorem almost_all_sentence {φ : R.Sentence} (h : zero ∈ basic φ) : {p | pt p ∉ basic φ}.Finite := by
  simp only [pt_mem]
  exact (ClosedFields.transfer φ).2 ((mem_pointOf ℂ φ).1 h)

/-- Every open set around `t_0` contains almost all `t_p`. -/
theorem almost_all {U : Set X} (hU : IsOpen U) (h : x0 ∈ U) : {p | xp p ∉ U}.Finite := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨φ, h1, h2⟩ := exists_basic hV h
  exact (almost_all_sentence h1).subset fun p hp h3 => hp (h2 h3)

/-- All open sets of `X`. -/
theorem open_iff (U : Set X) : IsOpen U ↔ (x0 ∈ U → {p | xp p ∉ U}.Finite) := by
  refine ⟨almost_all, fun h => ?_⟩
  have := hausdorff (L := R)
  by_cases h0 : x0 ∈ U
  · have h1 : Uᶜ = xp '' {p | xp p ∉ U} := by
      ext x
      rcases X_cases x with rfl | ⟨q, rfl⟩
      · exact iff_of_false (fun h => h h0) fun ⟨p, _, e⟩ => xp_ne_x0 p e
      · exact (xp_injective.mem_set_image (s := {p | xp p ∉ U})).symm
    rw [← isClosed_compl_iff, h1]
    exact ((h h0).image _).isClosed
  · have h1 : U = ⋃ p ∈ {p | xp p ∈ U}, {xp p} := by
      ext x
      rw [mem_iUnion₂]
      constructor
      · intro hx
        rcases X_cases x with rfl | ⟨q, rfl⟩
        · exact absurd hx h0
        · exact ⟨q, hx, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact hq
    rw [h1]
    exact isOpen_biUnion fun p _ => open_point p

/-! ### What one sees -/

theorem mem_closure_of_infinite {A : Set Nat.Primes} (hA : A.Infinite) : x0 ∈ closure (xp '' A) := by
  refine mem_closure_iff.2 fun U hU h => ?_
  obtain ⟨p, hp, h1⟩ := hA.exists_notMem_finite (almost_all hU h)
  exact ⟨xp p, not_not.1 h1, p, hp, rfl⟩

/-- A sentence that is true for infinitely many primes is true in `ℂ`, since `t_0` is in the closure of
the set of these points and `[φ]` is closed. -/
theorem true_of_infinite {φ : R.Sentence} (h : {p | K p ⊨ φ}.Infinite) : ℂ ⊨ φ := by
  have h1 : IsClosed (Subtype.val ⁻¹' basic φ : Set X) :=
    (isClosed_basic φ).preimage continuous_subtypeVal
  have h2 : xp '' {p | K p ⊨ φ} ⊆ Subtype.val ⁻¹' basic φ := by
    rintro _ ⟨p, hp, rfl⟩
    exact (mem_pointOf (K p) φ).2 hp
  exact (mem_pointOf ℂ φ).1 (closure_minimal h2 h1 (mem_closure_of_infinite h))

/-- A sentence that is true in `ℂ` is true for almost all primes. -/
theorem true_near {φ : R.Sentence} (h : ℂ ⊨ φ) : {p | ¬ K p ⊨ φ}.Finite :=
  (almost_all_sentence ((mem_pointOf ℂ φ).2 h)).subset fun p hp h1 =>
    hp ((mem_pointOf (K p) φ).1 h1)

/-! ### A second look: the prime ideals of `ℤ` -/

/-- The prime ideal `(0)`. -/
def ideal0 : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩

/-- The prime ideal `(p)`. -/
def idealp (p : Nat.Primes) : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(p.val : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast p.2.ne_zero)).2
    (Nat.prime_iff_prime_int.1 p.2)⟩

theorem mem_idealp (p : Nat.Primes) (a : ℤ) : a ∈ (idealp p).asIdeal ↔ (p.val : ℤ) ∣ a :=
  Ideal.mem_span_singleton

theorem idealp_injective : Function.Injective idealp := by
  intro p q h
  have h1 : (q.val : ℤ) ∈ (idealp p).asIdeal := by rw [h, mem_idealp]
  rw [mem_idealp, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq p.2 q.2] at h1
  exact Subtype.ext h1

theorem idealp_ne (p : Nat.Primes) : idealp p ≠ ideal0 := by
  intro h
  have h1 : (p.val : ℤ) ∈ (idealp p).asIdeal := (mem_idealp p _).2 dvd_rfl
  rw [h] at h1
  exact p.2.ne_zero (by exact_mod_cast (show (p.val : ℤ) = 0 from h1))

theorem ideal_cases (P : PrimeSpectrum ℤ) : P = ideal0 ∨ ∃ p, P = idealp p := by
  by_cases h : P.asIdeal = ⊥
  · exact Or.inl (PrimeSpectrum.ext h)
  · right
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal P.asIdeal).principal
    have ha' : P.asIdeal = Ideal.span {a} := ha
    have h0 : a ≠ 0 := by
      rintro rfl
      exact h (by rw [ha', Ideal.span_singleton_eq_bot])
    have hp : Prime a := (Ideal.span_singleton_prime h0).1 (ha' ▸ P.2)
    refine ⟨⟨a.natAbs, Int.prime_iff_natAbs_prime.1 hp⟩, PrimeSpectrum.ext ?_⟩
    exact ha'.trans (Int.span_natAbs a).symm

/-- The points of `X` are numbered like the prime ideals. -/
theorem exists_numbering : ∃ e : X ≃ PrimeSpectrum ℤ, e x0 = ideal0 ∧ ∀ p, e (xp p) = idealp p := by
  classical
  let f : Option Nat.Primes → X := fun o => o.elim x0 xp
  let g : Option Nat.Primes → PrimeSpectrum ℤ := fun o => o.elim ideal0 idealp
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | p) (_ | q) h
      · rfl
      · exact absurd h.symm (xp_ne_x0 q)
      · exact absurd h (xp_ne_x0 p)
      · exact congrArg some (xp_injective h)
    · intro x
      rcases X_cases x with rfl | ⟨p, rfl⟩
      exacts [⟨none, rfl⟩, ⟨some p, rfl⟩]
  have hg : Function.Bijective g := by
    constructor
    · rintro (_ | p) (_ | q) h
      · rfl
      · exact absurd h.symm (idealp_ne q)
      · exact absurd h (idealp_ne p)
      · exact congrArg some (idealp_injective h)
    · intro x
      rcases ideal_cases x with rfl | ⟨p, rfl⟩
      exacts [⟨none, rfl⟩, ⟨some p, rfl⟩]
  let e := (Equiv.ofBijective f hf).symm.trans (Equiv.ofBijective g hg)
  have he : ∀ o, e (f o) = g o := fun o =>
    congrArg g ((Equiv.ofBijective f hf).symm_apply_apply o)
  exact ⟨e, he none, fun p => he (some p)⟩

/-- An open set of prime ideals with a point `P` contains `(0)`, and almost all `(p)`. -/
theorem zariski {W : Set (PrimeSpectrum ℤ)} (hW : IsOpen W) (hne : W.Nonempty) :
    ideal0 ∈ W ∧ {p | idealp p ∉ W}.Finite := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨_, ⟨a, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP hW
  have ha : a ≠ 0 := by
    rintro rfl
    exact h1 P.asIdeal.zero_mem
  refine ⟨h2 (show a ∉ ideal0.asIdeal from ha), ?_⟩
  refine ((finite_le_nat a.natAbs).preimage Subtype.val_injective.injOn).subset fun p hp => ?_
  have h3 := (mem_idealp p a).1 (by_contra fun h => hp (h2 h))
  exact Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natCast_dvd.1 h3)

theorem not_hausdorff : ¬ T2Space (PrimeSpectrum ℤ) := by
  intro h
  obtain ⟨V, W, hV, hW, h1, h2, h3⟩ := t2_separation (idealp_ne ⟨2, Nat.prime_two⟩)
  exact disjoint_left.1 h3 (zariski hV ⟨_, h1⟩).1 (zariski hW ⟨_, h2⟩).1

theorem not_open (p : Nat.Primes) : ¬ IsOpen {idealp p} := fun h =>
  idealp_ne p (zariski h ⟨_, rfl⟩).1.symm

/-- Certifies `logic.compact.eg-characteristics`, for the language of rings.
* All algebraically closed fields of characteristic `p` give one point `t_p`, those of characteristic `0`
  give `t_0`, and these points are different. The set `X` of these points is the set of the points of
  the models of a list of sentences; it is closed and compact.
* Each `{t_p}` is open in `X`. Every open set of `X` that contains `t_0` contains all but finitely many
  `t_p`.
* A sentence that is true in `ℂ` is true in `K p` for all but finitely many `p`; `t_0` is in the closure
  of each infinite set of points `t_p`, and a sentence that is true in `K p` for infinitely many `p` is
  true in `ℂ`.
* There is a bijection `t_0 ↦ (0)`, `t_p ↦ (p)` from `X` to the set of prime ideals of `ℤ`. There `(0)`
  lies in every nonempty open set, and the space is not a Hausdorff space. The bijection is continuous,
  so `X` has all these open sets, and more: `{t_p}` is open and `{(p)}` is not. -/
theorem characteristics :
    ((∀ (p : Nat.Primes) (F : Type w) [Field F] [IsAlgClosed F] [CompatibleRing F] [CharP F p.val],
        pointOf R F = pt p) ∧
      (∀ (F : Type w) [Field F] [IsAlgClosed F] [CompatibleRing F] [CharP F 0], pointOf R F = zero) ∧
      Function.Injective pt ∧ (∀ p, pt p ≠ zero) ∧
      (∃ T : R.Theory, X = {t | T ⊆ t.1}) ∧ IsClosed X ∧ IsCompact X) ∧
    ((∀ p, IsOpen {xp p}) ∧ ∀ U : Set X, IsOpen U → x0 ∈ U → {p | xp p ∉ U}.Finite) ∧
    ((∀ φ : R.Sentence, ℂ ⊨ φ → {p | ¬ K p ⊨ φ}.Finite) ∧
      (∀ A : Set Nat.Primes, A.Infinite → x0 ∈ closure (xp '' A)) ∧
      ∀ φ : R.Sentence, {p | K p ⊨ φ}.Infinite → ℂ ⊨ φ) ∧
    (∃ e : X ≃ PrimeSpectrum ℤ, (e x0 = ideal0 ∧ ∀ p, e (xp p) = idealp p) ∧ Continuous e) ∧
    (∀ W : Set (PrimeSpectrum ℤ), IsOpen W → W.Nonempty → ideal0 ∈ W) ∧
    ¬ T2Space (PrimeSpectrum ℤ) ∧ ∀ p, ¬ IsOpen {idealp p} := by
  refine ⟨⟨fun p F _ _ _ _ => point_prime p F, fun F _ _ _ _ => point_zero F, pt_injective,
      pt_ne_zero, ⟨_, X_eq⟩, X_closed, X_compact⟩, ⟨open_point, fun U => almost_all⟩,
    ⟨fun φ => true_near, fun A => mem_closure_of_infinite, fun φ => true_of_infinite⟩, ?_,
    fun W h1 h2 => (zariski h1 h2).1, not_hausdorff, not_open⟩
  obtain ⟨e, h0, hp⟩ := exists_numbering
  refine ⟨e, ⟨h0, hp⟩, ⟨fun W hW => (open_iff _).2 fun h => ?_⟩⟩
  have := (zariski hW ⟨_, h⟩).2
  simpa only [mem_preimage, hp] using this

end Arche.Lessons.Next.N8Compact.Characteristics
