import Arche.Lessons.Next.N8Compact.InfinitelyMany
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Bundled
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Associated

/-!
# Which primes divide it?

Certificate for `x.logic.compact.which-primes.solution`.
-/

namespace Arche.Lessons.Next.N8Compact.WhichPrimes

open FirstOrder FirstOrder.Language InfinitelyMany Cardinal

universe u

attribute [local instance low] zeroOf oneOf addOf mulOf ltOf

/-! ### Dividing, and isomorphisms -/

/-- The natural number `p` divides `c` in `M`. -/
def Divides {M : Type u} [arith.Structure M] (p : ℕ) (c : M) : Prop := ∃ d : M, val M p * d = c

/-- The formula "`p` divides `x`". -/
def fDiv (p : ℕ) : arith.Formula (Fin 1) :=
  BoundedFormula.ex (n := 0) (Term.bdEqual (tMul (num p) (Term.var (Sum.inr 0))) (fv 0))

theorem realize_div {M : Type u} [arith.Structure M] (p : ℕ) (x : Fin 1 → M) :
    (fDiv p).Realize x ↔ Divides p (x 0) := by
  simp [fDiv, Formula.Realize, Divides, Fin.snoc]

theorem divides_nat (p c : ℕ) : Divides p c ↔ p ∣ c := by
  simp only [Divides, val_nat, nat_mul]
  exact ⟨fun ⟨d, hd⟩ => ⟨d, hd.symm⟩, fun ⟨d, hd⟩ => ⟨d, hd.symm⟩⟩

section Iso

variable {M N : Type} [arith.Structure M] [arith.Structure N] (f : M ≃[arith] N)

/-- An isomorphism takes the value of `1 + ⋯ + 1` to the value of `1 + ⋯ + 1`. -/
theorem iso_val (n : ℕ) : f (val M n) = val N n := by
  have := HomClass.realize_term f (t := (num n : arith.Term Empty)) (v := Empty.elim)
  rw [realize_num, realize_num] at this
  exact this.symm

theorem iso_mul (x y : M) : f (x * y) = f x * f y := by
  refine (Language.Equiv.map_fun f (n := 2) Fn.mul ![x, y]).trans ?_
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

theorem iso_divides (p : ℕ) (c : M) : Divides p (f c) ↔ Divides p c := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨f.symm d, f.injective ?_⟩
    rw [iso_mul, iso_val, Language.Equiv.apply_symm_apply, hd]
  · rintro ⟨d, rfl⟩
    exact ⟨f d, by rw [iso_mul, iso_val]⟩

end Iso

/-! ### Part (a) -/

/-- The language is countable. -/
instance (n : ℕ) : Countable (arith.Functions n) := by
  let g : Fn n → ℕ := fun f => match f with | .zero => 0 | .one => 1 | .add => 2 | .mul => 3
  have hg : Function.Injective g := by
    intro x y hxy
    cases x <;> cases y <;> first | rfl | simp [g] at hxy
  exact hg.countable

instance (n : ℕ) : Countable (arith.Relations n) := by
  have : Subsingleton (Rl n) := ⟨fun x y => by cases x; cases y; rfl⟩
  exact inferInstanceAs (Countable (Rl n))

/-- Compactness for countable languages, `logic.compact.countable` (a): if every finite part of `T` has
a model, then `T` has a finite or countable one. -/
theorem compact {L : FirstOrder.Language.{0, 0}} (hL : L.card ≤ ℵ₀) (T : L.Theory)
    (h : T.IsFinitelySatisfiable) : ∃ (M : Type) (_ : L.Structure M), Countable M ∧ M ⊨ T := by
  obtain ⟨P⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.2 h
  rcases finite_or_infinite P with hP | hP
  · exact ⟨P, inferInstance, inferInstance, P.is_model⟩
  · obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq L (∅ : Set P) (ℵ₀ : Cardinal.{0})
      le_rfl (by simp) (by simpa) (by simp)
    refine ⟨S, inferInstance, ?_, (S.theory_model_iff T).2 P.is_model⟩
    exact Cardinal.mk_le_aleph0_iff.1 (by simpa using hS.le)

/-- A structure in which the same sentences are true as in `ℕ` is not finite, because `x < x + 1` is
true in it for all `x` and `<` is an order. -/
theorem infinite {M : Type u} [arith.Structure M] (h : M ≅[arith] ℕ) : Infinite M := by
  by_contra hfin
  have := not_infinite_iff_finite.1 hfin
  have : Std.Irrefl fun x y : M => y < x := ⟨lt_irrefl' h⟩
  have : IsTrans M fun x y => y < x := ⟨fun _ _ _ k l => lt_trans' h l k⟩
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl fun x y : M => y < x).has_min
    Set.univ ⟨0, trivial⟩
  refine hm (m + 1) trivial ?_
  simpa [Formula.Realize] using carry h (k := 1) (fLt (fv 0) (tAdd (fv 0) tOne))
    (by simp [Formula.Realize]) ![m]

/-- The language with a new constant `c`. -/
abbrev Lc := arith[[Fin 1]]

open scoped Classical in
/-- The sentence "`p` divides `c`" for `p ∈ A`, and "`p` does not divide `c`" for the other `p`. -/
noncomputable def claim (A : Set ℕ) (p : ℕ) : Lc.Sentence :=
  Formula.equivSentence (if p ∈ A then fDiv p else (fDiv p).not)

theorem realize_claim (A : Set ℕ) (p : ℕ) (M : Type) [arith.Structure M] [Lc.Structure M]
    [(arith.lhomWithConstants (Fin 1)).IsExpansionOn M] :
    M ⊨ claim A p ↔ (Divides p ((arith.con (0 : Fin 1) : Lc.Constants) : M) ↔ p ∈ A) := by
  unfold claim
  refine (Formula.realize_equivSentence M _).trans ?_
  by_cases hp : p ∈ A
  · simp only [hp, ite_true, iff_true]; exact realize_div p _
  · simp only [hp, ite_false, iff_false]
    exact not_congr (realize_div p _)

/-- **Step 1.** Part (a). -/
theorem exists_model (A : Set ℕ) :
    ∃ (M : Type) (_ : arith.Structure M), Countable M ∧ (M ≅[arith] ℕ) ∧
      ∃ c : M, ∀ p : ℕ, p.Prime → (Divides p c ↔ p ∈ A) := by
  classical
  let T₀ : Lc.Theory := (arith.lhomWithConstants (Fin 1)).onTheory (arith.completeTheory ℕ)
  let T : Lc.Theory := T₀ ∪ claim A '' {p | p.Prime}
  have hfin : T.IsFinitelySatisfiable := by
    intro s hs
    -- `s` mentions only the primes in the finite set `P`
    have hex : ∀ φ : Lc.Sentence, ∃ p : ℕ, φ ∈ s → φ ∉ T₀ → p.Prime ∧ claim A p = φ := by
      intro φ
      by_cases hφ : φ ∈ s ∧ φ ∉ T₀
      · rcases hs hφ.1 with k | ⟨p, hp, k⟩
        · exact (hφ.2 k).elim
        · exact ⟨p, fun _ _ => ⟨hp, k⟩⟩
      · exact ⟨0, fun k l => (hφ ⟨k, l⟩).elim⟩
    choose g hg using hex
    let P : Finset ℕ := (s.filter (· ∉ T₀)).image g
    have hP : ∀ p ∈ P, p.Prime := by
      intro p hp
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨k, l⟩ := Finset.mem_filter.1 hφ
      exact (hg φ k l).1
    -- the value of `c` is the product of those of them that lie in `A`
    let c : ℕ := ∏ p ∈ P.filter (· ∈ A), p
    have hc : ∀ p ∈ P, p ∣ c ↔ p ∈ A := by
      intro p hp
      constructor
      · intro k
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (hP p hp).prime _).1 k
        obtain ⟨hq, hqA⟩ := Finset.mem_filter.1 hq
        rwa [(Nat.prime_dvd_prime_iff_eq (hP p hp) (hP q hq)).1 hpq]
      · exact fun k => Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hp, k⟩)
    let : (constantsOn (Fin 1)).Structure ℕ := constantsOn.structure fun _ => c
    have h0 : ℕ ⊨ T₀ := (LHom.onTheory_model _ _).2 inferInstance
    have : ℕ ⊨ (s : Lc.Theory) := by
      refine ⟨fun φ hφ => ?_⟩
      by_cases hT : φ ∈ T₀
      · exact Theory.realize_sentence_of_mem T₀ hT
      · obtain ⟨hp, e⟩ := hg φ hφ hT
        have hmem : g φ ∈ P := Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨hφ, hT⟩)
        rw [← e]
        exact (realize_claim A (g φ) ℕ).2 ((divides_nat _ _).trans (hc _ hmem))
    exact ⟨Theory.ModelType.of _ ℕ⟩
  have hcard : Lc.card ≤ ℵ₀ := by
    have h1 : arith.card ≤ ℵ₀ := by
      unfold FirstOrder.Language.card Symbols
      exact mk_le_aleph0
    rw [card_withConstants, lift_id, lift_id]
    exact (add_le_add h1 (mk_le_aleph0 (α := Fin 1))).trans (by simp)
  obtain ⟨M, S, hM, hT⟩ := compact hcard T hfin
  let : arith.Structure M := (arith.lhomWithConstants (Fin 1)).reduct M
  have h0 : M ⊨ T₀ := hT.mono Set.subset_union_left
  have h1 : M ⊨ arith.completeTheory ℕ := (LHom.onTheory_model _ _).1 h0
  refine ⟨M, inferInstance, hM,
    elementarilyEquivalent_iff.2 (realize_iff_of_model_completeTheory ℕ M),
    ((arith.con (0 : Fin 1) : Lc.Constants) : M), fun p hp => (realize_claim A p M).1 ?_⟩
  exact Theory.realize_sentence_of_mem T (.inr ⟨p, hp, rfl⟩)

/-! ### Part (b) -/

/-- The countable structures in which the same sentences are true as in `ℕ`. -/
def Str : Type 1 :=
  {M : CategoryTheory.Bundled.{0} arith.Structure // Countable M ∧ (M ≅[arith] ℕ)}

/-- Being isomorphic. -/
instance iso : Setoid Str := Setoid.comap Subtype.val (equivSetoid (L := arith))

/-- One structure from each class of isomorphic ones: `K` is the set of the classes, and `rep`
chooses a member. -/
abbrev K : Type 1 := Quotient iso

noncomputable def rep (k : K) : CategoryTheory.Bundled.{0} arith.Structure := k.out.1

theorem rep_spec (k : K) : Countable (rep k) ∧ (rep k ≅[arith] ℕ) := k.out.2

/-- The set of the prime numbers that divide `c`. -/
def primesOf {M : Type} [arith.Structure M] (c : M) : Set Nat.Primes := {p | Divides p.1 c}

theorem mk_sets : #(Set Nat.Primes) = 𝔠 := by
  rw [mk_set, mk_eq_aleph0, two_power_aleph0]

/-- Each set of primes is given by some pair `(M, c)` with `M ∈ K`. -/
theorem exists_pair (A : Set Nat.Primes) : ∃ (k : K) (c : rep k), primesOf c = A := by
  obtain ⟨M, S, hM, he, c, hc⟩ := exists_model (Subtype.val '' A)
  let m : Str := ⟨⟨M, S⟩, hM, he⟩
  obtain ⟨f⟩ : Nonempty (M ≃[arith] rep ⟦m⟧) := Setoid.symm (Quotient.mk_out m)
  refine ⟨⟦m⟧, f c, Set.ext fun p => ?_⟩
  refine (iso_divides f p.1 c).trans ((hc p.1 p.2).trans ?_)
  exact Subtype.val_injective.mem_set_image

/-- **Step 2.** There are at least as many as real numbers. -/
theorem continuum_le : 𝔠 ≤ #K := by
  -- there are at most `|K × ℕ|` pairs
  have hlist (k : K) : ∃ f : ℕ → rep k, Function.Surjective f := by
    have := (rep_spec k).1
    have := infinite (rep_spec k).2
    exact exists_surjective_nat _
  choose f hf using hlist
  have hsurj : Function.Surjective fun x : K × ℕ => primesOf (f x.1 x.2) := by
    intro A
    obtain ⟨k, c, hc⟩ := exists_pair A
    obtain ⟨n, rfl⟩ := hf k c
    exact ⟨(k, n), hc⟩
  have h1 : 𝔠 ≤ #K * ℵ₀ := by
    simpa [mk_sets] using lift_mk_le_lift_mk_of_surjective hsurj
  -- so `K` is infinite, and `|K × ℕ| = |K|`
  have h2 : ℵ₀ ≤ #K := by
    by_contra! k
    exact absurd (h1.trans (mul_le_mul_left k.le _)) (by simp [aleph0_lt_continuum])
  rwa [mul_aleph0_eq h2] at h1

/-- A set of elements that is a copy of `ℕ`, without the usual structure. -/
def Copy : Type := ℕ

/-- Two maps `ℕ × ℕ → ℕ`, a subset of `ℕ × ℕ` and two elements. -/
abbrev Data : Type := (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ) × Set (ℕ × ℕ) × ℕ × ℕ

theorem mk_data : #Data = 𝔠 := by
  simp [Data, mk_set]

/-- A structure on `ℕ` is given by such data. -/
def data (S : arith.Structure Copy) : Data :=
  (fun x => S.funMap Fn.add ![x.1, x.2], fun x => S.funMap Fn.mul ![x.1, x.2],
    {x | S.RelMap Rl.lt ![x.1, x.2]}, S.funMap Fn.zero ![], S.funMap Fn.one ![])

theorem data_injective : Function.Injective data := by
  intro S S' h
  obtain ⟨ha, h⟩ := Prod.ext_iff.1 h
  obtain ⟨hm, h⟩ := Prod.ext_iff.1 h
  obtain ⟨hl, h⟩ := Prod.ext_iff.1 h
  obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h
  have two (x : Fin 2 → Copy) : x = ![x 0, x 1] := funext fun i => by fin_cases i <;> rfl
  refine Structure.ext ?_ ?_
  · funext n f x
    cases f with
    | zero => rw [Subsingleton.elim x ![] ]; exact h0
    | one => rw [Subsingleton.elim x ![] ]; exact h1
    | add => rw [two x]; exact congrFun ha (x 0, x 1)
    | mul => rw [two x]; exact congrFun hm (x 0, x 1)
  · funext n r x
    cases r with
    | lt => rw [two x]; exact propext (Set.ext_iff.1 hl (x 0, x 1))

/-- **Step 3.** There are not more. -/
theorem le_continuum : #K ≤ 𝔠 := by
  -- each of the structures is isomorphic to one whose set of elements is `ℕ`
  have hcopy (k : K) : ∃ S : arith.Structure Copy, Nonempty (@Language.Equiv arith (rep k) Copy _ S) := by
    have := (rep_spec k).1
    have := infinite (rep_spec k).2
    obtain ⟨e⟩ : Nonempty (rep k ≃ Copy) := nonempty_equiv_of_countable (β := ℕ)
    exact ⟨e.inducedStructure, ⟨e.inducedStructureEquiv⟩⟩
  choose S hS using hcopy
  have hinj : Function.Injective fun k => data (S k) := by
    intro k k' e
    have e' : S k = S k' := data_injective e
    obtain ⟨f⟩ := hS k
    obtain ⟨f'⟩ := hS k'
    rw [← e'] at f'
    let := S k
    have : k.out ≈ k'.out := ⟨f'.symm.comp f⟩
    exact Quotient.out_equiv_out.1 this
  simpa [mk_data] using lift_mk_le_lift_mk_of_injective hinj

/-- Certifies `x.logic.compact.which-primes.solution`. (a) For each set `A` of prime numbers there are a
countable structure `M`, in which the same sentences are true as in `ℕ`, and an element `c` that is
divisible in `M` by the primes in `A` and by no other prime number. (b) The classes of isomorphic
countable structures of this kind are as many as the real numbers. -/
theorem which_primes :
    (∀ A : Set ℕ, (∀ p ∈ A, p.Prime) →
      ∃ (M : Type) (_ : arith.Structure M), Countable M ∧ Infinite M ∧ (M ≅[arith] ℕ) ∧
        ∃ c : M, ∀ p : ℕ, p.Prime → (Divides p c ↔ p ∈ A)) ∧
    #(Quotient iso) = 𝔠 := by
  refine ⟨fun A _ => ?_, le_antisymm le_continuum continuum_le⟩
  obtain ⟨M, S, h1, h2, h3⟩ := exists_model A
  exact ⟨M, S, h1, infinite h2, h2, h3⟩

end Arche.Lessons.Next.N8Compact.WhichPrimes
