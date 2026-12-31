import Arche.Lessons.First.W6Modules.AllFree
import Arche.Lessons.Linear.ExtremalBases
import Arche.Lessons.ModulesPid.FalseDomain
import Arche.Lessons.ModulesPid.SubmoduleFree

/-! Three habits from vector spaces that fail for free modules: completing an independent set,
thinning out a generating set, and finding a basis in a submodule. A set `S` in a module is a
basis if `LinearIndepOn R id S` and `span R S = ⊤`. -/

set_option autoImplicit false

namespace Arche.Lessons.First.W6Modules.FreeFailures

open Module Submodule

universe u w

/-! ### An independent set that lies in no larger one -/

/-- `{2}` is independent, since `c · 2 = 0` only for `c = 0`. -/
theorem twoIndependent : LinearIndepOn ℤ id ({2} : Set ℤ) := by
  rw [linearIndepOn_iff]
  intro c inside zero
  obtain ⟨r, rfl⟩ : ∃ r, c = Finsupp.single 2 r :=
    ⟨c 2, Finsupp.support_subset_singleton.mp fun x hx => Finset.mem_singleton.mpr (inside hx)⟩
  rw [Finsupp.linearCombination_single] at zero
  have product : r * 2 = 0 := zero
  have : r = 0 := by omega
  rw [this, Finsupp.single_zero]

/-- The relation `x · 2 - 2 · x = 0` between 2 and any other member. -/
theorem twoDependent {T : Set ℤ} (h2 : (2 : ℤ) ∈ T) {x : ℤ} (hx : x ∈ T) (ne : x ≠ 2) :
    ¬ LinearIndepOn ℤ id T := by
  intro indep
  let c : ℤ →₀ ℤ := Finsupp.single 2 x - Finsupp.single x 2
  have inside : c ∈ Finsupp.supported ℤ ℤ T :=
    sub_mem (Finsupp.single_mem_supported ℤ x h2) (Finsupp.single_mem_supported ℤ 2 hx)
  have zero : Finsupp.linearCombination ℤ id c = 0 := by
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    change x * 2 - 2 * x = 0
    ring
  -- The coefficient of x is -2.
  have coefficient : c x = -2 := by
    simp [c, ne.symm]
  rw [linearIndepOn_iff.mp indep c inside zero] at coefficient
  norm_num at coefficient

/-- `{n}` generates the multiples of `n` only. -/
theorem multiples (n x : ℤ) : x ∈ span ℤ ({n} : Set ℤ) ↔ n ∣ x := by
  rw [mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm.trans (mul_comm r n)⟩,
    fun ⟨r, hr⟩ => ⟨r, (mul_comm r n).trans hr.symm⟩⟩

/-- What the argument from vector spaces shows over every ring: if `S` is independent and becomes
dependent when `x` is added, then `c x` is a combination of `S` for some `c ≠ 0`. -/
theorem multipleInside {R : Type u} {M : Type w} [Ring R] [AddCommGroup M] [Module R M]
    {S : Set M} {x : M} (indep : LinearIndepOn R id S)
    (dep : ¬ LinearIndepOn R id (insert x S)) : ∃ c : R, c ≠ 0 ∧ c • x ∈ span R S := by
  classical
  rw [linearIndepOn_iff] at dep
  push Not at dep
  obtain ⟨l, inside, zero, nontrivial⟩ := dep
  -- Separate the term of x.
  have rest : l.erase x ∈ Finsupp.supported R R S := by
    intro y hy
    have hy' : y ∈ l.support.erase x := by simpa [and_comm] using hy
    exact (inside (Finset.mem_of_mem_erase hy')).resolve_left (Finset.ne_of_mem_erase hy')
  have split : l x • x + Finsupp.linearCombination R id (l.erase x) = 0 := by
    have h := zero
    rw [← Finsupp.single_add_erase x l, map_add, Finsupp.linearCombination_single] at h
    exact h
  refine ⟨l x, fun none => nontrivial ?_, ?_⟩
  · -- If the coefficient of x were 0, this would be a relation in S.
    rw [none, zero_smul, zero_add] at split
    have := linearIndepOn_iff.mp indep _ rest split
    rw [← Finsupp.single_add_erase x l, none, this, Finsupp.single_zero, add_zero]
  · rw [eq_neg_of_add_eq_zero_left split]
    refine neg_mem ?_
    have := (Finsupp.mem_span_image_iff_linearCombination R (v := (id : M → M)) (s := S)
      (x := Finsupp.linearCombination R id (l.erase x))).mpr ⟨_, rest, rfl⟩
    rwa [Set.image_id] at this

/-- `mod.first.false-independent.witness`. The first clause refutes the claim, the next four are
the facts about `{2}` in `ℤ`. Then come what the argument shows over every commutative ring
(`multipleInside` proves it for every ring), the step that fails (2 has no inverse in `ℤ`), and the claim over a field. -/
theorem falseIndependent :
    (¬ ∀ (R F : Type) [CommRing R] [Nontrivial R] [AddCommGroup F] [Module R F]
        [Module.Free R F] (S : Set F), LinearIndepOn R id S →
        (∀ T : Set F, S ⊂ T → ¬ LinearIndepOn R id T) → span R S = ⊤) ∧
    (LinearIndepOn ℤ id ({1} : Set ℤ) ∧ span ℤ ({1} : Set ℤ) = ⊤) ∧
    LinearIndepOn ℤ id ({2} : Set ℤ) ∧
    (∀ T : Set ℤ, {2} ⊂ T → ¬ LinearIndepOn ℤ id T) ∧
    (∀ x : ℤ, x ∈ span ℤ ({2} : Set ℤ) ↔ Even x) ∧
    (∀ (R : Type u) (M : Type w) [CommRing R] [AddCommGroup M] [Module R M] (S : Set M) (x : M),
      LinearIndepOn R id S → ¬ LinearIndepOn R id (insert x S) →
        ∃ c : R, c ≠ 0 ∧ c • x ∈ span R S) ∧
    ¬ IsUnit (2 : ℤ) ∧
    (∀ (K : Type u) (V : Type w) [Field K] [AddCommGroup V] [Module K V] (S : Set V),
      LinearIndepOn K id S → (∀ T : Set V, S ⊂ T → ¬ LinearIndepOn K id T) →
        span K S = ⊤) := by
  have largest (T : Set ℤ) (h : {2} ⊂ T) : ¬ LinearIndepOn ℤ id T := by
    obtain ⟨x, hx, ne⟩ := Set.exists_of_ssubset h
    exact twoDependent (h.subset rfl) hx ne
  have even (x : ℤ) : x ∈ span ℤ ({2} : Set ℤ) ↔ Even x :=
    (multiples 2 x).trans even_iff_two_dvd.symm
  refine ⟨fun claim => ?_, ⟨?_, ?_⟩, twoIndependent, largest, even,
    fun R M _ _ _ S x => multipleInside, by decide, fun K V _ _ _ S indep greatest =>
      (((Arche.Lessons.Linear.ExtremalBases.maximal K V).1 S).mpr ⟨indep, greatest⟩).2⟩
  · have all := claim ℤ ℤ {2} twoIndependent largest
    have one : Even (1 : ℤ) := (even 1).mp (all ▸ mem_top)
    exact absurd one (by decide)
  · rw [linearIndepOn_iff]
    intro c inside zero
    obtain ⟨r, rfl⟩ : ∃ r, c = Finsupp.single 1 r :=
      ⟨c 1, Finsupp.support_subset_singleton.mp fun x hx => Finset.mem_singleton.mpr (inside hx)⟩
    rw [Finsupp.linearCombination_single] at zero
    have product : r * 1 = 0 := zero
    rw [mul_one] at product
    rw [product, Finsupp.single_zero]
  · exact eq_top_iff'.mpr fun x => (multiples 1 x).mpr (one_dvd x)

/-! ### Generators none of which can be left out -/

/-- `mod.first.false-generating.witness`. The first clause refutes the claim; then `{2, 3}`
generates `ℤ`, its other subsets generate `0`, `2ℤ` and `3ℤ`, which are not `ℤ`, and it is
dependent. Then the coefficients 3 and -2 have no inverse, while in a vector space every relation
with `c_j ≠ 0` makes `x_j` superfluous. The last clause is the claim over a field. -/
theorem falseGenerating :
    (¬ ∀ (R F : Type) [CommRing R] [Nontrivial R] [AddCommGroup F] [Module R F]
        [Module.Free R F] (A : Set F), span R A = ⊤ →
        ∃ B ⊆ A, LinearIndepOn R id B ∧ span R B = ⊤) ∧
    span ℤ ({2, 3} : Set ℤ) = ⊤ ∧
    (∀ B : Set ℤ, B ⊆ {2, 3} → B = ∅ ∨ B = {2} ∨ B = {3} ∨ B = {2, 3}) ∧
    (span ℤ (∅ : Set ℤ) = ⊥ ∧ (∀ x : ℤ, x ∈ span ℤ ({2} : Set ℤ) ↔ 2 ∣ x) ∧
      ∀ x : ℤ, x ∈ span ℤ ({3} : Set ℤ) ↔ 3 ∣ x) ∧
    (span ℤ (∅ : Set ℤ) ≠ ⊤ ∧ span ℤ ({2} : Set ℤ) ≠ ⊤ ∧ span ℤ ({3} : Set ℤ) ≠ ⊤) ∧
    ¬ LinearIndepOn ℤ id ({2, 3} : Set ℤ) ∧
    (¬ IsUnit (3 : ℤ) ∧ ¬ IsUnit (-2 : ℤ)) ∧
    (∀ (K : Type u) (V : Type w) [Field K] [AddCommGroup V] [Module K V] (ι : Type)
      (s : Finset ι) (x : ι → V) (c : ι → K), ∑ i ∈ s, c i • x i = 0 → ∀ j ∈ s, c j ≠ 0 →
        x j ∈ span K (x '' {i | i ∈ s ∧ i ≠ j})) ∧
    (∀ (K : Type u) (V : Type w) [Field K] [AddCommGroup V] [Module K V] (A : Set V),
      span K A = ⊤ → ∃ B ⊆ A, LinearIndepOn K id B ∧ span K B = ⊤) := by
  have generates : span ℤ ({2, 3} : Set ℤ) = ⊤ := by
    refine eq_top_iff'.mpr fun x => mem_span_pair.mpr ⟨-x, x, ?_⟩
    -- 1 = 3 - 2
    change -x * 2 + x * 3 = x
    ring
  have subsets (B : Set ℤ) (h : B ⊆ {2, 3}) : B = ∅ ∨ B = {2} ∨ B = {3} ∨ B = {2, 3} :=
    Set.subset_pair_iff_eq.mp h
  have proper0 : span ℤ (∅ : Set ℤ) ≠ ⊤ := by
    rw [span_empty]
    exact bot_ne_top
  have proper2 : span ℤ ({2} : Set ℤ) ≠ ⊤ := fun h =>
    absurd ((multiples 2 1).mp (h ▸ mem_top)) (by decide)
  have proper3 : span ℤ ({3} : Set ℤ) ≠ ⊤ := fun h =>
    absurd ((multiples 3 1).mp (h ▸ mem_top)) (by decide)
  -- The relation 3 · 2 - 2 · 3 = 0.
  have dependent : ¬ LinearIndepOn ℤ id ({2, 3} : Set ℤ) :=
    twoDependent (x := 3) (by simp) (by simp) (by decide)
  refine ⟨fun claim => ?_, generates, subsets, ⟨span_empty, multiples 2, multiples 3⟩,
    ⟨proper0, proper2, proper3⟩, dependent, ⟨by decide, by decide⟩, ?_, ?_⟩
  · obtain ⟨B, hB, indep, spans⟩ := claim ℤ ℤ {2, 3} generates
    rcases subsets B hB with rfl | rfl | rfl | rfl
    · exact proper0 spans
    · exact proper2 spans
    · exact proper3 spans
    · exact dependent indep
  · classical
    intro K V _ _ _ ι s x c relation j hj ne
    rw [← Finset.add_sum_erase s _ hj] at relation
    -- Divide by the coefficient of x_j.
    have solve : x j = (c j)⁻¹ • -∑ i ∈ s.erase j, c i • x i := by
      rw [← eq_neg_of_add_eq_zero_left relation, smul_smul, inv_mul_cancel₀ ne, one_smul]
    rw [solve]
    refine smul_mem _ _ (neg_mem (sum_mem fun i hi => smul_mem _ _ (subset_span ?_)))
    exact ⟨i, ⟨Finset.mem_of_mem_erase hi, Finset.ne_of_mem_erase hi⟩, rfl⟩
  · intro K V _ _ _ A spans
    obtain ⟨B, _, hB, indep, all⟩ := Arche.Coordinates.between (K := K) ∅ A
      (linearIndepOn_empty K id) (Set.empty_subset A) spans
    exact ⟨B, hB, indep, all⟩

/-! ### A submodule without a basis -/

/-- The multiples of a basis element are all different, so a free module that is not zero has at
least as many elements as the ring. -/
theorem multiplesDiffer {R : Type u} (F : Type w) [Ring R] [AddCommGroup F] [Module R F]
    [Module.Free R F] [Nontrivial F] : ∃ b : F, Function.Injective fun r : R => r • b := by
  obtain ⟨⟨ι, b⟩⟩ := Module.Free.exists_basis (R := R) (M := F)
  obtain ⟨i⟩ := AllFree.basisNonempty b
  refine ⟨b i, fun r s h => sub_eq_zero.mp (AllFree.basisElement b i ?_)⟩
  rw [sub_smul]
  exact sub_eq_zero.mpr h

/-- The submodule of the even classes in `ℤ/4`. -/
def evenClasses : Submodule (ZMod 4) (ZMod 4) where
  carrier := {0, 2}
  zero_mem' := by simp
  add_mem' := by
    have : ∀ a b : ZMod 4, (a = 0 ∨ a = 2) → (b = 0 ∨ b = 2) → (a + b = 0 ∨ a + b = 2) := by
      decide
    exact fun {a b} ha hb => this a b ha hb
  smul_mem' := by
    have : ∀ r a : ZMod 4, (a = 0 ∨ a = 2) → (r * a = 0 ∨ r * a = 2) := by decide
    exact fun r a ha => this r a ha

theorem memEven (x : ZMod 4) : x ∈ evenClasses ↔ x = 0 ∨ x = 2 := Iff.rfl

/-- `N = {0, 2}` is not free. -/
theorem evenNotFree : ¬ Module.Free (ZMod 4) evenClasses := by
  intro free
  let two : evenClasses := ⟨2, Or.inr rfl⟩
  have : Nontrivial evenClasses := ⟨two, 0, fun h => absurd (congrArg Subtype.val h) (by decide)⟩
  obtain ⟨b, different⟩ := multiplesDiffer (R := ZMod 4) evenClasses
  -- 0b, 1b, 2b are three different elements among the two elements 0 and 2.
  have value (r : ZMod 4) : (r • b).val = 0 ∨ (r • b).val = 2 := (r • b).property
  have separate {r s : ZMod 4} (ne : r ≠ s) : (r • b).val ≠ (s • b).val :=
    fun h => ne (different (Subtype.ext h))
  have h01 := separate (r := 0) (s := 1) (by decide)
  have h02 := separate (r := 0) (s := 2) (by decide)
  have h12 := separate (r := 1) (s := 2) (by decide)
  rcases value 0 with h0 | h0 <;> rcases value 1 with h1 | h1 <;> rcases value 2 with h2 | h2 <;>
    simp_all

/-- `mod.first.false-submodule.witness`. The first clause refutes the claim; then the facts about
`N = {0, 2}` in `ℤ/4`, the statement of the gist, the claim for submodules of `R^n` over a
principal ideal domain, and the ideal of the polynomials in two variables without constant
term. -/
theorem falseSubmodule :
    (¬ ∀ (R F : Type) [CommRing R] [Nontrivial R] [AddCommGroup F] [Module R F]
        [Module.Free R F] (N : Submodule R F), Module.Free R N) ∧
    (LinearIndepOn (ZMod 4) id ({1} : Set (ZMod 4)) ∧ span (ZMod 4) ({1} : Set (ZMod 4)) = ⊤) ∧
    ((∀ x, x ∈ evenClasses ↔ x = 0 ∨ x = 2) ∧ ¬ Module.Free (ZMod 4) evenClasses) ∧
    (span (ZMod 4) {2} = evenClasses ∧ (2 : ZMod 4) • (2 : ZMod 4) = 0 ∧ (2 : ZMod 4) ≠ 0) ∧
    (∀ (R : Type u) (F : Type w) [CommRing R] [AddCommGroup F] [Module R F] [Module.Free R F],
      Nat.card R = 4 → Nat.card F = 1 ∨ Infinite F ∨ 4 ≤ Nat.card F) ∧
    (∀ (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (n : ℕ)
      (N : Submodule R (Fin n → R)), Module.Free R N) ∧
    (∀ (K : Type u) [Field K], IsDomain (MvPolynomial Bool K) ∧
      ∃ I : Ideal (MvPolynomial Bool K),
        (∀ p, p ∈ I ↔ MvPolynomial.constantCoeff p = 0) ∧
        ¬ Module.Free (MvPolynomial Bool K) I) := by
  have : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  refine ⟨fun claim => evenNotFree (claim (ZMod 4) (ZMod 4) evenClasses), ⟨?_, ?_⟩,
    ⟨memEven, evenNotFree⟩, ⟨?_, by decide, by decide⟩, ?_, ?_, ?_⟩
  · rw [linearIndepOn_iff]
    intro c inside zero
    obtain ⟨r, rfl⟩ : ∃ r, c = Finsupp.single 1 r :=
      ⟨c 1, Finsupp.support_subset_singleton.mp fun x hx => Finset.mem_singleton.mpr (inside hx)⟩
    rw [Finsupp.linearCombination_single] at zero
    have product : r * 1 = 0 := zero
    rw [mul_one] at product
    rw [product, Finsupp.single_zero]
  · exact eq_top_iff'.mpr fun x => mem_span_singleton.mpr ⟨x, mul_one x⟩
  · refine le_antisymm (span_le.mpr ?_) ?_
    · rintro x rfl
      exact Or.inr rfl
    · rintro x (rfl | rfl)
      · exact zero_mem _
      · exact subset_span rfl
  · intro R F _ _ _ _ four
    rcases subsingleton_or_nontrivial F with h | h
    · exact Or.inl (Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨0⟩⟩)
    · rcases finite_or_infinite F with fin | inf
      · obtain ⟨b, different⟩ := multiplesDiffer (R := R) F
        exact Or.inr (Or.inr (four ▸ Nat.card_le_card_of_injective _ different))
      · exact Or.inr (Or.inl inf)
  · intro R _ _ _ n N
    obtain ⟨k, _, ⟨b⟩⟩ := Arche.Lessons.ModulesPid.SubmoduleFree.submoduleBasis N
    exact Module.Free.of_basis b
  · intro K _
    exact ⟨inferInstance, Arche.Lessons.ModulesPid.FalseDomain.I K,
      Arche.Lessons.ModulesPid.FalseDomain.noConstant K,
      (Arche.Lessons.ModulesPid.FalseDomain.witness K).2.2⟩

end Arche.Lessons.First.W6Modules.FreeFailures
