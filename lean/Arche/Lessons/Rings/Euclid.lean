import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Rings.Euclid

universe u

/-- ring.euclid.norm, domain of the function. Zero has no value. -/
abbrev Nonzero (R : Type u) [Zero R] := {a : R // a ≠ 0}

variable {R : Type u} [CommRing R]

/-- ring.euclid.norm, inequality under multiplication by a nonzero factor. -/
def IsNorm [IsDomain R] (δ : Nonzero R → ℕ) : Prop :=
  ∀ a b : Nonzero R, δ a ≤ δ ⟨a.1 * b.1, mul_ne_zero a.2 b.2⟩

/-- ring.euclid.norm, division with a separate zero case. -/
def HasDivision (δ : Nonzero R → ℕ) : Prop :=
  ∀ (a : Nonzero R) (b : R), ∃ q r : R, b = q * a.1 + r ∧
    (r = 0 ∨ ∃ h : r ≠ 0, δ ⟨r, h⟩ < δ a)

/-- ring.euclid.norm, both conditions on the same function. -/
def IsPair [IsDomain R] (δ : Nonzero R → ℕ) : Prop := IsNorm δ ∧ HasDivision δ

/-- ring.euclid.norm, existence of a Euclidean pair. -/
def IsEuclideanDomain (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∃ δ : Nonzero R → ℕ, IsPair δ

/-- ring.euclid.generator part 1. Compare with every nonzero member. -/
def IsLeastIn (δ : Nonzero R → ℕ) (I : Ideal R) (a : Nonzero R) : Prop :=
  a.1 ∈ I ∧ ∀ b : Nonzero R, b.1 ∈ I → δ a ≤ δ b

variable {δ : Nonzero R → ℕ} {I : Ideal R} {a : Nonzero R}

/-- ring.euclid.generator.proof step 1. Minimise the attained natural numbers. -/
theorem least (δ : Nonzero R → ℕ) (hI : I ≠ ⊥) : ∃ a, IsLeastIn δ I a := by
  classical
  let P := fun n => ∃ b : Nonzero R, b.1 ∈ I ∧ δ b = n
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hp : ∃ n, P n := ⟨_, ⟨x, hn⟩, hx, rfl⟩
  obtain ⟨b, hb, he⟩ := Nat.find_spec hp
  exact ⟨b, hb, fun c hc => he.le.trans (Nat.find_min' hp ⟨c, hc, rfl⟩)⟩

/-- ring.euclid.generator.proof step 2. Divide any dividend. -/
theorem divide (hd : HasDivision δ) (a : Nonzero R) (s : R) :
    ∃ q r : R, s = q * a.1 + r ∧ (r = 0 ∨ ∃ h : r ≠ 0, δ ⟨r, h⟩ < δ a) :=
  hd a s

/-- ring.euclid.generator.proof step 3. A smaller nonzero remainder is impossible. -/
theorem remainder (hd : HasDivision δ) (ha : IsLeastIn δ I a) {s : R} (hs : s ∈ I) :
    ∃ q, s = q * a.1 := by
  obtain ⟨q, r, eq, hr⟩ := divide hd a s
  have diff : r = s - q * a.1 := by rw [eq, add_sub_cancel_left]
  have mem : r ∈ I := diff.symm ▸ I.sub_mem hs (I.mul_mem_left q ha.1)
  have hz : r = 0 := by
    rcases hr with h | ⟨hn, lt⟩
    · exact h
    · exact False.elim ((ha.2 ⟨r, hn⟩ mem).not_gt lt)
  exact ⟨q, by rw [eq, hz, add_zero]⟩

/-- ring.euclid.generator.proof step 4. Use step 3 forward and absorption backward. -/
theorem inclusions (ha : a.1 ∈ I) (hm : ∀ s ∈ I, ∃ q, s = q * a.1) :
    (I : Set R) = {x | ∃ q, x = q * a.1} ∧ I = Ideal.span {a.1} := by
  have back : ∀ x : R, (∃ q, x = q * a.1) → x ∈ I := by
    rintro _ ⟨q, rfl⟩
    exact I.mul_mem_left q ha
  refine ⟨Set.ext fun x => ⟨hm x, back x⟩, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨q, rfl⟩ := hm x hx
    exact Ideal.mul_mem_left _ q (Ideal.subset_span (Set.mem_singleton _))
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)

/-- ring.euclid.generator.proof step 5. Zero generates and no member has a norm. -/
theorem zero (h : I = ⊥) :
    {x : R | ∃ q : R, x = q * 0} = {0} ∧ I = Ideal.span {0} ∧
    ∀ a : Nonzero R, a.1 ∉ I := by
  subst I
  refine ⟨?_, by simp, fun a ha => a.2 (Ideal.mem_bot.mp ha)⟩
  ext x
  simp

/-- ring.euclid.generator parts 1 and 2, including both descriptions of generation. -/
def Parts (δ : Nonzero R → ℕ) (I : Ideal R) : Prop :=
  (I ≠ ⊥ → (∃ a, IsLeastIn δ I a) ∧ ∀ a, IsLeastIn δ I a →
    (I : Set R) = {x | ∃ q, x = q * a.1} ∧ I = Ideal.span {a.1}) ∧
  (I = ⊥ → {x : R | ∃ q : R, x = q * 0} = {0} ∧ I = Ideal.span {0} ∧
    ∀ a : Nonzero R, a.1 ∉ I)

/-- ring.euclid.generator.proof closing paragraph. Division suffices in any commutative ring. -/
theorem generator_of_division (hd : HasDivision δ) : ∀ I : Ideal R, Parts δ I := by
  intro I
  exact ⟨fun h => ⟨least δ h, fun _ ha =>
    inclusions ha.1 (fun _ hs => remainder hd ha hs)⟩, zero⟩

/-- ring.euclid.generator.proof step 6 and ring.euclid.generator in full. -/
theorem generator (R : Type u) [CommRing R] [IsDomain R] :
    (∀ δ : Nonzero R → ℕ, IsPair δ → ∀ I : Ideal R, Parts δ I) ∧
    (IsEuclideanDomain R → ∀ I : Ideal R, ∃ a : R, I = Ideal.span {a} ∧
      (I : Set R) = {x | ∃ q, x = q * a}) := by
  refine ⟨fun _ hp => generator_of_division hp.2, ?_⟩
  rintro ⟨δ, hp⟩ I
  have parts := generator_of_division hp.2 I
  by_cases h : I = ⊥
  · obtain ⟨hm, he, _⟩ := parts.2 h
    exact ⟨0, he, by rw [hm, h]; ext; simp⟩
  · obtain ⟨⟨a, ha⟩, allLeast⟩ := parts.1 h
    exact ⟨a.1, (allLeast a ha).2, (allLeast a ha).1⟩

/-- ring.euclid.false-any-norm.witness step 1. Absolute value and integer division. -/
theorem integers : IsPair (fun a : Nonzero ℤ => a.1.natAbs) := by
  constructor
  · intro a b
    change a.1.natAbs ≤ (a.1 * b.1).natAbs
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr b.2)
  · intro a b
    refine ⟨b / a.1, b % a.1, ?_, ?_⟩
    · rw [mul_comm, add_comm, Int.emod_add_mul_ediv]
    · by_cases h : b % a.1 = 0
      · exact Or.inl h
      refine Or.inr ⟨h, ?_⟩
      change (b % a.1).natAbs < a.1.natAbs
      have lo := Int.emod_nonneg b a.2
      have hi := Int.emod_lt_abs b a.2
      apply Int.ofNat_lt.mp
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg lo]
      exact hi

/-- ring.euclid.false-any-norm.witness step 2. Both sides equal one. -/
theorem constant : IsNorm (fun _ : Nonzero ℤ => 1) := fun _ _ => le_rfl

/-- ring.euclid.false-any-norm.witness step 3. Four is minimal but misses two. -/
theorem fails :
    IsLeastIn (fun _ : Nonzero ℤ => 1) (Ideal.span {2}) ⟨4, by decide⟩ ∧
    (2 : ℤ) ∉ Ideal.span {4} ∧ Ideal.span {(4 : ℤ)} ≠ Ideal.span {2} := by
  have miss : (2 : ℤ) ∉ Ideal.span {4} := by
    intro h
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h
    have impossible : 1 = 2 * k := by omega
    omega
  refine ⟨⟨Ideal.mem_span_singleton.mpr ⟨2, by decide⟩, fun _ _ => le_rfl⟩, miss, ?_⟩
  intro he
  apply miss
  rw [he]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- ring.euclid.false-any-norm.witness closing paragraph. Divide one by two. -/
theorem missing : ¬ HasDivision (fun _ : Nonzero ℤ => 1) := by
  intro hd
  obtain ⟨q, r, eq, hr⟩ := hd ⟨2, by decide⟩ 1
  change 1 = q * 2 + r at eq
  rcases hr with hz | ⟨_, lt⟩
  · rw [hz, add_zero] at eq
    omega
  · exact (lt_irrefl (1 : ℕ)) lt

/-- ring.euclid.false-any-norm. The chosen norm need only satisfy the inequality. -/
def AnyNormClaim : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R], IsEuclideanDomain R →
    ∀ δ : Nonzero R → ℕ, IsNorm δ → ∀ I : Ideal R, I ≠ ⊥ →
      ∀ a, IsLeastIn δ I a → I = Ideal.span {a.1}

/-- ring.euclid.false-any-norm.witness, all four steps and the resulting refutation. -/
theorem any_norm_fails :
    IsPair (fun a : Nonzero ℤ => a.1.natAbs) ∧
    IsNorm (fun _ : Nonzero ℤ => 1) ∧
    (IsLeastIn (fun _ : Nonzero ℤ => 1) (Ideal.span {2}) ⟨4, by decide⟩ ∧
      (2 : ℤ) ∉ Ideal.span {4} ∧ Ideal.span {(4 : ℤ)} ≠ Ideal.span {2}) ∧
    ¬ HasDivision (fun _ : Nonzero ℤ => 1) ∧ ¬ AnyNormClaim.{0} := by
  refine ⟨integers, constant, fails, missing, ?_⟩
  intro claim
  have hn : Ideal.span {(2 : ℤ)} ≠ ⊥ := by
    intro he
    have mem : (2 : ℤ) ∈ Ideal.span {2} := Ideal.subset_span (Set.mem_singleton _)
    rw [he] at mem
    exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp mem)
  exact fails.2.2 (claim ℤ ⟨_, integers⟩ _ constant _ hn _ fails.1).symm

end Arche.Lessons.Rings.Euclid
