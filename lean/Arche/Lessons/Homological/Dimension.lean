import Arche.Lessons.Homological.Long

/-! `mod.homological.dimension.proof`: projective dimension, read off from any resolution and
from `Ext`. -/

noncomputable section

namespace Arche.Lessons.Homological.Dimension

open Function SharedA Lifting Long

universe u v w w'

variable {R : Type u} [CommRing R]

/-! ### The idea: shifting the degree -/

section Shift

variable {K A M : Type*} [AddCommGroup K] [Module R K] [AddCommGroup A] [Module R A]
  [AddCommGroup M] [Module R M] (N : Type*) [AddCommGroup N] [Module R N]

/-- `Ext^i(A,N) = 0` for `i ≥ 1` and `A` projective, because `A` is its own resolution. -/
theorem ext_projective [Module.Projective R A] (P : Resolution R A) (i : ℕ) :
    Subsingleton (Ext N P (i + 1)) := by
  have := ext_of_length N (Resolution.self_length (R := R) A) (Nat.succ_pos i)
  exact (extEquiv N P (Resolution.self A) (i + 1)).toEquiv.subsingleton

/-- If `0 → K → A → M → 0` is exact with `A` projective, then `Ext^i(K,N) ≅ Ext^{i+1}(M,N)` for
`i ≥ 1`. -/
theorem ext_shift [Module.Projective R A] {k : K →ₗ[R] A} {p : A →ₗ[R] M} (hk : Injective k)
    (kp : Exact k p) (hp : Surjective p) (P' : Resolution R K) (P'' : Resolution R M) (i : ℕ) :
    Nonempty (Ext N P' (i + 1) ≃ₗ[R] Ext N P'' (i + 2)) := by
  obtain ⟨δ, -, -, h₁, h₂⟩ := ext_first N hk kp hp P' (Resolution.self A) P''
  have z (j) := ext_projective (R := R) N (Resolution.self A) j
  have := z i
  have := z (i + 1)
  refine ⟨LinearEquiv.ofBijective (δ (i + 1)) ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_,
    fun y => (h₂ (i + 1) y).mp (Subsingleton.elim _ _)⟩⟩
  obtain ⟨y, rfl⟩ := (h₁ (i + 1) x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

end Shift

/-- If `Ext^1(K,-) = 0`, then `K` is projective: a sequence `0 → K' → P → K → 0` splits. -/
theorem projective_of_ext_one (K : Type (max u v)) [AddCommGroup K] [Module R K]
    (h : ∀ (N : Type (max u v)) [AddCommGroup N] [Module R N],
      Subsingleton (Ext N (freeResolution.{u, v} R K) 1)) : Module.Projective R K := by
  -- Choose `0 → K' → P → K → 0` with `P` projective.
  let p : (K →₀ R) →ₗ[R] K := Finsupp.linearCombination R id
  have hp : Surjective p := Finsupp.linearCombination_id_surjective R K
  have ex : Exact p.ker.subtype p := LinearMap.exact_subtype_ker_map p
  let P' := freeResolution.{u, v} R p.ker
  let P := Resolution.self (R := R) (K →₀ R)
  obtain ⟨δ, -, -, h₁, -⟩ :=
    ext_first p.ker p.ker.injective_subtype ex hp P' P (freeResolution.{u, v} R K)
  have := h p.ker
  -- `Hom(P,K') → Hom(K',K')` is surjective.
  obtain ⟨z, hz⟩ := (h₁ 0 (extZero p.ker P' LinearMap.id)).mp (Subsingleton.elim _ _)
  obtain ⟨r, rfl⟩ := (extZero p.ker P).surjective z
  rw [extMap_extZero] at hz
  have hr : r ∘ₗ p.ker.subtype = LinearMap.id := (extZero p.ker P').injective hz
  -- So the sequence splits, and `K` is a direct summand of `P`.
  have le : p.ker ≤ (LinearMap.id - p.ker.subtype ∘ₗ r).ker := fun x hx => by
    have := LinearMap.congr_fun hr ⟨x, hx⟩
    change x - (r x : K →₀ R) = 0
    rw [show r x = ⟨x, hx⟩ from this, sub_self]
  let s : K →ₗ[R] (K →₀ R) :=
    p.ker.liftQ _ le ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap
  refine Module.Projective.of_split s p (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := hp y
  have e : (p.quotKerEquivOfSurjective hp).symm (p x) = p.ker.mkQ x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  have : p (r x : K →₀ R) = 0 := (r x).property
  simp [s, e, this]

/-! ### Step 1: the three conditions -/

/-- (a) `M` has a projective resolution of length `n`. -/
def HasLength (R : Type u) [CommRing R] (M : Type (max u v)) [AddCommGroup M] [Module R M]
    (n : ℕ) : Prop :=
  ∃ P : Resolution.{u, max u v, max u v} R M, P.LengthLE n

/-- (b) `Ext^{n+1}(M,N) = 0` for all `N`, computed with any resolution. -/
def ExtVanishes (R : Type u) [CommRing R] (M : Type (max u v)) [AddCommGroup M] [Module R M]
    (n : ℕ) : Prop :=
  ∀ (N : Type (max u v)) [AddCommGroup N] [Module R N] (P : Resolution.{u, max u v, max u v} R M),
    Subsingleton (Ext N P (n + 1))

/-- (c) If `0 → X n → X (n-1) → ⋯ → X 0 → M → 0` is exact and the modules `X i` with `i < n` are
projective, then `X n` is projective. The sequence is continued by zeros to the left. -/
def LastProjective (R : Type u) [CommRing R] (M : Type (max u v)) [AddCommGroup M] [Module R M]
    (n : ℕ) : Prop :=
  ∀ S : LeftSequence.{u, max u v, max u v} R M, (∀ i, n < i → Subsingleton (S.X i)) →
    (∀ i, i < n → Module.Projective R (S.X i)) → Module.Projective R (S.X n)

variable (M : Type (max u v)) [AddCommGroup M] [Module R M]

/-- (a) implies (b): compute with this resolution. -/
theorem ext_of_hasLength {n : ℕ} (h : HasLength.{u, v} R M n) : ExtVanishes.{u, v} R M n := by
  intro N _ _ P
  obtain ⟨Q, hQ⟩ := h
  have := ext_of_length N hQ (Nat.lt_succ_self n)
  exact (extEquiv N P Q (n + 1)).toEquiv.subsingleton

/-- (b) implies (c): shift `n` times. -/
theorem last_of_ext (n : ℕ) : ∀ (M : Type (max u v)) [AddCommGroup M] [Module R M],
    ExtVanishes.{u, v} R M n → LastProjective.{u, v} R M n := by
  induction n with
  | zero =>
    intro M _ _ h S zero _
    have := projective_of_ext_one.{u, v} M fun N => h N _
    have := zero 1 Nat.one_pos
    refine Module.Projective.of_equiv (LinearEquiv.ofBijective S.ε
      ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, S.surj⟩).symm
    obtain ⟨y, rfl⟩ := (S.exact₀ x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  | succ n ih =>
    intro M _ _ h S zero proj
    have := proj 0 n.succ_pos
    refine ih S.ε.ker (fun N _ _ P => ?_) S.tail (fun i hi => zero (i + 1) (Nat.succ_lt_succ hi))
      fun i hi => proj (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨e⟩ := ext_shift N S.ε.ker.injective_subtype (LinearMap.exact_subtype_ker_map S.ε)
      S.surj P (freeResolution.{u, v} R M) n
    have := h N (freeResolution.{u, v} R M)
    exact e.toEquiv.subsingleton

/-- Begin a resolution with `n` projective modules and end it with the kernel. -/
theorem exists_begin (n : ℕ) : ∀ (M : Type (max u v)) [AddCommGroup M] [Module R M],
    ∃ S : LeftSequence.{u, max u v, max u v} R M, (∀ i, n < i → Subsingleton (S.X i)) ∧
      ∀ i, i < n → Module.Projective R (S.X i) := by
  induction n with
  | zero =>
    intro M _ _
    refine ⟨LeftSequence.self M, fun i hi => ?_, fun i hi => absurd hi i.not_lt_zero⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact inferInstanceAs (Subsingleton (LeftSequence.selfX M (j + 1)))
  | succ n ih =>
    intro M _ _
    let p : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
    obtain ⟨S, zero, proj⟩ := ih p.ker
    refine ⟨S.cons p (Finsupp.linearCombination_id_surjective R M), fun i hi => ?_,
      fun i hi => ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi)
      exact zero j (Nat.lt_of_succ_lt_succ hi)
    · cases i with
      | zero => exact inferInstanceAs (Module.Projective R (M →₀ R))
      | succ j => exact proj j (Nat.lt_of_succ_lt_succ hi)

/-- (c) implies (a). -/
theorem hasLength_of_last {n : ℕ} (h : LastProjective.{u, v} R M n) : HasLength.{u, v} R M n := by
  obtain ⟨S, zero, proj⟩ := exists_begin.{u, v} (R := R) n M
  refine ⟨S.toResolution fun i => ?_, zero⟩
  rcases lt_trichotomy i n with hi | rfl | hi
  · exact proj i hi
  · exact h S zero proj
  · have := zero i hi
    have := Module.Free.of_subsingleton R (S.X i)
    infer_instance

/-- For `n = 0` condition (c) means that `M` is projective. -/
theorem last_zero_iff : LastProjective.{u, v} R M 0 ↔ Module.Projective R M := by
  constructor
  · intro h
    refine h (LeftSequence.self M) (fun i hi => ?_) fun i hi => absurd hi i.not_lt_zero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact inferInstanceAs (Subsingleton (LeftSequence.selfX M (j + 1)))
  · intro h
    exact last_of_ext.{u, v} 0 M (ext_of_hasLength.{u, v} M ⟨_, Resolution.self_length M⟩)

/-! ### Step 2: the projective dimension -/

/-- The projective dimension: the least length of a resolution, and `∞` if there is none. -/
def pd (R : Type u) [CommRing R] (M : Type (max u v)) [AddCommGroup M] [Module R M] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasLength.{u, v} R M n), (n : ℕ∞)

theorem pd_le_iff (n : ℕ) : pd.{u, v} R M ≤ n ↔ HasLength.{u, v} R M n := by
  constructor
  · intro h
    by_contra no
    have : ((n + 1 : ℕ) : ℕ∞) ≤ pd.{u, v} R M := le_iInf₂ fun m hm => by
      refine Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge fun le => no ?_))
      exact hm.imp fun P hP i hi => hP i (le.trans_lt hi)
    exact absurd (Nat.cast_le.mp (this.trans h)) (Nat.not_succ_le_self n)
  · exact fun h => iInf₂_le n h

/-- In `Ext^m(M',N) → Ext^{m+1}(M'',N) → Ext^{m+1}(M,N)` both ends are `0`. -/
theorem pd_le {M' M M'' : Type (max u v)} [AddCommGroup M'] [Module R M'] [AddCommGroup M]
    [Module R M] [AddCommGroup M''] [Module R M''] {f : M' →ₗ[R] M} {g : M →ₗ[R] M''}
    (hf : Injective f) (fg : Exact f g) (hg : Surjective g) :
    pd.{u, v} R M'' ≤ max (pd.{u, v} R M) (pd.{u, v} R M' + 1) := by
  by_cases top : max (pd.{u, v} R M) (pd.{u, v} R M' + 1) = ⊤
  · rw [top]; exact le_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp top
  have h₁ : pd.{u, v} R M ≤ m := hm ▸ le_max_left _ _
  have h₂ : pd.{u, v} R M' + 1 ≤ m := hm ▸ le_max_right _ _
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    simp at h₂)
  have h₃ : pd.{u, v} R M' ≤ k := by
    rw [Nat.cast_add, Nat.cast_one] at h₂
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h₂
  rw [← hm, pd_le_iff]
  refine hasLength_of_last _ (last_of_ext _ _ fun N _ _ P'' => ?_)
  let P := freeResolution.{u, v} R M
  let P' := freeResolution.{u, v} R M'
  have := ext_of_hasLength M ((pd_le_iff M _).mp h₁) N P
  have := ext_of_hasLength M' ((pd_le_iff M' _).mp h₃) N P'
  obtain ⟨δ, -, -, -, h⟩ := ext_first N hf fg hg P' P P''
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨x, rfl⟩ := (h (k + 1) y).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim x 0, map_zero]

/-- `mod.homological.dimension.proof`. The three conditions are equivalent; for `n = 0` the last
one says that `M` is projective; `pd M` is the least `n` with these properties; and
`pd M'' ≤ max (pd M, pd M' + 1)` for an exact sequence `0 → M' → M → M'' → 0`. -/
theorem certificate (R : Type u) [CommRing R] (M : Type (max u v)) [AddCommGroup M] [Module R M] :
    (∀ n, (HasLength.{u, v} R M n ↔ ExtVanishes.{u, v} R M n) ∧
      (ExtVanishes.{u, v} R M n ↔ LastProjective.{u, v} R M n) ∧
      (pd.{u, v} R M ≤ n ↔ HasLength.{u, v} R M n)) ∧
    (LastProjective.{u, v} R M 0 ↔ Module.Projective R M) ∧
    (∀ (M' M'' : Type (max u v)) [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
      (f : M' →ₗ[R] M) (g : M →ₗ[R] M''), Injective f → Exact f g → Surjective g →
      pd.{u, v} R M'' ≤ max (pd.{u, v} R M) (pd.{u, v} R M' + 1)) :=
  ⟨fun n => ⟨⟨ext_of_hasLength M, fun h => hasLength_of_last M (last_of_ext n M h)⟩,
    ⟨last_of_ext n M, fun h => ext_of_hasLength M (hasLength_of_last M h)⟩, pd_le_iff M n⟩,
    last_zero_iff M, fun _ _ _ _ _ _ _ _ hf fg hg => pd_le hf fg hg⟩

end Arche.Lessons.Homological.Dimension
