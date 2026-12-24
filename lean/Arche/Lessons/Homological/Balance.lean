import Arche.Lessons.Homological.Long
import Arche.Lessons.ExactSequences.Snake

/-! `mod.homological.balance.proof`: `Tor` is symmetric. -/

noncomputable section

namespace Arche.Lessons.Homological.Balance

open Function TensorProduct SharedA Lifting Long

universe u v v' w w'

variable {R : Type u} [CommRing R]

/-! ### The vanishing neighbours -/

/-- `Tor_i(A,N) = 0` for `i ≥ 1` and `A` projective, because `A` is its own resolution. -/
theorem tor_projective {A : Type*} [AddCommGroup A] [Module R A] [Module.Projective R A]
    (N : Type*) [AddCommGroup N] [Module R N] (P : Resolution R A) (i : ℕ) :
    Subsingleton (Tor N P (i + 1)) := by
  have := tor_of_length N (Resolution.self_length (R := R) A) (Nat.succ_pos i)
  exact (torEquiv N P (Resolution.self A) (i + 1)).toEquiv.subsingleton

/-- `Tor_i(M,B) = 0` for `i ≥ 1` if `- ⊗ B` preserves exact sequences, in particular for
projective `B`. -/
theorem tor_flat {M : Type*} [AddCommGroup M] [Module R M] (B : Type*) [AddCommGroup B]
    [Module R B] [Module.Flat R B] (P : Resolution R M) (i : ℕ) :
    Subsingleton (Tor B P (i + 1)) :=
  subsingleton_of_exact _ _ (Module.Flat.rTensor_exact B (P.exact i))

section Steps

variable {K A M L B N : Type*} [AddCommGroup K] [Module R K] [AddCommGroup A] [Module R A]
  [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L] [AddCommGroup B] [Module R B]
  [AddCommGroup N] [Module R N]
  {k : K →ₗ[R] A} {p : A →ₗ[R] M} (hk : Injective k) (kp : Exact k p) (hp : Surjective p)
  {l : L →ₗ[R] B} {q : B →ₗ[R] N} (hl : Injective l) (lq : Exact l q) (hq : Surjective q)

include hk kp hp in
/-- The long sequence gives `Tor_1(M,N) ≅ ker (K ⊗ N → A ⊗ N)` if `Tor_1(A,N) = 0`. -/
theorem tor_one_ker (N : Type*) [AddCommGroup N] [Module R N] (PA : Resolution R A)
    (h : Subsingleton (Tor N PA 1)) (PK : Resolution R K) (PM : Resolution R M) :
    Nonempty (Tor N PM 1 ≃ₗ[R] (k.rTensor N).ker) := by
  obtain ⟨δ, -, h₁, h₂, -⟩ := tor_first N hk kp hp PK PA PM
  have natural (z) : torZero N PA (torMap PK PA k N 0 z) = k.rTensor N (torZero N PK z) :=
    torZero_torMap N PK PA z
  let φ : Tor N PM 1 →ₗ[R] (k.rTensor N).ker :=
    ((torZero N PK).toLinearMap ∘ₗ δ 0).codRestrict _ fun x => by
      change k.rTensor N (torZero N PK (δ 0 x)) = 0
      rw [← natural, (h₂ 0).apply_apply_eq_zero, map_zero]
  refine ⟨LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, ?_⟩⟩
  · have : δ 0 x = 0 := (torZero N PK).injective
      ((congrArg Subtype.val hx).trans (map_zero (torZero N PK)).symm)
    obtain ⟨y, rfl⟩ := (h₁ 0 x).mp this
    rw [Subsingleton.elim y 0, map_zero]
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (torZero N PK).surjective y
    obtain ⟨x, rfl⟩ := (h₂ 0 z).mp ((torZero N PA).injective (by rw [natural, hy, map_zero]))
    exact ⟨x, rfl⟩

/-- The two tensor products of maps commute. -/
theorem square {X Y U V : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] (s : U →ₗ[R] V) (t : X →ₗ[R] Y)
    (x : U ⊗[R] X) : s.rTensor Y (t.lTensor U x) = t.lTensor V (s.rTensor X x) := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor]

include hk kp hp hl lq hq in
/-- The snake lemma for `K ⊗ -` over `A ⊗ -`: the sequence
`0 → ker (K ⊗ N → A ⊗ N) → M ⊗ L → M ⊗ B` is exact. -/
theorem snake_kernels [Module.Projective R A] [Module.Projective R B] :
    Nonempty ((k.rTensor N).ker ≃ₗ[R] (l.lTensor M).ker) := by
  obtain ⟨δ, -, -, h₁, h₂, -⟩ := ExactSequences.Snake.snake
    (l.lTensor K) (q.lTensor K) (l.lTensor A) (q.lTensor A)
    (k.rTensor L) (k.rTensor B) (k.rTensor N)
    (lTensor_exact K lq hq) (LinearMap.lTensor_surjective K hq)
    (Module.Flat.lTensor_preserves_injective_linearMap l hl) (lTensor_exact A lq hq)
    (square k l) (square k q)
    (k.rTensor L).ker.subtype (k.rTensor B).ker.subtype (k.rTensor N).ker.subtype
    (Submodule.injective_subtype _) (Submodule.injective_subtype _) (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map _) (LinearMap.exact_subtype_ker_map _)
    (LinearMap.exact_subtype_ker_map _)
    (p.rTensor L) (p.rTensor B) (p.rTensor N)
    (LinearMap.rTensor_surjective L hp) (LinearMap.rTensor_surjective B hp)
    (LinearMap.rTensor_surjective N hp)
    (rTensor_exact L kp hp) (rTensor_exact B kp hp) (rTensor_exact N kp hp)
    ((l.lTensor K).restrict fun x hx => by
      rw [LinearMap.mem_ker, square, show k.rTensor L x = 0 from hx, map_zero])
    ((q.lTensor K).restrict fun x hx => by
      rw [LinearMap.mem_ker, square, show k.rTensor B x = 0 from hx, map_zero])
    (l.lTensor M) (q.lTensor M) (fun _ => rfl) (fun _ => rfl)
    (fun x => (square p l x).symm) (fun x => (square p q x).symm)
  -- The kernel of the middle map is `0`, since `B` is projective.
  have mid : Injective (k.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap k hk
  have zero (y : (k.rTensor B).ker) : y = 0 :=
    Subtype.ext (mid (y.property.trans (map_zero _).symm))
  have inj : Injective δ := (injective_iff_map_eq_zero _).mpr fun x hx => by
    obtain ⟨y, rfl⟩ := (h₁ x).mp hx
    rw [zero y, map_zero]
  exact ⟨(LinearEquiv.ofInjective δ inj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp h₂).symm)⟩

/-- `ker (L ⊗ M → B ⊗ M) = ker (M ⊗ L → M ⊗ B)` up to the order of the factors. -/
theorem ker_comm (l : L →ₗ[R] B) (M : Type*) [AddCommGroup M] [Module R M] :
    Nonempty ((l.lTensor M).ker ≃ₗ[R] (l.rTensor M).ker) := by
  have h (x) : l.rTensor M (TensorProduct.comm R M L x) =
      TensorProduct.comm R M B (l.lTensor M x) :=
    LinearMap.rTensor_comm l x
  refine ⟨(TensorProduct.comm R M L).ofSubmodules _ _ ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).trans (by rw [show l.lTensor M x = 0 from hx, map_zero])
  · intro hy
    obtain ⟨x, rfl⟩ := (TensorProduct.comm R M L).surjective y
    exact ⟨x, (TensorProduct.comm R M B).injective
      ((h x).symm.trans (hy.trans (map_zero _).symm)), rfl⟩

include hk kp hp hl lq hq in
/-- Step 1: `Tor_1(M,N) ≅ Tor_1(N,M)`. -/
theorem degree_one [Module.Projective R A] [Module.Projective R B]
    (PK : Resolution R K) (PL : Resolution R L) (P : Resolution R M) (Q : Resolution R N) :
    Nonempty (Tor N P 1 ≃ₗ[R] Tor M Q 1) := by
  obtain ⟨e₁⟩ := tor_one_ker hk kp hp N (Resolution.self A) (tor_projective N _ 0) PK P
  obtain ⟨e₂⟩ := tor_one_ker hl lq hq M (Resolution.self B) (tor_projective M _ 0) PL Q
  obtain ⟨e₃⟩ := snake_kernels hk kp hp hl lq hq
  obtain ⟨e₄⟩ := ker_comm l M
  exact ⟨((e₁.trans e₃).trans e₄).trans e₂.symm⟩

include hk kp hp in
/-- Step 2, first place: `Tor_{n+1}(M,N) ≅ Tor_n(K,N)` for `n ≥ 1`. -/
theorem shift_first [Module.Projective R A] (N : Type*) [AddCommGroup N] [Module R N]
    (PK : Resolution R K) (P : Resolution R M) (n : ℕ) :
    Nonempty (Tor N P (n + 2) ≃ₗ[R] Tor N PK (n + 1)) := by
  obtain ⟨δ, -, h₁, h₂, -⟩ := tor_first N hk kp hp PK (Resolution.self A) P
  have z (j) := tor_projective (R := R) N (Resolution.self A) j
  have := z n
  have := z (n + 1)
  refine ⟨LinearEquiv.ofBijective (δ (n + 1)) ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_,
    fun y => (h₂ (n + 1) y).mp (Subsingleton.elim _ _)⟩⟩
  obtain ⟨y, rfl⟩ := (h₁ (n + 1) x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

include hl lq hq in
/-- Step 2, second place: `Tor_{n+1}(M,N) ≅ Tor_n(M,L)` for `n ≥ 1`. -/
theorem shift_second [Module.Projective R B] (P : Resolution R M) (n : ℕ) :
    Nonempty (Tor N P (n + 2) ≃ₗ[R] Tor L P (n + 1)) := by
  obtain ⟨δ, -, h₁, h₂, -⟩ := tor_second P hl lq hq
  have := tor_flat B P n
  have := tor_flat B P (n + 1)
  refine ⟨LinearEquiv.ofBijective (δ (n + 1)) ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_,
    fun y => (h₂ (n + 1) y).mp (Subsingleton.elim _ _)⟩⟩
  obtain ⟨y, rfl⟩ := (h₁ (n + 1) x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

end Steps

/-- Step 3: all degrees `n ≥ 1`, by induction. -/
theorem all_degrees (n : ℕ) : ∀ (M : Type (max u v)) (N : Type (max u v')) [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N],
    Nonempty (Tor N (freeResolution.{u, v} R M) (n + 1) ≃ₗ[R]
      Tor M (freeResolution.{u, v'} R N) (n + 1)) := by
  induction n with
  | zero =>
    intro M N _ _ _ _
    -- Choose `0 → K → A → M → 0` and `0 → L → B → N → 0`.
    let p : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
    let q : (N →₀ R) →ₗ[R] N := Finsupp.linearCombination R id
    exact degree_one p.ker.injective_subtype (LinearMap.exact_subtype_ker_map p)
      (Finsupp.linearCombination_id_surjective R M) q.ker.injective_subtype
      (LinearMap.exact_subtype_ker_map q) (Finsupp.linearCombination_id_surjective R N)
      (freeResolution.{u, v} R p.ker) (freeResolution.{u, v'} R q.ker) _ _
  | succ n ih =>
    intro M N _ _ _ _
    let q : (N →₀ R) →ₗ[R] N := Finsupp.linearCombination R id
    have hq : Surjective q := Finsupp.linearCombination_id_surjective R N
    have ex : Exact q.ker.subtype q := LinearMap.exact_subtype_ker_map q
    obtain ⟨e₁⟩ := shift_second (L := q.ker) q.ker.injective_subtype ex hq (freeResolution.{u, v} R M) n
    obtain ⟨e₂⟩ := ih M q.ker
    obtain ⟨e₃⟩ := shift_first q.ker.injective_subtype ex hq M (freeResolution.{u, v'} R q.ker) (freeResolution.{u, v'} R N) n
    exact ⟨(e₁.trans e₂).trans e₃.symm⟩

/-- `mod.homological.balance.proof`. `Tor_n(M,N) ≅ Tor_n(N,M)` for all `n ≥ 0`, where the left
side is computed by any resolution of `M` and the right side by any resolution of `N`. -/
theorem certificate (M : Type (max u v)) (N : Type (max u v')) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : Resolution.{u, max u v, w} R M)
    (Q : Resolution.{u, max u v', w'} R N) (n : ℕ) : Nonempty (Tor N P n ≃ₗ[R] Tor M Q n) := by
  cases n with
  | zero =>
    exact ⟨((torZero N P).trans (TensorProduct.comm R M N)).trans (torZero M Q).symm⟩
  | succ n =>
    obtain ⟨e⟩ := all_degrees.{u, v, v'} (R := R) n M N
    exact ⟨((torEquiv N P (freeResolution.{u, v} R M) (n + 1)).trans e).trans
      (torEquiv M (freeResolution.{u, v'} R N) Q (n + 1))⟩

end Arche.Lessons.Homological.Balance
