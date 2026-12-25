import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.EquationsOfASubspace

/-!
Certificates for the drills of
`library/drills/dev.lin.dual.annihilator.equations-of-a-subspace.yaml`.

`Module.Dual K V` is the space of the linear functionals on `V`. For a subspace `U` of `V` the set
`U⁰` of the functionals that are zero on `U` is `U.dualAnnihilator`, a subspace of the dual space.
The sum of two subspaces is `U ⊔ W` and their intersection is `U ⊓ W`.
-/

open Module Submodule

/-! ### Which equations hold? -/

/-- The equation `ax + by + cz = 0` holds for the vector `(x, y, z)`. -/
def Holds (a b c : ℚ) (v : ℚ × ℚ × ℚ) : Prop := a * v.1 + b * v.2.1 + c * v.2.2 = 0

/-- Drill `dev.lin.dual.annihilator.equations-of-a-subspace/hold-for-both`. Options 0, 2 and 3 hold
for `(1, 2, 0)` and for `(0, 1, 1)`. Options 1 and 4 do not hold for `(1, 2, 0)`. The equation
`ax + by + cz = 0` holds for the first vector exactly when `a + 2b = 0`, for the second exactly when
`b + c = 0`, and for both exactly when it is a multiple of `2x - y + z = 0`. -/
theorem hold_for_both :
    ((Holds 2 (-1) 1 (1, 2, 0) ∧ Holds 2 (-1) 1 (0, 1, 1)) ∧
      ¬ (Holds 2 1 (-1) (1, 2, 0) ∧ Holds 2 1 (-1) (0, 1, 1)) ∧
      (Holds (-4) 2 (-2) (1, 2, 0) ∧ Holds (-4) 2 (-2) (0, 1, 1)) ∧
      (Holds 0 0 0 (1, 2, 0) ∧ Holds 0 0 0 (0, 1, 1)) ∧
      ¬ (Holds 1 (-2) 2 (1, 2, 0) ∧ Holds 1 (-2) 2 (0, 1, 1))) ∧
    (∀ a b c : ℚ, (Holds a b c (1, 2, 0) ↔ a + 2 * b = 0) ∧
      (Holds a b c (0, 1, 1) ↔ b + c = 0) ∧
      (a + 2 * b = 0 ∧ b + c = 0 ↔ a = -2 * b ∧ c = -b) ∧
      (Holds a b c (1, 2, 0) ∧ Holds a b c (0, 1, 1) ↔
        ∃ t : ℚ, a = t * 2 ∧ b = t * (-1) ∧ c = t * 1)) := by
  unfold Holds
  refine ⟨by norm_num, fun a b c => ⟨?_, ?_, ?_, ?_⟩⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨-b, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨t, rfl, rfl, rfl⟩
      constructor <;> ring

/-- Drill `dev.lin.dual.annihilator.equations-of-a-subspace/set-or-span`. A functional that is zero at
every member of a set `X` is zero at every vector of the span of `X`, for every set `X`, also an empty
or infinite one, in every vector space. A vector of the span is a sum `a₁x₁ + ⋯ + aₖxₖ` with `xᵢ` in
`X`, and every functional has the value `a₁f(x₁) + ⋯ + aₖf(xₖ)` there. -/
theorem set_or_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (X : Set V) :
    (∀ f : Dual K V, (∀ x ∈ X, f x = 0) → ∀ v ∈ span K X, f v = 0) ∧
    (∀ v ∈ span K X, ∃ (k : ℕ) (a : Fin k → K) (x : Fin k → V), (∀ i, x i ∈ X) ∧
      v = ∑ i, a i • x i ∧ ∀ f : Dual K V, f v = ∑ i, a i * f (x i)) := by
  have key : ∀ v ∈ span K X, ∃ (k : ℕ) (a : Fin k → K) (x : Fin k → V), (∀ i, x i ∈ X) ∧
      v = ∑ i, a i • x i ∧ ∀ f : Dual K V, f v = ∑ i, a i * f (x i) := by
    intro v hv
    obtain ⟨k, a, x, rfl⟩ := mem_span_set'.1 hv
    exact ⟨k, a, fun i => x i, fun i => (x i).2, rfl, fun f => by simp⟩
  refine ⟨fun f hf v hv => ?_, key⟩
  obtain ⟨k, a, x, hx, -, h⟩ := key v hv
  rw [h f]
  exact Finset.sum_eq_zero fun i _ => by rw [hf _ (hx i), mul_zero]

/-! ### Does it follow? -/

/-- Drill `dev.lin.dual.annihilator.equations-of-a-subspace/which-follow`. From `x + y = 0` and
`y + z = 0` options 0, 1 and 3 follow, for all rational numbers, and options 2 and 4 do not. The left
sides of options 0, 1 and 3 are the sums of multiples that the explanation gives. The numbers
`1, -1, 1` satisfy both equations, but there `x + y + z = 1` and `x = 1`. -/
theorem which_follow :
    ((∀ x y z : ℚ, x + y = 0 → y + z = 0 → x - z = 0) ∧
      (∀ x y z : ℚ, x + y = 0 → y + z = 0 → x + 2 * y + z = 0) ∧
      ¬ (∀ x y z : ℚ, x + y = 0 → y + z = 0 → x + y + z = 0) ∧
      (∀ x y z : ℚ, x + y = 0 → y + z = 0 → 3 * x + y - 2 * z = 0) ∧
      ¬ (∀ x y z : ℚ, x + y = 0 → y + z = 0 → x = 0)) ∧
    (∀ x y z : ℚ, x - z = (x + y) - (y + z) ∧ x + 2 * y + z = (x + y) + (y + z) ∧
      3 * x + y - 2 * z = 3 * (x + y) - 2 * (y + z)) ∧
    ((1 : ℚ) + -1 = 0 ∧ (-1 : ℚ) + 1 = 0 ∧ (1 : ℚ) + -1 + 1 = 1) := by
  refine ⟨⟨fun x y z h1 h2 => by linarith, fun x y z h1 h2 => by linarith, fun h => ?_,
    fun x y z h1 h2 => by linarith, fun h => ?_⟩,
    fun x y z => ⟨by ring, by ring, by ring⟩, by norm_num⟩
  · have := h 1 (-1) 1 (by norm_num) (by norm_num)
    norm_num at this
  · have := h 1 (-1) 1 (by norm_num) (by norm_num)
    norm_num at this

/-- Drill `dev.lin.dual.annihilator.equations-of-a-subspace/same-zeros`. If `f` and `g` are functionals
different from `0` and every zero of `f` is a zero of `g`, then `g = cf` for a scalar `c`, in a vector
space of any dimension over any field. There is `v₀` with `f(v₀) = 1`. For each such `v₀` and every `v`
the vector `v - f(v)v₀` is a zero of `f` and of `g`, so `g(v) = f(v)g(v₀)`, and `c = g(v₀)`. -/
theorem same_zeros {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (f g : Dual K V)
    (hf : f ≠ 0) (hg : g ≠ 0) (h : ∀ v, f v = 0 → g v = 0) :
    (∃ c : K, g = c • f) ∧
    (∃ v₀, f v₀ = 1) ∧
    (∀ v₀, f v₀ = 1 → (∀ v, f (v - f v • v₀) = 0 ∧ g (v - f v • v₀) = 0 ∧ g v = f v * g v₀) ∧
      g = g v₀ • f ∧ g v₀ ≠ 0) := by
  have e : ∃ v₀, f v₀ = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hf (LinearMap.ext hn)
    exact ⟨(f u)⁻¹ • u, by simp [hu]⟩
  have key : ∀ v₀, f v₀ = 1 →
      (∀ v, f (v - f v • v₀) = 0 ∧ g (v - f v • v₀) = 0 ∧ g v = f v * g v₀) ∧
      g = g v₀ • f ∧ g v₀ ≠ 0 := by
    intro v₀ h0
    have a : ∀ v, f (v - f v • v₀) = 0 := fun v => by simp [h0]
    have b : ∀ v, g v = f v * g v₀ := fun v => by
      have := h _ (a v)
      rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
    have c : g = g v₀ • f := LinearMap.ext fun v => by
      rw [b v, LinearMap.smul_apply, smul_eq_mul, mul_comm]
    exact ⟨fun v => ⟨a v, h _ (a v), b v⟩, c, fun hz => hg (by rw [c, hz, zero_smul])⟩
  obtain ⟨v₀, h0⟩ := e
  exact ⟨⟨g v₀, (key v₀ h0).2.1⟩, ⟨v₀, h0⟩, key⟩

/-! ### Up and down -/

/-- The vectors of `Kⁿ` whose entries at the `k` different places `p` are zero form a subspace of
dimension `n - k`. -/
theorem finrank_zero_at {K : Type*} [Field K] {n k : ℕ} (p : Fin k → Fin n)
    (hp : Function.Injective p) :
    finrank K (LinearMap.ker (LinearMap.funLeft K K p)) + k = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft K K p)
  rw [LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective K K p hp),
    finrank_top] at h
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- Drill `dev.lin.dual.annihilator.equations-of-a-subspace/two-annihilators`. In every space of
dimension `6` over any field, for all subspaces `U` and `W` of dimension `4` whose intersection has
dimension `3`: `dim U⁰ = 2`, `dim(U⁰ + W⁰) = 3` and `dim(U⁰ ∩ W⁰) = 1`. Here `U⁰ + W⁰` consists of the
functionals that are zero on `U ∩ W`, and `U⁰ ∩ W⁰` of those that are zero on `U + W`, which has
dimension `5`. Over every field there are such `U` and `W` in `K⁶`. -/
theorem two_annihilators :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (U W : Submodule K V),
      finrank K V = 6 → finrank K U = 4 → finrank K W = 4 → finrank K (U ⊓ W : Submodule K V) = 3 →
      (finrank K U.dualAnnihilator = 2 ∧
        finrank K (U.dualAnnihilator ⊔ W.dualAnnihilator : Submodule K (Dual K V)) = 3 ∧
        finrank K (U.dualAnnihilator ⊓ W.dualAnnihilator : Submodule K (Dual K V)) = 1) ∧
      (∀ f : Dual K V, f ∈ U.dualAnnihilator ⊔ W.dualAnnihilator ↔ ∀ v ∈ U ⊓ W, f v = 0) ∧
      (∀ f : Dual K V, f ∈ U.dualAnnihilator ⊓ W.dualAnnihilator ↔ ∀ v ∈ U ⊔ W, f v = 0) ∧
      finrank K (U ⊔ W : Submodule K V) = 5) ∧
    (∀ (K : Type*) [Field K], ∃ U W : Submodule K (Fin 6 → K), finrank K (Fin 6 → K) = 6 ∧
      finrank K U = 4 ∧ finrank K W = 4 ∧ finrank K (U ⊓ W : Submodule K (Fin 6 → K)) = 3) := by
  constructor
  · intro K V _ _ _ U W hV hU hW hI
    have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
    have hS := Submodule.finrank_sup_add_finrank_inf_eq U W
    have a := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (U ⊓ W)
    have c := Subspace.finrank_add_finrank_dualAnnihilator_eq (U ⊔ W)
    have i := Subspace.dualAnnihilator_inf_eq U W
    have s := Submodule.dualAnnihilator_sup_eq U W
    refine ⟨⟨by omega, ?_, ?_⟩, fun f => ?_, fun f => ?_, by omega⟩
    · rw [← i]; omega
    · rw [← s]; omega
    · rw [← i, mem_dualAnnihilator]
    · rw [← s, mem_dualAnnihilator]
  · intro K _
    have h1 := finrank_zero_at (K := K) (![0, 1] : Fin 2 → Fin 6) (by decide)
    have h2 := finrank_zero_at (K := K) (![1, 2] : Fin 2 → Fin 6) (by decide)
    have h3 := finrank_zero_at (K := K) (![0, 1, 2] : Fin 3 → Fin 6) (by decide)
    refine ⟨LinearMap.ker (LinearMap.funLeft K K (![0, 1] : Fin 2 → Fin 6)),
      LinearMap.ker (LinearMap.funLeft K K (![1, 2] : Fin 2 → Fin 6)), by simp, by omega, by omega,
      ?_⟩
    have e : LinearMap.ker (LinearMap.funLeft K K (![0, 1] : Fin 2 → Fin 6)) ⊓
        LinearMap.ker (LinearMap.funLeft K K (![1, 2] : Fin 2 → Fin 6)) =
        LinearMap.ker (LinearMap.funLeft K K (![0, 1, 2] : Fin 3 → Fin 6)) := by
      ext x
      simp only [Submodule.mem_inf, LinearMap.mem_ker, funext_iff, LinearMap.funLeft_apply,
        Fin.forall_fin_succ, Pi.zero_apply]
      simp
      tauto
    rw [e]
    omega

/-- Drill `dev.lin.dual.annihilator.equations-of-a-subspace/partner`, for every space `V` of dimension
`4` over any field.

First part: the statement of the question on `U` and `W` is true.
Second part, the translation: every subspace `A` of the dual space is `U⁰` for exactly one `U`; the
hypothesis `dim U = 3` says `dim U⁰ = 1`; `(U ∩ W)⁰ = U⁰ + W⁰`, of dimension `4 - dim(U ∩ W)`; so
`dim(U ∩ W) ≥ 2` says `dim(U⁰ + W⁰) ≤ 2`. This is option 1.
Third part, the four options as statements on all `A` and `B`: option 0 is false, option 1 is true,
option 2 is true, option 3 is false.
Fourth part, why option 2 is not the translation: its hypothesis `dim U⁰ = 3` says `dim U = 1`, and its
conclusion `dim(U⁰ + W⁰) ≥ 2` says `dim(U ∩ W) ≤ 2`. -/
theorem partner {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (hV : finrank K V = 4) :
    (∀ U W : Submodule K V, finrank K U = 3 → finrank K W = 3 →
      2 ≤ finrank K (U ⊓ W : Submodule K V)) ∧
    ((∀ A : Submodule K (Dual K V), ∃! U : Submodule K V, U.dualAnnihilator = A) ∧
      (∀ U : Submodule K V, finrank K U = 3 ↔ finrank K U.dualAnnihilator = 1) ∧
      (∀ U W : Submodule K V,
        (U ⊓ W).dualAnnihilator = U.dualAnnihilator ⊔ W.dualAnnihilator ∧
        finrank K (U.dualAnnihilator ⊔ W.dualAnnihilator : Submodule K (Dual K V)) =
          4 - finrank K (U ⊓ W : Submodule K V) ∧
        (2 ≤ finrank K (U ⊓ W : Submodule K V) ↔
          finrank K (U.dualAnnihilator ⊔ W.dualAnnihilator : Submodule K (Dual K V)) ≤ 2))) ∧
    (¬ (∀ A B : Submodule K (Dual K V), finrank K A = 1 → finrank K B = 1 →
        2 ≤ finrank K (A ⊔ B : Submodule K (Dual K V))) ∧
      (∀ A B : Submodule K (Dual K V), finrank K A = 1 → finrank K B = 1 →
        finrank K (A ⊔ B : Submodule K (Dual K V)) ≤ 2) ∧
      (∀ A B : Submodule K (Dual K V), finrank K A = 3 → finrank K B = 3 →
        2 ≤ finrank K (A ⊔ B : Submodule K (Dual K V))) ∧
      ¬ (∀ A B : Submodule K (Dual K V), finrank K A = 1 → finrank K B = 1 →
        2 ≤ finrank K (A ⊓ B : Submodule K (Dual K V)))) ∧
    ((∀ U : Submodule K V, finrank K U.dualAnnihilator = 3 ↔ finrank K U = 1) ∧
      (∀ U W : Submodule K V,
        2 ≤ finrank K (U.dualAnnihilator ⊔ W.dualAnnihilator : Submodule K (Dual K V)) ↔
          finrank K (U ⊓ W : Submodule K V) ≤ 2)) := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have hD : finrank K (Dual K V) = 4 := by rw [Subspace.dual_finrank_eq, hV]
  have d : ∀ U : Submodule K V, finrank K U + finrank K U.dualAnnihilator = 4 := fun U => by
    rw [← hV]; exact Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have s : ∀ U W : Submodule K V, finrank K (U ⊓ W : Submodule K V) +
      finrank K (U.dualAnnihilator ⊔ W.dualAnnihilator : Submodule K (Dual K V)) = 4 := fun U W => by
    rw [← Subspace.dualAnnihilator_inf_eq]; exact d _
  obtain ⟨L, hL⟩ : ∃ L : Submodule K (Dual K V), finrank K L = 1 := by
    have : Nontrivial (Dual K V) := nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨f, hf⟩ := exists_ne (0 : Dual K V)
    exact ⟨K ∙ f, finrank_span_singleton hf⟩
  refine ⟨fun U W hU hW => ?_, ⟨fun A => ⟨A.dualCoannihilator, ?_, fun U hU => ?_⟩, fun U => ?_,
    fun U W => ⟨Subspace.dualAnnihilator_inf_eq U W, ?_, ?_⟩⟩, ⟨fun h => ?_, fun A B hA hB => ?_,
    fun A B hA _ => ?_, fun h => ?_⟩, fun U => ?_, fun U W => ?_⟩
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
    have h2 := Submodule.finrank_le (U ⊔ W)
    omega
  · exact Subspace.dualCoannihilator_dualAnnihilator_eq
  · rw [← hU, Subspace.dualAnnihilator_dualCoannihilator_eq]
  · have := d U; omega
  · have := s U W; omega
  · have := s U W; omega
  · have := h L L hL hL
    rw [sup_idem, hL] at this
    omega
  · have := Submodule.finrank_add_le_finrank_add_finrank A B
    omega
  · have := Submodule.finrank_mono (le_sup_left : A ≤ A ⊔ B)
    omega
  · have := h L L hL hL
    rw [inf_idem, hL] at this
    omega
  · have := d U; omega
  · have := s U W; omega

/-! ### Any dimension -/

/-- The construction of the explanation, in a vector space of any dimension: `S` is a basis of the
subspace `W`, and `v` lies outside `W`. Then `S` together with `v` is independent, it can be completed
to a basis `T` of `V`, there is a functional with the value `1` at `v` and `0` at all other members of
`T`, and every such functional is zero on `W`. -/
theorem stranger {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {W : Submodule K V} {v : V}
    (hv : v ∉ W) {S : Set V} (hS : LinearIndepOn K id S) (hW : span K S = W) :
    LinearIndepOn K id (insert v S) ∧
    (∃ T : Set V, insert v S ⊆ T ∧ LinearIndepOn K id T ∧ span K T = ⊤) ∧
    (∀ T : Set V, insert v S ⊆ T → LinearIndepOn K id T → span K T = ⊤ →
      (∃ f : Dual K V, f v = 1 ∧ ∀ t ∈ T, t ≠ v → f t = 0) ∧
      ∀ f : Dual K V, f v = 1 → (∀ t ∈ T, t ≠ v → f t = 0) → ∀ w ∈ W, f w = 0) := by
  classical
  have hvS : v ∉ S := fun h => hv (hW ▸ subset_span h)
  have hi : LinearIndepOn K id (insert v S) :=
    (linearIndepOn_id_insert hvS).2 ⟨hS, by rwa [hW]⟩
  refine ⟨hi, ?_, fun T hST hT hs => ⟨?_, fun f _ h0 => ?_⟩⟩
  · obtain ⟨T, -, h1, h2, h3⟩ := exists_linearIndepOn_id_extension hi (Set.subset_univ _)
    exact ⟨T, h1, h3, eq_top_iff.2 fun x _ => h2 (Set.mem_univ x)⟩
  · let b : Basis T K V := Basis.mk hT (by simp [hs])
    have hb : ∀ t : T, b t = t := fun t => by simp [b]
    let f : Dual K V := b.constr K fun t => if (t : V) = v then 1 else 0
    have hf : ∀ t : T, f t = if (t : V) = v then 1 else 0 := fun t => by
      rw [← hb t, Basis.constr_basis, hb]
    refine ⟨f, ?_, fun t ht hne => ?_⟩
    · simpa using hf ⟨v, hST (Set.mem_insert v S)⟩
    · simpa [hne] using hf ⟨t, ht⟩
  · rw [← hW]
    exact (set_or_span S).1 f fun x hx =>
      h0 x (hST (Set.mem_insert_of_mem v hx)) fun h => hvS (h ▸ hx)

/-- Drill `dev.lin.dual.annihilator.equations-of-a-subspace/zero-on-a-subspace`. For every subspace
`W ≠ V` of a vector space `V` of infinite dimension, over any field, there is a functional `f ≠ 0` that
is zero on `W`. The second part says the same for every dimension, and that `f` can be found by the
construction of the explanation (`stranger`): `v` is outside `W`, `S` is a basis of `W`, `T` is a basis
of `V` that contains `S` and `v`, and `f` is `1` at `v` and `0` at all other members of `T`. -/
theorem zero_on_a_subspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    (¬ FiniteDimensional K V → ∀ W : Submodule K V, W ≠ ⊤ →
      ∃ f : Dual K V, f ≠ 0 ∧ ∀ w ∈ W, f w = 0) ∧
    (∀ W : Submodule K V, W ≠ ⊤ →
      ∃ v ∉ W, ∃ S T : Set V, LinearIndepOn K id S ∧ span K S = W ∧ insert v S ⊆ T ∧
        LinearIndepOn K id T ∧ span K T = ⊤ ∧ ∃ f : Dual K V, f ≠ 0 ∧ f v = 1 ∧
          (∀ t ∈ T, t ≠ v → f t = 0) ∧ ∀ w ∈ W, f w = 0) := by
  rw [and_iff_right_of_imp]
  · intro W hW
    obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
      by_contra h
      push Not at h
      exact hW (eq_top_iff.2 fun x _ => h x)
    obtain ⟨S, -, h2, h3⟩ := exists_linearIndependent K (W : Set V)
    rw [span_eq] at h2
    have hS : LinearIndepOn K id S := h3
    obtain ⟨-, ⟨T, t1, t2, t3⟩, h⟩ := stranger hv hS h2
    obtain ⟨⟨f, f1, f2⟩, g⟩ := h T t1 t2 t3
    exact ⟨v, hv, S, T, hS, h2, t1, t2, t3, f, fun h0 => by simp [h0] at f1, f1, f2, g f f1 f2⟩
  · intro key _ W hW
    obtain ⟨v, -, S, T, -, -, -, -, -, f, f0, -, -, hf⟩ := key W hW
    exact ⟨f, f0, hf⟩

/-- A functional in the span of the coordinates of a basis is `0` at all but finitely many members of
the basis. -/
theorem coord_span {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (b : Basis ι K V)
    {f : Dual K V} (hf : f ∈ span K (Set.range b.coord)) : {i | f (b i) ≠ 0}.Finite := by
  classical
  induction hf using span_induction with
  | mem f h =>
    obtain ⟨j, rfl⟩ := h
    refine (Set.finite_singleton j).subset fun i hi => ?_
    by_contra hne
    exact hi (by simp [show i ≠ j from hne])
  | zero => simp
  | add f g _ _ h1 h2 =>
    refine (h1.union h2).subset fun i hi => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hi (by simp [hn.1, hn.2])
  | smul c f _ h =>
    refine h.subset fun i hi h0 => hi ?_
    simp [h0]

/-- The functional on the sequences with finitely many entries other than `0` that reads off the entry
at the place `n`. -/
def entry (K : Type*) [Field K] (n : ℕ) : Dual K (ℕ →₀ K) where
  toFun v := v n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The functional on the sequences with finitely many entries other than `0` that adds up all
entries. -/
noncomputable def total (K : Type*) [Field K] : Dual K (ℕ →₀ K) :=
  Finsupp.lsum K fun _ => LinearMap.id

/-- Drill `dev.lin.dual.annihilator.equations-of-a-subspace/common-zero`. The answer is no.
First part, the example of the explanation, over every field `K`: the sequences with finitely many
entries other than `0` form a space of infinite dimension; only `0` is a common zero of the functionals
in the span `F` of those that read off one entry; the sum of all entries is not in `F`, so `F ≠ V*`.
Second part: such an `F` exists in every space of infinite dimension.
Third part: in finite dimension every `F ≠ V*` has a common zero `v ≠ 0`. -/
theorem common_zero :
    (∀ (K : Type*) [Field K],
      let F : Submodule K (Dual K (ℕ →₀ K)) := span K (Set.range (entry K))
      ¬ FiniteDimensional K (ℕ →₀ K) ∧ (∀ v, (∀ f ∈ F, f v = 0) → v = 0) ∧
      (∀ v : ℕ →₀ K, total K v = ∑ n ∈ v.support, v n) ∧ total K ∉ F ∧ F ≠ ⊤) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V], ¬ FiniteDimensional K V →
      ∃ F : Submodule K (Dual K V), F ≠ ⊤ ∧ ¬ ∃ v : V, v ≠ 0 ∧ ∀ f ∈ F, f v = 0) ∧
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V], FiniteDimensional K V →
      ∀ F : Submodule K (Dual K V), F ≠ ⊤ → ∃ v : V, v ≠ 0 ∧ ∀ f ∈ F, f v = 0) := by
  refine ⟨fun K _ => ?_, fun K V _ _ _ hV => ?_, fun K V _ _ _ _ F hF => ?_⟩
  · intro F
    let b : Basis ℕ K (ℕ →₀ K) := Finsupp.basisSingleOne
    have hF : F = span K (Set.range b.coord) := by
      have : entry K = b.coord := by
        ext n v
        simp [b]
        rfl
      rw [← this]
    have ht : total K ∉ F := by
      rw [hF]
      intro h
      refine Set.infinite_univ ((coord_span b h).subset fun n _ => ?_)
      simp [b, total]
    refine ⟨fun h => ?_, fun v hv => ?_, fun v => by simp [total, Finsupp.sum], ht,
      fun h => ht (h ▸ mem_top)⟩
    · exact not_finite_iff_infinite.2 inferInstance (Module.Finite.finite_basis b)
    · ext n
      exact hv _ (subset_span ⟨n, rfl⟩)
  · let b := Basis.ofVectorSpace K V
    have hi : Infinite (Basis.ofVectorSpaceIndex K V) :=
      not_finite_iff_infinite.1 fun _ => hV (Module.Finite.of_basis b)
    refine ⟨span K (Set.range b.coord), fun h => ?_, ?_⟩
    · have h1 : b.constr K (fun _ => (1 : K)) ∈ span K (Set.range b.coord) := h ▸ mem_top
      refine Set.infinite_univ ((coord_span b h1).subset fun i _ => ?_)
      simp [Basis.constr_basis]
    · rintro ⟨v, hv, h⟩
      exact hv (b.ext_elem fun i => by simpa using h _ (subset_span ⟨i, rfl⟩))
  · by_contra h
    push Not at h
    apply hF
    have h0 : F.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      by_contra hne
      obtain ⟨f, hf, hfv⟩ := h v hne
      exact hfv ((mem_dualCoannihilator v).1 hv f hf)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := F), h0, dualAnnihilator_bot]

end Arche.Drills.Items.EquationsOfASubspace
