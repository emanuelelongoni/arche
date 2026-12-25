import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Order.Hom.PowersetCard

set_option autoImplicit false

namespace Arche.Developments.TwentySevenTerms.Claim7

open Module

/-!
Certificate for the claim `m7` of `dev.lin.det.unique.twenty-seven-terms`, stated in the problem
"Fewer vectors than the dimension".

An increasing list `i_1 < ... < i_k` of numbers from 1 to `n` is an order embedding `Fin k ↪o Fin n`
(with the numbers written from 0 to `n - 1`). A trilinear map takes a list `v : Fin 3 → V`.
-/

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n k : ℕ}

/-- The determinant of the rows `I` of the `n` by `k` matrix of coordinates of `k` vectors. -/
noncomputable def minor (b : Basis (Fin n) ℝ V) (I : Fin k ↪o Fin n) : V [⋀^Fin k]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun r => b.coord (I r))

open scoped Classical in
/-- This determinant is 1 at the basis vectors of its own list and 0 at every other list. -/
theorem minor_apply (b : Basis (Fin n) ℝ V) (I J : Fin k ↪o Fin n) :
    minor b I (fun r => b (J r)) = if I = J then 1 else 0 := by
  have entry : minor b I (fun r => b (J r)) =
      (Matrix.of fun c r => if J c = I r then (1 : ℝ) else 0).det := by
    refine congrArg Matrix.det ?_
    ext c r
    simp [Finsupp.single_apply, eq_comm]
  rw [entry]
  split_ifs with h
  · subst h
    rw [← Matrix.det_one (n := Fin k)]
    congr 1
    ext c r
    simp [Matrix.one_apply]
  · -- some index of `I` does not occur in `J`, and its row is 0
    obtain ⟨r, hr⟩ : ∃ r, ∀ c, J c ≠ I r := by
      by_contra! all
      apply h
      have sub : Finset.univ.map I.toEmbedding ⊆ Finset.univ.map J.toEmbedding := by
        intro x hx
        obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨c, hc⟩ := all r
        exact Finset.mem_map.2 ⟨c, Finset.mem_univ c, hc⟩
      have same := Finset.eq_of_subset_of_card_le sub (by simp)
      apply Set.powersetCard.ofFinEmbEquiv.injective
      exact Subtype.ext same
    exact Matrix.det_eq_zero_of_column_eq_zero r fun c => by simp [hr c]

/-- One alternating map for each choice of the values at the increasing lists. -/
theorem existsUnique_alternating (b : Basis (Fin n) ℝ V) (c : (Fin k ↪o Fin n) → ℝ) :
    ∃! f : V [⋀^Fin k]→ₗ[ℝ] ℝ, ∀ I : Fin k ↪o Fin n, f (fun r => b (I r)) = c I := by
  classical
  refine ⟨∑ I, c I • minor b I, fun J => ?_, fun f hf => ?_⟩
  · have : (∑ I, c I • minor b I) (fun r => b (J r)) =
        ∑ I, c I * minor b I (fun r => b (J r)) := by
      simp [sum_apply]
    rw [this]
    simp [minor_apply]
  · have uniq : ∀ f g : V [⋀^Fin k]→ₗ[ℝ] ℝ,
        (∀ I : Fin k ↪o Fin n, f (fun r => b (I r)) = g (fun r => b (I r))) → f = g := by
      intro f g h
      refine Basis.ext_alternating b fun v hv => ?_
      -- put the indices in increasing order
      have mono : StrictMono (v ∘ Tuple.sort v) :=
        (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
      have at_sorted := h (OrderEmbedding.ofStrictMono _ mono)
      have hf := f.map_perm (fun r => b (v r)) (Tuple.sort v)
      have hg := g.map_perm (fun r => b (v r)) (Tuple.sort v)
      have both : Equiv.Perm.sign (Tuple.sort v) • f (fun r => b (v r)) =
          Equiv.Perm.sign (Tuple.sort v) • g (fun r => b (v r)) := by
        rw [← hf, ← hg]; exact at_sorted
      exact smul_left_cancel _ both
    refine uniq _ _ fun J => ?_
    have : (∑ I, c I • minor b I) (fun r => b (J r)) =
        ∑ I, c I * minor b I (fun r => b (J r)) := by
      simp [sum_apply]
    rw [this, hf]
    simp [minor_apply]

/-- The maps, linear in each of `k` vectors, that do not change when the vectors are permuted. -/
def symmetric (V : Type*) [AddCommGroup V] [Module ℝ V] (k : ℕ) :
    Submodule ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => V) ℝ) where
  carrier := {f | ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V), f (v ∘ σ) = f v}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg σ v => by
    change f _ + g _ = f _ + g _
    rw [hf, hg]
  smul_mem' := fun c f hf σ v => by
    change c * f _ = c * f _
    rw [hf]

/-- The product of one coordinate of each vector: the coordinate `x r` of the vector `v r`. -/
noncomputable def coords (b : Basis (Fin n) ℝ V) (x : Fin k → Fin n) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => V) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap fun r => b.coord (x r)

theorem coords_apply (b : Basis (Fin n) ℝ V) (x y : Fin k → Fin n) :
    coords b x (b ∘ y) = if x = y then 1 else 0 := by
  have : coords b x (b ∘ y) = ∏ r, if y r = x r then (1 : ℝ) else 0 := by
    simp [coords, Finsupp.single_apply, eq_comm]
  rw [this]
  split_ifs with h
  · subst h; simp
  · obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right fun e => hr e.symm)

/-- The values at the lists of basis vectors can be chosen freely. -/
theorem exists_values (b : Basis (Fin n) ℝ V) (g : (Fin k → Fin n) → ℝ) :
    ∃ f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => V) ℝ, ∀ y, f (b ∘ y) = g y := by
  refine ⟨∑ x, g x • coords b x, fun y => ?_⟩
  have : (∑ x, g x • coords b x) (b ∘ y) = ∑ x, g x * coords b x (b ∘ y) := by
    simp [sum_apply]
  rw [this]
  simp [coords_apply]

/-- A symmetric map is known from its values at the lists `i_1 ≤ ... ≤ i_k`. -/
noncomputable def values (b : Basis (Fin n) ℝ V) :
    symmetric V k →ₗ[ℝ] ({x : Fin k → Fin n // Monotone x} → ℝ) where
  toFun f x := f.1 (b ∘ x.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Those values decide a symmetric map, and they can be chosen freely. -/
theorem values_bijective (b : Basis (Fin n) ℝ V) :
    Function.Bijective (values (k := k) b) := by
  constructor
  · intro f g h
    refine Subtype.ext (Basis.ext_multilinear (fun _ => b) fun x => ?_)
    have hx : f.1 (b ∘ (x ∘ Tuple.sort x)) = g.1 (b ∘ (x ∘ Tuple.sort x)) :=
      congrFun h ⟨_, Tuple.monotone_sort x⟩
    rw [← Function.comp_assoc, f.2, g.2] at hx
    exact hx
  · intro c
    obtain ⟨f, hf⟩ := exists_values b fun x : Fin k → Fin n =>
      c ⟨x ∘ Tuple.sort x, Tuple.monotone_sort x⟩
    refine ⟨⟨f, fun σ v => ?_⟩, ?_⟩
    · have same : f.domDomCongr σ = f := by
        refine Basis.ext_multilinear (fun _ => b) fun x => ?_
        change f (b ∘ (x ∘ σ)) = f (b ∘ x)
        rw [hf, hf]
        congr 2
        exact Tuple.comp_perm_comp_sort_eq_comp_sort
      exact DFunLike.congr_fun same v
    · funext x
      change f (b ∘ x.1) = c x
      rw [hf]
      congr 1
      refine Subtype.ext ?_
      change x.1 ∘ Tuple.sort x.1 = x.1
      rw [Tuple.sort_eq_refl_iff_monotone.2 x.2]
      rfl

/-- The claim `m7`. -/
theorem certificate :
    ∀ (V : Type*) [AddCommGroup V] [Module ℝ V],
    -- `k` vectors: the values at the increasing lists decide the map and can be chosen freely
    (∀ (n k : ℕ) (b : Basis (Fin n) ℝ V), k ≤ n → ∀ c : (Fin k ↪o Fin n) → ℝ,
      ∃! f : V [⋀^Fin k]→ₗ[ℝ] ℝ, ∀ I : Fin k ↪o Fin n, f (fun r => b (I r)) = c I) ∧
    -- the number of increasing lists
    ((∀ n k : ℕ, Nat.card (Fin k ↪o Fin n) = n.choose k) ∧ Nat.choose 3 2 = 3) ∧
    -- bilinear maps: alternating plus symmetric (no basis is needed)
    (∀ f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, ∃ g h : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
      f = g + h ∧ (∀ v, g v v = 0) ∧ ∀ v w, h v w = h w v) ∧
    -- three vectors in dimension 3
    (Basis (Fin 3) ℝ V →
      finrank ℝ (MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 => V) ℝ) = 27 ∧
      finrank ℝ (V [⋀^Fin 3]→ₗ[ℝ] ℝ) = 1 ∧
      finrank ℝ (symmetric V 3) = 10 ∧
      ∃ t : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 => V) ℝ,
        ¬ ∃ (a : V [⋀^Fin 3]→ₗ[ℝ] ℝ) (s : symmetric V 3), ∀ v, t v = a v + s.1 v) := by
  intro V _ _
  refine ⟨fun n k b _ c => existsUnique_alternating b c, ⟨fun n k => ?_, rfl⟩, fun f => ?_,
    fun b => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Nat.card_congr Set.powersetCard.ofFinEmbEquiv, Set.powersetCard.card, Nat.card_fin]
  · refine ⟨(1 / 2 : ℝ) • (f - f.flip), (1 / 2 : ℝ) • (f + f.flip), ?_, fun v => ?_, fun v w => ?_⟩
    · ext v w; simp; ring
    · simp
    · simp [add_comm]
  · rw [finrank_eq_card_basis (Basis.multilinearMap (fun _ : Fin 3 => b) (Basis.singleton Unit ℝ))]
    simp
  · refine finrank_eq_one b.det b.det_ne_zero fun f => ⟨f b, (f.eq_smul_basis_det b).symm⟩
  · rw [(LinearEquiv.ofBijective _ (values_bijective (k := 3) b)).finrank_eq, finrank_fintype_fun_eq_card]
    decide
  · refine ⟨coords b ![0, 0, 1], ?_⟩
    rintro ⟨a, s, h⟩
    have h1 := h (b ∘ ![0, 0, 1])
    have h2 := h (b ∘ ![0, 1, 0])
    have move : s.1 (b ∘ ![0, 1, 0]) = s.1 (b ∘ ![0, 0, 1]) := by
      rw [← s.2 (Equiv.swap 1 2) (b ∘ ![0, 0, 1])]
      congr 1
      funext r; fin_cases r <;> rfl
    rw [coords_apply, a.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)] at h1
    rw [coords_apply, a.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide), move, ← h1] at h2
    simp at h2

end Arche.Developments.TwentySevenTerms.Claim7
