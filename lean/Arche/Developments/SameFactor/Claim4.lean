import Mathlib.LinearAlgebra.Alternating.Basic

set_option autoImplicit false

namespace Arche.Developments.SameFactor.Claim4

open Function Finset

/-!
Certificate for the claim `m4` of `dev.lin.det.maps.same-factor`, stated in the section
"One vector at a time": the volume of the moved vectors, and the function `f'`.
-/

variable {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
  {n : ℕ}

/-- The function `f'`: the sum over `i` of `f` with `T` applied at the place `i` only. It is built
as a sum of multilinear maps, so it is multilinear. -/
def deriv (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => V) N) (T : V →ₗ[R] V) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => V) N :=
  ∑ i, f.compLinearMap fun j => if j = i then T else LinearMap.id

/-- The value of `f'` in the words of the reading. -/
theorem deriv_apply (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => V) N) (T : V →ₗ[R] V)
    (v : Fin n → V) : deriv f T v = ∑ i, f (update v i (T (v i))) := by
  rw [deriv, sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [MultilinearMap.compLinearMap_apply]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The volume of the moved vectors, sorted by the powers of `t`. The coefficient at `t ^ k` is the
sum over the sets `s` of `k` places at which `T` is applied. -/
theorem expansion (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => V) N) (T : V →ₗ[R] V)
    (v : Fin n → V) (t : R) :
    f (fun i => v i + t • T (v i)) = f v + t • deriv f T v +
      ∑ k ∈ Icc 2 n, t ^ k • ∑ s : Finset (Fin n) with #s = k,
        f (s.piecewise (fun i => T (v i)) v) := by
  have h := f.map_add_eq_map_add_linearDeriv_add v (fun i => t • T (v i))
  have e : (fun i => v i + t • T (v i)) = v + fun i => t • T (v i) := rfl
  rw [e, h]
  congr 1
  · rw [MultilinearMap.linearDeriv_apply, deriv_apply, smul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp
  · have maps : ∀ s ∈ (univ.filter fun s : Finset (Fin n) => 2 ≤ #s), #s ∈ Icc 2 n := by
      intro s hs
      rw [mem_filter] at hs
      exact mem_Icc.2 ⟨hs.2, by simpa using card_le_univ s⟩
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun k hk => ?_
    rw [smul_sum, filter_filter]
    refine sum_congr (filter_congr fun s _ => ?_) fun s hs => ?_
    · exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_Icc.1 hk).1, h⟩⟩
    · have hs' : #s = k := (mem_filter.1 hs).2
      have := f.map_piecewise_smul (fun _ => t) (s.piecewise (fun i => T (v i)) v) s
      rw [prod_const, hs'] at this
      rw [← RingHom.id_apply (t ^ k), map_pow, ← this]
      congr 1
      funext i
      by_cases hi : i ∈ s <;> simp [hi]

/-- If `f` is `0` whenever two of the vectors are equal, then so is `f'`. -/
theorem deriv_eq_zero (f : V [⋀^Fin n]→ₗ[R] N) (T : V →ₗ[R] V) (v : Fin n → V) (i j : Fin n)
    (hv : v i = v j) (hij : i ≠ j) : deriv f.toMultilinearMap T v = 0 := by
  rw [deriv_apply]
  -- only the places `i` and `j` count
  rw [← sum_subset (subset_univ {i, j}), sum_pair hij]
  · -- the two summands differ by an exchange
    have e : update v j (T (v j)) = update v i (T (v i)) ∘ Equiv.swap i j := by
      funext l
      by_cases hi : l = i
      · subst hi; simp [hij, hij.symm, hv]
      · by_cases hj : l = j
        · subst hj; simp [hv]
        · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
    change f _ + f _ = 0
    rw [e, f.map_swap _ hij, add_neg_cancel]
  · intro l _ hl
    simp only [mem_insert, mem_singleton, not_or] at hl
    refine f.map_eq_zero_of_eq _ (i := i) (j := j) ?_ hij
    rw [update_of_ne (Ne.symm hl.1), update_of_ne (Ne.symm hl.2), hv]

/-- The claim `m4`. The values of `f` lie in any module `N`. -/
theorem certificate (T : V →ₗ[R] V) :
    (∀ f : MultilinearMap (RingHom.id R) (fun _ : Fin n => V) N,
      -- `f'` is a multilinear map
      ∃ f' : MultilinearMap (RingHom.id R) (fun _ : Fin n => V) N,
        -- it is the sum over `i` of `f` with `T` applied at the place `i` only
        (∀ v, f' v = ∑ i, f (update v i (T (v i)))) ∧
        -- the expansion, with elements `r k` that do not depend on `t`
        (∀ v, ∃ r : ℕ → N, ∀ t : R,
          f (fun i => v i + t • T (v i)) = f v + t • f' v + ∑ k ∈ Icc 2 n, t ^ k • r k) ∧
        -- if `f` is `0` whenever two of the vectors are equal, then so is `f'`
        ((∀ (v : Fin n → V) (i j : Fin n), v i = v j → i ≠ j → f v = 0) →
          ∀ (v : Fin n → V) (i j : Fin n), v i = v j → i ≠ j → f' v = 0)) := by
  intro f
  refine ⟨deriv f T, deriv_apply f T, fun v => ⟨_, expansion f T v⟩, fun hf => ?_⟩
  exact deriv_eq_zero { f with map_eq_zero_of_eq' := hf } T

end Arche.Developments.SameFactor.Claim4
