import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Tactic

/-!
# Simplicial abelian groups: normalised simplices and degenerate parts

Part (a) of `cat.simplicial.dold-kan`: `∂∂ = 0`, and each simplex is in exactly one way a sum of
simplices `η^* x_η` with `η` surjective and `x_η` normalised.
-/

universe u

open CategoryTheory Opposite
open scoped Simplicial

namespace Arche.Lessons.SimplicialSets.DoldKanSum

/-- Simplicial abelian groups. -/
abbrev SAb := SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u}

variable (A : SAb.{u}) {k l m n : ℕ}

/-- The group `A_n`. -/
abbrev Simp (n : ℕ) : Type u := A.obj (op ⦋n⦌)

/-- The homomorphism `α^* : A_n → A_m` of `α : [m] → [n]`. -/
def pull (α : ⦋m⦌ ⟶ ⦋n⦌) : Simp A n →+ Simp A m := (A.map α.op).hom

theorem pull_id (x : Simp A n) : pull A (𝟙 _) x = x := by simp [pull]

theorem pull_pull (α : ⦋l⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) (x : Simp A n) :
    pull A α (pull A β x) = pull A (α ≫ β) x := by simp [pull]

/-- The face `d_i`. -/
abbrev d (i : Fin (n + 2)) : Simp A (n + 1) →+ Simp A n := pull A (SimplexCategory.δ i)

/-- The degeneracy `s_i`. -/
abbrev s (i : Fin (n + 1)) : Simp A n →+ Simp A (n + 1) := pull A (SimplexCategory.σ i)

theorem d_d {i j : Fin (n + 2)} (h : i ≤ j) (x : Simp A (n + 2)) :
    d A i (d A j.succ x) = d A j (d A i.castSucc x) := by
  rw [pull_pull, pull_pull, SimplexCategory.δ_comp_δ h]

/-- `N_n(A) = {x : d_0 x = ⋯ = d_{n-1} x = 0}`. -/
def N : ∀ n : ℕ, AddSubgroup (Simp A n)
  | 0 => ⊤
  | n + 1 => ⨅ i : Fin (n + 1), (d A i.castSucc).ker

theorem mem_N {x : Simp A (n + 1)} : x ∈ N A (n + 1) ↔ ∀ i : Fin (n + 1), d A i.castSucc x = 0 := by
  simp [N, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

/-! ### Step 1: injective maps -/

variable {A}

/-- If `μ` omits some `i < m`, then `μ^* x = ν^* d_i x = 0` for `x ∈ N_m(A)`. -/
theorem pull_eq_zero {x : Simp A m} (hx : x ∈ N A m) (μ : ⦋k⦌ ⟶ ⦋m⦌) (i : Fin (m + 1))
    (hi : i ≠ Fin.last m) (hμ : ∀ j, μ.toOrderHom j ≠ i) : pull A μ x = 0 := by
  cases m with
  | zero => exact absurd (Subsingleton.elim (α := Fin 1) _ _) hi
  | succ m =>
    obtain ⟨ν, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' μ i hμ
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    have h0 := (mem_N A).1 hx i
    rw [← pull_pull]
    exact (congrArg _ h0).trans (map_zero _)

/-- `∂ x = d_m x` lies in `N_{m-1}(A)`. -/
theorem last_mem {x : Simp A (n + 1)} (hx : x ∈ N A (n + 1)) : d A (Fin.last (n + 1)) x ∈ N A n := by
  cases n with
  | zero => trivial
  | succ n =>
    refine (mem_N A).2 fun i => ?_
    -- `d_i d_m x = d_{m-1} d_i x = 0`, also for `i = m - 1`
    have h := d_d A (Fin.le_last i.castSucc) x
    rw [Fin.succ_last] at h
    rw [h, (mem_N A).1 hx i.castSucc, map_zero]

/-- `∂ ∂ x = 0`. -/
theorem last_last {x : Simp A (n + 2)} (hx : x ∈ N A (n + 2)) :
    d A (Fin.last (n + 1)) (d A (Fin.last (n + 2)) x) = 0 := by
  have h := d_d A (le_refl (Fin.last (n + 1))) x
  rw [Fin.succ_last] at h
  rw [h, (mem_N A).1 hx (Fin.last (n + 1)), map_zero]

variable (A) in
/-- The boundary `∂ = d_{n+1} : N_{n+1}(A) → N_n(A)`. -/
def boundary (n : ℕ) : N A (n + 1) →+ N A n :=
  ((d A (Fin.last (n + 1))).comp (N A (n + 1)).subtype).codRestrict (N A n) fun x => last_mem x.2

theorem boundary_boundary (n : ℕ) (x : N A (n + 2)) : boundary A n (boundary A (n + 1) x) = 0 :=
  Subtype.ext (last_last x.2)

/-! ### Surjective maps -/

/-- A surjective map `η : [n] → [m]` in `Δ`, for some `m`. -/
structure Surj (n : ℕ) where
  /-- the number `m` -/
  m : ℕ
  /-- the map -/
  η : ⦋n⦌ ⟶ ⦋m⦌
  surj : Function.Surjective η.toOrderHom

theorem Surj.le (e : Surj n) : e.m ≤ n := by
  have := Fintype.card_le_of_surjective _ e.surj
  simpa using this

instance : Finite (Surj n) := by
  refine Finite.of_injective (β := Σ m : Fin (n + 1), (Fin (n + 1) → Fin (m.val + 1)))
    (fun e => ⟨⟨e.m, Nat.lt_succ_of_le e.le⟩, e.η.toOrderHom⟩) ?_
  rintro ⟨m, η, h⟩ ⟨m', η', h'⟩ he
  simp only [Sigma.mk.injEq, Fin.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  obtain rfl : η = η' := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (eq_of_heq he))
  rfl

noncomputable instance : Fintype (Surj n) := Fintype.ofFinite _
noncomputable instance : DecidableEq (Surj n) := Classical.decEq _

/-- The identity as a surjective map. -/
def Surj.id (n : ℕ) : Surj n := ⟨n, 𝟙 _, Function.surjective_id⟩

/-- A surjective map after a degeneracy. -/
def Surj.after (e : Surj n) (j : Fin (n + 1)) : Surj (n + 1) :=
  ⟨e.m, SimplexCategory.σ j ≫ e.η, e.surj.comp
    (SimplexCategory.epi_iff_surjective.1 (inferInstanceAs (Epi (SimplexCategory.σ j))))⟩

/-! ### Step 2: existence -/

/-- The sum `∑_η η^* x_η`. -/
noncomputable def total (x : ∀ e : Surj n, N A e.m) : Simp A n := ∑ e, pull A e.η (x e)

/-- The simplices that are such sums. -/
def IsSum (x : Simp A n) : Prop := ∃ y : ∀ e : Surj n, N A e.m, x = total y

/-- A sum with one term. -/
theorem total_single (e : Surj n) (z : N A e.m) : total (Pi.single e z) = pull A e.η z := by
  rw [total, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

theorem isSum_pull (e : Surj n) (z : N A e.m) : IsSum (pull A e.η z) :=
  ⟨Pi.single e z, (total_single e z).symm⟩

theorem IsSum.add {x y : Simp A n} (hx : IsSum x) (hy : IsSum y) : IsSum (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by simp [total, Finset.sum_add_distrib]⟩

theorem isSum_zero : IsSum (0 : Simp A n) := ⟨0, by simp [total]⟩

theorem isSum_sum {ι : Type*} (t : Finset ι) (f : ι → Simp A n) (h : ∀ i ∈ t, IsSum (f i)) :
    IsSum (∑ i ∈ t, f i) :=
  Finset.sum_induction f IsSum (fun _ _ => IsSum.add) isSum_zero h

/-- A normalised simplex is a sum with the one term `η = id`. -/
theorem isSum_of_mem {x : Simp A n} (hx : x ∈ N A n) : IsSum x := by
  have h := isSum_pull (Surj.id n) ⟨x, hx⟩
  rwa [show pull A (Surj.id n).η x = x from pull_id A x] at h

/-- `s_j y` is a sum if `y` is one. -/
theorem IsSum.degenerate {y : Simp A n} (hy : IsSum y) (j : Fin (n + 1)) : IsSum (s A j y) := by
  obtain ⟨z, rfl⟩ := hy
  rw [total, map_sum]
  refine isSum_sum _ _ fun e _ => ?_
  rw [pull_pull]
  exact isSum_pull (e.after j) (z e)

/-- One step: if `d_i x = 0` for `i < j`, then `x' = x - s_j d_j x` has `d_i x' = 0` for `i ≤ j`. -/
theorem split_face {x : Simp A (n + 1)} (j : Fin (n + 1))
    (hx : ∀ i : Fin (n + 1), i < j → d A i.castSucc x = 0) (i : Fin (n + 1)) (hi : i ≤ j) :
    d A i.castSucc (x - s A j (d A j.castSucc x)) = 0 := by
  rw [map_sub]
  rcases hi.eq_or_lt with rfl | hlt
  · rw [pull_pull, SimplexCategory.δ_comp_σ_self, pull_id, sub_self]
  · cases n with
    | zero => exact absurd hlt (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl _)
    | succ n =>
      -- `d_i s_j d_j x = s_{j-1} d_i d_j x = s_{j-1} d_{j-1} d_i x = 0`
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt hlt)
      obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i'.castSucc = i :=
        Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hlt)
      have hij : i ≤ j := Fin.castSucc_lt_succ_iff.1 hlt
      have h1 : d A i.castSucc.castSucc (s A j.succ (d A j.succ.castSucc x)) =
          s A j (d A i.castSucc (d A j.succ.castSucc x)) := by
        rw [pull_pull, SimplexCategory.δ_comp_σ_of_le (Fin.castSucc_le_castSucc_iff.2 hij),
          ← pull_pull]
      have h2 : d A i.castSucc (d A j.succ.castSucc x) =
          d A j.castSucc (d A i.castSucc.castSucc x) :=
        d_d A (i := i.castSucc) (j := j.castSucc) (Fin.castSucc_le_castSucc_iff.2 hij) x
      rw [h1, h2, hx i.castSucc hlt, map_zero, map_zero, sub_zero]

/-- Each `x ∈ A_n` is a sum `∑_η η^* x_η` with normalised `x_η`. -/
theorem exists_sum (x : Simp A n) : IsSum x := by
  induction n with
  | zero => exact isSum_of_mem trivial
  | succ n ih =>
    -- `t` further steps are needed
    suffices h : ∀ (t : ℕ) (x : Simp A (n + 1)),
        (∀ i : Fin (n + 1), i.val + t < n + 1 → d A i.castSucc x = 0) → IsSum x from
      h (n + 1) x fun i hi => absurd hi (by omega)
    intro t
    induction t with
    | zero => exact fun x hx => isSum_of_mem ((mem_N A).2 fun i => hx i i.isLt)
    | succ t iht =>
      intro x hx
      by_cases ht : t < n + 1
      · let j : Fin (n + 1) := ⟨n - t, by omega⟩
        have h := split_face (x := x) j fun i hi => hx i (by
          have : i.val < n - t := hi
          omega)
        have h' := iht (x - s A j (d A j.castSucc x)) fun i hi =>
          h i (Fin.le_def.2 (show i.val ≤ n - t by omega))
        have := h'.add ((ih (d A j.castSucc x)).degenerate j)
        rwa [sub_add_cancel] at this
      · exact iht x fun i hi => absurd hi (by omega)

/-! ### Step 3: uniqueness -/

theorem exists_top (e : Surj n) (j : Fin (e.m + 1)) :
    ∃ i, IsGreatest {i | e.η.toOrderHom i = j} i := by
  obtain ⟨i, hi, h⟩ := Set.exists_max_image {i | e.η.toOrderHom i = j} id (Set.toFinite _) (e.surj j)
  exact ⟨i, hi, h⟩

/-- The map `δ : [m] → [n]` with `δ(j) = max η⁻¹(j)`. -/
noncomputable def top (e : Surj n) (j : Fin (e.m + 1)) : Fin (n + 1) := (exists_top e j).choose

theorem η_top (e : Surj n) (j : Fin (e.m + 1)) : e.η.toOrderHom (top e j) = j :=
  (exists_top e j).choose_spec.1

theorem le_top (e : Surj n) {i : Fin (n + 1)} {j : Fin (e.m + 1)} (h : e.η.toOrderHom i = j) :
    i ≤ top e j := (exists_top e j).choose_spec.2 h

theorem top_mono (e : Surj n) : Monotone (top e) := by
  intro j j' h
  by_contra hlt
  rw [not_le] at hlt
  have h1 := e.η.toOrderHom.monotone hlt.le
  rw [η_top, η_top] at h1
  rw [le_antisymm h h1] at hlt
  exact lt_irrefl _ hlt

/-- `δ` as a map in `Δ`. -/
noncomputable def sect (e : Surj n) : ⦋e.m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨top e, top_mono e⟩

theorem sect_η (e : Surj n) : sect e ≫ e.η = 𝟙 _ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (η_top e)))

theorem η_last (e : Surj n) : e.η.toOrderHom (Fin.last n) = Fin.last e.m := by
  obtain ⟨i, hi⟩ := e.surj (Fin.last e.m)
  exact le_antisymm (Fin.le_last _) (hi ▸ e.η.toOrderHom.monotone (Fin.le_last i))

/-- `δ(m) = n`. -/
theorem top_last (e : Surj n) : top e (Fin.last e.m) = Fin.last n :=
  le_antisymm (Fin.le_last _) (le_top e (η_last e))

/-- `η(i) ≤ j` means `i ≤ max η⁻¹(j)`, so these numbers determine `η`. -/
theorem η_le_iff (e : Surj n) (i : Fin (n + 1)) (j : Fin (e.m + 1)) :
    e.η.toOrderHom i ≤ j ↔ i ≤ top e j :=
  ⟨fun h => (le_top e rfl).trans (top_mono e h), fun h => η_top e j ▸ e.η.toOrderHom.monotone h⟩

/-- A sum `∑_η η^* x_η` that is `0` has only terms with `x_η = 0`. -/
theorem eq_zero_of_total (x : ∀ e : Surj n, N A e.m) (hx : total x = 0) : ∀ e, x e = 0 := by
  classical
  by_contra hne
  push Not at hne
  -- the smallest `m`, and then the largest `∑_j max η⁻¹(j)`
  let P : Finset (Surj n) := Finset.univ.filter fun e => x e ≠ 0
  obtain ⟨e₀, he₀, hmin⟩ := P.exists_min_image Surj.m ⟨hne.choose, by simp [P, hne.choose_spec]⟩
  obtain ⟨e, he, hmax⟩ := (P.filter fun e => e.m = e₀.m).exists_max_image
    (fun e => ∑ j, (top e j).val) ⟨e₀, by simp [he₀]⟩
  obtain ⟨heP, hem⟩ := Finset.mem_filter.1 he
  have hxe : x e ≠ 0 := (Finset.mem_filter.1 heP).2
  -- apply `δ^*`
  have key : ∀ f : Surj n, f ≠ e → pull A (sect e) (pull A f.η (x f)) = 0 := by
    intro f hf
    by_cases hxf : x f = 0
    · rw [hxf]; simp
    have hfP : f ∈ P := by simp [P, hxf]
    rw [pull_pull]
    by_cases hs : Function.Surjective (sect e ≫ f.η).toOrderHom
    · -- then `k = m`, `θδ = id` and `θ = η`
      exfalso
      have hle : f.m ≤ e.m := by simpa using Fintype.card_le_of_surjective _ hs
      have hfm : f.m = e.m := le_antisymm hle (hem ▸ hmin f hfP)
      have hsum := hmax f (Finset.mem_filter.2 ⟨hfP, hfm.trans hem⟩)
      obtain ⟨m, η, surj⟩ := e
      obtain ⟨k, θ, surj'⟩ := f
      obtain rfl : k = m := hfm
      have : Epi (sect ⟨k, η, surj⟩ ≫ θ) := SimplexCategory.epi_iff_surjective.2 hs
      have hid : sect ⟨k, η, surj⟩ ≫ θ = 𝟙 _ := SimplexCategory.eq_id_of_epi _
      have hge : ∀ j, top ⟨k, η, surj⟩ j ≤ top ⟨k, θ, surj'⟩ j := fun j =>
        le_top ⟨k, θ, surj'⟩ (congrArg (fun φ => φ.toOrderHom j) hid)
      have heq : ∀ j, top ⟨k, η, surj⟩ j = top ⟨k, θ, surj'⟩ j := fun j =>
        Fin.ext ((Finset.sum_eq_sum_iff_of_le fun j _ => Fin.le_def.1 (hge j)).1
          (le_antisymm (Finset.sum_le_sum fun j _ => Fin.le_def.1 (hge j)) hsum) j
            (Finset.mem_univ j))
      apply hf
      congr 1
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      refine eq_of_forall_ge_iff fun j => ?_
      rw [η_le_iff ⟨k, θ, surj'⟩, η_le_iff ⟨k, η, surj⟩, heq]
    · -- the image contains `k` and omits another number
      simp only [Function.Surjective, not_forall, not_exists] at hs
      obtain ⟨i, hi⟩ := hs
      refine pull_eq_zero (x f).2 _ i ?_ hi
      rintro rfl
      refine hi (Fin.last _) ?_
      change f.η.toOrderHom (top e (Fin.last e.m)) = _
      rw [top_last, η_last]
  have h := congrArg (pull A (sect e)) hx
  rw [total, map_sum, Finset.sum_eq_single e (fun f _ => key f) (by simp), pull_pull, sect_η,
    pull_id, map_zero] at h
  exact hxe (Subtype.ext h)

theorem total_injective : Function.Injective (total (A := A) (n := n)) := by
  intro x y h
  have hs : total (x - y) = 0 := by
    have : total (x - y) = total x - total y := by simp [total, Finset.sum_sub_distrib]
    rw [this, h, sub_self]
  funext e
  exact sub_eq_zero.1 (eq_zero_of_total _ hs e)

/-- `cat.simplicial.dold-kan`, part (a): `∂` maps `N_{n+1}(A)` to `N_n(A)` and `∂∂ = 0`, and each
`x ∈ A_n` can be written in exactly one way as `∑_η η^* x_η`, where `η` runs over the surjective maps
`[n] → [m]`, `m ≤ n`, and `x_η ∈ N_m(A)`. -/
theorem partA (A : SAb.{u}) (n : ℕ) :
    (∀ x : N A (n + 2), boundary A n (boundary A (n + 1) x) = 0) ∧
      ∀ x : Simp A n, ∃! y : ∀ e : Surj n, N A e.m, x = ∑ e, pull A e.η (y e) := by
  refine ⟨boundary_boundary n, fun x => ?_⟩
  obtain ⟨y, hy⟩ := exists_sum x
  exact ⟨y, hy, fun z hz => total_injective (hz.symm.trans hy)⟩

end Arche.Lessons.SimplicialSets.DoldKanSum
