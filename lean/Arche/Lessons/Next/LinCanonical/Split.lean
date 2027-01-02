import Arche.Lessons.First.L2Annihilate.Vector
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A largest cyclic piece of an operator has an invariant complement, and so the space falls into
cyclic pieces whose polynomials divide each other. -/

set_option autoImplicit false

namespace Arche.Lessons.Next.LinCanonical.Split
open Module Polynomial
open Arche.Lessons.First.L2Annihilate.Equation Arche.Lessons.First.L2Annihilate.Vector

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The cyclic subspace of `v`, spanned by `v, Tv, T²v, …` -/
def cyc (T : End K V) (v : V) : Submodule K V := Submodule.span K (Set.range fun i : ℕ => (T ^ i) v)

/-- The cyclic subspace consists of the vectors `g(T)v`. -/
lemma mem_cyc {T : End K V} {v x : V} : x ∈ cyc T v ↔ ∃ g : K[X], aeval T g v = x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨X ^ i, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, rfl⟩ := hx; obtain ⟨h, rfl⟩ := hy
      exact ⟨g + h, by rw [map_add, LinearMap.add_apply]⟩
    | smul a x _ hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨a • g, by rw [map_smul, LinearMap.smul_apply]⟩
  · rintro ⟨g, rfl⟩
    rw [aeval_eq_sum_range, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- A linear function on a polynomial of degree less than `d` in `T`. -/
lemma expand (T : End K V) (φ : V →ₗ[K] K) {d : ℕ} {r : K[X]} (hr : r.natDegree < d) (x : V) :
    φ (aeval T r x) = ∑ j ∈ Finset.range d, r.coeff j * φ ((T ^ j) x) := by
  rw [aeval_eq_sum_range' hr, LinearMap.sum_apply, map_sum]
  simp

/-- Step 1. A linear function that is `0` on the chain except at its last member. -/
lemma sees {T : End K V} {v : V} {m : K[X]} (hv : VectorMinimal T v m) :
    ∃ φ : V →ₗ[K] K, ∀ j < m.natDegree,
      φ ((T ^ j) v) = if j = m.natDegree - 1 then 1 else 0 := by
  have li := independent hv
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Basis.span li).constr K
    (fun i : Fin m.natDegree => if (i : ℕ) = m.natDegree - 1 then (1 : K) else 0))
  refine ⟨φ, fun j hj => ?_⟩
  have := LinearMap.congr_fun hφ (Basis.span li ⟨j, hj⟩)
  rw [Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply] at this
  exact this

/-- The vectors whose whole path is invisible to `φ`. -/
def invisible (T : End K V) (φ : V →ₗ[K] K) : Submodule K V where
  carrier := {x | ∀ j : ℕ, φ ((T ^ j) x) = 0}
  zero_mem' := by simp
  add_mem' := fun hx hy j => by rw [map_add, map_add, hx j, hy j, add_zero]
  smul_mem' := fun a x hx j => by rw [map_smul, map_smul, hx j, smul_zero]

/-- Step 2. The path of `Tx` is a part of the path of `x`. -/
lemma invisible_invariant (T : End K V) (φ : V →ₗ[K] K) {x : V} (hx : x ∈ invisible T φ) :
    T x ∈ invisible T φ := fun j => by
  have := hx (j + 1)
  rwa [pow_succ, mul_apply_eq_comp] at this

/-- Step 2. The first `d` conditions imply all others, and `d` conditions cost at most `d`
dimensions. -/
lemma invisible_dimension [FiniteDimensional K V] {T : End K V} {m : K[X]} (hm : IsMinimal T m)
    (hd : 0 < m.natDegree) (φ : V →ₗ[K] K) :
    finrank K V ≤ m.natDegree + finrank K (invisible T φ) := by
  let F : V →ₗ[K] (Fin m.natDegree → K) := LinearMap.pi fun j => φ ∘ₗ (T ^ (j : ℕ))
  have ker : LinearMap.ker F = invisible T φ := by
    ext x
    rw [LinearMap.mem_ker, funext_iff]
    refine ⟨fun h j => ?_, fun h j => h j⟩
    have same : (T ^ j) x = aeval T (X ^ j %ₘ m) x := by
      have := congrArg (aeval T) (modByMonic_add_div (X ^ j) m)
      rw [map_add, (hm.2 _).mpr (dvd_mul_right m _), add_zero, map_pow, aeval_X] at this
      rw [this]
    rw [same, expand T φ (natDegree_modByMonic_lt _ hm.1 (by rintro rfl; simp at hd))]
    exact Finset.sum_eq_zero fun i hi => by
      rw [show φ ((T ^ i) x) = 0 from h ⟨i, Finset.mem_range.mp hi⟩, mul_zero]
  have rn := F.finrank_range_add_finrank_ker
  have le := (LinearMap.range F).finrank_le
  rw [finrank_pi, Fintype.card_fin] at le
  rw [ker] at rn
  omega

/-- Step 3. Nothing in common. -/
lemma nothing_common {T : End K V} {v : V} {m : K[X]} (hv : VectorMinimal T v m)
    {φ : V →ₗ[K] K}
    (hφ : ∀ j < m.natDegree, φ ((T ^ j) v) = if j = m.natDegree - 1 then 1 else 0) :
    Disjoint (cyc T v) (invisible T φ) := by
  rw [Submodule.disjoint_def]
  intro x hx hW
  obtain ⟨h, rfl⟩ := mem_cyc.mp hx
  let g := h %ₘ m
  have same : aeval T h v = aeval T g v := by
    have := congrArg (fun p => aeval T p v) (modByMonic_add_div h m)
    simp only [map_add, LinearMap.add_apply] at this
    rw [(kills_iff hv _).mpr (dvd_mul_right m _), add_zero] at this
    exact this.symm
  by_contra hne
  have g0 : g ≠ 0 := by rintro h0; exact hne (by rw [same, h0, map_zero, LinearMap.zero_apply])
  have deg : g.natDegree < m.natDegree := natDegree_lt_natDegree g0 (degree_modByMonic_lt h hv.1)
  let i := m.natDegree - 1 - g.natDegree
  have deg' : (g * X ^ i).natDegree = m.natDegree - 1 := by
    rw [natDegree_mul_X_pow _ g0]; omega
  have e := expand T φ (d := m.natDegree) (r := g * X ^ i) (by omega) v
  rw [Finset.sum_eq_single (m.natDegree - 1), hφ _ (by omega), ite_eq_left rfl, mul_one, ← deg',
    coeff_natDegree, leadingCoeff_mul_X_pow, mul_comm, aeval_mul_apply, ← same, map_pow, aeval_X,
    hW i] at e
  · exact g0 (leadingCoeff_eq_zero.mp e.symm)
  · intro j hj hne'
    rw [hφ j (Finset.mem_range.mp hj), ite_eq_right hne', mul_zero]
  · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'

/-- lin.canonical.split-cyclic.proof, part (a) (steps 1 to 4). -/
theorem complement [FiniteDimensional K V] {T : End K V} {v : V} {m : K[X]}
    (hm : IsMinimal T m) (hv : VectorMinimal T v m) :
    ∃ W : Submodule K V, IsCompl (cyc T v) W ∧ ∀ x ∈ W, T x ∈ W := by
  rcases subsingleton_or_nontrivial V with h | h
  · exact ⟨⊥, by rw [Subsingleton.elim (cyc T v) ⊤]; exact isCompl_top_bot, fun x _ => by
      rw [Submodule.mem_bot]; exact Subsingleton.elim _ _⟩
  have hd : 0 < m.natDegree := by
    by_contra h0
    have m1 : m = 1 := hm.1.natDegree_eq_zero.mp (by omega)
    have := (hm.2 1).mpr (by rw [m1])
    rw [map_one] at this
    exact one_ne_zero this
  obtain ⟨φ, hφ⟩ := sees hv
  refine ⟨invisible T φ, ?_, fun x => invisible_invariant T φ⟩
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr (nothing_common hv hφ)
  rw [show finrank K (cyc T v) = m.natDegree from dimension hv]
  exact invisible_dimension hm hd φ

/-- `V` is the direct sum of the cyclic subspaces of `u₀, …, u_k`, the monic polynomial of least
degree that annihilates `uᵢ` is `fᵢ`, each `fᵢ` divides the later ones, the last one is the minimal
polynomial of `T`, and the first one is not `1`. -/
structure Pieces (T : End K V) (k : ℕ) (u : Fin (k + 1) → V) (f : Fin (k + 1) → K[X]) : Prop where
  minimal : ∀ i, VectorMinimal T (u i) (f i)
  internal : DirectSum.IsInternal fun i => cyc T (u i)
  chain : ∀ i j, i ≤ j → f i ∣ f j
  last : IsMinimal T (f (Fin.last k))
  first : f 0 ≠ 1

/-- Subspaces are independent if a sum of members is `0` only when each member is `0`. -/
lemma independent_of_sum {ι : Type*} [Fintype ι] {p : ι → Submodule K V}
    (h : ∀ x : ι → V, (∀ i, x i ∈ p i) → ∑ i, x i = 0 → ∀ i, x i = 0) : iSupIndep p := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s x hx hs i hi
  have := h (fun i => if i ∈ s then x i else 0)
    (fun i => by split_ifs with hi; exacts [hx i hi, (p i).zero_mem])
    (by rwa [Finset.sum_ite_mem, Finset.univ_inter]) i
  simpa [hi] using this

lemma aeval_restrict {T : End K V} {W : Submodule K V} (hW : ∀ x ∈ W, T x ∈ W) (h : K[X]) (x : W) :
    ((aeval (T.restrict hW) h x : W) : V) = aeval T h x := by
  have pow (i : ℕ) (x : W) : (((T.restrict hW) ^ i) x : V) = (T ^ i) x := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; rfl
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply]
  simp [pow]

lemma minimal_restrict {T : End K V} {W : Submodule K V} (hW : ∀ x ∈ W, T x ∈ W) {x : W}
    {f : K[X]} (hf : VectorMinimal (T.restrict hW) x f) : VectorMinimal T (x : V) f :=
  of_kills_iff hf.1 fun h => by
    rw [← kills_iff hf, ← aeval_restrict hW, ZeroMemClass.coe_eq_zero]

lemma cyc_restrict {T : End K V} {W : Submodule K V} (hW : ∀ x ∈ W, T x ∈ W) (x : W) :
    cyc T (x : V) = (cyc (T.restrict hW) x).map W.subtype := by
  ext y
  rw [Submodule.mem_map, mem_cyc]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, mem_cyc.mpr ⟨g, rfl⟩, aeval_restrict hW g x⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨g, rfl⟩ := mem_cyc.mp hz
    exact ⟨g, (aeval_restrict hW g x).symm⟩

/-- lin.canonical.split-cyclic.proof, part (b) (step 5): induction on the dimension. -/
theorem pieces {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Nontrivial V] (T : End K V) : ∃ k u f, Pieces T k u f := by
  obtain ⟨f₀, h0, hf0⟩ := (finite_equation T).2.2
  obtain ⟨m, hm, -⟩ := minimal_exists_unique T h0 hf0
  obtain ⟨v, hv⟩ := cyclic_vector hm
  have m1 : m ≠ 1 := by
    intro m1
    have := (hm.2 1).mpr (by rw [m1])
    rw [map_one] at this
    exact one_ne_zero this
  obtain ⟨W, hc, hW⟩ := complement hm hv
  rcases subsingleton_or_nontrivial W with hs | hn
  · -- one piece is enough
    have top : cyc T v = ⊤ := by
      have := hc.sup_eq_top
      rwa [Submodule.subsingleton_iff_eq_bot.mp hs, sup_bot_eq] at this
    refine ⟨0, fun _ => v, fun _ => m, fun _ => hv, ?_, fun _ _ _ => dvd_rfl, hm, m1⟩
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨fun i => by
      rw [iSup_eq_bot.mpr fun j => iSup_eq_bot.mpr fun hj => absurd (by omega) hj]
      exact disjoint_bot_right, by rw [iSup_const, top]⟩
  · have lt : finrank K W < finrank K V := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hc
      rw [show finrank K (cyc T v) = m.natDegree from dimension hv] at h1
      have : m.natDegree ≠ 0 := fun h => m1 (hm.1.natDegree_eq_zero.mp h)
      omega
    obtain ⟨k, u, f, h⟩ := pieces (T.restrict hW)
    have dvd : f (Fin.last k) ∣ m := (h.last.2 m).mp (LinearMap.ext fun x => Subtype.ext (by
      rw [aeval_restrict, (hm.2 m).mpr dvd_rfl]; rfl))
    obtain ⟨ind, top⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      h.internal
    refine ⟨k + 1, Fin.snoc (fun i => (u i : V)) v, Fin.snoc f m, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hv
      · simpa using minimal_restrict hW (h.minimal i)
    · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      constructor
      · refine independent_of_sum fun x hx hsum => ?_
        rw [Fin.sum_univ_castSucc] at hsum
        have hlast : x (Fin.last _) ∈ cyc T v := by simpa using hx (Fin.last _)
        have hrest (i : Fin (k + 1)) :
            ∃ y ∈ cyc (T.restrict hW) (u i), (y : V) = x i.castSucc := by
          have := hx i.castSucc
          rw [Fin.snoc_castSucc, cyc_restrict hW] at this
          exact this
        choose y hy hyx using hrest
        have hsum' : ((∑ i, y i : W) : V) + x (Fin.last _) = 0 := by
          rw [← hsum]; simp [hyx]
        have hl0 : x (Fin.last _) = 0 := by
          refine (Submodule.disjoint_def.mp hc.disjoint) _ hlast ?_
          rw [eq_neg_of_add_eq_zero_right hsum']
          exact W.neg_mem (∑ i, y i).2
        rw [hl0, add_zero, ZeroMemClass.coe_eq_zero] at hsum'
        have hy0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp ind Finset.univ y
          (fun i _ => hy i) hsum'
        exact Fin.lastCases hl0 fun i => by rw [← hyx, hy0 i (Finset.mem_univ i)]; rfl
      · rw [eq_top_iff, ← hc.sup_eq_top]
        refine sup_le (le_iSup_of_le (Fin.last _) (by simp)) ?_
        have : W = ⨆ i, cyc T (u i : V) := by
          simp_rw [cyc_restrict hW, ← Submodule.map_iSup, top, Submodule.map_top,
            Submodule.range_subtype]
        refine this.le.trans ?_
        exact iSup_le fun i => le_iSup_of_le i.castSucc (by simp)
    · intro i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · intro _; simpa using (h.chain i _ (Fin.le_last i)).trans dvd
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · intro hle; exact absurd hle (not_le.mpr (Fin.castSucc_lt_last j))
        · intro hle; simpa using h.chain i j (by simpa using hle)
    · simpa using hm
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact h.first
termination_by finrank K V

/-- lin.canonical.split-cyclic.proof. (a) If the polynomial of `v` is the minimal polynomial, then
the cyclic subspace of `v` has an invariant complement. (b) A nonzero space is a direct sum of
cyclic subspaces with `f₀ ∣ ⋯ ∣ f_k = μ_T` and `f₀ ≠ 1`. -/
theorem splitCyclic {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : End K V) :
    (∀ (v : V) (m : K[X]), IsMinimal T m → VectorMinimal T v m →
      ∃ W : Submodule K V, IsCompl (cyc T v) W ∧ ∀ x ∈ W, T x ∈ W) ∧
    (Nontrivial V → ∃ k u f, Pieces T k u f) :=
  ⟨fun _ _ => complement, fun _ => pieces T⟩

end Arche.Lessons.Next.LinCanonical.Split
