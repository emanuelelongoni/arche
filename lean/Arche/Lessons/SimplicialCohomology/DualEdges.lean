import Arche.Lessons.SimplicialCohomology.Subdivision
import Arche.Lessons.SimplicialCohomology.ReducedChains
import Arche.Lessons.Morse.TorusHeights

/-! On a closed surface a cocycle of degree 1 becomes a cycle of the subdivision if each edge is
replaced by its dual edge, and every class of degree 1 of the subdivision arises in this way. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.DualEdges
open Finset Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared Subdivision ReducedChains
open Arche.Lessons.Morse.HeightsSurface (IsSurface IsCycle)
open Arche.Lessons.Simplicial.Components (Vertex)

variable {R : Type} [CommRing R] {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

instance faceFintype (k : ℕ) : Fintype (Face K k) := Fintype.ofFinite _
instance vertexFintype : Fintype (Vertex K) := Fintype.ofFinite _

section incidence
variable (R) in
/-- The number `[t:e]`: the coefficient of `e` in `∂t`. -/
def inc (t e : Finset V) : R := (basis R).repr (d R (basis R t)) e

omit [Finite V] in
lemma inc_eq (t e : Finset V) :
    inc R t e = ∑ j ∈ t, if t.erase j = e then (-1 : R) ^ below t j else 0 := by
  rw [inc, d_basis, map_sum, sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  simp only [eq_comm]

omit [Finite V] in
lemma inc_zero {t e : Finset V} (h : ¬ e ⊆ t) : inc R t e = 0 := by
  rw [inc_eq]
  exact sum_eq_zero fun j _ => ite_eq_right fun (g : t.erase j = e) => h (g ▸ erase_subset _ _)

omit [Finite V] in
lemma inc_unit {t e : Finset V} (h : e ⊆ t) (c : t.card = e.card + 1) :
    inc R t e = 1 ∨ inc R t e = -1 := by
  obtain ⟨j, hj, rfl⟩ : ∃ j ∉ e, insert j e = t := exists_eq_insert_iff.mpr ⟨h, c.symm⟩
  rw [inc_eq, sum_eq_single_of_mem j (mem_insert_self _ _) fun i hi n => ite_eq_right fun g => ?_,
    ite_eq_left (erase_insert hj)]
  · exact neg_one_pow_eq_or R _
  · have : j ∈ (insert j e).erase i := mem_erase.mpr ⟨n.symm, mem_insert_self _ _⟩
    exact hj (g ▸ this)

/-- A chain is the sum of its coefficients times the simplices. -/
lemma expand {k : ℕ} (x : C R K k) :
    x = ∑ s : Face K k, (basis R).repr x.val s.val • faceBasis R K k s := by
  have e : ∀ s : Face K k, (basis R).repr x.val s.val = (faceBasis R K k).repr x s := fun s => by
    refine LinearMap.congr_fun (f := ((basis R).coord s.val).comp (C R K k).subtype)
      (g := (faceBasis R K k).coord s) ((faceBasis R K k).ext fun t => ?_) x
    change (basis R).repr (faceBasis R K k t).val s.val = (faceBasis R K k).repr (faceBasis R K k t) s
    rw [faceBasis_val, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    simp only [Subtype.ext_iff]
  simp only [e]
  exact ((faceBasis R K k).sum_repr x).symm

variable (R) in
/-- A simplex with its increasing orientation as a chain of degree `n`. -/
def bs {n : ℕ} (s : Face K (n+1)) : (chains R K).X n := faceBasis R K (n+1) s
lemma bs_val {n : ℕ} (s : Face K (n+1)) : (bs R s).val = basis R s.val := faceBasis_val R K _ s

/-- `∂t = ∑ [t:e] e`. -/
lemma bd_bs {n : ℕ} (t : Face K (n+2)) :
    (chains R K).bd n (bs R t) = ∑ e : Face K (n+1), inc R t.val e.val • bs R e := by
  have := expand (K := K) (k := n+1) ((chains R K).bd n (bs R t))
  rw [bd_val, bs_val] at this
  exact this
end incidence

section flags
/-- A simplex of `K` as a vertex of `K'`. -/
def pt {n : ℕ} (s : Face K (n+1)) : Simp K :=
  ⟨s.val, s.property.1, card_pos.mp (by rw [s.property.2]; exact n.succ_pos)⟩

omit [LinearOrder V] in
lemma pt_inj {n : ℕ} : Function.Injective (pt (K := K) (n := n)) := fun _ _ h =>
  Subtype.ext (congrArg (fun a : Simp K => a.val) h)
omit [LinearOrder V] in
lemma pt_ne {n m : ℕ} (h : n ≠ m) (s : Face K (n+1)) (t : Face K (m+1)) : pt s ≠ pt t := fun e => by
  have := congrArg (fun a : Simp K => a.val.card) e
  change s.val.card = t.val.card at this
  rw [s.property.2, t.property.2] at this
  omega

/-- The coefficient of the vertex `σ` of `K'`. -/
def co (σ : Simp K) : E R (Simp K) →ₗ[R] R :=
  (FunLike.evalLinearMap R (Simp K →₀ R) σ).comp ExteriorAlgebra.ιInv
lemma co_vtx (σ τ : Simp K) : co σ (vtx R τ) = if τ = σ then 1 else 0 := by
  change ExteriorAlgebra.ιInv (ExteriorAlgebra.ι R (Finsupp.single τ (1 : R))) σ = _
  rw [ExteriorAlgebra.ι_leftInverse, Finsupp.single_apply]
  simp only [eq_comm]

/-- The chain `∑ c(e,t) [e,t]` over the edges `e` and the triangles `t` with `e ⊂ t`. -/
def flag (c : Face K 2 → Face K 3 → R) : E R (Simp K) :=
  ∑ t, ∑ e, if e.val ⊆ t.val then c e t • word R [pt e, pt t] else 0

lemma flag_mem (c : Face K 2 → Face K 3 → R) : flag c ∈ C R (bary K) 2 := by
  refine Submodule.sum_mem _ fun t _ => Submodule.sum_mem _ fun e _ => ?_
  split
  · next h =>
    refine Submodule.smul_mem _ _ (gen R (l := [pt e, pt t]) ?_)
    intro a ha b hb
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert,
      mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .inl (Subset.refl _)
    · exact .inl h
    · exact .inr h
    · exact .inl (Subset.refl _)
  · exact Submodule.zero_mem _

omit [Finite V] in
lemma d_edge {W : Type} (a b : W) : d R (word R [a, b]) = vtx R b - vtx R a := by
  simp [word, d_join]

/-- The boundary of such a chain, sorted by the vertices `t` and `e` of `K'`. -/
lemma d_flag (c : Face K 2 → Face K 3 → R) : d R (flag c) =
    ∑ t, (∑ e : Face K 2, if e.val ⊆ t.val then c e t else 0) • vtx R (pt t) -
    ∑ e, (∑ t : Face K 3, if e.val ⊆ t.val then c e t else 0) • vtx R (pt e) := by
  have h : ∀ t e, d R (if e.val ⊆ t.val then c e t • word R [pt e, pt t] else 0) =
      (if e.val ⊆ t.val then c e t else 0) • vtx R (pt t) -
      (if e.val ⊆ t.val then c e t else 0) • vtx R (pt e) := fun t e => by
    split
    · rw [map_smul, d_edge, smul_sub]
    · simp
  simp only [flag, map_sum, h, sum_sub_distrib, sum_smul]
  congr 1
  exact sum_comm

/-- Such a chain is a cycle if and only if the coefficients at each `t` and at each `e` have the
sum 0. -/
lemma flag_cycle (c : Face K 2 → Face K 3 → R) : d R (flag c) = 0 ↔
    (∀ t, (∑ e : Face K 2, if e.val ⊆ t.val then c e t else 0) = 0) ∧
    ∀ e, (∑ t : Face K 3, if e.val ⊆ t.val then c e t else 0) = 0 := by
  rw [d_flag]
  constructor
  · intro h
    constructor
    · intro t
      have := congrArg (co (pt t)) h
      simpa [co_vtx, pt_inj.eq_iff, pt_ne (show 1 ≠ 2 by decide)] using this
    · intro e
      have := congrArg (co (pt e)) h
      simpa [co_vtx, pt_inj.eq_iff, pt_ne (show 2 ≠ 1 by decide)] using this
  · rintro ⟨h, g⟩
    simp [h, g]
end flags

section step1
variable (ε : Face K 3 → R)

/-- The sum `[K] = ∑ ε_t t` of all triangles with the signs `ε_t`. -/
def whole : (chains R K).X 2 := ∑ t, ε t • bs R t

/-- `[K]` is a cycle if and only if the numbers `ε_t [t:e]` at each edge `e` have the sum 0. -/
lemma whole_cycle : (chains R K).bd 1 (whole ε) = 0 ↔
    ∀ e : Face K 2, ∑ t : Face K 3, ε t * inc R t.val e.val = 0 := by
  have h : (chains R K).bd 1 (whole ε) =
      ∑ e : Face K 2, (∑ t : Face K 3, ε t * inc R t.val e.val) • bs R e := by
    simp only [whole, map_sum, map_smul, bd_bs, smul_sum, smul_smul, sum_smul]
    exact sum_comm
  rw [h]
  constructor
  · exact Fintype.linearIndependent_iff.mp (faceBasis R K 2).linearIndependent _
  · intro g; simp [g]

/-- The coefficients `ε_t [t:e] a(e)` of `Θ(a)`. -/
def coeff (a : (chains R K).Co 1) (e : Face K 2) (t : Face K 3) : R :=
  ε t * inc R t.val e.val * a (bs R e)

/-- `Θ(a) = ∑_t ∑_{e ⊂ t} ε_t [t:e] a(e) [e,t]`. -/
def Θ (a : (chains R K).Co 1) : (chains R (bary K)).X 1 := ⟨flag (coeff ε a), flag_mem _⟩

lemma drop (a : (chains R K).Co 1) (e : Face K 2) (t : Face K 3) :
    (if e.val ⊆ t.val then coeff ε a e t else 0) = coeff ε a e t := by
  split
  · rfl
  · next h => rw [coeff, inc_zero h, mul_zero, zero_mul]

/-- The sum of the coefficients at `t` is `ε_t (δa)(t)`. -/
lemma sum_at_t (a : (chains R K).Co 1) (t : Face K 3) :
    ∑ e, coeff ε a e t = ε t * (chains R K).δ 1 a (bs R t) := by
  rw [Cx.δ_apply, bd_bs, map_sum, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [coeff, map_smul, smul_eq_mul, mul_assoc]

/-- The sum of the coefficients at `e` is `a(e) ∑_t ε_t [t:e]`. -/
lemma sum_at_e (a : (chains R K).Co 1) (e : Face K 2) :
    ∑ t, coeff ε a e t = (∑ t : Face K 3, ε t * inc R t.val e.val) * a (bs R e) :=
  (sum_mul _ _ _).symm

variable {ε}
/-- Step 1. If `a` is a cocycle, `Θ(a)` is a cycle. -/
theorem step1 (hε : (chains R K).bd 1 (whole ε) = 0) {a : (chains R K).Co 1}
    (ha : a ∈ (chains R K).ZC 1) : Θ ε a ∈ (chains R (bary K)).Z 1 := by
  refine LinearMap.mem_ker.mpr (Subtype.ext ((bd_val _ _).trans ((flag_cycle _).mpr ⟨?_, ?_⟩)))
  · intro t
    simp only [drop]
    rw [sum_at_t, show (chains R K).δ 1 a = 0 from ha, LinearMap.zero_apply, mul_zero]
  · intro e
    simp only [drop]
    rw [sum_at_e, (whole_cycle ε).mp hε e, zero_mul]

/-- The first computation read backwards: if `Θ(a)` is a cycle, `a` is a cocycle. -/
lemma converse (h : ∀ t, ε t = 1 ∨ ε t = -1) {a : (chains R K).Co 1}
    (ha : d R (Θ ε a).val = 0) : a ∈ (chains R K).ZC 1 := by
  refine LinearMap.mem_ker.mpr ((faceBasis R K 3).ext fun t => ?_)
  have := ((flag_cycle _).mp ha).1 t
  simp only [drop] at this
  rw [sum_at_t] at this
  change (chains R K).δ 1 a (bs R t) = 0
  rcases h t with e | e
  · simpa [e] using this
  · simpa [e] using this
end step1
end Arche.Lessons.SimplicialCohomology.DualEdges
