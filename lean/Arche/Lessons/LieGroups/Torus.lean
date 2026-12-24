import Mathlib
import Arche.Lessons.Spectral.Commuting

noncomputable section
namespace Arche.Lessons.LieGroups.Torus
open Matrix Filter
open scoped Topology

variable {n : ℕ}

/-- The group `U(n)`. -/
abbrev U (n : ℕ) := unitaryGroup (Fin n) ℂ

/-- The diagonal unitary matrix with the entries `z i`. -/
def dia : (Fin n → Circle) →* U n where
  toFun z := ⟨diagonal fun i => (z i : ℂ), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; funext i
    rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]⟩
  map_one' := Subtype.ext (by
    change diagonal (fun i : Fin n => ((1 : Circle) : ℂ)) = 1
    simp)
  map_mul' z w := Subtype.ext (by
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    congr 1)

lemma dia_val (z : Fin n → Circle) : (dia z).val = diagonal fun i => (z i : ℂ) := rfl

lemma dia_inj : Function.Injective (dia : (Fin n → Circle) → U n) := fun z w h => by
  funext i
  have := congrFun (congrFun (congrArg Subtype.val h) i) i
  rw [dia_val, dia_val, diagonal_apply_eq, diagonal_apply_eq] at this
  exact Circle.ext this

/-- The group `T` of the diagonal unitary matrices. -/
def T (n : ℕ) : Subgroup (U n) where
  carrier := {g | g.val.IsDiag}
  one_mem' := isDiag_one
  mul_mem' := by
    intro a b ha hb
    change (a.val * b.val).IsDiag
    rw [← IsDiag.diagonal_diag ha, ← IsDiag.diagonal_diag hb, diagonal_mul_diagonal]
    exact isDiag_diagonal _
  inv_mem' := by
    intro a ha
    change (star a.val).IsDiag
    exact IsDiag.conjTranspose ha

/-- The elements of `T` are the diagonal matrices with entries of modulus `1`. -/
lemma mem_T {g : U n} : g ∈ T n ↔ ∃ z, g = dia z := by
  constructor
  · intro h
    have h : g.val.IsDiag := h
    have e : g.val = diagonal fun i => g.val i i := h.diagonal_diag.symm
    have u (i : Fin n) : ‖g.val i i‖ = 1 := by
      have o := mem_unitaryGroup_iff.mp g.2
      rw [star_eq_conjTranspose, e, diagonal_conjTranspose, diagonal_mul_diagonal] at o
      have o := congrFun (congrFun o i) i
      rw [diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq] at o
      have o : ‖g.val i i‖ ^ 2 = 1 := by exact_mod_cast o
      nlinarith [norm_nonneg (g.val i i)]
    exact ⟨fun i => ⟨g.val i i, mem_sphere_zero_iff_norm.mpr (u i)⟩, Subtype.ext e⟩
  · rintro ⟨z, rfl⟩; exact isDiag_diagonal _

lemma dia_mem (z : Fin n → Circle) : dia z ∈ T n := mem_T.mpr ⟨z, rfl⟩

/-- Step 1: commuting unitary matrices have an orthonormal basis of common eigenvectors, and the
matrix with these columns conjugates them into `T`. -/
theorem common (S : Set (U n)) (ab : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    ∃ g : U n, ∀ b ∈ S, g⁻¹ * b * g ∈ T n := by
  let H := EuclideanSpace ℂ (Fin n)
  let A : S → Module.End ℂ H := fun s => toEuclideanLin s.val.val
  have comp (M N : Matrix (Fin n) (Fin n) ℂ) :
      toEuclideanLin M * toEuclideanLin N = (toEuclideanLin (M * N) : Module.End ℂ H) := by
    refine LinearMap.ext fun v => ?_
    apply (WithLp.equiv 2 (Fin n → ℂ)).injective
    change M *ᵥ (N *ᵥ _) = (M * N) *ᵥ _
    rw [mulVec_mulVec]
  have normal (s : S) : IsStarNormal (A s) := by
    constructor
    change star (toEuclideanLin s.val.val) * _ = _ * star (toEuclideanLin s.val.val)
    have st : star (toEuclideanLin s.val.val) = (toEuclideanLin (s.val.val)ᴴ : Module.End ℂ H) :=
      (toEuclideanLin_conjTranspose_eq_adjoint _).symm
    rw [st, comp, comp]
    congr 1
    exact (mem_unitaryGroup_iff'.mp s.val.2).trans (mem_unitaryGroup_iff.mp s.val.2).symm
  have commute (s t : S) : Commute (A s) (A t) := by
    change toEuclideanLin _ * toEuclideanLin _ = toEuclideanLin _ * toEuclideanLin _
    rw [comp, comp]
    congr 1
    exact congrArg Subtype.val (ab _ s.2 _ t.2)
  obtain ⟨-, b, hb⟩ := Spectral.Commuting.normalCommuting A normal commute
  let f := b.reindex (finCongr finrank_euclideanSpace_fin)
  have hf (j : Fin n) (s : S) : ∃ a : ℂ, A s (f j) = a • f j := by
    simpa [f] using hb ((finCongr finrank_euclideanSpace_fin).symm j) s
  let P : Matrix (Fin n) (Fin n) ℂ := of fun i j => f j i
  have one : star P * P = 1 := by
    ext i j
    rw [Matrix.one_apply, ← f.inner_eq_ite]
    simp only [star_eq_conjTranspose, Matrix.mul_apply, P, conjTranspose_apply, of_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  let g : U n := ⟨P, mem_unitaryGroup_iff'.mpr one⟩
  refine ⟨g, fun s hs => ?_⟩
  choose c hc using fun j => hf j ⟨s, hs⟩
  have eig : s.val * P = P * diagonal c := by
    ext i j
    rw [mul_diagonal]
    have := congrArg (fun v : H => v i) (hc j)
    change ∑ k, s.val i k * f j k = c j * f j i at this
    rw [Matrix.mul_apply, mul_comm]
    exact this
  change (star P * s.val * P).IsDiag
  rw [mul_assoc, eig, ← mul_assoc, one, one_mul]
  exact isDiag_diagonal _

/-- A diagonal matrix with `n` different entries exists. -/
lemma exists_distinct (n : ℕ) : ∃ z : Fin n → Circle, Function.Injective z := by
  have : Infinite Circle := by
    refine Infinite.of_injective (fun k : ℕ => Circle.exp (1 / (k + 1 : ℝ))) fun a b h => ?_
    have bd (k : ℕ) : (1 / (k + 1 : ℝ)) ∈ Set.Ioc (-Real.pi) Real.pi := by
      have p : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have q : 1 / (k + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      constructor <;> linarith [Real.pi_gt_three]
    have h := congrArg (fun z : Circle => Complex.arg z) h
    simp only [Circle.arg_exp (bd _).1 (bd _).2] at h
    field_simp at h
    exact_mod_cast (by linarith : (a : ℝ) = b)
  exact ⟨fun i => Infinite.natEmbedding Circle i, fun i j h =>
    Fin.ext ((Infinite.natEmbedding Circle).injective h)⟩

/-- Step 1: a matrix that commutes with all of `T` is diagonal. -/
theorem centraliser (g : U n) (h : ∀ t ∈ T n, g * t = t * g) : g ∈ T n := by
  obtain ⟨z, hz⟩ := exists_distinct n
  intro i j hij
  have e := congrFun (congrFun (congrArg Subtype.val (h _ (dia_mem z))) i) j
  change (g.val * diagonal (fun i => (z i : ℂ))) i j = (diagonal (fun i => (z i : ℂ)) * g.val) i j at e
  rw [mul_diagonal, diagonal_mul] at e
  have ne : (z j : ℂ) - z i ≠ 0 := sub_ne_zero.mpr fun h => hij (hz (Circle.ext h)).symm
  exact (mul_eq_zero.mp (show g.val i j * ((z j : ℂ) - z i) = 0 by linear_combination e)).resolve_right ne

lemma T_abelian : ∀ a ∈ T n, ∀ b ∈ T n, a * b = b * a := by
  intro a ha b hb
  obtain ⟨z, rfl⟩ := mem_T.mp ha
  obtain ⟨w, rfl⟩ := mem_T.mp hb
  rw [← map_mul, ← map_mul, mul_comm]

/-- Maximal abelian subgroups. -/
def MaxAbelian {G : Type*} [Group G] (C : Subgroup G) : Prop :=
  (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) ∧
    ∀ D : Subgroup G, (∀ a ∈ D, ∀ b ∈ D, a * b = b * a) → C ≤ D → D = C

/-- The group `g T g⁻¹`. -/
def conjT (g : U n) : Subgroup (U n) := (T n).map (MulAut.conj g).toMonoidHom

lemma mem_conjT {g h : U n} : h ∈ conjT g ↔ g⁻¹ * h * g ∈ T n := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    change g⁻¹ * (g * t * g⁻¹) * g ∈ T n
    have e : g⁻¹ * (g * t * g⁻¹) * g = t := by group
    rw [e]; exact ht
  · intro ht
    refine ⟨_, ht, ?_⟩
    change g * (g⁻¹ * h * g) * g⁻¹ = h
    group

/-- Part (a). -/
theorem partA (B : Subgroup (U n)) (ab : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) :
    ∃ g, B ≤ conjT g := by
  obtain ⟨g, hg⟩ := common (B : Set (U n)) ab
  exact ⟨g, fun b hb => mem_conjT.mpr (hg b hb)⟩

/-- Part (b): the groups `g T g⁻¹` are the maximal abelian subgroups. -/
theorem partB (C : Subgroup (U n)) : MaxAbelian C ↔ ∃ g, C = conjT g := by
  have abel (g : U n) : ∀ a ∈ conjT g, ∀ b ∈ conjT g, a * b = b * a := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [← map_mul, ← map_mul, T_abelian s hs t ht]
  constructor
  · rintro ⟨ab, mx⟩
    obtain ⟨g, hg⟩ := partA C ab
    exact ⟨g, (mx _ (abel g) hg).symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨abel g, fun D ab hD => le_antisymm (fun d hd => ?_) hD⟩
    refine mem_conjT.mpr (centraliser _ fun t ht => ?_)
    have := ab d hd (g * t * g⁻¹) (hD ⟨t, ht, rfl⟩)
    calc g⁻¹ * d * g * t = g⁻¹ * (d * (g * t * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * t * g⁻¹ * d) * g := by rw [this]
      _ = _ := by group

/-! ### The normaliser -/

/-- The normaliser of `T`. -/
abbrev N (n : ℕ) : Subgroup (U n) := Subgroup.normalizer (T n : Set (U n))

lemma mem_N {g : U n} : g ∈ N n ↔ ∀ t, t ∈ T n ↔ g * t * g⁻¹ ∈ T n :=
  Subgroup.mem_normalizer_iff

/-- Step 2: an element of the normaliser maps coordinate lines to coordinate lines, so column `j`
has its only nonzero entry in the row `σ j`. -/
lemma exists_perm {g : U n} (hg : g ∈ N n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, g.val i j ≠ 0 ↔ i = σ j := by
  obtain ⟨z, hz⟩ := exists_distinct n
  obtain ⟨w, hw⟩ := mem_T.mp ((mem_N.mp hg _).mp (dia_mem z))
  have eq : g * dia z = dia w * g := by rw [← hw]; group
  have ent (i j : Fin n) (h : g.val i j ≠ 0) : z j = w i := by
    have e := congrFun (congrFun (congrArg Subtype.val eq) i) j
    change (g.val * diagonal (fun i => (z i : ℂ))) i j = (diagonal (fun i => (w i : ℂ)) * g.val) i j at e
    rw [mul_diagonal, diagonal_mul, mul_comm] at e
    exact Circle.ext (mul_right_cancel₀ h e)
  have row (i : Fin n) : ∃ j, g.val i j ≠ 0 := by
    by_contra h
    push Not at h
    have o := congrFun (congrFun (mem_unitaryGroup_iff.mp g.2) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at o
    simp [h] at o
  have col (j : Fin n) : ∃ i, g.val i j ≠ 0 := by
    by_contra h
    push Not at h
    have o := congrFun (congrFun (mem_unitaryGroup_iff'.mp g.2) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at o
    simp [h] at o
  choose τ hτ using row
  have uniq (i j : Fin n) (h : g.val i j ≠ 0) : j = τ i :=
    hz ((ent i j h).trans (ent i _ (hτ i)).symm)
  have sur : Function.Surjective τ := fun j => by
    obtain ⟨i, hi⟩ := col j
    exact ⟨i, (uniq i j hi).symm⟩
  let e := Equiv.ofBijective τ (Finite.surjective_iff_bijective.mp sur)
  refine ⟨e.symm, fun i j => ?_⟩
  rw [Equiv.eq_symm_apply]
  exact ⟨fun h => (uniq i j h).symm, fun h => by rw [← h]; exact hτ i⟩

/-- The permutation of the coordinate lines. -/
def perm (g : N n) : Equiv.Perm (Fin n) := (exists_perm g.2).choose

lemma perm_spec (g : N n) (i j : Fin n) : g.val.val i j ≠ 0 ↔ i = perm g j :=
  (exists_perm g.2).choose_spec i j

/-- The homomorphism `N → S_n`. -/
def permHom (n : ℕ) : N n →* Equiv.Perm (Fin n) := MonoidHom.mk' perm fun g h => by
  refine Equiv.ext fun j => ?_
  refine ((perm_spec (g * h) _ j).mp ?_).symm
  change (g.val.val * h.val.val) (perm g (perm h j)) j ≠ 0
  rw [Matrix.mul_apply, Finset.sum_eq_single (perm h j)]
  · exact mul_ne_zero ((perm_spec g _ _).mpr rfl) ((perm_spec h _ _).mpr rfl)
  · intro k _ hk
    rw [not_not.mp ((perm_spec h k j).not.mpr hk), mul_zero]
  · simp

lemma kernel (g : N n) : permHom n g = 1 ↔ g.val ∈ T n := by
  constructor
  · intro h i j hij
    refine not_not.mp ((perm_spec g i j).not.mpr ?_)
    rw [show perm g = 1 from h]
    exact hij
  · intro h
    refine Equiv.ext fun j => ?_
    by_contra hj
    exact (perm_spec g _ j).mpr rfl (h hj)

/-- The matrix that sends the coordinate line `j` to the line `σ j`. -/
def pm (σ : Equiv.Perm (Fin n)) : U n := ⟨of fun i j => if i = σ j then 1 else 0, by
  rw [mem_unitaryGroup_iff']
  ext i j
  simp [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply, eq_comm]⟩

lemma pm_val (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (pm σ).val i j = if i = σ j then 1 else 0 := rfl

/-- Conjugation with a permutation matrix permutes the entries. -/
lemma pm_dia (σ : Equiv.Perm (Fin n)) (z : Fin n → Circle) :
    pm σ * dia z * (pm σ)⁻¹ = dia (z ∘ σ.symm) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext ?_
  ext i j
  change ((pm σ).val * diagonal (fun i => (z i : ℂ))) i j =
    (diagonal (fun i => (z (σ.symm i) : ℂ)) * (pm σ).val) i j
  rw [mul_diagonal, diagonal_mul, pm_val]
  by_cases h : i = σ j <;> simp [h]

lemma pm_N (σ : Equiv.Perm (Fin n)) : pm σ ∈ N n := by
  refine mem_N.mpr fun t => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, rfl⟩ := mem_T.mp h
    rw [pm_dia]; exact dia_mem _
  · obtain ⟨z, hz⟩ := mem_T.mp h
    have : t = dia (z ∘ σ) := by
      have e := pm_dia σ (z ∘ σ)
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, ← hz] at e
      exact (mul_left_cancel (mul_right_cancel e)).symm
    rw [this]; exact dia_mem _

lemma permHom_surjective (n : ℕ) : Function.Surjective (permHom n) := fun σ => by
  refine ⟨⟨pm σ, pm_N σ⟩, Equiv.ext fun j => ?_⟩
  exact ((perm_spec ⟨pm σ, pm_N σ⟩ (σ j) j).mp (by rw [pm_val]; simp)).symm

/-- Step 2: `N/T ≅ S_n`. -/
theorem quotient (n : ℕ) : Nonempty (N n ⧸ (T n).subgroupOf (N n) ≃* Equiv.Perm (Fin n)) := by
  have k : (permHom n).ker = (T n).subgroupOf (N n) := by
    ext g; exact kernel g
  exact ⟨(QuotientGroup.quotientMulEquivOfEq k.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (permHom_surjective n))⟩

/-- Two lists with the same entries differ by a permutation of the places. -/
lemma reorder (v u : Fin n → ℂ)
    (h : Multiset.map v Finset.univ.val = Multiset.map u Finset.univ.val) :
    ∃ σ : Equiv.Perm (Fin n), v = u ∘ σ := by
  have card (x : ℂ) : Fintype.card {i // v i = x} = Fintype.card {i // u i = x} := by
    have := congrArg (Multiset.count x) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using this
  let σ := Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (card x)
  exact ⟨σ, funext fun i => (Equiv.ofFiberEquiv_map _ i).symm⟩

/-- Step 3: conjugate elements of `T` have the same entries up to order, by the characteristic
polynomial. -/
lemma same_entries (z w : Fin n → Circle) (g : U n) (h : g * dia z * g⁻¹ = dia w) :
    ∃ σ : Equiv.Perm (Fin n), w = z ∘ σ := by
  have cp : (dia z).val.charpoly = (dia w).val.charpoly := by
    refine charpoly_eq_of_mul_eq_mul (P := (g⁻¹).val) ?_ ?_
    · exact (UnitaryGroup.det_isUnit g⁻¹).ne_zero
    · have : dia z * g⁻¹ = g⁻¹ * dia w := by rw [← h]; group
      exact congrArg Subtype.val this
  rw [dia_val, dia_val, charpoly_diagonal, charpoly_diagonal] at cp
  have r := congrArg Polynomial.roots cp
  have pr (v : Fin n → Circle) : (∏ i, (Polynomial.X - Polynomial.C (v i : ℂ))).roots =
      Multiset.map (fun i => (v i : ℂ)) Finset.univ.val := by
    have := Polynomial.roots_multiset_prod_X_sub_C
      (Multiset.map (fun i => (v i : ℂ)) Finset.univ.val)
    rwa [Multiset.map_map] at this
  rw [pr, pr] at r
  obtain ⟨σ, hσ⟩ := reorder _ _ r.symm
  exact ⟨σ, funext fun i => Circle.ext (congrFun hσ i)⟩

/-- Part (c), the statement on conjugate elements. -/
theorem conjugate (z w : Fin n → Circle) :
    ((∃ g : U n, g * dia z * g⁻¹ = dia w) ↔ ∃ g ∈ N n, g * dia z * g⁻¹ = dia w) ∧
    ((∃ g : U n, g * dia z * g⁻¹ = dia w) ↔ ∃ σ : Equiv.Perm (Fin n), w = z ∘ σ) := by
  have back : (∃ σ : Equiv.Perm (Fin n), w = z ∘ σ) → ∃ g ∈ N n, g * dia z * g⁻¹ = dia w := by
    rintro ⟨σ, rfl⟩
    exact ⟨pm σ.symm, pm_N _, by rw [pm_dia, Equiv.symm_symm]⟩
  exact ⟨⟨fun ⟨g, h⟩ => back (same_entries z w g h), fun ⟨g, _, h⟩ => ⟨g, h⟩⟩,
    ⟨fun ⟨g, h⟩ => same_entries z w g h, fun h => let ⟨g, _, e⟩ := back h; ⟨g, e⟩⟩⟩

/-! ### Class functions -/

instance : FirstCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))

instance : FirstCountableTopology Circle :=
  Topology.IsInducing.subtypeVal.firstCountableTopology

instance : FirstCountableTopology (U n) :=
  Topology.IsInducing.subtypeVal.firstCountableTopology

instance : FirstCountableTopology (Fin n → Circle) := inferInstance

instance : FirstCountableTopology (U n × (Fin n → Circle)) := inferInstance

lemma dia_cont : Continuous (dia : (Fin n → Circle) → U n) := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal ?_) _
  exact continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i)

/-- Every unitary matrix is conjugate to one in `T`. -/
lemma diagonalise (g : U n) : ∃ s z, g = s * dia z * s⁻¹ := by
  obtain ⟨s, hs⟩ := common ({g} : Set (U n)) (by rintro a rfl b rfl; rfl)
  obtain ⟨z, hz⟩ := mem_T.mp (hs g rfl)
  exact ⟨s, z, by rw [← hz]; group⟩

/-- Step 4, part (d): restriction to `T` is a bijection from the continuous class functions on
`U(n)` to the continuous symmetric functions of `n` numbers of modulus `1`. -/
theorem functions (n : ℕ) : Set.BijOn (fun (f : U n → ℂ) (z : Fin n → Circle) => f (dia z))
    {f | Continuous f ∧ ∀ g s, f (s * g * s⁻¹) = f g}
    {h | Continuous h ∧ ∀ z (σ : Equiv.Perm (Fin n)), h (z ∘ σ) = h z} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro f ⟨cf, hf⟩
    refine ⟨cf.comp dia_cont, fun z σ => ?_⟩
    change f (dia (z ∘ σ)) = f (dia z)
    have := pm_dia σ.symm z
    rw [Equiv.symm_symm] at this
    rw [← this, hf]
  · rintro f ⟨-, hf⟩ f' ⟨-, hf'⟩ e
    funext g
    obtain ⟨s, z, rfl⟩ := diagonalise g
    rw [hf, hf']
    exact congrFun e z
  · rintro h ⟨ch, sh⟩
    choose s' z hsz using fun g : U n => diagonalise g
    let f : U n → ℂ := fun g => h (z g)
    -- `f` does not depend on the choice of the eigenvalues' order
    have well (g s : U n) (w : Fin n → Circle) (e : g = s * dia w * s⁻¹) : f g = h w := by
      obtain ⟨σ, hσ⟩ := same_entries w (z g) ((s' g)⁻¹ * s) (by
        have : s * dia w * s⁻¹ = s' g * dia (z g) * (s' g)⁻¹ := e.symm.trans (hsz g)
        calc _ = (s' g)⁻¹ * (s * dia w * s⁻¹) * s' g := by group
          _ = _ := by rw [this]; group)
      change h (z g) = h w
      rw [hσ, sh]
    refine ⟨f, ⟨?_, fun g s => ?_⟩, ?_⟩
    · -- continuity, by compactness and subsequences
      refine continuous_iff_seqContinuous.mpr fun u g hu => ?_
      refine tendsto_of_subseq_tendsto fun ns hns => ?_
      obtain ⟨⟨s0, z0⟩, -, φ, hφ, lim⟩ := isCompact_univ.tendsto_subseq
        (x := fun k => (s' (u (ns k)), z (u (ns k)))) fun _ => Set.mem_univ _
      refine ⟨φ, ?_⟩
      have l1 : Tendsto (fun k => s' (u (ns (φ k)))) atTop (𝓝 s0) :=
        (continuous_fst.tendsto _).comp lim
      have l2 : Tendsto (fun k => z (u (ns (φ k)))) atTop (𝓝 z0) :=
        (continuous_snd.tendsto _).comp lim
      have l3 := (l1.mul ((dia_cont.tendsto z0).comp l2)).mul l1.inv
      have l4 : Tendsto (fun k => u (ns (φ k))) atTop (𝓝 g) :=
        hu.comp (hns.comp hφ.tendsto_atTop)
      have e : g = s0 * dia z0 * s0⁻¹ :=
        tendsto_nhds_unique l4 (l3.congr fun k => (hsz _).symm)
      rw [well g s0 z0 e]
      exact (ch.tendsto z0).comp l2
    · refine well _ (s * s' g) (z g) ?_
      conv_lhs => rw [hsz g]
      group
    · funext w
      exact well _ 1 w (by simp)

/-- grp.lie.torus.proof. The four parts for the group `T` of the diagonal matrices in `U(n)`. -/
theorem torus (n : ℕ) :
    (∀ B : Subgroup (U n), (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → ∃ g, B ≤ conjT g) ∧
    ((∀ g : U n, (∀ t ∈ T n, g * t = t * g) → g ∈ T n) ∧
      ∀ C : Subgroup (U n), MaxAbelian C ↔ ∃ g, C = conjT g) ∧
    (Nonempty (N n ⧸ (T n).subgroupOf (N n) ≃* Equiv.Perm (Fin n)) ∧
      ∀ z w : Fin n → Circle,
        ((∃ g : U n, g * dia z * g⁻¹ = dia w) ↔ ∃ g ∈ N n, g * dia z * g⁻¹ = dia w) ∧
        ((∃ g : U n, g * dia z * g⁻¹ = dia w) ↔ ∃ σ : Equiv.Perm (Fin n), w = z ∘ σ)) ∧
    Set.BijOn (fun (f : U n → ℂ) (z : Fin n → Circle) => f (dia z))
      {f | Continuous f ∧ ∀ g s, f (s * g * s⁻¹) = f g}
      {h | Continuous h ∧ ∀ z (σ : Equiv.Perm (Fin n)), h (z ∘ σ) = h z} :=
  ⟨partA, ⟨centraliser, partB⟩, ⟨quotient n, conjugate⟩, functions n⟩

end Arche.Lessons.LieGroups.Torus
