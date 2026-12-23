import Mathlib

/-! Representations whose degree is divisible by the full power of p in the group order: the
reduction modulo the maximal ideal of a valuation ring is simple and projective. -/

namespace Arche.Lessons.ModularRepresentations.DefectZero

open Module Submodule IsLocalRing
noncomputable section

/-! ### Condition (1) of Higman's criterion for the trivial subgroup -/
section Higman
variable {K G M : Type*} [Field K] [Group G] [Fintype G] [AddCommGroup M] [Module K M]
  (ρ : Representation K G M)

omit [Fintype G] in
theorem act_act (g k : G) (x : M) : ρ g (ρ k x) = ρ (g * k) x := by rw [map_mul]; rfl

/-- If `∑ g θ g⁻¹ = 1`, then `M` is a direct summand of the free module `K[G] ⊗_K M`. -/
theorem projective_of_trace (θ : M →ₗ[K] M) (h : ∀ x, ∑ g, ρ g (θ (ρ g⁻¹ x)) = x) :
    Module.Projective (MonoidAlgebra K G) ρ.asModule := by
  let A := MonoidAlgebra K G
  let e := ρ.asModuleEquiv
  have hsm (g : G) (x : ρ.asModule) : MonoidAlgebra.single g (1 : K) • x = e.symm (ρ g (e x)) := by
    rw [ρ.single_smul, one_smul]; rfl
  -- the map `M → K[G] ⊗ M`
  let i₀ : ρ.asModule →ₗ[K] TensorProduct K A ρ.asModule :=
    ∑ g : G, (TensorProduct.mk K A ρ.asModule (MonoidAlgebra.single g 1)) ∘ₗ
      (e.symm.toLinearMap ∘ₗ θ ∘ₗ ρ g⁻¹ ∘ₗ e.toLinearMap)
  have hi₀ (x : ρ.asModule) : i₀ x =
      ∑ g : G, (MonoidAlgebra.single g (1 : K)) ⊗ₜ[K] e.symm (θ (ρ g⁻¹ (e x))) := by
    simp [i₀, LinearMap.sum_apply]
  have lin (g : G) (x : ρ.asModule) :
      i₀ (MonoidAlgebra.single g (1 : K) • x) = MonoidAlgebra.single g (1 : K) • i₀ x := by
    rw [hi₀, hi₀, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft g)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, MonoidAlgebra.single_mul_single, one_mul, hsm,
      e.apply_symm_apply, Equiv.coe_mulLeft, mul_inv_rev, act_act,
      inv_mul_cancel_right]
  let i : ρ.asModule →ₗ[A] TensorProduct K A ρ.asModule :=
    MonoidAlgebra.equivariantOfLinearOfComm i₀ lin
  -- the map `K[G] ⊗ M → M`
  let π : TensorProduct K A ρ.asModule →ₗ[A] ρ.asModule :=
    TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul K (Module.End K ρ.asModule)).flip LinearMap.id |> fun _ =>
        { toFun := fun a => { toFun := fun m => a • m
                              map_add' := fun x y => smul_add a x y
                              map_smul' := fun c x => smul_comm a c x }
          map_add' := fun a b => LinearMap.ext fun m => add_smul a b m
          map_smul' := fun a b => LinearMap.ext fun m => mul_smul a b m })
  refine Module.Projective.of_split i π (LinearMap.ext fun x => ?_)
  change π (i₀ x) = x
  rw [hi₀, map_sum]
  have (g : G) : π ((MonoidAlgebra.single g (1 : K)) ⊗ₜ[K] e.symm (θ (ρ g⁻¹ (e x)))) =
      e.symm (ρ g (θ (ρ g⁻¹ (e x)))) := by
    change MonoidAlgebra.single g (1 : K) • e.symm (θ (ρ g⁻¹ (e x))) = _
    rw [hsm, e.apply_symm_apply]
  rw [Finset.sum_congr rfl fun g _ => this g, ← map_sum, h (e x), e.symm_apply_apply]
end Higman

/-! ### Lattices and their reduction -/
section Lattice
variable {F G V : Type*} [Field F] (O : ValuationSubring F) [Group G] [AddCommGroup V]
  [Module F V] (ρ : Representation F G V)

/-- The action of `G` on a stable `O`-submodule. -/
def onLattice (L : Submodule O V) (h : ∀ g, ∀ v ∈ L, ρ g v ∈ L) : Representation O G L where
  toFun g := ((ρ g).restrictScalars O).restrict (h g)
  map_one' := by ext; simp
  map_mul' g k := LinearMap.ext fun x => Subtype.ext (by
    change ρ (g * k) x = ρ g (ρ k x)
    rw [act_act])

variable {O}
/-- `L/𝔪L`. -/
def Red (L : Submodule O V) := L ⧸ (maximalIdeal O • (⊤ : Submodule O L))

instance (L : Submodule O V) : AddCommGroup (Red L) :=
  inferInstanceAs (AddCommGroup (L ⧸ (maximalIdeal O • (⊤ : Submodule O L))))
instance (L : Submodule O V) : Module (ResidueField O) (Red L) :=
  inferInstanceAs (Module (O ⧸ maximalIdeal O) (L ⧸ (maximalIdeal O • (⊤ : Submodule O L))))

/-- The class of an element of `L` in `L/𝔪L`; it is linear over `O → O/𝔪`. -/
def toRed (L : Submodule O V) : L →ₛₗ[residue O] Red L where
  toFun x := Submodule.Quotient.mk x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toRed_surjective (L : Submodule O V) : Function.Surjective (toRed L) :=
  mkQ_surjective _

theorem toRed_eq_zero (L : Submodule O V) (x : L) :
    toRed L x = 0 ↔ x ∈ maximalIdeal O • (⊤ : Submodule O L) := Submodule.Quotient.mk_eq_zero _

/-- The map on `L/𝔪L` that belongs to an `O`-linear map on `L`. -/
def redMap (L : Submodule O V) (f : L →ₗ[O] L) : Red L →ₗ[ResidueField O] Red L where
  toFun := mapQ _ _ f (by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top)
  map_add' x y := map_add _ x y
  map_smul' c x := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    obtain ⟨x, rfl⟩ := toRed_surjective L x
    change toRed L (f (c • x)) = residue O c • toRed L (f x)
    rw [map_smul, LinearMap.map_smulₛₗ]

theorem redMap_apply (L : Submodule O V) (f : L →ₗ[O] L) (x : L) :
    redMap L f (toRed L x) = toRed L (f x) := rfl

/-- The action of `G` on `L/𝔪L` over the residue field. -/
def reduction (L : Submodule O V) (h : ∀ g, ∀ v ∈ L, ρ g v ∈ L) :
    Representation (ResidueField O) G (Red L) where
  toFun g := redMap L (onLattice O ρ L h g)
  map_one' := LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := toRed_surjective L x
    rw [redMap_apply, map_one]; rfl
  map_mul' g k := LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := toRed_surjective L x
    rw [redMap_apply, map_mul]; rfl

theorem reduction_apply (L : Submodule O V) (h : ∀ g, ∀ v ∈ L, ρ g v ∈ L) (g : G) (x : L) :
    reduction ρ L h g (toRed L x) = toRed L (onLattice O ρ L h g x) := rfl

variable (O)
/-! ### Step 1 -/

/-- Step 1. Generators of the smallest possible number are linearly independent. -/
theorem stable_lattice [Finite G] [FiniteDimensional F V] :
    ∃ b : Basis (Fin (finrank F V)) F V, ∀ g,
      (span O (Set.range b)).map ((ρ g).restrictScalars O) = span O (Set.range b) := by
  classical
  have := Fintype.ofFinite G
  let v := Module.finBasis F V
  let L : Submodule O V := span O (Set.range fun x : G × Fin (finrank F V) => ρ x.1 (v x.2))
  have stable (g : G) : L.map ((ρ g).restrictScalars O) = L := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(g * x.1, x.2), by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(g⁻¹ * x.1, x.2), by
        change ρ g (ρ (g⁻¹ * x.1) _) = _
        rw [act_act, mul_inv_cancel_left]⟩
  have ex : ∃ d, ∃ w : Fin d → V, span O (Set.range w) = L := by
    let e := Fintype.equivFin (G × Fin (finrank F V))
    refine ⟨_, fun k => (fun x : G × Fin (finrank F V) => ρ x.1 (v x.2)) (e.symm k), ?_⟩
    change span O (Set.range ((fun x : G × Fin (finrank F V) => ρ x.1 (v x.2)) ∘ e.symm)) = L
    rw [e.symm.surjective.range_comp]
  obtain ⟨d, ⟨w, hw⟩, least⟩ : ∃ d, (∃ w : Fin d → V, span O (Set.range w) = L) ∧
      ∀ m < d, ¬ ∃ w : Fin m → V, span O (Set.range w) = L :=
    ⟨Nat.find ex, Nat.find_spec ex, fun m hm => Nat.find_min ex hm⟩
  have ind : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hne
    obtain ⟨k, hk⟩ := hne
    -- a coefficient that divides all the others
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (c i))
      ⟨k, Finset.mem_univ k⟩
    have hcj : c j ≠ 0 := fun h => hk (by
      have := hj k (Finset.mem_univ k)
      rw [h, map_zero, nonpos_iff_eq_zero, map_eq_zero] at this
      exact this)
    have mem (i) : c i / c j ∈ O := by
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hj i (Finset.mem_univ i)) zero_le
    have wj : w j ∈ span O (w '' {i | i ≠ j}) := by
      have : w j = -∑ i ∈ Finset.univ.erase j, (⟨c i / c j, mem i⟩ : O) • w i := by
        have h1 : ∑ i, (c i / c j) • w i = 0 := by
          have := congrArg ((c j)⁻¹ • ·) hc
          simpa [Finset.smul_sum, smul_smul, div_eq_inv_mul] using this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), div_self hcj, one_smul] at h1
        exact eq_neg_of_add_eq_zero_left h1
      rw [this]
      refine neg_mem (sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, ?_, rfl⟩))
      exact Finset.ne_of_mem_erase hi
    -- one generator less is enough
    obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := j.2; omega⟩
    have card : Fintype.card {i : Fin d // i ≠ j} = d' := by
      rw [Fintype.card_subtype_compl]; simp [hd']
    let e := Fintype.equivFinOfCardEq card
    refine least d' (by omega) ⟨fun k => w (e.symm k), ?_⟩
    have : Set.range (fun k => w (e.symm k)) = w '' {i | i ≠ j} := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨_, (e.symm k).2, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨e ⟨i, hi⟩, by simp⟩
    rw [this, ← hw]
    refine le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    by_cases h : i = j
    · rw [h]; exact wj
    · exact subset_span ⟨i, h, rfl⟩
  have full : ⊤ ≤ span F (Set.range w) := by
    rw [← v.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    have : v i ∈ span O (Set.range w) := by
      rw [hw]; exact subset_span ⟨(1, i), by simp⟩
    exact Submodule.span_le_restrictScalars O F _ this
  let b := Basis.mk ind full
  have card : d = finrank F V := by simpa using (finrank_eq_card_basis b).symm
  refine ⟨b.reindex (finCongr card), fun g => ?_⟩
  have : Set.range (b.reindex (finCongr card)) = Set.range w := by
    rw [Basis.range_reindex, Basis.coe_mk]
  rw [this, hw, stable]

/-! ### Step 2 -/
variable [Fintype G]

/-- Schur's lemma and traces: `∑ g f g⁻¹ = (|G|/n) tr f`. -/
theorem average [IsAlgClosed F] [CharZero F] [FiniteDimensional F V] [ρ.IsIrreducible]
    (f : V →ₗ[F] V) (x : V) : ∑ g, ρ g (f (ρ g⁻¹ x)) =
      ((Fintype.card G : F) / finrank F V * LinearMap.trace F V f) • x := by
  let s : V →ₗ[F] V := ∑ g, ρ g ∘ₗ f ∘ₗ ρ g⁻¹
  have hs (x : V) : s x = ∑ g, ρ g (f (ρ g⁻¹ x)) := by simp [s, LinearMap.sum_apply]
  have comm (k : G) : s ∘ₗ ρ k = ρ k ∘ₗ s := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hs, hs, map_sum,
      ← Equiv.sum_comp (Equiv.mulLeft k)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Equiv.coe_mulLeft, act_act, mul_inv_rev, inv_mul_cancel_right, ← act_act]
  obtain ⟨γ, hγ⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 ⟨s, comm⟩
  have hγ' (x : V) : γ • x = s x := congrArg (fun t => t.toLinearMap x) hγ
  have hs' : s = γ • LinearMap.id := LinearMap.ext fun x => (hγ' x).symm
  have nz : (finrank F V : F) ≠ 0 := by
    have : Nontrivial V := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have : Nontrivial (Subrepresentation ρ) := inferInstance
      obtain ⟨a, b, hab⟩ := this
      exact hab (by
        ext x
        rw [Subsingleton.elim x 0]
        exact ⟨fun _ => b.toSubmodule.zero_mem, fun _ => a.toSubmodule.zero_mem⟩)
    exact_mod_cast finrank_pos.ne'
  have tr : γ * finrank F V = Fintype.card G * LinearMap.trace F V f := by
    have h := congrArg (LinearMap.trace F V) hs'
    rw [map_smul, LinearMap.trace_id, map_sum] at h
    rw [← smul_eq_mul, ← h]
    have (g : G) : LinearMap.trace F V (ρ g ∘ₗ f ∘ₗ ρ g⁻¹) = LinearMap.trace F V f := by
      rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
      have : ρ g⁻¹ ∘ₗ ρ g = LinearMap.id := by
        change ρ g⁻¹ * ρ g = 1
        rw [← map_mul, inv_mul_cancel, map_one]
      rw [this, LinearMap.comp_id]
    simp [this]
  rw [← hs, ← hγ']
  congr 1
  field_simp
  exact tr


/-- For a map `f` of `L` the sum of the `g f g⁻¹` is `c tr f`, with one unit `c` of `O`. -/
theorem average_lattice [IsAlgClosed F] [CharZero F] [FiniteDimensional F V] [ρ.IsIrreducible]
    {p a m : ℕ} [CharP (ResidueField O) p] (hG : Fintype.card G = p ^ a * m) (hm : ¬ p ∣ m)
    (hn : p ^ a ∣ finrank F V) (b : Basis (Fin (finrank F V)) F V)
    (h : ∀ g, ∀ v ∈ span O (Set.range b), ρ g v ∈ span O (Set.range b)) :
    ∃ c : O, IsUnit c ∧ ∀ (f : span O (Set.range b) →ₗ[O] span O (Set.range b)) (x),
      ∑ g, onLattice O ρ _ h g (f (onLattice O ρ _ h g⁻¹ x)) =
        (c * LinearMap.trace O _ f) • x := by
  classical
  let L := span O (Set.range b)
  let bL : Basis (Fin (finrank F V)) O L := b.restrictScalars O
  have hbL (i) : (bL i : V) = b i := Basis.restrictScalars_apply O b i
  let γ : F := (Fintype.card G : F) / finrank F V
  -- the formula in `V`
  have key (f : L →ₗ[O] L) (x : L) :
      ((∑ g, onLattice O ρ L h g (f (onLattice O ρ L h g⁻¹ x)) : L) : V) =
        (γ * (LinearMap.trace O L f : F)) • (x : V) := by
    let f' : V →ₗ[F] V := b.constr F fun i => (f (bL i) : V)
    have ext' (y : L) : f' y = f y := by
      have : f'.restrictScalars O ∘ₗ L.subtype = L.subtype ∘ₗ f := bL.ext fun i => by
        change f' (bL i) = f (bL i)
        rw [hbL, Basis.constr_basis]
      exact LinearMap.congr_fun this y
    have tr : LinearMap.trace F V f' = (LinearMap.trace O L f : F) := by
      rw [LinearMap.trace_eq_matrix_trace F b, LinearMap.trace_eq_matrix_trace O bL,
        Matrix.trace, Matrix.trace]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
        Basis.constr_basis]
      exact (Basis.restrictScalars_repr_apply O b (f (bL i)) i).symm
    have := average ρ f' x
    rw [tr] at this
    rw [← this]
    refine (map_sum L.subtype _ _).trans ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    exact congrArg (ρ g) (ext' (onLattice O ρ L h g⁻¹ x)).symm
  have npos : 0 < finrank F V := by
    by_contra h0
    have h0 : finrank F V = 0 := by omega
    have : Subsingleton V := finrank_zero_iff.mp h0
    have : Nontrivial (Subrepresentation ρ) := inferInstance
    obtain ⟨a, b, hab⟩ := this
    exact hab (by
      ext x
      rw [Subsingleton.elim x 0]
      exact ⟨fun _ => b.toSubmodule.zero_mem, fun _ => a.toSubmodule.zero_mem⟩)
  let k : Fin (finrank F V) := ⟨0, npos⟩
  -- the matrix unit at the first basis vector shows that `γ` is in `O`
  have mem : γ ∈ O := by
    let f : L →ₗ[O] L := (LinearMap.toSpanSingleton O L (bL k)) ∘ₗ bL.coord k
    have tr : LinearMap.trace O L f = 1 := by
      rw [LinearMap.trace_eq_matrix_trace O bL, Matrix.trace, Finset.sum_eq_single k]
      · simp [LinearMap.toMatrix_apply, f]
      · intro i _ hi
        simp [LinearMap.toMatrix_apply, f, Finsupp.single_eq_of_ne hi]
      · simp
    have h1 := key f (bL k)
    rw [tr, OneMemClass.coe_one, mul_one, hbL] at h1
    have h2 := (b.mem_span_iff_repr_mem O (γ • b k)).mp (h1 ▸ Subtype.property _) k
    rw [map_smul, smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at h2
    obtain ⟨y, hy⟩ := h2
    exact hy ▸ y.2
  -- it is a unit
  have unit : IsUnit (⟨γ, mem⟩ : O) := by
    obtain ⟨n', hn'⟩ := hn
    have hp : p ^ a ≠ 0 := by rintro h0; rw [hn', h0, zero_mul] at npos; exact lt_irrefl _ npos
    have hn0 : n' ≠ 0 := by rintro rfl; rw [hn', mul_zero] at npos; exact lt_irrefl _ npos
    have eq : (⟨γ, mem⟩ : O) * n' = m := Subtype.ext (by
      push_cast
      have h1 : (p : F) ^ a ≠ 0 := by exact_mod_cast hp
      have h2 : (n' : F) ≠ 0 := by exact_mod_cast hn0
      change (Fintype.card G : F) / finrank F V * n' = m
      rw [hG, hn']
      push_cast
      field_simp)
    have um : IsUnit (m : O) := by
      by_contra h
      have := (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr h)
      rw [map_natCast] at this
      exact hm ((CharP.cast_eq_zero_iff _ p m).mp this)
    rw [← eq] at um
    exact isUnit_of_mul_isUnit_left um
  refine ⟨⟨γ, mem⟩, unit, fun f x => Subtype.ext ?_⟩
  exact key f x

/-- Step 2, modulo `𝔪`: the same formula holds on `L/𝔪L`. -/
theorem average_reduction [IsAlgClosed F] [CharZero F] [FiniteDimensional F V] [ρ.IsIrreducible]
    {p a m : ℕ} [CharP (ResidueField O) p] (hG : Fintype.card G = p ^ a * m) (hm : ¬ p ∣ m)
    (hn : p ^ a ∣ finrank F V) (b : Basis (Fin (finrank F V)) F V)
    (h : ∀ g, ∀ v ∈ span O (Set.range b), ρ g v ∈ span O (Set.range b)) :
    ∃ c : ResidueField O, c ≠ 0 ∧
      Nonempty (Basis (Fin (finrank F V)) (ResidueField O) (Red (span O (Set.range b)))) ∧
      ∀ (f : Red (span O (Set.range b)) →ₗ[ResidueField O] Red (span O (Set.range b))) (x),
        ∑ g, reduction ρ _ h g (f (reduction ρ _ h g⁻¹ x)) =
          (c * LinearMap.trace (ResidueField O) _ f) • x := by
  classical
  obtain ⟨c, hc, hf⟩ := average_lattice O ρ hG hm hn b h
  let L := span O (Set.range b)
  let bL : Basis (Fin (finrank F V)) O L := b.restrictScalars O
  -- the classes of the basis of `L` are a basis
  have ind : LinearIndependent (ResidueField O) fun i => toRed L (bL i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose d hd using fun i => residue_surjective (R := O) (c i)
    have : toRed L (∑ i, d i • bL i) = 0 := by
      rw [map_sum, ← hc]
      exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smulₛₗ, hd]
    rw [toRed_eq_zero] at this
    have := (Submodule.map_smul'' (maximalIdeal O) (⊤ : Submodule O L) (bL.coord i)).le
      ⟨_, this, rfl⟩
    rw [← hd, residue_eq_zero_iff]
    have h2 : bL.coord i (∑ j, d j • bL j) = d i := by
      rw [Basis.coord_apply, Basis.repr_sum_self]
    rw [h2] at this
    exact Submodule.smul_le.mpr (fun r hr s _ => Ideal.mul_mem_right s _ hr) this
  have spans : ⊤ ≤ span (ResidueField O) (Set.range fun i => toRed L (bL i)) := by
    intro x _
    obtain ⟨x, rfl⟩ := toRed_surjective L x
    rw [← bL.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [LinearMap.map_smulₛₗ]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  let bR := Basis.mk ind spans
  have hbR (i) : bR i = toRed L (bL i) := Basis.mk_apply ind spans i
  refine ⟨residue O c, (residue_ne_zero_iff_isUnit c).mpr hc, ⟨bR⟩, fun f x => ?_⟩
  -- lift the map to `L`
  choose A hA using fun i j => residue_surjective (R := O) (bR.repr (f (bR j)) i)
  let fL : L →ₗ[O] L := bL.constr O fun j => ∑ i, A i j • bL i
  have lift (y : L) : f (toRed L y) = toRed L (fL y) := by
    rw [← bL.sum_repr y]
    simp only [map_sum, LinearMap.map_smulₛₗ, RingHom.id_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Basis.constr_basis, ← hbR, ← bR.sum_repr (f (bR j)), map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smulₛₗ, hA, ← hbR i]
  have tr : LinearMap.trace (ResidueField O) _ f = residue O (LinearMap.trace O L fL) := by
    rw [LinearMap.trace_eq_matrix_trace _ bR, LinearMap.trace_eq_matrix_trace O bL,
      Matrix.trace, Matrix.trace, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Basis.constr_basis, Basis.repr_sum_self, hA]
  obtain ⟨x, rfl⟩ := toRed_surjective L x
  rw [tr, ← map_mul, ← LinearMap.map_smulₛₗ, ← hf fL x, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [reduction_apply, lift, reduction_apply]

/-- `grp.modular-representations.defect-zero.proof`. -/
theorem defectZero [IsAlgClosed F] [CharZero F] [FiniteDimensional F V] [ρ.IsIrreducible]
    {p a m : ℕ} [CharP (ResidueField O) p] (hG : Fintype.card G = p ^ a * m) (hm : ¬ p ∣ m)
    (hn : p ^ a ∣ finrank F V) :
    (∃ b : Basis (Fin (finrank F V)) F V, ∀ g,
      (span O (Set.range b)).map ((ρ g).restrictScalars O) = span O (Set.range b)) ∧
    ∀ b : Basis (Fin (finrank F V)) F V,
      (∀ g, (span O (Set.range b)).map ((ρ g).restrictScalars O) = span O (Set.range b)) →
      ∃ h : ∀ g, ∀ v ∈ span O (Set.range b), ρ g v ∈ span O (Set.range b),
        (reduction ρ _ h).IsIrreducible ∧
        Module.Projective (MonoidAlgebra (ResidueField O) G) (reduction ρ _ h).asModule := by
  classical
  refine ⟨stable_lattice O ρ, fun b hb => ?_⟩
  have h : ∀ g, ∀ v ∈ span O (Set.range b), ρ g v ∈ span O (Set.range b) := fun g v hv => by
    have : ρ g v ∈ (span O (Set.range b)).map ((ρ g).restrictScalars O) := ⟨v, hv, rfl⟩
    rwa [hb] at this
  refine ⟨h, ?_⟩
  obtain ⟨c, hc, ⟨bR⟩, avg⟩ := average_reduction O ρ hG hm hn b h
  let k := ResidueField O
  let M := Red (span O (Set.range b))
  have : FiniteDimensional k M := Module.Finite.of_basis bR
  -- the projection onto the line of a nonzero vector has the trace `1`
  have line (u : M) (hu : u ≠ 0) : ∃ φ : Module.Dual k M,
      LinearMap.trace k M (LinearMap.toSpanSingleton k M u ∘ₗ φ) = 1 := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hu
    refine ⟨(φ u)⁻¹ • φ, ?_⟩
    rw [LinearMap.trace_comp_comm']
    have : ((φ u)⁻¹ • φ) ∘ₗ LinearMap.toSpanSingleton k M u = LinearMap.id := by
      ext; simp [hφ]
    rw [this, LinearMap.trace_id, finrank_self, Nat.cast_one]
  have nt : Nontrivial M := by
    have : 0 < finrank F V := by
      by_contra h0
      have h0 : finrank F V = 0 := by omega
      have : Subsingleton V := finrank_zero_iff.mp h0
      obtain ⟨s, t, hst⟩ := (inferInstance : Nontrivial (Subrepresentation ρ))
      exact hst (by
        ext x
        rw [Subsingleton.elim x 0]
        exact ⟨fun _ => t.toSubmodule.zero_mem, fun _ => s.toSubmodule.zero_mem⟩)
    exact ⟨bR ⟨0, this⟩, 0, bR.ne_zero _⟩
  constructor
  · -- Step 3
    have all (U : Subrepresentation (reduction ρ _ h)) (hU : U ≠ ⊥) : U = ⊤ := by
      obtain ⟨u, hu, hne⟩ : ∃ u ∈ U.toSubmodule, u ≠ 0 := by
        by_contra! h0
        exact hU (Subrepresentation.toSubmodule_injective
          ((Submodule.eq_bot_iff _).mpr h0))
      obtain ⟨φ, hφ⟩ := line u hne
      refine Subrepresentation.toSubmodule_injective (top_unique fun x _ => ?_)
      have := avg (LinearMap.toSpanSingleton k M u ∘ₗ φ) x
      rw [hφ, mul_one] at this
      have hx : c • x ∈ U.toSubmodule := by
        rw [← this]
        exact sum_mem fun g _ => U.apply_mem_toSubmodule g (U.toSubmodule.smul_mem _ hu)
      simpa [smul_smul, hc] using U.toSubmodule.smul_mem c⁻¹ hx
    have : Nontrivial (Subrepresentation (reduction ρ _ h)) := by
      refine ⟨⊥, ⊤, fun e => ?_⟩
      obtain ⟨x, hx⟩ := exists_ne (0 : M)
      have : x ∈ (⊥ : Subrepresentation (reduction ρ _ h)).toSubmodule := by
        rw [e]; exact Submodule.mem_top
      exact hx ((Submodule.mem_bot _).mp this)
    exact ⟨fun U => or_iff_not_imp_left.mpr (all U)⟩
  · -- Step 4
    obtain ⟨u, hu⟩ := exists_ne (0 : M)
    obtain ⟨φ, hφ⟩ := line u hu
    refine projective_of_trace _ (c⁻¹ • (LinearMap.toSpanSingleton k M u ∘ₗ φ)) fun x => ?_
    have := avg (c⁻¹ • (LinearMap.toSpanSingleton k M u ∘ₗ φ)) x
    rwa [map_smul, hφ, smul_eq_mul, mul_one, mul_inv_cancel₀ hc, one_smul] at this

end Lattice
end
end Arche.Lessons.ModularRepresentations.DefectZero
