import Arche.Lessons.InfiniteGalois.Profinite
import Arche.Lessons.Galois.Cyclotomic
import Arche.Lessons.Padic.InverseLimit
namespace Arche.Lessons.InfiniteGalois.CyclotomicTower
open IntermediateField Topology
open Arche.Lessons.Padic.InverseLimit (red close shrink radius)
set_option linter.unusedSectionVars false
variable (p : ℕ) [hp : Fact p.Prime]

instance (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩

/-! ### The fields -/

/-- `Q_n`, generated over `ℚ` by all `ζ` with `ζ^(p^n) = 1`. -/
noncomputable def Q (n : ℕ) : IntermediateField ℚ ℂ := adjoin ℚ {ζ | ζ ^ p ^ n = 1}

/-- `ζ_n = exp(2πi/p^n)`. -/
noncomputable def ζ (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ n : ℕ))

theorem primitive (n : ℕ) : IsPrimitiveRoot (ζ p n) (p ^ n) :=
  Complex.isPrimitiveRoot_exp _ (NeZero.ne _)

theorem ζ_succ (n : ℕ) : ζ p (n + 1) ^ p = ζ p n := by
  have h : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [ζ, ζ, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  field_simp
  ring

theorem Q_eq (n : ℕ) : Q p n = ℚ⟮ζ p n⟯ := by
  apply le_antisymm
  · refine adjoin_le_iff.mpr fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := (primitive p n).eq_pow_of_pow_eq_one hx
    exact pow_mem (mem_adjoin_simple_self ℚ _) i
  · exact adjoin_simple_le_iff.mpr (subset_adjoin _ _ (primitive p n).pow_eq_one)

theorem Q_mono {m n : ℕ} (h : m ≤ n) : Q p m ≤ Q p n := adjoin.mono _ _ _ fun x hx => by
  obtain ⟨k, hk⟩ := pow_dvd_pow p h
  change x ^ p ^ n = 1
  rw [hk, pow_mul, show x ^ p ^ m = 1 from hx, one_pow]

/-- The union `Q_∞` of all `Q_n`. -/
noncomputable def L : IntermediateField ℚ ℂ where
  carrier := {x | ∃ n, x ∈ Q p n}
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨max m n, mul_mem (Q_mono p (le_max_left m n) hm)
    (Q_mono p (le_max_right m n) hn)⟩
  add_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨max m n, add_mem (Q_mono p (le_max_left m n) hm)
    (Q_mono p (le_max_right m n) hn)⟩
  algebraMap_mem' a := ⟨0, (Q p 0).algebraMap_mem a⟩
  inv_mem' := fun _ ⟨n, hn⟩ => ⟨n, inv_mem hn⟩

theorem le (n : ℕ) : Q p n ≤ L p := fun _ hx => ⟨n, hx⟩

/-- `Q_n` as a subfield of `Q_∞`. -/
noncomputable abbrev QL (n : ℕ) : IntermediateField ℚ (L p) := (Q p n).restrict (le p n)
abbrev G := L p ≃ₐ[ℚ] L p

instance finiteLayer (n : ℕ) : FiniteDimensional ℚ (QL p n) := by
  have : FiniteDimensional ℚ (Q p n) := by
    rw [Q_eq]
    exact adjoin.finiteDimensional (((primitive p n).isIntegral (NeZero.pos _)).tower_top)
  exact (restrictAlgEquiv (le p n)).toLinearEquiv.finiteDimensional

instance galoisLayer (n : ℕ) : IsGalois ℚ (QL p n) := by
  have : IsGalois ℚ (Q p n) := by
    rw [Q_eq]
    exact (Galois.Cyclotomic.cyclotomicField (p ^ n)).2.2.1
  exact IsGalois.of_algEquiv (restrictAlgEquiv (le p n))

theorem cover (x : L p) : ∃ n, x ∈ QL p n := x.2.imp fun _ h => (mem_restrict _ x).mpr h
theorem QL_mono {m n : ℕ} (h : m ≤ n) : QL p m ≤ QL p n := fun x hx =>
  (mem_restrict _ x).mpr (Q_mono p h ((mem_restrict _ x).mp hx))

instance galois : IsGalois ℚ (L p) :=
  Shared.galoisUnion fun x => (cover p x).imp' (QL p) fun n h => ⟨h, galoisLayer p n⟩

/-- `ζ_n` in `Q_∞`. -/
noncomputable def z (n : ℕ) : L p := ⟨ζ p n, le p n (Q_eq p n ▸ mem_adjoin_simple_self ℚ _)⟩
theorem z_mem (n : ℕ) : z p n ∈ QL p n :=
  (mem_restrict _ _).mpr (Q_eq p n ▸ mem_adjoin_simple_self ℚ _)
theorem hz (n : ℕ) : IsPrimitiveRoot (z p n) (p ^ n) :=
  IsPrimitiveRoot.of_map_of_injective (f := (L p).val) (primitive p n) (L p).val.injective
theorem z_succ (n : ℕ) : z p (n + 1) ^ p = z p n := Subtype.ext (ζ_succ p n)

theorem pow_iff (n a b : ℕ) : z p n ^ a = z p n ^ b ↔ (a : ZMod (p ^ n)) = b := by
  rw [ZMod.natCast_eq_natCast_iff, (hz p n).eq_orderOf]
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ n, NeZero.pos _, (hz p n).pow_eq_one⟩).pow_eq_pow_iff_modEq

/-- Homomorphisms on `Q_n` that agree at `ζ_n` are equal. -/
theorem ext_layer {n : ℕ} (f g : QL p n →ₐ[ℚ] L p)
    (h : f ⟨z p n, z_mem p n⟩ = g ⟨z p n, z_mem p n⟩) : f = g := by
  let e := (equivOfEq (Q_eq p n).symm).trans (restrictAlgEquiv (le p n))
  have eq : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply adjoin_algHom_ext ℚ
    rintro _ rfl
    exact h
  exact AlgHom.ext fun x => by simpa using DFunLike.congr_fun eq (e.symm x)

theorem agree {σ τ : G p} {n : ℕ} (h : σ (z p n) = τ (z p n)) : ∀ x ∈ QL p n, σ x = τ x :=
  fun x hx => DFunLike.congr_fun (ext_layer p (σ.toAlgHom.comp (QL p n).val)
    (τ.toAlgHom.comp (QL p n).val) h) (⟨x, hx⟩ : QL p n)

/-! ### Step 1: the character -/

variable {p} in
theorem exponent (σ : G p) (n : ℕ) : ∃ r : ℕ, σ (z p n) = z p n ^ r := by
  obtain ⟨r, -, h⟩ := (hz p n).eq_pow_of_pow_eq_one (ξ := σ (z p n)) (by
    rw [← map_pow, (hz p n).pow_eq_one, map_one])
  exact ⟨r, h.symm⟩

variable {p} in
/-- The exponents `r_n` form a system of residues. -/
noncomputable def system (σ : G p) : Padic.InverseLimit.systems p :=
  ⟨fun n => ((exponent σ n).choose : ZMod (p ^ n)), fun n => by
    rw [map_natCast, ← pow_iff, ← (exponent σ n).choose_spec]
    conv_lhs => rw [← z_succ, ← pow_mul, mul_comm, pow_mul, ← (exponent σ (n + 1)).choose_spec,
      ← map_pow, z_succ]⟩

variable {p} in
/-- The `p`-adic integer with these residues. -/
noncomputable def χ₀ (σ : G p) : ℤ_[p] := (Padic.InverseLimit.realize (system σ)).choose

variable {p} in
theorem χ₀_iff (σ : G p) (n k : ℕ) : red p n (χ₀ σ) = k ↔ σ (z p n) = z p n ^ k := by
  have h : red p n (χ₀ σ) = ((exponent σ n).choose : ZMod (p ^ n)) :=
    congrFun (congrArg Subtype.val (Padic.InverseLimit.realize (system σ)).choose_spec) n
  rw [h, ← pow_iff, ← (exponent σ n).choose_spec]

variable {p} in
theorem χ₀_spec (σ : G p) (n : ℕ) : σ (z p n) = z p n ^ (red p n (χ₀ σ)).val :=
  (χ₀_iff σ n _).mp (ZMod.natCast_zmod_val _).symm

/-- A `p`-adic integer is determined by its residues. -/
theorem residues_unique {x y : ℤ_[p]} (h : ∀ n, red p n x = red p n y) : x = y :=
  Padic.InverseLimit.unique (Subtype.ext (funext h))

/-- `χ` is multiplicative and has values in the units. -/
noncomputable def χ : G p →* ℤ_[p]ˣ := MonoidHom.toHomUnits
  { toFun := χ₀
    map_one' := residues_unique p fun n => by
      rw [map_one, ← Nat.cast_one, χ₀_iff, pow_one]
      rfl
    map_mul' := fun σ τ => residues_unique p fun n => by
      rw [map_mul, ← ZMod.natCast_zmod_val (red p n (χ₀ σ)),
        ← ZMod.natCast_zmod_val (red p n (χ₀ τ)), ← Nat.cast_mul, χ₀_iff, AlgEquiv.mul_apply,
        χ₀_spec τ, map_pow, χ₀_spec σ, ← pow_mul] }

theorem χ_iff (σ : G p) (n k : ℕ) : red p n (χ p σ) = k ↔ σ (z p n) = z p n ^ k := χ₀_iff σ n k

/-- `σ(ζ) = ζ^r` for every `ζ` with `ζ^(p^n) = 1` and every integer `r ≡ χ(σ)`. -/
theorem χ_spec (σ : G p) (n : ℕ) (x : L p) (hx : x ^ p ^ n = 1) (r : ℤ)
    (hr : (r : ZMod (p ^ n)) = red p n (χ p σ)) : σ x = x ^ r := by
  obtain ⟨i, -, rfl⟩ := (hz p n).eq_pow_of_pow_eq_one hx
  let k := (red p n (χ p σ)).val
  have hk : red p n (χ p σ) = k := (ZMod.natCast_zmod_val _).symm
  rw [map_pow, (χ_iff p σ n k).mp hk]
  have dv : ((p ^ n : ℕ) : ℤ) ∣ r - k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hr, hk, Int.cast_natCast, sub_self]
  obtain ⟨t, ht⟩ := dv
  have nz : z p n ^ i ≠ 0 := pow_ne_zero _ ((hz p n).ne_zero (NeZero.ne _))
  rw [show r = k + (p ^ n : ℕ) * t by omega, zpow_add₀ nz, zpow_mul, zpow_natCast, zpow_natCast, hx,
    one_zpow, mul_one, ← pow_mul, ← pow_mul, mul_comm]

theorem χ_unique (σ : G p) (c : ℤ_[p]) (h : ∀ n (x : L p), x ^ p ^ n = 1 → ∀ r : ℤ,
    (r : ZMod (p ^ n)) = red p n c → σ x = x ^ r) : c = χ p σ := residues_unique p fun n => by
  have hc : red p n c = ((red p n c).val : ℕ) := (ZMod.natCast_zmod_val _).symm
  rw [hc, eq_comm, χ_iff]
  have := h n (z p n) (hz p n).pow_eq_one ((red p n c).val : ℤ) (by simp)
  rwa [zpow_natCast] at this

/-! ### Step 2: `χ` is bijective -/

theorem injective : Function.Injective (χ p) := by
  refine (injective_iff_map_eq_one _).mpr fun σ h => ?_
  ext1 x
  obtain ⟨n, hn⟩ := cover p x
  refine agree p (σ := σ) (τ := 1) ?_ x hn
  have : red p n (χ p σ) = (1 : ℕ) := by rw [h, Units.val_one, map_one, Nat.cast_one]
  rw [(χ_iff p σ n 1).mp this, pow_one]
  rfl

/-- Every unit modulo `p^n` occurs as an exponent on `Q_n`, by fld.galois.cyclotomic. -/
theorem layer (u : ℤ_[p]ˣ) (n : ℕ) : ∃ f : QL p n →ₐ[ℚ] L p,
    f ⟨z p n, z_mem p n⟩ = z p n ^ (red p n u).val := by
  obtain ⟨-, -, -, e, he⟩ := Galois.Cyclotomic.cyclotomicField (p ^ n)
  let v : (ZMod (p ^ n))ˣ := Units.map (red p n).toMonoidHom u
  let s : ℚ⟮ζ p n⟯ ≃ₐ[ℚ] ℚ⟮ζ p n⟯ := e.symm v
  have hs : s (AdjoinSimple.gen ℚ (ζ p n)) = AdjoinSimple.gen ℚ (ζ p n) ^ (red p n u).val := by
    have := he s
    rw [show e s = v from e.apply_symm_apply v] at this
    exact this
  let g := (equivOfEq (Q_eq p n).symm).trans (restrictAlgEquiv (le p n))
  refine ⟨((QL p n).val.comp (g.toAlgHom.comp s.toAlgHom)).comp g.symm.toAlgHom, ?_⟩
  have hg : g.symm ⟨z p n, z_mem p n⟩ = AdjoinSimple.gen ℚ (ζ p n) := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  change ((g (s (g.symm ⟨z p n, z_mem p n⟩)) : QL p n) : L p) = _
  rw [hg, hs, map_pow]
  rfl

theorem surjective : Function.Surjective (χ p) := by
  intro u
  choose f hf using layer p u
  -- the restriction of `σ_(n+1)` to `Q_n` is `σ_n`
  have next (n : ℕ) : (f (n + 1)).comp (inclusion (QL_mono p n.le_succ)) = f n := by
    apply ext_layer
    rw [hf]
    have h : inclusion (QL_mono p n.le_succ) ⟨z p n, z_mem p n⟩ =
        (⟨z p (n + 1), z_mem p (n + 1)⟩ : QL p (n + 1)) ^ p := Subtype.ext (z_succ p n).symm
    change f (n + 1) (inclusion (QL_mono p n.le_succ) ⟨z p n, z_mem p n⟩) = _
    rw [h, map_pow, hf, ← pow_mul, mul_comm, pow_mul, z_succ, pow_iff, ZMod.natCast_zmod_val,
      ← Padic.InverseLimit.reduce n.le_succ (u : ℤ_[p]),
      ← ZMod.natCast_zmod_val (red p (n + 1) (u : ℤ_[p])), map_natCast, ZMod.natCast_zmod_val]
  have up {m n : ℕ} (h : m ≤ n) (x : L p) (hm : x ∈ QL p m) :
      f n ⟨x, QL_mono p h hm⟩ = f m ⟨x, hm⟩ := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      exact (DFunLike.congr_fun (next n) (⟨x, QL_mono p h hm⟩ : QL p n)).trans ih
  obtain ⟨σ, hσ⟩ := Shared.glueHom (QL p) (fun x y => by
      obtain ⟨m, hm⟩ := cover p x
      obtain ⟨n, hn⟩ := cover p y
      exact ⟨max m n, QL_mono p (le_max_left m n) hm, QL_mono p (le_max_right m n) hn⟩) f
    fun m n x hm hn => (up (le_max_left m n) x hm).symm.trans (up (le_max_right m n) x hn)
  let τ : G p := AlgEquiv.ofBijective σ (Layers.bijective σ)
  refine ⟨τ, Units.ext (residues_unique p fun n => ?_)⟩
  rw [← ZMod.natCast_zmod_val (red p n (u : ℤ_[p])), χ_iff]
  exact (hσ n ⟨z p n, z_mem p n⟩).trans (hf n)

/-! ### Step 3: the subgroups and the topology -/

/-- An automorphism fixes `Q_n` exactly when `χ(σ) ≡ 1` modulo `p^n`. -/
theorem fixing_iff (σ : G p) (n : ℕ) :
    σ ∈ (QL p n).fixingSubgroup ↔ red p n (χ p σ) = 1 := by
  rw [← Nat.cast_one, χ_iff, pow_one, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h => h _ (z_mem p n), fun h => agree p (τ := 1) h⟩

theorem coset_iff (σ τ : G p) (n : ℕ) :
    (∀ x ∈ QL p n, τ x = σ x) ↔ red p n (χ p τ) = red p n (χ p σ) := by
  rw [← ZMod.natCast_zmod_val (red p n (χ p σ)), χ_iff,
    ← (χ_iff p σ n _).mp (ZMod.natCast_zmod_val _).symm]
  exact ⟨fun h => h _ (z_mem p n), agree p⟩

/-- The sets `x + p^n ℤ_p` are a basis at `x` for the topology of the absolute value. -/
theorem nhds_int (x : ℤ_[p]) (A : Set ℤ_[p]) :
    A ∈ 𝓝 x ↔ ∃ n, {y | red p n y = red p n x} ⊆ A := by
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    obtain ⟨n, hn⟩ := ((shrink (p := p)).eventually (gt_mem_nhds hε)).exists
    exact ⟨n, fun y hy => h (((close n y x).mp hy).trans_lt hn)⟩
  · rintro ⟨n, h⟩
    have pos : 0 < radius p n := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)) n
    exact ⟨_, pos, fun y hy => h ((close n y x).mpr (le_of_lt hy))⟩

/-- The same sets are a basis at a unit in the group of units. -/
theorem nhds_units (u : ℤ_[p]ˣ) (A : Set ℤ_[p]ˣ) :
    A ∈ 𝓝 u ↔ ∃ n, {v : ℤ_[p]ˣ | red p n v = red p n u} ⊆ A := by
  constructor
  · intro h
    rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at h
    obtain ⟨B, hB, sub⟩ := h
    obtain ⟨X, hX, Y, hY, le⟩ := mem_nhds_prod_iff.mp hB
    obtain ⟨m, hm⟩ := (nhds_int p _ X).mp hX
    obtain ⟨n, hn⟩ := (nhds_int p _ _).mp (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds
      (show Y ∈ 𝓝 (MulOpposite.op ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) from hY))
    refine ⟨max m n, fun v hv => sub (le (Set.mk_mem_prod (hm ?_) (hn ?_)))⟩
    · change red p m v = red p m u
      rw [← Padic.InverseLimit.reduce (le_max_left m n) (v : ℤ_[p]), show red p (max m n) v = _ from hv,
        Padic.InverseLimit.reduce (le_max_left m n)]
    · have h' : red p n v = red p n u := by
        rw [← Padic.InverseLimit.reduce (le_max_right m n) (v : ℤ_[p]),
          show red p (max m n) v = _ from hv, Padic.InverseLimit.reduce (le_max_right m n)]
      have h'' : Units.map (red p n).toMonoidHom v = Units.map (red p n).toMonoidHom u :=
        Units.ext h'
      have := congrArg (fun w : (ZMod (p ^ n))ˣ => ((w⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) h''
      simpa only [← map_inv] using! this
  · rintro ⟨n, h⟩
    exact Filter.mem_of_superset (Units.continuous_val.continuousAt.preimage_mem_nhds
      ((nhds_int p _ _).mpr ⟨n, subset_rfl⟩)) h

/-- The topology of the group of units is the one of the absolute value. -/
theorem units_topology : IsInducing (Units.val : ℤ_[p]ˣ → ℤ_[p]) := by
  refine isInducing_iff_nhds.mpr fun u => Filter.ext fun A => ?_
  rw [nhds_units, Filter.mem_comap]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨_, (nhds_int p _ _).mpr ⟨n, subset_rfl⟩, h⟩
  · rintro ⟨B, hB, h⟩
    obtain ⟨n, hn⟩ := (nhds_int p _ _).mp hB
    exact ⟨n, fun v hv => h (hn hv)⟩

/-- The cosets of the groups of the `Q_n` are a basis at `σ` in the Krull topology. -/
theorem nhds_gal (σ : G p) (A : Set (G p)) :
    A ∈ 𝓝 σ ↔ ∃ n, {τ | red p n (χ p τ) = red p n (χ p σ)} ⊆ A := by
  rw [Krull.mem_nhds]
  constructor
  · rintro ⟨E, fin, -, h⟩
    -- `E` is generated by finitely many elements, so it lies in some `Q_n`
    obtain ⟨T, hT⟩ := IntermediateField.essFiniteType_iff.mp
      (inferInstance : Algebra.EssFiniteType ℚ E)
    choose d hd using cover p
    have le : E ≤ QL p (T.sup d) := by
      rw [← hT]
      exact adjoin_le_iff.mpr fun x hx => QL_mono p (Finset.le_sup (f := d) hx) (hd x)
    exact ⟨_, fun τ hτ => h ((Krull.mem_coset E σ τ).mpr fun x hx =>
      (coset_iff p σ τ _).mpr hτ x (le hx))⟩
  · rintro ⟨n, h⟩
    exact ⟨QL p n, finiteLayer p n, galoisLayer p n, fun τ hτ =>
      h ((coset_iff p σ τ n).mp ((Krull.mem_coset _ σ τ).mp hτ))⟩

/-- The cyclotomic character as an isomorphism of topological groups. -/
noncomputable def character : G p ≃ₜ* ℤ_[p]ˣ :=
  { toMulEquiv := MulEquiv.ofBijective (χ p) ⟨injective p, surjective p⟩
    continuous_toFun := continuous_iff_continuousAt.mpr fun σ A hA => by
      obtain ⟨n, h⟩ := (nhds_units p _ A).mp hA
      exact (nhds_gal p σ _).mpr ⟨n, fun τ hτ => h hτ⟩
    continuous_invFun := by
      let e := MulEquiv.ofBijective (χ p) ⟨injective p, surjective p⟩
      change Continuous e.symm
      refine continuous_iff_continuousAt.mpr fun u A hA => ?_
      obtain ⟨n, h⟩ := (nhds_gal p _ A).mp hA
      refine Filter.mem_map.mpr ((nhds_units p u _).mpr ⟨n, fun v hv => h ?_⟩)
      change red p n (e (e.symm v) : ℤ_[p]ˣ) = red p n (e (e.symm u) : ℤ_[p]ˣ)
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hv }

/-- fld.infinite-galois.cyclotomic-tower.proof. -/
theorem cyclotomicTower :
    (∀ x, x ∈ L p ↔ ∃ n, x ∈ Q p n) ∧
    -- (a)
    IsGalois ℚ (L p) ∧
    (∀ σ : G p, ∃! c : ℤ_[p], ∀ n (x : L p), x ^ p ^ n = 1 → ∀ r : ℤ,
      (r : ZMod (p ^ n)) = PadicInt.toZModPow n c → σ x = x ^ r) ∧
    -- (b), where the values of `χ` are units
    (∃ χ : G p ≃ₜ* ℤ_[p]ˣ, (∀ σ n (x : L p), x ^ p ^ n = 1 → ∀ r : ℤ,
        (r : ZMod (p ^ n)) = PadicInt.toZModPow n (χ σ : ℤ_[p]) → σ x = x ^ r) ∧
      -- (c)
      ∀ n, 1 ≤ n → ∀ σ, σ ∈ ((Q p n).restrict (le p n)).fixingSubgroup ↔
        ∃ y : ℤ_[p], (χ σ : ℤ_[p]) = 1 + p ^ n * y) ∧
    IsInducing (Units.val : ℤ_[p]ˣ → ℤ_[p]) := by
  refine ⟨fun _ => Iff.rfl, galois p, fun σ => ⟨χ p σ, χ_spec p σ, χ_unique p σ⟩,
    ⟨character p, χ_spec p, fun n _ σ => ?_⟩, units_topology p⟩
  rw [fixing_iff]
  change _ ↔ ∃ y : ℤ_[p], (χ p σ : ℤ_[p]) = 1 + p ^ n * y
  rw [← sub_eq_zero, ← map_one (red p n), ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact exists_congr fun y => sub_eq_iff_eq_add'

/-- Closing remark of the statement: complex conjugation has `χ = -1`. -/
theorem conjugation : ∃ σ : G p, (∀ x : L p, (σ x : ℂ) = starRingEnd ℂ x) ∧
    character p σ = -1 := by
  let σ : G p := Layers.res (L p) (Complex.conjAe.restrictScalars ℚ)
  have h (x : L p) : (σ x : ℂ) = starRingEnd ℂ x := rfl
  refine ⟨σ, h, ?_⟩
  change χ p σ = -1
  refine Units.ext (χ_unique p σ _ fun n x hx r hr => ?_).symm
  have one : (x : ℂ) ^ p ^ n = 1 := congrArg Subtype.val hx
  have nz : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hx
    exact zero_ne_one hx
  have inv : σ x = x⁻¹ := Subtype.ext (by
    rw [h]
    have := Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one one (NeZero.ne _))
    exact this.symm)
  have dv : ((p ^ n : ℕ) : ℤ) ∣ r + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, hr]
    simp
  obtain ⟨t, ht⟩ := dv
  rw [inv, show r = (p ^ n : ℕ) * t + (-1) by omega, zpow_add₀ nz, zpow_mul, zpow_natCast, hx,
    one_zpow, one_mul, zpow_neg_one]

end Arche.Lessons.InfiniteGalois.CyclotomicTower
