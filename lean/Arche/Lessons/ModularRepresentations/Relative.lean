import Arche.Lessons.ModularRepresentations.Shared

namespace Arche.Lessons.ModularRepresentations.Relative

open MonoidAlgebra Shared
noncomputable section
universe u v w

variable {k : Type*} [CommRing k] {G : Type*} [Group G] [Finite G] {H : Subgroup G}
variable {M N L Y : Type*}
  [AddCommGroup M] [Module k[G] M] [Module k[H] M] [IsScalarTower k[H] k[G] M]
  [AddCommGroup N] [Module k[G] N] [Module k[H] N] [IsScalarTower k[H] k[G] N]
  [AddCommGroup L] [Module k[G] L] [Module k[H] L] [IsScalarTower k[H] k[G] L]

/-- The element `g` of `k[G]`. -/
abbrev el (k : Type*) [CommRing k] {G : Type*} [Group G] (g : G) : k[G] := single g 1

omit [Finite G] in
theorem el_mul (a b : G) : el k a * el k b = el k (a * b) := by
  rw [el, single_mul_single, one_mul]
omit [Finite G] in
theorem el_smul (a b : G) (m : M) : el k a • el k b • m = el k (a * b) • m := by
  rw [smul_smul, el_mul]
omit [Finite G] in
theorem el_one_smul (m : M) : el k (1 : G) • m = m := one_smul k[G] m

omit [Finite G] in
/-- A `k[H]`-linear map commutes with `h ∈ H`. -/
theorem map_el (θ : M →ₗ[k[H]] N) (h : H) (m : M) : θ (el k (h : G) • m) = el k (h : G) • θ m := by
  have e : incl k H (single h 1) = el k (h : G) := by simp [incl, el]
  rw [← e, ← res_smul, ← res_smul, map_smul]

omit [Finite G] in
/-- A map that commutes with the elements of `G` and the scalars is `k[G]`-linear. -/
theorem smul_of_el (f : M →+ N) (hg : ∀ (g : G) m, f (el k g • m) = el k g • f m)
    (hc : ∀ (c : k) m, f ((single 1 c : k[G]) • m) = (single 1 c : k[G]) • f m)
    (x : k[G]) (m : M) : f (x • m) = x • f m := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_smul, map_add, hx, hy, add_smul]
  | single g c =>
    have e : (single g c : k[G]) = single 1 c * el k g := by
      rw [el, single_mul_single, one_mul, mul_one]
    rw [e, mul_smul, hc, hg, mul_smul]

/-! ### Step 1: the trace -/

/-- One summand `g θ g⁻¹`. -/
def conj (θ : M →ₗ[k[H]] N) (g : G) : M →+ N :=
  (smulAddHom k[G] N (el k g)).comp (θ.toAddMonoidHom.comp (smulAddHom k[G] M (el k g⁻¹)))

omit [Finite G] in
omit [IsScalarTower k[H] k[G] M] [IsScalarTower k[H] k[G] N] in
theorem conj_apply (θ : M →ₗ[k[H]] N) (g : G) (m : M) :
    conj θ g m = el k g • θ (el k g⁻¹ • m) := rfl

omit [Finite G] in
/-- `g h θ h⁻¹ g⁻¹ = g θ g⁻¹`. -/
theorem conj_mul (θ : M →ₗ[k[H]] N) (g : G) (h : H) : conj θ (g * h) = conj θ g := by
  ext m
  rw [conj_apply, conj_apply, mul_inv_rev, ← el_smul, ← el_mul, mul_smul]
  have := map_el θ h⁻¹ (el k g⁻¹ • m)
  rw [Subgroup.coe_inv] at this
  rw [this, el_smul (h : G), mul_inv_cancel, el_one_smul]

omit [Finite G] in
theorem conj_congr (θ : M →ₗ[k[H]] N) {a b : G} (h : (a : G ⧸ H) = b) : conj θ a = conj θ b := by
  have := conj_mul θ a ⟨a⁻¹ * b, QuotientGroup.eq.mp h⟩
  rwa [mul_inv_cancel_left, eq_comm] at this

/-- `∑ g_i θ g_i⁻¹` for a choice `r` of representatives of the cosets `g H`. -/
def trSum (r : G ⧸ H → G) (θ : M →ₗ[k[H]] N) : M →+ N :=
  letI := Fintype.ofFinite (G ⧸ H)
  ∑ c, conj θ (r c)

/-- The sum does not depend on the representatives. -/
theorem trSum_eq {r r' : G ⧸ H → G} (hr : ∀ c, (r c : G ⧸ H) = c) (hr' : ∀ c, (r' c : G ⧸ H) = c)
    (θ : M →ₗ[k[H]] N) : trSum r θ = trSum r' θ := by
  unfold trSum
  exact Finset.sum_congr rfl fun c _ => conj_congr θ ((hr c).trans (hr' c).symm)

/-- `Tr(θ)` is `k[G]`-linear. -/
theorem trSum_smul (r : G ⧸ H → G) (hr : ∀ c, (r c : G ⧸ H) = c) (θ : M →ₗ[k[H]] N) (x : k[G])
    (m : M) : trSum r θ (x • m) = x • trSum r θ m := by
  let _ := Fintype.ofFinite (G ⧸ H)
  refine smul_of_el (trSum r θ) (fun g m => ?_) (fun c m => ?_) x m
  · -- the elements `g⁻¹ g_i` also represent the cosets
    simp only [trSum, AddMonoidHom.finsetSum_apply, Finset.smul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun c => ?_
    have e : ((g⁻¹ * r c : G) : G ⧸ H) = r (g⁻¹ • c) := by
      rw [hr]
      conv_rhs => rw [← hr c]
      rfl
    change _ = el k g • conj θ (r (g⁻¹ • c)) m
    rw [← conj_congr θ e, conj_apply, conj_apply, el_smul, el_smul, mul_inv_cancel_left, mul_inv_rev,
      inv_inv]
  · simp only [trSum, AddMonoidHom.finsetSum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have cen (g : G) : (single 1 c : k[G]) * el k g = el k g * single 1 c := by
      rw [el, single_mul_single, single_mul_single, one_mul, mul_one, one_mul, mul_one]
    have hs (m : M) : θ ((single 1 c : k[G]) • m) = (single 1 c : k[G]) • θ m := by
      have e : incl k H (single 1 c) = single 1 c := by simp [incl]
      rw [← e, ← res_smul, ← res_smul, map_smul]
    rw [conj_apply, conj_apply, smul_smul, ← cen, mul_smul, hs, smul_smul, smul_smul, cen]

/-- The trace `Tr(θ)` of a `k[H]`-linear map between `k[G]`-modules, as a `k[G]`-linear map. -/
def Tr (θ : M →ₗ[k[H]] N) : M →ₗ[k[G]] N :=
  { trSum Quotient.out θ with
    map_smul' := trSum_smul _ (fun c => QuotientGroup.out_eq' c) θ }

/-- `Tr(θ) = ∑ g_i θ g_i⁻¹` for every choice of representatives. -/
theorem Tr_apply [Fintype (G ⧸ H)] (r : G ⧸ H → G) (hr : ∀ c, (r c : G ⧸ H) = c)
    (θ : M →ₗ[k[H]] N) (m : M) : Tr θ m = ∑ c, el k (r c) • θ (el k (r c)⁻¹ • m) := by
  change trSum Quotient.out θ m = _
  rw [trSum_eq (fun c => QuotientGroup.out_eq' c) hr, trSum, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- `Tr(α θ β) = α Tr(θ) β` for `k[G]`-linear `α` and `β`. -/
theorem Tr_comp {L' : Type*} [AddCommGroup L'] [Module k[G] L'] [Module k[H] L']
    [IsScalarTower k[H] k[G] L'] (α : N →ₗ[k[G]] L) (θ : M →ₗ[k[H]] N) (β : L' →ₗ[k[G]] M) :
    Tr (α.restrictScalars k[H] ∘ₗ θ ∘ₗ β.restrictScalars k[H]) = α ∘ₗ Tr θ ∘ₗ β := by
  let _ := Fintype.ofFinite (G ⧸ H)
  ext m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Tr_apply _ fun c => QuotientGroup.out_eq' c,
    Tr_apply _ fun c => QuotientGroup.out_eq' c, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

/-! ### The four conditions -/
section Conditions
variable (k H M)

/-- (1) The identity is a trace. -/
def IsTrace : Prop := ∃ θ : M →ₗ[k[H]] M, Tr θ = LinearMap.id

/-- (2) A surjection to `M` that splits over `H` splits over `G`; `X` runs over a given universe. -/
def Splits : Prop := ∀ (X : Type w) [AddCommGroup X] [Module k[G] X] [Module k[H] X]
  [IsScalarTower k[H] k[G] X] (π : X →ₗ[k[G]] M), Function.Surjective π →
  (∃ σ : M →ₗ[k[H]] X, π.restrictScalars k[H] ∘ₗ σ = LinearMap.id) →
  ∃ σ' : M →ₗ[k[G]] X, π ∘ₗ σ' = LinearMap.id
end Conditions

/-- Step 2: (1) implies (2), for modules `X` in every universe. -/
theorem splits_of_isTrace (h : IsTrace k H M) : Splits.{w} k H M := by
  obtain ⟨θ, hθ⟩ := h
  rintro X _ _ _ _ π - ⟨σ, hσ⟩
  refine ⟨Tr (σ ∘ₗ θ), ?_⟩
  have h := Tr_comp π (σ ∘ₗ θ) (LinearMap.id : M →ₗ[k[G]] M)
  rw [LinearMap.comp_id] at h
  have e : π.restrictScalars k[H] ∘ₗ (σ ∘ₗ θ) ∘ₗ
      (LinearMap.id : M →ₗ[k[G]] M).restrictScalars k[H] = θ := by
    ext m
    exact LinearMap.congr_fun hσ (θ m)
  rw [← h, e, hθ]

/-! ### Step 3 -/
section Induced

instance (V : Type*) [AddCommGroup V] [Module k[H] V] : Module k[H] (Ind k H V) :=
  Module.compHom _ (incl k H)
instance (V : Type*) [AddCommGroup V] [Module k[H] V] : IsScalarTower k[H] k[G] (Ind k H V) :=
  isScalarTower_res k H _

/-- The `k[H]`-linear map `n ↦ 1 ⊗ n`. -/
def one {k : Type*} [CommRing k] {G : Type*} [Group G] {H : Subgroup G} (W : Type*) [AddCommGroup W]
    [Module k[H] W] : W →ₗ[k[H]] Ind k H W where
  toFun := Ind.tmul k H 1
  map_add' := Ind.tmul_add k H 1
  map_smul' a n := by
    rw [← Ind.balanced, one_mul, RingHom.id_apply]
    change _ = incl k H a • Ind.tmul k H 1 n
    rw [Ind.smul_tmul, mul_one]

/-- Step 3: (2) implies (3), by the surjection `g ⊗ m ↦ g m`. -/
theorem isSummand_of_splits {k : Type u} [CommRing k] {G : Type v} [Group G] {H : Subgroup G}
    {M : Type w} [AddCommGroup M] [Module k[G] M] [Module k[H] M] [IsScalarTower k[H] k[G] M]
    (h : Splits.{max u v w} k H M) : IsSummand k[G] M (Ind k H M) := by
  let π : Ind k H M →ₗ[k[G]] M := Ind.lift k H LinearMap.id
  let σ : M →ₗ[k[H]] Ind k H M := one M
  have e : π.restrictScalars k[H] ∘ₗ σ = LinearMap.id := by
    ext m; exact one_smul k[G] m
  obtain ⟨σ', h'⟩ := h (Ind k H M) π (fun m => ⟨σ m, LinearMap.congr_fun e m⟩) ⟨σ, e⟩
  exact isSummand_iff.mpr ⟨σ', π, h'⟩

/-! ### Step 4 -/

/-- The part of an element of `k[G]` that is supported on `H`. -/
def part (k : Type*) [CommRing k] {G : Type*} [Group G] (H : Subgroup G) : k[G] →+ k[G] := by
  classical
  exact (coeffAddEquiv.symm.toAddMonoidHom.comp (Finsupp.filterAddHom (· ∈ H))).comp
    coeffAddEquiv.toAddMonoidHom

omit [Finite G] in
theorem part_single_mem {g : G} (h : g ∈ H) (c : k) : part k H (single g c) = single g c := by
  classical
  apply coeff_injective
  exact Finsupp.filter_single_of_pos _ h
omit [Finite G] in
theorem part_single_notMem {g : G} (h : g ∉ H) (c : k) : part k H (single g c) = 0 := by
  classical
  apply coeff_injective
  exact Finsupp.filter_single_of_neg _ h

omit [Finite G] in
/-- `H` permutes the other cosets, so the projection is linear over `k[H]` on both sides. -/
theorem part_mul (x : k[G]) (a : k[H]) : part k H (x * incl k H a) = part k H x * incl k H a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | single h c =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | single g d =>
      have e : incl k H (single h c) = single (h : G) c := by simp [incl]
      rw [e, single_mul_single]
      by_cases hg : g ∈ H
      · rw [part_single_mem hg, part_single_mem (H.mul_mem hg h.2), single_mul_single]
      · rw [part_single_notMem hg, part_single_notMem (fun h' => hg ((H.mul_mem_cancel_right h.2).mp h')),
          zero_mul]
omit [Finite G] in
theorem mul_part (x : k[G]) (a : k[H]) : part k H (incl k H a * x) = incl k H a * part k H x := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | single h c =>
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | single g d =>
      have e : incl k H (single h c) = single (h : G) c := by simp [incl]
      rw [e, single_mul_single]
      by_cases hg : g ∈ H
      · rw [part_single_mem hg, part_single_mem (H.mul_mem h.2 hg), single_mul_single]
      · rw [part_single_notMem hg, part_single_notMem (fun h' => hg ((H.mul_mem_cancel_left h.2).mp h')),
          mul_zero]

variable (V : Type*) [AddCommGroup V] [Module k[H] V]

/-- The projection `θ₀` of `k[G] ⊗ V` to `1 ⊗ V`, which is `0` on the other summands `g_i ⊗ V`. -/
def proj : Ind k H V →ₗ[k[H]] Ind k H V :=
  let f := Ind.liftAdd k H (N := V)
    { toFun := fun x =>
        { toFun := fun n => Ind.tmul k H (part k H x) n
          map_zero' := Ind.tmul_zero k H _
          map_add' := Ind.tmul_add k H _ }
      map_zero' := by
        ext n; simpa using Ind.add_tmul k H (0 : k[G]) 0 n
      map_add' := fun x y => by
        ext n; simpa using Ind.add_tmul k H (part k H x) (part k H y) n }
    (fun x a n => by
      change Ind.tmul k H (part k H (x * incl k H a)) n = Ind.tmul k H (part k H x) (a • n)
      rw [part_mul, Ind.balanced])
  { f with
    map_smul' := fun a z => by
      change f (incl k H a • z) = incl k H a • f z
      induction z using Ind.induction with
      | t x n =>
        rw [Ind.smul_tmul]
        change Ind.tmul k H (part k H _) n = _ • Ind.tmul k H (part k H x) n
        rw [mul_part, Ind.smul_tmul]
      | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb] }

omit [Finite G] in
theorem proj_tmul (x : k[G]) (n : V) : proj V (Ind.tmul k H x n) = Ind.tmul k H (part k H x) n := rfl

/-- `g_i θ₀ g_i⁻¹` is the projection to `g_i ⊗ V`, so `Tr(θ₀) = 1`. -/
theorem Tr_proj : Tr (proj (k := k) (H := H) V) = LinearMap.id := by
  let _ := Fintype.ofFinite (G ⧸ H)
  ext z
  rw [LinearMap.id_apply]
  induction z using Ind.induction with
  | add a b ha hb => rw [map_add, ha, hb]
  | t x n =>
    induction x using MonoidAlgebra.induction_linear with
    | zero =>
      rw [Ind.zero_tmul, map_zero]
    | add x y hx hy => rw [Ind.add_tmul, map_add, hx, hy]
    | single g c =>
      rw [Tr_apply Quotient.out fun c => QuotientGroup.out_eq' c, Finset.sum_eq_single (g : G ⧸ H)]
      · have h : (g : G ⧸ H).out⁻¹ * g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
        rw [Ind.smul_tmul, proj_tmul, single_mul_single, part_single_mem h, Ind.smul_tmul,
          single_mul_single, mul_inv_cancel_left, one_mul, one_mul]
      · intro d _ hd
        have h : d.out⁻¹ * g ∉ H := fun h => hd (by
          rw [← QuotientGroup.out_eq' d]; exact QuotientGroup.eq.mpr h)
        rw [Ind.smul_tmul, proj_tmul, single_mul_single, part_single_notMem h, Ind.zero_tmul,
          smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

variable {V}
/-- Step 4: (4) implies (1). -/
theorem isTrace_of_isSummand (h : IsSummand k[G] M (Ind k H V)) : IsTrace k H M := by
  obtain ⟨i, q, hq⟩ := isSummand_iff.mp h
  refine ⟨q.restrictScalars k[H] ∘ₗ proj V ∘ₗ i.restrictScalars k[H], ?_⟩
  rw [Tr_comp, Tr_proj, LinearMap.id_comp, hq]

end Induced

/-- Step 5: if the index is invertible in `k`, every module satisfies (1), with `θ = 1/n`. -/
theorem isTrace_of_isUnit_index (h : IsUnit (H.index : k)) : IsTrace k H M := by
  let _ := Fintype.ofFinite (G ⧸ H)
  obtain ⟨c, hc⟩ := h.exists_right_inv
  have cen (a : k[H]) : incl k H a * (single 1 c : k[G]) = single 1 c * incl k H a :=
    (single_one_comm c _).symm
  let θ : M →ₗ[k[H]] M :=
    { toFun := fun m => (single 1 c : k[G]) • m
      map_add' := smul_add _
      map_smul' := fun a m => by
        rw [res_smul, RingHom.id_apply, res_smul, smul_smul, smul_smul, cen] }
  refine ⟨θ, ?_⟩
  ext m
  rw [Tr_apply Quotient.out fun c => QuotientGroup.out_eq' c]
  have e (g : G) : el k g • θ (el k g⁻¹ • m) = (single 1 c : k[G]) • m := by
    change el k g • (single 1 c : k[G]) • el k g⁻¹ • m = _
    rw [smul_smul, smul_smul, single_mul_single, single_mul_single]
    simp
  simp only [e, Finset.sum_const, Finset.card_univ, LinearMap.id_apply]
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index, ← Nat.cast_smul_eq_nsmul k[G], smul_smul,
    natCast_def, single_mul_single, hc, one_mul]
  exact one_smul k[G] m

/-- Step 5 for a Sylow subgroup. -/
theorem isTrace_sylow (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p] {G : Type*} [Group G]
    [Finite G] (P : Sylow p G) (M : Type*) [AddCommGroup M] [Module K[G] M] [Module K[P] M]
    [IsScalarTower K[P] K[G] M] : IsTrace K (P : Subgroup G) M :=
  isTrace_of_isUnit_index (isUnit_iff_ne_zero.mpr fun h =>
    P.not_dvd_index ((CharP.cast_eq_zero_iff K p _).mp h))

/-- grp.modular-representations.relative.proof: the trace is independent of the representatives and
`k[G]`-linear, the four conditions are equivalent, and they hold if the index is invertible in `k`,
in particular for a Sylow `p`-subgroup in characteristic `p`. -/
theorem higman (k : Type u) [CommRing k] (G : Type v) [Group G] [Finite G] (H : Subgroup G)
    [Fintype (G ⧸ H)] (M : Type w) [AddCommGroup M] [Module k[G] M] [Module k[H] M]
    [IsScalarTower k[H] k[G] M] :
    (∀ (θ : M →ₗ[k[H]] M) (r : G ⧸ H → G), (∀ c, (r c : G ⧸ H) = c) →
      ∀ m, Tr θ m = ∑ c, (single (r c) 1 : k[G]) • θ ((single (r c)⁻¹ 1 : k[G]) • m)) ∧
    [IsTrace k H M,
      Splits.{max u v w} k H M,
      IsSummand k[G] M (Ind k H M),
      ∃ (N : Type w) (_ : AddCommGroup N) (_ : Module k[H] N), IsSummand k[G] M (Ind k H N)].TFAE ∧
    (IsUnit (H.index : k) → IsTrace k H M) ∧
    (∀ p : ℕ, p.Prime → IsField k → CharP k p → (∃ P : Sylow p G, (P : Subgroup G) = H) →
      IsTrace k H M) := by
  refine ⟨fun θ r hr m => Tr_apply r hr θ m, ?_, isTrace_of_isUnit_index, ?_⟩
  · tfae_have 1 → 2 := splits_of_isTrace
    tfae_have 2 → 3 := isSummand_of_splits
    tfae_have 3 → 4 := fun h => ⟨M, _, _, h⟩
    tfae_have 4 → 1 := fun ⟨N, _, _, h⟩ => isTrace_of_isSummand h
    tfae_finish
  · rintro p hp hk _ ⟨P, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    let := hk.toField
    exact isTrace_sylow p P M

end
end Arche.Lessons.ModularRepresentations.Relative
