import Arche.Lessons.ModulesPid.Smith

/-!
# The subgroups of a finite abelian group turned upside down

A subgroup of `ℤᵏ / Cℤᵏ`, where `C` is diagonal, is a factorisation `C = A B` of integer matrices.
Transposing the factorisation turns the lattice of subgroups upside down.
-/

namespace Arche.Lessons.Next.N2Sums.TurnedOver

open Matrix

/-- Integer `k × k` matrices. -/
abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℤ

variable {k : ℕ}

/-- The subgroup `Aℤᵏ` of `ℤᵏ`, whose elements are written as columns. -/
def im (A : Mat k) : AddSubgroup (Fin k → ℤ) := A.mulVecLin.toAddMonoidHom.range

theorem mem_im {A : Mat k} {v : Fin k → ℤ} : v ∈ im A ↔ ∃ w, A *ᵥ w = v := Iff.rfl

theorem im_mul_le (A B : Mat k) : im (A * B) ≤ im A := by
  rintro _ ⟨w, rfl⟩
  exact ⟨B *ᵥ w, by simp⟩

/-- An inclusion `Aℤᵏ ≤ A'ℤᵏ` means that `A = A'X` for an integer matrix `X`. -/
theorem factor {A A' : Mat k} (h : im A ≤ im A') : ∃ X : Mat k, A = A' * X := by
  have col (j : Fin k) : A.col j ∈ im A := ⟨Pi.single j 1, by simp⟩
  choose x hx using fun j => mem_im.1 (h (col j))
  refine ⟨Matrix.of fun i j => x j i, ?_⟩
  ext i j
  exact (congrFun (hx j) i).symm

/-- The group `ℤᵏ / Cℤᵏ`. -/
abbrev Q (C : Mat k) := (Fin k → ℤ) ⧸ im C

variable {C : Mat k}

/-- The subgroup `H = L / Cℤᵏ` belongs to the factorisation `C = A B` if `L = Aℤᵏ`. -/
structure Belongs (H : AddSubgroup (Q C)) (A B : Mat k) : Prop where
  eq : C = A * B
  im : H.comap (QuotientAddGroup.mk' (im C)) = im A

theorem Belongs.map {H : AddSubgroup (Q C)} {A B : Mat k} (h : Belongs H A B) :
    H = (TurnedOver.im A).map (QuotientAddGroup.mk' (TurnedOver.im C)) := by
  rw [← h.im, AddSubgroup.map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective _)]

theorem belongs_map {A B : Mat k} (h : C = A * B) :
    Belongs ((im A).map (QuotientAddGroup.mk' (im C))) A B := by
  refine ⟨h, AddSubgroup.comap_map_eq_self ?_⟩
  rw [QuotientAddGroup.ker_mk', h]
  exact im_mul_le A B

theorem injective_of_det {A : Mat k} (h : A.det ≠ 0) : Function.Injective A.mulVec := by
  intro v w e
  rw [← sub_eq_zero]
  exact Matrix.eq_zero_of_mulVec_eq_zero h (by rw [Matrix.mulVec_sub, sub_eq_zero]; exact e)

theorem Belongs.det {H : AddSubgroup (Q C)} {A B : Mat k} (h : Belongs H A B) (hC : C.det ≠ 0) :
    A.det ≠ 0 ∧ B.det ≠ 0 := by
  rw [h.eq, Matrix.det_mul] at hC
  exact ⟨left_ne_zero_of_mul hC, right_ne_zero_of_mul hC⟩

/-- Step 1. Every subgroup belongs to a factorisation: `L` is free, its rank is `k` because it
contains `Cℤᵏ`, the vectors of a basis are the columns of `A`, and the columns of `C` lie in
`L`. -/
theorem exists_belongs (hC : C.det ≠ 0) (H : AddSubgroup (Q C)) : ∃ A B, Belongs H A B := by
  let L : Submodule ℤ (Fin k → ℤ) :=
    AddSubgroup.toIntSubmodule (H.comap (QuotientAddGroup.mk' (im C)))
  have mem (v) : v ∈ L ↔ (v : Q C) ∈ H := Iff.rfl
  have CL : im C ≤ H.comap (QuotientAddGroup.mk' (im C)) := by
    intro v hv
    change (v : Q C) ∈ H
    rw [(QuotientAddGroup.eq_zero_iff v).2 hv]
    exact H.zero_mem
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin k)) L
  have rank : n = k := by
    have h1 : Module.finrank ℤ L = n := by simpa using Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℤ L ≤ k := by simpa using Submodule.finrank_le L
    let g : (Fin k → ℤ) →ₗ[ℤ] L := C.mulVecLin.codRestrict L fun v => CL ⟨v, rfl⟩
    have h3 : k ≤ Module.finrank ℤ L := by
      simpa using LinearMap.finrank_le_finrank_of_injective (f := g)
        fun v w e => injective_of_det hC (congrArg Subtype.val e)
    omega
  subst n
  let A : Mat k := Matrix.of fun i j => (b j : Fin k → ℤ) i
  have hA (w : Fin k → ℤ) : A *ᵥ w = ((∑ j, w j • b j : L) : Fin k → ℤ) := by
    ext i
    simp [A, Matrix.mulVec, dotProduct, mul_comm]
  have imA : H.comap (QuotientAddGroup.mk' (im C)) = im A := by
    ext v
    constructor
    · intro hv
      exact ⟨b.repr ⟨v, hv⟩, (hA _).trans (congrArg Subtype.val (b.sum_repr ⟨v, hv⟩))⟩
    · rintro ⟨w, rfl⟩
      change A *ᵥ w ∈ L
      rw [hA]
      exact Subtype.property _
  obtain ⟨B, hB⟩ := factor (imA ▸ CL)
  exact ⟨A, B, hB, imA⟩

/-- Step 1. `G / H ≅ ℤᵏ / Aℤᵏ`. -/
theorem Belongs.quotient {H : AddSubgroup (Q C)} {A B : Mat k} (h : Belongs H A B) :
    Nonempty (Q C ⧸ H ≃+ Q A) := by
  have le : TurnedOver.im C ≤ TurnedOver.im A := by
    have := im_mul_le A B
    rwa [← h.eq] at this
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h.map).trans
    (QuotientAddGroup.quotientQuotientEquivQuotient _ _ le)⟩

/-- Step 1. `H = Aℤᵏ / ABℤᵏ ≅ ℤᵏ / Bℤᵏ`, because multiplication by `A` is injective. -/
theorem Belongs.sub {H : AddSubgroup (Q C)} {A B : Mat k} (h : Belongs H A B) (hC : C.det ≠ 0) :
    Nonempty (H ≃+ Q B) := by
  let f : (Fin k → ℤ) →+ Q C :=
    (QuotientAddGroup.mk' (TurnedOver.im C)).comp A.mulVecLin.toAddMonoidHom
  have ran : f.range = H := by
    rw [h.map]
    exact AddMonoidHom.range_comp _ _
  have ker : f.ker = TurnedOver.im B := by
    ext v
    refine (QuotientAddGroup.eq_zero_iff (N := TurnedOver.im C) (A *ᵥ v)).trans ?_
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, injective_of_det (h.det hC).1 ?_⟩
      change C *ᵥ w = A *ᵥ v at hw
      change A *ᵥ (B *ᵥ w) = A *ᵥ v
      rw [Matrix.mulVec_mulVec, ← h.eq, hw]
    · rintro ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      change C *ᵥ w = A *ᵥ (B *ᵥ w)
      rw [Matrix.mulVec_mulVec, ← h.eq]
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    ((QuotientAddGroup.quotientKerEquivRange f).trans (AddEquiv.addSubgroupCongr ran))).symm⟩

theorem cancel {A X Y : Mat k} (h : A.det ≠ 0) (e : A * X = A * Y) : X = Y := by
  ext i j
  have := injective_of_det h (a₁ := X.col j) (a₂ := Y.col j) (by
    ext i
    exact congrFun (congrFun e i) j)
  exact congrFun this i

/-- Step 2. The subgroup `Bᵀℤᵏ` does not depend on the basis of `L`: another basis replaces `A` by
`AU` with `U` invertible and `B` by `U⁻¹B`. -/
theorem Belongs.unique {H : AddSubgroup (Q C)} {A B A' B' : Mat k} (h : Belongs H A B)
    (h' : Belongs H A' B') (hC : C.det ≠ 0) : TurnedOver.im B'ᵀ = TurnedOver.im Bᵀ := by
  have e : TurnedOver.im A = TurnedOver.im A' := h.im.symm.trans h'.im
  obtain ⟨U, hU⟩ := factor e.ge
  obtain ⟨V, hV⟩ := factor e.le
  have UV : U * V = 1 := cancel (h.det hC).1 (by
    rw [← Matrix.mul_assoc, ← hU, ← hV, Matrix.mul_one])
  have VU : V * U = 1 := mul_eq_one_comm.1 UV
  have hB : U * B' = B := cancel (h.det hC).1 (by
    rw [← Matrix.mul_assoc, ← hU, ← h'.eq, h.eq])
  have hB' : B' = V * B := by rw [← hB, ← Matrix.mul_assoc, VU, Matrix.one_mul]
  refine le_antisymm ?_ ?_
  · rw [hB', Matrix.transpose_mul]; exact im_mul_le _ _
  · rw [← hB, Matrix.transpose_mul]; exact im_mul_le _ _

section Smith

/-- Multiplication by invertible matrices from the left and the right does not change the
quotient. -/
theorem quotient_congr {P R : Mat k} (hP : IsUnit P) (hR : IsUnit R) (B : Mat k) :
    Nonempty (Q B ≃+ Q (P * B * R)) := by
  obtain ⟨P, rfl⟩ := hP
  obtain ⟨R, rfl⟩ := hR
  let e : (Fin k → ℤ) ≃+ (Fin k → ℤ) :=
    { toFun := fun v => P.val *ᵥ v
      invFun := fun v => P⁻¹.val *ᵥ v
      left_inv := fun v => by
        change P⁻¹.val *ᵥ (P.val *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun v => by
        change P.val *ᵥ (P⁻¹.val *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      map_add' := fun v w => Matrix.mulVec_add _ _ _ }
  refine ⟨QuotientAddGroup.congr _ _ e ?_⟩
  ext v
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨R⁻¹.val *ᵥ w, ?_⟩
    change (P.val * B * R.val) *ᵥ (R⁻¹.val *ᵥ w) = P.val *ᵥ (B *ᵥ w)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
      Matrix.mulVec_mulVec]
  · rintro ⟨w, rfl⟩
    refine ⟨B *ᵥ (R.val *ᵥ w), ⟨_, rfl⟩, ?_⟩
    change P.val *ᵥ (B *ᵥ (R.val *ᵥ w)) = (P.val * B * R.val) *ᵥ w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Step 2. A diagonal form `PBR = D` of `B` gives the diagonal form `RᵀBᵀPᵀ = D` of `Bᵀ`. So
`ℤᵏ / Bᵀℤᵏ ≅ ℤᵏ / Bℤᵏ`. -/
theorem quotient_transpose (B : Mat k) : Nonempty (Q Bᵀ ≃+ Q B) := by
  obtain ⟨P, R, d, hP, hR, _, diag⟩ := ModulesPid.Smith.byPrimeFactors B
  have hD : (P * B * R)ᵀ = P * B * R := by
    ext i j
    rw [Matrix.transpose_apply, diag, diag]
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right fun e => h (Fin.ext e).symm, ite_eq_right fun e => h (Fin.ext e)]
  have hD' : Rᵀ * Bᵀ * Pᵀ = P * B * R := by
    rw [← hD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  obtain ⟨e⟩ := quotient_congr hP hR B
  obtain ⟨f⟩ := quotient_congr ((Matrix.isUnit_transpose _).2 hR)
    ((Matrix.isUnit_transpose _).2 hP) Bᵀ
  rw [hD'] at f
  exact ⟨f.trans e.symm⟩

end Smith

/-- What the theorem says about a map `σ` on the set of subgroups. -/
structure TurnsOver {G : Type*} [AddCommGroup G] (σ : AddSubgroup G → AddSubgroup G) : Prop where
  a : ∀ H, σ (σ H) = H
  b : ∀ H H', H ≤ H' → σ H' ≤ σ H
  c : ∀ H, Nonempty (σ H ≃+ G ⧸ H) ∧ Nonempty (G ⧸ σ H ≃+ H)

/-- Steps 2 and 3 for the group `ℤᵏ / Cℤᵏ` with a diagonal matrix `C`. -/
theorem diagonal_case (hC : C.det ≠ 0) (sym : Cᵀ = C) :
    ∃ σ : AddSubgroup (Q C) → AddSubgroup (Q C),
      (∀ H A B, Belongs H A B → σ H = (im Bᵀ).map (QuotientAddGroup.mk' (im C))) ∧
        TurnsOver σ := by
  choose A B hAB using exists_belongs hC
  let σ (H : AddSubgroup (Q C)) := (im (B H)ᵀ).map (QuotientAddGroup.mk' (im C))
  have hσ (H A' B') (h : Belongs H A' B') :
      σ H = (im B'ᵀ).map (QuotientAddGroup.mk' (im C)) :=
    congrArg (AddSubgroup.map _) (h.unique (hAB H) hC)
  -- `σ(H)` belongs to the factorisation `C = BᵀAᵀ`
  have flip (H) : Belongs (σ H) (B H)ᵀ (A H)ᵀ :=
    belongs_map (by rw [← Matrix.transpose_mul, ← (hAB H).eq, sym])
  refine ⟨σ, hσ, fun H => ?_, fun H H' h => ?_, fun H => ⟨?_, ?_⟩⟩
  · rw [hσ _ _ _ (flip H), Matrix.transpose_transpose, ← (hAB H).map]
  · have le : im (A H) ≤ im (A H') := by
      rw [← (hAB H).im, ← (hAB H').im]
      exact AddSubgroup.comap_mono h
    obtain ⟨X, hX⟩ := factor le
    have hB : B H' = X * B H := cancel ((hAB H').det hC).1 (by
      rw [← (hAB H').eq, ← Matrix.mul_assoc, ← hX, ← (hAB H).eq])
    refine AddSubgroup.map_mono ?_
    rw [hB, Matrix.transpose_mul]
    exact im_mul_le _ _
  · obtain ⟨e⟩ := (flip H).sub hC
    obtain ⟨f⟩ := quotient_transpose (A H)
    obtain ⟨g⟩ := (hAB H).quotient
    exact ⟨(e.trans f).trans g.symm⟩
  · obtain ⟨e⟩ := (flip H).quotient
    obtain ⟨f⟩ := quotient_transpose (B H)
    obtain ⟨g⟩ := (hAB H).sub hC
    exact ⟨(e.trans f).trans g.symm⟩

/-- Step 1. A finite abelian group is `ℤᵏ / Cℤᵏ` with a diagonal matrix `C` with positive
entries. -/
theorem diagonal_presentation (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (k : ℕ) (d : Fin k → ℤ), (∀ i, 0 < d i) ∧ Nonempty (G ≃+ Q (Matrix.diagonal d)) := by
  classical
  obtain ⟨ι, _, p, hp, r, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let t := Fintype.equivFin ι
  let n (i : Fin (Fintype.card ι)) : ℕ := p (t.symm i) ^ r (t.symm i)
  let f : (Fin (Fintype.card ι) → ℤ) →+ ∀ i, ZMod (n i) :=
    { toFun := fun v i => (v i : ZMod (n i))
      map_zero' := by ext i; simp
      map_add' := fun v w => by ext i; simp }
  have sur : Function.Surjective f := by
    intro z
    choose v hv using fun i => ZMod.intCast_surjective (z i)
    exact ⟨v, funext hv⟩
  have ker : f.ker = im (Matrix.diagonal fun i => (n i : ℤ)) := by
    ext v
    have h1 : v ∈ f.ker ↔ ∀ i, (n i : ℤ) ∣ v i := by
      refine Iff.trans funext_iff (forall_congr' fun i => ?_)
      exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
    rw [h1, mem_im]
    constructor
    · intro h
      choose w hw using h
      exact ⟨w, by ext i; rw [Matrix.mulVec_diagonal, hw]⟩
    · rintro ⟨w, rfl⟩ i
      rw [Matrix.mulVec_diagonal]
      exact dvd_mul_right _ _
  refine ⟨_, fun i => n i, fun i => Int.natCast_pos.2 (pow_pos (hp _).pos _), ⟨?_⟩⟩
  have e1 := e.trans (DirectSum.addEquivProd fun i => ZMod (p i ^ r i))
  have e2 : (∀ i, ZMod (p i ^ r i)) ≃+ ∀ i, ZMod (n i) :=
    { Equiv.piCongrLeft' (fun i => ZMod (p i ^ r i)) t with map_add' := fun _ _ => rfl }
  exact ((e1.trans e2).trans (QuotientAddGroup.quotientKerEquivOfSurjective f sur).symm).trans
    (QuotientAddGroup.quotientAddEquivOfEq ker)

/-- The map is carried over along an isomorphism. -/
theorem TurnsOver.transfer {G K : Type*} [AddCommGroup G] [AddCommGroup K] (e : G ≃+ K)
    {σ : AddSubgroup K → AddSubgroup K} (h : TurnsOver σ) :
    TurnsOver fun H : AddSubgroup G => e.symm.mapAddSubgroup (σ (e.mapAddSubgroup H)) := by
  have cancel (U : AddSubgroup K) : e.mapAddSubgroup (e.symm.mapAddSubgroup U) = U :=
    e.mapAddSubgroup.apply_symm_apply U
  have q (U : AddSubgroup G) : Nonempty (G ⧸ U ≃+ K ⧸ e.mapAddSubgroup U) :=
    ⟨QuotientAddGroup.congr _ _ e rfl⟩
  have s (U : AddSubgroup G) : U ≃+ e.mapAddSubgroup U := e.addSubgroupMap U
  refine ⟨fun H => ?_, fun H H' le => ?_, fun H => ⟨?_, ?_⟩⟩
  · rw [cancel, h.a]
    exact e.mapAddSubgroup.symm_apply_apply H
  · exact e.symm.mapAddSubgroup.monotone (h.b _ _ (e.mapAddSubgroup.monotone le))
  · obtain ⟨g⟩ := (h.c (e.mapAddSubgroup H)).1
    obtain ⟨i⟩ := q H
    exact ⟨((e.symm.addSubgroupMap _).symm.trans g).trans i.symm⟩
  · obtain ⟨g⟩ := (h.c (e.mapAddSubgroup H)).2
    obtain ⟨i⟩ := q (e.symm.mapAddSubgroup (σ (e.mapAddSubgroup H)))
    rw [cancel] at i
    exact ⟨(i.trans g).trans (s H).symm⟩

/-- Step 4. By (c) the map exchanges two sets of subgroups, and by (a) it is a bijection. -/
theorem exchange {G : Type*} [AddCommGroup G] {σ : AddSubgroup G → AddSubgroup G}
    (h : TurnsOver σ) {S T : AddSubgroup G → Prop} (st : ∀ H, S H → T (σ H))
    (ts : ∀ H, T H → S (σ H)) : Nat.card {H // S H} = Nat.card {H // T H} :=
  Nat.card_congr
    { toFun := fun H => ⟨σ H.1, st _ H.2⟩
      invFun := fun H => ⟨σ H.1, ts _ H.2⟩
      left_inv := fun _ => Subtype.ext (h.a _)
      right_inv := fun _ => Subtype.ext (h.a _) }

/-- Certificate for `grp.sums.turned-over.proof`. For a finite abelian group `G` there is a map `σ`
on the set of subgroups with `σ(σ(H)) = H`, which reverses inclusions, such that `σ(H) ≅ G/H` and
`G/σ(H) ≅ H`. So there are as many subgroups `H` with `H ≅ A` and `G/H ≅ B` as with `H ≅ B` and
`G/H ≅ A`, and as many with `d` elements as with index `d`. -/
theorem turned_over (G : Type*) [AddCommGroup G] [Finite G] :
    (∃ σ : AddSubgroup G → AddSubgroup G,
      (∀ H, σ (σ H) = H) ∧ (∀ H H', H ≤ H' → σ H' ≤ σ H) ∧
      ∀ H, Nonempty (σ H ≃+ G ⧸ H) ∧ Nonempty (G ⧸ σ H ≃+ H)) ∧
    (∀ (A B : Type*) [AddGroup A] [AddGroup B],
      Nat.card {H : AddSubgroup G // Nonempty (H ≃+ A) ∧ Nonempty (G ⧸ H ≃+ B)} =
        Nat.card {H : AddSubgroup G // Nonempty (H ≃+ B) ∧ Nonempty (G ⧸ H ≃+ A)}) ∧
    ∀ d : ℕ, Nat.card {H : AddSubgroup G // Nat.card H = d} =
      Nat.card {H : AddSubgroup G // H.index = d} := by
  obtain ⟨k, c, pos, ⟨e⟩⟩ := diagonal_presentation G
  have hC : (Matrix.diagonal c).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (pos i).ne'
  obtain ⟨τ, _, hτ⟩ := diagonal_case hC (Matrix.diagonal_transpose c)
  have h := hτ.transfer e
  refine ⟨⟨_, h.a, h.b, h.c⟩, fun A B _ _ => exchange h ?_ ?_, fun d => exchange h ?_ ?_⟩
  · rintro _ ⟨⟨a⟩, ⟨b⟩⟩
    obtain ⟨⟨f⟩, ⟨g⟩⟩ := h.c _
    exact ⟨⟨f.trans b⟩, ⟨g.trans a⟩⟩
  · rintro _ ⟨⟨a⟩, ⟨b⟩⟩
    obtain ⟨⟨f⟩, ⟨g⟩⟩ := h.c _
    exact ⟨⟨f.trans b⟩, ⟨g.trans a⟩⟩
  · rintro H rfl
    obtain ⟨g⟩ := (h.c H).2
    exact Nat.card_congr g.toEquiv
  · rintro H rfl
    obtain ⟨f⟩ := (h.c H).1
    exact Nat.card_congr f.toEquiv

end Arche.Lessons.Next.N2Sums.TurnedOver
