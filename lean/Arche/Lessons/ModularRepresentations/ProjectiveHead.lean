import Arche.Lessons.NoncommutativeRings.Schur
import Arche.Lessons.ModularRepresentations.Shared

/-! The quotient of a module by the radical, and semisimple modules as sums of the members of a list.
Auxiliary to Projective.lean. -/

namespace Arche.Lessons.ModularRepresentations.ProjectiveHead

open Module Shared
noncomputable section
universe u v

/-! ### The quotient by the radical -/
section Head
variable {A : Type*} [Ring A] {M N P Q S : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
  [AddCommGroup S] [Module A S]

variable (A M) in
/-- `JM` for the radical `J` of `A`. -/
abbrev rad : Submodule A M := Ring.jacobson A • (⊤ : Submodule A M)

/-- `q` identifies `S` with `P/JP`. -/
structure IsHead (q : P →ₗ[A] S) : Prop where
  surj : Function.Surjective q
  ker : LinearMap.ker q = rad A P

theorem IsHead.equiv {q : P →ₗ[A] S} (h : IsHead q) : Nonempty ((P ⧸ rad A P) ≃ₗ[A] S) := by
  have := q.quotKerEquivOfSurjective h.surj
  rw [h.ker] at this
  exact ⟨this⟩

theorem isHead_of_equiv (e : (P ⧸ rad A P) ≃ₗ[A] S) : IsHead (e.toLinearMap ∘ₗ (rad A P).mkQ) :=
  ⟨e.surjective.comp (Submodule.mkQ_surjective _), by
    rw [LinearMap.ker_comp, LinearEquiv.ker, ← LinearMap.ker, Submodule.ker_mkQ]⟩

theorem IsHead.trans {q : P →ₗ[A] S} (h : IsHead q) {T : Type*} [AddCommGroup T] [Module A T]
    (e : S ≃ₗ[A] T) : IsHead (e.toLinearMap ∘ₗ q) :=
  ⟨e.surjective.comp h.surj, by rw [LinearMap.ker_comp, LinearEquiv.ker, ← LinearMap.ker, h.ker]⟩

theorem rad_map (f : M →ₗ[A] N) {x : M} (hx : x ∈ rad A M) : f x ∈ rad A N := by
  have : f x ∈ (rad A M).map f := ⟨x, hx, rfl⟩
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

/-- The radical is nilpotent, so `M = N + JM` implies `M = N`. -/
theorem nakayama (hJ : IsNilpotent (Ring.jacobson A)) (N : Submodule A M)
    (h : N ⊔ rad A M = ⊤) : N = ⊤ := by
  obtain ⟨r, hr⟩ := hJ
  have step (k : ℕ) : N ⊔ (Ring.jacobson A ^ k) • (⊤ : Submodule A M) = ⊤ := by
    induction k with
    | zero => 
      have : Ring.jacobson A ^ 0 = (⊤ : Ideal A) := by
        simp
      rw [this, Submodule.top_smul, sup_top_eq]
    | succ k ih =>
      refine top_unique ?_
      conv_lhs => rw [← ih]
      refine sup_le le_sup_left ?_
      conv_lhs => rw [← h]
      rw [Submodule.smul_sup]
      refine sup_le (Submodule.smul_le_right.trans le_sup_left) ?_
      rw [← Submodule.mul_smul]
      have : Ring.jacobson A ^ k * Ring.jacobson A = Ring.jacobson A ^ (k + 1) := by
        exact (Submodule.pow_succ _).symm
      rw [this]
      exact le_sup_right
  simpa [hr] using step r

/-- Step 2: projective modules with the same quotient by the radical are isomorphic. -/
theorem same_head (hJ : IsNilpotent (Ring.jacobson A)) [Module.Projective A P]
    [Module.Projective A Q] {p : P →ₗ[A] S} {q : Q →ₗ[A] S} (hp : IsHead p) (hq : IsHead q) :
    Nonempty (P ≃ₗ[A] Q) := by
  -- the map lifts
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property q p hq.surj
  have hφ' (x : P) : q (φ x) = p x := LinearMap.congr_fun hφ x
  -- `Q = φ(P) + JQ`, so the lift is surjective
  have surj : Function.Surjective φ := by
    refine LinearMap.range_eq_top.mp (nakayama hJ _ (top_unique fun y _ => ?_))
    obtain ⟨x, hx⟩ := hp.surj (q y)
    refine Submodule.mem_sup.mpr ⟨φ x, ⟨x, rfl⟩, y - φ x, ?_, by abel⟩
    rw [← hq.ker, LinearMap.mem_ker, map_sub, hφ', hx, sub_self]
  -- `P = Q' ⊕ C` with `C = ker φ`
  obtain ⟨s, hs⟩ := Module.projective_lifting_property φ LinearMap.id surj
  have hs' (y : Q) : φ (s y) = y := LinearMap.congr_fun hs y
  let r : P →ₗ[A] LinearMap.ker φ := (LinearMap.id - s ∘ₗ φ).codRestrict _ fun x => by
    simp [hs']
  have hr (c : LinearMap.ker φ) : r c = c := by
    ext
    simp [r]
  -- `C = JC`, so `C = 0`
  have zero : (⊥ : Submodule A (LinearMap.ker φ)) = ⊤ := by
    refine nakayama hJ _ (top_unique fun c _ => ?_)
    rw [bot_sup_eq, ← hr c]
    refine rad_map r ?_
    rw [← hp.ker, LinearMap.mem_ker, ← hφ', c.2, map_zero]
  refine ⟨LinearEquiv.ofBijective φ ⟨?_, surj⟩⟩
  rw [← LinearMap.ker_eq_bot]
  exact (Submodule.eq_bot_iff _).mpr fun x hx => by
    have : (⟨x, hx⟩ : LinearMap.ker φ) ∈ (⊥ : Submodule A (LinearMap.ker φ)) := by
      rw [zero]; trivial
    simpa using this

/-- Step 3: a module with a simple quotient by the radical is indecomposable. -/
theorem indecomposable (hJ : IsNilpotent (Ring.jacobson A)) [IsSimpleModule A S] {q : P →ₗ[A] S}
    (hq : IsHead q) : Indecomposable A P := by
  have := IsSimpleModule.nontrivial A S
  refine ⟨hq.surj.nontrivial, fun X Y h => ?_⟩
  have full (Z : Submodule A P) (hZ : Z.map q = ⊤) : Z = ⊤ := by
    refine nakayama hJ _ ?_
    rw [← hq.ker, ← Submodule.comap_map_eq, hZ, Submodule.comap_top]
  have both : X.map q ⊔ Y.map q = ⊤ := by
    rw [← Submodule.map_sup, h.sup_eq_top, Submodule.map_top, LinearMap.range_eq_top.mpr hq.surj]
  rcases eq_bot_or_eq_top (X.map q) with hX | hX
  · rw [hX, bot_sup_eq] at both
    exact .inl (by simpa [full Y both] using h.inf_eq_bot)
  · exact .inr (by simpa [full X hX] using h.inf_eq_bot)

/-- Quotients by the radical are compatible with finite direct sums. -/
theorem IsHead.pi {κ : Type*} [Finite κ] {P S : κ → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Module A (P i)] [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)]
    {q : ∀ i, P i →ₗ[A] S i} (h : ∀ i, IsHead (q i)) : IsHead (LinearMap.piMap q) := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun y => ?_, le_antisymm (fun x hx => ?_) (Submodule.smul_le.mpr fun a ha x _ => ?_)⟩
  · choose x hx using fun i => (h i).surj (y i)
    exact ⟨x, funext hx⟩
  · rw [← LinearMap.sum_single_apply (φ := P) x]
    refine Submodule.sum_mem _ fun i _ => rad_map (LinearMap.single A P i) ?_
    rw [← (h i).ker]
    exact congrFun hx i
  · refine funext fun i => ?_
    have : a • x i ∈ LinearMap.ker (q i) := by
      rw [(h i).ker]; exact Submodule.smul_mem_smul ha trivial
    exact this

/-- The radical acts as zero on a simple module. -/
theorem killed [IsSimpleModule A S] {a : A} (ha : a ∈ Ring.jacobson A) (s : S) : a • s = 0 :=
  Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator A S ha) s

end Head

/-! ### Semisimple modules and lists of simple modules -/
section Semisimple
variable {A : Type*} [Ring A] {ι : Type*} {S : ι → Type*} [∀ i, AddCommGroup (S i)]
  [∀ i, Module A (S i)]

/-- A finitely generated semisimple module is `S₁^{m₁} ⊕ ⋯ ⊕ S_k^{m_k}`. -/
theorem semisimple_sum (hS : IsSimpleList A S) (M : Type*) [AddCommGroup M] [Module A M]
    [IsSemisimpleModule A M] [Module.Finite A M] :
    ∃ m : ι → ℕ, Nonempty (M ≃ₗ[A] ∀ i, Fin (m i) → S i) := by
  classical
  obtain ⟨n, T, e, hT⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A M
  choose t ht using fun a => have := hT a; hS.complete (T a)
  let m (i : ι) : ℕ := Fintype.card {a // t a = i}
  let σ : (Σ i, Fin (m i)) ≃ Fin n :=
    (Equiv.sigmaCongrRight fun i => (Fintype.equivFin {a // t a = i}).symm).trans
      (Equiv.sigmaFiberEquiv t)
  have hσ (x : Σ i, Fin (m i)) : t (σ x) = x.1 :=
    ((Fintype.equivFin {a // t a = x.1}).symm x.2).2
  have f (x : Σ i, Fin (m i)) : Nonempty (T (σ x) ≃ₗ[A] S x.1) := by
    have := ht (σ x)
    rw [hσ] at this
    exact ⟨this.some.symm⟩
  let e₁ : M ≃ₗ[A] ∀ a, T a := e.trans (DFinsupp.linearEquivFunOnFintype (R := A))
  let e₂ : (∀ a, T a) ≃ₗ[A] ∀ x, T (σ x) := LinearEquiv.piCongrLeft' A (fun a => T a) σ.symm
  let e₃ : (∀ x, T (σ x)) ≃ₗ[A] ∀ x : Σ i, Fin (m i), S x.1 :=
    LinearEquiv.piCongrRight fun x => (f x).some
  let e₄ : (∀ x : Σ i, Fin (m i), S x.1) ≃ₗ[A] ∀ i, Fin (m i) → S i :=
    LinearEquiv.piCurry A (fun i (_ : Fin (m i)) => S i)
  exact ⟨m, ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩⟩

end Semisimple

end
end Arche.Lessons.ModularRepresentations.ProjectiveHead
