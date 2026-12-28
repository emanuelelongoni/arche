import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

set_option autoImplicit false

/-! The outer action of an extension: conjugate in the middle group and pull back to the kernel. -/

namespace Arche.Lessons.GroupProofs.ExtensionsCohomology2.OuterAction

noncomputable section

variable {N G G' Q : Type*} [Group N] [Group G] [Group G'] [Group Q]

/-- `g ι(n) g⁻¹` is `ι` of exactly one element of `N`: `ι(N)` is a kernel and `ι` is injective. -/
theorem pull_back (S : GroupExtension N G Q) (g : G) (n : N) :
    ∃! m : N, S.inl m = g * S.inl n * g⁻¹ := by
  have : g * S.inl n * g⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom]
    exact S.rightHom.normal_ker.conj_mem _ (S.rightHom_inl n) g
  obtain ⟨m, hm⟩ := this
  exact ⟨m, hm, fun k hk => S.inl_injective (hk.trans hm.symm)⟩

/-- The map `κ_g`. -/
def conjMap (S : GroupExtension N G Q) (g : G) (n : N) : N := (pull_back S g n).choose

theorem inl_conjMap (S : GroupExtension N G Q) (g : G) (n : N) :
    S.inl (conjMap S g n) = g * S.inl n * g⁻¹ := (pull_back S g n).choose_spec.1

theorem conjMap_mul (S : GroupExtension N G Q) (g h : G) (n : N) :
    conjMap S (g * h) n = conjMap S g (conjMap S h n) := by
  apply S.inl_injective
  simp only [inl_conjMap, mul_inv_rev, mul_assoc]

theorem conjMap_one (S : GroupExtension N G Q) (n : N) : conjMap S 1 n = n := by
  apply S.inl_injective
  rw [inl_conjMap, one_mul, inv_one, mul_one]

/-- `g ↦ κ_g` as a homomorphism to `Aut(N)`. -/
def kappa (S : GroupExtension N G Q) : G →* MulAut N where
  toFun g :=
    { toFun := conjMap S g
      invFun := conjMap S g⁻¹
      left_inv := fun n => by rw [← conjMap_mul, inv_mul_cancel, conjMap_one]
      right_inv := fun n => by rw [← conjMap_mul, mul_inv_cancel, conjMap_one]
      map_mul' := fun n m => by
        apply S.inl_injective
        simp only [map_mul, inl_conjMap]
        group }
  map_one' := MulEquiv.ext (conjMap_one S)
  map_mul' g h := MulEquiv.ext (conjMap_mul S g h)

theorem inl_kappa (S : GroupExtension N G Q) (g : G) (n : N) :
    S.inl (kappa S g n) = g * S.inl n * g⁻¹ := inl_conjMap S g n

theorem kappa_inl (S : GroupExtension N G Q) (m : N) : kappa S (S.inl m) = MulAut.conj m := by
  ext n
  apply S.inl_injective
  rw [inl_kappa, MulAut.conj_apply, map_mul, map_mul, map_inv]

theorem lifts_differ (S : GroupExtension N G Q) {g h : G} (e : S.rightHom g = S.rightHom h) :
    ∃ m : N, h = g * S.inl m ∧ kappa S h = kappa S g * MulAut.conj m := by
  have : g⁻¹ * h ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
  obtain ⟨m, hm⟩ := this
  have hh : h = g * S.inl m := by rw [hm, mul_inv_cancel_left]
  exact ⟨m, hh, by rw [hh, map_mul, kappa_inl]⟩

/-- `Inn(N)`, the group of the conjugations `c_m`. -/
abbrev Inn (N : Type*) [Group N] : Subgroup (MulAut N) := (MulAut.conj : N →* MulAut N).range

instance innNormal : (Inn N).Normal where
  conj_mem := by
    rintro _ ⟨m, rfl⟩ α
    refine ⟨α m, ?_⟩
    ext n
    simp [MulAut.conj_apply]

/-- `Out(N) = Aut(N) / Inn(N)`. -/
abbrev Out (N : Type*) [Group N] := MulAut N ⧸ Inn N

theorem coset_eq (S : GroupExtension N G Q) {g h : G} (e : S.rightHom g = S.rightHom h) :
    (kappa S g : Out N) = kappa S h := by
  obtain ⟨m, -, hm⟩ := lifts_differ S e
  rw [hm, QuotientGroup.eq, inv_mul_cancel_left]
  exact ⟨m, rfl⟩

/-- The outer action `ψ_E`: choose a lift of `q` and take the coset of its `κ`. -/
def psi (S : GroupExtension N G Q) : Q →* Out N :=
  have spec (g : G) :
      (kappa S (Function.surjInv S.rightHom_surjective (S.rightHom g)) : Out N) = kappa S g :=
    coset_eq S (Function.surjInv_eq S.rightHom_surjective _)
  MonoidHom.mk' (fun q => (kappa S (Function.surjInv S.rightHom_surjective q) : Out N)) (by
    intro p q
    obtain ⟨g, rfl⟩ := S.rightHom_surjective p
    obtain ⟨h, rfl⟩ := S.rightHom_surjective q
    rw [← map_mul, spec, spec, spec, map_mul, QuotientGroup.mk_mul])

theorem psi_apply (S : GroupExtension N G Q) (g : G) : psi S (S.rightHom g) = kappa S g :=
  coset_eq S (Function.surjInv_eq S.rightHom_surjective _)

theorem inn_trivial (comm : ∀ a b : N, a * b = b * a) (m : N) : MulAut.conj m = 1 := by
  ext n
  rw [MulAut.conj_apply, comm m n, mul_inv_cancel_right, MulAut.one_apply]

theorem kappa_eq (S : GroupExtension N G Q) (comm : ∀ a b : N, a * b = b * a) {g h : G}
    (e : S.rightHom g = S.rightHom h) : kappa S g = kappa S h := by
  obtain ⟨m, -, hm⟩ := lifts_differ S e
  rw [hm, inn_trivial comm, mul_one]

/-- The action of an extension with abelian kernel. -/
def action (S : GroupExtension N G Q) (comm : ∀ a b : N, a * b = b * a) : Q →* MulAut N :=
  have spec (g : G) : kappa S (Function.surjInv S.rightHom_surjective (S.rightHom g)) = kappa S g :=
    kappa_eq S comm (Function.surjInv_eq S.rightHom_surjective _)
  MonoidHom.mk' (fun q => kappa S (Function.surjInv S.rightHom_surjective q)) (by
    intro p q
    obtain ⟨g, rfl⟩ := S.rightHom_surjective p
    obtain ⟨h, rfl⟩ := S.rightHom_surjective q
    rw [← map_mul, spec, spec, spec, map_mul])

theorem action_apply (S : GroupExtension N G Q) (comm : ∀ a b : N, a * b = b * a) (g : G) :
    action S comm (S.rightHom g) = kappa S g :=
  kappa_eq S comm (Function.surjInv_eq S.rightHom_surjective _)

/-- A morphism of extensions carries `κ_g` to `κ'_{θ(g)}`. -/
theorem kappa_morphism (S : GroupExtension N G Q) (S' : GroupExtension N G' Q) (θ : G →* G')
    (hi : θ.comp S.inl = S'.inl) (g : G) : kappa S' (θ g) = kappa S g := by
  have hi' (n : N) : θ (S.inl n) = S'.inl n := DFunLike.congr_fun hi n
  ext n
  apply S'.inl_injective
  rw [inl_kappa, ← hi', ← hi', inl_kappa, map_mul, map_mul, map_inv]

/-- grp.extensions.outer-action.proof-conjugate-and-pull-back. The five parts, in order; `kappa S g`
is `κ_g`, `MulAut.conj m` is `c_m`, `psi S` is `ψ_E`, and `action S` is the action for an abelian
kernel. Equivalence of extensions is the existence of a morphism `θ`. -/
theorem outer_action (S : GroupExtension N G Q) (S' : GroupExtension N G' Q) :
    ((∀ g n, S.inl (kappa S g n) = g * S.inl n * g⁻¹) ∧
      (∀ g n m, S.inl m = g * S.inl n * g⁻¹ → m = kappa S g n) ∧
      ∀ m, kappa S (S.inl m) = MulAut.conj m) ∧
    (∀ g h, S.rightHom g = S.rightHom h →
      (∃ m, h = g * S.inl m) ∧ (∀ m, h = g * S.inl m → kappa S h = kappa S g * MulAut.conj m) ∧
      (kappa S g : Out N) = kappa S h) ∧
    ((∀ g, psi S (S.rightHom g) = kappa S g) ∧
      ∀ ψ : Q → Out N, (∀ g, ψ (S.rightHom g) = kappa S g) → ψ = psi S) ∧
    (∀ comm : ∀ a b : N, a * b = b * a,
      Inn N = ⊥ ∧ (∀ g h, S.rightHom g = S.rightHom h → kappa S g = kappa S h) ∧
      (∀ g, action S comm (S.rightHom g) = kappa S g) ∧
      ∀ ρ : Q → N → N, (∀ g n, ρ (S.rightHom g) n = kappa S g n) →
        ρ = fun q => ⇑(action S comm q)) ∧
    (∀ θ : G →* G', θ.comp S.inl = S'.inl → S'.rightHom.comp θ = S.rightHom →
      psi S' = psi S ∧ ∀ comm : ∀ a b : N, a * b = b * a, action S' comm = action S comm) := by
  refine ⟨⟨inl_kappa S, fun g n m h => S.inl_injective (h.trans (inl_kappa S g n).symm),
    kappa_inl S⟩, fun g h e => ⟨?_, ?_, coset_eq S e⟩, ⟨psi_apply S, fun ψ hψ => ?_⟩,
    fun comm => ⟨?_, fun g h => kappa_eq S comm, action_apply S comm, fun ρ hρ => ?_⟩,
    fun θ hi hp => ⟨?_, fun comm => ?_⟩⟩
  · obtain ⟨m, hm, -⟩ := lifts_differ S e
    exact ⟨m, hm⟩
  · rintro m rfl
    rw [map_mul, kappa_inl]
  · funext q
    obtain ⟨g, rfl⟩ := S.rightHom_surjective q
    rw [hψ, psi_apply]
  · rw [eq_bot_iff]
    rintro _ ⟨m, rfl⟩
    exact inn_trivial comm m
  · funext q n
    obtain ⟨g, rfl⟩ := S.rightHom_surjective q
    rw [hρ, action_apply]
  · ext q
    obtain ⟨g, rfl⟩ := S.rightHom_surjective q
    rw [psi_apply, ← kappa_morphism S S' θ hi, ← psi_apply]
    exact congrArg (psi S') (DFunLike.congr_fun hp g).symm
  · apply MonoidHom.ext
    intro q
    obtain ⟨g, rfl⟩ := S.rightHom_surjective q
    rw [action_apply, ← kappa_morphism S S' θ hi, ← action_apply S' comm]
    exact congrArg (action S' comm) (DFunLike.congr_fun hp g).symm

end

end Arche.Lessons.GroupProofs.ExtensionsCohomology2.OuterAction
