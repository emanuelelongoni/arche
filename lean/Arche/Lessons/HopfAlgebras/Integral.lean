import Arche.Lessons.HopfAlgebras.Dual
import Arche.Lessons.HopfAlgebras.HopfModule
import Mathlib.Tactic

/-! The theorem of Larson and Sweedler on integrals: `H*` is a Hopf module over `H` whose
coinvariants are the left integrals of `H*`. -/

namespace Arche.Lessons.HopfAlgebras.Integral

open TensorProduct Coalgebra HopfAlgebra WithConv
open Arche.Lessons.HopfAlgebras.Dual Arche.Lessons.HopfAlgebras.HopfModule

universe u v w

noncomputable section

section Definitions
variable (k : Type*) (H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

/-- The left integrals: `ht = ε(h)t` for all `h`. -/
def leftIntegrals : Submodule k H where
  carrier := {t | ∀ h : H, h * t = counit (R := k) h • t}
  zero_mem' := by simp
  add_mem' := fun ha hb h ↦ by rw [mul_add, ha h, hb h, smul_add]
  smul_mem' := fun c t ht h ↦ by rw [mul_smul_comm, ht h, smul_comm]

/-- The right integrals: `th = ε(h)t` for all `h`. -/
def rightIntegrals : Submodule k H where
  carrier := {t | ∀ h : H, t * h = counit (R := k) h • t}
  zero_mem' := by simp
  add_mem' := fun ha hb h ↦ by rw [add_mul, ha h, hb h, smul_add]
  smul_mem' := fun c t ht h ↦ by rw [smul_mul_assoc, ht h, smul_comm]

end Definitions

section Contraction
variable {k U V : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

/-- `u ⊗ a ↦ g(a) u`. -/
def con (g : V →ₗ[k] k) : U ⊗[k] V →ₗ[k] U :=
  (TensorProduct.rid k U).toLinearMap ∘ₗ g.lTensor U

@[simp] lemma con_tmul (g : V →ₗ[k] k) (x : U) (a : V) : con g (x ⊗ₜ[k] a) = g a • x := by
  simp [con]

/-- An element of `U ⊗ V` is known by its contractions with a dual basis. -/
lemma con_ext {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) {x y : U ⊗[k] V}
    (h : ∀ i, con (b.coord i) x = con (b.coord i) y) : x = y := by
  have key : ∀ z : U ⊗[k] V, z = ∑ i, con (b.coord i) z ⊗ₜ[k] b i := by
    intro z
    induction z with
    | add x y hx hy =>
      simp only [map_add, add_tmul, Finset.sum_add_distrib]
      rw [← hx, ← hy]
    | tmul p a =>
      simp only [con_tmul, Module.Basis.coord_apply, smul_tmul]
      rw [← TensorProduct.tmul_sum, b.sum_repr]
  rw [key x, key y]
  simp only [h]

end Contraction

section Dimension
variable {k H M : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]
  (X : RightHopfModule k H M)

/-- The idea of the proof: `dim M = dim M^co · dim H`. -/
lemma finrank_module : Module.finrank k M = Module.finrank k X.coinv * Module.finrank k H := by
  obtain ⟨α, -⟩ := hopf_modules.{_, _, _, 0} X
  rw [← α.finrank_eq, Module.finrank_tensorProduct]

/-- If the coinvariants have dimension `1`, then a coinvariant `n ≠ 0` generates `M` freely. -/
lemma free_generator (hX : Module.finrank k X.coinv = 1) :
    ∃ n : M, ∀ m : M, ∃! h : H, m = X.act n h := by
  obtain ⟨α, P, -, -, -, -, -, hb⟩ := hopf_modules X
  have : Module.Finite k X.coinv := Module.finite_of_finrank_pos (by rw [hX]; exact one_pos)
  let b := Module.finBasisOfFinrankEq k _ hX
  refine ⟨(b 0 : M), fun m ↦ ?_⟩
  obtain ⟨c, hc, hu⟩ := hb b m
  have hsum : ∀ c : Fin 1 →₀ H, (c.sum fun i h ↦ X.act (b i) h) = X.act (b 0 : M) (c 0) := by
    intro c
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp
  refine ⟨c 0, hc.trans (hsum c), fun h hh ↦ ?_⟩
  have := hu (Finsupp.single 0 h) (by
    change m = _
    rw [hsum, Finsupp.single_eq_same, ← hh])
  rw [← this, Finsupp.single_eq_same]

end Dimension

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-! ### Step 1: the comodule `H*` -/

/-- `ρ(f) = ∑ hᵢ* f ⊗ hᵢ`. -/
def rho : D k H →ₗ[k] D k H ⊗[k] H :=
  ∑ i, (TensorProduct.mk k (D k H) H).flip (Module.finBasis k H i) ∘ₗ
    LinearMap.mulLeft k (toConv ((Module.finBasis k H).coord i) : D k H)

/-- `∑ g(f₁) f₀ = g f`. -/
lemma con_rho (g f : D k H) : con g.ofConv (rho f) = g * f := by
  have hg : g = ∑ i, g (Module.finBasis k H i) •
      (toConv ((Module.finBasis k H).coord i) : D k H) := by
    apply WithConv.ext
    apply (Module.finBasis k H).ext
    intro j
    have : ∀ (s : Finset (Fin (Module.finrank k H))) (F : _ → D k H) (x : H),
        (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
      intro s F x
      exact map_sum ((LinearMap.applyₗ x) ∘ₗ (WithConv.linearEquiv k (H →ₗ[k] k)).toLinearMap) F s
    rw [this, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · simp
  conv_rhs => rw [hg, Finset.sum_mul]
  simp [rho]

/-- The condition determines `ρ`. -/
lemma rho_unique {r : D k H →ₗ[k] D k H ⊗[k] H}
    (hr : ∀ g f : D k H, con g.ofConv (r f) = g * f) : r = rho :=
  LinearMap.ext fun f ↦ con_ext (Module.finBasis k H) fun i ↦
    (hr (toConv ((Module.finBasis k H).coord i)) f).trans (con_rho _ f).symm

/-- `a ⊗ b ↦ g(a) g'(b)`. -/
def pair (g g' : H →ₗ[k] k) : H ⊗[k] H →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map g g'

omit [FiniteDimensional k H] in
lemma con_pair_assoc (g g' : H →ₗ[k] k) (t : D k H ⊗[k] H) (a : H) :
    con (pair g g') (TensorProduct.assoc k _ _ _ (t ⊗ₜ[k] a)) = g' a • con g t := by
  induction t with
  | add x y hx hy => simp only [add_tmul, map_add, smul_add, hx, hy]
  | tmul f b => simp [pair, smul_smul, mul_comm]

/-- Both sides give `g g' f` after applying `g ⊗ g'` to the last two factors. -/
lemma rho_coassoc (f : D k H) : TensorProduct.assoc k (D k H) H H (rho.rTensor H (rho f)) =
    (comul (R := k)).lTensor (D k H) (rho f) := by
  have left : ∀ (g g' : D k H) (t : D k H ⊗[k] H),
      con (pair g.ofConv g'.ofConv) (TensorProduct.assoc k (D k H) H H (rho.rTensor H t)) =
        g * con g'.ofConv t := by
    intro g g' t
    induction t with
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx, hy, map_add, mul_add]
    | tmul f a => rw [LinearMap.rTensor_tmul, con_pair_assoc, con_rho, con_tmul, mul_smul_comm]
  have right : ∀ (g g' : D k H) (t : D k H ⊗[k] H),
      con (pair g.ofConv g'.ofConv) ((comul (R := k)).lTensor (D k H) t) =
        con (g * g').ofConv t := by
    intro g g' t
    induction t with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul f a => rw [LinearMap.lTensor_tmul, con_tmul, con_tmul]; rfl
  refine con_ext ((Module.finBasis k H).tensorProduct (Module.finBasis k H)) ?_
  rintro ⟨i, j⟩
  have hc : ((Module.finBasis k H).tensorProduct (Module.finBasis k H)).coord (i, j) =
      pair ((Module.finBasis k H).coord i) ((Module.finBasis k H).coord j) := by
    ext a b
    simp [pair, mul_comm]
  rw [hc]
  have h1 := left (toConv ((Module.finBasis k H).coord i)) (toConv ((Module.finBasis k H).coord j))
    (rho f)
  have h2 := right (toConv ((Module.finBasis k H).coord i))
    (toConv ((Module.finBasis k H).coord j)) (rho f)
  rw [con_rho] at h1 h2
  exact h1.trans ((mul_assoc _ _ _).symm.trans h2.symm)

/-! ### Step 2: the Hopf module `H*` -/

/-- `(f · h)(x) = f(x S(h))`. -/
def act : D k H →ₗ[k] H →ₗ[k] D k H :=
  LinearMap.mk₂ k (fun f h ↦ toConv (f.ofConv ∘ₗ LinearMap.mulRight k (antipode k h)))
    (fun f g h ↦ rfl) (fun c f h ↦ rfl)
    (fun f a b ↦ by apply WithConv.ext; ext x; simp [mul_add])
    (fun c f a ↦ by apply WithConv.ext; ext x; simp)

omit [FiniteDimensional k H] in
lemma act_apply (f : D k H) (h x : H) : act f h x = f (x * antipode k h) := rfl

/-- `Δ(S h) = ∑ S(h₂) ⊗ S(h₁)`, as a way to write `Δ(S h)`. -/
def reprS {ι : Type*} {h : H} (r : Repr k h ι) : Repr k (antipode k h) ι where
  index := r.index
  left i := antipode k (r.right i)
  right i := antipode k (r.left i)
  eq := (Antipode.comul_antipode_rev r).symm

/-- `g_b(y) = g(yb)`. -/
def shift (g : D k H) (b : H) : D k H := toConv (g.ofConv ∘ₗ LinearMap.mulRight k b)

omit [FiniteDimensional k H] in
lemma con_twist (g : D k H) (t : D k H ⊗[k] H) (a b : H) :
    con g.ofConv (TensorProduct.map (TensorProduct.lift act) (LinearMap.mul' k H)
      (TensorProduct.tensorTensorTensorComm k (D k H) H H H (t ⊗ₜ (a ⊗ₜ b)))) =
      act (con (shift g b).ofConv t) a := by
  induction t with
  | add x y hx hy => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy]
  | tmul f c => simp [shift]

omit [FiniteDimensional k H] in
/-- `∑ g(x₁ S(h₂) h₃) f(x₂ S(h₁)) = ∑ g(x₁) f(x₂ S(h))`, for fixed `x₁, x₂`. -/
lemma cancel (f g : D k H) (y z h : H) :
    ∑ j ∈ (ℛ k h).index, ∑ m ∈ (ℛ k ((ℛ k h).left j)).index,
      g (y * antipode k ((ℛ k ((ℛ k h).left j)).right m) * (ℛ k h).right j) *
        f (z * antipode k ((ℛ k ((ℛ k h).left j)).left m)) = g y * f (z * antipode k h) := by
  let G : H ⊗[k] (H ⊗[k] H) →ₗ[k] k := LinearMap.mul' k k ∘ₗ
    TensorProduct.map (f.ofConv ∘ₗ LinearMap.mulLeft k z ∘ₗ antipode k)
      (g.ofConv ∘ₗ LinearMap.mulLeft k y ∘ₗ LinearMap.mul' k H ∘ₗ (antipode k).rTensor H)
  calc _ = ∑ j ∈ (ℛ k h).index, G (TensorProduct.assoc k H H H
        (comul ((ℛ k h).left j) ⊗ₜ (ℛ k h).right j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_rhs => rw [← (ℛ k ((ℛ k h).left j)).eq]
        simp only [TensorProduct.sum_tmul, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [G, mul_comm, mul_assoc]
    _ = ∑ j ∈ (ℛ k h).index, G ((ℛ k h).left j ⊗ₜ comul ((ℛ k h).right j)) :=
        (HopfModule.regroup G (ℛ k h)).symm
    _ = ∑ j ∈ (ℛ k h).index, g y * f (z * antipode k
          (counit (R := k) ((ℛ k h).right j) • (ℛ k h).left j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [G, Algebra.algebraMap_eq_smul_one]
        ring
    _ = _ := by
        rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, ← map_sum, Shared.sum_smul_counit]

lemma rho_act (f : D k H) (h : H) : rho (act f h) =
    TensorProduct.map (TensorProduct.lift act) (LinearMap.mul' k H)
      (TensorProduct.tensorTensorTensorComm k (D k H) H H H (rho f ⊗ₜ comul h)) := by
  refine con_ext (Module.finBasis k H) fun i ↦ ?_
  generalize hg : (toConv ((Module.finBasis k H).coord i) : D k H) = g
  have hg' : (Module.finBasis k H).coord i = g.ofConv := by rw [← hg]
  rw [hg', con_rho, ← (ℛ k h).eq]
  simp only [TensorProduct.tmul_sum, map_sum, con_twist, con_rho]
  apply WithConv.ext
  refine LinearMap.ext fun x ↦ ?_
  have hsum : ∀ (s : Finset (H × H)) (F : H × H → D k H),
      (∑ j ∈ s, F j).ofConv x = ∑ j ∈ s, F j x := fun s F ↦
    map_sum ((LinearMap.applyₗ x) ∘ₗ (WithConv.linearEquiv k (H →ₗ[k] k)).toLinearMap) F s
  rw [hsum]
  have hr : ∀ j, act (shift g ((ℛ k h).right j) * f) ((ℛ k h).left j) x =
      ∑ i ∈ (ℛ k x).index, ∑ m ∈ (ℛ k ((ℛ k h).left j)).index,
        g ((ℛ k x).left i * antipode k ((ℛ k ((ℛ k h).left j)).right m) * (ℛ k h).right j) *
          f ((ℛ k x).right i * antipode k ((ℛ k ((ℛ k h).left j)).left m)) := fun j ↦ by
    rw [act_apply, mul_apply_mul _ _ (ℛ k x) (reprS (ℛ k ((ℛ k h).left j)))]
    rfl
  simp only [hr]
  rw [Finset.sum_comm]
  simp only [cancel]
  exact mul_apply g (act f h) (ℛ k x)

/-- The right Hopf module `H*` over `H`. -/
def dualModule : RightHopfModule k H (D k H) where
  act := act
  coact := rho
  act_one f := by apply WithConv.ext; ext x; simp [act_apply]
  act_mul f a b := by
    apply WithConv.ext; ext x
    simp [act_apply, antipode_mul_antidistrib, mul_assoc]
  coassoc := rho_coassoc
  counit f := by
    have := con_rho (1 : D k H) f
    rw [one_mul] at this
    refine Eq.trans ?_ this
    change _ = TensorProduct.rid k _ ((1 : D k H).ofConv.lTensor _ (rho f))
    congr 2
  coact_act := rho_act

/-! ### Step 3: integrals in the dual -/

/-- The coinvariants of `H*` are the left integrals of `H*`. -/
lemma coinv_eq : (dualModule (k := k) (H := H)).coinv = leftIntegrals k (D k H) := by
  ext f
  rw [RightHopfModule.mem_coinv]
  change rho f = f ⊗ₜ 1 ↔ ∀ g : D k H, g * f = g 1 • f
  constructor
  · intro h g
    rw [← con_rho, h, con_tmul]
  · intro h
    refine con_ext (Module.finBasis k H) fun i ↦ ?_
    rw [con_tmul]
    exact (con_rho (toConv ((Module.finBasis k H).coord i)) f).trans (h _)

omit [FiniteDimensional k H] in
lemma finrank_dual : Module.finrank k (D k H) = Module.finrank k H :=
  (WithConv.linearEquiv k (H →ₗ[k] k)).finrank_eq.trans Subspace.dual_finrank_eq

lemma finrank_pos : 0 < Module.finrank k H :=
  haveI : Nontrivial H := Bialgebra.nontrivial (R := k)
  Module.finrank_pos

lemma finrank_coinv : Module.finrank k (dualModule (k := k) (H := H)).coinv = 1 := by
  have h := finrank_module (dualModule (k := k) (H := H))
  rw [finrank_dual] at h
  exact Nat.eq_of_mul_eq_mul_right (finrank_pos (k := k) (H := H)) (by rw [← h, one_mul])

lemma finrank_left_dual : Module.finrank k (leftIntegrals k (D k H)) = 1 := by
  rw [← coinv_eq, finrank_coinv]

/-! ### Step 4: the antipode is bijective -/

/-- For a suitable `λ` each linear map `H → k` is `λ · h` for exactly one `h`. -/
lemma exists_generator : ∃ l : D k H, ∀ f : D k H, ∃! h : H, f = act l h :=
  free_generator dualModule finrank_coinv

lemma antipode_bijective : Function.Bijective (antipode k : H →ₗ[k] H) := by
  obtain ⟨l, hl⟩ := exists_generator (k := k) (H := H)
  have hi : Function.Injective (antipode k : H →ₗ[k] H) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    refine (hl 0).unique ?_ (map_zero _).symm
    apply WithConv.ext; ext x
    simp [act_apply, hh]
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-! ### Step 5 -/

lemma generator : ∃ l : H →ₗ[k] k, ∀ f : H →ₗ[k] k, ∃! h : H, ∀ x, f x = l (x * h) := by
  obtain ⟨l, hl⟩ := exists_generator (k := k) (H := H)
  refine ⟨l.ofConv, fun f ↦ ?_⟩
  obtain ⟨h', hh, hu⟩ := hl (toConv f)
  refine ⟨antipode k h', fun x ↦ congrArg (fun F : D k H ↦ F x) hh, fun h hf ↦ ?_⟩
  obtain ⟨h'', rfl⟩ := (antipode_bijective (k := k) (H := H)).2 h
  rw [hu h'' (WithConv.ext (LinearMap.ext hf))]

lemma finrank_left : Module.finrank k (leftIntegrals k H) = 1 := by
  have hm : (leftIntegrals k H).map (hat (k := k) (H := H)).toLinearMap =
      leftIntegrals k (D k (D k H)) := by
    have hmul : ∀ a b : H, hat (k := k) (a * b) = hat a * hat b :=
      fun a b ↦ map_mul (hatBialg (k := k) (H := H)) a b
    have hcounit : ∀ a : H, counit (R := k) (hat (k := k) a) = counit (R := k) a :=
      fun a ↦ CoalgHomClass.counit_comp_apply (hatBialg (k := k) (H := H)) a
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩ F
      obtain ⟨h, rfl⟩ := (hat (k := k) (H := H)).surjective F
      change hat h * hat s = counit (R := k) (hat (k := k) h) • hat s
      rw [← hmul, hs h, map_smul, hcounit]
    · intro ht
      obtain ⟨s, rfl⟩ := (hat (k := k) (H := H)).surjective t
      refine ⟨s, fun h ↦ (hat (k := k) (H := H)).injective ?_, rfl⟩
      rw [hmul, ht (hat h), map_smul, hcounit]
  rw [← finrank_left_dual (k := k) (H := D k H), ← hm]
  exact (LinearEquiv.finrank_map_eq (hat (k := k) (H := H)) _).symm

lemma finrank_right : Module.finrank k (rightIntegrals k H) = 1 := by
  let S := LinearEquiv.ofBijective (antipode k : H →ₗ[k] H) antipode_bijective
  have h1 : (leftIntegrals k H).map S.toLinearMap ≤ rightIntegrals k H := by
    rintro _ ⟨t, ht, rfl⟩ x
    obtain ⟨h, rfl⟩ := (antipode_bijective (k := k) (H := H)).2 x
    change antipode k t * antipode k h = counit (R := k) (antipode k h) • antipode k t
    rw [← antipode_mul_antidistrib, ht h, map_smul, counit_antipode]
  have h2 : (rightIntegrals k H).map S.toLinearMap ≤ leftIntegrals k H := by
    rintro _ ⟨t, ht, rfl⟩ x
    obtain ⟨h, rfl⟩ := (antipode_bijective (k := k) (H := H)).2 x
    change antipode k h * antipode k t = counit (R := k) (antipode k h) • antipode k t
    rw [← antipode_mul_antidistrib, ht h, map_smul, counit_antipode]
  have e1 := Submodule.finrank_mono h1
  have e2 := Submodule.finrank_mono h2
  rw [LinearEquiv.finrank_map_eq] at e1 e2
  rw [finrank_left] at e1 e2
  exact le_antisymm e2 e1

/-! ### The two examples of the statement -/

lemma eq_span {A : Submodule k H} (hA : Module.finrank k A = 1) {t : H} (ht : t ∈ A)
    (h0 : t ≠ 0) : A = Submodule.span k {t} :=
  (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 ht)
    (by rw [hA, finrank_span_singleton h0])).symm

section Group
variable (k) (G : Type w) [Group G] [Fintype G]

/-- `∑ g` in `k[G]`. -/
def total : MonoidAlgebra k G := ∑ g : G, MonoidAlgebra.single g 1

lemma total_ne : total k G ≠ 0 := by
  classical
  intro h
  have h1 : (e (1 : G) : D k (MonoidAlgebra k G)).ofConv (total k G) = 1 := by
    rw [total, map_sum]
    simp [e_apply]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

lemma group_integrals : leftIntegrals k (MonoidAlgebra k G) = Submodule.span k {total k G} ∧
    rightIntegrals k (MonoidAlgebra k G) = Submodule.span k {total k G} := by
  refine ⟨eq_span finrank_left ?_ (total_ne k G), eq_span finrank_right ?_ (total_ne k G)⟩
  · have : LinearMap.mulRight k (total k G) =
        (counit (R := k) (A := MonoidAlgebra k G)).smulRight (total k G) := by
      apply (MonoidAlgebra.basis G k).ext
      intro u
      simp only [MonoidAlgebra.basis_apply, LinearMap.mulRight_apply, LinearMap.smulRight_apply,
        MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul]
      simp only [total, Finset.mul_sum, MonoidAlgebra.single_mul_single, mul_one]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun _ ↦ rfl
    exact fun h ↦ LinearMap.congr_fun this h
  · have : LinearMap.mulLeft k (total k G) =
        (counit (R := k) (A := MonoidAlgebra k G)).smulRight (total k G) := by
      apply (MonoidAlgebra.basis G k).ext
      intro u
      simp only [MonoidAlgebra.basis_apply, LinearMap.mulLeft_apply, LinearMap.smulRight_apply,
        MonoidAlgebra.counit_single, CommSemiring.counit_apply, one_smul]
      simp only [total, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
      exact Fintype.sum_equiv (Equiv.mulRight u) _ _ fun _ ↦ rfl
    exact fun h ↦ LinearMap.congr_fun this h

lemma function_integrals [DecidableEq G] :
    leftIntegrals k (D k (MonoidAlgebra k G)) = Submodule.span k {e 1} ∧
    rightIntegrals k (D k (MonoidAlgebra k G)) = Submodule.span k {e 1} := by
  have h0 : (e 1 : D k (MonoidAlgebra k G)) ≠ 0 := by
    intro h
    have := congrArg (fun F : D k (MonoidAlgebra k G) ↦ F (MonoidAlgebra.single 1 1)) h
    simp [e_apply] at this
  have hm : ∀ (f g : D k (MonoidAlgebra k G)) (u : G), (f * g) (MonoidAlgebra.single u 1) =
      f (MonoidAlgebra.single u 1) * g (MonoidAlgebra.single u 1) := by
    intro f g u
    simp [LinearMap.convMul_apply]
  have hs : ∀ f : D k (MonoidAlgebra k G), ∀ u : G,
      (counit (R := k) f • (e 1 : D k (MonoidAlgebra k G))) (MonoidAlgebra.single u 1) =
        f (MonoidAlgebra.single 1 1) * (if u = 1 then 1 else 0) := by
    intro f u
    rw [← e_apply (k := k)]
    rfl
  refine ⟨eq_span finrank_left (fun f ↦ fun_ext fun u ↦ ?_) h0,
    eq_span finrank_right (fun f ↦ fun_ext fun u ↦ ?_) h0⟩
  · rw [hm, hs, e_apply]
    by_cases h : u = 1 <;> simp [h]
  · rw [hm, hs, e_apply]
    by_cases h : u = 1 <;> simp [h]

end Group

/-- `ring.hopf.integral.proof` (Larson and Sweedler). For a Hopf algebra of finite dimension the
left integrals and the right integrals have dimension `1`, the antipode is bijective, and one linear
map `λ` gives each linear map `H → k` as `x ↦ λ(xh)` for exactly one `h`. Also the two examples. -/
theorem larson_sweedler (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] :
    (Module.finrank k (leftIntegrals k H) = 1 ∧ Module.finrank k (rightIntegrals k H) = 1) ∧
    Function.Bijective (antipode k : H →ₗ[k] H) ∧
    (∃ l : H →ₗ[k] k, ∀ f : H →ₗ[k] k, ∃! h : H, ∀ x, f x = l (x * h)) ∧
    (∀ (G : Type w) [Group G] [Fintype G] [DecidableEq G],
      leftIntegrals k (MonoidAlgebra k G) =
        Submodule.span k {∑ g : G, MonoidAlgebra.single g 1} ∧
      rightIntegrals k (MonoidAlgebra k G) =
        Submodule.span k {∑ g : G, MonoidAlgebra.single g 1} ∧
      leftIntegrals k (D k (MonoidAlgebra k G)) = Submodule.span k {functions.symm (Pi.single 1 1)} ∧
      rightIntegrals k (D k (MonoidAlgebra k G)) =
        Submodule.span k {functions.symm (Pi.single 1 1)} ∧
      ∀ f : D k (MonoidAlgebra k G), f (∑ g : G, MonoidAlgebra.single g 1) =
        ∑ g : G, f (MonoidAlgebra.single g 1)) :=
  ⟨⟨finrank_left, finrank_right⟩, antipode_bijective, generator, fun G _ _ _ ↦
    ⟨(group_integrals k G).1, (group_integrals k G).2, (function_integrals k G).1,
      (function_integrals k G).2, fun f ↦ map_sum f.ofConv _ _⟩⟩

end
end Arche.Lessons.HopfAlgebras.Integral
