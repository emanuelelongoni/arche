import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.ZMod.Basic
import Arche.Lessons.Monoidal.Traces

/-!
# A dimension that can be negative

The category of vector spaces of finite dimension with a decomposition into two subspaces, with its
two symmetric braidings. The indices `0` and `1` are the elements of `ZMod 2`.
-/

namespace Arche.Lessons.Monoidal.Graded

open CategoryTheory MonoidalCategory TensorProduct

universe u

variable (k : Type u) [Field k]

/-- A vector space of finite dimension with a fixed decomposition into two subspaces. -/
structure Space where
  V : ModuleCat.{u} k
  finite : Module.Finite k V
  part : ZMod 2 → Submodule k V
  compl : IsCompl (part 0) (part 1)

attribute [instance] Space.finite

variable {k}

/-- A linear map that sends each part to the part with the same index. -/
@[ext] structure Hom (V W : Space k) where
  lin : V.V →ₗ[k] W.V
  mem : ∀ i, ∀ v ∈ V.part i, lin v ∈ W.part i

instance : Category (Space k) where
  Hom := Hom
  id V := ⟨LinearMap.id, fun _ _ h => h⟩
  comp f g := ⟨g.lin ∘ₗ f.lin, fun i v h => g.mem i _ (f.mem i v h)⟩

theorem hom_ext {V W : Space k} {f g : V ⟶ W} (h : f.lin = g.lin) : f = g := Hom.ext h

theorem two (i : ZMod 2) : i = 0 ∨ i = 1 := by decide +revert

theorem other : ∀ i j : ZMod 2, ¬ i + 1 = j → i + j = 0 := by decide

/-- Every vector is the sum of its two components. -/
theorem split (V : Space k) (v : V.V) : ∃ a ∈ V.part 0, ∃ b ∈ V.part 1, a + b = v :=
  Submodule.mem_sup.1 (V.compl.sup_eq_top ▸ Submodule.mem_top)

/-- The products `v ⊗ w` with `v ∈ V_i`, `w ∈ W_j` and `i + j = l`. -/
def homogeneous (V W : Space k) (l : ZMod 2) : Set (V.V ⊗[k] W.V) :=
  {t | ∃ i j, i + j = l ∧ ∃ v ∈ V.part i, ∃ w ∈ W.part j, v ⊗ₜ[k] w = t}

/-- Linear maps on a tensor product agree if they agree for vectors in the parts. -/
theorem tensor_ext {V W : Space k} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : V.V ⊗[k] W.V →ₗ[k] M}
    (h : ∀ i j, ∀ v ∈ V.part i, ∀ w ∈ W.part j, f (v ⊗ₜ w) = g (v ⊗ₜ w)) : f = g := by
  apply TensorProduct.ext'
  intro v w
  obtain ⟨a, ha, b, hb, rfl⟩ := split V v
  obtain ⟨c, hc, d, hd, rfl⟩ := split W w
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
  rw [h 0 0 a ha c hc, h 1 0 b hb c hc, h 0 1 a ha d hd, h 1 1 b hb d hd]

/-- The projection of `V` to `V_1` along `V_0`. -/
noncomputable def odd (V : Space k) : V.V →ₗ[k] V.V := (V.part 1).projection (V.part 0) V.compl.symm

theorem odd_zero {V : Space k} {v : V.V} (h : v ∈ V.part 0) : odd V v = 0 :=
  (Submodule.projection_apply_eq_zero_iff _).2 h

theorem odd_one {V : Space k} {v : V.V} (h : v ∈ V.part 1) : odd V v = v := by
  unfold odd
  rw [← Submodule.coe_projectionOnto_apply, Submodule.projectionOnto_apply_of_mem_left _ h]

/-- The projection of `V ⊗ W` to the part with the index `1`. -/
noncomputable def tensorOdd (V W : Space k) : V.V ⊗[k] W.V →ₗ[k] V.V ⊗[k] W.V :=
  TensorProduct.map (odd V) (LinearMap.id - odd W) +
    TensorProduct.map (LinearMap.id - odd V) (odd W)

theorem tensorOdd_apply {V W : Space k} (l : ZMod 2) {t : V.V ⊗[k] W.V}
    (h : t ∈ Submodule.span k (homogeneous V W l)) : tensorOdd V W t = if l = 0 then 0 else t := by
  induction h using Submodule.span_induction with
  | mem t h =>
    obtain ⟨i, j, rfl, v, hv, w, hw, rfl⟩ := h
    rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
    · simp [tensorOdd, odd_zero hv, odd_zero hw]
    · simp [tensorOdd, odd_zero hv, odd_one hw]
    · simp [tensorOdd, odd_one hv, odd_zero hw]
    · simp [tensorOdd, odd_one hv, odd_one hw, show (1 : ZMod 2) + 1 = 0 from rfl]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul c x _ hx => rw [map_smul, hx]; split_ifs <;> simp

/-- The tensor product with `(V ⊗ W)_0 = V_0 ⊗ W_0 ⊕ V_1 ⊗ W_1` and
`(V ⊗ W)_1 = V_0 ⊗ W_1 ⊕ V_1 ⊗ W_0`. -/
@[reducible] def tensor (V W : Space k) : Space k where
  V := ModuleCat.of k (V.V ⊗[k] W.V)
  finite := inferInstanceAs (Module.Finite k (V.V ⊗[k] W.V))
  part l := Submodule.span k (homogeneous V W l)
  compl := by
    refine ⟨Submodule.disjoint_def.2 fun t h0 h1 => ?_, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
    · have a := tensorOdd_apply 0 h0
      have b := tensorOdd_apply 1 h1
      rw [a] at b
      simpa using b.symm
    · intro t _
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => exact Submodule.add_mem _ (hx trivial) (hy trivial)
      | tmul v w =>
        have key : ∀ i j, ∀ v ∈ V.part i, ∀ w ∈ W.part j, v ⊗ₜ[k] w ∈
            Submodule.span k (homogeneous V W 0) ⊔ Submodule.span k (homogeneous V W 1) := by
          intro i j v hv w hw
          have h : ∀ l, i + j = l → v ⊗ₜ[k] w ∈ Submodule.span k (homogeneous V W l) :=
            fun l hl => Submodule.subset_span ⟨i, j, hl, v, hv, w, hw, rfl⟩
          rcases two (i + j) with hl | hl
          · exact Submodule.mem_sup_left (h 0 hl)
          · exact Submodule.mem_sup_right (h 1 hl)
        obtain ⟨a, ha, b, hb, rfl⟩ := split V v
        obtain ⟨c, hc, d, hd, rfl⟩ := split W w
        rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
        exact Submodule.add_mem _ (Submodule.add_mem _ (key 0 0 a ha c hc) (key 0 1 a ha d hd))
          (Submodule.add_mem _ (key 1 0 b hb c hc) (key 1 1 b hb d hd))

/-- The index of `v ⊗ w` is the sum of the indices. -/
theorem tmul_mem {V W : Space k} {i j l : ZMod 2} (hl : i + j = l) {v : V.V} (hv : v ∈ V.part i)
    {w : W.V} (hw : w ∈ W.part j) : (v ⊗ₜ[k] w : V.V ⊗[k] W.V) ∈ (tensor V W).part l :=
  Submodule.subset_span ⟨i, j, hl, v, hv, w, hw, rfl⟩

/-- A linear map on `V ⊗ W` respects the parts if it does so for products of vectors in the
parts. -/
theorem tensor_mem {V W : Space k} {M : Type*} [AddCommGroup M] [Module k M]
    (f : V.V ⊗[k] W.V →ₗ[k] M) (S : ZMod 2 → Submodule k M)
    (h : ∀ i j, ∀ v ∈ V.part i, ∀ w ∈ W.part j, f (v ⊗ₜ w) ∈ S (i + j)) (l : ZMod 2)
    (t : V.V ⊗[k] W.V) (ht : t ∈ (tensor V W).part l) : f t ∈ S l := by
  have : (tensor V W).part l ≤ (S l).comap f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, j, rfl, v, hv, w, hw, rfl⟩
    exact h i j v hv w hw
  exact this ht

/-- The unit `k` with `k_1 = 0`. -/
@[reducible] def unit : Space k where
  V := ModuleCat.of k k
  finite := inferInstanceAs (Module.Finite k k)
  part l := if l = 0 then ⊤ else ⊥
  compl := by simpa using isCompl_top_bot

theorem unit_zero (c : k) : c ∈ (unit (k := k)).part 0 := by
  change c ∈ (⊤ : Submodule k k)
  exact Submodule.mem_top

theorem unit_one {c : k} (h : c ∈ (unit (k := k)).part 1) : c = 0 := by
  change c ∈ (⊥ : Submodule k k) at h
  exact (Submodule.mem_bot k).1 h

/-- The tensor product of two arrows. -/
noncomputable def tensorMap {V V' W W' : Space k} (f : V ⟶ V') (g : W ⟶ W') :
    tensor V W ⟶ tensor V' W' where
  lin := TensorProduct.map f.lin g.lin
  mem := tensor_mem _ (tensor V' W').part fun i j v hv w hw =>
    tmul_mem rfl (f.mem i v hv) (g.mem j w hw)

/-- A linear bijection that respects the parts in both directions. -/
def mkIso {V W : Space k} (e : V.V ≃ₗ[k] W.V) (h : ∀ i, ∀ v ∈ V.part i, e v ∈ W.part i)
    (h' : ∀ i, ∀ w ∈ W.part i, e.symm w ∈ V.part i) : V ≅ W where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, h'⟩
  hom_inv_id := hom_ext (LinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun w => e.apply_symm_apply w)

/-- The associativity of the tensor product of vector spaces respects the parts. -/
noncomputable def assoc (V W Z : Space k) : tensor (tensor V W) Z ≅ tensor V (tensor W Z) :=
  mkIso (TensorProduct.assoc k V.V W.V Z.V)
    (tensor_mem (V := tensor V W) (W := Z) (TensorProduct.assoc k V.V W.V Z.V).toLinearMap
      (tensor V (tensor W Z)).part fun i j t ht z hz =>
        tensor_mem ((TensorProduct.assoc k V.V W.V Z.V).toLinearMap ∘ₗ
          (TensorProduct.mk k (V.V ⊗[k] W.V) Z.V).flip z)
          (fun i => (tensor V (tensor W Z)).part (i + j))
          (fun a b _ hv _ hw => tmul_mem (W := tensor W Z) (add_assoc a b j).symm hv
            (tmul_mem rfl hw hz)) i t ht)
    (tensor_mem (V := V) (W := tensor W Z) (TensorProduct.assoc k V.V W.V Z.V).symm.toLinearMap
      (tensor (tensor V W) Z).part fun i j v hv t ht =>
        tensor_mem ((TensorProduct.assoc k V.V W.V Z.V).symm.toLinearMap ∘ₗ
          TensorProduct.mk k V.V (W.V ⊗[k] Z.V) v)
          (fun j => (tensor (tensor V W) Z).part (i + j))
          (fun a b _ hw _ hz => tmul_mem (V := tensor V W) (add_assoc i a b)
            (tmul_mem rfl hv hw) hz) j t ht)

noncomputable instance : MonoidalCategoryStruct (Space k) where
  tensorObj := tensor
  tensorUnit := unit
  tensorHom := tensorMap
  whiskerLeft V _ _ g := tensorMap (𝟙 V) g
  whiskerRight f W := tensorMap f (𝟙 W)
  associator := assoc
  leftUnitor V := mkIso (TensorProduct.lid k V.V)
    (tensor_mem (V := unit) (W := V) (TensorProduct.lid k V.V).toLinearMap V.part
      fun i j c hc v hv => by
        change c • v ∈ _
        rcases two i with rfl | rfl
        · rw [zero_add]; exact Submodule.smul_mem _ _ hv
        · rw [unit_one hc, zero_smul]; exact Submodule.zero_mem _)
    (fun i v hv => tmul_mem (V := unit) (zero_add i) (unit_zero 1) hv)
  rightUnitor V := mkIso (TensorProduct.rid k V.V)
    (tensor_mem (V := V) (W := unit) (TensorProduct.rid k V.V).toLinearMap V.part
      fun i j v hv c hc => by
        change c • v ∈ _
        rcases two j with rfl | rfl
        · rw [add_zero]; exact Submodule.smul_mem _ _ hv
        · rw [unit_one hc, zero_smul]; exact Submodule.zero_mem _)
    (fun i v hv => tmul_mem (W := unit) (add_zero i) hv (unit_zero 1))

/-- The functor that forgets the decomposition. -/
def forgetParts : Space k ⥤ ModuleCat.{u} k where
  obj V := V.V
  map f := ModuleCat.ofHom f.lin

instance : (forgetParts (k := k)).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

/-- The monoidal category. Its equations hold because they hold for vector spaces. -/
noncomputable instance : MonoidalCategory (Space k) :=
  Monoidal.induced forgetParts
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => by ext1; exact TensorProduct.ext rfl
      whiskerRight_eq := fun _ _ => by ext1; exact TensorProduct.ext rfl
      tensorHom_eq := fun _ _ => by ext1; exact TensorProduct.ext rfl
      associator_eq := fun _ _ _ => by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
      leftUnitor_eq := fun _ => by ext1; exact TensorProduct.ext rfl
      rightUnitor_eq := fun _ => by ext1; exact TensorProduct.ext rfl }

section Braidings

/-- The sign `s ^ (i j)`: it is `s` for `i = j = 1` and `1` otherwise. -/
def sgn (s : k) (i j : ZMod 2) : k := s ^ (i.val * j.val)

variable {s : k}

theorem sgn_swap (hs : s * s = 1) (i j : ZMod 2) : sgn s i j * sgn s j i = 1 := by
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> simp [sgn, ZMod.val_one, hs]

/-- Step 1. The sign in the first hexagon equation. -/
theorem sgn_add_left (hs : s * s = 1) (i j l : ZMod 2) :
    sgn s (i + j) l = sgn s j l * sgn s i l := by
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> rcases two l with rfl | rfl <;>
    simp [sgn, ZMod.val_one, hs, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- Step 1. The sign in the second hexagon equation. -/
theorem sgn_add_right (hs : s * s = 1) (i j l : ZMod 2) :
    sgn s i (j + l) = sgn s i j * sgn s i l := by
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;> rcases two l with rfl | rfl <;>
    simp [sgn, ZMod.val_one, hs, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- The linear map `v ⊗ w ↦ s^(ij) w ⊗ v`. -/
noncomputable def swapLin (s : k) (V W : Space k) : V.V ⊗[k] W.V →ₗ[k] W.V ⊗[k] V.V :=
  (TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ
    (LinearMap.id + (s - 1) • TensorProduct.map (odd V) (odd W))

theorem swapLin_tmul (s : k) {V W : Space k} {i j : ZMod 2} {v : V.V} (hv : v ∈ V.part i) {w : W.V}
    (hw : w ∈ W.part j) : swapLin s V W (v ⊗ₜ w) = sgn s i j • (w ⊗ₜ[k] v) := by
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · simp [swapLin, sgn, odd_zero hv]
  · simp [swapLin, sgn, odd_zero hv]
  · simp [swapLin, sgn, odd_zero hw]
  · simp only [swapLin, sgn, odd_one hv, odd_one hw, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.map_tmul, map_add, map_smul,
      LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, ZMod.val_one, mul_one, pow_one]
    rw [sub_smul, one_smul, add_sub_cancel]

/-- Step 1. The exchange preserves the decompositions. -/
noncomputable def swap (s : k) (V W : Space k) : tensor V W ⟶ tensor W V where
  lin := swapLin s V W
  mem := tensor_mem _ (tensor W V).part fun i j v hv w hw => by
    rw [swapLin_tmul s hv hw]
    exact Submodule.smul_mem _ _ (tmul_mem (add_comm j i) hw hv)

theorem swap_swap (hs : s * s = 1) (V W : Space k) : swap s V W ≫ swap s W V = 𝟙 (tensor V W) := by
  apply hom_ext
  apply tensor_ext
  intro i j v hv w hw
  change swapLin s W V (swapLin s V W (v ⊗ₜ w)) = v ⊗ₜ w
  rw [swapLin_tmul s hv hw, map_smul, swapLin_tmul s hw hv, smul_smul, sgn_swap hs, one_smul]

/-- Part (a). For `s = 1` and for `s = -1` the exchange `v ⊗ w ↦ s^(ij) w ⊗ v` is a symmetric
braiding. -/
@[reducible] noncomputable def symmetric (s : k) (hs : s * s = 1) : SymmetricCategory (Space k) where
  braiding V W := ⟨swap s V W, swap s W V, swap_swap hs V W, swap_swap hs W V⟩
  braiding_naturality_right V {W W'} g := by
    apply hom_ext
    apply tensor_ext (V := V) (W := W)
    intro i j v hv w hw
    change swapLin s V W' (v ⊗ₜ g.lin w) =
      TensorProduct.map g.lin LinearMap.id (swapLin s V W (v ⊗ₜ w))
    rw [swapLin_tmul s hv hw, swapLin_tmul s hv (g.mem j w hw), map_smul]
    rfl
  braiding_naturality_left {V V'} f W := by
    apply hom_ext
    apply tensor_ext (V := V) (W := W)
    intro i j v hv w hw
    change swapLin s V' W (f.lin v ⊗ₜ w) =
      TensorProduct.map LinearMap.id f.lin (swapLin s V W (v ⊗ₜ w))
    rw [swapLin_tmul s hv hw, swapLin_tmul s (f.mem i v hv) hw, map_smul]
    rfl
  hexagon_forward V W Z := by
    apply hom_ext
    apply TensorProduct.ext
    apply tensor_ext (V := V) (W := W)
    intro i j v hv w hw
    ext z
    obtain ⟨a, ha, b, hb, rfl⟩ := split Z z
    have key : ∀ l, ∀ z ∈ Z.part l,
        (TensorProduct.assoc k W.V Z.V V.V) (swapLin s V (tensor W Z) (v ⊗ₜ (w ⊗ₜ z))) =
        TensorProduct.map LinearMap.id (swapLin s V Z) ((TensorProduct.assoc k W.V V.V Z.V)
          ((swapLin s V W (v ⊗ₜ w)) ⊗ₜ z)) := by
      intro l z hz
      rw [swapLin_tmul (W := tensor W Z) s hv (tmul_mem rfl hw hz), swapLin_tmul s hv hw,
        ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, sgn_add_right hs, mul_smul]
      change _ = sgn s i j • (w ⊗ₜ[k] swapLin s V Z (v ⊗ₜ z))
      rw [swapLin_tmul s hv hz, TensorProduct.tmul_smul]
      rfl
    change (TensorProduct.assoc k W.V Z.V V.V) (swapLin s V (tensor W Z) (v ⊗ₜ (w ⊗ₜ (a + b)))) =
      TensorProduct.map LinearMap.id (swapLin s V Z) ((TensorProduct.assoc k W.V V.V Z.V)
          ((swapLin s V W (v ⊗ₜ w)) ⊗ₜ (a + b)))
    simp only [TensorProduct.tmul_add, map_add]
    rw [key 0 a ha, key 1 b hb]
  hexagon_reverse V W Z := by
    rw [← cancel_epi (α_ V W Z).hom]
    apply hom_ext
    apply TensorProduct.ext
    apply tensor_ext (V := V) (W := W)
    intro i j v hv w hw
    ext z
    obtain ⟨a, ha, b, hb, rfl⟩ := split Z z
    have key : ∀ l, ∀ z ∈ Z.part l,
        (TensorProduct.assoc k Z.V V.V W.V).symm (swapLin s (tensor V W) Z ((v ⊗ₜ w) ⊗ₜ z)) =
        TensorProduct.map (swapLin s V Z) LinearMap.id ((TensorProduct.assoc k V.V Z.V W.V).symm
          (v ⊗ₜ (swapLin s W Z (w ⊗ₜ z)))) := by
      intro l z hz
      rw [swapLin_tmul (V := tensor V W) s (tmul_mem rfl hv hw) hz, swapLin_tmul s hw hz,
        TensorProduct.tmul_smul, map_smul, map_smul, map_smul, sgn_add_left hs, mul_smul]
      change _ = sgn s j l • (swapLin s V Z (v ⊗ₜ z) ⊗ₜ[k] w)
      rw [swapLin_tmul s hv hz, ← TensorProduct.smul_tmul']
      rfl
    change (TensorProduct.assoc k Z.V V.V W.V).symm
        (swapLin s (tensor V W) Z ((v ⊗ₜ w) ⊗ₜ (a + b))) =
      TensorProduct.map (swapLin s V Z) LinearMap.id ((TensorProduct.assoc k V.V Z.V W.V).symm
          (v ⊗ₜ (swapLin s W Z (w ⊗ₜ (a + b)))))
    simp only [TensorProduct.tmul_add, map_add]
    rw [key 0 a ha, key 1 b hb]
  symmetry V W := swap_swap hs V W

end Braidings

section Traces

/-- The dual space. A linear form has the index `i` if it vanishes on the other part. -/
@[reducible] def dual (V : Space k) : Space k where
  V := ModuleCat.of k (Module.Dual k V.V)
  finite := inferInstanceAs (Module.Finite k (Module.Dual k V.V))
  part i := (V.part (i + 1)).dualAnnihilator
  compl := Subspace.isCompl_dualAnnihilator V.compl.symm

/-- The indices of a basis whose elements lie in one of the two parts. -/
abbrev Index (V : Space k) : Type :=
  Fin (Module.finrank k (V.part 0)) ⊕ Fin (Module.finrank k (V.part 1))

/-- Step 2. A basis whose elements lie in one of the two parts. -/
noncomputable def basis (V : Space k) : Module.Basis (Index V) k V.V :=
  ((Module.finBasis k (V.part 0)).prod (Module.finBasis k (V.part 1))).map
    (Submodule.prodEquivOfIsCompl _ _ V.compl)

/-- The index of a basis vector. -/
def index (V : Space k) : Index V → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1)

theorem basis_inl (V : Space k) (a) : basis V (Sum.inl a) = Module.finBasis k (V.part 0) a := by
  simp [basis]

theorem basis_inr (V : Space k) (b) : basis V (Sum.inr b) = Module.finBasis k (V.part 1) b := by
  simp [basis]

theorem basis_mem (V : Space k) (m : Index V) : basis V m ∈ V.part (index V m) := by
  rcases m with a | b
  · rw [basis_inl]; exact Subtype.mem _
  · rw [basis_inr]; exact Subtype.mem _

theorem coord_inl (V : Space k) (a) {v : V.V} (hv : v ∈ V.part 0) :
    (basis V).coord (Sum.inl a) v = (Module.finBasis k (V.part 0)).repr ⟨v, hv⟩ a := by
  have := Submodule.prodEquivOfIsCompl_symm_apply_left _ _ V.compl ⟨v, hv⟩
  simp only at this
  simp [basis, this]

theorem coord_inr (V : Space k) (b) {v : V.V} (hv : v ∈ V.part 1) :
    (basis V).coord (Sum.inr b) v = (Module.finBasis k (V.part 1)).repr ⟨v, hv⟩ b := by
  have := Submodule.prodEquivOfIsCompl_symm_apply_right _ _ V.compl ⟨v, hv⟩
  simp only at this
  simp [basis, this]

/-- Step 2. The coordinate function of a basis vector has the index of the vector. -/
theorem coord_mem (V : Space k) (m : Index V) : (basis V).coord m ∈ (dual V).part (index V m) := by
  refine (Submodule.mem_dualAnnihilator _).2 fun v hv => ?_
  rcases m with a | b
  · have hv : v ∈ V.part 1 := hv
    have := Submodule.prodEquivOfIsCompl_symm_apply_right _ _ V.compl ⟨v, hv⟩
    simp only at this
    simp [basis, this]
  · have hv : v ∈ V.part 0 := hv
    have := Submodule.prodEquivOfIsCompl_symm_apply_left _ _ V.compl ⟨v, hv⟩
    simp only at this
    simp [basis, this]

/-- Step 2. The space of linear forms is a left dual, with the evaluation and the coevaluation of
vector spaces. -/
@[reducible] noncomputable def dualPairing (V : Space k) : ExactPairing V (dual V) where
  coevaluation' :=
    { lin := LinearMap.toSpanSingleton k (V.V ⊗[k] Module.Dual k V.V)
        (∑ m, basis V m ⊗ₜ[k] (basis V).coord m)
      mem := fun i c hc => by
        change c • (∑ m, basis V m ⊗ₜ[k] (basis V).coord m) ∈ (tensor V (dual V)).part i
        rcases two i with rfl | rfl
        · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ => ?_)
          exact tmul_mem (W := dual V) (CharTwo.add_self_eq_zero _) (basis_mem V m) (coord_mem V m)
        · rw [unit_one hc, zero_smul]; exact Submodule.zero_mem _ }
  evaluation' :=
    { lin := TensorProduct.lift LinearMap.id
      mem := tensor_mem (V := dual V) (W := V) _ (unit (k := k)).part fun i j ξ hξ v hv => by
        change (show Module.Dual k V.V from ξ) v ∈ _
        by_cases h : i + 1 = j
        · subst h
          rw [(Submodule.mem_dualAnnihilator _).1 hξ v hv]
          exact Submodule.zero_mem _
        · have : i + j = 0 := other i j h
          rw [this]; exact unit_zero _ }
  coevaluation_evaluation' :=
    hom_ext (congrArg ModuleCat.Hom.hom (Duals.basisDual (basis V)).coevaluation_evaluation')
  evaluation_coevaluation' :=
    hom_ext (congrArg ModuleCat.Hom.hom (Duals.basisDual (basis V)).evaluation_coevaluation')

/-- The restriction of an arrow to a part. -/
def restrict {V : Space k} (f : V ⟶ V) (i : ZMod 2) : V.part i →ₗ[k] V.part i :=
  f.lin.restrict (f.mem i)

/-- Step 2. The trace for the dual space is the sum of the numbers `± e_m^*(f(e_m))`. -/
theorem trace_sum (s : k) (hs : s * s = 1) (V : Space k) (f : V ⟶ V) :
    (@Traces.tr _ _ _ (symmetric s hs) V (dual V) (dualPairing V) f).lin (1 : k) =
      ∑ m, sgn s (index V m) (index V m) * (basis V).coord m (f.lin (basis V m)) := by
  change (TensorProduct.lift LinearMap.id) (swapLin s V (dual V)
    ((TensorProduct.map f.lin LinearMap.id)
      ((1 : k) • ∑ m, basis V m ⊗ₜ[k] (basis V).coord m))) = _
  rw [one_smul, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [TensorProduct.map_tmul]
  refine (congrArg _ (swapLin_tmul s (W := dual V) (f.mem _ _ (basis_mem V m))
    (coord_mem V m))).trans ?_
  rw [map_smul]
  rfl

/-- Part (b). The trace is `tr f_0 + s tr f_1`, for every left dual. -/
theorem trace_eq (s : k) (hs : s * s = 1) (V V' : Space k) [ExactPairing V V'] (f : V ⟶ V) :
    (@Traces.tr _ _ _ (symmetric s hs) V V' _ f).lin (1 : k) =
      LinearMap.trace k _ (restrict f 0) + s * LinearMap.trace k _ (restrict f 1) := by
  let _ := symmetric s hs
  let _ := dualPairing V
  rw [Traces.partA (X' := dual V) V' f, trace_sum s hs V f, Fintype.sum_sum_type,
    LinearMap.trace_eq_matrix_trace k (Module.finBasis k (V.part 0)),
    LinearMap.trace_eq_matrix_trace k (Module.finBasis k (V.part 1)), Matrix.trace, Matrix.trace,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, coord_inl V a (f.mem 0 _ (basis_mem V (.inl a)))]
    simp only [index, Sum.elim_inl, sgn, ZMod.val_zero, mul_zero, pow_zero, one_mul]
    congr 2
    exact Subtype.ext (congrArg f.lin (basis_inl V a))
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, coord_inr V b (f.mem 1 _ (basis_mem V (.inr b)))]
    simp only [index, Sum.elim_inr, sgn, ZMod.val_one, mul_one, pow_one]
    congr 3
    exact Subtype.ext (congrArg f.lin (basis_inr V b))

/-- Part (c). The dimension is `dim V_0 + s dim V_1`. -/
theorem dimension_eq (s : k) (hs : s * s = 1) (V V' : Space k) [ExactPairing V V'] :
    (@Traces.tr _ _ _ (symmetric s hs) V V' _ (𝟙 V)).lin (1 : k) =
      (Module.finrank k (V.part 0) : k) + s * (Module.finrank k (V.part 1) : k) := by
  have h : ∀ i, restrict (𝟙 V) i = LinearMap.id := fun i => rfl
  rw [trace_eq, h, h, LinearMap.trace_id, LinearMap.trace_id]

end Traces

/-- **x.cat.monoidal.graded.solution**, all parts. There are two symmetric braidings, one with
`c(v ⊗ w) = w ⊗ v` and one with `c'(v ⊗ w) = (-1)^(ij) w ⊗ v` for `v ∈ V_i`, `w ∈ W_j`. Every
object has a left dual, and for every left dual the trace is `tr f_0 + tr f_1` for `c` and
`tr f_0 - tr f_1` for `c'`; the dimensions are `dim V_0 + dim V_1` and `dim V_0 - dim V_1`. -/
theorem solution (k : Type u) [Field k] :
    (∀ V : Space k, ∃ V' : Space k, Nonempty (ExactPairing V V')) ∧
    (∃ c : SymmetricCategory (Space k),
      (∀ (V W : Space k) (v : V.V) (w : W.V), (c.braiding V W).hom.lin (v ⊗ₜ[k] w) = w ⊗ₜ[k] v) ∧
      ∀ (V V' : Space k) [ExactPairing V V'],
        (∀ f : V ⟶ V, (Traces.tr V V' f).lin (1 : k) =
          LinearMap.trace k _ (restrict f 0) + LinearMap.trace k _ (restrict f 1)) ∧
        (Traces.tr V V' (𝟙 V)).lin (1 : k) =
          (Module.finrank k (V.part 0) : k) + (Module.finrank k (V.part 1) : k)) ∧
    (∃ c : SymmetricCategory (Space k),
      (∀ (V W : Space k) (i j : ZMod 2), ∀ v ∈ V.part i, ∀ w ∈ W.part j,
        (c.braiding V W).hom.lin (v ⊗ₜ[k] w) = (-1 : k) ^ (i.val * j.val) • (w ⊗ₜ[k] v)) ∧
      ∀ (V V' : Space k) [ExactPairing V V'],
        (∀ f : V ⟶ V, (Traces.tr V V' f).lin (1 : k) =
          LinearMap.trace k _ (restrict f 0) - LinearMap.trace k _ (restrict f 1)) ∧
        (Traces.tr V V' (𝟙 V)).lin (1 : k) =
          (Module.finrank k (V.part 0) : k) - (Module.finrank k (V.part 1) : k)) := by
  refine ⟨fun V => ⟨dual V, ⟨dualPairing V⟩⟩, ⟨symmetric 1 (by simp), fun V W v w => ?_,
    fun V V' _ => ⟨fun f => ?_, ?_⟩⟩, ⟨symmetric (-1) (by simp), fun V W i j v hv w hw => ?_,
    fun V V' _ => ⟨fun f => ?_, ?_⟩⟩⟩
  · change swapLin 1 V W (v ⊗ₜ w) = _
    simp [swapLin]
  · rw [trace_eq, one_mul]
  · rw [dimension_eq, one_mul]
  · exact swapLin_tmul (-1) hv hw
  · rw [trace_eq, neg_one_mul, ← sub_eq_add_neg]
  · rw [dimension_eq, neg_one_mul, ← sub_eq_add_neg]

end Arche.Lessons.Monoidal.Graded
