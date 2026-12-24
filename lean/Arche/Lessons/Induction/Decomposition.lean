import Arche.Lessons.Induction.Support
import Mathlib.GroupTheory.DoubleCoset

/-!
# Mackey decomposition, products and stages (`grp.induction.decomposition`)
-/
noncomputable section
namespace Arche.Lessons.Induction.Decomposition
open Representation Module Support
open scoped Classical DirectSum
attribute [local instance 2000] Fintype.ofFinite

section Mackey
variable {G W : Type*} [Group G] (H K : Subgroup G)
  [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ H W)

/-- `K_g = K ∩ g⁻¹ H g`, as a subgroup of `K`. -/
def meet (g : G) : Subgroup K := H.comap ((MulAut.conj g).toMonoidHom.comp K.subtype)

lemma mem_meet (g : G) (y : K) : y ∈ meet H K g ↔ g * y.1 * g⁻¹ ∈ H := Iff.rfl

/-- The homomorphism `y ↦ g y g⁻¹` from `K_g` to `H`. -/
def twist (g : G) : meet H K g →* H :=
  (((MulAut.conj g).toMonoidHom.comp K.subtype).comp (meet H K g).subtype).codRestrict H
    (fun y => y.2)

lemma twist_val (g : G) (y : meet H K g) : (twist H K g y : G) = g * y.1.1 * g⁻¹ := rfl

/-- The representation `W^g` of `K_g`. -/
abbrev conjRep (g : G) : Representation ℂ (meet H K g) W := ρ.comp (twist H K g)

/-- `x` lies in the double coset `H g K`. -/
def Dbl (g x : G) : Prop := ∃ (h : H) (k : K), x = h.1 * g * k.1

variable {H K} in
lemma Dbl.left {g x : G} (h : H) : Dbl H K g (h.1 * x) ↔ Dbl H K g x := by
  constructor
  · rintro ⟨a, b, e⟩
    exact ⟨h⁻¹ * a, b, by rw [← inv_mul_cancel_left h.1 x, e]; simp [mul_assoc]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨h * a, b, by simp [mul_assoc]⟩

variable {H K} in
lemma Dbl.right {g x : G} (k : K) : Dbl H K g (x * k.1) ↔ Dbl H K g x := by
  constructor
  · rintro ⟨a, b, e⟩
    exact ⟨a, b * k⁻¹, by rw [← mul_inv_cancel_right x k.1, e]; simp [mul_assoc]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b * k, by simp [mul_assoc]⟩

/-- The functions in the induced space that vanish outside `H g K`. -/
def block (g : G) : Submodule ℂ (coindV H.subtype ρ) where
  carrier := {f | ∀ x, ¬ Dbl H K g x → f.1 x = 0}
  add_mem' {a b} ha hb x hx := by
    change a.1 x + b.1 x = 0
    rw [ha x hx, hb x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf x hx := by
    change c • f.1 x = 0
    rw [hf x hx, smul_zero]

/-- The translations by `K` preserve the block. -/
lemma block_stable (g : G) (k : K) (f : coindV H.subtype ρ) (hf : f ∈ block H K ρ g) :
    coind H.subtype ρ k.1 f ∈ block H K ρ g :=
  fun x hx => hf (x * k.1) (fun q => hx ((Dbl.right k).mp q))

/-- The function that agrees with `f` on `H g K` and vanishes elsewhere. -/
def cut (g : G) : coindV H.subtype ρ →ₗ[ℂ] block H K ρ g where
  toFun f := ⟨⟨fun x => if Dbl H K g x then f.1 x else 0, by
    intro h x
    change (if Dbl H K g (h.1 * x) then f.1 (h.1 * x) else 0) = ρ h (if Dbl H K g x then f.1 x else 0)
    rw [Dbl.left]
    split_ifs
    · exact f.2 h x
    · simp⟩, fun x hx => ite_eq_right hx⟩
  map_add' a b := by
    ext x
    change (if _ then a.1 x + b.1 x else 0) = (if _ then a.1 x else 0) + (if _ then b.1 x else 0)
    split_ifs <;> simp
  map_smul' c a := by
    ext x
    change (if _ then c • a.1 x else 0) = c • (if _ then a.1 x else 0)
    split_ifs <;> simp

lemma cut_apply (g : G) (f : coindV H.subtype ρ) (x : G) :
    (cut H K ρ g f).1.1 x = if Dbl H K g x then f.1 x else 0 := rfl

/-- Step 1, the direct sum: a function in the induced space is given by its parts on the double
cosets, and these can be prescribed independently. -/
lemma parts_bijective {ι : Type*} [Finite ι] (r : ι → G) (hr : ∀ x, ∃! i, Dbl H K (r i) x) :
    Function.Bijective (LinearMap.pi fun i => cut H K ρ (r i)) := by
  constructor
  · intro a b h
    ext x
    obtain ⟨i, hi, _⟩ := hr x
    have := congrArg (fun f : block H K ρ (r i) => f.1.1 x) (congrFun h i)
    simpa only [LinearMap.pi_apply, cut_apply, ite_eq_left hi] using this
  · intro b
    refine ⟨∑ i, (b i).1, funext fun i => ?_⟩
    ext x
    rw [LinearMap.pi_apply, cut_apply]
    have s : (∑ j, (b j).1).1 x = ∑ j, (b j).1.1 x := by
      rw [Submodule.coe_sum, Finset.sum_apply]
    rw [s]
    split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · intro j _ hj
        exact (b j).2 x fun q => hj ((hr x).unique q hi)
      · simp
    · exact ((b i).2 x hi).symm

/-- Step 1, one double coset: `F(k) = f(gk)`. -/
def restrict (g : G) : block H K ρ g →ₗ[ℂ] coindV (meet H K g).subtype (conjRep H K ρ g) where
  toFun f := ⟨fun k => f.1.1 (g * k.1), fun y k => by
    change f.1.1 (g * (y.1.1 * k.1)) = ρ (twist H K g y) (f.1.1 (g * k.1))
    rw [← f.1.2 (twist H K g y)]
    refine congrArg f.1.1 ?_
    change _ = g * y.1.1 * g⁻¹ * (g * k.1)
    group⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The converse construction `f(hgk) = h · F(k)` does not depend on the choice of `h` and `k`. -/
lemma well_defined (g : G) (F : coindV (meet H K g).subtype (conjRep H K ρ g)) (h h' : H) (k k' : K)
    (e : h.1 * g * k.1 = h'.1 * g * k'.1) : ρ h (F.1 k) = ρ h' (F.1 k') := by
  have e1 : g * (k' * k⁻¹ : K).1 * g⁻¹ = h'.1⁻¹ * h.1 := by
    have : k'.1 = g⁻¹ * h'.1⁻¹ * (h.1 * g * k.1) := by rw [e]; group
    change g * (k'.1 * k.1⁻¹) * g⁻¹ = _
    rw [this]; group
  let y : meet H K g := ⟨k' * k⁻¹, by
    rw [mem_meet, e1]; exact H.mul_mem (H.inv_mem h'.2) h.2⟩
  have e2 : twist H K g y = h'⁻¹ * h := Subtype.ext e1
  have e3 : F.1 k' = ρ (h'⁻¹ * h) (F.1 k) := by
    have := F.2 y k
    change F.1 (k' * k⁻¹ * k) = ρ (twist H K g y) (F.1 k) at this
    rwa [inv_mul_cancel_right, e2] at this
  rw [e3, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

lemma restrict_bijective (g : G) : Function.Bijective (restrict H K ρ g) := by
  constructor
  · intro a b h
    ext x
    by_cases hx : Dbl H K g x
    · obtain ⟨u, v, rfl⟩ := hx
      have := congrArg (fun F : coindV (meet H K g).subtype (conjRep H K ρ g) => F.1 v) h
      change a.1.1 (g * v.1) = b.1.1 (g * v.1) at this
      rw [mul_assoc]
      exact (a.1.2 u _).trans ((congrArg (ρ u) this).trans (b.1.2 u _).symm)
    · rw [a.2 x hx, b.2 x hx]
  · intro F
    let f : G → W := fun x => if hx : Dbl H K g x then ρ hx.choose (F.1 hx.choose_spec.choose) else 0
    have val (h : H) (k : K) : f (h.1 * g * k.1) = ρ h (F.1 k) := by
      have hx : Dbl H K g (h.1 * g * k.1) := ⟨h, k, rfl⟩
      change dite _ _ _ = _
      rw [dite_eq_left hx]
      exact well_defined H K ρ g F _ _ _ _ hx.choose_spec.choose_spec.symm
    have out (x : G) (hx : ¬ Dbl H K g x) : f x = 0 := dite_eq_right hx
    have eqv : f ∈ coindV H.subtype ρ := by
      intro a x
      change f (a.1 * x) = _
      by_cases hx : Dbl H K g x
      · obtain ⟨h, k, rfl⟩ := hx
        rw [val, show a.1 * (h.1 * g * k.1) = (a * h : H).1 * g * k.1 by simp [mul_assoc], val,
          map_mul]
        rfl
      · rw [out x hx, out _ (fun q => hx ((Dbl.left a).mp q)), map_zero]
    refine ⟨⟨⟨f, eqv⟩, out⟩, ?_⟩
    ext k
    change f (g * k.1) = F.1 k
    simpa using val 1 k

/-- `grp.induction.decomposition.proof`, part (a). The family `r` is a system of representatives of
the double cosets `H g K`. -/
theorem mackey [Finite G] {ι : Type*} [DecidableEq ι] (r : ι → G)
    (hr : ∀ x, ∃! i, Dbl H K (r i) x) :
    Nonempty (Representation.Equiv ((coind H.subtype ρ).comp K.subtype)
      (Representation.directSum fun i => coind (meet H K (r i)).subtype (conjRep H K ρ (r i)))) := by
  have inj : Function.Injective r := fun i j e =>
    (hr (r i)).unique ⟨1, 1, by simp⟩ (e ▸ ⟨1, 1, by simp⟩)
  have : Finite ι := Finite.of_injective r inj
  let e1 := LinearEquiv.ofBijective _ (parts_bijective H K ρ r hr)
  let e2 := LinearEquiv.piCongrRight fun i =>
    LinearEquiv.ofBijective _ (restrict_bijective H K ρ (r i))
  let e3 := (DirectSum.linearEquivFunOnFintype ℂ ι
    fun i => coindV (meet H K (r i)).subtype (conjRep H K ρ (r i))).symm
  refine ⟨.mk (e1.trans (e2.trans e3)) fun k => ?_⟩
  apply LinearMap.ext
  intro f
  apply e3.symm.injective
  funext i
  ext y
  change (if Dbl H K (r i) (r i * y.1) then f.1 (r i * y.1 * k.1) else 0) =
    ((DirectSum.lmap (fun i => coind (meet H K (r i)).subtype (conjRep H K ρ (r i)) k)
      (e3 (e2 (e1 f)))) i).1 y
  rw [DirectSum.lmap_apply]
  have : (e3 (e2 (e1 f))) i = e2 (e1 f) i := rfl
  rw [this]
  change _ = if Dbl H K (r i) (r i * (y * k).1) then f.1 (r i * (y * k).1) else 0
  rw [ite_eq_left ⟨1, y, by simp⟩, ite_eq_left ⟨1, y * k, by simp⟩]
  simp [mul_assoc]

end Mackey

section Formula
variable {k G H L : Type*} [Field k] [CharZero k] [Group G] [Finite G] [Group H] [Finite H]
  [Group L] [Finite L]

omit [CharZero k] in
/-- Step 2, products: in each term of the formula `χ (g x g⁻¹) = χ x`. -/
lemma mul_ind (i : H →* G) (φ : H → k) (f : G → k) (hf : ∀ g x, f (g * x * g⁻¹) = f x) :
    f * ind i φ = ind i (fun h => f (i h) * φ h) := by
  ext x
  rw [Pi.mul_apply, ind, ind, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs with e
  · rw [e, hf]
  · rw [mul_zero]

/-- Step 2, stages: insert one formula into the other and count each element `|L|` times. -/
lemma ind_stages (i : H →* L) (j : L →* G) (φ : H → k) : ind j (ind i φ) = ind (j.comp i) φ := by
  ext x
  have hl : (Nat.card L : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have inner (g : G) : (∑ l : L, if j l = g * x * g⁻¹ then ind i φ l else 0) =
      (Nat.card H : k)⁻¹ * ∑ m : L, ∑ h : H,
        if j (i h) = (j m * g) * x * (j m * g)⁻¹ then φ h else 0 := by
    have : ∀ l : L, (if j l = g * x * g⁻¹ then ind i φ l else 0) = (Nat.card H : k)⁻¹ *
        ∑ m : L, ∑ h : H, if l = m⁻¹ * i h * m ∧ j l = g * x * g⁻¹ then φ h else 0 := by
      intro l
      split_ifs with e
      · unfold ind
        congr 1
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun h _ => ?_
        have : i h = m * l * m⁻¹ ↔ l = m⁻¹ * i h * m := by
          constructor
          · intro q; rw [q]; group
          · intro q; rw [q]; group
        simp only [this, e, and_true]
      · simp [e]
    simp_rw [this]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (m⁻¹ * i h * m)]
    · have : j (m⁻¹ * i h * m) = g * x * g⁻¹ ↔ j (i h) = (j m * g) * x * (j m * g)⁻¹ := by
        rw [map_mul, map_mul, map_inv]
        constructor
        · intro q
          rw [show j (i h) = j m * ((j m)⁻¹ * j (i h) * j m) * (j m)⁻¹ by group, q]; group
        · intro q; rw [q]; group
      exact if_congr (by rw [eq_self_iff_true, true_and]; exact this) rfl rfl
    · intro b _ hb; simp [hb]
    · simp
  rw [ind]
  simp_rw [inner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have shift (m : L) : (∑ g : G, ∑ h : H, if j (i h) = (j m * g) * x * (j m * g)⁻¹ then φ h else 0) =
      ∑ g : G, ∑ h : H, if j (i h) = g * x * g⁻¹ then φ h else 0 :=
    Equiv.sum_comp (Equiv.mulLeft (j m))
      (fun g => ∑ h : H, if j (i h) = g * x * g⁻¹ then φ h else 0)
  simp_rw [shift]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ind]
  simp only [MonoidHom.comp_apply]
  field_simp

omit [CharZero k] in
/-- Renaming the elements of the subgroup. -/
lemma ind_equiv (e : H ≃* L) (i : L →* G) (φ : L → k) :
    ind (i.comp e.toMonoidHom) (fun h => φ (e h)) = ind i φ := by
  ext x
  unfold ind
  rw [Nat.card_congr e.toEquiv]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  exact Equiv.sum_comp e.toEquiv (fun l => if i l = g * x * g⁻¹ then φ l else 0)

end Formula

section Characters
variable {G : Type*} [Group G] [Finite G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- `grp.induction.decomposition.proof`, part (b), products: `χ · Ind ψ = Ind (Res χ · ψ)`. -/
theorem products (H : Subgroup G) (σ : Representation ℂ G V) (ρ : Representation ℂ H W) :
    σ.character * (coind H.subtype ρ).character =
      (coind H.subtype (tprod (σ.comp H.subtype) ρ)).character := by
  rw [coind_character, coind_character, mul_ind _ _ _ fun g x => σ.char_conj x g, char_tensor]
  rfl

/-- The space of the induced representation, as an additive group of its own. -/
def IndSpace {A : Type*} [Group A] (H : Subgroup A) (ρ : Representation ℂ H W) :=
  ↥(coindV H.subtype ρ)

section
variable {A : Type*} [Group A] (H : Subgroup A) (ρ : Representation ℂ H W)
instance : AddCommGroup (IndSpace H ρ) := inferInstanceAs (AddCommGroup (coindV H.subtype ρ))
instance : Module ℂ (IndSpace H ρ) := inferInstanceAs (Module ℂ (coindV H.subtype ρ))
instance [Finite A] : FiniteDimensional ℂ (IndSpace H ρ) :=
  inferInstanceAs (FiniteDimensional ℂ (coindV H.subtype ρ))

/-- The induced representation on `IndSpace`. -/
def indRep : Representation ℂ A (IndSpace H ρ) := coind H.subtype ρ

lemma indRep_character [Finite A] : (indRep H ρ).character = ind H.subtype ρ.character :=
  coind_character _ _
end

/-- `grp.induction.decomposition.proof`, part (b), stages, for `H ≤ L ≤ G`. The representation of
`H` is read as one of the subgroup `H.subgroupOf L` of `L`. -/
theorem stages (H L : Subgroup G) (h : H ≤ L) (ρ : Representation ℂ H W) :
    (coind L.subtype (indRep (H.subgroupOf L)
      (ρ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom))).character =
      (coind H.subtype ρ).character := by
  rw [coind_character, coind_character, indRep_character, ind_stages,
    ← ind_equiv (Subgroup.subgroupOfEquivOfLe h) H.subtype]
  rfl

omit [Finite G] in
lemma char_directSum {ι : Type*} [Finite ι] [DecidableEq ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] [∀ i, FiniteDimensional ℂ (U i)] (τ : ∀ i, Representation ℂ G (U i)) :
    (Representation.directSum τ).character = ∑ i, (τ i).character := by
  ext x
  rw [Finset.sum_apply, character, splitTrace (fun i => DirectSum.component ℂ ι U i)
    (fun i => DirectSum.lof ℂ ι U i) (fun v => ?_)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold character
    congr 1
    ext v
    simp
  · exact DirectSum.sum_univ_of v

/-- `K_g` as a subgroup of `G`. -/
def meetG (H K : Subgroup G) (g : G) : Subgroup G := K ⊓ H.comap (MulAut.conj g).toMonoidHom

/-- `grp.induction.decomposition.proof`, part (c). -/
theorem trivialProduct (H K : Subgroup G) {ι : Type*} [Finite ι] (r : ι → G)
    (hr : ∀ x, ∃! i, Dbl H K (r i) x) :
    (coind H.subtype (Representation.trivial ℂ H ℂ)).character *
      (coind K.subtype (Representation.trivial ℂ K ℂ)).character =
    ∑ i, (coind (meetG H K (r i)).subtype (Representation.trivial ℂ (meetG H K (r i)) ℂ)).character := by
  have one (M : Type _) [Group M] : (Representation.trivial ℂ M ℂ).character = 1 := by
    ext; simp [character, Representation.trivial]
  -- by part (b) the product is induced from `K`
  have step1 : (coind H.subtype (Representation.trivial ℂ H ℂ)).character *
      (coind K.subtype (Representation.trivial ℂ K ℂ)).character =
      ind K.subtype (fun y => (coind H.subtype (Representation.trivial ℂ H ℂ)).character y.1) := by
    rw [coind_character K.subtype, mul_ind _ _ _ fun g x => char_conj _ x g, one]
    simp
  -- by part (a) the restriction to `K` is a sum
  obtain ⟨e⟩ := mackey H K (Representation.trivial ℂ H ℂ) r hr
  have step2 : (fun y : K => (coind H.subtype (Representation.trivial ℂ H ℂ)).character y.1) =
      ∑ i, ind (meet H K (r i)).subtype 1 := by
    have := (char_iso e).trans (char_directSum _)
    refine this.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coind_character]
    exact congrArg _ (one _)
  -- induction in stages
  rw [step1, step2]
  change indHom K.subtype _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coind_character, one]
  change ind K.subtype (ind (meet H K (r i)).subtype 1) = _
  rw [ind_stages]
  let q : meet H K (r i) ≃* meetG H K (r i) :=
    { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ind_equiv q (meetG H K (r i)).subtype 1

end Characters
end Arche.Lessons.Induction.Decomposition
