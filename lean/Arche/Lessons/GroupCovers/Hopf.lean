import Arche.Lessons.GroupCovers.Presentations
import Mathlib.Algebra.Group.MinimalAxioms

/-!
Hopf's formula, second part. The presentation with one generator for each element of `G` is compared
with the central extension that is built from the chains.
-/

namespace Arche.Lessons.GroupCovers.Hopf

open Subgroup Presentations

universe u
variable {F : Type u} {G : Type*} [Group F] [Group G]

/-! ### Step 2: an extension built from chains -/

section
variable (G)
/-- `A = C₂ / ∂₃C₃`. -/
abbrev A : Type _ := FreeAddCommGroup (G × G) ⧸ (d3 G).range
end

/-- The class of `[g|h]`. -/
def c (g h : G) : A G := QuotientAddGroup.mk (.of (g, h))

lemma c_rel (g h k : G) : c g h + c (g * h) k = c h k + c g (h * k) := by
  have : (QuotientAddGroup.mk (d3 G (.of (g, h, k))) : A G) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩
  rw [d3_of] at this
  have e : c h k - c (g * h) k + c g (h * k) - c g h = 0 := this
  rw [← sub_eq_zero, ← neg_eq_zero, ← e]
  abel

lemma c_one_left (h : G) : c 1 h = c 1 1 := by
  have := c_rel 1 1 h
  rw [one_mul, one_mul] at this
  exact (add_right_cancel this).symm

lemma c_one_right (g : G) : c g 1 = c 1 1 := by
  have := c_rel g 1 1
  rw [mul_one, mul_one] at this
  exact add_right_cancel this

variable (G) in
/-- The set `A × G` with the product `(a,g)(b,h) = (a + b + c(g,h), gh)`. -/
@[ext] structure Ext where
  a : A G
  g : G

namespace Ext
instance : Mul (Ext G) := ⟨fun x y => ⟨x.a + y.a + c x.g y.g, x.g * y.g⟩⟩
instance : One (Ext G) := ⟨⟨-c 1 1, 1⟩⟩
instance : Inv (Ext G) := ⟨fun x => ⟨-x.a - c x.g⁻¹ x.g - c 1 1, x.g⁻¹⟩⟩

lemma mul_def (x y : Ext G) : x * y = ⟨x.a + y.a + c x.g y.g, x.g * y.g⟩ := rfl
lemma one_def : (1 : Ext G) = ⟨-c 1 1, 1⟩ := rfl
lemma inv_def (x : Ext G) : x⁻¹ = ⟨-x.a - c x.g⁻¹ x.g - c 1 1, x.g⁻¹⟩ := rfl

/-- Step 2. The product makes `A × G` a group. -/
instance : Group (Ext G) := Group.ofLeftAxioms
  (fun x y z => by
    simp only [mul_def, mul_assoc, Ext.mk.injEq, and_true]
    calc x.a + y.a + c x.g y.g + z.a + c (x.g * y.g) z.g
        = x.a + y.a + z.a + (c x.g y.g + c (x.g * y.g) z.g) := by abel
      _ = x.a + y.a + z.a + (c y.g z.g + c x.g (y.g * z.g)) := by rw [c_rel]
      _ = _ := by abel)
  (fun x => by
    simp only [mul_def, one_def, one_mul, c_one_left]
    ext <;> simp)
  (fun x => by
    simp only [mul_def, one_def, inv_def, inv_mul_cancel, Ext.mk.injEq, and_true]
    abel)

/-- The projection `(a,g) ↦ g`. -/
def proj : Ext G →* G := MonoidHom.mk' Ext.g fun _ _ => rfl

/-- The injection `a ↦ (a - c(1,1), 1)`. -/
def ι : Multiplicative (A G) →* Ext G :=
  MonoidHom.mk' (fun a => ⟨a.toAdd - c 1 1, 1⟩) fun a b => by
    simp only [mul_def, toAdd_mul, mul_one, Ext.mk.injEq, and_true]
    abel

lemma ι_injective : Function.Injective (ι (G := G)) := fun a b h => by
  have : a.toAdd - c 1 1 = b.toAdd - c 1 1 := congrArg Ext.a h
  exact Multiplicative.toAdd.injective (sub_left_injective this)

/-- The image of `A` is the kernel of the projection. -/
lemma range_ι : (ι (G := G)).range = proj.ker := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩; rfl
  · intro h
    exact ⟨Multiplicative.ofAdd (x.a + c 1 1), Ext.ext (by simp [ι]) (Eq.symm h)⟩

/-- The image of `A` is central. -/
lemma central : (proj (G := G)).ker ≤ center (Ext G) := by
  intro x hx
  have hx : x.g = 1 := hx
  rw [mem_center_iff]
  intro y
  simp only [mul_def, hx, mul_one, one_mul, c_one_left, c_one_right, Ext.mk.injEq, and_true]
  abel
end Ext

/-! ### Step 3: the two extensions agree -/

variable (G) in
/-- The presentation with a generator for each element of `G`. -/
abbrev pr : FreeGroup G →* G := FreeGroup.lift id

lemma pr_surj : Function.Surjective (pr G) := fun g => ⟨.of g, by simp⟩

/-- The class of `x_g` in `F̄`. -/
abbrev x (g : G) : Bar (pr G) := ((FreeGroup.of g : FreeGroup G) : Bar (pr G))

lemma bar_x (g : G) : bar (pr G) (x g) = g := by rw [bar_mk]; simp

/-- The class of `r(g,h) = x_g x_h x_{gh}⁻¹`. -/
def r (g h : G) : RB (pr G) := ⟨x g * x h * (x (g * h))⁻¹, by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, bar_x, bar_x, bar_x, mul_inv_cancel]⟩

/-- The relation in `F`, read modulo `[F,R]`. -/
lemma r_rel (g h k : G) : r g h * r (g * h) k = r h k * r g (h * k) := by
  apply Subtype.ext
  have cen := mem_center_iff.mp (bar_central _ (r h k).2) (x g)
  show (x g * x h * (x (g * h))⁻¹) * (x (g * h) * x k * (x (g * h * k))⁻¹) =
    (r h k).1 * (x g * x (h * k) * (x (g * (h * k)))⁻¹)
  calc _ = (x g * (r h k).1 * (x g)⁻¹) * (x g * x (h * k) * (x (g * (h * k)))⁻¹) := by
        rw [mul_assoc g h k]; simp only [r]; group
    _ = _ := by rw [cen]; group

/-- The homomorphism `C₂ → R̄` with `[g|h] ↦ r(g,h)`. -/
def θ₀ : FreeAddCommGroup (G × G) →+ Additive (RB (pr G)) :=
  FreeAddCommGroup.lift fun p => Additive.ofMul (r p.1 p.2)

lemma θ₀_of (g h : G) : θ₀ (.of (g, h)) = Additive.ofMul (r g h) :=
  FreeAddCommGroup.lift_apply_of _ _

lemma θ₀_d3 : θ₀.comp (d3 G) = 0 := by
  apply FreeAddCommGroup.lift_ext
  rintro ⟨g, h, k⟩
  rw [AddMonoidHom.comp_apply, d3_of, map_sub, map_add, map_sub]
  simp only [θ₀_of, AddMonoidHom.zero_apply]
  have := congrArg Additive.ofMul (r_rel g h k)
  rw [ofMul_mul, ofMul_mul] at this
  rw [← sub_eq_zero.mpr this.symm]
  abel

/-- `θ : A → R̄`. -/
def θ : A G →+ Additive (RB (pr G)) := QuotientAddGroup.lift _ θ₀ (by
  rintro _ ⟨y, rfl⟩
  exact DFunLike.congr_fun θ₀_d3 y)

/-- `φ : F → E` with `φ(x_g) = (0,g)`, on `F̄`. -/
lemma exists_φ : ∃ φ : Bar (pr G) →* Ext G, ∀ g, φ (x g) = ⟨0, g⟩ := by
  let φ : FreeGroup G →* Ext G := FreeGroup.lift fun g => ⟨0, g⟩
  have ov : Ext.proj.comp φ = pr G := FreeGroup.ext_hom _ _ fun g => by simp [φ, Ext.proj]
  have k : FR (pr G) ≤ φ.ker := kills fun r hr =>
    Ext.central ((DFunLike.congr_fun ov r).trans hr)
  exact ⟨QuotientGroup.lift _ φ k, fun g => FreeGroup.lift_apply_of⟩

/-- `φ̄θ` is the identity of `A`, so `θ` is injective. -/
lemma θ_injective : Function.Injective (θ (G := G)) := by
  obtain ⟨φ, hφ⟩ := exists_φ (G := G)
  have r_to (g h : G) : φ (r g h) = Ext.ι (.ofAdd (c g h)) := by
    show φ (x g * x h * (x (g * h))⁻¹) = _
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul, map_mul, hφ, hφ, hφ]
    simp [Ext.mul_def, Ext.ι, c_one_left]
  have key (z : FreeAddCommGroup (G × G)) :
      φ (θ₀ z).toMul = Ext.ι (.ofAdd (QuotientAddGroup.mk z)) := by
    induction z using FreeAddCommGroup.induction_on with
    | zero => rw [map_zero]; exact (map_one φ).trans (map_one Ext.ι).symm
    | of p => rw [show p = (p.1, p.2) from rfl, θ₀_of]; exact r_to p.1 p.2
    | neg p h =>
      rw [map_neg, toMul_neg, coe_inv, map_inv, h, ← map_inv]
      rfl
    | add y z hy hz =>
      rw [map_add, toMul_add, coe_mul, map_mul, hy, hz, ← map_mul]
      rfl
  intro a b h
  induction a using QuotientAddGroup.induction_on with | H y =>
  induction b using QuotientAddGroup.induction_on with | H z =>
  have h : θ₀ y = θ₀ z := h
  exact Multiplicative.ofAdd.injective (Ext.ι_injective (by rw [← key, ← key, h]))

/-- Modulo the image `T` of `θ` every element of `F̄` is one `x_g`. So `θ` is surjective. -/
lemma θ₀_surjective : Function.Surjective (θ₀ (G := G)) := by
  let T : Subgroup (Bar (pr G)) := (AddSubgroup.toSubgroup' (θ₀ (G := G)).range).map (RB (pr G)).subtype
  have r_mem (g h : G) : x g * x h * (x (g * h))⁻¹ ∈ T := ⟨r g h, ⟨.of (g, h), θ₀_of g h⟩, rfl⟩
  have T_central {t : Bar (pr G)} (h : t ∈ T) (y : Bar (pr G)) : y * t = t * y := by
    obtain ⟨t, -, rfl⟩ := h
    exact mem_center_iff.mp (bar_central _ t.2) y
  have T_ker {t : Bar (pr G)} (h : t ∈ T) : bar (pr G) t = 1 := by
    obtain ⟨t, -, rfl⟩ := h
    exact t.2
  have x_one : x (1 : G) ∈ T := by simpa using r_mem 1 1
  -- the elements `t x_g`
  let P : Subgroup (Bar (pr G)) :=
    { carrier := {y | ∃ t ∈ T, ∃ g, y = t * x g}
      one_mem' := ⟨_, inv_mem x_one, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨t, ht, g, rfl⟩ ⟨u, hu, h, rfl⟩
        refine ⟨t * u * (x g * x h * (x (g * h))⁻¹), mul_mem (mul_mem ht hu) (r_mem g h), g * h, ?_⟩
        calc t * x g * (u * x h) = t * (x g * u) * x h := by group
          _ = _ := by rw [T_central hu]; group
      inv_mem' := by
        rintro _ ⟨t, ht, g, rfl⟩
        have e := r_mem g⁻¹ g
        rw [inv_mul_cancel] at e
        have v : x g⁻¹ * x g ∈ T := by simpa using mul_mem e x_one
        refine ⟨t⁻¹ * (x g⁻¹ * x g)⁻¹, mul_mem (inv_mem ht) (inv_mem v), g⁻¹, ?_⟩
        calc (t * x g)⁻¹ = (x g)⁻¹ * t⁻¹ := mul_inv_rev _ _
          _ = t⁻¹ * (x g)⁻¹ := T_central (inv_mem ht) _
          _ = _ := by group }
  have all (y : Bar (pr G)) : y ∈ P := by
    induction y using QuotientGroup.induction_on with | H w =>
    have : closure (Set.range FreeGroup.of) ≤ P.comap (QuotientGroup.mk' (FR (pr G))) := by
      rw [closure_le]
      rintro _ ⟨g, rfl⟩
      exact ⟨1, one_mem _, g, (one_mul _).symm⟩
    exact this (by rw [FreeGroup.closure_range_of]; exact mem_top w)
  intro y
  obtain ⟨t, ht, g, e⟩ := all y.toMul.1
  have g1 : g = 1 := by
    have h : bar (pr G) y.toMul.1 = 1 := y.toMul.2
    rwa [e, map_mul, T_ker ht, one_mul, bar_x] at h
  have : y.toMul.1 ∈ T := by rw [e, g1]; exact mul_mem ht x_one
  obtain ⟨u, ⟨z, hz⟩, hu⟩ := this
  exact ⟨z, hz.trans (Subtype.ext hu)⟩

/-! ### Step 4: the second homology -/

/-- `x_g ↦ [g]` gives a map `F̄ → C₁` whose kernel is the commutator subgroup. -/
lemma exists_ab : ∃ ab : Bar (pr G) →* Multiplicative (FreeAddCommGroup G),
    (∀ g, ab (x g) = .ofAdd (.of g)) ∧ ab.ker = commutator (Bar (pr G)) := by
  let α : FreeGroup G →* Multiplicative (FreeAddCommGroup G) := FreeGroup.lift fun g => .ofAdd (.of g)
  have k : FR (pr G) ≤ α.ker :=
    (FR_le _).trans (inf_le_right.trans (Group.Abelianization.commutator_le_ker α))
  refine ⟨QuotientGroup.lift _ α k, fun g => FreeGroup.lift_apply_of,
    le_antisymm ?_ (Group.Abelianization.commutator_le_ker _)⟩
  intro y hy
  induction y using QuotientGroup.induction_on with | H w =>
  rw [mk_mem_commutator]
  -- the largest abelian quotient of `F` is free abelian on the generators
  let β : FreeAddCommGroup G →+ Additive (Group.Abelianization (FreeGroup G)) :=
    FreeAddCommGroup.lift fun g => .ofMul (Group.Abelianization.of (.of g))
  have βα : (AddMonoidHom.toMultiplicativeLeft β).comp α = Group.Abelianization.of :=
    FreeGroup.ext_hom _ _ fun g => by simp [α, β]
  have hw : α w = 1 := hy
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, ← βα, MonoidHom.comp_apply, hw, map_one]

/-- `H₂(G)` is Hopf's quotient for the largest presentation. -/
theorem large_presentation : Nonempty (H2 G ≃+ Additive (M (pr G))) := by
  obtain ⟨ab, hx, hk⟩ := exists_ab (G := G)
  -- under `θ` the map induced by `∂₂` is the map to the abelian quotient
  have sq (z : FreeAddCommGroup (G × G)) : ab (θ₀ z).toMul = .ofAdd (d2 G z) := by
    induction z using FreeAddCommGroup.induction_on with
    | zero => rw [map_zero θ₀, map_zero (d2 G)]; exact map_one ab
    | of p =>
      rw [show p = (p.1, p.2) from rfl, θ₀_of, d2_of]
      show ab (x p.1 * x p.2 * (x (p.1 * p.2))⁻¹) = _
      rw [map_mul, map_mul, map_inv, hx, hx, hx, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]
      congr 1; abel
    | neg p h => rw [map_neg, toMul_neg, coe_inv, map_inv, h, map_neg]; rfl
    | add y z hy hz => rw [map_add, toMul_add, coe_mul, map_mul, hy, hz, map_add]; rfl
  have iff (z : FreeAddCommGroup (G × G)) :
      d2 G z = 0 ↔ ((θ₀ z).toMul : Bar (pr G)) ∈ commutator (Bar (pr G)) := by
    rw [← hk, MonoidHom.mem_ker, sq]; rfl
  let Ψ : (d2 G).ker →+ Additive (M (pr G)) :=
    { toFun := fun z => .ofMul ⟨(θ₀ z.1).toMul.1, (θ₀ z.1).toMul.2, (iff z.1).mp z.2⟩
      map_zero' := by apply Subtype.ext; show ((θ₀ (0 : FreeAddCommGroup (G × G))).toMul : Bar (pr G)) = 1; rw [map_zero]; rfl
      map_add' := fun y z => by
        apply Subtype.ext
        show ((θ₀ (y.1 + z.1)).toMul : Bar (pr G)) = _
        rw [map_add]; rfl }
  have surj : Function.Surjective Ψ := fun y => by
    obtain ⟨z, hz⟩ := θ₀_surjective (.ofMul (⟨y.toMul.1, y.toMul.2.1⟩ : RB (pr G)))
    refine ⟨⟨z, (iff z).mpr (by rw [hz]; exact y.toMul.2.2)⟩, Subtype.ext ?_⟩
    show ((θ₀ z).toMul : Bar (pr G)) = _
    rw [hz]; rfl
  have ker : (d3 G).range.addSubgroupOf (d2 G).ker = Ψ.ker := by
    ext z
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, ← QuotientAddGroup.eq_zero_iff]
    constructor
    · intro h
      have : θ₀ z.1 = 0 := (congrArg θ h).trans (map_zero θ)
      apply Subtype.ext
      show ((θ₀ z.1).toMul : Bar (pr G)) = 1
      rw [this]; rfl
    · intro h
      have h : ((θ₀ z.1).toMul : Bar (pr G)) = 1 := congrArg Subtype.val h
      exact θ_injective ((Subtype.ext h : θ₀ z.1 = 0).trans (map_zero θ).symm)
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Ψ surj)⟩

/-- The isomorphism of Hopf's formula. -/
theorem formula [IsFreeGroup F] (π : F →* G) (h : Function.Surjective π) :
    Nonempty (H2 G ≃+ Additive (Hopf π)) := by
  obtain ⟨e₁⟩ := large_presentation (G := G)
  obtain ⟨e₂⟩ := independent (pr G) π pr_surj h
  exact ⟨e₁.trans (MulEquiv.toAdditive (e₂.trans (hopfM π).symm))⟩

/-- grp.covers.hopf.proof. Hopf's formula for every surjection from a free group to `G`, and the
consequences for a free group and for a presentation with finitely many relations. -/
theorem hopf [IsFreeGroup F] (π : F →* G) (h : Function.Surjective π) :
    ((FR π).Normal ∧ FR π ≤ π.ker ⊓ commutator F ∧ Nonempty (H2 G ≃+ Additive (Hopf π))) ∧
    (IsFreeGroup G → Subsingleton (H2 G)) ∧
    (∀ S : Finset F, normalClosure (S : Set F) = π.ker →
      closure ((fun r : F => (r : F ⧸ FR π)) '' S) = π.ker.map (QuotientGroup.mk' (FR π)) ∧
      ∃ m ≤ S.card, ∃ t : Fin m → H2 G, AddSubgroup.closure (Set.range t) = ⊤) := by
  refine ⟨⟨inferInstance, FR_le π, formula π h⟩, ?_, ?_⟩
  · intro _
    obtain ⟨e⟩ := formula (MonoidHom.id G) Function.surjective_id
    have : Subsingleton ↥((MonoidHom.id G).ker ⊓ commutator G) :=
      ⟨fun a b => Subtype.ext ((show a.1 = 1 from a.2.1).trans (show b.1 = 1 from b.2.1).symm)⟩
    have : Subsingleton (Hopf (MonoidHom.id G)) := QuotientGroup.mk_surjective.subsingleton
    exact e.injective.subsingleton
  · intro S hS
    constructor
    · rw [relations_generate π hS]
      ext y
      constructor
      · intro hy
        induction y using QuotientGroup.induction_on with | H x => exact ⟨x, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    · obtain ⟨m, hm, t, ht⟩ := few_generators π hS
      obtain ⟨e₁⟩ := large_presentation (G := G)
      obtain ⟨e₂⟩ := independent (pr G) π pr_surj h
      let e := (e₁.trans (MulEquiv.toAdditive e₂)).symm
      exact ⟨m, hm, fun i => e (t i), generators_map e.toAddMonoidHom e.surjective ht⟩

end Arche.Lessons.GroupCovers.Hopf
