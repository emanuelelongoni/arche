import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# The butterfly configuration

Certificates for four proofs of the homomorphisms cluster: two of the normality theorem and two of
the lemma that the body meets each wing in the same subgroup.

The subsets `K, L, L₀, R, R₀` are literal products of sets, so that being a subgroup is a claim.
"`N` is normal in `H`" is `N ≤ H` together with normality of `N.subgroupOf H`.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.ButterflyConfiguration

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

/-- `N` is a normal subgroup of the subgroup `H`. -/
def NormalIn (N H : Subgroup G) : Prop := N ≤ H ∧ (N.subgroupOf H).Normal

theorem normalIn_iff (N H : Subgroup G) :
    NormalIn N H ↔ N ≤ H ∧ ∀ x ∈ H, ∀ y ∈ N, x * y * x⁻¹ ∈ N := by
  constructor
  · rintro ⟨le, n⟩
    exact ⟨le, fun x hx y hy => n.conj_mem ⟨y, le hy⟩ hy ⟨x, hx⟩⟩
  · rintro ⟨le, h⟩
    exact ⟨le, ⟨fun y hy x => h x x.2 y hy⟩⟩

/-- A butterfly configuration: `A₀` normal in `A` and `B₀` normal in `B`. -/
structure Butterfly (G : Type*) [Group G] where
  A : Subgroup G
  A₀ : Subgroup G
  B : Subgroup G
  B₀ : Subgroup G
  normalA : NormalIn A₀ A
  normalB : NormalIn B₀ B

namespace Butterfly

/-- The top of the body, `A ∩ B`. -/
def C (c : Butterfly G) : Subgroup G := c.A ⊓ c.B
/-- `A₀ ∩ B`. -/
def U (c : Butterfly G) : Subgroup G := c.A₀ ⊓ c.B
/-- `A ∩ B₀`. -/
def V (c : Butterfly G) : Subgroup G := c.A ⊓ c.B₀
/-- The bottom of the body, `(A₀ ∩ B)(A ∩ B₀)`. -/
def K (c : Butterfly G) : Set G := (c.U : Set G) * (c.V : Set G)
/-- The top of the left wing, `A₀(A ∩ B)`. -/
def L (c : Butterfly G) : Set G := (c.A₀ : Set G) * (c.C : Set G)
/-- The bottom of the left wing, `A₀(A ∩ B₀)`. -/
def L₀ (c : Butterfly G) : Set G := (c.A₀ : Set G) * (c.V : Set G)
/-- The top of the right wing, `B₀(A ∩ B)`. -/
def R (c : Butterfly G) : Set G := (c.B₀ : Set G) * (c.C : Set G)
/-- The bottom of the right wing, `B₀(A₀ ∩ B)`. -/
def R₀ (c : Butterfly G) : Set G := (c.B₀ : Set G) * (c.U : Set G)

theorem V_le (c : Butterfly G) : c.V ≤ c.C := inf_le_inf le_rfl c.normalB.1
theorem U_le (c : Butterfly G) : c.U ≤ c.C := inf_le_inf c.normalA.1 le_rfl

end Butterfly

/-- The claims about one wing: with `N = A₀`, `H = A`, `T` the top of the body, `W` the
intersection in the lower corner, and `K` the bottom of the body. -/
def WingClaim (N H T W : Subgroup G) (K : Set G) : Prop :=
  ∃ L L₀ : Subgroup G, (L : Set G) = (N : Set G) * T ∧ (L₀ : Set G) = (N : Set G) * W ∧
    L ≤ H ∧ L₀ ≤ H ∧ N ≤ L₀ ∧ L₀ ≤ L ∧ K ⊆ L₀ ∧ T ≤ L ∧ NormalIn L₀ L

/-- The statement `grp.homs.butterfly-normality`, parts 1 to 4, and the remaining edges of the
picture. -/
def NormalityClaim (c : Butterfly G) : Prop :=
  (NormalIn c.U c.C ∧ NormalIn c.V c.C) ∧
  (∃ K : Subgroup G, (K : Set G) = c.K ∧ (K : Set G) = (c.V : Set G) * (c.U : Set G) ∧
    NormalIn K c.C ∧ c.U ≤ K ∧ c.V ≤ K) ∧
  WingClaim c.A₀ c.A c.C c.V c.K ∧
  WingClaim c.B₀ c.B c.C c.U c.K

section ByHand

/-- The cited theorem on normalising products: if `X` normalises `N`, then `NX` is a subgroup. -/
def productSubgroup (N X : Subgroup G) (h : ∀ x ∈ X, ∀ a ∈ N, x * a * x⁻¹ ∈ N) : Subgroup G where
  carrier := (N : Set G) * (X : Set G)
  one_mem' := ⟨1, N.one_mem, 1, X.one_mem, one_mul 1⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, x, hx, rfl⟩ ⟨b, hb, y, hy, rfl⟩
    exact ⟨a * (x * b * x⁻¹), N.mul_mem ha (h x hx b hb), x * y, X.mul_mem hx hy, by
      simp only [mul_assoc, inv_mul_cancel_left]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, x, hx, rfl⟩
    refine ⟨x⁻¹ * a⁻¹ * x⁻¹⁻¹, h _ (X.inv_mem hx) _ (N.inv_mem ha), x⁻¹, X.inv_mem hx, ?_⟩
    simp only [inv_inv, mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one]

/-- An element that conjugates `N` into itself, and whose inverse does too, normalises `N`. -/
theorem mem_normaliser_of_conj {N : Subgroup G} {x : G} (h : ∀ y ∈ N, x * y * x⁻¹ ∈ N)
    (h' : ∀ y ∈ N, x⁻¹ * y * x⁻¹⁻¹ ∈ N) (y : G) : y ∈ N ↔ x * y * x⁻¹ ∈ N := by
  refine ⟨h y, fun hy => ?_⟩
  have := h' _ hy
  simpa only [mul_assoc, inv_inv, inv_mul_cancel, mul_one, inv_mul_cancel_left] using this

/-- Part 3 by hand. Only the fact that `T` normalises `N` and `W` is used. -/
theorem wing_by_hand (N H T W : Subgroup G) (K : Set G) (hN : N ≤ H) (hT : T ≤ H) (hW : W ≤ T)
    (nN : ∀ x ∈ T, ∀ a ∈ N, x * a * x⁻¹ ∈ N) (nW : ∀ x ∈ T, ∀ y ∈ W, x * y * x⁻¹ ∈ W)
    (hK : K ⊆ (N : Set G) * W) : WingClaim N H T W K := by
  let L := productSubgroup N T nN
  let L₀ := productSubgroup N W (fun x hx => nN x (hW hx))
  have NL₀ : N ≤ L₀ := fun a ha => ⟨a, ha, 1, W.one_mem, mul_one a⟩
  have L₀L : L₀ ≤ L := by
    rintro _ ⟨a, ha, y, hy, rfl⟩
    exact ⟨a, ha, y, hW hy, rfl⟩
  have LH : L ≤ H := by
    rintro _ ⟨a, ha, x, hx, rfl⟩
    exact H.mul_mem (hN ha) (hT hx)
  refine ⟨L, L₀, rfl, rfl, LH, L₀L.trans LH, NL₀, L₀L, hK,
    fun x hx => ⟨1, N.one_mem, x, hx, one_mul x⟩, (normalIn_iff _ _).mpr ⟨L₀L, ?_⟩⟩
  -- the elements that carry `L₀` onto itself form a subgroup `S`
  let S : Subgroup G :=
    { carrier := {g | ∀ y, y ∈ L₀ ↔ g * y * g⁻¹ ∈ L₀}
      one_mem' := fun y => by simp only [one_mul, inv_one, mul_one]
      mul_mem' := fun {g h} hg hh y => by
        rw [hh y, hg (h * y * h⁻¹)]
        simp only [mul_inv_rev, mul_assoc]
      inv_mem' := fun {g} hg y => by
        rw [hg (g⁻¹ * y * g⁻¹⁻¹)]
        simp only [inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] }
  -- it contains `N`, which lies in `L₀`
  have NS : N ≤ S := fun a ha => mem_normaliser_of_conj
    (fun y hy => L₀.mul_mem (L₀.mul_mem (NL₀ ha) hy) (L₀.inv_mem (NL₀ ha)))
    (fun y hy => L₀.mul_mem (L₀.mul_mem (L₀.inv_mem (NL₀ ha)) hy)
      (L₀.inv_mem (L₀.inv_mem (NL₀ ha))))
  -- and it contains `T`, by conjugating the two factors
  have conj : ∀ x ∈ T, ∀ g ∈ L₀, x * g * x⁻¹ ∈ L₀ := by
    rintro x hx _ ⟨a, ha, y, hy, rfl⟩
    refine ⟨x * a * x⁻¹, nN x hx a ha, x * y * x⁻¹, nW x hx y hy, ?_⟩
    simp only [mul_assoc, inv_mul_cancel_left]
  have TS : T ≤ S := fun x hx => mem_normaliser_of_conj (conj x hx) (conj _ (T.inv_mem hx))
  rintro _ ⟨a, ha, x, hx, rfl⟩ y hy
  exact (S.mul_mem (NS ha) (TS hx) y).mp hy

/-- The theorem under the weaker hypothesis named at the end of the statement: `A₀ ≤ A`, `B₀ ≤ B`,
and the elements of `C = A ∩ B` normalise `A₀` and `B₀`. -/
theorem normality_of_normalising (A A₀ B B₀ : Subgroup G) (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : ∀ x ∈ A ⊓ B, ∀ a ∈ A₀, x * a * x⁻¹ ∈ A₀)
    (nB : ∀ x ∈ A ⊓ B, ∀ b ∈ B₀, x * b * x⁻¹ ∈ B₀) :
    let C := A ⊓ B
    let U := A₀ ⊓ B
    let V := A ⊓ B₀
    let K := (U : Set G) * (V : Set G)
    (NormalIn U C ∧ NormalIn V C) ∧
    (∃ K' : Subgroup G, (K' : Set G) = K ∧ (K' : Set G) = (V : Set G) * (U : Set G) ∧
      NormalIn K' C ∧ U ≤ K' ∧ V ≤ K') ∧
    WingClaim A₀ A C V K ∧ WingClaim B₀ B C U K := by
  intro C U V K
  -- part 1
  have UC : U ≤ C := fun x hx => ⟨hA hx.1, hx.2⟩
  have VC : V ≤ C := fun x hx => ⟨hx.1, hB hx.2⟩
  have nU : ∀ x ∈ C, ∀ y ∈ U, x * y * x⁻¹ ∈ U := fun x hx y hy =>
    ⟨nA x hx y hy.1, B.mul_mem (B.mul_mem hx.2 hy.2) (B.inv_mem hx.2)⟩
  have nV : ∀ x ∈ C, ∀ y ∈ V, x * y * x⁻¹ ∈ V := fun x hx y hy =>
    ⟨A.mul_mem (A.mul_mem hx.1 hy.1) (A.inv_mem hx.1), nB x hx y hy.2⟩
  -- part 2: the product of two normal subgroups of `C`, in either order
  have swap : (U : Set G) * (V : Set G) = (V : Set G) * (U : Set G) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact ⟨u * v * u⁻¹, nV u (UC hu) v hv, u, hu, inv_mul_cancel_right _ _⟩
    · rintro _ ⟨v, hv, u, hu, rfl⟩
      exact ⟨v * u * v⁻¹, nU v (VC hv) u hu, v, hv, inv_mul_cancel_right _ _⟩
  refine ⟨⟨(normalIn_iff _ _).mpr ⟨UC, nU⟩, (normalIn_iff _ _).mpr ⟨VC, nV⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨productSubgroup U V (fun x hx => nU x (VC hx)), rfl, swap,
      (normalIn_iff _ _).mpr ⟨?_, ?_⟩, fun x hx => ⟨x, hx, 1, V.one_mem, mul_one x⟩,
      fun x hx => ⟨1, U.one_mem, x, hx, one_mul x⟩⟩
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact C.mul_mem (UC hu) (VC hv)
    · rintro x hx _ ⟨u, hu, v, hv, rfl⟩
      refine ⟨x * u * x⁻¹, nU x hx u hu, x * v * x⁻¹, nV x hx v hv, ?_⟩
      simp only [mul_assoc, inv_mul_cancel_left]
  -- part 3, and part 4 as its mirror image
  · exact wing_by_hand A₀ A C V K hA inf_le_left VC nA nV
      (Set.mul_subset_mul_right fun x hx => hx.1)
  · exact wing_by_hand B₀ B C U K hB inf_le_right UC nB nU
      (swap.subset.trans (Set.mul_subset_mul_right fun x hx => hx.2))

/-- `grp.homs.butterfly-normality.proof-conjugate-by-hand`.
Elements of `C` normalise `A₀` and `B₀`; the claims follow by conjugating factors, and for
`L₀ ⊴ L` the elements that carry `L₀` onto itself form a subgroup containing `A₀` and `C`. -/
theorem normality_by_conjugation (c : Butterfly G) : NormalityClaim c :=
  normality_of_normalising c.A c.A₀ c.B c.B₀ c.normalA.1 c.normalB.1
    (fun x hx => ((normalIn_iff _ _).mp c.normalA).2 x hx.1)
    (fun x hx => ((normalIn_iff _ _).mp c.normalB).2 x hx.2)

end ByHand

section ByProjection

/-- The projection `H → H/N` restricted to a subgroup `T` of `H`. -/
def restrictedProjection (N H T : Subgroup G) (hT : T ≤ H) [(N.subgroupOf H).Normal] :
    T →* H ⧸ N.subgroupOf H :=
  (QuotientGroup.mk' (N.subgroupOf H)).comp (inclusion hT)

theorem restrictedProjection_eq_iff (N H T : Subgroup G) (hT : T ≤ H) [(N.subgroupOf H).Normal]
    (x : T) (g : H) :
    restrictedProjection N H T hT x = QuotientGroup.mk' (N.subgroupOf H) g ↔
      (g : G) * (x : G)⁻¹ ∈ N := by
  have e : restrictedProjection N H T hT x = QuotientGroup.mk' (N.subgroupOf H) (inclusion hT x) :=
    rfl
  rw [e, eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker,
    QuotientGroup.ker_mk', mem_subgroupOf]
  rfl

/-- The kernel of the restricted projection is `N ∩ T`. -/
theorem ker_restrictedProjection (N H T : Subgroup G) (hT : T ≤ H) [(N.subgroupOf H).Normal] :
    (restrictedProjection N H T hT).ker = N.subgroupOf T := by
  ext x
  rw [MonoidHom.mem_ker, ← map_one (QuotientGroup.mk' (N.subgroupOf H)),
    restrictedProjection_eq_iff, mem_subgroupOf, coe_one, one_mul, inv_mem_iff]

/-- Part 1: `N ∩ T` is the kernel of the restricted projection. -/
theorem overlap_normal (N H T : Subgroup G) (hT : T ≤ H) [(N.subgroupOf H).Normal] :
    (N.subgroupOf T).Normal := by
  rw [← ker_restrictedProjection N H T hT]
  infer_instance

/-- Part 3 by preimages under `π : H → H/N`. -/
theorem wing_by_preimages (N H T W : Subgroup G) (K : Set G) (hN : NormalIn N H) (hT : T ≤ H)
    (hW : NormalIn W T) (hK : K ⊆ (N : Set G) * W) : WingClaim N H T W K := by
  obtain ⟨NH, normN⟩ := hN
  obtain ⟨WT, normW⟩ := hW
  let π := QuotientGroup.mk' (N.subgroupOf H)
  let σ := restrictedProjection N H T hT
  -- `P = σ(T)`, and `P₀ = σ(W)` is normal in `P`
  let P₀ : Subgroup σ.range := (W.subgroupOf T).map σ.rangeRestrict
  have normP₀ : P₀.Normal := normW.map σ.rangeRestrict σ.rangeRestrict_surjective
  let L' : Subgroup H := σ.range.comap π
  let L₀' : Subgroup H := ((W.subgroupOf T).map σ).comap π
  -- the formula `π⁻¹(π(X)) = N X`, for `X = T` and `X = W`
  have coeL : ((L'.map H.subtype : Subgroup G) : Set G) = (N : Set G) * T := by
    ext g
    constructor
    · rintro ⟨h, ⟨x, hx⟩, rfl⟩
      exact ⟨h * (x : G)⁻¹, (restrictedProjection_eq_iff N H T hT x h).mp hx, x, x.2,
        inv_mul_cancel_right _ _⟩
    · rintro ⟨a, ha, x, hx, rfl⟩
      refine ⟨⟨a * x, H.mul_mem (NH ha) (hT hx)⟩, ⟨⟨x, hx⟩, ?_⟩, rfl⟩
      refine (restrictedProjection_eq_iff N H T hT _ _).mpr ?_
      change a * x * x⁻¹ ∈ N
      rwa [mul_inv_cancel_right]
  have coeL₀ : ((L₀'.map H.subtype : Subgroup G) : Set G) = (N : Set G) * W := by
    ext g
    constructor
    · rintro ⟨h, ⟨x, xW, hx⟩, rfl⟩
      exact ⟨h * (x : G)⁻¹, (restrictedProjection_eq_iff N H T hT x h).mp hx, x, xW,
        inv_mul_cancel_right _ _⟩
    · rintro ⟨a, ha, x, hx, rfl⟩
      refine ⟨⟨a * x, H.mul_mem (NH ha) (hT (WT hx))⟩, ⟨⟨x, WT hx⟩, hx, ?_⟩, rfl⟩
      refine (restrictedProjection_eq_iff N H T hT _ _).mpr ?_
      change a * x * x⁻¹ ∈ N
      rwa [mul_inv_cancel_right]
  have L₀L' : L₀' ≤ L' := by
    rintro h ⟨x, -, hx⟩
    exact ⟨x, hx⟩
  -- `ρ : L → P`, and `L₀` is the preimage of `P₀`
  let ρ : L' →* σ.range := (π.comp L'.subtype).codRestrict σ.range (fun l => l.2)
  have pre : P₀.comap ρ = L₀'.subgroupOf L' := by
    ext l
    constructor
    · rintro ⟨x, xW, hx⟩
      exact ⟨x, xW, congrArg Subtype.val hx⟩
    · rintro ⟨x, xW, hx⟩
      exact ⟨x, xW, Subtype.ext hx⟩
  have normal' : (L₀'.subgroupOf L').Normal := pre ▸ normP₀.comap ρ
  refine ⟨L'.map H.subtype, L₀'.map H.subtype, coeL, coeL₀, map_subtype_le _, map_subtype_le _,
    ?_, map_mono L₀L', ?_, ?_, (normalIn_iff _ _).mpr ⟨map_mono L₀L', ?_⟩⟩
  · intro a ha
    rw [← SetLike.mem_coe, coeL₀]
    exact ⟨a, ha, 1, W.one_mem, mul_one a⟩
  · rw [coeL₀]; exact hK
  · intro x hx
    rw [← SetLike.mem_coe, coeL]
    exact ⟨1, N.one_mem, x, hx, one_mul x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y * x⁻¹, normal'.conj_mem ⟨y, L₀L' hy⟩ hy ⟨x, hx⟩, rfl⟩

/-- Part 2: `K` is the preimage under `σ : C → P` of the normal subgroup `P₀ = σ(A ∩ B₀)`. -/
theorem body_by_preimage (N H T W U : Subgroup G) (hN : NormalIn N H) (hT : T ≤ H)
    (hW : NormalIn W T) (hU : U ≤ T) (hNU : N.subgroupOf T = U.subgroupOf T) :
    ∃ K : Subgroup G, (K : Set G) = (U : Set G) * W ∧ (K : Set G) = (W : Set G) * U ∧
      NormalIn K T ∧ U ≤ K ∧ W ≤ K := by
  obtain ⟨NH, normN⟩ := hN
  obtain ⟨WT, normW⟩ := hW
  let σ := restrictedProjection N H T hT
  have kerσ : σ.ker = U.subgroupOf T := (ker_restrictedProjection N H T hT).trans hNU
  let P₀ : Subgroup σ.range := (W.subgroupOf T).map σ.rangeRestrict
  have normP₀ : P₀.Normal := normW.map σ.rangeRestrict σ.rangeRestrict_surjective
  let K' : Subgroup T := P₀.comap σ.rangeRestrict
  have normK' : K'.Normal := normP₀.comap σ.rangeRestrict
  -- the formula for going down and back up, with the kernel on either side
  have down_up : ∀ g : T, g ∈ K' ↔ ∃ w ∈ W.subgroupOf T, σ w = σ g := by
    intro g
    constructor
    · rintro ⟨w, hw, e⟩
      exact ⟨w, hw, congrArg Subtype.val e⟩
    · rintro ⟨w, hw, e⟩
      exact ⟨w, hw, Subtype.ext e⟩
  have coe₁ : ((K'.map T.subtype : Subgroup G) : Set G) = (U : Set G) * W := by
    ext g
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨w, hw, e⟩ := (down_up g).mp hg
      have : g * w⁻¹ ∈ σ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]
      rw [kerσ] at this
      exact ⟨_, this, w, hw, inv_mul_cancel_right (g : G) w⟩
    · rintro ⟨u, hu, w, hw, rfl⟩
      refine ⟨⟨u, hU hu⟩ * ⟨w, WT hw⟩, (down_up _).mpr ⟨⟨w, WT hw⟩, hw, ?_⟩, rfl⟩
      have : (⟨u, hU hu⟩ : T) ∈ σ.ker := by rw [kerσ]; exact hu
      rw [map_mul, MonoidHom.mem_ker.mp this, one_mul]
  have coe₂ : ((K'.map T.subtype : Subgroup G) : Set G) = (W : Set G) * U := by
    ext g
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨w, hw, e⟩ := (down_up g).mp hg
      have : w⁻¹ * g ∈ σ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
      rw [kerσ] at this
      exact ⟨w, hw, _, this, mul_inv_cancel_left (w : G) g⟩
    · rintro ⟨w, hw, u, hu, rfl⟩
      refine ⟨⟨w, WT hw⟩ * ⟨u, hU hu⟩, (down_up _).mpr ⟨⟨w, WT hw⟩, hw, ?_⟩, rfl⟩
      have : (⟨u, hU hu⟩ : T) ∈ σ.ker := by rw [kerσ]; exact hu
      rw [map_mul, MonoidHom.mem_ker.mp this, mul_one]
  refine ⟨K'.map T.subtype, coe₁, coe₂, (normalIn_iff _ _).mpr ⟨map_subtype_le _, ?_⟩, ?_, ?_⟩
  · rintro x hx _ ⟨y, hy, rfl⟩
    exact ⟨⟨x, hx⟩ * y * ⟨x, hx⟩⁻¹, normK'.conj_mem y hy ⟨x, hx⟩, rfl⟩
  · intro u hu
    rw [← SetLike.mem_coe, coe₁]
    exact ⟨u, hu, 1, W.one_mem, mul_one u⟩
  · intro w hw
    rw [← SetLike.mem_coe, coe₁]
    exact ⟨1, U.one_mem, w, hw, one_mul w⟩

/-- `grp.homs.butterfly-normality.proof-kernels-and-preimages`.
The two intersections are kernels of projections restricted to `C`; `K` is the preimage of the
normal subgroup `σ(A ∩ B₀)` of `σ(C)`; `L` and `L₀` are preimages under `A → A/A₀`; the right wing
is the same argument in `B/B₀`. -/
theorem normality_by_preimages (c : Butterfly G) : NormalityClaim c := by
  have hCA : c.C ≤ c.A := inf_le_left
  have hCB : c.C ≤ c.B := inf_le_right
  have eU : c.A₀.subgroupOf c.C = c.U.subgroupOf c.C := by
    ext x
    exact ⟨fun h => ⟨h, x.2.2⟩, fun h => h.1⟩
  have eV : c.B₀.subgroupOf c.C = c.V.subgroupOf c.C := by
    ext x
    exact ⟨fun h => ⟨x.2.1, h⟩, fun h => h.2⟩
  have nU : NormalIn c.U c.C := by
    refine ⟨c.U_le, ?_⟩
    have := c.normalA.2
    exact eU ▸ overlap_normal c.A₀ c.A c.C hCA
  have nV : NormalIn c.V c.C := by
    refine ⟨c.V_le, ?_⟩
    have := c.normalB.2
    exact eV ▸ overlap_normal c.B₀ c.B c.C hCB
  have body := body_by_preimage c.A₀ c.A c.C c.V c.U c.normalA hCA nV c.U_le eU
  refine ⟨⟨nU, nV⟩, body, ?_, ?_⟩
  · exact wing_by_preimages _ _ _ _ _ c.normalA hCA nV
      (Set.mul_subset_mul_right fun x hx => hx.1)
  · refine wing_by_preimages _ _ _ _ _ c.normalB hCB nU ?_
    obtain ⟨K, e₁, e₂, -⟩ := body
    change (c.U : Set G) * (c.V : Set G) ⊆ _
    rw [← e₁, e₂]
    exact Set.mul_subset_mul_right fun x hx => hx.2

end ByProjection

/-- The statement `grp.homs.butterfly-body-meets-wings`. A coset of `L₀` in `L` is `gL₀` or `L₀g`
with `g ∈ L`; both forms are covered. -/
def BodyMeetsWingsClaim (c : Butterfly G) : Prop :=
  (c.L = (c.C : Set G) * c.L₀ ∧ c.L = c.L₀ * (c.C : Set G)) ∧
  (c.R = (c.C : Set G) * c.R₀ ∧ c.R = c.R₀ * (c.C : Set G)) ∧
  (∀ g ∈ c.L, (∃ x ∈ c.C, x ∈ g • c.L₀) ∧ ∃ x ∈ c.C, x ∈ MulOpposite.op g • c.L₀) ∧
  (∀ g ∈ c.R, (∃ x ∈ c.C, x ∈ g • c.R₀) ∧ ∃ x ∈ c.C, x ∈ MulOpposite.op g • c.R₀) ∧
  (c.C : Set G) ∩ c.L₀ = c.K ∧ (c.C : Set G) ∩ c.R₀ = c.K

/-- The "so" of part 1: from `L = CL₀ = L₀C`, every coset of `L₀` in `L` meets `C`. -/
theorem cosets_meet {T L₀ : Subgroup G} {L : Set G} (h : L = (T : Set G) * L₀)
    (h' : L = (L₀ : Set G) * T) (g : G) (hg : g ∈ L) :
    (∃ x ∈ T, x ∈ g • (L₀ : Set G)) ∧ ∃ x ∈ T, x ∈ MulOpposite.op g • (L₀ : Set G) := by
  constructor
  · rw [h] at hg
    obtain ⟨x, hx, n, hn, rfl⟩ := hg
    exact ⟨x, hx, n⁻¹, L₀.inv_mem hn, mul_inv_cancel_right x n⟩
  · rw [h'] at hg
    obtain ⟨n, hn, x, hx, rfl⟩ := hg
    exact ⟨x, hx, n⁻¹, L₀.inv_mem hn, inv_mul_cancel_left n x⟩

section Chase

/-- Part 1 for one wing, by moving `a` past `x`. -/
theorem wing_products_by_moving {N H T W : Subgroup G} {K : Set G} (hN : NormalIn N H)
    (hT : T ≤ H) (w : WingClaim N H T W K) :
    (N : Set G) * T = (T : Set G) * ((N : Set G) * W) ∧
      (N : Set G) * T = (N : Set G) * W * T := by
  obtain ⟨L, L₀, eL, eL₀, -, -, NL₀, L₀L, -, TL, -⟩ := w
  rw [← eL, ← eL₀]
  have first : (L : Set G) = (T : Set G) * L₀ := by
    apply Set.Subset.antisymm
    · rw [eL]
      rintro _ ⟨a, ha, x, hx, rfl⟩
      refine ⟨x, hx, x⁻¹ * a * x, NL₀ ?_, ?_⟩
      · simpa only [inv_inv] using
          ((normalIn_iff _ _).mp hN).2 x⁻¹ (H.inv_mem (hT hx)) a ha
      · simp only [mul_assoc, mul_inv_cancel_left]
    · rintro _ ⟨x, hx, n, hn, rfl⟩
      exact L.mul_mem (TL hx) (L₀L hn)
  refine ⟨first, ?_⟩
  calc (L : Set G) = (L : Set G)⁻¹ := inv_coe_set.symm
    _ = ((T : Set G) * L₀)⁻¹ := by rw [← first]
    _ = (L₀ : Set G) * T := by rw [mul_inv_rev, inv_coe_set, inv_coe_set]

/-- `grp.homs.butterfly-body-meets-wings.proof-chase-elements`.
Part 1 moves `a` past `x` and then takes inverses; part 2 writes `x = ay` and finds `a = xy⁻¹`
in `B`, and in the mirror case `b = xy⁻¹` in `A`. -/
theorem body_meets_wings_by_chasing (c : Butterfly G) : BodyMeetsWingsClaim c := by
  obtain ⟨-, ⟨K, eK, eK', nK, -, -⟩, wL, wR⟩ := normality_by_conjugation c
  have pL := wing_products_by_moving c.normalA inf_le_left wL
  have pR := wing_products_by_moving c.normalB inf_le_right wR
  obtain ⟨-, L₀, -, eL₀, -, -, -, -, KL₀, -⟩ := wL
  obtain ⟨-, R₀, -, eR₀, -, -, -, -, KR₀, -⟩ := wR
  rw [eL₀] at KL₀
  rw [eR₀] at KR₀
  refine ⟨pL, pR, ?_, ?_, ?_, ?_⟩
  · have := cosets_meet (L₀ := L₀) (T := c.C) (L := c.L) (eL₀ ▸ pL.1) (eL₀ ▸ pL.2)
    rwa [eL₀] at this
  · have := cosets_meet (L₀ := R₀) (T := c.C) (L := c.R) (eR₀ ▸ pR.1) (eR₀ ▸ pR.2)
    rwa [eR₀] at this
  · apply Set.Subset.antisymm
    · rintro x ⟨hx, a, ha, y, hy, e⟩
      have ea : a = x * y⁻¹ := eq_mul_inv_of_mul_eq e
      have aB : a ∈ c.B := ea ▸ c.B.mul_mem hx.2 (c.B.inv_mem (c.normalB.1 hy.2))
      exact ⟨a, ⟨ha, aB⟩, y, hy, e⟩
    · exact fun x hx => ⟨nK.1 (eK.symm ▸ hx : x ∈ (K : Set G)), KL₀ hx⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨hx, b, hb, y, hy, e⟩
      have eb : b = x * y⁻¹ := eq_mul_inv_of_mul_eq e
      have bA : b ∈ c.A := eb ▸ c.A.mul_mem hx.1 (c.A.inv_mem (c.normalA.1 hy.1))
      rw [← eK, eK']
      exact ⟨b, ⟨bA, hb⟩, y, hy, e⟩
    · exact fun x hx => ⟨nK.1 (eK.symm ▸ hx : x ∈ (K : Set G)), KR₀ hx⟩

end Chase

section Dedekind

/-- The cited fact: a normal subgroup `M` of `L` permutes with every subgroup `X` of `L`. -/
theorem permutes {M X L : Subgroup G} (h : NormalIn M L) (hX : X ≤ L) :
    (X : Set G) * M = (M : Set G) * X := by
  have conj := ((normalIn_iff _ _).mp h).2
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, m, hm, rfl⟩
    exact ⟨x * m * x⁻¹, conj x (hX hx) m hm, x, hx, inv_mul_cancel_right _ _⟩
  · rintro _ ⟨m, hm, x, hx, rfl⟩
    refine ⟨x, hx, x⁻¹ * m * x⁻¹⁻¹, conj _ (L.inv_mem (hX hx)) m hm, ?_⟩
    simp only [inv_inv, mul_assoc, mul_inv_cancel_left]

/-- Part 1 for one wing: `C` absorbs `W`, so `L₀C = NWC = NC = L`; and `L₀` permutes with `C`. -/
theorem wing_products_by_absorbing {N H T W : Subgroup G} {K : Set G} (hW : W ≤ T)
    (w : WingClaim N H T W K) :
    (N : Set G) * T = (T : Set G) * ((N : Set G) * W) ∧
      (N : Set G) * T = (N : Set G) * W * T := by
  obtain ⟨L, L₀, eL, eL₀, -, -, -, -, -, TL, normal⟩ := w
  have absorb : (W : Set G) * T = T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, hy, x, hx, rfl⟩
      exact T.mul_mem (hW hy) hx
    · exact fun x hx => ⟨1, W.one_mem, x, hx, one_mul x⟩
  have second : (N : Set G) * T = (N : Set G) * W * T := by rw [mul_assoc, absorb]
  refine ⟨?_, second⟩
  rw [← eL₀, permutes normal TL, eL₀, ← second]

/-- Part 2 for one wing: Dedekind's law `H(M ∩ J) = HM ∩ J` with `H = W`, `M = N`, `J = T`. -/
theorem wing_meets_by_dedekind {N H T W U : Subgroup G} (hN : NormalIn N H) (hT : T ≤ H)
    (hW : W ≤ T) (hU : N ⊓ T = U) :
    (T : Set G) ∩ ((N : Set G) * W) = (W : Set G) * U := by
  have law : (W : Set G) * ((N ⊓ T : Subgroup G) : Set G) = (W : Set G) * N ∩ T :=
    mul_inf_assoc W N T hW
  rw [hU, permutes hN (hW.trans hT)] at law
  rw [law, Set.inter_comm]

/-- `grp.homs.butterfly-body-meets-wings.proof-dedekind`.
Part 1: `C` absorbs `A ∩ B₀`, and the normal subgroup `L₀` of `L` permutes with `C`. Part 2 is
Dedekind's law. The right wing is the mirror case. -/
theorem body_meets_wings_by_dedekind (c : Butterfly G) : BodyMeetsWingsClaim c := by
  obtain ⟨-, ⟨K, eK, eK', -⟩, wL, wR⟩ := normality_by_conjugation c
  have pL := wing_products_by_absorbing c.V_le wL
  have pR := wing_products_by_absorbing c.U_le wR
  obtain ⟨-, L₀, -, eL₀, -⟩ := wL
  obtain ⟨-, R₀, -, eR₀, -⟩ := wR
  have hU : c.A₀ ⊓ c.C = c.U := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, c.normalA.1 h.1, h.2⟩⟩
  have hV : c.B₀ ⊓ c.C = c.V := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, c.normalB.1 h.2⟩⟩
  refine ⟨pL, pR, ?_, ?_, ?_, ?_⟩
  · have := cosets_meet (L₀ := L₀) (T := c.C) (L := c.L) (eL₀ ▸ pL.1) (eL₀ ▸ pL.2)
    rwa [eL₀] at this
  · have := cosets_meet (L₀ := R₀) (T := c.C) (L := c.R) (eR₀ ▸ pR.1) (eR₀ ▸ pR.2)
    rwa [eR₀] at this
  · rw [← eK, eK']
    exact wing_meets_by_dedekind c.normalA inf_le_left c.V_le hU
  · exact wing_meets_by_dedekind c.normalB inf_le_right c.U_le hV

end Dedekind

end Arche.Lessons.GroupProofs.Homomorphisms.ButterflyConfiguration
