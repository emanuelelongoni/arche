import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Zassenhaus's butterfly lemma, three proofs

The claim is stated once, as `ButterflyClaim`. The six subsets of the configuration are written as
products of subsets of `G`; part of the claim is that they are subgroups and that the three
quotients are groups.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.ButterflyThreeWays

open scoped Pointwise

variable {G : Type*} [Group G]

/-- The butterfly lemma for `A₀ ≤ A` and `B₀ ≤ B`, with `C = A ∩ B`: the sets
`K = (A₀ ∩ B)(A ∩ B₀)`, `L = A₀ C`, `L₀ = A₀ (A ∩ B₀)`, `R = B₀ C`, `R₀ = B₀ (A₀ ∩ B)` are
subgroups, the three quotients are groups, and the three stated rules are isomorphisms. -/
def ButterflyClaim (A A₀ B B₀ : Subgroup G) : Prop :=
  ∃ K L L₀ R R₀ : Subgroup G,
    (K : Set G) = ((A₀ ⊓ B : Subgroup G) : Set G) * ((A ⊓ B₀ : Subgroup G) : Set G) ∧
    (L : Set G) = (A₀ : Set G) * ((A ⊓ B : Subgroup G) : Set G) ∧
    (L₀ : Set G) = (A₀ : Set G) * ((A ⊓ B₀ : Subgroup G) : Set G) ∧
    (R : Set G) = (B₀ : Set G) * ((A ⊓ B : Subgroup G) : Set G) ∧
    (R₀ : Set G) = (B₀ : Set G) * ((A₀ ⊓ B : Subgroup G) : Set G) ∧
    K ≤ A ⊓ B ∧ L₀ ≤ L ∧ R₀ ≤ R ∧
    ∃ (hL : A ⊓ B ≤ L) (hR : A ⊓ B ≤ R)
      (_ : (K.subgroupOf (A ⊓ B)).Normal) (_ : (L₀.subgroupOf L).Normal)
      (_ : (R₀.subgroupOf R).Normal)
      (α : ↥(A ⊓ B) ⧸ K.subgroupOf (A ⊓ B) ≃* L ⧸ L₀.subgroupOf L)
      (β : ↥(A ⊓ B) ⧸ K.subgroupOf (A ⊓ B) ≃* R ⧸ R₀.subgroupOf R)
      (θ : L ⧸ L₀.subgroupOf L ≃* R ⧸ R₀.subgroupOf R),
      (∀ x : ↥(A ⊓ B), α x = (Subgroup.inclusion hL x : L)) ∧
      (∀ a ∈ A₀, ∀ (x : ↥(A ⊓ B)) (h : a * (x : G) ∈ L), α.symm ((⟨a * x, h⟩ : L)) = x) ∧
      (∀ x : ↥(A ⊓ B), β x = (Subgroup.inclusion hR x : R)) ∧
      (∀ x : ↥(A ⊓ B), θ (Subgroup.inclusion hL x : L) = (Subgroup.inclusion hR x : R))

/-! ## One wing -/

/-- What one wing uses: `C` normalises `N`, and `V` is a normal subgroup of `C`. -/
structure Wing (N C V : Subgroup G) : Prop where
  conj : ∀ x ∈ C, ∀ a ∈ N, x * a * x⁻¹ ∈ N
  le : V ≤ C
  norm : ∀ x ∈ C, ∀ v ∈ V, x * v * x⁻¹ ∈ V

/-- One half of the lemma: the body `C / (N ∩ C) V` is isomorphic to the wing `N C / N V`. -/
def WingClaim (N C V : Subgroup G) : Prop :=
  ∃ K L L₀ : Subgroup G,
    (K : Set G) = ((N ⊓ C : Subgroup G) : Set G) * (V : Set G) ∧
    (L : Set G) = (N : Set G) * (C : Set G) ∧
    (L₀ : Set G) = (N : Set G) * (V : Set G) ∧
    K ≤ C ∧ L₀ ≤ L ∧
    ∃ (hL : C ≤ L) (_ : (K.subgroupOf C).Normal) (_ : (L₀.subgroupOf L).Normal)
      (α : C ⧸ K.subgroupOf C ≃* L ⧸ L₀.subgroupOf L),
      (∀ x : C, α x = (Subgroup.inclusion hL x : L)) ∧
      (∀ a ∈ N, ∀ (x : C) (h : a * (x : G) ∈ L), α.symm ((⟨a * x, h⟩ : L)) = x)

theorem left_overlap {A A₀ B : Subgroup G} (hA : A₀ ≤ A) : A₀ ⊓ (A ⊓ B) = A₀ ⊓ B := by
  rw [← inf_assoc, inf_eq_left.mpr hA]

theorem right_overlap {A B B₀ : Subgroup G} (hB : B₀ ≤ B) : B₀ ⊓ (A ⊓ B) = A ⊓ B₀ := by
  rw [inf_left_comm, inf_eq_left.mpr hB]

/-- Normality of `A₀` in `A`, element by element. -/
theorem conj_mem_of_normal {A A₀ : Subgroup G} (hA : A₀ ≤ A) (nA : (A₀.subgroupOf A).Normal)
    {x a : G} (hx : x ∈ A) (ha : a ∈ A₀) : x * a * x⁻¹ ∈ A₀ :=
  nA.conj_mem ⟨a, hA ha⟩ ha ⟨x, hx⟩

/-- The left wing: `N = A₀`, `V = A ∩ B₀`. Part 1 of the normality theorem is the last field. -/
theorem leftWing {A A₀ B B₀ : Subgroup G} (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : (A₀.subgroupOf A).Normal) (nB : (B₀.subgroupOf B).Normal) :
    Wing A₀ (A ⊓ B) (A ⊓ B₀) where
  conj _ hx _ ha := conj_mem_of_normal hA nA hx.1 ha
  le := inf_le_inf_left A hB
  norm _ hx _ hv := ⟨A.mul_mem (A.mul_mem hx.1 hv.1) (A.inv_mem hx.1),
    conj_mem_of_normal hB nB hx.2 hv.2⟩

/-- The right wing, which is the left wing of the mirror configuration. -/
theorem rightWing {A A₀ B B₀ : Subgroup G} (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : (A₀.subgroupOf A).Normal) (nB : (B₀.subgroupOf B).Normal) :
    Wing B₀ (A ⊓ B) (A₀ ⊓ B) := by
  have h := leftWing hB hA nB nA
  rwa [inf_comm B A, inf_comm B A₀] at h

/-- A subgroup whose elements are the products `uv` consists also of the products `vu`. -/
theorem product_comm {K : Subgroup G} {U V : Subgroup G} (h : (K : Set G) = (U : Set G) * V) :
    (K : Set G) = (V : Set G) * U := by
  have h' := congrArg (fun S : Set G => S⁻¹) h
  simpa only [mul_inv_rev, inv_coe_set] using h'

/-- The two wings share the body, so the two halves give the lemma; the map from wing to wing is
the inverse of the first isomorphism followed by the second. -/
theorem claim_of_wings {A A₀ B B₀ : Subgroup G} (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (left : WingClaim A₀ (A ⊓ B) (A ⊓ B₀)) (right : WingClaim B₀ (A ⊓ B) (A₀ ⊓ B)) :
    ButterflyClaim A A₀ B B₀ := by
  obtain ⟨K, L, L₀, hK, sL, sL₀, hKC, hLL, hL, nK, nL, α, hα, hα'⟩ := left
  obtain ⟨K', R, R₀, hK', sR, sR₀, -, hRR, hR, nK', nR, β, hβ, -⟩ := right
  rw [left_overlap hA] at hK
  rw [right_overlap hB] at hK'
  obtain rfl : K' = K := SetLike.coe_injective ((product_comm hK').trans hK.symm)
  refine ⟨K', L, L₀, R, R₀, hK, sL, sL₀, sR, sR₀, hKC, hLL, hRR, hL, hR, nK, nL, nR,
    α, β, α.symm.trans β, hα, hα', hβ, fun x => ?_⟩
  rw [MulEquiv.trans_apply, ← hα x, MulEquiv.symm_apply_apply, hβ x]

/-! ## The six subgroups by hand, for Proofs A and C -/

/-- The product `N H` as a subgroup, when `H` normalises `N`. -/
def mulSub (N H : Subgroup G) (h : ∀ x ∈ H, ∀ a ∈ N, x * a * x⁻¹ ∈ N) : Subgroup G where
  carrier := (N : Set G) * (H : Set G)
  one_mem' := ⟨1, N.one_mem, 1, H.one_mem, one_mul 1⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, x, hx, rfl⟩ ⟨b, hb, y, hy, rfl⟩
    refine ⟨a * (x * b * x⁻¹), N.mul_mem ha (h x hx b hb), x * y, H.mul_mem hx hy, ?_⟩
    simp only [mul_assoc, inv_mul_cancel_left]
  inv_mem' := by
    rintro _ ⟨a, ha, x, hx, rfl⟩
    refine ⟨x⁻¹ * a⁻¹ * x⁻¹⁻¹, h _ (H.inv_mem hx) _ (N.inv_mem ha), x⁻¹, H.inv_mem hx, ?_⟩
    simp only [mul_inv_rev, inv_mul_cancel_right]

namespace Wing

variable {N C V : Subgroup G} (w : Wing N C V)
include w

theorem conj_overlap : ∀ x ∈ C, ∀ a ∈ N ⊓ C, x * a * x⁻¹ ∈ N ⊓ C := fun x hx a ha =>
  ⟨w.conj x hx a ha.1, C.mul_mem (C.mul_mem hx ha.2) (C.inv_mem hx)⟩

/-- `L = N C`. -/
def top : Subgroup G := mulSub N C w.conj
/-- `L₀ = N V`. -/
def bot : Subgroup G := mulSub N V fun x hx => w.conj x (w.le hx)
/-- `K = (N ∩ C) V`. -/
def body : Subgroup G := mulSub (N ⊓ C) V fun x hx => w.conj_overlap x (w.le hx)

theorem le_bot : N ≤ w.bot := fun a ha => ⟨a, ha, 1, V.one_mem, mul_one a⟩
theorem V_le_bot : V ≤ w.bot := fun v hv => ⟨1, N.one_mem, v, hv, one_mul v⟩
theorem C_le_top : C ≤ w.top := fun x hx => ⟨1, N.one_mem, x, hx, one_mul x⟩

theorem bot_le_top : w.bot ≤ w.top := by
  rintro _ ⟨a, ha, v, hv, rfl⟩
  exact ⟨a, ha, v, w.le hv, rfl⟩

theorem body_le : w.body ≤ C := by
  rintro _ ⟨a, ha, v, hv, rfl⟩
  exact C.mul_mem ha.2 (w.le hv)

/-- An element of `C` normalises `N V`. -/
theorem conj_bot {x y : G} (hx : x ∈ C) (hy : y ∈ w.bot) : x * y * x⁻¹ ∈ w.bot := by
  obtain ⟨a, ha, v, hv, rfl⟩ := hy
  refine ⟨x * a * x⁻¹, w.conj x hx a ha, x * v * x⁻¹, w.norm x hx v hv, ?_⟩
  simp only [mul_assoc, inv_mul_cancel_left]

theorem bot_normal : (w.bot.subgroupOf w.top).Normal := by
  refine ⟨?_⟩
  rintro ⟨y, _⟩ hy ⟨_, a, ha, x, hx, rfl⟩
  have ha' := w.le_bot ha
  have h := w.bot.mul_mem (w.bot.mul_mem ha' (w.conj_bot hx hy)) (w.bot.inv_mem ha')
  change a * x * y * (a * x)⁻¹ ∈ w.bot
  have e : a * x * y * (a * x)⁻¹ = a * (x * y * x⁻¹) * a⁻¹ := by group
  rw [e]
  exact h

/-- `C ∩ L₀ = K`. -/
theorem meet : C ⊓ w.bot = w.body := by
  apply le_antisymm
  · rintro _ ⟨hx, a, ha, v, hv, rfl⟩
    have haC : a ∈ C := by simpa using C.mul_mem hx (C.inv_mem (w.le hv))
    exact ⟨a, ⟨ha, haC⟩, v, hv, rfl⟩
  · rintro _ ⟨a, ha, v, hv, rfl⟩
    exact ⟨C.mul_mem ha.2 (w.le hv), a, ha.1, v, hv, rfl⟩

theorem body_normal : (w.body.subgroupOf C).Normal := by
  refine ⟨fun y hy x => ?_⟩
  have hy' : (y : G) ∈ C ⊓ w.bot := by rw [w.meet]; exact hy
  have h : (x * y * x⁻¹ : G) ∈ C ⊓ w.bot :=
    ⟨(x * y * x⁻¹).2, w.conj_bot x.2 hy'.2⟩
  rw [w.meet] at h
  exact h

/-- `L = C L₀`: every coset of `L₀` in `L` has a representative in `C`. -/
theorem representative (y : w.top) :
    ∃ x : C, (x : G)⁻¹ * y ∈ w.bot := by
  obtain ⟨_, a, ha, x, hx, rfl⟩ := y
  refine ⟨⟨x, hx⟩, w.le_bot ?_⟩
  simpa [mul_assoc] using w.conj x⁻¹ (C.inv_mem hx) a ha

/-- For `a` in `N` and `x` in `C`, `a x = x (x⁻¹ a x)` lies in the coset `x L₀`. -/
theorem absorb [(w.bot.subgroupOf w.top).Normal] {a : G} (ha : a ∈ N) (x : C)
    (h : a * (x : G) ∈ w.top) :
    (((⟨a * x, h⟩ : w.top)) : w.top ⧸ w.bot.subgroupOf w.top) =
      (Subgroup.inclusion w.C_le_top x : w.top) := by
  symm
  apply QuotientGroup.eq.mpr
  change (x : G)⁻¹ * (a * x) ∈ w.bot
  apply w.le_bot
  simpa [mul_assoc] using w.conj (x : G)⁻¹ (C.inv_mem x.2) a ha

end Wing

/-! ## Proof A: the diamond -/

/-- The second isomorphism theorem in the group `L`, applied to `C` and `L₀`. The theorem itself is
Mathlib's; `C L₀ = L` and `C ∩ L₀ = K` identify its two sides. -/
theorem wing_by_diamond {N C V : Subgroup G} (w : Wing N C V) : WingClaim N C V := by
  have nL := w.bot_normal
  have nK := w.body_normal
  let H : Subgroup w.top := C.subgroupOf w.top
  let M : Subgroup w.top := w.bot.subgroupOf w.top
  have hprod : H ⊔ M = ⊤ := by
    refine top_unique fun y _ => ?_
    obtain ⟨x, hx⟩ := w.representative y
    have hy : y = Subgroup.inclusion w.C_le_top x * ((Subgroup.inclusion w.C_le_top x)⁻¹ * y) := by
      group
    rw [hy]
    exact Subgroup.mul_mem_sup (show (x : G) ∈ C from x.2) hx
  have hmeet : (w.body.subgroupOf C).map
      (Subgroup.subgroupOfEquivOfLe w.C_le_top).symm.toMonoidHom = M.subgroupOf H := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (x : G) ∈ C ⊓ w.bot := by rw [w.meet]; exact hx
      exact hx'.2
    · intro hy
      have hy' : ((y : w.top) : G) ∈ C ⊓ w.bot := ⟨y.2, hy⟩
      rw [w.meet] at hy'
      exact ⟨⟨_, y.2⟩, hy', rfl⟩
  let whole : ↥(H ⊔ M) ≃* w.top := (MulEquiv.subgroupCongr hprod).trans Subgroup.topEquiv
  have hbot : (M.subgroupOf (H ⊔ M)).map whole.toMonoidHom = M := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, by rw [hprod]; trivial⟩, hy, rfl⟩
  let φ := QuotientGroup.quotientInfEquivProdNormalQuotient H M
  let α : C ⧸ w.body.subgroupOf C ≃* w.top ⧸ w.bot.subgroupOf w.top :=
    ((QuotientGroup.congr _ _ (Subgroup.subgroupOfEquivOfLe w.C_le_top).symm hmeet).trans φ).trans
      (QuotientGroup.congr _ _ whole hbot)
  have hα : ∀ x : C, α x = (Subgroup.inclusion w.C_le_top x : w.top) := fun _ => rfl
  refine ⟨w.body, w.top, w.bot, rfl, rfl, rfl, w.body_le, w.bot_le_top, w.C_le_top, nK, nL, α, hα,
    fun a ha x h => ?_⟩
  rw [MulEquiv.symm_apply_eq, hα, w.absorb ha x h]

/-- `grp.homs.butterfly.proof-diamond`. The second isomorphism theorem inside `L` for the left wing,
the same argument for the mirror configuration, and the composite for the map from wing to wing. -/
theorem butterfly_by_diamond (A A₀ B B₀ : Subgroup G) (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : (A₀.subgroupOf A).Normal) (nB : (B₀.subgroupOf B).Normal) :
    ButterflyClaim A A₀ B B₀ :=
  claim_of_wings hA hB (wing_by_diamond (leftWing hA hB nA nB))
    (wing_by_diamond (rightWing hA hB nA nB))

/-! ## Proof B: divide by `A₀` first -/

/-- The quotient part of the correspondence along a surjection: `X / f⁻¹(M) ≅ P / M`. -/
theorem quotient_preimage {X P : Type*} [Group X] [Group P] (f : X →* P)
    (hf : Function.Surjective f) (M : Subgroup P) [M.Normal] (D : Subgroup X) [D.Normal]
    (hD : D = M.comap f) : ∃ e : X ⧸ D ≃* P ⧸ M, ∀ x : X, e x = (f x : P) := by
  let F : X ⧸ D →* P ⧸ M := QuotientGroup.map D M f hD.le
  refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro a b
    refine QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y => ?_
    intro h
    have h' : (f x)⁻¹ * f y ∈ M := QuotientGroup.eq.mp h
    apply QuotientGroup.eq.mpr
    rw [hD]
    simpa using h'
  · intro b
    refine QuotientGroup.induction_on b fun p => ?_
    obtain ⟨x, rfl⟩ := hf p
    exact ⟨x, rfl⟩

section Projection

variable {A N C V : Subgroup G}

/-- `π⁻¹(π(S)) = N S` for `S ≤ A`, where `π` is the projection of `A` onto `A / N`. -/
theorem coe_preimage_image (nN : (N.subgroupOf A).Normal) (hN : N ≤ A) (S : Subgroup G)
    (hS : S ≤ A) :
    ((((S.subgroupOf A).map (QuotientGroup.mk' (N.subgroupOf A))).comap
      (QuotientGroup.mk' (N.subgroupOf A))).map A.subtype : Set G) = (N : Set G) * S := by
  ext y
  constructor
  · rintro ⟨y, ⟨s, hs, e⟩, rfl⟩
    have h : (s⁻¹ * y : A) ∈ N.subgroupOf A := QuotientGroup.eq.mp e
    refine ⟨(y * s⁻¹ : A), ?_, s, hs, ?_⟩
    · have := nN.conj_mem _ h s
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using this
    · simp
  · rintro ⟨a, ha, s, hs, rfl⟩
    refine ⟨⟨a, hN ha⟩ * ⟨s, hS hs⟩, ⟨⟨s, hS hs⟩, hs, ?_⟩, rfl⟩
    have h1 : QuotientGroup.mk' (N.subgroupOf A) ⟨a, hN ha⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ha
    rw [map_mul, h1, one_mul]

/-- Both the wing and the body are copies of `P / P₀`, where `P` and `P₀` are the images of `C` and
`V` in `A / N`. -/
theorem wing_by_projection (hN : N ≤ A) (nN : (N.subgroupOf A).Normal) (hC : C ≤ A)
    (w : Wing N C V) : WingClaim N C V := by
  let π : A →* A ⧸ N.subgroupOf A := QuotientGroup.mk' (N.subgroupOf A)
  let P := (C.subgroupOf A).map π
  let P₁ := (V.subgroupOf A).map π
  let P₀ : Subgroup P := P₁.subgroupOf P
  let L : Subgroup G := (P.comap π).map A.subtype
  let L₀ : Subgroup G := (P₁.comap π).map A.subtype
  have sL : (L : Set G) = (N : Set G) * C := coe_preimage_image nN hN C hC
  have sL₀ : (L₀ : Set G) = (N : Set G) * V := coe_preimage_image nN hN V (w.le.trans hC)
  have hLA : L ≤ A := Subgroup.map_subtype_le _
  have hPP : P₁ ≤ P := Subgroup.map_mono fun x hx => w.le hx
  have hLL : L₀ ≤ L := Subgroup.map_mono (Subgroup.comap_mono hPP)
  have hCL : C ≤ L := fun x hx => ⟨⟨x, hC hx⟩, ⟨⟨x, hC hx⟩, hx, rfl⟩, rfl⟩
  -- the restrictions `σ` and `ρ` of `π`, with codomain `P`
  let σ : C →* P := (π.comp (Subgroup.inclusion hC)).codRestrict P fun x =>
    ⟨⟨x, hC x.2⟩, x.2, rfl⟩
  have memP : ∀ y : L, π (Subgroup.inclusion hLA y) ∈ P := by
    rintro ⟨_, z, hz, rfl⟩
    exact hz
  let ρ : L →* P := (π.comp (Subgroup.inclusion hLA)).codRestrict P memP
  have hσ : Function.Surjective σ := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hρσ : ∀ x : C, ρ (Subgroup.inclusion hCL x) = σ x := fun _ => rfl
  have hρ : Function.Surjective ρ := fun p => by
    obtain ⟨x, rfl⟩ := hσ p
    exact ⟨_, hρσ x⟩
  -- `P₀` is the image of `V`, which is normal in `C`
  have hP₀ : P₀ = (V.subgroupOf C).map σ := by
    ext p
    constructor
    · rintro ⟨v, hv, e⟩
      exact ⟨⟨v, w.le hv⟩, hv, Subtype.ext e⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hC v.2⟩, hv, rfl⟩
  have nV : (V.subgroupOf C).Normal := ⟨fun v hv x => w.norm x x.2 v hv⟩
  have nP₀ : P₀.Normal := hP₀ ▸ nV.map σ hσ
  -- the wing
  have eL₀ : L₀.subgroupOf L = P₀.comap ρ := by
    ext y
    constructor
    · rintro ⟨z, hz, e⟩
      have : z = Subgroup.inclusion hLA y := Subtype.ext e
      subst this
      exact hz
    · intro hy
      exact ⟨Subgroup.inclusion hLA y, hy, rfl⟩
  have nL : (L₀.subgroupOf L).Normal := eL₀ ▸ nP₀.comap ρ
  obtain ⟨wing, hwing⟩ := quotient_preimage ρ hρ P₀ (L₀.subgroupOf L) eL₀
  -- the body
  let K : Subgroup G := (P₀.comap σ).map C.subtype
  have eK : K.subgroupOf C = P₀.comap σ :=
    Subgroup.comap_map_eq_self_of_injective C.subtype_injective _
  have sK : (K : Set G) = ((N ⊓ C : Subgroup G) : Set G) * V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (x : G) ∈ (L₀ : Set G) := ⟨⟨x, hC x.2⟩, hx, rfl⟩
      rw [sL₀] at hx'
      obtain ⟨a, ha, v, hv, e⟩ := hx'
      have e' : a * v = x := e
      refine ⟨a, ⟨ha, ?_⟩, v, hv, e⟩
      rw [eq_mul_inv_of_mul_eq e']
      exact C.mul_mem x.2 (C.inv_mem (w.le hv))
    · rintro ⟨a, ha, v, hv, rfl⟩
      refine ⟨⟨a, ha.2⟩ * ⟨v, w.le hv⟩, ?_, rfl⟩
      have h1 : σ ⟨a, ha.2⟩ = 1 := Subtype.ext ((QuotientGroup.eq_one_iff _).mpr ha.1)
      change σ (⟨a, ha.2⟩ * ⟨v, w.le hv⟩) ∈ P₀
      rw [map_mul, h1, one_mul, hP₀]
      exact ⟨⟨v, w.le hv⟩, hv, rfl⟩
  have nK : (K.subgroupOf C).Normal := eK ▸ nP₀.comap σ
  obtain ⟨body, hbody⟩ := quotient_preimage σ hσ P₀ (K.subgroupOf C) eK
  -- together
  refine ⟨K, L, L₀, sK, sL, sL₀, Subgroup.map_subtype_le _, hLL, hCL, nK, nL,
    body.trans wing.symm, fun x => ?_, fun a ha x h => ?_⟩
  · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq, hbody, hwing, hρσ]
  · rw [MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.symm_apply_eq, hwing, hbody]
    congr 1
    -- `ρ (a x) = ρ x`
    apply Subtype.ext
    change π (⟨a, hN ha⟩ * ⟨x, hC x.2⟩) = π ⟨x, hC x.2⟩
    have h1 : π ⟨a, hN ha⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr ha
    rw [map_mul, h1, one_mul]

end Projection

/-- `grp.homs.butterfly.proof-kill-a0-first`. In `A / A₀` the wing and the body both become
`P / P₀`; the mirror configuration is treated in `B / B₀`, and the two are composed. -/
theorem butterfly_by_projection (A A₀ B B₀ : Subgroup G) (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : (A₀.subgroupOf A).Normal) (nB : (B₀.subgroupOf B).Normal) :
    ButterflyClaim A A₀ B B₀ :=
  claim_of_wings hA hB (wing_by_projection hA nA inf_le_left (leftWing hA hB nA nB))
    (wing_by_projection hB nB inf_le_right (rightWing hA hB nA nB))

/-! ## Proof C: from wing to wing, with `C` as a common set of representatives -/

/-- If the elements of `C` represent everything in `X` and in `Y`, and two of them agree in `X`
exactly when they agree in `Y`, then "the class of `x` in `X`" to "the class of `x` in `Y`" is an
isomorphism. -/
theorem iso_of_representatives {C X Y : Type*} [Group C] [Group X] [Group Y] (l : C →* X)
    (r : C →* Y) (hl : Function.Surjective l) (hr : Function.Surjective r)
    (same : ∀ x x', l x = l x' ↔ r x = r x') : ∃ θ : X ≃* Y, ∀ x, θ (l x) = r x := by
  choose rep hrep using hl
  have wd : ∀ x, r (rep (l x)) = r x := fun x => (same _ _).mp (hrep (l x))
  refine ⟨MulEquiv.mk' (Equiv.ofBijective (fun q => r (rep q)) ⟨?_, ?_⟩) ?_, wd⟩
  · intro p q h
    rw [← hrep p, ← hrep q]
    exact (same _ _).mpr h
  · intro y
    obtain ⟨x, rfl⟩ := hr y
    exact ⟨l x, wd x⟩
  · intro p q
    obtain ⟨x, rfl⟩ : ∃ x, l x = p := ⟨_, hrep p⟩
    obtain ⟨x', rfl⟩ : ∃ x, l x = q := ⟨_, hrep q⟩
    change r (rep (l x * l x')) = r (rep (l x)) * r (rep (l x'))
    rw [← map_mul, wd, wd, wd, map_mul]

namespace Wing

variable {N C V : Subgroup G} (w : Wing N C V)

/-- `x ↦ x L₀`, from `C` to `L / L₀`. -/
def toWing [(w.bot.subgroupOf w.top).Normal] : C →* w.top ⧸ w.bot.subgroupOf w.top :=
  (QuotientGroup.mk' _).comp (Subgroup.inclusion w.C_le_top)

theorem toWing_surjective [(w.bot.subgroupOf w.top).Normal] : Function.Surjective w.toWing := by
  intro q
  refine QuotientGroup.induction_on q fun y => ?_
  obtain ⟨x, hx⟩ := w.representative y
  exact ⟨x, QuotientGroup.eq.mpr hx⟩

/-- `x L₀ = x' L₀` exactly when `x⁻¹ x'` lies in `C ∩ L₀ = K`. -/
theorem toWing_eq_iff [(w.bot.subgroupOf w.top).Normal] (x x' : C) :
    w.toWing x = w.toWing x' ↔ (x : G)⁻¹ * x' ∈ w.body := by
  rw [← w.meet]
  exact QuotientGroup.eq.trans ⟨fun h => ⟨(x⁻¹ * x').2, h⟩, fun h => h.2⟩

end Wing

/-- `grp.homs.butterfly.proof-wing-to-wing`. The chain `(∗)` compares cosets on the two wings
through `K`; it gives the map `θ` from wing to wing directly, and with `K` in the middle the two maps
from the body. -/
theorem butterfly_wing_to_wing (A A₀ B B₀ : Subgroup G) (hA : A₀ ≤ A) (hB : B₀ ≤ B)
    (nA : (A₀.subgroupOf A).Normal) (nB : (B₀.subgroupOf B).Normal) :
    ButterflyClaim A A₀ B B₀ := by
  let l := leftWing hA hB nA nB
  let r := rightWing hA hB nA nB
  have nL := l.bot_normal
  have nR := r.bot_normal
  have nK := l.body_normal
  have sK : (l.body : Set G) = ((A₀ ⊓ B : Subgroup G) : Set G) * ((A ⊓ B₀ : Subgroup G) : Set G) := by
    rw [← left_overlap hA]; rfl
  have sK' : (r.body : Set G) =
      ((A ⊓ B₀ : Subgroup G) : Set G) * ((A₀ ⊓ B : Subgroup G) : Set G) := by
    rw [← right_overlap hB]; rfl
  have hK : r.body = l.body := SetLike.coe_injective ((product_comm sK').trans sK.symm)
  have star : ∀ x x', l.toWing x = l.toWing x' ↔ r.toWing x = r.toWing x' := fun x x' => by
    rw [l.toWing_eq_iff, r.toWing_eq_iff, hK]
  obtain ⟨θ, hθ⟩ := iso_of_representatives l.toWing r.toWing l.toWing_surjective
    r.toWing_surjective star
  let κ := QuotientGroup.mk' (l.body.subgroupOf (A ⊓ B))
  have hκ : ∀ x x', κ x = κ x' ↔ l.toWing x = l.toWing x' := fun x x' => by
    rw [l.toWing_eq_iff]
    exact QuotientGroup.eq
  obtain ⟨α, hα⟩ := iso_of_representatives κ l.toWing (QuotientGroup.mk'_surjective _)
    l.toWing_surjective hκ
  obtain ⟨β, hβ⟩ := iso_of_representatives κ r.toWing (QuotientGroup.mk'_surjective _)
    r.toWing_surjective fun x x' => (hκ x x').trans (star x x')
  refine ⟨l.body, l.top, l.bot, r.top, r.bot, sK, rfl, rfl, rfl, rfl, l.body_le, l.bot_le_top,
    r.bot_le_top, l.C_le_top, r.C_le_top, nK, nL, nR, α, β, θ, hα, fun a ha x h => ?_, hβ, hθ⟩
  rw [MulEquiv.symm_apply_eq, l.absorb ha x h]
  exact (hα x).symm

end Arche.Lessons.GroupProofs.Homomorphisms.ButterflyThreeWays
