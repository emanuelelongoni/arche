import Arche.Lessons.Category.Equalisers
import Arche.Lessons.Category.ExponentialExamples
import Arche.Lessons.Category.FiniteProducts
import Arche.Lessons.Category.ProductSwap

/-!
Certificates for Cartesian closed categories, their first examples and the laws of exponents
(issue 507). In Lean, `f ≫ g` is the prose `g ∘ f`. Exponentials are `Transposes.IsExp` for chosen
products. Mathlib's Cartesian closed categories and its isomorphisms between exponentials are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.CartesianClosedLaws

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Universal IsomorphismRules ProductArrows
  TerminalObjects Transposes

universe v u w

section General

variable {C : Type u} [Category.{v} C] {c : Choice C}

/-- cat.closed.category, the first consequence: the definition in terms of 1 and of `A × B`. -/
theorem closed_iff : CartesianClosed C ↔
    (∃ T : C, Terminal T) ∧ FiniteProducts.HasBinaryProducts C ∧ HasExponentials C := by
  rw [CartesianClosed, FiniteProducts.finiteProducts.{v, u, 0}.2.2.2, and_assoc]

/-- A terminal object, chosen products and exponentials for them are enough. -/
theorem closedOf (c : Choice C) {T : C} (hT : Terminal T)
    (h : ∀ B K : C, ∃ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev) : CartesianClosed C :=
  closed_iff.mpr ⟨⟨T, hT⟩, fun X Y => ⟨_, _, _, c.binary X Y⟩, (hasExponentials_iff c).mpr h⟩

/-- What a Cartesian closed category provides. -/
theorem provides (hC : CartesianClosed C) : (∃ T : C, Terminal T) ∧ Nonempty (Choice C) ∧
    ∀ (c : Choice C) (B K : C), ∃ (E : C) (ev : c.prod E B ⟶ K), IsExp c ev := by
  obtain ⟨hT, hP, hE⟩ := closed_iff.mp hC
  exact ⟨hT, chosen hP, fun c => (hasExponentials_iff c).mp hE⟩

/-- If any two arrows with the same ends are equal, and there is always one, then every object is
terminal, every pair of arrows is a product and every arrow is an evaluation. -/
theorem allEqual (one : ∀ X Y : C, ∃ f : X ⟶ Y, ∀ g : X ⟶ Y, g = f) :
    (∀ T : C, Terminal T) ∧ (∀ {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y), Product p q) ∧
    ∀ {E B K Q : C} (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev := by
  have same {X Y : C} (f g : X ⟶ Y) : f = g := by
    obtain ⟨h, only⟩ := one X Y
    exact (only f).trans (only g).symm
  have product {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) : Product p q := fun S _ _ =>
    ⟨(one S P).choose, ⟨same _ _, same _ _⟩, fun _ _ => same _ _⟩
  exact ⟨fun T X => one X T, product, fun q₁ q₂ _ => ⟨product q₁ q₂, fun {A _} _ _ _ _ =>
    ⟨(one A _).choose, fun _ _ _ => same _ _, fun _ _ => same _ _⟩⟩⟩

/-- cat.closed.examples, clause 6. -/
theorem degenerateClosed (object : Nonempty C) (one : ∀ X Y : C, ∃ f : X ⟶ Y, ∀ g : X ⟶ Y, g = f) :
    CartesianClosed C := by
  obtain ⟨hT, hP, hE⟩ := allEqual one
  obtain ⟨T⟩ := object
  refine closed_iff.mpr ⟨⟨T, hT T⟩, fun X Y => ⟨T, (one T X).choose, (one T Y).choose, hP _ _⟩,
    fun B K => ⟨T, T, 𝟙 T, (one T B).choose, (one T K).choose, hE _ _ _⟩⟩

/-! ### Renaming the inputs -/

/-- `1 × j`, between the chosen products. -/
noncomputable def right (c : Choice C) (A : C) {B D : C} (j : B ⟶ D) : c.prod A B ⟶ c.prod A D :=
  times (c.binary A B) (c.binary A D) (𝟙 A) j

/-- cat.closed.same-exponent.proof, step 2. Both composites are `u × j`. -/
theorem exchangeActions {A A' B D : C} (u : A ⟶ A') (j : B ⟶ D) :
    cross c u B ≫ right c A' j = right c A j ≫ cross c u D := by
  have one : cross c u B ≫ right c A' j = times (c.binary A B) (c.binary A' D) u j := by
    have law := (interchange (c.binary A B)).2.1 (c.binary A' B) (c.binary A' D) u (𝟙 A') (𝟙 B) j
    rw [Category.comp_id, Category.id_comp] at law
    exact law
  have two : right c A j ≫ cross c u D = times (c.binary A B) (c.binary A' D) u j := by
    have law := (interchange (c.binary A B)).2.1 (c.binary A D) (c.binary A' D) (𝟙 A) u j (𝟙 D)
    rw [Category.comp_id, Category.id_comp] at law
    exact law
  exact one.trans two.symm

theorem right_comp (A : C) {B D F : C} (j : B ⟶ D) (k : D ⟶ F) :
    right c A j ≫ right c A k = right c A (j ≫ k) := by
  have law := (interchange (c.binary A B)).2.1 (c.binary A D) (c.binary A F) (𝟙 A) (𝟙 A) j k
  rw [Category.comp_id] at law
  exact law

theorem right_id (A B : C) : right c A (𝟙 B) = 𝟙 _ := (interchange (c.binary A B)).1

/-- cat.closed.same-exponent. The arrow from `K^B` to `K^D` made from an arrow `D → B`. -/
noncomputable def rename {B D K E E' : C} (evB : c.prod E B ⟶ K) {evD : c.prod E' D ⟶ K}
    (hD : IsExp c evD) (j : D ⟶ B) : E ⟶ E' := sharp hD (right c E j ≫ evB)

/-- cat.closed.same-exponent.proof, steps 1–3. -/
theorem renameBack {B D K E E' : C} {evB : c.prod E B ⟶ K} {evD : c.prod E' D ⟶ K} (hB : IsExp c evB)
    (hD : IsExp c evD) {j : B ⟶ D} {j' : D ⟶ B} (cancel : j ≫ j' = 𝟙 B) :
    rename evB hD j' ≫ rename evD hB j = 𝟙 E := by
  apply sameFlat hB
  calc
    -- Step 1.
    flat evB (rename evB hD j' ≫ rename evD hB j) =
        cross c (rename evB hD j') B ≫ right c E' j ≫ evD := by rw [flat_comp, rename, rename, flat_sharp hB]
    -- Step 2.
    _ = right c E j ≫ flat evD (rename evB hD j') := by
      rw [← Category.assoc, exchangeActions, Category.assoc, flat]
    -- Step 3.
    _ = right c E j ≫ right c E j' ≫ evB := by rw [rename, flat_sharp hD]
    _ = evB := by rw [← Category.assoc, right_comp, cancel, right_id, Category.id_comp]
    _ = flat evB (𝟙 E) := flat_id.symm

/-- cat.closed.same-exponent.proof, steps 1–4, and the sentence on Cartesian closed categories. -/
theorem sameExponent :
    (∀ (c : Choice C) {B D K E E' : C} {evB : c.prod E B ⟶ K} {evD : c.prod E' D ⟶ K} (hB : IsExp c evB)
      (hD : IsExp c evD) {j : B ⟶ D} {j' : D ⟶ B}, Inverse j j' →
      Inverse (rename evB hD j') (rename evD hB j)) ∧
    (CartesianClosed C → ∀ {B D : C}, (B ≅ D) → ∀ K : C,
      (∃ (E Q : C) (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), Exponential q₁ q₂ ev) ∧
      ∀ {E Q : C} {q₁ : Q ⟶ E} {q₂ : Q ⟶ B} {ev : Q ⟶ K} {E' Q' : C} {q₁' : Q' ⟶ E'} {q₂' : Q' ⟶ D}
        {ev' : Q' ⟶ K}, Exponential q₁ q₂ ev → Exponential q₁' q₂' ev' → Nonempty (E ≅ E')) := by
  have both : ∀ (c : Choice C) {B D K E E' : C} {evB : c.prod E B ⟶ K} {evD : c.prod E' D ⟶ K}
      (hB : IsExp c evB) (hD : IsExp c evD) {j : B ⟶ D} {j' : D ⟶ B}, Inverse j j' →
      Inverse (rename evB hD j') (rename evD hB j) :=
    fun c {_ _ _ _ _ _ _} hB hD {_ _} h => ⟨renameBack hB hD h.1, renameBack hD hB h.2⟩
  refine ⟨both, fun hC {B D} i K => ⟨hC.2 B K, fun {E Q q₁ q₂ ev E' Q' q₁' q₂' ev'} H H' => ?_⟩⟩
  obtain ⟨_, ⟨c⟩, _⟩ := provides hC
  obtain ⟨_, _, _, hB⟩ := ofExponential c H
  obtain ⟨_, _, _, hD⟩ := ofExponential c H'
  obtain ⟨one, two⟩ := both c hB hD ⟨i.hom_inv_id, i.inv_hom_id⟩
  exact ⟨⟨_, _, one, two⟩⟩

/-! ### A power of a power -/

/-- cat.closed.power-of-power. The three components of `σ`. -/
def Regroups {A B D : C} (σ : c.prod (c.prod A D) B ⟶ c.prod A (c.prod B D)) : Prop :=
  σ ≫ c.fst A (c.prod B D) = c.fst (c.prod A D) B ≫ c.fst A D ∧
  σ ≫ c.snd A (c.prod B D) ≫ c.fst B D = c.snd (c.prod A D) B ∧
  σ ≫ c.snd A (c.prod B D) ≫ c.snd B D = c.fst (c.prod A D) B ≫ c.snd A D

/-- Arrows into `A × (B × D)` with the same three components are equal. -/
theorem sameThree {S A B D : C} {f g : S ⟶ c.prod A (c.prod B D)}
    (h₁ : f ≫ c.fst A (c.prod B D) = g ≫ c.fst A (c.prod B D))
    (h₂ : f ≫ c.snd A (c.prod B D) ≫ c.fst B D = g ≫ c.snd A (c.prod B D) ≫ c.fst B D)
    (h₃ : f ≫ c.snd A (c.prod B D) ≫ c.snd B D = g ≫ c.snd A (c.prod B D) ≫ c.snd B D) : f = g := by
  refine sameReadings (c.binary A (c.prod B D)) _ _ h₁ (sameReadings (c.binary B D) _ _ ?_ ?_)
  · rw [Category.assoc, Category.assoc, h₂]
  · rw [Category.assoc, Category.assoc, h₃]

/-- cat.closed.power-of-power.proof, step 1. Regroup, and then exchange two factors. -/
theorem regrouping (c : Choice C) (A B D : C) :
    ∃ σ : c.prod (c.prod A D) B ≅ c.prod A (c.prod B D), Regroups σ.hom := by
  obtain ⟨_, _, f, ⟨⟨f₁, f₂, f₃⟩, _⟩, _⟩ := FiniteProducts.regroup (c.binary A D)
    (c.binary (c.prod A D) B) (c.binary D B) (c.binary A (c.prod D B))
  obtain ⟨s, s₁, s₂, _, _, _, _⟩ := Arche.ProductSwap.triangles (c.binary D B) (c.binary B D)
  have back : Inverse (right c A s.hom) (right c A s.inv) :=
    ⟨by rw [right_comp, s.hom_inv_id, right_id], by rw [right_comp, s.inv_hom_id, right_id]⟩
  have r₁ : right c A s.hom ≫ c.fst A (c.prod B D) = c.fst A (c.prod D B) := by
    rw [right, times_fst, Category.comp_id]
  have r₂ : right c A s.hom ≫ c.snd A (c.prod B D) = c.snd A (c.prod D B) ≫ s.hom := times_snd _ _ _ _
  refine ⟨f ≪≫ ⟨_, _, back.1, back.2⟩, ?_, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, r₁, f₁]
  · rw [Iso.trans_hom, Category.assoc, ← Category.assoc (right c A s.hom), r₂, Category.assoc, s₁, f₃]
  · rw [Iso.trans_hom, Category.assoc, ← Category.assoc (right c A s.hom), r₂, Category.assoc, s₂, f₂]

/-- cat.closed.power-of-power.proof, equation (1). -/
theorem regroupNatural {A A' B D : C} (h : A ⟶ A') {σ : c.prod (c.prod A D) B ⟶ c.prod A (c.prod B D)}
    {σ' : c.prod (c.prod A' D) B ⟶ c.prod A' (c.prod B D)} (hσ : Regroups σ) (hσ' : Regroups σ') :
    cross c (cross c h D) B ≫ σ' = σ ≫ cross c h (c.prod B D) := by
  apply sameThree
  · -- Into A' both sides are h after the projection to A.
    rw [Category.assoc, hσ'.1, ← Category.assoc, cross_fst, Category.assoc, cross_fst,
      Category.assoc, cross_fst, ← Category.assoc, ← Category.assoc, hσ.1]
  · rw [Category.assoc, hσ'.2.1, cross_snd, Category.assoc, ← Category.assoc (cross c h _), cross_snd, hσ.2.1]
  · rw [Category.assoc, hσ'.2.2, ← Category.assoc, cross_fst, Category.assoc, cross_snd,
      Category.assoc, ← Category.assoc (cross c h _), cross_snd, hσ.2.2]

section Power

variable {K B D E₁ E₂ E₃ : C} {evB : c.prod E₁ B ⟶ K} {evD : c.prod E₂ D ⟶ E₁}
  {ev : c.prod E₃ (c.prod B D) ⟶ K}

/-- cat.closed.power-of-power.proof, step 2, equation (2). -/
theorem insert (h₁ : IsExp c evB) (h₂ : IsExp c evD) {A : C} (h : A ⟶ E₃)
    {σ : c.prod (c.prod E₃ D) B ⟶ c.prod E₃ (c.prod B D)} (hσ : Regroups σ)
    {σA : c.prod (c.prod A D) B ⟶ c.prod A (c.prod B D)} (hσA : Regroups σA) :
    flat evB (flat evD (h ≫ sharp h₂ (sharp h₁ (σ ≫ ev)))) = σA ≫ flat ev h := by
  calc
    flat evB (flat evD (h ≫ sharp h₂ (sharp h₁ (σ ≫ ev)))) =
        cross c (cross c h D) B ≫ σ ≫ ev := by
      rw [flat_comp, flat_sharp h₂, flat_comp, flat_sharp h₁]
    _ = σA ≫ flat ev h := by rw [← Category.assoc, regroupNatural h hσA hσ, Category.assoc, flat]

/-- cat.closed.power-of-power.proof, step 3, equation (3). -/
theorem remove (h₃ : IsExp c ev) {A : C} (k : A ⟶ E₂)
    {σ : c.prod (c.prod E₂ D) B ≅ c.prod E₂ (c.prod B D)} (hσ : Regroups σ.hom)
    {σA : c.prod (c.prod A D) B ≅ c.prod A (c.prod B D)} (hσA : Regroups σA.hom) :
    σA.inv ≫ flat evB (flat evD k) = flat ev (k ≫ sharp h₃ (σ.inv ≫ cross c evD B ≫ evB)) := by
  have twice : flat evB (flat evD k) = cross c (cross c k D) B ≫ cross c evD B ≫ evB := by
    rw [flat, flat, cross_comp, Category.assoc]
  -- Equation (1), read backwards.
  have backwards : σA.inv ≫ cross c (cross c k D) B = cross c k (c.prod B D) ≫ σ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact regroupNatural k hσA hσ
  rw [twice, ← Category.assoc, backwards, Category.assoc, flat_comp, flat_sharp h₃]

/-- cat.closed.power-of-power.proof, step 4. -/
theorem powerInverse (h₁ : IsExp c evB) (h₂ : IsExp c evD) (h₃ : IsExp c ev)
    {σ : c.prod (c.prod E₃ D) B ≅ c.prod E₃ (c.prod B D)} (hσ : Regroups σ.hom)
    {τ : c.prod (c.prod E₂ D) B ≅ c.prod E₂ (c.prod B D)} (hτ : Regroups τ.hom) :
    Inverse (sharp h₂ (sharp h₁ (σ.hom ≫ ev))) (sharp h₃ (τ.inv ≫ cross c evD B ≫ evB)) := by
  constructor
  · apply sameFlat h₃
    rw [← remove h₃ _ hτ hσ, flat_sharp h₂, flat_sharp h₁, Iso.inv_hom_id_assoc, flat_id]
  · apply sameFlat h₂
    apply sameFlat h₁
    rw [insert h₁ h₂ _ hσ hτ, flat_sharp h₃, Iso.hom_inv_id_assoc, flat_id, flat]

end Power

/-- cat.closed.power-of-power.proof, steps 1–4, and the remark on the order of the exponents. -/
theorem powerOfPower (c : Choice C) :
    (∀ A B D : C, ∃ σ : c.prod (c.prod A D) B ≅ c.prod A (c.prod B D), Regroups σ.hom ∧
      ∀ τ : c.prod (c.prod A D) B ⟶ c.prod A (c.prod B D), Regroups τ → τ = σ.hom) ∧
    (∀ {K B D E₁ E₂ E₃ : C} {evB : c.prod E₁ B ⟶ K} {evD : c.prod E₂ D ⟶ E₁}
      {ev : c.prod E₃ (c.prod B D) ⟶ K} (h₁ : IsExp c evB) (h₂ : IsExp c evD) (h₃ : IsExp c ev)
      {σ : c.prod (c.prod E₃ D) B ≅ c.prod E₃ (c.prod B D)}
      {τ : c.prod (c.prod E₂ D) B ≅ c.prod E₂ (c.prod B D)}, Regroups σ.hom → Regroups τ.hom →
      Inverse (sharp h₂ (sharp h₁ (σ.hom ≫ ev))) (sharp h₃ (τ.inv ≫ cross c evD B ≫ evB))) ∧
    (∀ {K B D E₁ E₂ E₃ : C} {evB : c.prod E₁ B ⟶ K} {evD : c.prod E₂ D ⟶ E₁}
      {ev : c.prod E₃ (c.prod B D) ⟶ K}, IsExp c evB → IsExp c evD → IsExp c ev → Nonempty (E₂ ≅ E₃)) ∧
    ∀ {K B D E E' : C} {ev : c.prod E (c.prod B D) ⟶ K} {ev' : c.prod E' (c.prod D B) ⟶ K},
      IsExp c ev → IsExp c ev' → Nonempty (E ≅ E') := by
  refine ⟨fun A B D => ?_, fun {_ _ _ _ _ _ _ _ _} h₁ h₂ h₃ {_ _} hσ hτ =>
    powerInverse h₁ h₂ h₃ hσ hτ, fun {_ B D _ E₂ E₃ _ _ _} h₁ h₂ h₃ => ?_,
    fun {_ B D _ _ _ _} h h' => ?_⟩
  · obtain ⟨σ, hσ⟩ := regrouping c A B D
    exact ⟨σ, hσ, fun τ hτ => sameThree (hτ.1.trans hσ.1.symm) (hτ.2.1.trans hσ.2.1.symm)
      (hτ.2.2.trans hσ.2.2.symm)⟩
  · obtain ⟨σ, hσ⟩ := regrouping c E₃ B D
    obtain ⟨τ, hτ⟩ := regrouping c E₂ B D
    obtain ⟨one, two⟩ := powerInverse h₁ h₂ h₃ hσ hτ
    exact ⟨⟨_, _, two, one⟩⟩
  · obtain ⟨s, _⟩ := Arche.ProductSwap.triangles (c.binary B D) (c.binary D B)
    obtain ⟨one, two⟩ := sameExponent.1 c h h' ⟨s.hom_inv_id, s.inv_hom_id⟩
    exact ⟨⟨_, _, one, two⟩⟩

/-! ### A power of a product -/

section Factors

variable {K L D EK EL E : C} {evK : c.prod EK D ⟶ K} {evL : c.prod EL D ⟶ L} {ev : c.prod E D ⟶ c.prod K L}

/-- cat.closed.power-of-product. The arrow `u`. -/
noncomputable def split (ev : c.prod E D ⟶ c.prod K L) (hK : IsExp c evK) (hL : IsExp c evL) :
    E ⟶ c.prod EK EL :=
  pairing (c.binary EK EL) (sharp hK (ev ≫ c.fst K L)) (sharp hL (ev ≫ c.snd K L))

/-- cat.closed.power-of-product. The arrow `v`. -/
noncomputable def join (evK : c.prod EK D ⟶ K) (evL : c.prod EL D ⟶ L) (h : IsExp c ev) :
    c.prod EK EL ⟶ E :=
  sharp h (pairing (c.binary K L) (cross c (c.fst EK EL) D ≫ evK) (cross c (c.snd EK EL) D ≫ evL))

/-- cat.closed.power-of-product.proof, step 1. -/
theorem after_join (h : IsExp c ev) {A : C} (k : A ⟶ c.prod EK EL) :
    flat ev (k ≫ join evK evL h) =
      pairing (c.binary K L) (flat evK (k ≫ c.fst EK EL)) (flat evL (k ≫ c.snd EK EL)) := by
  rw [flat_comp, join, flat_sharp h, precompose, flat_comp, flat_comp, flat, flat]

/-- cat.closed.power-of-product.proof, steps 2 and 3. -/
theorem factorInverse (hK : IsExp c evK) (hL : IsExp c evL) (h : IsExp c ev) :
    Inverse (split ev hK hL) (join evK evL h) := by
  constructor
  · -- Step 2.
    apply sameFlat h
    rw [after_join, split, pairing_fst, pairing_snd, flat_sharp hK, flat_sharp hL, flat_id]
    exact ((components (c.binary K L) _).2.1 ev).symm
  · -- Step 3.
    have first : flat ev (join evK evL h) ≫ c.fst K L = flat evK (c.fst EK EL) := by
      rw [join, flat_sharp h, pairing_fst, flat]
    have second : flat ev (join evK evL h) ≫ c.snd K L = flat evL (c.snd EK EL) := by
      rw [join, flat_sharp h, pairing_snd, flat]
    apply sameReadings (c.binary EK EL)
    · calc
        (join evK evL h ≫ split ev hK hL) ≫ c.fst EK EL =
            join evK evL h ≫ sharp hK (ev ≫ c.fst K L) := by rw [Category.assoc, split, pairing_fst]
        _ = sharp hK (cross c (join evK evL h) D ≫ ev ≫ c.fst K L) := (sharp_comp hK _ _).symm
        _ = sharp hK (flat evK (c.fst EK EL)) := by rw [← first, flat, Category.assoc]
        _ = 𝟙 _ ≫ c.fst EK EL := by rw [sharp_flat hK, Category.id_comp]
    · calc
        (join evK evL h ≫ split ev hK hL) ≫ c.snd EK EL =
            join evK evL h ≫ sharp hL (ev ≫ c.snd K L) := by rw [Category.assoc, split, pairing_snd]
        _ = sharp hL (cross c (join evK evL h) D ≫ ev ≫ c.snd K L) := (sharp_comp hL _ _).symm
        _ = sharp hL (flat evL (c.snd EK EL)) := by rw [← second, flat, Category.assoc]
        _ = 𝟙 _ ≫ c.snd EK EL := by rw [sharp_flat hL, Category.id_comp]

end Factors

/-- cat.closed.power-of-product.proof, steps 1–3. -/
theorem powerOfProduct (c : Choice C) {K L D EK EL E : C} {evK : c.prod EK D ⟶ K} {evL : c.prod EL D ⟶ L}
    {ev : c.prod E D ⟶ c.prod K L} (hK : IsExp c evK) (hL : IsExp c evL) (h : IsExp c ev) :
    (∀ {A : C} (k : A ⟶ c.prod EK EL), flat ev (k ≫ join evK evL h) =
      pairing (c.binary K L) (flat evK (k ≫ c.fst EK EL)) (flat evL (k ≫ c.snd EK EL))) ∧
    Inverse (split ev hK hL) (join evK evL h) ∧ Nonempty (E ≅ c.prod EK EL) :=
  ⟨after_join h, factorInverse hK hL h, ⟨⟨_, _, (factorInverse hK hL h).1, (factorInverse hK hL h).2⟩⟩⟩

end General

/-! ### The laws in sets -/

/-- The three laws in sets: what the arrows do to functions. -/
theorem setLaws :
    -- cat.closed.same-exponent
    (∀ {B D K : Type u} (j : D ⟶ B) (h : B → K) (d : D),
      (rename (setEv B K) (setExp D K) j h : D → K) d = h (j d)) ∧
    -- cat.closed.power-of-power, for any σ and its inverse
    (∀ {A B D : Type u} (σ : ((A × D) × B : Type u) ≅ (A × B × D : Type u)),
      Regroups (c := setChoice) σ.hom →
      (∀ a d b, σ.hom ((a, d), b) = (a, (b, d))) ∧ ∀ a b d, σ.inv (a, (b, d)) = ((a, d), b)) ∧
    (∀ {B D K : Type u} (σ : (((B × D → K) × D) × B : Type u) ≅ ((B × D → K) × B × D : Type u)),
      Regroups (c := setChoice) σ.hom → ∀ (F : B × D → K) (d : D) (b : B),
      ((sharp (setExp D (B → K)) (sharp (setExp B K) (σ.hom ≫ setEv (B × D) K)) F : D → B → K) d) b =
        F (b, d)) ∧
    (∀ {B D K : Type u} (τ : (((D → B → K) × D) × B : Type u) ≅ ((D → B → K) × B × D : Type u)),
      Regroups (c := setChoice) τ.hom → ∀ (G : D → B → K) (b : B) (d : D),
      (sharp (setExp (B × D) K) (A := (D → B → K))
        (τ.inv ≫ cross setChoice (setEv D (B → K)) B ≫ setEv B K) G : B × D → K) (b, d) = G d b) ∧
    -- cat.closed.power-of-product
    (∀ {D K L : Type u} (h : D → K × L),
      split (c := setChoice) (setEv D (K × L)) (setExp D K) (setExp D L) h =
        ((fun d => (h d).1, fun d => (h d).2) : (D → K) × (D → L))) ∧
    ∀ {D K L : Type u} (h₁ : D → K) (h₂ : D → L) (d : D),
      (join (c := setChoice) (setEv D K) (setEv D L) (setExp D (K × L)) ((h₁, h₂) : (D → K) × (D → L)) :
        D → K × L) d = (h₁ d, h₂ d) := by
  have forward {A B D : Type u} (σ : ((A × D) × B : Type u) ≅ (A × B × D : Type u))
      (hσ : Regroups (c := setChoice) σ.hom) (a : A) (d : D) (b : B) : σ.hom ((a, d), b) = (a, (b, d)) :=
    Prod.ext (types_congr_hom hσ.1 ((a, d), b)) (Prod.ext (types_congr_hom hσ.2.1 ((a, d), b))
      (types_congr_hom hσ.2.2 ((a, d), b)))
  have backward {A B D : Type u} (σ : ((A × D) × B : Type u) ≅ (A × B × D : Type u))
      (hσ : Regroups (c := setChoice) σ.hom) (a : A) (b : B) (d : D) : σ.inv (a, (b, d)) = ((a, d), b) := by
    rw [← forward σ hσ a d b]
    exact types_congr_hom σ.hom_inv_id ((a, d), b)
  refine ⟨fun j h d => ?_, fun σ hσ => ⟨forward σ hσ, backward σ hσ⟩, fun {B D K} σ hσ F d b => ?_,
    fun {B D K} τ hτ G b d => ?_, fun {D K L} h => ?_, fun {D K L} h₁ h₂ d => ?_⟩
  · refine (setSharp _ h d).trans ?_
    exact congrArg (fun p : (_ → _) × _ => p.1 p.2) (setTimes (𝟙 _) j h d)
  · refine (congrFun (setSharp _ F d) b).trans ((setSharp _ (F, d) b).trans ?_)
    exact congrArg (fun p : (B × D → K) × B × D => p.1 p.2) (forward σ hσ F d b)
  · refine (setSharp _ G (b, d)).trans ?_
    have moved := backward τ hτ G b d
    refine (congrArg (fun p => (cross setChoice (setEv D (B → K)) B ≫ setEv B K) p) moved).trans ?_
    exact setCross (setEv D (B → K)) (setEv B K) (G, d) b
  · refine (setPairing _ _ h).trans (Prod.ext ?_ ?_)
    · exact funext fun d => setSharp _ h d
    · exact funext fun d => setSharp _ h d
  · refine (setSharp _ (h₁, h₂) d).trans ((setPairing _ _ ((h₁, h₂), d)).trans (Prod.ext ?_ ?_))
    · exact setCross _ (setEv D K) (h₁, h₂) d
    · exact setCross _ (setEv D L) (h₁, h₂) d

/-- cat.closed.power-of-power and cat.closed.power-of-product, the remarks on numbers. Functions
between finite sets are counted, and the two sides are matched. -/
theorem numberLaws (k l b d : ℕ) : (k ^ b) ^ d = k ^ (b * d) ∧ (k * l) ^ d = k ^ d * l ^ d := by
  have one := Fintype.card_congr (α := Fin d → Fin b → Fin k) (β := Fin b × Fin d → Fin k)
    ⟨fun G p => G p.2 p.1, fun F d b => F (b, d), fun _ => rfl, fun _ => rfl⟩
  have two := Fintype.card_congr (α := Fin d → Fin k × Fin l) (β := (Fin d → Fin k) × (Fin d → Fin l))
    ⟨fun h => (fun x => (h x).1, fun x => (h x).2), fun h x => (h.1 x, h.2 x), fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at one
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at two
  exact ⟨one, two⟩

/-- x.cat.closed.laws.solution, parts (a), (b) and (c). Part (c) is about every category with one
object and one arrow. -/
theorem lawsSolution :
    (∀ {C : Type u} [Category.{v} C], CartesianClosed C → ∃ c : Choice C, ∀ K L D : C,
      ∃ (EK EL E : C) (evK : c.prod EK D ⟶ K) (evL : c.prod EL D ⟶ L) (ev : c.prod E D ⟶ c.prod K L)
        (hK : IsExp c evK) (hL : IsExp c evL) (h : IsExp c ev),
        Inverse (split ev hK hL) (join evK evL h)) ∧
    ((∀ {D K L : Type u} (h : D → K × L),
        split (c := setChoice) (setEv D (K × L)) (setExp D K) (setExp D L) h =
          ((fun d => (h d).1, fun d => (h d).2) : (D → K) × (D → L))) ∧
      ∀ {D K L : Type u} (h₁ : D → K) (h₂ : D → L) (d : D),
        (join (c := setChoice) (setEv D K) (setEv D L) (setExp D (K × L)) ((h₁, h₂) : (D → K) × (D → L)) :
          D → K × L) d = (h₁ d, h₂ d)) ∧
    ∀ {C : Type u} [Category.{v} C] (s : C), (∀ X : C, X = s) → (∀ f : s ⟶ s, f = 𝟙 s) →
      Terminal s ∧ Product (𝟙 s) (𝟙 s) ∧ Exponential (𝟙 s) (𝟙 s) (𝟙 s) ∧ CartesianClosed C := by
  refine ⟨fun {C _} hC => ?_, ⟨setLaws.2.2.2.2.1, setLaws.2.2.2.2.2⟩, fun {C _} s object arrow => ?_⟩
  · obtain ⟨_, ⟨c⟩, all⟩ := provides hC
    refine ⟨c, fun K L D => ?_⟩
    obtain ⟨EK, evK, hK⟩ := all c D K
    obtain ⟨EL, evL, hL⟩ := all c D L
    obtain ⟨E, ev, h⟩ := all c D (c.prod K L)
    exact ⟨EK, EL, E, evK, evL, ev, hK, hL, h, factorInverse hK hL h⟩
  · have one (X Y : C) : ∃ f : X ⟶ Y, ∀ g : X ⟶ Y, g = f := by
      obtain rfl := object X
      obtain rfl := object Y
      exact ⟨_, arrow⟩
    obtain ⟨hT, hP, hE⟩ := allEqual one
    exact ⟨hT s, hP _ _, hE _ _ _, degenerateClosed ⟨s⟩ one⟩

/-! ### The examples -/

section Examples

open ConcreteCategories StructuredCategories ProductExamples ExponentialExamples MultigraphCategory
  SetsWithAction

/-- The sets with a property `P`, with all functions between them. -/
def Some (P : Type u → Prop) : Type (u + 1) := {X : Type u // P X}

instance (P : Type u → Prop) : Category.{u} (Some P) :=
  (cat (finite_sets.{u + 1, u}.1 {X : Type u // P X} Subtype.val)).toCategory

variable {P : Type u → Prop}

/-- Any function is an arrow. -/
def arrow {X Y : Some P} (f : X.1 → Y.1) : X ⟶ Y :=
  (⟨f, trivial⟩ : Arrow (U := fun X : {X : Type u // P X} => X.1) (fun _ _ _ => True) X Y)

/-- The function of an arrow. -/
def fn {X Y : Some P} (f : X ⟶ Y) : X.1 → Y.1 :=
  Arrow.fn (U := fun X : {X : Type u // P X} => X.1) (Adm := fun _ _ _ => True) f

theorem arrow_eq {X Y : Some P} {f g : X ⟶ Y} (h : ∀ x, fn f x = fn g x) : f = g :=
  Arrow.eq (U := fun X : {X : Type u // P X} => X.1) (Adm := fun _ _ _ => True) h

/-- If `P` holds for one-element sets, for products and for sets of functions, the sets with `P` form a
Cartesian closed category, with the usual products and exponentials. -/
theorem someClosed (one : P PUnit) (prod : ∀ X Y, P X → P Y → P (X × Y)) (pow : ∀ B K, P B → P K → P (B → K)) :
    CartesianClosed (Some P) := by
  let c : Choice (Some P) :=
    { prod := fun X Y => ⟨X.1 × Y.1, prod _ _ X.2 Y.2⟩
      fst := fun X Y => arrow Prod.fst
      snd := fun X Y => arrow Prod.snd
      binary := fun X Y S f g => ⟨arrow fun s => (fn f s, fn g s), ⟨rfl, rfl⟩, by
        rintro m ⟨rfl, rfl⟩
        rfl⟩ }
  refine closedOf c (T := ⟨PUnit, one⟩) (fun X => ⟨arrow fun _ => PUnit.unit, fun g => arrow_eq fun _ => rfl⟩)
    fun B K => ?_
  let E : Some P := ⟨B.1 → K.1, pow _ _ B.2 K.2⟩
  let ev : c.prod E B ⟶ K := arrow (X := ⟨(B.1 → K.1) × B.1, prod _ _ E.2 B.2⟩) fun p => p.1 p.2
  refine ⟨E, ev, fun A f => ?_⟩
  have read (h : A ⟶ E) : cross c h B ≫ ev = f ↔
      ∀ (a : A.1) (b : B.1), (fn h a : B.1 → K.1) b = fn f ((a, b) : A.1 × B.1) := by
    have shape : cross c h B = arrow (X := ⟨A.1 × B.1, prod _ _ A.2 B.2⟩)
        (Y := ⟨(B.1 → K.1) × B.1, prod _ _ E.2 B.2⟩) fun p => (fn h p.1, p.2) := cross_eq _ _ _ rfl rfl
    rw [shape]
    exact ⟨fun e a b => congrFun (congrArg fn e) (a, b), fun e => arrow_eq fun p => e p.1 p.2⟩
  obtain ⟨g, hg, only⟩ := Arche.Evaluation.setReader (fn f : A.1 × B.1 → K.1)
  exact ⟨arrow g, (read _).mpr hg, fun k hk => arrow_eq (congrFun (only (fn k) ((read _).mp hk)))⟩

/-- cat.closed.examples, clause 1. -/
theorem setClosed : CartesianClosed (Type u) :=
  closedOf setChoice ((terminalSet PUnit).mpr ⟨.unit, trivial, fun _ _ => rfl⟩)
    fun B K => ⟨_, _, setExp B K⟩

/-- A set with one member and a set with two members, among the nonempty sets. -/
def oneMember : Some (Nonempty : Type u → Prop) := ⟨PUnit, ⟨.unit⟩⟩

/-- The set {0, 1}, with `false` for 0. -/
def twoMembers : Some (Nonempty : Type u → Prop) := ⟨ULift Bool, ⟨⟨true⟩⟩⟩

/-- cat.closed.nonempty-sets. -/
theorem nonemptySets : CartesianClosed (Some (Nonempty : Type u → Prop)) ∧
    (∀ (f g : oneMember.{u} ⟶ twoMembers.{u}),
      fn f PUnit.unit = ⟨false⟩ → fn g PUnit.unit = ⟨true⟩ → ∀ {E} (e : E ⟶ _), e ≫ f ≠ e ≫ g) ∧
    ¬ Equalisers.HasEqualisers (Some (Nonempty : Type u → Prop)) ∧
    ∀ f g : (PUnit : Type u) ⟶ ULift Bool, f PUnit.unit = ⟨false⟩ → g PUnit.unit = ⟨true⟩ →
      Equaliser (↾(PEmpty.elim : PEmpty.{u + 1} → PUnit.{u + 1})) f g := by
  have never (f g : oneMember.{u} ⟶ twoMembers.{u})
      (hf : fn f PUnit.unit = ⟨false⟩) (hg : fn g PUnit.unit = ⟨true⟩) {E} (e : E ⟶ _) : e ≫ f ≠ e ≫ g := by
    intro same
    obtain ⟨t⟩ := E.2
    have value : fn f (fn e t) = fn g (fn e t) := congrFun (congrArg fn same) t
    exact Bool.noConfusion (congrArg ULift.down (hf.symm.trans (value.trans hg)))
  refine ⟨someClosed ⟨.unit⟩ (fun _ _ ⟨x⟩ ⟨y⟩ => ⟨(x, y)⟩) fun _ _ _ ⟨k⟩ => ⟨fun _ => k⟩, never, fun all => ?_,
    fun f g hf hg => ⟨ConcreteCategory.hom_ext _ _ fun x => x.elim, fun {S} h eq => ?_⟩⟩
  · obtain ⟨E, e, he⟩ := all oneMember twoMembers
      (arrow fun _ => (⟨false⟩ : ULift Bool)) (arrow fun _ => (⟨true⟩ : ULift Bool))
    exact never _ _ rfl rfl e he.1
  · have empty (s : S) : False := by
      have value : f (h s) = g (h s) := types_congr_hom eq s
      exact Bool.noConfusion (congrArg ULift.down (hf.symm.trans (value.trans hg)))
    exact ⟨↾fun s => (empty s).elim, ConcreteCategory.hom_ext _ _ fun s => (empty s).elim,
      fun k _ => ConcreteCategory.hom_ext _ _ fun s => (empty s).elim⟩

/-- cat.closed.category. The definition in terms of 1 and of binary products, a category that fails only
for lack of a terminal object, and the disagreement with the stronger definition. -/
theorem definition :
    (∀ {C : Type u} [Category.{v} C], CartesianClosed C ↔
      (∃ T : C, Terminal T) ∧ FiniteProducts.HasBinaryProducts C ∧ HasExponentials C) ∧
    (FiniteProducts.HasBinaryProducts (Discrete PEmpty.{u + 1}) ∧ HasExponentials (Discrete PEmpty.{u + 1}) ∧
      ¬ ∃ T : Discrete PEmpty.{u + 1}, Terminal T) ∧
    ∃ (C : Type (u + 1)) (_ : Category.{u} C), CartesianClosed C ∧ ¬ Equalisers.HasEqualisers C :=
  ⟨closed_iff, ⟨fun X => X.as.elim, fun B => B.as.elim, fun ⟨T, _⟩ => T.as.elim⟩,
    _, _, nonemptySets.1, nonemptySets.2.2.1⟩

/-- cat.closed.examples.proof. -/
theorem examples :
    (CartesianClosed (Type u) ∧ CartesianClosed (Some (Finite : Type u → Prop))) ∧
    (CartesianClosed Pre.{u} ∧ CartesianClosed Pos.{u}) ∧
    (CartesianClosed Graph.{u, u} ∧ ∀ G : Graph.{u, u}, Nonempty G.E →
      IsEmpty (G ⟶ (⟨PUnit, PEmpty, PEmpty.elim, PEmpty.elim⟩ : Graph.{u, u}))) ∧
    CartesianClosed IdemSet.{u} ∧
    (∀ {M : Type v} {S : Type u} (truth : M → S → Prop) (conj imp : S → S → S),
      (∀ X Y m, truth m (conj X Y) ↔ truth m X ∧ truth m Y) →
      (∀ X Y m, truth m (imp X Y) ↔ (¬ truth m X ∨ truth m Y)) → Nonempty S →
      CartesianClosed (Sentences truth)) ∧
    ∀ {C : Type u} [Category.{v} C], Nonempty C → (∀ X Y : C, ∃ f : X ⟶ Y, ∀ g : X ⟶ Y, g = f) →
      CartesianClosed C := by
  let point : Pre.{u} := ⟨PUnit, fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial⟩
  refine ⟨⟨setClosed, someClosed inferInstance (fun _ _ _ _ => inferInstance) fun _ _ _ _ => inferInstance⟩,
    ⟨?_, ?_⟩, ⟨?_, fun G ⟨e⟩ => ⟨fun h => (Hom.onE h e).elim⟩⟩, ?_, fun truth conj imp hc hi ⟨X⟩ => ?_, degenerateClosed⟩
  · refine closedOf preChoice (T := point) (fun X => ⟨(⟨fun _ => .unit, fun _ _ _ => trivial⟩ : Arrow _ X point),
      fun g => Arrow.eq fun _ => rfl⟩) fun B K => ⟨_, _, preExp B K⟩
  · let point' : Pos.{u} := ⟨point, fun _ _ _ _ => rfl⟩
    refine closedOf posChoice (T := point') (fun X => ?_) fun B K => ⟨_, _, posExp B K⟩
    exact ⟨(⟨fun _ => .unit, fun _ _ _ => trivial⟩ :
      Arrow (fun P Q : {P : Pre.{u} // P.IsPartial} => Mono P.1.rel Q.1.rel) X point'),
      fun g => Arrow.eq fun _ => rfl⟩
  · -- One vertex with one loop.
    let dot : Graph.{u, u} := ⟨PUnit, PUnit, fun _ => .unit, fun _ => .unit⟩
    exact closedOf graphChoice (T := dot) (fun X => ⟨(⟨fun _ => .unit, fun _ => .unit, rfl, rfl⟩ : Hom X dot),
      fun g => Hom.eq rfl rfl⟩) fun G H => ⟨_, _, graphExp G H⟩
  · let dot : IdemSet.{u} := ⟨PUnit, fun x => x, rfl⟩
    exact closedOf idemChoice (T := dot) (fun X => ⟨(⟨fun _ => .unit, rfl⟩ : Arrow _ X dot),
      fun g => Arrow.eq fun _ => rfl⟩) fun X Y => ⟨_, _, idemExp X Y⟩
  · -- The sentence X → X is true everywhere.
    refine closed_iff.mpr ⟨⟨(imp X X : Sentences truth), fun Y => ⟨⟨fun m _ => ?_⟩, fun g => Thin.ends _ _⟩⟩,
      fun Y Z => ⟨_, ((entailment_products truth Y Z).1 (conj Y Z) (hc Y Z)).1⟩,
      (entailment truth conj imp hc hi).2⟩
    exact (hi X X m).mpr (Classical.em _).symm

end Examples

end Arche.Lessons.Category.CartesianClosedLaws
