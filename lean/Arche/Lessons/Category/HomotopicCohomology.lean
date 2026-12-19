import Mathlib.CategoryTheory.Abelian.Basic

noncomputable section
namespace Arche.Lessons.Category.HomotopicCohomology
open CategoryTheory CategoryTheory.Limits
universe u v

structure Cochain (C : Type u) [Category.{v} C] [Abelian C] where
  X : ℤ → C
  d : ∀ i j, i + 1 = j → (X i ⟶ X j)
  square : ∀ a i c (p : a + 1 = i) (q : i + 1 = c), d a i p ≫ d i c q = 0

variable {C : Type u} [Category.{v} C] [Abelian C]
structure Morphism (L M : Cochain C) where
  f : ∀ i, L.X i ⟶ M.X i
  comm : ∀ i j (p : i + 1 = j), f i ≫ M.d i j p = L.d i j p ≫ f j

variable {L M : Cochain C} {i : ℤ}
structure Homotopy (α β : Morphism L M) where
  h : ∀ i a, a + 1 = i → (L.X i ⟶ M.X a)
  eqn : ∀ a i c (p : a + 1 = i) (q : i + 1 = c),
    β.f i - α.f i = h i a p ≫ M.d a i p + L.d i c q ≫ h c i q

abbrev incoming (L : Cochain C) (i : ℤ) := L.d (i-1) i (sub_add_cancel i 1)
abbrev outgoing (L : Cochain C) (i : ℤ) := L.d i (i+1) rfl

/-- An arbitrary cokernel, expressed by its universal property. -/
def IsQuotient {A B D : C} (f : A ⟶ B) (p : B ⟶ D) : Prop :=
  f ≫ p = 0 ∧ ∀ {W : C} (g : B ⟶ W), f ≫ g = 0 → ∃! t, p ≫ t = g

/-- mod.cone.homotopic-homology-abelian. Arbitrary kernel and cokernel data. -/
structure Data (L : Cochain C) (i : ℤ) where
  Z : C
  k : Z ⟶ L.X i
  zero : k ≫ outgoing L i = 0
  ker : ∀ {W : C} (g : W ⟶ L.X i), g ≫ outgoing L i = 0 → ∃! t, t ≫ k = g
  b : L.X (i-1) ⟶ Z
  bk : b ≫ k = incoming L i
  H : C
  p : Z ⟶ H
  quot : IsQuotient b p

/-- mod.cone.homotopic-homology-abelian. The chosen kernels and cokernels supply data. -/
def chosen (L : Cochain C) (i : ℤ) : Data L i where
  Z := kernel (outgoing L i)
  k := kernel.ι _
  zero := kernel.condition _
  ker g h := ⟨kernel.lift _ g h, kernel.lift_ι _ _ _, fun t ht =>
    (cancel_mono (kernel.ι (outgoing L i))).mp (ht.trans (kernel.lift_ι _ _ h).symm)⟩
  b := kernel.lift _ (incoming L i) (L.square _ _ _ _ _)
  bk := kernel.lift_ι _ _ _
  H := cokernel (kernel.lift _ (incoming L i) (L.square _ _ _ (sub_add_cancel i 1) rfl))
  p := cokernel.π _
  quot := by
    refine ⟨cokernel.condition _, fun g h => ⟨cokernel.desc _ g h, cokernel.π_desc _ _ _, ?_⟩⟩
    intro t ht
    apply (cancel_epi (cokernel.π _)).mp
    exact ht.trans (cokernel.π_desc _ _ h).symm

variable (A : Data L i) (B : Data M i)

lemma cancelK {W : C} {s t : W ⟶ A.Z} (h : s ≫ A.k = t ≫ A.k) : s = t :=
  (A.ker (t ≫ A.k) (by rw [Category.assoc, A.zero, comp_zero])).unique h rfl

lemma cancelP {W : C} {s t : A.H ⟶ W} (h : A.p ≫ s = A.p ≫ t) : s = t :=
  (A.quot.2 (A.p ≫ t) (by rw [← Category.assoc, A.quot.1, zero_comp])).unique h rfl

/-- mod.cone.homotopic-homology-abelian. Uniqueness of the incoming lift. -/
lemma incoming_unique : ∃! t, t ≫ A.k = incoming L i :=
  ⟨A.b, A.bk, fun _ ht => cancelK A (ht.trans A.bk.symm)⟩

variable (α β : Morphism L M)

/-- mod.cone.homotopic-homology-abelian.proof step 1. Factor the outgoing square. -/
theorem cycles : ∃! t, t ≫ B.k = A.k ≫ α.f i := by
  apply B.ker
  rw [Category.assoc, outgoing, α.comm, ← Category.assoc, A.zero, zero_comp]

def Z := (cycles A B α).choose
lemma Zk : Z A B α ≫ B.k = A.k ≫ α.f i := (cycles A B α).choose_spec.1

/-- mod.cone.homotopic-homology-abelian.proof step 2. Compare after the kernel. -/
theorem boundaries : A.b ≫ Z A B α = α.f (i-1) ≫ B.b := by
  apply cancelK B
  rw [Category.assoc, Zk, ← Category.assoc, A.bk, Category.assoc, B.bk, incoming,
    incoming, α.comm]

/-- mod.cone.homotopic-homology-abelian.proof step 2. Descend uniquely. -/
theorem descend : ∃! t, A.p ≫ t = Z A B α ≫ B.p := by
  apply A.quot.2
  rw [← Category.assoc, boundaries, Category.assoc, B.quot.1, comp_zero]

def H := (descend A B α).choose
lemma pH : A.p ≫ H A B α = Z A B α ≫ B.p := (descend A B α).choose_spec.1

/-- mod.cone.homotopic-homology-abelian.proof step 3. Kill the outgoing term. -/
theorem restrict (h : Homotopy α β) :
    A.k ≫ β.f i - A.k ≫ α.f i =
      A.k ≫ h.h i (i-1) (sub_add_cancel i 1) ≫ incoming M i := by
  rw [← Preadditive.comp_sub, h.eqn _ i _ (sub_add_cancel i 1) rfl, Preadditive.comp_add,
    ← Category.assoc A.k (L.d _ _ _), A.zero, zero_comp, add_zero]

/-- mod.cone.homotopic-homology-abelian.proof step 4. Cancel the target kernel. -/
theorem factor (h : Homotopy α β) :
    Z A B β - Z A B α = A.k ≫ h.h i (i-1) (sub_add_cancel i 1) ≫ B.b := by
  apply cancelK B
  rw [Preadditive.sub_comp, Zk, Zk, restrict A α β h, Category.assoc, Category.assoc, B.bk]

/-- mod.cone.homotopic-homology-abelian.proof step 5. Kill boundaries and cancel p. -/
theorem cohomology (h : Homotopy α β) : H A B α = H A B β := by
  apply cancelP A
  rw [pH, pH]
  symm
  apply sub_eq_zero.mp
  rw [← Preadditive.sub_comp, factor A B α β h, Category.assoc, Category.assoc,
    B.quot.1, comp_zero, comp_zero]

/-- mod.cone.homotopic-homology-abelian.proof, quotient comparison. Cancel e
in every test, then transport the whole universal property in both directions. -/
theorem same_cokernel {X Y T : C} (b : X ⟶ T) (e : X ⟶ Y) [Epi e]
    (m : Y ⟶ T) (he : b = e ≫ m) :
    (∀ {W : C} (g : T ⟶ W), b ≫ g = 0 ↔ m ≫ g = 0) ∧
    ∀ {D : C} (p : T ⟶ D), IsQuotient b p ↔ IsQuotient m p := by
  have test {W : C} (g : T ⟶ W) : b ≫ g = 0 ↔ m ≫ g = 0 := by
    rw [he, Category.assoc]
    exact ⟨fun h => (cancel_epi e).mp (h.trans comp_zero.symm),
      fun h => by rw [h, comp_zero]⟩
  refine ⟨test, fun p => ?_⟩
  simp only [IsQuotient, test]

/-- mod.cone.homotopic-homology-abelian.proof. Two choices of quotient agree
by a unique isomorphism commuting with the projections. -/
theorem quotient_iso {X T D E : C} {b : X ⟶ T} {p : T ⟶ D} {q : T ⟶ E}
    (hp : IsQuotient b p) (hq : IsQuotient b q) :
    ∃! t : D ≅ E, p ≫ t.hom = q := by
  obtain ⟨f, hf, unique⟩ := hp.2 q hq.1
  obtain ⟨g, hg, _⟩ := hq.2 p hp.1
  have fg : f ≫ g = 𝟙 D := (hp.2 p hp.1).unique
    (by rw [← Category.assoc, hf, hg]) (Category.comp_id p)
  have gf : g ≫ f = 𝟙 E := (hq.2 q hq.1).unique
    (by rw [← Category.assoc, hg, hf]) (Category.comp_id q)
  exact ⟨⟨f, g, fg, gf⟩, hf, fun t ht => Iso.ext (unique t.hom ht)⟩

/-- mod.cone.homotopic-homology-abelian steps 1–5 for any choices at degree i. -/
theorem homotopic_cohomology :
    ((∃! z, z ≫ B.k = A.k ≫ α.f i) ∧ (∃! t, A.p ≫ t = Z A B α ≫ B.p)) ∧
    ((∃! z, z ≫ B.k = A.k ≫ β.f i) ∧ (∃! t, A.p ≫ t = Z A B β ≫ B.p)) ∧
    (∀ h : Homotopy α β,
      Z A B β - Z A B α = A.k ≫ h.h i (i-1) (sub_add_cancel i 1) ≫ B.b) ∧
    (Nonempty (Homotopy α β) → H A B α = H A B β) :=
  ⟨⟨cycles A B α, descend A B α⟩, ⟨cycles A B β, descend A B β⟩,
    factor A B α β, fun ⟨h⟩ => cohomology A B α β h⟩

end Arche.Lessons.Category.HomotopicCohomology
