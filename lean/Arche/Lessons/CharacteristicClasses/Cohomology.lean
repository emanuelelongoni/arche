import Arche.Lessons.CharacteristicClasses.Cup

/-! top.singular.cohomology.proof: the rules of the product for the connecting maps (Step 5), and
the certificate, which collects the parts (a) to (e). -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Arche.Lessons.CharacteristicClasses.Cohomology
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative Arche.Lessons.CharacteristicClasses.Cup
universe u v w

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
variable {A B : Set X} {p q r n m : ℕ}

/-! ### The product of a relative and an absolute cochain -/
lemma goodL : Good (within R A) (within R (∅ : Set X)) (within R A) := fun h f g =>
  fam_van fun σ hσ => by
    rw [Finsupp.linearCombination_single,one_smul,cupf,ev_in f fun t => hσ _,zero_mul]

/-- The product `C^p(X,A) × C^q(X) → C^{p+q}(X,A)`; for `A = ∅` the product of cochains on `X`. -/
abbrev mul (h : p + q = n) (f : (CC R X A).M (p+1)) (g : (CC R X ∅).M (q+1)) : (CC R X A).M (n+1) :=
  cup goodL h f g

/-- The constant function `1` of degree `0`. -/
def unit (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] : (CC R X ∅).M 1 :=
  coc ∅ (fun _ => 1) fun _ hσ => (hσ (corner 0)).elim

lemma mul_unit (h : p + 0 = p) (f : (CC R X A).M (p+1)) : mul h f (unit R X) = f :=
  cc_ext fun σ => by
    rw [ev_cup,unit,ev_coc,mul_one,show fst h = id from rfl,sub,vert_id,ContinuousMap.comp_id]
lemma unit_mul (h : 0 + p = p) (f : (CC R X ∅).M (p+1)) : mul h (unit R X) f = f :=
  cc_ext fun σ => by
    rw [ev_cup,unit,ev_coc,one_mul,show lst h = id from funext fun i => Fin.ext (Nat.zero_add _),
      sub,vert_id,ContinuousMap.comp_id]
lemma mul_assoc' {k l : ℕ} (h₁ : p + q = k) (h₂ : k + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
    (f : (CC R X A).M (p+1)) (g : (CC R X ∅).M (q+1)) (g' : (CC R X ∅).M (r+1)) :
    mul h₂ (mul h₁ f g) g' = mul h₄ f (mul h₃ g g') := cc_ext fun σ => by
  simp only [ev_cup,Cup.sub_sub,mul_assoc]
  have e₁ : fst h₂ ∘ fst h₁ = fst h₄ := rfl
  have e₂ : fst h₂ ∘ lst h₁ = lst h₄ ∘ fst h₃ := rfl
  have e₃ : lst h₂ = lst h₄ ∘ lst h₃ := funext fun i => Fin.ext (by
    simp only [comp_apply,lst]; omega)
  rw [e₁,e₂,e₃]
/-- `φ^*(f ∪ g) = φ^*f ∪ φ^*g` for cochains. -/
lemma pull_mul (h : p + q = n) {φ : C(X,Y)} {B : Set Y} (i : Into (push R φ) (within R A) (within R B))
    (i₀ : Into (push R φ) (within R (∅ : Set X)) (within R ∅))
    (f : (CC R Y B).M (p+1)) (g : (CC R Y ∅).M (q+1)) :
    (chmap (push R φ) i).f _ (mul h f g) = mul h ((chmap (push R φ) i).f _ f)
      ((chmap (push R φ) i₀).f _ g) := cc_ext fun σ => by
  rw [ev_push,ev_cup,ev_cup,ev_push,ev_push]; rfl
/-- `δ(f ∪ g) = δf ∪ g` for a cocycle `g`. -/
lemma δ_mul (h : p + q = n) (h' : p + 1 + q = n + 1) (f : (CC R X A).M (p+1)) {g : (CC R X ∅).M (q+1)}
    (hg : (CC R X ∅).δ _ g = 0) : (CC R X A).δ _ (mul h f g) = mul h' ((CC R X A).δ _ f) g := by
  rw [mul,leibniz goodL h h' (by omega),hg]
  exact cc_ext fun σ => by simp [ev_cup]
/-- The class of `f ∪ g` is the product of the classes. -/
lemma prod_mul (hA : IsOpen A) (hD : A = A ∪ ∅) (h : p + q = n) {f : (CC R X A).M (p+1)}
    {g : (CC R X ∅).M (q+1)} (hf : (CC R X A).δ _ f = 0) (hg : (CC R X ∅).δ _ g = 0) :
    prod hA isOpen_empty hD h (cl hf) (cl hg) = cl (cup_coc goodL h hf hg) :=
  prod_cl _ _ _ _ hf hg _ fun σ => ev_cup _ _ _ _ σ

/-- The restriction to a subset. -/
abbrev rest (R : Type v) [CommRing R] (S : Set X) (n : ℕ) : HC R X ∅ n →ₗ[R] HC R S ∅ n :=
  pull R (val S) (Set.mapsTo_empty _ _) n
/-- The restriction from `(X,B)` to `(A,B)`. -/
abbrev restP (R : Type v) [CommRing R] (A B : Set X) (n : ℕ) :
    HC R X B n →ₗ[R] HC R A (val A ⁻¹' B) n := pull R (val A) (fun _ h => h) n
/-- The map `H^n(X,A) → H^n(X,B)` for `B ⊆ A`. -/
abbrev widen (R : Type v) [CommRing R] (h : B ⊆ A) (n : ℕ) : HC R X A n →ₗ[R] HC R X B n :=
  pull R (ContinuousMap.id X) (fun _ g => h g) n
lemma ev_wider (h : B ⊆ A) {k} (f : (CC R X A).M k) (σ) : ev ((wider h).f k f) σ = ev f σ := rfl
lemma widen_eq (h : B ⊆ A) (n : ℕ) : widen R h n = hm (wider h) (n+1) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,hz,rfl⟩ := Cochains.rep x
  exact cl_ev (hm_coc (chmap (push R (ContinuousMap.id X)) (push_into _ fun _ g => h g)) hz)
    (hm_coc (wider h) hz) fun σ => ev_push (ContinuousMap.id X) (push_into _ fun _ g => h g) z σ

lemma rest_cl {S : Set X} {g : (CC R X ∅).M (q+1)} (hg : (CC R X ∅).δ _ g = 0) :
    rest R S q (cl hg) = cl (hm_coc (res R S) hg) := rfl

lemma un (S : Set X) : S = S ∪ ∅ := (Set.union_empty S).symm

/-- Parts (c) and (d) for the sequence of `B ⊆ A ⊆ X`. -/
theorem triple (h : B ⊆ A) : ∃ D : ∀ n, HC R A (val A ⁻¹' B) n →ₗ[R] HC R X A (n+1),
    Injective (widen R h 0) ∧ (∀ n, Exact (widen R h n) (restP R A B n)) ∧
    (∀ n, Exact (restP R A B n) (D n)) ∧ (∀ n, Exact (D n) (widen R h (n+1))) ∧
    ∀ (hA : IsOpen A) (hB : IsOpen B) {n q m : ℕ} (l : n + q = m) (l' : n + 1 + q = m + 1)
      (x : HC R A (val A ⁻¹' B) n) (y : HC R X ∅ q),
      D m (prod (hB.preimage (val A).continuous) isOpen_empty (un _) l x (rest R A q y)) =
        prod hA isOpen_empty (un A) l' (D n x) y := by
  obtain ⟨D,rule,e₁,e₂,e₃,i⟩ := sequence (R := R) h
  refine ⟨D,by rw [widen_eq]; exact i,fun n => by rw [widen_eq]; exact e₁ n,e₂,
    fun n => by rw [widen_eq]; exact e₃ n,fun hA hB n q m l l' x y => ?_⟩
  obtain ⟨c,hc,rfl⟩ := Cochains.rep x
  obtain ⟨g,hg,rfl⟩ := Cochains.rep y
  -- `f` extends `c` to `X`, and `w = δf`
  obtain ⟨f,w,rfl,e,hw⟩ := (short_triple (R := R) h).pull (n+1) c hc
  rw [rule n f w hc hw e,prod_mul hA (un A) l' hw hg,rest_cl,prod_mul _ (un _) l hc]
  have e' := pull_mul (R := R) l (push_into (A := val A ⁻¹' B) (B := B) (val A) fun _ h => h)
    (push_into (val A) (Set.mapsTo_empty _ _)) f g
  rw [cl_congr _ (by rw [e']; exact cup_coc goodL l hc (hm_coc _ hg)) e'.symm]
  refine rule m (mul l f g) (mul l' w g) _ (cup_coc goodL l' hw hg) ?_
  rw [δ_mul l l' f hg,← e]
  exact cc_ext fun σ => by
    rw [ev_wider,ev_cup]
    exact (ev_cup goodL l' ((wider h).f _ w) g σ).symm

/-- Parts (c) and (d) for the sequence of Mayer and Vietoris. -/
theorem union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = Set.univ) :
    ∃ D : ∀ n, HC R ↥(U ∩ V) ∅ n →ₗ[R] HC R X ∅ (n+1),
      Injective (toBoth R U V 0) ∧ (∀ n, Exact (toBoth R U V n) (minus R U V n)) ∧
      (∀ n, Exact (minus R U V n) (D n)) ∧ (∀ n, Exact (D n) (toBoth R U V (n+1))) ∧
      ∀ {n q m : ℕ} (l : n + q = m) (l' : n + 1 + q = m + 1) (x : HC R ↥(U ∩ V) ∅ n) (y : HC R X ∅ q),
        D m (prod isOpen_empty isOpen_empty (un _) l x (rest R (U ∩ V) q y)) =
          prod isOpen_empty isOpen_empty (un _) l' (D n x) y := by
  obtain ⟨D,rule,e₁,e₂,e₃,i⟩ := mayerVietoris (R := R) hU hV h
  refine ⟨D,i,e₁,e₂,e₃,fun {n q m} l l' x y => ?_⟩
  obtain ⟨c,hc,rfl⟩ := Cochains.rep x
  obtain ⟨g,hg,rfl⟩ := Cochains.rep y
  obtain ⟨a,b,w,hw,ht⟩ := exists_lifts hU hV h n c hc
  obtain ⟨t,t₁,t₂⟩ := id ht
  rw [rule n c a b w hc hw ht,prod_mul _ (un _) l' hw hg,rest_cl,prod_mul _ (un _) l hc]
  refine rule m _ (mul l a ((res R U).f _ g)) (mul l b ((res R V).f _ g)) (mul l' w g) _ _ ⟨?_,?_,?_⟩
  · rw [← t]
    refine cc_ext fun σ => ?_
    have ev_sub {Q : Sub (Sing R ↥(U ∩ V))} {k} (f g : (Ch (Sing R ↥(U ∩ V)) Q).M k) (σ) :
        ev (f - g) σ = ev f σ - ev g σ := rfl
    simp only [ev_sub,ev_push,ev_cup,sub_mul]
    rfl
  · rw [δ_mul l l' a (hm_coc (res R U) hg),← t₁]
    exact pull_mul l' _ _ w g
  · rw [δ_mul l l' b (hm_coc (res R V) hg),← t₂]
    exact pull_mul l' _ _ w g

/-- top.singular.cohomology.proof. `HC R X A n` is `H^n(X,A)` with coefficients in `R`, `CC R X A`
the complex of cochains with the degree `n` at the index `n+1`, `mul` the product of cochains and
`prod` the product of classes. -/
theorem certificate (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X] :
    -- (a) the rules for cochains
    (∀ {p q n : ℕ} (h : p + q = n) (h₁ : p + 1 + q = n + 1) (h₂ : p + (q + 1) = n + 1)
      (f : (CC R X ∅).M (p+1)) (g : (CC R X ∅).M (q+1)),
      (CC R X ∅).δ _ (mul h f g) =
        mul h₁ ((CC R X ∅).δ _ f) g + (-1 : R)^p • mul h₂ f ((CC R X ∅).δ _ g)) ∧
    (∀ (Y : Type w) [TopologicalSpace Y] (φ : C(X,Y)) (i : Into (push R φ) (within R ∅) (within R ∅))
      {p q n : ℕ} (h : p + q = n) (f : (CC R Y ∅).M (p+1)) (g : (CC R Y ∅).M (q+1)),
      (chmap (push R φ) i).f _ (mul h f g) =
        mul h ((chmap (push R φ) i).f _ f) ((chmap (push R φ) i).f _ g)) ∧
    (∀ {p q r k l n : ℕ} (h₁ : p + q = k) (h₂ : k + r = n) (h₃ : q + r = l) (h₄ : p + l = n)
      (f : (CC R X ∅).M (p+1)) (g : (CC R X ∅).M (q+1)) (g' : (CC R X ∅).M (r+1)),
      mul h₂ (mul h₁ f g) g' = mul h₄ f (mul h₃ g g')) ∧
    (∀ p (f : (CC R X ∅).M (p+1)), mul (add_zero p) f (unit R X) = f ∧
      mul (zero_add p) (unit R X) f = f) ∧
    -- (a) the product of classes for open sets; (b) its commutativity
    (∀ (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) {p q n : ℕ} (h : p + q = n) (h' : q + p = n),
      (∀ (f : (CC R X A).M (p+1)) (g : (CC R X B).M (q+1)) (w : (CC R X (A ∪ B)).M (n+1))
          (hf : (CC R X A).δ _ f = 0) (hg : (CC R X B).δ _ g = 0) (hw : (CC R X (A ∪ B)).δ _ w = 0),
        (∀ σ, ev w σ = ev f (sub σ (fst h)) * ev g (sub σ (lst h))) →
          prod hA hB rfl h (cl hf) (cl hg) = cl hw) ∧
      (∀ (x : HC R X A p) (y : HC R X B q) (z : HC R X (A ∪ B) n), prod hA hB rfl h x y = z ↔
        hm (chmap (Hom.id _) (into_join rfl)) (n+1) z = cupJ h x y) ∧
      ∀ (x : HC R X A p) (y : HC R X B q), prod hB hA (Set.union_comm A B) h' y x =
        (-1 : R)^(p*q) • prod hA hB rfl h x y) ∧
    -- (c) homotopy invariance, the sequence of a triple with (d), excision, Mayer and Vietoris with (d)
    (∀ (Y : Type w) [TopologicalSpace Y] (A : Set X) (B : Set Y) (f g : C(X,Y))
      (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (F : f.Homotopy g),
      (∀ t, ∀ a ∈ A, F (t,a) ∈ B) → ∀ n, pull R f hf n = pull R g hg n) ∧
    (∀ (A B : Set X) (h : B ⊆ A), ∃ D : ∀ n, HC R A (val A ⁻¹' B) n →ₗ[R] HC R X A (n+1),
      Injective (widen R h 0) ∧ (∀ n, Exact (widen R h n) (restP R A B n)) ∧
      (∀ n, Exact (restP R A B n) (D n)) ∧ (∀ n, Exact (D n) (widen R h (n+1))) ∧
      ∀ (hA : IsOpen A) (hB : IsOpen B) {n q m : ℕ} (l : n + q = m) (l' : n + 1 + q = m + 1)
        (x : HC R A (val A ⁻¹' B) n) (y : HC R X ∅ q),
        D m (prod (hB.preimage (val A).continuous) isOpen_empty (un _) l x (rest R A q y)) =
          prod hA isOpen_empty (un A) l' (D n x) y) ∧
    (∀ (Z A : Set X), closure Z ⊆ interior A → ∀ n,
      Bijective (pull R (val Zᶜ) (A := val Zᶜ ⁻¹' A) (B := A) (fun _ h => h) n)) ∧
    (∀ (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
      ∃ D : ∀ n, HC R ↥(U ∩ V) ∅ n →ₗ[R] HC R X ∅ (n+1),
        Injective (toBoth R U V 0) ∧ (∀ n, Exact (toBoth R U V n) (minus R U V n)) ∧
        (∀ n, Exact (minus R U V n) (D n)) ∧ (∀ n, Exact (D n) (toBoth R U V (n+1))) ∧
        ∀ {n q m : ℕ} (l : n + q = m) (l' : n + 1 + q = m + 1) (x : HC R ↥(U ∩ V) ∅ n)
          (y : HC R X ∅ q),
          D m (prod isOpen_empty isOpen_empty (un _) l x (rest R (U ∩ V) q y)) =
            prod isOpen_empty isOpen_empty (un _) l' (D n x) y) ∧
    -- (e) a point and the pair of `ℝᵐ` and the complement of `0`
    (∀ [Unique X], Nonempty (HC R X ∅ 0 ≃ₗ[R] R) ∧ ∀ n (x : HC R X ∅ (n+1)), x = 0) ∧
    ∀ m, Nonempty (HC R (EuclideanSpace ℝ (Fin m)) {0}ᶜ m ≃ₗ[R] R) ∧
      ∀ n, n ≠ m → ∀ x : HC R (EuclideanSpace ℝ (Fin m)) {0}ᶜ n, x = 0 :=
  ⟨fun h h₁ h₂ f g => leibniz goodL h h₁ h₂ f g,fun Y _ φ i {p q n} h f g => pull_mul h i i f g,
    fun h₁ h₂ h₃ h₄ => mul_assoc' h₁ h₂ h₃ h₄,fun p f => ⟨mul_unit _ f,unit_mul _ f⟩,
    fun A B hA hB {p q n} h h' => ⟨fun f g w hf hg hw e => prod_cl hA hB rfl h hf hg hw e,
      prod_iff hA hB rfl h,prod_comm hA hB rfl h h' _⟩,
    fun Y _ A B f g hf hg F hF n => homotopic F hF hf hg n,fun A B h => triple h,
    fun Z A h n => excision h n,fun U V hU hV h => union hU hV h,
    ⟨⟨point.1.choose⟩,point.2⟩,euclid R⟩
end Arche.Lessons.CharacteristicClasses.Cohomology
