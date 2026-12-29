import Mathlib

/-!
Certificates for the claims of the reading "How does a submodule lie in a free module?"
(`dev.mod.grid.boxes.two-moves`) and of its drills.
-/

namespace Arche.Lessons.Claims.PidB4

open Submodule

/-! ## The function that sees most -/

section Best

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {F : Type*} [AddCommGroup F] [Module R F]

/-- The number of prime factors of `a`. -/
noncomputable def primeCount (a : R) : ℕ :=
  letI := Classical.decEq R
  (UniqueFactorizationMonoid.factors a).card

theorem dvd_of_primeCount_le (a d : R) (ha : a ≠ 0) (hda : d ∣ a)
    (h : primeCount a ≤ primeCount d) : a ∣ d := by
  classical
  obtain ⟨c, hc⟩ := hda
  have hd : d ≠ 0 := fun h0 => ha (by rw [hc, h0, zero_mul])
  have hc0 : c ≠ 0 := fun h0 => ha (by rw [hc, h0, mul_zero])
  have hadd : primeCount a = primeCount d + primeCount c := by
    unfold primeCount
    rw [hc, Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul hd hc0),
      Multiset.card_add]
  have h0 : primeCount c = 0 := by omega
  have hu : IsUnit c := by
    have hp := UniqueFactorizationMonoid.factors_prod hc0
    unfold primeCount at h0
    rw [Multiset.card_eq_zero] at h0
    rw [h0, Multiset.prod_zero] at hp
    exact hp.isUnit isUnit_one
  rw [hc]
  exact (associated_mul_unit_left d c hu).dvd

/-- `f` is a function for which the generator `a` of `f(N)` has the fewest prime factors. -/
def IsBest (N : Submodule R F) (f : F →ₗ[R] R) (a : R) : Prop :=
  N.map f = span R {a} ∧ N.map f ≠ ⊥ ∧
    ∀ (g : F →ₗ[R] R) (b : R), N.map g = span R {b} → N.map g ≠ ⊥ → primeCount a ≤ primeCount b

/-- Claim `m4`. -/
theorem m4 [Module.Free R F] [Module.Finite R F] (N : Submodule R F) (hN : N ≠ ⊥)
    (f : F →ₗ[R] R) (a : R) (hf : IsBest N f a) (x : F) (hx : x ∈ N) (hfx : f x = a) :
    ∃ y : F, x = a • y ∧ f y = 1 ∧
      IsCompl (span R {y}) (LinearMap.ker f) ∧
      N = span R {a • y} ⊔ (N ⊓ LinearMap.ker f) ∧
      Disjoint (span R {a • y}) (N ⊓ LinearMap.ker f) ∧
      ∀ (g : F →ₗ[R] R), ∀ z ∈ N, a ∣ g z := by
  obtain ⟨hmap, hne, hmin⟩ := hf
  have ha : a ≠ 0 := by
    intro h
    apply hne
    rw [hmap, h]
    simp
  -- any function whose ideal on N contains a divisor of a is divisible by a
  have key : ∀ (h : F →ₗ[R] R) (d : R), d ∣ a → d ∈ N.map h → a ∣ d := by
    intro h d hda hd
    have hd0 : d ≠ 0 := fun h0 => ha (by rw [h0] at hda; exact zero_dvd_iff.mp hda)
    obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal (N.map h)).principal
    have hbd : b ∣ d := by
      rw [hb] at hd
      exact Ideal.mem_span_singleton.mp hd
    have hbot : N.map h ≠ ⊥ := by
      intro h0
      rw [h0, mem_bot] at hd
      exact hd0 hd
    have h1 : primeCount a ≤ primeCount b := hmin h b hb hbot
    have h2 : a ∣ b := dvd_of_primeCount_le a b ha (hbd.trans hda) h1
    exact h2.trans hbd
  have val : ∀ g : F →ₗ[R] R, a ∣ g x := by
    intro g
    classical
    let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
    have hsp : span R ({a, g x} : Set R) = span R {GCDMonoid.gcd a (g x)} :=
      span_gcd a (g x) |>.symm
    have hmem : GCDMonoid.gcd a (g x) ∈ span R ({a, g x} : Set R) := by
      rw [hsp]; exact mem_span_singleton_self _
    obtain ⟨u, v, huv⟩ := mem_span_pair.mp hmem
    have hd : GCDMonoid.gcd a (g x) ∈ N.map (u • f + v • g) := by
      refine ⟨x, hx, ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, hfx]
      exact huv
    exact (key _ _ (GCDMonoid.gcd_dvd_left _ _) hd).trans (GCDMonoid.gcd_dvd_right _ _)
  let bs := Module.Free.chooseBasis R F
  have hcoord : ∀ i, a ∣ bs.repr x i := fun i => val (bs.coord i)
  choose c hc using hcoord
  classical
  let y : F := ∑ i, c i • bs i
  have hxy : x = a • y := by
    conv_lhs => rw [← bs.sum_repr x]
    simp only [y, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i]
  have hfy : f y = 1 := by
    have h1 : a * f y = a * 1 := by
      rw [mul_one, ← smul_eq_mul, ← map_smul, ← hxy, hfx]
    exact mul_left_cancel₀ ha h1
  have hvalN : ∀ z ∈ N, a ∣ f z := by
    intro z hz
    have : f z ∈ N.map f := mem_map_of_mem hz
    rw [hmap] at this
    exact Ideal.mem_span_singleton.mp this
  have hzero : ∀ r : R, r • y ∈ LinearMap.ker f → r = 0 := by
    intro r hr
    simpa [hfy] using hr
  refine ⟨y, hxy, hfy, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [disjoint_def]
    intro z hz hk
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hz
    rw [hzero r hk, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    rw [mem_sup]
    refine ⟨f z • y, mem_span_singleton.mpr ⟨_, rfl⟩, z - f z • y, ?_, by abel⟩
    simp [hfy]
  · apply le_antisymm
    · intro z hz
      obtain ⟨r, hr⟩ := hvalN z hz
      have h1 : f z • y ∈ span R {a • y} := by
        rw [mem_span_singleton]
        exact ⟨r, by rw [smul_smul, hr, mul_comm]⟩
      have h2 : f z • y ∈ N := by
        rw [hr, mul_comm, mul_smul, ← hxy]; exact N.smul_mem r hx
      rw [mem_sup]
      refine ⟨f z • y, h1, z - f z • y, ⟨N.sub_mem hz h2, ?_⟩, by abel⟩
      simp [hfy]
    · refine sup_le ?_ inf_le_left
      rw [span_le, Set.singleton_subset_iff, ← hxy]
      exact hx
  · rw [disjoint_def]
    intro z hz hk
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hz
    have : (r * a) • y ∈ LinearMap.ker f := by rw [mul_smul]; exact hk.2
    rw [smul_smul, hzero _ this, zero_smul]
  · intro g z hz
    obtain ⟨r, hr⟩ := hvalN z hz
    set z' := z - r • x with hz'
    have hz'N : z' ∈ N := N.sub_mem hz (N.smul_mem r hx)
    have hfz' : f z' = 0 := by
      rw [hz', map_sub, map_smul, hfx, hr, smul_eq_mul, mul_comm, sub_self]
    have hgz' : a ∣ g z' := by
      let g' := g - g y • f
      have hg'y : g' y = 0 := by simp [g', hfy]
      have hg'z : g' z' = g z' := by simp [g', hfz']
      have hsum : (f + g') x = a := by
        rw [LinearMap.add_apply, hfx]
        conv_lhs => arg 2; rw [hxy, map_smul, hg'y, smul_zero]
        rw [add_zero]
      have hA : a ∈ N.map (f + g') := ⟨x, hx, hsum⟩
      obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal (N.map (f + g'))).principal
      have hba : b ∣ a := by
        rw [hb] at hA
        exact Ideal.mem_span_singleton.mp hA
      have hbmem : b ∈ N.map (f + g') := by rw [hb]; exact mem_span_singleton_self b
      have hab : a ∣ b := key _ _ hba hbmem
      have : (f + g') z' ∈ N.map (f + g') := mem_map_of_mem hz'N
      rw [hb] at this
      have := hab.trans (Ideal.mem_span_singleton.mp this)
      rwa [LinearMap.add_apply, hfz', zero_add, hg'z] at this
    have : g z = r * g x + g z' := by
      rw [hz', map_sub, map_smul, smul_eq_mul]; ring
    rw [this]
    exact dvd_add ((val g).mul_left r) hgz'

/-- A best function exists (and with it an `x`), so the hypotheses of `m4` can hold. -/
theorem exists_best [Module.Free R F] [Module.Finite R F] (N : Submodule R F) (hN : N ≠ ⊥) :
    ∃ (f : F →ₗ[R] R) (a : R) (x : F), IsBest N f a ∧ x ∈ N ∧ f x = a := by
  classical
  have hex : ∃ n : ℕ, ∃ (f : F →ₗ[R] R) (a : R), N.map f = span R {a} ∧ N.map f ≠ ⊥ ∧
      primeCount a = n := by
    obtain ⟨z, hz, hz0⟩ := N.ne_bot_iff.mp hN
    let bs := Module.Free.chooseBasis R F
    have : ∃ i, bs.repr z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz0 (bs.ext_elem fun i => by simp [h i])
    obtain ⟨i, hi⟩ := this
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (N.map (bs.coord i))).principal
    refine ⟨_, bs.coord i, a, ha, ?_, rfl⟩
    intro h0
    have : bs.coord i z ∈ N.map (bs.coord i) := mem_map_of_mem hz
    rw [h0, mem_bot] at this
    exact hi this
  obtain ⟨f, a, h1, h2, h3⟩ := Nat.find_spec hex
  have hxa : a ∈ N.map f := by rw [h1]; exact mem_span_singleton_self a
  obtain ⟨x, hx, hfx⟩ := hxa
  refine ⟨f, a, x, ⟨h1, h2, fun g b hg hg0 => ?_⟩, hx, hfx⟩
  rw [h3]
  exact Nat.find_min' hex ⟨g, b, hg, hg0, rfl⟩

end Best

/-! ## Quotients by a fitting basis -/

/-- Claim `m5`. -/
theorem m5 {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F] {n r : ℕ} (hr : r ≤ n)
    (y : Module.Basis (Fin n) R F) (a : Fin r → R) :
    Nonempty ((F ⧸ span R (Set.range fun i : Fin r => a i • y (Fin.castLE hr i))) ≃ₗ[R]
      ((Π i : Fin r, R ⧸ Ideal.span {a i}) × (Fin (n - r) → R))) := by
  classical
  let σ : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have hσ : ∀ i, σ (Sum.inl i) = Fin.castLE hr i := fun i => by
    apply Fin.ext; simp [σ]
  let e : F ≃ₗ[R] (Fin r ⊕ Fin (n - r) → R) := (y.reindex σ.symm).equivFun
  let I : Fin r ⊕ Fin (n - r) → Ideal R := Sum.elim (fun i => Ideal.span {a i}) (fun _ => ⊥)
  have he : ∀ i : Fin r, e (a i • y (Fin.castLE hr i)) = Pi.single (Sum.inl i) (a i) := by
    intro i
    have : y (Fin.castLE hr i) = (y.reindex σ.symm) (Sum.inl i) := by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, hσ]
    rw [this, map_smul]
    ext k
    by_cases h : k = Sum.inl i
    · subst h; simp [e]
    · simp [e, h, Ne.symm h]
  have hmap : (span R (Set.range fun i : Fin r => a i • y (Fin.castLE hr i))).map (e : F →ₗ[R] _)
      = Submodule.pi Set.univ I := by
    rw [map_span]
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simp only [LinearEquiv.coe_toLinearMap, he, SetLike.mem_coe, mem_pi, Set.mem_univ, forall_const]
      intro k
      by_cases h : k = Sum.inl i
      · subst h
        rw [Pi.single_eq_same]
        exact Ideal.mem_span_singleton_self _
      · rw [Pi.single_eq_of_ne h]; exact zero_mem _
    · intro z hz
      simp only [mem_pi, Set.mem_univ, forall_const] at hz
      rw [← Finset.univ_sum_single z]
      refine sum_mem fun k _ => ?_
      rcases k with i | k
      · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hz (Sum.inl i))
        have : Pi.single (Sum.inl i) (z (Sum.inl i)) = c • e (a i • y (Fin.castLE hr i)) := by
          rw [he, ← Pi.single_smul, smul_eq_mul, hc]
        rw [this]
        exact smul_mem _ _ (subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
      · have : z (Sum.inr k) = 0 := by simpa [I] using hz (Sum.inr k)
        rw [this, Pi.single_zero]; exact zero_mem _
  have e1 : (F ⧸ span R (Set.range fun i : Fin r => a i • y (Fin.castLE hr i))) ≃ₗ[R]
      ((Fin r ⊕ Fin (n - r) → R) ⧸ Submodule.pi Set.univ I) :=
    Submodule.Quotient.equiv (span R (Set.range fun i : Fin r => a i • y (Fin.castLE hr i)))
      (Submodule.pi Set.univ I) e hmap
  have e2 : ((Fin r ⊕ Fin (n - r) → R) ⧸ Submodule.pi Set.univ I) ≃ₗ[R]
      (Π k, R ⧸ I k) := Submodule.quotientPi I
  have e3 : (Π k, R ⧸ I k) ≃ₗ[R]
      ((Π i : Fin r, R ⧸ I (Sum.inl i)) × (Π i : Fin (n - r), R ⧸ I (Sum.inr i))) :=
    LinearEquiv.sumPiEquivProdPi R _ _ fun k => (R ⧸ I k)
  have e4 : (Π i : Fin (n - r), R ⧸ I (Sum.inr i)) ≃ₗ[R] (Fin (n - r) → R) :=
    LinearEquiv.piCongrRight fun _ => Submodule.quotEquivOfEqBot ⊥ rfl
  exact ⟨e1.trans (e2.trans (e3.trans (LinearEquiv.prodCongr (LinearEquiv.refl R _) e4)))⟩

/-! ## The dimensions that one can count -/

section Count

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- `p^j M`. -/
def pow (p : R) (j : ℕ) : Submodule R M := LinearMap.range (LinearMap.lsmul R M (p ^ j))

/-- `p^j M / p^(j+1) M`. -/
abbrev Layer (p : R) (j : ℕ) :=
  ↥(pow R M p j) ⧸ (pow R M p (j + 1)).comap (pow R M p j).subtype

theorem layer_torsion (p : R) (j : ℕ) :
    Module.IsTorsionBySet R (Layer R M p j) (Ideal.span {p} : Set R) := by
  rw [Module.isTorsionBySet_span_singleton_iff]
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    obtain ⟨m, hm⟩ := z.2
    refine ⟨m, ?_⟩
    change p ^ (j + 1) • m = p • (z : M)
    rw [← hm, LinearMap.lsmul_apply, smul_smul, pow_succ']

noncomputable instance (p : R) (j : ℕ) : Module (R ⧸ Ideal.span {p}) (Layer R M p j) :=
  (layer_torsion R M p j).module

end Count

section Dim

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem finrank_layer_one (M : Type*) [AddCommGroup M] [Module R M] (p : R) (hp : Prime p)
    (j : ℕ) (g : M) (hg : ∀ m : M, ∃ r : R, m = r • g)
    (hne : p ^ j • g ∉ pow R M p (j + 1)) :
    Module.finrank (R ⧸ Ideal.span {p}) (Layer R M p j) = 1 := by
  have : (Ideal.span {p}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field _
  let v : ↥(pow R M p j) := ⟨p ^ j • g, g, rfl⟩
  refine finrank_eq_one (Submodule.Quotient.mk v) ?_ ?_
  · rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact hne
  · intro w
    induction w using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨m, hm⟩ := z.2
      obtain ⟨r, hr⟩ := hg m
      refine ⟨Ideal.Quotient.mk _ r, ?_⟩
      change Submodule.Quotient.mk (r • v) = Submodule.Quotient.mk z
      congr 1
      apply Subtype.ext
      change r • p ^ j • g = (z : M)
      rw [← hm, LinearMap.lsmul_apply, hr, smul_comm]

/-- Claim `m6`. -/
theorem m6 (p : R) (hp : Prime p) (j : ℕ) (a : R) (ha : a ≠ 0) :
    (p ^ (j + 1) ∣ a →
      Module.finrank (R ⧸ Ideal.span {p}) (Layer R (R ⧸ Ideal.span {a}) p j) = 1) ∧
    (¬ p ^ (j + 1) ∣ a →
      Subsingleton (Layer R (R ⧸ Ideal.span {a}) p j) ∧
      Module.finrank (R ⧸ Ideal.span {p}) (Layer R (R ⧸ Ideal.span {a}) p j) = 0) ∧
    Module.finrank (R ⧸ Ideal.span {p}) (Layer R R p j) = 1 := by
  have hpj : ¬ p ^ (j + 1) ∣ p ^ j := by
    rw [pow_dvd_pow_iff hp.ne_zero hp.not_unit]; omega
  have hsm : ∀ r s : R, r • (Ideal.Quotient.mk (Ideal.span {a}) s)
      = Ideal.Quotient.mk (Ideal.span {a}) (r * s) := fun _ _ => rfl
  refine ⟨fun hdvd => ?_, fun hndvd => ?_, ?_⟩
  · refine finrank_layer_one _ p hp j (Ideal.Quotient.mk _ 1) ?_ ?_
    · intro m
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
      exact ⟨r, by rw [hsm, mul_one]⟩
    · rintro ⟨m, hm⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [LinearMap.lsmul_apply, hsm, hsm, mul_one, Ideal.Quotient.eq,
        Ideal.mem_span_singleton] at hm
      have h1 : p ^ (j + 1) ∣ p ^ (j + 1) * s - p ^ j := hdvd.trans hm
      have h2 := dvd_sub (dvd_mul_right (p ^ (j + 1)) s) h1
      rw [sub_sub_cancel] at h2
      exact hpj h2
  · have : (Ideal.span {p}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
    let _ : Field (R ⧸ Ideal.span {p}) := Ideal.Quotient.field _
    -- p^j is a combination of a and p^(j+1)
    obtain ⟨i, u, hu, hau⟩ := WfDvdMonoid.max_power_factor ha hp.irreducible
    have hij : i ≤ j := by
      by_contra h
      exact hndvd (hau ▸ (pow_dvd_pow p (by omega : j + 1 ≤ i)).mul_right u)
    have hco : IsCoprime p u := (hp.coprime_iff_not_dvd).mpr hu
    obtain ⟨s, t, hst⟩ := hco
    have hcomb : p ^ j = t * p ^ (j - i) * a + s * p ^ (j + 1) := by
      have h1 : p ^ (j - i) * p ^ i = p ^ j := by rw [← pow_add]; congr 1; omega
      rw [hau, pow_succ, ← h1]
      linear_combination (-(p ^ (j - i) * p ^ i)) * hst
    have hsub : Subsingleton (Layer R (R ⧸ Ideal.span {a}) p j) := by
      rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
      rintro ⟨z, m, hm⟩ _
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective m
      refine ⟨Ideal.Quotient.mk _ (s * c), ?_⟩
      change p ^ (j + 1) • _ = z
      rw [← hm, LinearMap.lsmul_apply, hsm, hsm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-(t * p ^ (j - i) * c), ?_⟩
      linear_combination (-c) * hcomb
    exact ⟨hsub, Module.finrank_zero_of_subsingleton⟩
  · refine finrank_layer_one _ p hp j 1 (fun m => ⟨m, by simp⟩) ?_
    rintro ⟨m, hm⟩
    rw [LinearMap.lsmul_apply, smul_eq_mul, smul_eq_mul, mul_one] at hm
    exact hpj ⟨m, hm.symm⟩

end Dim

/-! ## Fitting axes in the plane -/

abbrev Z2 := ℤ × ℤ

/-- The greatest common divisor of the four coordinates. -/
def content (v w : Z2) : ℕ := Nat.gcd (Int.gcd v.1 v.2) (Int.gcd w.1 w.2)

/-- The determinant. -/
def det (v w : Z2) : ℤ := v.1 * w.2 - v.2 * w.1

/-- There is a basis `y₁ = e (1,0)`, `y₂ = e (0,1)` of `ℤ²` such that `a₁ y₁`, `a₂ y₂`
are a basis of `N`. -/
def Fits (N : AddSubgroup Z2) (a₁ a₂ : ℕ) : Prop :=
  ∃ e : Z2 ≃+ Z2, N = AddSubgroup.closure {e ((a₁ : ℤ), 0), e (0, (a₂ : ℤ))}

theorem mem_pair (u v x : Z2) :
    x ∈ AddSubgroup.closure ({u, v} : Set Z2) ↔ ∃ m n : ℤ, m • u + n • v = x :=
  AddSubgroup.mem_closure_pair

theorem index_eq_det (v w : Z2) (h : det v w ≠ 0) :
    (AddSubgroup.closure ({v, w} : Set Z2)).index = (det v w).natAbs := by
  have hli : LinearIndependent ℤ ![v, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg Prod.fst hst
    have h2 := congrArg Prod.snd hst
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hs : s * det v w = 0 := by unfold det; linear_combination w.2 * h1 - w.1 * h2
    have ht : t * det v w = 0 := by unfold det; linear_combination v.1 * h2 - v.2 * h1
    exact ⟨(mul_eq_zero.mp hs).resolve_right h, (mul_eq_zero.mp ht).resolve_right h⟩
  have hr : Set.range ![v, w] = {v, w} := by
    simp [Matrix.range_cons, Set.pair_comm]
  have hH : (span ℤ (Set.range ![v, w])).toAddSubgroup = AddSubgroup.closure {v, w} := by
    rw [hr, span_int_eq_addSubgroupClosure]
  have key : ∀ (H : AddSubgroup Z2) (bH : Module.Basis (Fin 2) ℤ H),
      (∀ i, ((bH i : Z2)) = ![v, w] i) → H.index = (det v w).natAbs := by
    intro H bH hb
    rw [AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ) H bH]
    congr 1
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp only [Module.Basis.toMatrix_apply, hb]
    simp [det, mul_comm]
  rw [← hH]
  exact key _ (Module.Basis.span hli) fun i => congrArg Subtype.val (Module.Basis.span_apply hli i)

theorem index_fits {N : AddSubgroup Z2} {a b : ℕ} (h : Fits N a b) : N.index = a * b := by
  obtain ⟨e, rfl⟩ := h
  have h1 : AddSubgroup.closure {e ((a : ℤ), 0), e (0, (b : ℤ))}
      = ((AddSubgroup.zmultiples (a : ℤ)).prod (AddSubgroup.zmultiples (b : ℤ))).map
        e.toAddMonoidHom := by
    have h2 : (AddSubgroup.zmultiples (a : ℤ)).prod (AddSubgroup.zmultiples (b : ℤ))
        = AddSubgroup.closure {((a : ℤ), 0), (0, (b : ℤ))} := by
      ext ⟨x, y⟩
      rw [mem_pair, AddSubgroup.mem_prod, AddSubgroup.mem_zmultiples_iff,
        AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
        exact ⟨m, n, by simpa using And.intro hm hn⟩
      · rintro ⟨m, n, h⟩
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_zero, add_zero, zero_add] at h
        exact ⟨⟨m, h.1⟩, ⟨n, h.2⟩⟩
    rw [h2, AddMonoidHom.map_closure, Set.image_pair]
    rfl
  rw [h1]
  change (AddSubgroup.map (e : Z2 →+ Z2) _).index = _
  rw [AddSubgroup.index_map_equiv, AddSubgroup.index_prod, Int.index_zmultiples,
    Int.index_zmultiples, Int.natAbs_natCast, Int.natAbs_natCast]

theorem content_fits {v w : Z2} {a b : ℕ} (hab : a ∣ b)
    (h : Fits (AddSubgroup.closure {v, w}) a b) : content v w = a := by
  obtain ⟨e, he⟩ := h
  have he_smul : ∀ (k : ℤ) (z : Z2), e (k • z) = k • e z := fun k z => map_zsmul e k z
  apply Nat.dvd_antisymm
  · -- content divides a
    set k : ℤ := (content v w : ℤ) with hk
    have hv : ∀ z ∈ AddSubgroup.closure ({v, w} : Set Z2), ∃ t : Z2, z = k • t := by
      intro z hz
      obtain ⟨m, n, rfl⟩ := (mem_pair _ _ _).mp hz
      have d1 : k ∣ v.1 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans
        (Int.gcd_dvd_left _ _)
      have d2 : k ∣ v.2 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans
        (Int.gcd_dvd_right _ _)
      have d3 : k ∣ w.1 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans
        (Int.gcd_dvd_left _ _)
      have d4 : k ∣ w.2 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans
        (Int.gcd_dvd_right _ _)
      obtain ⟨c1, h1⟩ := d1
      obtain ⟨c2, h2⟩ := d2
      obtain ⟨c3, h3⟩ := d3
      obtain ⟨c4, h4⟩ := d4
      refine ⟨(m * c1 + n * c3, m * c2 + n * c4), ?_⟩
      ext <;> simp [h1, h2, h3, h4] <;> ring
    have hmem : e ((a : ℤ), 0) ∈ AddSubgroup.closure ({v, w} : Set Z2) := by
      rw [he]; exact AddSubgroup.subset_closure (by simp)
    obtain ⟨t, ht⟩ := hv _ hmem
    have : ((a : ℤ), (0 : ℤ)) = k • e.symm t := by
      apply e.injective
      rw [he_smul, e.apply_symm_apply, ht]
    have h1 := congrArg Prod.fst this
    simp only [Prod.smul_fst, smul_eq_mul] at h1
    exact Int.natCast_dvd_natCast.mp ⟨_, h1⟩
  · -- a divides all coordinates
    have key : ∀ z ∈ AddSubgroup.closure ({v, w} : Set Z2), (a : ℤ) ∣ z.1 ∧ (a : ℤ) ∣ z.2 := by
      intro z hz
      rw [he] at hz
      obtain ⟨m, n, rfl⟩ := (mem_pair _ _ _).mp hz
      obtain ⟨c, hc⟩ := hab
      have h1 : e ((a : ℤ), 0) = (a : ℤ) • e (1, 0) := by
        rw [← he_smul]; congr 1; simp
      have h2 : e (0, (b : ℤ)) = (a : ℤ) • e (0, (c : ℤ)) := by
        rw [← he_smul]; congr 1; simp [hc]
      rw [h1, h2]
      constructor <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
        exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
          (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have h1 := key v (AddSubgroup.subset_closure (by simp))
    have h2 := key w (AddSubgroup.subset_closure (by simp))
    exact Nat.dvd_gcd (Int.dvd_gcd h1.1 h1.2) (Int.dvd_gcd h2.1 h2.2)

theorem exists_fits (v w : Z2) (hd : det v w ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∣ b ∧ Fits (AddSubgroup.closure {v, w}) a b := by
  set N : Submodule ℤ Z2 := span ℤ {v, w} with hN
  have hNc : N.toAddSubgroup = AddSubgroup.closure {v, w} := span_int_eq_addSubgroupClosure _
  have hmemN : ∀ z, z ∈ N ↔ z ∈ AddSubgroup.closure ({v, w} : Set Z2) := fun z => by
    rw [← hNc]; rfl
  have hNbot : N ≠ ⊥ := by
    intro h
    have hv : v ∈ N := subset_span (by simp)
    rw [h, mem_bot] at hv
    apply hd
    simp [det, hv]
  obtain ⟨f, a, x, hf, hx, hfx⟩ := exists_best N hNbot
  obtain ⟨y, hxy, hfy, -, hdec, -, hdiv⟩ := m4 N hNbot f a hf x hx hfx
  set α := f (1, 0) with hα
  set β := f (0, 1) with hβ
  have hf_apply : ∀ z : Z2, f z = z.1 * α + z.2 * β := by
    intro z
    have : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 : y.1 * α + y.2 * β = 1 := by rw [← hf_apply]; exact hfy
  set u : Z2 := (-β, α) with hu
  have hker : ∀ z : Z2, f z = 0 → z = (y.1 * z.2 - y.2 * z.1) • u := by
    intro z hz
    rw [hf_apply] at hz
    ext
    · simp only [hu, Prod.smul_fst, smul_eq_mul]
      linear_combination (-z.1) * h1 + y.1 * hz
    · simp only [hu, Prod.smul_snd, smul_eq_mul]
      linear_combination (-z.2) * h1 + y.2 * hz
  have hfu : f u = 0 := by rw [hf_apply]; simp only [hu]; ring
  let I : Ideal ℤ := N.comap (LinearMap.toSpanSingleton ℤ Z2 u)
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal I).principal
  have hbu : b • u ∈ N := by
    have : b ∈ I := by rw [hb]; exact mem_span_singleton_self b
    exact this
  have hab : a ∣ b := by
    have d1 := hdiv (LinearMap.fst ℤ ℤ ℤ) _ hbu
    have d2 := hdiv (LinearMap.snd ℤ ℤ ℤ) _ hbu
    simp only [LinearMap.fst_apply, LinearMap.snd_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, hu] at d1 d2
    have : b = y.1 * (b * α) - y.2 * (b * -β) := by linear_combination (-b) * h1
    rw [this]
    exact dvd_sub (d2.mul_left _) (d1.mul_left _)
  -- the change of axes
  let e : Z2 ≃+ Z2 :=
    { toFun := fun m => m.1 • y + m.2 • u
      invFun := fun z => (f z, y.1 * z.2 - y.2 * z.1)
      left_inv := by
        intro m
        refine Prod.ext ?_ ?_
        · change f (m.1 • y + m.2 • u) = m.1
          rw [map_add, map_zsmul, map_zsmul, hfy, hfu]; simp
        · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hu]
          linear_combination m.2 * h1
      right_inv := by
        intro z
        have h2 := hker (z - f z • y) (by rw [map_sub, map_zsmul, hfy]; simp)
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
        have h3 : y.1 * (z.2 - f z * y.2) - y.2 * (z.1 - f z * y.1) = y.1 * z.2 - y.2 * z.1 := by
          ring
        rw [h3] at h2
        change f z • y + (y.1 * z.2 - y.2 * z.1) • u = z
        rw [← h2]; abel
      map_add' := by
        intro m n
        simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  have he1 : ∀ m : ℤ, e (m, 0) = m • y := fun m => by change m • y + (0 : ℤ) • u = _; simp
  have he2 : ∀ m : ℤ, e (0, m) = m • u := fun m => by change (0 : ℤ) • y + m • u = _; simp
  have hcl : AddSubgroup.closure {v, w} = AddSubgroup.closure {a • y, b • u} := by
    apply le_antisymm
    · intro z hz
      rw [← hmemN, hdec, mem_sup] at hz
      obtain ⟨p, hp, q, hq, rfl⟩ := hz
      obtain ⟨m, rfl⟩ := mem_span_singleton.mp hp
      have hq' := hker q hq.2
      have : (y.1 * q.2 - y.2 * q.1) ∈ I := by
        change (y.1 * q.2 - y.2 * q.1) • u ∈ N
        rw [← hq']; exact hq.1
      rw [hb] at this
      obtain ⟨n, hn⟩ := mem_span_singleton.mp this
      refine (mem_pair _ _ _).mpr ⟨m, n, ?_⟩
      rw [hq', ← hn, smul_smul n b, smul_eq_mul]
    · rw [AddSubgroup.closure_le]
      rintro z (rfl | rfl)
      · exact (hmemN _).mp (by rw [← hxy]; exact hx)
      · exact (hmemN _).mp hbu
  have hsign : ∀ (c : ℤ) (z : Z2), ((c.natAbs : ℤ) • z = c • z) ∨ ((c.natAbs : ℤ) • z = -(c • z)) := by
    intro c z
    rcases Int.natAbs_eq c with h | h
    · left; rw [← h]
    · right
      conv_rhs => rw [h]
      rw [neg_smul, neg_neg]
  have hfit : Fits (AddSubgroup.closure {v, w}) a.natAbs b.natAbs := by
    refine ⟨e, ?_⟩
    rw [hcl, he1, he2]
    have : ∀ p q p' q' : Z2, (p' = p ∨ p' = -p) → (q' = q ∨ q' = -q) →
        AddSubgroup.closure {p, q} ≤ AddSubgroup.closure {p', q'} := by
      intro p q p' q' hp hq
      have hp' : p' ∈ AddSubgroup.closure ({p', q'} : Set Z2) := AddSubgroup.subset_closure (by simp)
      have hq' : q' ∈ AddSubgroup.closure ({p', q'} : Set Z2) := AddSubgroup.subset_closure (by simp)
      rw [AddSubgroup.closure_le]
      rintro z (rfl | rfl)
      · rcases hp with h | h
        · rw [h] at hp' ⊢; exact hp'
        · rw [h] at hp' ⊢; simpa using neg_mem hp'
      · rcases hq with h | h
        · rw [h] at hq' ⊢; exact hq'
        · rw [h] at hq' ⊢; simpa using neg_mem hq'
    apply le_antisymm
    · exact this _ _ _ _ (hsign _ _) (hsign _ _)
    · refine this _ _ _ _ ?_ ?_
      · rcases hsign a y with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, neg_neg])
      · rcases hsign b u with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, neg_neg])
  have hidx : a.natAbs * b.natAbs = (det v w).natAbs := by
    rw [← index_fits hfit, index_eq_det v w hd]
  have hpos : 0 < a.natAbs * b.natAbs := by rw [hidx]; exact Int.natAbs_pos.mpr hd
  exact ⟨a.natAbs, b.natAbs, Nat.pos_of_mul_pos_right hpos, Nat.pos_of_mul_pos_left hpos,
    Int.natAbs_dvd_natAbs.mpr hab, hfit⟩

/-- Claim `m2`. -/
theorem m2 (v w : Z2) (hd : det v w ≠ 0) :
    Fits (AddSubgroup.closure {v, w}) (content v w) ((det v w).natAbs / content v w) ∧
      content v w ∣ (det v w).natAbs / content v w ∧
      Nat.card (Z2 ⧸ AddSubgroup.closure ({v, w} : Set Z2)) = (det v w).natAbs ∧
      ∃ e : Z2 ≃+ Z2,
        AddSubgroup.closure {v, w} = AddSubgroup.closure
          {e ((content v w : ℤ), 0), e (0, (((det v w).natAbs / content v w : ℕ) : ℤ))} ∧
        LinearIndependent ℤ
          ![e ((content v w : ℤ), 0), e (0, (((det v w).natAbs / content v w : ℕ) : ℤ))] := by
  obtain ⟨a, b, ha, hb0, hab, hfit⟩ := exists_fits v w hd
  have hc := content_fits hab hfit
  have hidx : a * b = (det v w).natAbs := by rw [← index_fits hfit, index_eq_det v w hd]
  have hb : (det v w).natAbs / a = b := by
    rw [← hidx]; exact Nat.mul_div_cancel_left b ha
  rw [hc, hb]
  refine ⟨hfit, hab, index_eq_det v w hd, ?_⟩
  obtain ⟨e, he⟩ := hfit
  refine ⟨e, he, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h' : e (s • ((a : ℤ), 0) + t • (0, (b : ℤ))) = 0 := by
    rw [map_add, map_zsmul, map_zsmul, h]
  have h0 := e.injective (h'.trans (map_zero e).symm)
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero, mul_eq_zero,
    Int.natCast_eq_zero] at h0
  exact ⟨h0.1.resolve_right ha.ne', h0.2.resolve_right hb0.ne'⟩

/-- Claim `m1`. -/
theorem m1 :
    let N := AddSubgroup.closure ({(3, 1), (1, 2)} : Set Z2)
    N = AddSubgroup.closure {((1 : ℤ), (2 : ℤ)), (5 : ℤ) • ((0 : ℤ), (1 : ℤ))} ∧
      LinearIndependent ℤ ![((1 : ℤ), (2 : ℤ)), (5 : ℤ) • ((0 : ℤ), (1 : ℤ))] ∧
      LinearIndependent ℤ ![((1 : ℤ), (2 : ℤ)), ((0 : ℤ), (1 : ℤ))] ∧
      Submodule.span ℤ {((1 : ℤ), (2 : ℤ)), ((0 : ℤ), (1 : ℤ))} = ⊤ := by
  intro N
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm <;> rw [AddSubgroup.closure_le] <;> rintro z (rfl | rfl) <;>
      refine (mem_pair _ _ _).mpr ?_
    · exact ⟨3, -1, by decide⟩
    · exact ⟨1, 0, by decide⟩
    · exact ⟨0, 1, by decide⟩
    · exact ⟨-1, 3, by decide⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp [Prod.ext_iff] at h
    omega
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp [Prod.ext_iff] at h
    omega
  · rw [eq_top_iff]
    intro z _
    refine mem_span_pair.mpr ⟨z.1, z.2 - 2 * z.1, ?_⟩
    ext <;> simp <;> ring

/-- Claim `m3`. -/
theorem m3 :
    let N := AddSubgroup.closure ({(2, 0), (0, 3)} : Set Z2)
    N = AddSubgroup.closure {((2 : ℤ), (3 : ℤ)), (6 : ℤ) • ((1 : ℤ), (1 : ℤ))} ∧
      LinearIndependent ℤ ![((2 : ℤ), (3 : ℤ)), (6 : ℤ) • ((1 : ℤ), (1 : ℤ))] ∧
      LinearIndependent ℤ ![((2 : ℤ), (3 : ℤ)), ((1 : ℤ), (1 : ℤ))] ∧
      Submodule.span ℤ {((2 : ℤ), (3 : ℤ)), ((1 : ℤ), (1 : ℤ))} = ⊤ := by
  intro N
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm <;> rw [AddSubgroup.closure_le] <;> rintro z (rfl | rfl) <;>
      refine (mem_pair _ _ _).mpr ?_
    · exact ⟨-2, 1, by decide⟩
    · exact ⟨3, -1, by decide⟩
    · exact ⟨1, 1, by decide⟩
    · exact ⟨3, 2, by decide⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp [Prod.ext_iff] at h
    omega
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp [Prod.ext_iff] at h
    omega
  · rw [eq_top_iff]
    intro z _
    refine mem_span_pair.mpr ⟨z.2 - z.1, 3 * z.1 - 2 * z.2, ?_⟩
    ext <;> simp <;> ring

/-! ## Problems -/

/-- All `(±a, ±b)` and `(±b, ±a)`. -/
def moves (a b : ℤ) : Set Z2 :=
  {(a, b), (a, -b), (-a, b), (-a, -b), (b, a), (b, -a), (-b, a), (-b, -a)}

/-- Claim `m7`. -/
theorem m7 (a b : ℕ) (hab : Nat.gcd a b = 1) :
    (Odd (a + b) → AddSubgroup.closure (moves a b) = ⊤) ∧
      (Even (a + b) → ∀ z : Z2, z ∈ AddSubgroup.closure (moves a b) ↔ Even (z.1 + z.2)) := by
  set S := AddSubgroup.closure (moves a b) with hS
  have hmv : ∀ m ∈ moves a b, m ∈ S := fun m hm => AddSubgroup.subset_closure hm
  have m1' : ((a : ℤ), (b : ℤ)) ∈ S := hmv _ (by simp [moves])
  have m2' : ((a : ℤ), -(b : ℤ)) ∈ S := hmv _ (by simp [moves])
  have m3' : ((b : ℤ), (a : ℤ)) ∈ S := hmv _ (by simp [moves])
  have m4' : ((b : ℤ), -(a : ℤ)) ∈ S := hmv _ (by simp [moves])
  have m5' : (-(a : ℤ), (b : ℤ)) ∈ S := hmv _ (by simp [moves])
  have m6' : (-(b : ℤ), (a : ℤ)) ∈ S := hmv _ (by simp [moves])
  have bez : (a : ℤ) * Nat.gcdA a b + b * Nat.gcdB a b = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hab]; rfl
  set s := Nat.gcdA a b
  set t := Nat.gcdB a b
  have h20 : ((2 : ℤ), (0 : ℤ)) ∈ S := by
    have : ((2 : ℤ), (0 : ℤ)) = s • (((a : ℤ), (b : ℤ)) + ((a : ℤ), -(b : ℤ)))
        + t • (((b : ℤ), (a : ℤ)) + ((b : ℤ), -(a : ℤ))) := by
      ext
      · simp; linear_combination (-2) * bez
      · simp
    rw [this]
    exact add_mem (zsmul_mem (add_mem m1' m2') _) (zsmul_mem (add_mem m3' m4') _)
  have h02 : ((0 : ℤ), (2 : ℤ)) ∈ S := by
    have : ((0 : ℤ), (2 : ℤ)) = s • (((b : ℤ), (a : ℤ)) + (-(b : ℤ), (a : ℤ)))
        + t • (((a : ℤ), (b : ℤ)) + (-(a : ℤ), (b : ℤ))) := by
      ext
      · simp
      · simp; linear_combination (-2) * bez
    rw [this]
    exact add_mem (zsmul_mem (add_mem m3' m6') _) (zsmul_mem (add_mem m1' m5') _)
  have heven : ∀ x y : ℤ, (2 : ℤ) ∣ x → (2 : ℤ) ∣ y → ((x, y) : Z2) ∈ S := by
    rintro x y ⟨k, rfl⟩ ⟨l, rfl⟩
    have : ((2 * k, 2 * l) : Z2) = k • ((2 : ℤ), (0 : ℤ)) + l • ((0 : ℤ), (2 : ℤ)) := by
      ext <;> simp [mul_comm]
    rw [this]
    exact add_mem (zsmul_mem h20 _) (zsmul_mem h02 _)
  have hcop : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
    rintro ⟨h1, h2⟩
    have : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (by omega) (by omega)
    rw [hab] at this
    omega
  constructor
  · intro hodd
    rw [Nat.odd_iff] at hodd
    have h10 : ((1 : ℤ), (0 : ℤ)) ∈ S ∧ ((0 : ℤ), (1 : ℤ)) ∈ S := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha
      · have hb : b % 2 = 1 := by omega
        constructor
        · have : ((1 : ℤ), (0 : ℤ)) = ((b : ℤ), (a : ℤ)) - ((b : ℤ) - 1, (a : ℤ)) := by
            ext <;> simp
          rw [this]; exact sub_mem m3' (heven _ _ (by omega) (by omega))
        · have : ((0 : ℤ), (1 : ℤ)) = ((a : ℤ), (b : ℤ)) - ((a : ℤ), (b : ℤ) - 1) := by
            ext <;> simp
          rw [this]; exact sub_mem m1' (heven _ _ (by omega) (by omega))
      · have hb : b % 2 = 0 := by omega
        constructor
        · have : ((1 : ℤ), (0 : ℤ)) = ((a : ℤ), (b : ℤ)) - ((a : ℤ) - 1, (b : ℤ)) := by
            ext <;> simp
          rw [this]; exact sub_mem m1' (heven _ _ (by omega) (by omega))
        · have : ((0 : ℤ), (1 : ℤ)) = ((b : ℤ), (a : ℤ)) - ((b : ℤ), (a : ℤ) - 1) := by
            ext <;> simp
          rw [this]; exact sub_mem m3' (heven _ _ (by omega) (by omega))
    rw [eq_top_iff]
    intro z _
    have : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
    rw [this]
    exact add_mem (zsmul_mem h10.1 _) (zsmul_mem h10.2 _)
  · intro hev z
    rw [Nat.even_iff] at hev
    have ha : a % 2 = 1 := by omega
    have hb : b % 2 = 1 := by omega
    constructor
    · intro hz
      let E : AddSubgroup Z2 :=
        { carrier := {z | Even (z.1 + z.2)}
          zero_mem' := by simp
          add_mem' := by
            intro x y hx hy
            simp only [Set.mem_setOf_eq, Int.even_iff, Prod.fst_add, Prod.snd_add] at *
            omega
          neg_mem' := by
            intro x hx
            simp only [Set.mem_setOf_eq, Int.even_iff, Prod.fst_neg, Prod.snd_neg] at *
            omega }
      have : S ≤ E := by
        rw [hS, AddSubgroup.closure_le]
        intro m hm
        simp only [moves, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        change Even (m.1 + m.2)
        rw [Int.even_iff]
        rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> simp only <;> omega
      exact this hz
    · intro hz
      rw [Int.even_iff] at hz
      rcases Int.emod_two_eq_zero_or_one z.1 with h | h
      · exact heven z.1 z.2 (by omega) (by omega)
      · have : z = ((a : ℤ), (b : ℤ)) + (z.1 - a, z.2 - b) := by ext <;> simp
        rw [this]
        exact add_mem m1' (heven _ _ (by omega) (by omega))

open Polynomial in
/-- Claim `m8`. -/
theorem m8 (K : Type*) [Field K] :
    let N : Submodule K[X] (K[X] × K[X]) := span K[X] {(X, 1), (0, X)}
    let N' : Submodule K[X] (K[X] × K[X]) := span K[X] {(X, 0), (0, X)}
    N = span K[X] {(X, 1), (X : K[X]) ^ 2 • ((1 : K[X]), (0 : K[X]))} ∧
      LinearIndependent K[X]
        ![((X : K[X]), (1 : K[X])), (X : K[X]) ^ 2 • ((1 : K[X]), (0 : K[X]))] ∧
      IsEmpty (((K[X] × K[X]) ⧸ N) ≃ₗ[K[X]] ((K[X] × K[X]) ⧸ N')) := by
  intro N N'
  refine ⟨?_, ?_, ⟨fun e => ?_⟩⟩
  · apply le_antisymm <;> rw [span_le] <;> rintro z (rfl | rfl) <;> rw [SetLike.mem_coe]
    · exact subset_span (by simp)
    · refine mem_span_pair.mpr ⟨X, -1, ?_⟩
      ext1 <;> simp [sq]
    · exact subset_span (by simp)
    · refine mem_span_pair.mpr ⟨X, -1, ?_⟩
      ext1 <;> simp [sq]
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp [Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    simp [X_ne_zero] at h1
    exact ⟨rfl, h1⟩
  · have kill : ∀ q : (K[X] × K[X]) ⧸ N', (X : K[X]) • q = 0 := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ z =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        refine mem_span_pair.mpr ⟨z.1, z.2, ?_⟩
        ext1 <;> simp [mul_comm]
    have h0 : (X : K[X]) • (Submodule.Quotient.mk ((1 : K[X]), (0 : K[X]))
        : (K[X] × K[X]) ⧸ N) = 0 := by
      apply e.injective
      rw [map_smul, map_zero]
      exact kill _
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨c, d, h⟩ := mem_span_pair.mp h0
    simp [Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hc : c = 1 := mul_right_cancel₀ (X_ne_zero (R := K)) (by rw [one_mul]; simpa using h1)
    rw [hc] at h2
    have := congrArg (Polynomial.eval 0) h2
    simp at this

/-- Claim `m9`. -/
theorem m9 (q : ℕ) (hq : q.Prime) :
    {N : AddSubgroup Z2 | Nat.card (Z2 ⧸ N) = q}.ncard = q + 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  -- the line functions
  let φ : Option (ZMod q) → (Z2 →+ ZMod q) := fun o =>
    match o with
    | none => (Int.castAddHom (ZMod q)).comp (AddMonoidHom.snd ℤ ℤ)
    | some t => (Int.castAddHom (ZMod q)).comp (AddMonoidHom.fst ℤ ℤ)
        + (AddMonoidHom.mulLeft t).comp
          ((Int.castAddHom (ZMod q)).comp (AddMonoidHom.snd ℤ ℤ))
  have hnone : ∀ z : Z2, φ none z = (z.2 : ZMod q) := fun _ => rfl
  have hsome : ∀ t (z : Z2), φ (some t) z = (z.1 : ZMod q) + t * (z.2 : ZMod q) := fun _ _ => rfl
  have hsurj : ∀ o, Function.Surjective (φ o) := by
    intro o x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    cases o with
    | none => exact ⟨(0, k), by rw [hnone]⟩
    | some t => exact ⟨(k, 0), by rw [hsome]; simp⟩
  have hidx : ∀ o, (φ o).ker.index = q := by
    intro o
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (hsurj o),
      AddSubgroup.card_top, Nat.card_zmod]
  have hinj : Function.Injective fun o => (φ o).ker := by
    intro o o' h
    have h' : ∀ z, φ o z = 0 ↔ φ o' z = 0 := fun z => by
      change z ∈ (φ o).ker ↔ z ∈ (φ o').ker
      rw [show (φ o).ker = (φ o').ker from h]
    have h10 : ∀ t, φ (some t) (1, 0) ≠ 0 := by
      intro t
      rw [hsome]; simp
    have h10' : φ none (1, 0) = 0 := by rw [hnone]; simp
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some t => exact absurd ((h' _).mp h10') (h10 t)
    | some t =>
      cases o' with
      | none => exact absurd ((h' _).mpr h10') (h10 t)
      | some t' =>
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective t
        have h1 : φ (some t) (-k, 1) = 0 := by rw [hsome]; simp [hk]
        have h2 := (h' _).mp h1
        rw [hsome] at h2
        simp [hk] at h2
        rw [neg_add_eq_zero] at h2
        rw [h2]
  have himage : {N : AddSubgroup Z2 | Nat.card (Z2 ⧸ N) = q}
      = Set.range fun o => (φ o).ker := by
    ext N
    constructor
    · intro hN
      change N.index = q at hN
      have hqv : ∀ z : Z2, q • z ∈ N := by
        intro z
        have := AddSubgroup.nsmul_index_mem N z
        rwa [hN] at this
      have hqz : ∀ z : Z2, (q : ℤ) • z ∈ N := fun z => by
        rw [natCast_zsmul]; exact hqv z
      -- it is enough that a line kernel lies in N
      have fin : ∀ o, (φ o).ker ≤ N → ∃ o, (fun o => (φ o).ker) o = N := by
        intro o hle
        refine ⟨o, ?_⟩
        have h1 := AddSubgroup.relIndex_mul_index hle
        rw [hidx o, hN] at h1
        have h2 : (φ o).ker.relIndex N = 1 :=
          Nat.eq_of_mul_eq_mul_right hq.pos (by rw [h1, one_mul])
        exact le_antisymm hle (AddSubgroup.relIndex_eq_one.mp h2)
      by_cases h10 : ((1 : ℤ), (0 : ℤ)) ∈ N
      · refine fin none fun z hz => ?_
        have hz' : ((z.2 : ℤ) : ZMod q) = 0 := hz
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz'
        obtain ⟨l, hl⟩ := hz'
        have : z = z.1 • ((1 : ℤ), (0 : ℤ)) + (q : ℤ) • ((0 : ℤ), l) := by
          ext <;> simp [hl]
        rw [this]
        exact add_mem (zsmul_mem h10 _) (hqz _)
      · have hcard : Nat.card (Z2 ⧸ N) = q := hN
        have hx : (QuotientAddGroup.mk ((1 : ℤ), (0 : ℤ)) : Z2 ⧸ N) ≠ 0 := by
          rw [Ne, QuotientAddGroup.eq_zero_iff]; exact h10
        have htop := zmultiples_eq_top_of_prime_card hcard hx
        have h01 : (QuotientAddGroup.mk ((0 : ℤ), (1 : ℤ)) : Z2 ⧸ N)
            ∈ AddSubgroup.zmultiples (QuotientAddGroup.mk ((1 : ℤ), (0 : ℤ))) := by
          rw [htop]; trivial
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h01
        rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq] at hk
        have hk' : ((-k, 1) : Z2) ∈ N := by
          have : -(k • ((1 : ℤ), (0 : ℤ))) + ((0 : ℤ), (1 : ℤ)) = (-k, 1) := by
            ext <;> simp
          rwa [this] at hk
        refine fin (some (k : ZMod q)) fun z hz => ?_
        have hz' : ((z.1 + k * z.2 : ℤ) : ZMod q) = 0 := by
          push_cast; exact hz
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz'
        obtain ⟨l, hl⟩ := hz'
        have : z = z.2 • ((-k, 1) : Z2) + (q : ℤ) • (l, (0 : ℤ)) := by
          ext
          · simp; linear_combination hl
          · simp
        rw [this]
        exact add_mem (zsmul_mem hk' _) (hqz _)
    · rintro ⟨o, rfl⟩
      exact hidx o
  rw [himage, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_option,
    ZMod.card]

/-! ## Drills: find the box -/

/-- `a₂` is the second side of the box, and it is the only possible one. -/
theorem box (v w : Z2) (hd : det v w ≠ 0) (a₁ a₂ : ℕ) (hc : content v w = a₁)
    (h2 : (det v w).natAbs / a₁ = a₂) :
    (a₁ ∣ a₂ ∧ Fits (AddSubgroup.closure {v, w}) a₁ a₂) ∧
      ∀ b₁ b₂ : ℕ, 1 ≤ b₁ → 1 ≤ b₂ → b₁ ∣ b₂ → Fits (AddSubgroup.closure {v, w}) b₁ b₂ →
        b₁ = a₁ ∧ b₂ = a₂ := by
  obtain ⟨hfit, hdvd, -⟩ := m2 v w hd
  rw [hc, h2] at hfit hdvd
  refine ⟨⟨hdvd, hfit⟩, fun b₁ b₂ h1 _ hb hf => ?_⟩
  have e1 : b₁ = a₁ := (content_fits hb hf).symm.trans hc
  refine ⟨e1, ?_⟩
  have e2 : b₁ * b₂ = (det v w).natAbs := by rw [← index_fits hf, index_eq_det v w hd]
  rw [← h2, ← e2, ← e1, Nat.mul_div_cancel_left b₂ (by omega : 0 < b₁)]

/-- The statement that the box of `v`, `w` has the second side `n`. -/
def SecondSide (v w : Z2) (n : ℕ) : Prop :=
  (∃ a₁ : ℕ, 1 ≤ a₁ ∧ a₁ ∣ n ∧ Fits (AddSubgroup.closure {v, w}) a₁ n) ∧
    ∀ b₁ b₂ : ℕ, 1 ≤ b₁ → 1 ≤ b₂ → b₁ ∣ b₂ → Fits (AddSubgroup.closure {v, w}) b₁ b₂ → b₂ = n

theorem secondSide (v w : Z2) (hd : det v w ≠ 0) (a₁ a₂ : ℕ) (h1 : 1 ≤ a₁)
    (hc : content v w = a₁) (h2 : (det v w).natAbs / a₁ = a₂) : SecondSide v w a₂ := by
  obtain ⟨⟨hdvd, hfit⟩, huniq⟩ := box v w hd a₁ a₂ hc h2
  exact ⟨⟨a₁, h1, hdvd, hfit⟩, fun b₁ b₂ x y z t => (huniq b₁ b₂ x y z t).2⟩

/-- Drill `dev.mod.grid.boxes.two-moves/size-of-the-box`. -/
theorem size_of_the_box :
    SecondSide (4, 0) (0, 6) 12 ∧ SecondSide (2, 4) (4, 2) 6 ∧ SecondSide (3, 1) (1, 3) 8 ∧
      (content (4, 0) (0, 6) = 2 ∧ content (2, 4) (4, 2) = 2 ∧ content (3, 1) (1, 3) = 1) ∧
      (det (4, 0) (0, 6) = 24 ∧ det (2, 4) (4, 2) = -12 ∧ det (3, 1) (1, 3) = 8) := by
  have c1 : content (4, 0) (0, 6) = 2 := by decide
  have c2 : content (2, 4) (4, 2) = 2 := by decide
  have c3 : content (3, 1) (1, 3) = 1 := by decide
  refine ⟨secondSide _ _ (by decide) 2 12 (by decide) c1 (by decide),
    secondSide _ _ (by decide) 2 6 (by decide) c2 (by decide),
    secondSide _ _ (by decide) 1 8 (by decide) c3 (by decide),
    ⟨c1, c2, c3⟩, by decide, by decide, by decide⟩

/-- Drill `dev.mod.grid.boxes.two-moves/one-point-in`. -/
theorem one_point_in :
    (AddSubgroup.closure ({(2, 3), (4, 1)} : Set Z2)).index = 10 ∧
      Fits (AddSubgroup.closure {(2, 3), (4, 1)}) 1 10 ∧
      det (2, 3) (4, 1) = -10 ∧ content (2, 3) (4, 1) = 1 := by
  have hd : det (2, 3) (4, 1) ≠ 0 := by decide
  have hc : content (2, 3) (4, 1) = 1 := by decide
  refine ⟨?_, (box _ _ hd 1 10 hc (by decide)).1.2, by decide, hc⟩
  rw [index_eq_det _ _ hd]
  decide

/-- The linear function with the values `s p + t q`. -/
def lin (s t : ℤ) : Z2 →+ ℤ :=
  s • AddMonoidHom.fst ℤ ℤ + t • AddMonoidHom.snd ℤ ℤ

theorem map_lin (s t d : ℤ) (m n : ℤ) (hd : m * (s * 4) + n * (t * 6) = d) (h1 : d ∣ s * 4)
    (h2 : d ∣ t * 6) :
    (AddSubgroup.closure ({(4, 0), (0, 6)} : Set Z2)).map (lin s t)
      = AddSubgroup.zmultiples d := by
  have e1 : lin s t (4, 0) = s * 4 := by simp [lin]
  have e2 : lin s t (0, 6) = t * 6 := by simp [lin]
  rw [AddMonoidHom.map_closure, Set.image_pair, e1, e2]
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · exact Int.mem_zmultiples_iff.mpr h1
    · exact Int.mem_zmultiples_iff.mpr h2
  · rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_closure_pair]
    exact ⟨m, n, by simpa using hd⟩

/-- Drill `dev.mod.grid.boxes.two-moves/best-function`. -/
theorem best_function :
    let N := AddSubgroup.closure ({(4, 0), (0, 6)} : Set Z2)
    let f : Fin 5 → (Z2 →+ ℤ) := ![lin 1 0, lin 0 1, lin 1 1, lin 1 2, lin 2 1]
    (∀ i, N.map (f i) = AddSubgroup.zmultiples (![4, 6, 2, 4, 2] i)) ∧
      (∀ i, (∀ g : Z2 →+ ℤ, N.map g ≤ N.map (f i)) ↔ i = 2 ∨ i = 4) ∧
      ∀ i, (f i (4, 0), f i (0, 6)) = ![((4 : ℤ), (0 : ℤ)), (0, 6), (4, 6), (4, 12), (8, 6)] i := by
  intro N f
  have hmap : ∀ i, N.map (f i) = AddSubgroup.zmultiples (![4, 6, 2, 4, 2] i) := by
    intro i
    fin_cases i
    · exact map_lin 1 0 4 1 0 (by decide) (by decide) (by decide)
    · exact map_lin 0 1 6 0 1 (by decide) (by decide) (by decide)
    · exact map_lin 1 1 2 (-1) 1 (by decide) (by decide) (by decide)
    · exact map_lin 1 2 4 1 0 (by decide) (by decide) (by decide)
    · exact map_lin 2 1 2 1 (-1) (by decide) (by decide) (by decide)
  have heven : ∀ g : Z2 →+ ℤ, N.map g ≤ AddSubgroup.zmultiples 2 := by
    intro g
    rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
    rintro x (rfl | rfl)
    · have : ((4, 0) : Z2) = (2 : ℤ) • ((2, 0) : Z2) := by decide
      change g (4, 0) ∈ AddSubgroup.zmultiples 2
      rw [this, map_zsmul, Int.mem_zmultiples_iff]
      exact dvd_mul_right _ _
    · have : ((0, 6) : Z2) = (2 : ℤ) • ((0, 3) : Z2) := by decide
      change g (0, 6) ∈ AddSubgroup.zmultiples 2
      rw [this, map_zsmul, Int.mem_zmultiples_iff]
      exact dvd_mul_right _ _
  have hval : ∀ i, (f i (4, 0), f i (0, 6))
      = ![((4 : ℤ), (0 : ℤ)), (0, 6), (4, 6), (4, 12), (8, 6)] i := by
    intro i
    fin_cases i <;> simp [f, lin]
  refine ⟨hmap, fun i => ⟨fun h => ?_, fun h g => ?_⟩, hval⟩
  · have h2 := h (f 2)
    rw [hmap 2, hmap i, AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff] at h2
    revert h2
    fin_cases i <;> decide
  · rw [hmap i]
    rcases h with rfl | rfl <;> exact heven g

/-! ## Drills: read the list of a module -/

/-- Drill `dev.mod.grid.boxes.two-moves/put-into-a-list`. -/
theorem put_into_a_list :
    Nonempty (ZMod 4 × ZMod 6 × ZMod 9 ≃+ ZMod 6 × ZMod 36) ∧
      ∀ a₁ a₂ : ℕ, 2 ≤ a₁ → 2 ≤ a₂ → a₁ ∣ a₂ →
        Nonempty (ZMod 4 × ZMod 6 × ZMod 9 ≃+ ZMod a₁ × ZMod a₂) → a₁ = 6 ∧ a₂ = 36 := by
  constructor
  · let e6 : ZMod 6 ≃+ ZMod 2 × ZMod 3 :=
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toAddEquiv
    let e36 : ZMod 36 ≃+ ZMod 4 × ZMod 9 :=
      (ZMod.chineseRemainder (by decide : Nat.Coprime 4 9)).toAddEquiv
    refine ⟨?_⟩
    refine (AddEquiv.prodCongr (AddEquiv.refl (ZMod 4))
      (AddEquiv.prodCongr e6 (AddEquiv.refl (ZMod 9)))).trans ?_
    refine AddEquiv.trans ?_ (AddEquiv.prodCongr e6.symm e36.symm)
    exact
      { toFun := fun x => ((x.2.1.1, x.2.1.2), (x.1, x.2.2))
        invFun := fun y => (y.2.1, (y.1.1, y.1.2), y.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  · rintro a₁ a₂ h1 h2 hdvd ⟨e⟩
    haveI : NeZero a₁ := ⟨by omega⟩
    haveI : NeZero a₂ := ⟨by omega⟩
    have h36 : a₂ ∣ 36 := by
      have k : ∀ x : ZMod 4 × ZMod 6 × ZMod 9, (36 : ℕ) • x = 0 := by
        set_option maxRecDepth 20000 in decide
      have := congrArg e (k (e.symm (0, 1)))
      rw [map_nsmul, e.apply_symm_apply, map_zero] at this
      have := congrArg Prod.snd this
      change (36 : ℕ) • (1 : ZMod a₂) = 0 at this
      rw [nsmul_one] at this
      exact (ZMod.natCast_eq_zero_iff _ _).mp this
    have h36' : 36 ∣ a₂ := by
      have k : a₂ • (e (1, 1, 1)) = 0 := by
        refine Prod.ext ?_ ?_
        · have : (a₂ : ZMod a₁) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          simp [this]
        · simp
      rw [← map_nsmul, AddEquiv.map_eq_zero_iff] at k
      have k4 := congrArg (fun x => x.1) k
      have k9 := congrArg (fun x => x.2.2) k
      change a₂ • (1 : ZMod 4) = 0 at k4
      change a₂ • (1 : ZMod 9) = 0 at k9
      rw [nsmul_one] at k4 k9
      rw [ZMod.natCast_eq_zero_iff] at k4 k9
      omega
    have ha2 : a₂ = 36 := Nat.dvd_antisymm h36 h36'
    have hcard := Nat.card_congr e.toEquiv
    simp only [Nat.card_prod, Nat.card_zmod] at hcard
    subst ha2
    exact ⟨by omega, rfl⟩

abbrev M₀ := ℤ × ZMod 2 × ZMod 12

theorem pow_eq_range (M : Type*) [AddCommGroup M] (q j : ℕ) :
    (pow ℤ M (q : ℤ) j).toAddSubgroup = (nsmulAddMonoidHom (q ^ j) : M →+ M).range := by
  ext x
  change (∃ y : M, ((q : ℤ) ^ j) • y = x) ↔ ∃ y : M, (q ^ j) • y = x
  simp only [← Nat.cast_pow, natCast_zsmul]

theorem index_nsmul_M₀ (k : ℕ) (hk : k ≠ 0) :
    (nsmulAddMonoidHom k : M₀ →+ M₀).range.index = k * (Nat.gcd 2 k * Nat.gcd 12 k) := by
  have h : (nsmulAddMonoidHom k : M₀ →+ M₀).range
      = (nsmulAddMonoidHom k : ℤ →+ ℤ).range.prod
        ((nsmulAddMonoidHom k : ZMod 2 →+ ZMod 2).range.prod
          (nsmulAddMonoidHom k : ZMod 12 →+ ZMod 12).range) := by
    ext ⟨a, b, c⟩
    simp only [AddSubgroup.mem_prod, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨⟨x, y, z⟩, h⟩
      simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd] at h
      exact ⟨⟨x, h.1⟩, ⟨y, h.2.1⟩, ⟨z, h.2.2⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
      exact ⟨(x, y, z), Prod.ext hx (Prod.ext hy hz)⟩
  have hZ : (nsmulAddMonoidHom k : ℤ →+ ℤ).range = AddSubgroup.zmultiples (k : ℤ) := by
    ext x
    rw [Int.mem_zmultiples_iff, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨y, rfl⟩; simp
    · rintro ⟨y, rfl⟩; exact ⟨y, by simp⟩
  rw [h, AddSubgroup.index_prod, AddSubgroup.index_prod, hZ, Int.index_zmultiples,
    Int.natAbs_natCast, IsAddCyclic.index_nsmulAddMonoidHom_range,
    IsAddCyclic.index_nsmulAddMonoidHom_range, Nat.card_zmod, Nat.card_zmod]

/-- The dimension of a layer of `ℤ ⊕ ℤ/2 ⊕ ℤ/12`, read off from the three indices. -/
theorem finrank_M₀ (q : ℕ) (hq : q.Prime) (j d : ℕ)
    (h : q ^ d * (q ^ j * (Nat.gcd 2 (q ^ j) * Nat.gcd 12 (q ^ j)))
      = q ^ (j + 1) * (Nat.gcd 2 (q ^ (j + 1)) * Nat.gcd 12 (q ^ (j + 1)))) :
    Module.finrank (ℤ ⧸ Ideal.span {(q : ℤ)}) (Layer ℤ M₀ (q : ℤ) j) = d := by
  have hle : (pow ℤ M₀ (q : ℤ) (j + 1)).toAddSubgroup ≤ (pow ℤ M₀ (q : ℤ) j).toAddSubgroup := by
    rintro x ⟨y, rfl⟩
    refine ⟨(q : ℤ) • y, ?_⟩
    change (q : ℤ) ^ j • (q : ℤ) • y = (q : ℤ) ^ (j + 1) • y
    rw [smul_smul, pow_succ]
  have hrel := AddSubgroup.relIndex_mul_index hle
  rw [pow_eq_range, pow_eq_range, index_nsmul_M₀ _ (pow_ne_zero _ hq.ne_zero),
    index_nsmul_M₀ _ (pow_ne_zero _ hq.ne_zero), ← h, ← pow_eq_range, ← pow_eq_range] at hrel
  have hpos : 0 < q ^ j * (Nat.gcd 2 (q ^ j) * Nat.gcd 12 (q ^ j)) :=
    Nat.mul_pos (pow_pos hq.pos _) (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by norm_num))
      (Nat.gcd_pos_of_pos_left _ (by norm_num)))
  have hcard : Nat.card (Layer ℤ M₀ (q : ℤ) j) = q ^ d :=
    Nat.eq_of_mul_eq_mul_right hpos hrel
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  let _ : Field (ℤ ⧸ Ideal.span {(q : ℤ)}) := Ideal.Quotient.field _
  have hK : Nat.card (ℤ ⧸ Ideal.span {(q : ℤ)}) = q := by
    rw [Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv, Nat.card_zmod]
  have : Finite (Layer ℤ M₀ (q : ℤ) j) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hq.ne_zero)
  have : Finite (ℤ ⧸ Ideal.span {(q : ℤ)}) :=
    Nat.finite_of_card_ne_zero (by rw [hK]; exact hq.ne_zero)
  have h2 := Module.natCard_eq_pow_finrank (K := ℤ ⧸ Ideal.span {(q : ℤ)})
    (V := Layer ℤ M₀ (q : ℤ) j)
  rw [hcard, hK] at h2
  exact (Nat.pow_right_injective hq.two_le h2).symm

/-- Drill `dev.mod.grid.boxes.two-moves/count-dimensions`. -/
theorem count_dimensions :
    Module.finrank (ℤ ⧸ Ideal.span {(2 : ℤ)}) (Layer ℤ M₀ 2 0) = 3 ∧
      Module.finrank (ℤ ⧸ Ideal.span {(2 : ℤ)}) (Layer ℤ M₀ 2 1) = 2 ∧
      Module.finrank (ℤ ⧸ Ideal.span {(2 : ℤ)}) (Layer ℤ M₀ 2 2) = 1 ∧
      Module.finrank (ℤ ⧸ Ideal.span {(3 : ℤ)}) (Layer ℤ M₀ 3 0) = 2 :=
  ⟨finrank_M₀ 2 Nat.prime_two 0 3 (by decide), finrank_M₀ 2 Nat.prime_two 1 2 (by decide),
    finrank_M₀ 2 Nat.prime_two 2 1 (by decide), finrank_M₀ 3 Nat.prime_three 0 2 (by decide)⟩

/-- Drill `dev.mod.grid.boxes.two-moves/same-module`. -/
theorem same_module :
    IsEmpty (ZMod 2 × ZMod 12 ≃+ ZMod 24) ∧
      Nonempty (ZMod 2 × ZMod 12 ≃+ ZMod 4 × ZMod 6) ∧
      IsEmpty (ZMod 2 × ZMod 12 ≃+ ZMod 3 × ZMod 8) ∧
      Nonempty (ZMod 2 × ZMod 12 ≃+ ZMod 2 × ZMod 3 × ZMod 4) ∧
      IsEmpty (ZMod 2 × ZMod 12 ≃+ ZMod 2 × ZMod 2 × ZMod 6) ∧
      -- the decompositions into prime powers
      Nonempty (ZMod 2 × ZMod 12 ≃+ ZMod 2 × ZMod 4 × ZMod 3) ∧
      Nonempty (ZMod 24 ≃+ ZMod 8 × ZMod 3) ∧
      Nonempty (ZMod 4 × ZMod 6 ≃+ ZMod 4 × ZMod 2 × ZMod 3) ∧
      Nonempty (ZMod 2 × ZMod 2 × ZMod 6 ≃+ ZMod 2 × ZMod 2 × ZMod 2 × ZMod 3) := by
  have k12 : ∀ x : ZMod 2 × ZMod 12, (12 : ℕ) • x = 0 := by decide
  have no : ∀ (G : Type) [AddCommGroup G], (ZMod 2 × ZMod 12 ≃+ G) →
      ∀ g : G, (12 : ℕ) • g = 0 := by
    intro G _ e g
    have := congrArg e (k12 (e.symm g))
    rwa [map_nsmul, e.apply_symm_apply, map_zero] at this
  let e12 : ZMod 12 ≃+ ZMod 3 × ZMod 4 :=
    (ZMod.chineseRemainder (by decide : Nat.Coprime 3 4)).toAddEquiv
  let e6 : ZMod 6 ≃+ ZMod 2 × ZMod 3 :=
    (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toAddEquiv
  let second : ZMod 2 × ZMod 12 ≃+ ZMod 2 × ZMod 3 × ZMod 4 :=
    AddEquiv.prodCongr (AddEquiv.refl _) e12
  let e12' : ZMod 12 ≃+ ZMod 4 × ZMod 3 :=
    (ZMod.chineseRemainder (by decide : Nat.Coprime 4 3)).toAddEquiv
  let e24 : ZMod 24 ≃+ ZMod 8 × ZMod 3 :=
    (ZMod.chineseRemainder (by decide : Nat.Coprime 8 3)).toAddEquiv
  refine ⟨⟨fun e => ?_⟩, ⟨?_⟩, ⟨fun e => ?_⟩, ⟨second⟩, ⟨fun e => ?_⟩,
    ⟨AddEquiv.prodCongr (AddEquiv.refl _) e12'⟩, ⟨e24⟩,
    ⟨AddEquiv.prodCongr (AddEquiv.refl _) e6⟩,
    ⟨AddEquiv.prodCongr (AddEquiv.refl _) (AddEquiv.prodCongr (AddEquiv.refl _) e6)⟩⟩
  · exact absurd (no _ e (1 : ZMod 24)) (by decide)
  · refine second.trans ?_
    refine AddEquiv.trans ?_ (AddEquiv.prodCongr (AddEquiv.refl (ZMod 4)) e6.symm)
    exact
      { toFun := fun x => (x.2.2, (x.1, x.2.1))
        invFun := fun y => (y.2.1, y.2.2, y.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  · exact absurd (no _ e ((0, 1) : ZMod 3 × ZMod 8)) (by decide)
  · have k6 : ∀ x : ZMod 2 × ZMod 2 × ZMod 6, (6 : ℕ) • x = 0 := by decide
    have := congrArg e.symm (k6 (e (0, 1)))
    rw [map_nsmul, e.symm_apply_apply, map_zero] at this
    exact absurd this (by decide)

/-- Claim `m10`. -/
theorem m10 :
    let N := AddSubgroup.closure ({(3, 1), (1, 2)} : Set Z2)
    N = AddSubgroup.closure {((5 : ℤ), (0 : ℤ)), ((3 : ℤ), (1 : ℤ))} ∧
      LinearIndependent ℤ ![((5 : ℤ), (0 : ℤ)), ((3 : ℤ), (1 : ℤ))] ∧
      ∀ (ι : Type*) (b : Module.Basis ι ℤ Z2) (i : ι), b i ≠ ((5 : ℤ), (0 : ℤ)) := by
  intro N
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm <;> rw [AddSubgroup.closure_le] <;> rintro z (rfl | rfl) <;>
      refine (mem_pair _ _ _).mpr ?_
    · exact ⟨0, 1, by decide⟩
    · exact ⟨-1, 2, by decide⟩
    · exact ⟨2, -1, by decide⟩
    · exact ⟨1, 0, by decide⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    simp [Prod.ext_iff] at h
    omega
  · intro ι b i h
    have h5 : b i = (5 : ℤ) • ((1 : ℤ), (0 : ℤ)) := by rw [h]; ext <;> simp
    have := congrArg (fun z => b.repr z i) h5
    simp only [b.repr_self, map_smul, Finsupp.single_eq_same, _root_.smul_apply,
      smul_eq_mul] at this
    omega

end Arche.Lessons.Claims.PidB4
