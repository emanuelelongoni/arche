import Arche.Lessons.LocalFields.UnramifiedPart
import Arche.Lessons.LocalFields.Totally
import Mathlib.RingTheory.Nakayama

/-!
# One element generates the integers

Certificate for `nt.local-fields.monogenic.proof`.
-/

namespace Arche.Lessons.LocalFields.Monogenic

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Hensel
  Arche.Lessons.LocalFields.Extension Arche.Lessons.LocalFields.Unramified
  Arche.Lessons.LocalFields.UnramifiedPart Module Polynomial IntermediateField

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-! ### Step 1: a root of unity -/

/-- A local field contains a root of unity of order `q - 1`. -/
theorem exists_primitiveRoot (hv : IsLocalField v) : ∃ ζ : K, IsPrimitiveRoot ζ (resCard v - 1) := by
  have := isCyclic_mu hv
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := mu v)
  have h1 : IsPrimitiveRoot u (resCard v - 1) := by
    rw [← card_mu hv, ← orderOf_eq_card_of_forall_mem_zpowers hu]
    exact IsPrimitiveRoot.orderOf u
  exact ⟨_, (h1.map_of_injective (f := (mu v).subtype) Subtype.val_injective).map_of_injective
    (f := Units.coeHom K) Units.val_injective⟩

theorem root_mem (hv : IsLocalField v) {ζ : K} (hζ : IsPrimitiveRoot ζ (resCard v - 1)) :
    ζ ∈ 𝒪 v :=
  (val_eq_zero_of_pow (v := v) (Nat.sub_pos_of_lt hv.one_lt_resCard).ne' hζ.pow_eq_one).ge

/-- The powers of the class of `ζ` are all nonzero elements of the residue field. -/
theorem exists_pow_eq (hv : IsLocalField v) {ζ : 𝒪 v}
    (hζ : IsPrimitiveRoot (ζ : K) (resCard v - 1)) {c : Res v} (hc : c ≠ 0) :
    ∃ i : ℕ, red v ζ ^ i = c := by
  obtain ⟨b, ⟨hb, rfl⟩, -⟩ := existsUnique_teich_red hv c
  have hb0 : (b : K) ≠ 0 := fun h => hc (by rw [show b = 0 from Subtype.ext h, map_zero])
  have : NeZero (resCard v - 1) := ⟨(Nat.sub_pos_of_lt hv.one_lt_resCard).ne'⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one ((pow_sub_one_iff hv hb0).2 hb)
  exact ⟨i, by rw [← map_pow]; exact congrArg (red v) (Subtype.ext hi)⟩

variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The class of `ζ` generates `k_L` over `k_K`. -/
theorem root_generates (hv : IsLocalField v) {ζ : 𝒪 (extVal L hv)}
    (hζ : IsPrimitiveRoot (ζ : L) (resCard (extVal L hv) - 1)) :
    Algebra.adjoin (Res v) {red (extVal L hv) ζ} = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  by_cases hc : c = 0
  · rw [hc]; exact zero_mem _
  · obtain ⟨i, rfl⟩ := exists_pow_eq (isLocalField_ext (L := L) hv) hζ hc
    exact pow_mem (Algebra.subset_adjoin rfl) i

/-- **Step 1**: the monic polynomial `g`, the minimal polynomial of `ζ`. -/
theorem step1 (hv : IsLocalField v) {ζ : 𝒪 (extVal L hv)}
    (hζ : IsPrimitiveRoot (ζ : L) (resCard (extVal L hv) - 1)) :
    ∃ g : (𝒪 v)[X], g.Monic ∧ aeval ζ g = 0 ∧ aeval ζ (derivative g) ∉ 𝔭 (extVal L hv) := by
  refine ⟨minpoly (𝒪 v) ζ, minpoly.monic (isIntegral_int hv ζ), minpoly.aeval _ _,
    derivative_unit hv ζ (root_generates hv hζ) ?_⟩
  -- `K(ζ)` has degree `f` over `K`
  rw [resCard_ext L hv] at hζ
  rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral (ζ : L)),
    ← unramExt_eq_adjoin hv (resDeg_pos hv) hζ]
  exact (unramExt_spec hv dvd_rfl).1

/-! ### Step 2: `v(g(ζ + π)) = 1` -/

theorem step2 (hv : IsLocalField v) {ζ π : 𝒪 (extVal L hv)} {g : (𝒪 v)[X]} (hg : aeval ζ g = 0)
    (hd : aeval ζ (derivative g) ∉ 𝔭 (extVal L hv)) (hπ : IsUnif (extVal L hv) (π : L)) :
    extVal L hv (aeval (ζ + π) g : 𝒪 (extVal L hv)) = ((1 : ℤ) : WithTop ℤ) := by
  obtain ⟨c, hc⟩ := (g.map (algebraMap (𝒪 v) (𝒪 (extVal L hv)))).binom_expansion ζ π
  rw [eval_map_algebraMap, eval_map_algebraMap, derivative_map, eval_map_algebraMap, hg,
    zero_add] at hc
  rw [hc, Subring.coe_add]
  have h1 : extVal L hv ((aeval ζ (derivative g) * π : 𝒪 (extVal L hv)) : L) =
      ((1 : ℤ) : WithTop ℤ) := by
    rw [Subring.coe_mul, AddValuation.map_mul, (not_mem_𝔭 _).1 hd, zero_add]; exact hπ
  have h2 : ((2 : ℤ) : WithTop ℤ) ≤ extVal L hv ((c * π ^ 2 : 𝒪 (extVal L hv)) : L) := by
    have := coe_add_le (extVal L hv) (m := 0) c.2 (hπ.val_pow 2).ge
    simpa using this
  rw [map_add_of_lt, h1]
  rw [h1]
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by norm_num)) h2

/-! ### Step 3: the ring `𝒪_K[α]` is everything -/

/-- The ideal `𝔭` lies in all maximal ideals of `𝒪`. -/
theorem 𝔭_le_jacobson (v : AddValuation K (WithTop ℤ)) : 𝔭 v ≤ Ring.jacobson (𝒪 v) := by
  intro x hx
  rw [Ring.mem_jacobson_iff]
  intro y
  rw [isUnit_iff_not_mem]
  intro h
  refine (Ideal.ne_top_iff_one _).1 (𝔭_isMaximal v).ne_top ?_
  simpa using (𝔭 v).sub_mem h ((𝔭 v).mul_mem_right y hx)

/-- Division by an element `h` of value `m` in `𝒪_L`. -/
theorem exists_mul_eq (v : AddValuation K (WithTop ℤ)) {h x : 𝒪 v} {m : ℤ} (hh : v (h : K) = m)
    (hx : (m : WithTop ℤ) ≤ v (x : K)) : ∃ z : 𝒪 v, x = h * z := by
  have h0 : (h : K) ≠ 0 := ne_zero_of_eq v hh
  have h1 : 0 ≤ v ((h : K)⁻¹ * x) := by
    have h2 : v (h : K)⁻¹ = ((-m : ℤ) : WithTop ℤ) := by
      rw [← coe_ord v (inv_ne_zero h0), ord_inv v h0, ord_eq v hh]
    have h3 := coe_add_le v h2.ge hx
    rwa [neg_add_cancel] at h3
  exact ⟨⟨_, h1⟩, Subtype.ext (by simp only [Subring.coe_mul]; field_simp)⟩

theorem step3 (hv : IsLocalField v) {α h : 𝒪 (extVal L hv)}
    (hα : Algebra.adjoin (Res v) {red (extVal L hv) α} = ⊤) (hh : h ∈ Algebra.adjoin (𝒪 v) {α})
    (hh1 : extVal L hv (h : L) = ((1 : ℤ) : WithTop ℤ)) : Algebra.adjoin (𝒪 v) {α} = ⊤ := by
  set M := Algebra.adjoin (𝒪 v) {α} with hM
  -- `𝒪_L = M + 𝔭_L`
  have h1 : ∀ x : 𝒪 (extVal L hv), ∃ y ∈ M, x - y ∈ 𝔭 (extVal L hv) := by
    have key : ∀ c ∈ Algebra.adjoin (Res v) {red (extVal L hv) α}, ∃ y ∈ M,
        red (extVal L hv) y = c := fun c hc => by
      induction hc using Algebra.adjoin_induction with
      | mem x hx => exact ⟨α, Algebra.subset_adjoin rfl, hx.symm⟩
      | algebraMap r =>
        obtain ⟨a, rfl⟩ := red_surjective v r
        exact ⟨algebraMap _ _ a, M.algebraMap_mem a, rfl⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
      | mul x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a * b, mul_mem ha hb, map_mul _ _ _⟩
    intro x
    obtain ⟨y, hy, h2⟩ := key (red _ x) (hα ▸ Algebra.mem_top)
    exact ⟨y, hy, (red_eq _).1 h2.symm⟩
  -- `𝒪_L = M + h 𝒪_L`, inserted into itself: `𝒪_L = M + h ^ k 𝒪_L`
  have h2 : ∀ (k : ℕ) (x : 𝒪 (extVal L hv)), ∃ y ∈ M, ∃ z, x = y + h ^ k * z := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0, zero_mem _, x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy, z, rfl⟩ := ih x
      obtain ⟨y', hy', hz⟩ := h1 z
      obtain ⟨z', hz'⟩ := exists_mul_eq (extVal L hv) hh1 hz
      refine ⟨y + h ^ k * y', add_mem hy (mul_mem (pow_mem hh k) hy'), z', ?_⟩
      rw [sub_eq_iff_eq_add.1 hz']; ring
  -- `𝒪_L = M + π_K 𝒪_L`
  obtain ⟨π, hπ⟩ := hv.exists_unif
  have h3 : (⊤ : Submodule (𝒪 v) (𝒪 (extVal L hv))) ≤ Subalgebra.toSubmodule M ⊔ 𝔭 v • ⊤ := by
    intro x _
    obtain ⟨y, hy, z, rfl⟩ := h2 (ramIdx L hv) x
    refine Submodule.add_mem_sup hy ?_
    have h4 : extVal L hv ((algebraMap (𝒪 v) (𝒪 (extVal L hv)) ⟨π, hπ.mem_𝒪⟩ : 𝒪 _) : L) =
        ((ramIdx L hv : ℤ) : WithTop ℤ) := val_unif hv hπ
    have h5 : ((ramIdx L hv : ℤ) : WithTop ℤ) ≤
        extVal L hv ((h ^ ramIdx L hv * z : 𝒪 (extVal L hv)) : L) := by
      have h6 := coe_add_le (extVal L hv) (n := 0)
        (IsUnif.val_pow (v := extVal L hv) hh1 (ramIdx L hv)).ge z.2
      simpa using h6
    obtain ⟨u, hu⟩ := exists_mul_eq (extVal L hv) h4 h5
    rw [hu, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul hπ.ge trivial
  -- Nakayama's lemma
  obtain ⟨B, -, -⟩ := exists_basis L hv
  have := Module.Finite.of_basis B
  have h4 := Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top (𝔭_le_jacobson v) h3
  exact eq_top_iff.2 fun x _ => h4 (Submodule.mem_top : x ∈ ⊤)

/-! ### The statement -/

variable (L) in
/-- One element generates the integers: `𝒪_L = 𝒪_K[α]` for `α = ζ + π_L`. -/
theorem exists_generator (hv : IsLocalField v) :
    ∃ α : 𝒪 (extVal L hv), Algebra.adjoin (𝒪 v) {α} = ⊤ := by
  have hv' := isLocalField_ext (L := L) hv
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot hv'
  obtain ⟨π, hπ⟩ := hv'.exists_unif
  let ζ' : 𝒪 (extVal L hv) := ⟨ζ, root_mem hv' hζ⟩
  let π' : 𝒪 (extVal L hv) := ⟨π, hπ.mem_𝒪⟩
  obtain ⟨g, -, h1, h2⟩ := step1 hv (ζ := ζ') hζ
  refine ⟨ζ' + π', step3 hv ?_ (h := aeval (ζ' + π') g) ?_ (step2 hv h1 h2 hπ)⟩
  · have h3 : red (extVal L hv) (ζ' + π') = red (extVal L hv) ζ' :=
      (red_eq _).2 (by rw [add_sub_cancel_left]; exact hπ.ge)
    rw [h3]; exact root_generates hv hζ
  · exact aeval_mem_adjoin_singleton _ _

/-- **One element generates the integers** (`nt.local-fields.monogenic.proof`), with the unramified
and the totally ramified case. -/
theorem monogenic (hv : IsLocalField v) (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] :
    (∃ α : 𝒪 (extVal L hv), Algebra.adjoin (𝒪 v) {α} = ⊤) ∧
    (IsUnramified L hv →
      (∃ ζ : 𝒪 (extVal L hv), IsPrimitiveRoot ζ (Nat.card (Res (extVal L hv)) - 1)) ∧
      ∀ ζ : 𝒪 (extVal L hv), IsPrimitiveRoot ζ (Nat.card (Res (extVal L hv)) - 1) →
        Algebra.adjoin (𝒪 v) {ζ} = ⊤) ∧
    (IsTotallyRamified L hv → ∀ π : 𝒪 (extVal L hv), IsUnif (extVal L hv) (π : L) →
      Algebra.adjoin (𝒪 v) {π} = ⊤) := by
  have hv' := isLocalField_ext (L := L) hv
  refine ⟨exists_generator L hv, fun hun => ⟨?_, fun ζ hζ => ?_⟩, fun hf π hπ =>
    Totally.adjoin_int_eq_top hv hf hπ⟩
  · obtain ⟨ζ, hζ⟩ := exists_primitiveRoot hv'
    exact ⟨⟨ζ, root_mem hv' hζ⟩, IsPrimitiveRoot.of_map_of_injective
      (f := (𝒪 (extVal L hv)).subtype) hζ Subtype.val_injective⟩
  · -- step 3 with `α = ζ` and `h = π_K`
    obtain ⟨π, hπ⟩ := hv.exists_unif
    have h1 : IsPrimitiveRoot (ζ : L) (resCard (extVal L hv) - 1) :=
      hζ.map_of_injective (f := (𝒪 (extVal L hv)).subtype) Subtype.val_injective
    refine step3 hv (root_generates hv h1)
      ((Algebra.adjoin (𝒪 v) {ζ}).algebraMap_mem ⟨π, hπ.mem_𝒪⟩) ?_
    rw [coe_algebraMap_int]
    exact (val_unif hv hπ).trans (by rw [show ramIdx L hv = 1 from hun]; rfl)

end Arche.Lessons.LocalFields.Monogenic
