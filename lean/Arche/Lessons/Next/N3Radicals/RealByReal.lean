import Arche.Lessons.InverseGalois.Casus
import Arche.Lessons.InverseGalois.PrimeDegree
import Arche.Lessons.First.W7Symmetry.LargerBase
import Arche.Lessons.First.W7Symmetry.Roots
import Arche.Lessons.Next.N3Reach.GaloisCriterion

/-!
# Real radicals do no more than square roots

Certifies `fld.radical.real-by-real.proof`. The fields of a chain are subfields of `ℝ`, and
`Subfield.closure (insert a F)` is the field `F(a)`.

For other files: `RealChain K m F` is a chain of real radicals from `K`, and `rational` is the theorem
for a polynomial with rational coefficients.
-/

namespace Arche.Lessons.Next.N3Radicals.RealByReal

open Polynomial IntermediateField Module
open Arche.Lessons.InverseGalois Arche.Lessons.InverseGalois.Casus

noncomputable section

/-- A chain of real radicals: `F 0 = K`, and `F (i + 1) = F i (a)` where `a ^ n` lies in `F i` for some
`n ≥ 1`. -/
def RealChain (K : Subfield ℝ) (m : ℕ) (F : ℕ → Subfield ℝ) : Prop :=
  F 0 = K ∧ ∀ i < m, ∃ a : ℝ, ∃ n : ℕ, 1 ≤ n ∧ a ^ n ∈ F i ∧
    F (i + 1) = Subfield.closure (insert a (F i : Set ℝ))

/-- A chain of square roots of positive elements from `K` to `L`. -/
def SquareRootChain (K L : Subfield ℝ) (k : ℕ) (F : ℕ → Subfield ℝ) : Prop :=
  F 0 = K ∧ F k = L ∧ ∀ i < k, ∃ d ∈ F i, 0 < d ∧
    F (i + 1) = Subfield.closure (insert (√d) (F i : Set ℝ))

/-- The splitting field inside the real numbers. -/
abbrev field {K : Subfield ℝ} (f : K[X]) : IntermediateField K ℝ := adjoin K (f.rootSet ℝ)

/-- Step 1 for any splitting field `L`. Cauchy's theorem and the transitive action on the roots give an
element of order `p` that moves the root `a`; its fixed field is `D`. -/
theorem fixed_field {K L : Type*} [Field K] [Field L] [Algebra K L] {f : K[X]} (irr : Irreducible f)
    (sep : f.Separable) [sp : IsSplittingField K L f] {a : L} (root : aeval a f = 0) {p : ℕ}
    (hp : p.Prime) (dvd : p ∣ finrank K L) :
    ∃ D : IntermediateField K L, IsGalois D L ∧ finrank D L = p ∧ D⟮a⟯ = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : a ∈ f.rootSet L := mem_rootSet.mpr ⟨irr.ne_zero, root⟩
  have fd : FiniteDimensional K L := IsSplittingField.finiteDimensional L f
  have gal : IsGalois K L := IsGalois.of_separable_splitting_field sep
  have cor := Galois.Correspondence.correspondence (K := K) (L := L)
  -- Cauchy's theorem
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := L ≃ₐ[K] L) p
    (by rw [IsGalois.card_aut_eq_finrank]; exact dvd)
  -- `σ` moves some root `x`
  obtain ⟨x, hx, mv⟩ : ∃ x ∈ f.rootSet L, σ x ≠ x := by
    by_contra! h
    rw [First.W7Symmetry.Roots.step2 sp h, orderOf_one] at hσ
    exact hp.one_lt.ne hσ
  -- which is `τ(a)`
  obtain ⟨_, ⟨τ, rfl⟩, hτ⟩ := PrimeDegree.transitive irr sep (L := L) ⟨a, ha⟩ ⟨x, hx⟩
  have hτ : τ a = x :=
    (Shared.acts (PrimeDegree.roots f) τ ⟨a, ha⟩).symm.trans (congrArg Subtype.val hτ)
  let ρ : L ≃ₐ[K] L := MulAut.conj τ⁻¹ σ
  have ordρ : orderOf ρ = p :=
    (orderOf_injective (MulAut.conj τ⁻¹).toMonoidHom (MulAut.conj τ⁻¹).injective σ).trans hσ
  have mvρ : ρ a ≠ a := by
    intro h
    have e : ρ a = τ.symm (σ (τ a)) := by
      change (τ⁻¹ * σ * τ⁻¹⁻¹) a = _
      rw [inv_inv]; rfl
    rw [e, hτ, AlgEquiv.symm_apply_eq, hτ] at h
    exact mv h
  -- the fixed field
  let D := fixedField (Subgroup.zpowers ρ)
  have degD : finrank D L = p := by
    rw [(cor.2.2.2.2 _).2.1, Nat.card_zpowers, ordρ]
  have aD : a ∉ D := fun h => mvρ ((mem_fixedField_iff _ _).mp h ρ (Subgroup.mem_zpowers ρ))
  have fdD : FiniteDimensional D L := FiniteDimensional.right K D L
  refine ⟨D, (cor.2.2.2.2 _).1, degD, ?_⟩
  have dv : finrank D D⟮a⟯ ∣ p := degD ▸ ⟨_, (finrank_mul_finrank D D⟮a⟯ L).symm⟩
  rcases (Nat.dvd_prime hp).mp dv with h | h
  · refine absurd ?_ aD
    have : a ∈ (⊥ : IntermediateField D L) :=
      finrank_eq_one_iff.mp h ▸ mem_adjoin_simple_self D a
    obtain ⟨d, hd⟩ := mem_bot.mp this
    exact hd ▸ d.2
  · exact eq_of_le_of_finrank_eq le_top (by rw [h, finrank_top', degD])

/-- Step 1. A field `F` below `L` with `L = F(α)`, Galois of degree `p`. -/
theorem step1 {K : Subfield ℝ} {f : K[X]} (irr : Irreducible f)
    (spl : (f.map (algebraMap K ℝ)).Splits) {α : ℝ} (hα : aeval α f = 0) {p : ℕ} (hp : p.Prime)
    (dvd : p ∣ finrank K (field f)) :
    ∃ F : Subfield ℝ, K ≤ F ∧ adj F α = (field f).toSubfield ∧
      IsGalois F F⟮α⟯ ∧ finrank F F⟮α⟯ = p := by
  let L := field f
  have sp : IsSplittingField K L f := adjoin_rootSet_isSplittingField spl
  let a : L := ⟨α, subset_adjoin _ _ (mem_rootSet.mpr ⟨irr.ne_zero, hα⟩)⟩
  have ha : aeval a f = 0 := L.val.injective
    ((aeval_algHom_apply L.val a f).symm.trans (hα.trans (map_zero L.val).symm))
  obtain ⟨D, galD, degD, top⟩ := fixed_field irr irr.separable ha hp dvd
  let F : Subfield ℝ := (lift D).toSubfield
  have gen : adj F α = L.toSubfield := by
    apply le_antisymm
    · exact adj_le.mpr ⟨lift_le D, a.2⟩
    · intro y hy
      have key : ∀ z : L, z ∈ D⟮a⟯ → (z : ℝ) ∈ adj F α := by
        intro z hz
        induction hz using adjoin_induction with
        | mem z hz => rw [Set.mem_singleton_iff.mp hz]; exact mem_adj F α
        | algebraMap d => exact le_adj F α ((mem_lift _).mpr d.2)
        | add _ _ _ _ h k => exact add_mem h k
        | mul _ _ _ _ h k => exact mul_mem h k
        | inv _ _ h => exact inv_mem h
      exact key ⟨y, hy⟩ (top ▸ mem_top)
  -- the same extension, written inside the real numbers
  have same : L.toSubfield = F⟮α⟯.toSubfield := by
    rw [← gen]; ext y; exact mem_simple F α y
  let i : D ≃+* F := (liftAlgEquiv D).toRingEquiv
  let j : L ≃+* F⟮α⟯ := RingEquiv.subfieldCongr same
  have com : (algebraMap F F⟮α⟯).comp (i : D →+* F) = (j : L →+* F⟮α⟯).comp (algebraMap D L) :=
    RingHom.ext fun d => Subtype.ext rfl
  exact ⟨F, fun y hy => (lift D).algebraMap_mem ⟨y, hy⟩, gen, IsGalois.of_equiv_equiv com,
    (Algebra.finrank_eq_of_equiv_equiv i j com).symm.trans degD⟩

/-- Step 2, the last part: over a larger field `E` that does not contain `α` the extension is still
Galois of degree `p`. This is `fld.symmetry.larger-base`, together with `L ∩ E = F`. -/
theorem larger {F E : Subfield ℝ} (FE : F ≤ E) {α : ℝ} {p : ℕ} (hp : p.Prime)
    [gal : IsGalois F F⟮α⟯] (deg : finrank F F⟮α⟯ = p) (out : α ∉ E) :
    IsGalois E E⟮α⟯ ∧ finrank E E⟮α⟯ = p := by
  have fd : FiniteDimensional F F⟮α⟯ := FiniteDimensional.of_finrank_pos (by rw [deg]; exact hp.pos)
  let E' : IntermediateField F ℝ := E.toIntermediateField fun x => FE x.2
  have isG : First.W7Symmetry.Torsor.IsGal F F⟮α⟯ := fun a h =>
    mem_bot.mp ((IsGalois.mem_bot_iff_fixed (F := F) a).mpr h)
  obtain ⟨-, ⟨fdE, galE⟩, -, d1, -⟩ := First.W7Symmetry.LargerBase.larger_base F⟮α⟯ E' isG
  -- the field `L ∩ E` lies between `F` and `L` and is not `L`
  let M := First.W7Symmetry.LargerBase.meet F⟮α⟯ E'
  have mul : finrank F M * finrank M F⟮α⟯ = p := (finrank_mul_finrank F M F⟮α⟯).trans deg
  have ne : finrank M F⟮α⟯ ≠ 1 := by
    intro h
    have : finrank F M = finrank F F⟮α⟯ := by rw [deg, ← mul, h, mul_one]
    have top : M = ⊤ := eq_of_le_of_finrank_eq le_top (this.trans finrank_top'.symm)
    have : AdjoinSimple.gen F α ∈ M := top ▸ mem_top
    exact out this
  have dM : finrank M F⟮α⟯ = p :=
    ((Nat.dvd_prime hp).mp (Dvd.intro_left _ mul)).resolve_left ne
  have eq : First.W7Symmetry.LargerBase.joint F⟮α⟯ E' = E'⟮α⟯ := by
    apply le_antisymm
    · refine adjoin_le_iff.mpr fun x hx => ?_
      have : F⟮α⟯ ≤ E'⟮α⟯.restrictScalars F :=
        adjoin_simple_le_iff.mpr (mem_adjoin_simple_self E' α)
      exact this hx
    · exact adjoin_simple_le_iff.mpr (subset_adjoin _ _ (mem_adjoin_simple_self F α))
  have g : IsGalois E' (First.W7Symmetry.LargerBase.joint F⟮α⟯ E') :=
    IsGalois.of_fixedField_eq_bot _ _ (eq_bot_iff.mpr fun x hx =>
      mem_bot.mpr (galE x fun g => (mem_fixedField_iff _ _).mp hx g trivial))
  rw [eq] at g d1
  exact ⟨g, d1.trans dM⟩

/-- Steps 2 and 3 for one radical: if `α` appears in the step from `E` to `E(b)`, and `E(α)` is Galois of
prime degree `p` over `E`, then `p = 2`. -/
theorem radical {E : Subfield ℝ} {α b : ℝ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (gal : IsGalois E E⟮α⟯) (deg : finrank E E⟮α⟯ = p) (out : α ∉ E) (hb : b ^ q ∈ E)
    (hα : α ∈ adj E b) : p = 2 := by
  have bE : b ∉ E := fun h => out (adj_le.mpr ⟨le_rfl, h⟩ hα)
  let c : E := ⟨b ^ q, hb⟩
  obtain ⟨irrb, degb⟩ := real_root E q hq b bE c rfl
  have fd : FiniteDimensional E E⟮b⟯ :=
    FiniteDimensional.of_finrank_pos (by rw [degb]; exact hq.pos)
  -- `p` divides `q`, so `p = q` and `E(b) = LE`
  have le : E⟮α⟯ ≤ E⟮b⟯ := adjoin_simple_le_iff.mpr ((mem_simple E b α).mp hα)
  have dv : p ∣ q := by rw [← deg, ← degb]; exact finrank_dvd_of_le_right le
  have pq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp dv
  subst pq
  have same : E⟮α⟯ = E⟮b⟯ := eq_of_le_of_finrank_eq le (by rw [deg, degb])
  have gal' : IsGalois E E⟮b⟯ := same ▸ gal
  by_contra p2
  have p3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm p2)
  -- all roots of the minimal polynomial `x ^ p - b ^ p` lie in the real field `E(b)`
  let β : E⟮b⟯ := AdjoinSimple.gen E b
  have rootb : aeval β (X ^ p - C c : E[X]) = 0 := by
    apply (algebraMap E⟮b⟯ ℝ).injective
    rw [← aeval_algebraMap_apply, map_zero]
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have minb : minpoly E β = X ^ p - C c :=
    (minpoly.eq_of_irreducible_of_monic irrb rootb (monic_X_pow_sub_C c hq.ne_zero)).symm
  have spl : ((X ^ p - C c : E[X]).map (algebraMap E E⟮b⟯)).Splits :=
    minb ▸ gal'.to_normal.splits β
  -- but `e ^ (2πi/p) b` is a root and is not real
  let j : E⟮b⟯ →+* ℂ := Complex.ofRealHom.comp (algebraMap E⟮b⟯ ℝ)
  let ω := Complex.exp (2 * Real.pi * Complex.I / p)
  have pC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ωp : ω ^ p = 1 := by
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_two_pi_mul_I using 2
    field_simp
  have ωim : ω.im ≠ 0 := by
    have : ω = Complex.exp (((2 * Real.pi / p : ℝ) : ℂ) * Complex.I) := by
      unfold ω; congr 1; push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_im]
    have p3' : (2 : ℝ) < p := by exact_mod_cast p3
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have b0 : b ≠ 0 := by rintro rfl; exact bE E.zero_mem
  have complex_root :
      (((X ^ p - C c : E[X]).map (algebraMap E E⟮b⟯)).map j).IsRoot (b * ω) := by
    have hj : j (algebraMap E E⟮b⟯ c) = (b : ℂ) ^ p := by
      change (((b ^ p : ℝ)) : ℂ) = _
      rw [Complex.ofReal_pow]
    rw [Polynomial.map_map, IsRoot, eval_map, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      RingHom.comp_apply, hj, mul_pow, ωp, mul_one, sub_self]
  obtain ⟨y, hy⟩ := spl.mem_range_of_isRoot
    (map_ne_zero (monic_X_pow_sub_C c hq.ne_zero).ne_zero) complex_root
  have im := congrArg Complex.im hy
  rw [Complex.im_ofReal_mul] at im
  exact mul_ne_zero b0 ωim (im.symm.trans (Complex.ofReal_im _))

/-- Step 2, the first part: the radicals are adjoined to `F`, and each is divided into steps of prime
degree. -/
theorem refined {K F : Subfield ℝ} (KF : K ≤ F) {m : ℕ} {G : ℕ → Subfield ℝ} (h : RealChain K m G) :
    ∃ B : Subfield ℝ, G m ≤ B ∧ Relation.ReflTransGen Step F B := by
  have chain : ∀ i ≤ m, Relation.ReflTransGen Step F (F ⊔ G i) := by
    intro i
    induction i with
    | zero => intro _; rw [h.1, sup_eq_left.mpr KF]
    | succ i ih =>
      intro hi
      obtain ⟨a, n, hn, ha, eq⟩ := h.2 i hi
      have next := refine_radical n (F ⊔ G i) a hn ((le_sup_right : G i ≤ F ⊔ G i) ha)
      have same : adj (F ⊔ G i) a = F ⊔ G (i + 1) := by
        change G (i + 1) = adj (G i) a at eq
        rw [eq]
        apply le_antisymm
        · exact adj_le.mpr ⟨sup_le_sup le_rfl (le_adj _ _),
            (le_sup_right : adj (G i) a ≤ _) (mem_adj _ _)⟩
        · exact sup_le (le_sup_left.trans (le_adj _ _))
            (adj_le.mpr ⟨le_sup_right.trans (le_adj _ _), mem_adj _ _⟩)
      rw [same] at next
      exact (ih (by omega)).trans next
  exact ⟨_, le_sup_right, chain m le_rfl⟩

/-- Steps 1 to 3: from (a) follows that no odd prime divides the degree. -/
theorem a_to_b {K : Subfield ℝ} {f : K[X]} (irr : Irreducible f)
    (spl : (f.map (algebraMap K ℝ)).Splits)
    (h : ∃ m F, RealChain K m F ∧ ∃ x ∈ F m, aeval x f = 0) :
    ∃ n : ℕ, finrank K (field f) = 2 ^ n := by
  obtain ⟨m, G, chain, α, hα, root⟩ := h
  have sp : IsSplittingField K (field f) f := adjoin_rootSet_isSplittingField spl
  have fd : FiniteDimensional K (field f) := IsSplittingField.finiteDimensional _ f
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd finrank_pos.ne' fun {p} hp dvd => ?_⟩
  obtain ⟨F, KF, -, gal, deg⟩ := step1 irr spl root hp dvd
  obtain ⟨B, GB, steps⟩ := refined KF chain
  have start : α ∉ F := by
    intro h
    have : F⟮α⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨⟨α, h⟩, rfl⟩)
    rw [this, IntermediateField.finrank_bot] at deg
    exact hp.one_lt.ne deg
  -- the first step in which `α` appears
  by_contra p2
  have none : F ≤ B ∧ α ∉ B := by
    clear GB
    induction steps with
    | refl => exact ⟨le_rfl, start⟩
    | tail _ st ih =>
      rename_i E E' _
      obtain ⟨FE, out⟩ := ih
      obtain ⟨q, hq, b, hb, rfl⟩ := st
      refine ⟨FE.trans (le_adj _ _), fun hin => p2 ?_⟩
      obtain ⟨galE, degE⟩ := larger FE hp deg out
      exact radical hp hq galE degE out hb hin
  exact none.2 (GB hα)

/-- Step 4. Solve the quadratic equation of a generator `x`: with `x² + b x + c = 0` and `w = 2x + b` the
element `d = w² = b² - 4c` lies in the field before. -/
theorem solve_quadratic {E : Type*} [Field E] [CharZero E] [Algebra E ℝ] (E' : IntermediateField E ℝ)
    (h2 : finrank E E' = 2) :
    ∃ (d : E) (w : ℝ), w ^ 2 = algebraMap E ℝ d ∧ w ≠ 0 ∧ E⟮w⟯ = E' := by
  have fd : FiniteDimensional E E' := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨x, hx, out⟩ : ∃ x ∈ E', x ∉ (⊥ : IntermediateField E ℝ) := by
    by_contra! h
    rw [le_bot_iff.mp (show E' ≤ ⊥ from h), IntermediateField.finrank_bot] at h2
    omega
  -- an element outside the lower field generates
  have gen (y : ℝ) (hy : y ∈ E') (out : y ∉ (⊥ : IntermediateField E ℝ)) : E⟮y⟯ = E' := by
    have le : E⟮y⟯ ≤ E' := adjoin_simple_le_iff.mpr hy
    refine eq_of_le_of_finrank_eq le ?_
    have dv : finrank E E⟮y⟯ ∣ 2 := h2 ▸ finrank_dvd_of_le_right le
    rcases (Nat.dvd_prime Nat.prime_two).mp dv with h | h
    · exact absurd (adjoin_simple_eq_bot_iff.mp (finrank_eq_one_iff.mp h)) out
    · rw [h, h2]
  have int : IsIntegral E x := by
    have := (Algebra.IsIntegral.isIntegral (R := E) (⟨x, hx⟩ : E')).map E'.val
    exact this
  have deg : (minpoly E x).natDegree = 2 := by rw [← adjoin.finrank int, gen x hx out, h2]
  let b := (minpoly E x).coeff 1
  let c := (minpoly E x).coeff 0
  have eq : x ^ 2 + algebraMap E ℝ b * x + algebraMap E ℝ c = 0 := by
    have h := minpoly.aeval E x
    rw [(minpoly.monic int).as_sum, deg] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul, map_pow, aeval_X,
      aeval_C, pow_zero, pow_one, mul_one, zero_add] at h
    linear_combination h
  have two : algebraMap E ℝ 2 = 2 := map_ofNat _ 2
  have four : algebraMap E ℝ 4 = 4 := map_ofNat _ 4
  have hw : 2 * x + algebraMap E ℝ b ∉ (⊥ : IntermediateField E ℝ) := by
    intro h
    obtain ⟨e, he⟩ := mem_bot.mp h
    refine out (mem_bot.mpr ⟨(e - b) / 2, ?_⟩)
    rw [map_div₀, map_sub, he, two]
    ring
  refine ⟨b ^ 2 - 4 * c, 2 * x + algebraMap E ℝ b, ?_, ?_, gen _ ?_ hw⟩
  · rw [map_sub, map_mul, map_pow, four]
    linear_combination 4 * eq
  · intro h
    exact hw (h ▸ zero_mem _)
  · refine E'.add_mem ?_ (E'.algebraMap_mem b)
    rw [← two]
    exact E'.mul_mem (E'.algebraMap_mem 2) hx

/-- Step 4. A step of degree 2 adjoins the square root of an element that is positive, because it is the
square of a real number different from 0. -/
theorem quadratic_step {K : Subfield ℝ} {E E' : IntermediateField K ℝ} (le : E ≤ E')
    (h2 : finrank E (extendScalars le) = 2) :
    ∃ d ∈ E.toSubfield, 0 < d ∧
      E'.toSubfield = Subfield.closure (insert (√d) (E.toSubfield : Set ℝ)) := by
  obtain ⟨d, w, hw, w0, eq⟩ := solve_quadratic (extendScalars le) h2
  have hd : (d : ℝ) = w ^ 2 := hw.symm
  refine ⟨d, d.2, by rw [hd]; positivity, ?_⟩
  have e1 : E'.toSubfield = adj E.toSubfield w := by
    ext x
    rw [mem_simple]
    exact (SetLike.ext_iff.mp eq x).symm
  rw [e1, hd, Real.sqrt_sq_eq_abs]
  change _ = adj E.toSubfield |w|
  rcases abs_choice w with e | e <;> rw [e]
  apply le_antisymm
  · exact adj_le.mpr ⟨le_adj _ _, neg_mem_iff.mp (mem_adj _ _)⟩
  · exact adj_le.mpr ⟨le_adj _ _, neg_mem (mem_adj _ _)⟩

/-- Step 4. From (b) follows (c). -/
theorem b_to_c {K : Subfield ℝ} (L : IntermediateField K ℝ) [FiniteDimensional K L] [IsGalois K L]
    (h : ∃ n : ℕ, finrank K L = 2 ^ n) :
    ∃ k F, SquareRootChain K L.toSubfield k F := by
  obtain ⟨n, hn⟩ := h
  have cor := Galois.Correspondence.correspondence (K := K) (L := L)
  have card : Nat.card (⊤ : Subgroup (L ≃ₐ[K] L)) = 2 ^ n := by
    rw [Subgroup.card_top, IsGalois.card_aut_eq_finrank, hn]
  -- the chain of subgroups
  obtain ⟨J, j0, jn, hJ⟩ := N3Reach.GaloisCriterion.subgroup_chain (⊥ : Subgroup (L ≃ₐ[K] L)) n ⊤
    bot_le (by rw [card, Subgroup.card_bot, one_mul]) ⟨n, card⟩
  -- the chain of fields
  let M (i : ℕ) : IntermediateField K ℝ := lift (fixedField (J i))
  have hdeg (i : ℕ) : finrank K (M i) = (J i).index := by
    rw [← (cor.2.2.2.2 (J i)).2.2]
    exact (liftAlgEquiv (fixedField (J i))).toLinearEquiv.finrank_eq.symm
  refine ⟨n, fun i => (M i).toSubfield, ?_, ?_, fun i hi => ?_⟩
  · have : M 0 = ⊥ := finrank_eq_one_iff.mp (by rw [hdeg, j0, Subgroup.index_top])
    ext x
    change x ∈ M 0 ↔ _
    rw [this, mem_bot]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  · change (lift (fixedField (J n))).toSubfield = _
    rw [jn, IntermediateField.fixedField_bot, lift_top]
  · obtain ⟨-, le, hc⟩ := hJ i hi
    have hle : M i ≤ M (i + 1) := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, cor.2.2.1 le hy, rfl⟩
    refine quadratic_step hle ?_
    have h1 := finrank_bot_mul_relfinrank hle
    rw [relfinrank_eq_finrank_of_le hle, hdeg i, hdeg (i + 1)] at h1
    have h2 := (J i).index_mul_card.trans (J (i + 1)).index_mul_card.symm
    rw [hc, ← h1] at h2
    have p1 : 0 < (J i).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have p2 : 0 < Nat.card (J (i + 1)) := Nat.card_pos
    refine (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos p1 p2) ?_).symm
    linarith

/-- If all complex roots are real, the polynomial falls into linear factors over `ℝ`. -/
theorem splits_real {K : Type*} [Field K] [Algebra K ℝ] {f : K[X]}
    (real : ∀ z : ℂ, aeval z f = 0 → ∃ x : ℝ, (x : ℂ) = z) : (f.map (algebraMap K ℝ)).Splits := by
  refine Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz => ?_
  have h := isRoot_of_mem_roots hz
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, IsRoot, eval_map_algebraMap] at h
  exact real z h

/-- `fld.radical.real-by-real.proof`. `K` is a subfield of `ℝ`, the complex roots of the irreducible
polynomial `f` are real, and `L = adjoin K (f.rootSet ℝ)` is its splitting field in `ℝ`. (a) Some root
lies in the last field of a chain of real radicals; (b) `[L : K]` is a power of 2; (c) a chain of square
roots of positive elements leads from `K` to `L`. These are equivalent, and if the degree of `f` is not a
power of 2, then no chain of real radicals reaches a root. -/
theorem main (K : Subfield ℝ) (f : K[X]) (irr : Irreducible f)
    (real : ∀ z : ℂ, aeval z f = 0 → ∃ x : ℝ, (x : ℂ) = z) :
    IsSplittingField K (adjoin K (f.rootSet ℝ)) f ∧
    [∃ m F, RealChain K m F ∧ ∃ x ∈ F m, aeval x f = 0,
      ∃ n : ℕ, finrank K (adjoin K (f.rootSet ℝ)) = 2 ^ n,
      ∃ k F, SquareRootChain K (adjoin K (f.rootSet ℝ)).toSubfield k F].TFAE ∧
    ((¬ ∃ n : ℕ, f.natDegree = 2 ^ n) →
      ∀ m F, RealChain K m F → ∀ x ∈ F m, aeval x f ≠ 0) := by
  have spl := splits_real real
  have sp : IsSplittingField K (field f) f := adjoin_rootSet_isSplittingField spl
  have fd : FiniteDimensional K (field f) := IsSplittingField.finiteDimensional _ f
  have gal : IsGalois K (field f) := IsGalois.of_separable_splitting_field irr.separable
  refine ⟨sp, ?_, fun no m F chain x hx root => no ?_⟩
  · tfae_have 1 → 2 := a_to_b irr spl
    tfae_have 2 → 3 := b_to_c (field f)
    tfae_have 3 → 1 := by
      -- Step 5
      rintro ⟨k, F, h0, hk, st⟩
      obtain ⟨x, hx⟩ := spl.exists_eval_eq_zero
        (by rw [degree_map]; exact (degree_pos_of_irreducible irr).ne')
      rw [eval_map_algebraMap] at hx
      refine ⟨k, F, ⟨h0, fun i hi => ?_⟩, x, ?_, hx⟩
      · obtain ⟨d, hd, pos, eq⟩ := st i hi
        exact ⟨√d, 2, by norm_num, by rwa [Real.sq_sqrt pos.le], eq⟩
      · rw [hk]
        exact subset_adjoin K _ (mem_rootSet.mpr ⟨irr.ne_zero, hx⟩)
    tfae_finish
  · -- the degree of `f` divides `[L : K]`
    obtain ⟨n, hn⟩ := a_to_b irr spl ⟨m, F, chain, x, hx, root⟩
    have hd : f.natDegree ∣ 2 ^ n := by
      have lc : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr irr.ne_zero)
      have deg : finrank K K⟮x⟯ = f.natDegree := by
        rw [adjoin.finrank (isAlgebraic_iff_isIntegral.mp ⟨f, irr.ne_zero, root⟩),
          ← minpoly.eq_of_irreducible irr root, natDegree_mul_C lc]
      rw [← hn, ← deg]
      exact finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr
        (subset_adjoin K _ (mem_rootSet.mpr ⟨irr.ne_zero, root⟩)))
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨e, he⟩

/-- The theorem for a polynomial with rational coefficients, for use elsewhere. The least subfield of `ℝ`
is `ℚ`. If a chain of real radicals reaches a root, then the degree of the splitting field and the degree
of `f` are powers of 2. -/
theorem rational (f : ℚ[X]) (irr : Irreducible f)
    (real : ∀ z : ℂ, aeval z f = 0 → ∃ x : ℝ, (x : ℂ) = z)
    (h : ∃ m F, RealChain ⊥ m F ∧ ∃ x ∈ F m, aeval x f = 0) :
    (∃ n : ℕ, finrank ℚ (adjoin ℚ (f.rootSet ℝ)) = 2 ^ n) ∧ ∃ n : ℕ, f.natDegree = 2 ^ n := by
  have onto : Function.Surjective (algebraMap ℚ (⊥ : Subfield ℝ)) := by
    rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := (bot_le : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange) hx
    exact ⟨q, Subtype.ext hq⟩
  let e : ℚ ≃+* (⊥ : Subfield ℝ) :=
    RingEquiv.ofBijective _ ⟨(algebraMap ℚ (⊥ : Subfield ℝ)).injective, onto⟩
  let g : (⊥ : Subfield ℝ)[X] := f.map (algebraMap ℚ (⊥ : Subfield ℝ))
  have value {A : Type} [Field A] [Algebra ℚ A] [Algebra (⊥ : Subfield ℝ) A] (z : A) :
      aeval z g = aeval z f := by
    rw [aeval_def, aeval_def, eval₂_map]
    exact congrArg (fun i => eval₂ i z f) (Subsingleton.elim _ _)
  have irr' : Irreducible g := (MulEquiv.irreducible_iff (mapEquiv e)).mpr irr
  have deg : g.natDegree = f.natDegree := natDegree_map _
  have thm := main ⊥ g irr' fun z hz => real z ((value z).symm.trans hz)
  obtain ⟨m, F, chain, x, hx, root⟩ := h
  have root' : aeval x g = 0 := (value x).trans root
  constructor
  · have ab : (∃ m F, RealChain ⊥ m F ∧ ∃ x ∈ F m, aeval x g = 0) →
        ∃ n : ℕ, finrank (⊥ : Subfield ℝ) (adjoin (⊥ : Subfield ℝ) (g.rootSet ℝ)) = 2 ^ n :=
      (thm.2.1.out 1 2).mp
    obtain ⟨n, hn⟩ := ab ⟨m, F, chain, x, hx, root'⟩
    refine ⟨n, Eq.trans ?_ hn⟩
    have sets : g.rootSet ℝ = f.rootSet ℝ := by
      ext y
      rw [mem_rootSet, mem_rootSet, value, and_iff_right irr'.ne_zero, and_iff_right irr.ne_zero]
    have same : (adjoin ℚ (f.rootSet ℝ)).toSubfield =
        (adjoin (⊥ : Subfield ℝ) (g.rootSet ℝ)).toSubfield := by
      rw [adjoin_toSubfield, adjoin_toSubfield, sets]
      congr 2
      ext y
      constructor
      · rintro ⟨q, rfl⟩; exact ⟨e q, rfl⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨r, rfl⟩ := onto q
        exact ⟨r, rfl⟩
    exact Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.subfieldCongr same)
      (RingHom.ext fun q => Subtype.ext rfl)
  · by_contra no
    exact thm.2.2 (by rwa [deg]) m F chain x hx root'

end

end Arche.Lessons.Next.N3Radicals.RealByReal
