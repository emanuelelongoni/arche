import Arche.Lessons.Next.N3Reach.FoldDegree
import Arche.Lessons.Next.N3Reach.OneRoot
import Arche.Lessons.Galois.Cyclotomic

/-! Polygons that can be drawn with folds, steps 1 to 3: the field of `cos (2π/n)`, and the degree
of a number that can be reached. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.FoldNecessary

open Module EuclideanGeometry Polynomial IntermediateField
open Arche.Straightedge Arche.Straightedge.Figure
open Arche.Lessons.Constructions.Fold Arche.Lessons.Next.N3Reach.Fold

/-! ### Step 1 -/

/-- The real numbers inside the complex numbers. -/
def toC : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ

/-- The real field `M = ℚ(c)` with `c = 2 cos (2π/n)`. -/
def M (n : ℕ) : FieldR := ℚ⟮2 * Real.cos (2 * Real.pi / n)⟯

lemma cos_mem (n : ℕ) : Real.cos (2 * Real.pi / n) ∈ M n := by
  have h := div_mem (mem_adjoin_simple_self ℚ (2 * Real.cos (2 * Real.pi / n)))
    (by norm_num : (2 : ℝ) ∈ ℚ⟮2 * Real.cos (2 * Real.pi / n)⟯)
  rwa [mul_div_cancel_left₀ _ two_ne_zero] at h

lemma abelian {L A : Type*} [Field L] [Algebra ℚ L] [IsGalois ℚ L] [CommGroup A]
    (e : Gal(L/ℚ) ≃* A) : IsAbelianGalois ℚ L :=
  { is_comm := ⟨fun s t => e.injective (by rw [map_mul, map_mul, mul_comm])⟩ }

/-- fld.galois.cyclotomic: the group is that of the units modulo `n`, so it is commutative. -/
lemma cyclotomic (n : ℕ) [NeZero n] :
    finrank ℚ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / n)⟯ = n.totient ∧
    IsAbelianGalois ℚ ℚ⟮Complex.exp (2 * Real.pi * Complex.I / n)⟯ := by
  obtain ⟨-, degree, gal, e, -⟩ := Galois.Cyclotomic.cyclotomicField n
  exact ⟨degree, abelian e⟩

/-- The number `ζ` is a root of `X² - c X + 1`, the number `c` lies in `ℚ(ζ)`, and `ζ` is not real. -/
lemma zeta {n : ℕ} (hn : 3 ≤ n) :
    let c : ℝ := 2 * Real.cos (2 * Real.pi / n)
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    z^2 - (c : ℂ) * z + 1 = 0 ∧ (c : ℂ) ∈ ℚ⟮z⟯ ∧ ∀ x : ℝ, (x : ℂ) ≠ z := by
  intro c z
  have form : z = Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I) := by
    simp only [z]; congr 1; push_cast; ring
  have pos : 0 < Real.sin (2 * Real.pi / n) := by
    have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have sum : (c : ℂ) = z + z⁻¹ := by
    rw [form, ← Complex.exp_neg, ← neg_mul]
    simp only [c, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
    exact Complex.two_cos _
  have nz : z ≠ 0 := Complex.exp_ne_zero _
  refine ⟨by rw [sum]; field_simp; ring, ?_, fun x h => ?_⟩
  · have h := mem_adjoin_simple_self ℚ z
    rw [sum]
    exact add_mem h (inv_mem h)
  · have im := congrArg Complex.im h
    rw [form, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at im
    exact pos.ne im

/-- Step 1. `M` is Galois over `ℚ` with a commutative group, and its degree is `φ(n)/2`. -/
theorem cosine_field {n : ℕ} (hn : 3 ≤ n) :
    IsAbelianGalois ℚ (M n) ∧ 2 * finrank ℚ (M n) = n.totient := by
  have : NeZero n := ⟨by omega⟩
  let c : ℝ := 2 * Real.cos (2 * Real.pi / n)
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  obtain ⟨quad, cz, nonreal⟩ : z^2 - (c : ℂ) * z + 1 = 0 ∧ (c : ℂ) ∈ ℚ⟮z⟯ ∧
      ∀ x : ℝ, (x : ℂ) ≠ z := zeta hn
  obtain ⟨degree, abel⟩ : finrank ℚ ℚ⟮z⟯ = n.totient ∧ IsAbelianGalois ℚ ℚ⟮z⟯ := cyclotomic n
  -- a commutative group has only normal subgroups, so `M` is Galois and its group is a quotient
  have inside : M n ≤ ℚ⟮z⟯.comap toC := adjoin_simple_le_iff.mpr cz
  let f : M n →ₐ[ℚ] ℚ⟮z⟯ :=
    (toC.comp (M n).val).codRestrict ℚ⟮z⟯.toSubalgebra fun x => inside x.property
  refine ⟨IsAbelianGalois.of_algHom f, ?_⟩
  let N : IntermediateField ℚ ℂ := (M n).map toC
  have NL : N ≤ ℚ⟮z⟯ := by rintro _ ⟨x, hx, rfl⟩; exact inside hx
  have cN : (c : ℂ) ∈ N := ⟨c, mem_adjoin_simple_self ℚ c, rfl⟩
  have dN : finrank ℚ (M n) = finrank ℚ N := ((M n).equivMap toC).toLinearEquiv.finrank_eq
  let P : N[X] := X^2 - C ⟨c, cN⟩ * X + 1
  have pd : P.natDegree = 2 := by unfold P; compute_degree!
  have p0 : P ≠ 0 := by intro h; simp [h] at pd
  have pz : aeval z P = 0 := by
    simp only [P, map_add, map_sub, map_mul, map_pow, map_one, aeval_X, aeval_C]
    exact quad
  have int : IsIntegral N z := isAlgebraic_iff_isIntegral.mp ⟨P, p0, pz⟩
  have two : finrank N N⟮z⟯ = 2 := by
    rw [adjoin.finrank int]
    apply (pd ▸ natDegree_le_of_dvd (minpoly.dvd N z pz) p0).antisymm
    apply (minpoly.two_le_natDegree_iff int).mpr
    rintro ⟨⟨_, x, _, rfl⟩, h⟩
    exact nonreal x h
  have whole : N⟮z⟯.restrictScalars ℚ = ℚ⟮z⟯ := by
    apply le_antisymm
    · intro x hx
      have : N⟮z⟯ ≤ extendScalars NL :=
        adjoin_simple_le_iff.mpr (mem_adjoin_simple_self ℚ z)
      exact this hx
    · exact adjoin_simple_le_iff.mpr (mem_adjoin_simple_self N z)
  have tower : finrank ℚ N * finrank N N⟮z⟯ = finrank ℚ (N⟮z⟯.restrictScalars ℚ) :=
    finrank_mul_finrank ℚ N N⟮z⟯
  rw [whole, degree, two, ← dN] at tower
  omega

/-! ### Step 2 -/

/-- Real fields `ℚ = F₀ ⊆ F₁ ⊆ ⋯ ⊆ F_r` in which each step has degree at most 3. -/
inductive Steps : FieldR → Prop
  | start : Steps ⊥
  | step {F : FieldR} (E : IntermediateField F ℝ) : Steps F → 0 < finrank F E →
      finrank F E ≤ 3 → Steps (E.restrictScalars ℚ)

/-- One more number of degree at most 3. -/
lemma Steps.adjoin {F : FieldR} (h : Steps F) {x : ℝ} (int : IsIntegral F x)
    (deg : finrank F F⟮x⟯ ≤ 3) :
    ∃ E : FieldR, Steps E ∧ F ≤ E ∧ ∀ y ∈ F⟮x⟯, y ∈ E := by
  have := adjoin.finiteDimensional int
  exact ⟨_, .step F⟮x⟯ h finrank_pos deg, fun y hy => F⟮x⟯.algebraMap_mem ⟨y, hy⟩, fun _ hy => hy⟩

/-- A point that needs one square root. -/
lemma Steps.sqrt {F : FieldR} (h : Steps F) {x y : ℝ} (p : OneRoot.OneSqrt F (x, y)) :
    ∃ E : FieldR, Steps E ∧ F ≤ E ∧ Defined E (point x y) := by
  obtain ⟨d, hd, d0, hx, hy⟩ := p
  let P : F[X] := X^2 - C ⟨d, hd⟩
  have mon : P.Monic := monic_X_pow_sub_C _ two_ne_zero
  have root : aeval √d P = 0 := by
    simp only [P, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.mpr (Real.sq_sqrt d0)
  have int : IsIntegral F √d := ⟨P, mon, root⟩
  have deg : finrank F F⟮√d⟯ ≤ 3 := by
    rw [adjoin.finrank int]
    have := natDegree_le_of_dvd (minpoly.dvd F _ root) mon.ne_zero
    rw [show P.natDegree = 2 from natDegree_X_pow_sub_C _] at this
    omega
  obtain ⟨E, hE, le, sub⟩ := h.adjoin int deg
  exact ⟨E, hE, le, sub _ hx, sub _ hy⟩

lemma defined_mono {F E : FieldR} (le : F ≤ E) {f : Figure} (h : Defined F f) : Defined E f := by
  cases f with
  | point x y => exact ⟨le h.1, le h.2⟩
  | line a b c =>
    obtain ⟨d, hd, ⟨h1, h2, h3⟩, ne⟩ := h
    exact ⟨d, hd, ⟨le h1, le h2, le h3⟩, ne⟩
  | circle a b c => exact ⟨le h.1, le h.2.1, le h.2.2⟩

/-- A crease for marks and lines over `F` is defined over `F` or over `F(t)`, with `t` of degree at
most 3. -/
lemma Steps.crease {F : FieldR} (h : Steps F) {x₀ y₀ x₁ y₁ a b c a' b' c' p q r : ℝ}
    {ℓ : AffineSubspace ℝ Plane} (hP : Defined F (point x₀ y₀)) (hQ : Defined F (point x₁ y₁))
    (hg : Defined F (.line a b c)) (hh : Defined F (.line a' b' c'))
    (fin : {k | IsCrease !₂[x₀, y₀] a b c !₂[x₁, y₁] a' b' c' k}.Finite)
    (hℓ : IsCrease !₂[x₀, y₀] a b c !₂[x₁, y₁] a' b' c' ℓ) (ne : p ≠ 0 ∨ q ≠ 0)
    (eq : ∀ z : Plane, z ∈ ℓ ↔ L p q r (z 0) (z 1)) :
    ∃ E : FieldR, Steps E ∧ F ≤ E ∧ Defined E (.line p q r) := by
  obtain ⟨d, hd, ⟨h1, h2, h3⟩, n⟩ := hg
  obtain ⟨d', hd', ⟨h1', h2', h3'⟩, n'⟩ := hh
  simp only [← crease_scale hd hd' _ _ a b c a' b' c'] at fin hℓ
  have ne0 {x : ℝ} (hx : x ∈ F) (k : x ≠ 0) : (⟨x, hx⟩ : F) ≠ 0 :=
    fun e => k (congrArg Subtype.val e)
  obtain ⟨m, hm⟩ | ⟨t, u, line, int, deg, hu⟩ :=
    FoldDegree.fold_degree (F := F) ⟨x₀, hP.1⟩ ⟨y₀, hP.2⟩ ⟨d*a, h1⟩ ⟨d*b, h2⟩ ⟨d*c, h3⟩
      ⟨x₁, hQ.1⟩ ⟨y₁, hQ.2⟩ ⟨d'*a', h1'⟩ ⟨d'*b', h2'⟩ ⟨d'*c', h3'⟩
      (n.imp (ne0 h1) (ne0 h2)) (n'.imp (ne0 h1') (ne0 h2')) fin ℓ hℓ
  · refine ⟨F, h, le_rfl, normalise (u := m) (v := 0) (s := m) (t := 1) m.property F.zero_mem
      m.property F.one_mem (by simp) ne ?_ ?_⟩
    · simpa using (eq !₂[(m : ℝ), 0]).mp ((hm _).mpr (by simp))
    · simpa using (eq !₂[(m : ℝ), 1]).mp ((hm _).mpr (by simp))
  · obtain ⟨E, hE, le, sub⟩ := h.adjoin int deg
    have tE := sub t (mem_adjoin_simple_self F t)
    refine ⟨E, hE, le, normalise (u := 0) (v := u) (s := 1) (t := t + u) E.zero_mem (sub u hu)
      E.one_mem (E.add_mem tE (sub u hu)) (by simp) ne ?_ ?_⟩
    · simpa using (eq !₂[0, u]).mp ((line _).mpr (by simp))
    · simpa using (eq !₂[1, t + u]).mp ((line _).mpr (by simp))

/-- Step 2 for one figure: go on from any field of the chain. -/
lemma chain_from {f : Figure} (h : Drawn f) :
    ∀ F : FieldR, Steps F → ∃ E : FieldR, Steps E ∧ F ≤ E ∧ Defined E f := by
  induction h with
  | origin => exact fun F h => ⟨F, h, le_rfl, F.zero_mem, F.zero_mem⟩
  | unit => exact fun F h => ⟨F, h, le_rfl, F.one_mem, F.zero_mem⟩
  | line _ _ d ne p q m n =>
    intro F h
    obtain ⟨F₁, h₁, le₁, m⟩ := m F h
    obtain ⟨F₂, h₂, le₂, n⟩ := n F₁ h₁
    have m := defined_mono le₂ m
    exact ⟨F₂, h₂, le₁.trans le₂, normalise m.1 m.2 n.1 n.2 d ne p q⟩
  | @circle c u v s t _ _ d p m n =>
    intro F h
    obtain ⟨F₁, h₁, le₁, m⟩ := m F h
    obtain ⟨F₂, h₂, le₂, n⟩ := n F₁ h₁
    have m := defined_mono le₂ m
    refine ⟨F₂, h₂, le₁.trans le₂, ?_⟩
    have k := (swing m.1 m.2 n.1 n.2).1
    unfold Cc at p
    rwa [show u^2 + v^2 - (s-u)^2 - (t-v)^2 = c by linear_combination -p] at k
  | ll _ _ ne p q m n =>
    intro F h
    obtain ⟨F₁, h₁, le₁, m⟩ := m F h
    obtain ⟨F₂, h₂, le₂, n⟩ := n F₁ h₁
    obtain ⟨d, hd, i, _⟩ := defined_mono le₂ m
    obtain ⟨r, hr, j, _⟩ := n
    refine ⟨F₂, h₂, le₁.trans le₂, (cross i j ?_ (scale d p) (scale r q)).2.2⟩
    convert mul_ne_zero (mul_ne_zero hd hr) ne using 1
    ring
  | lc _ _ p q m n =>
    intro F h
    obtain ⟨F₁, h₁, le₁, m⟩ := m F h
    obtain ⟨F₂, h₂, le₂, n⟩ := n F₁ h₁
    obtain ⟨d, _, i, nd⟩ := defined_mono le₂ m
    obtain ⟨E, hE, le, k⟩ := h₂.sqrt (OneRoot.line_circle i nd n (scale d p) q)
    exact ⟨E, hE, (le₁.trans le₂).trans le, k⟩
  | @cc a b c e f g x y _ _ ne p q m n =>
    intro F h
    obtain ⟨F₁, h₁, le₁, m⟩ := m F h
    obtain ⟨F₂, h₂, le₂, n⟩ := n F₁ h₁
    have m := defined_mono le₂ m
    have line : L (a-e) (b-f) (c-g) x y := by unfold Cc at p q; unfold L; linear_combination p - q
    have normal : a - e ≠ 0 ∨ b - f ≠ 0 := by
      by_contra! z
      unfold L at line
      rw [z.1, z.2] at line
      obtain ne | ne | ne := ne
      · exact ne (sub_eq_zero.mp z.1)
      · exact ne (sub_eq_zero.mp z.2)
      · exact ne (by linarith)
    obtain ⟨E, hE, le, k⟩ := h₂.sqrt (OneRoot.line_circle (p := (x, y)) ⟨F₂.sub_mem m.1 n.1,
      F₂.sub_mem m.2.1 n.2.1, F₂.sub_mem m.2.2 n.2.2⟩ normal m line p)
    exact ⟨E, hE, (le₁.trans le₂).trans le, k⟩
  | fold _ _ _ _ fin hℓ ne eq hP hQ hg hh =>
    intro F h
    obtain ⟨F₁, h₁, le₁, hP⟩ := hP F h
    obtain ⟨F₂, h₂, le₂, hQ⟩ := hQ F₁ h₁
    obtain ⟨F₃, h₃, le₃, hg⟩ := hg F₂ h₂
    obtain ⟨F₄, h₄, le₄, hh⟩ := hh F₃ h₃
    obtain ⟨E, hE, le, k⟩ := h₄.crease (defined_mono ((le₂.trans le₃).trans le₄) hP)
      (defined_mono (le₃.trans le₄) hQ) (defined_mono le₄ hg) hh fin hℓ ne eq
    exact ⟨E, hE, (((le₁.trans le₂).trans le₃).trans le₄).trans le, k⟩

/-- Step 2. For the finitely many figures of a drawing there is one chain of real fields with steps
of degree at most 3 such that all marks have coordinates in the last field and all lines and
circles are defined over it. -/
theorem drawing_field (l : List Figure) (h : ∀ f ∈ l, Drawn f) :
    ∃ E : FieldR, Steps E ∧ ∀ f ∈ l, Defined E f := by
  induction l with
  | nil => exact ⟨⊥, .start, by simp⟩
  | cons f l ih =>
    obtain ⟨F, hF, all⟩ := ih fun g hg => h g (List.mem_cons_of_mem f hg)
    obtain ⟨E, hE, le, k⟩ := chain_from (h f List.mem_cons_self) F hF
    exact ⟨E, hE, List.forall_mem_cons.mpr ⟨k, fun g hg => defined_mono le (all g hg)⟩⟩

/-! ### Step 3 -/

lemma Steps.degree {F : FieldR} (h : Steps F) : ∃ a b : ℕ, finrank ℚ F = 2^a * 3^b := by
  induction h with
  | start => exact ⟨0, 0, IntermediateField.finrank_bot⟩
  | @step F E _ pos le ih =>
    obtain ⟨a, b, hab⟩ := ih
    have tower : finrank ℚ F * finrank F E = finrank ℚ (E.restrictScalars ℚ) :=
      finrank_mul_finrank ℚ F E
    rw [← tower, hab]
    obtain e | e | e : finrank F E = 1 ∨ finrank F E = 2 ∨ finrank F E = 3 := by omega
    · exact ⟨a, b, by rw [e, mul_one]⟩
    · exact ⟨a + 1, b, by rw [e]; ring⟩
    · exact ⟨a, b + 1, by rw [e]; ring⟩

lemma of_dvd {k a b : ℕ} (h : k ∣ 2^a * 3^b) : ∃ a b, k = 2^a * 3^b := by
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hy
  exact ⟨i, j, rfl⟩

/-- Step 3. If the polygon can be drawn with folds, then `φ(n) = 2^a 3^b`. -/
theorem necessary {n : ℕ} (hn : 3 ≤ n) (h : PolygonDrawn n) : ∃ a b : ℕ, n.totient = 2^a * 3^b := by
  obtain ⟨E, hE, all⟩ := drawing_field [point (Real.cos (2 * Real.pi / n)) 0] 
    (fun f hf => List.mem_singleton.mp hf ▸ h)
  have mem : Real.cos (2 * Real.pi / n) ∈ E := (all _ (List.mem_singleton_self _)).1
  obtain ⟨a, b, hab⟩ := hE.degree
  have := Module.finite_of_finrank_pos (show 0 < finrank ℚ E by rw [hab]; positivity)
  have le : M n ≤ E := adjoin_simple_le_iff.mpr (E.mul_mem (by norm_num) mem)
  have d := TowerBasis.obstruction le
  rw [hab] at d
  obtain ⟨i, j, hij⟩ := of_dvd d
  exact ⟨i + 1, j, by rw [← (cosine_field hn).2, hij]; ring⟩

end Arche.Lessons.Next.N3Reach.FoldNecessary
