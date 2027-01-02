import Arche.Lessons.Next.N11Rows.CharacterTable
import Arche.Lessons.Characters.CentralCharacter

/-!
`grp.rows.class-numbers.proof`: the rows of the character table are the homomorphisms from the centre of
the group algebra to the numbers, so the multiplication of the classes gives the table.
The class `cl C`, its chosen element `rep C` and the set `pairs C D x` of the pairs in `C × D` with the
product `x` are those of the folder `Arche.Lessons.Characters`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.ClassNumbers
open Module Representation Finset MonoidAlgebra
open Arche.Lessons.Induction.Support (Irr irr_one)
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Characters.Shared (cl rep rep_eq same z)
open Characters.CentralCharacter (ω scalar pairs counts productZ)
open Characters.GroupAlgebra (coords classes)
open CharacterTable (Mats act R e act_apply act_e act_e_ne blocks)
open scoped Classical ComplexConjugate

universe v u
variable {G : Type v} [Group G] [Fintype G]

/-- The number `n_{CDE}`: how many pairs in `C × D` have the product `rep E`. -/
def num (C D E : ConjClasses G) : ℕ := (pairs C D (rep E)).card

/-- The families `(w_C)` of the statement. -/
def IsFamily (w : ConjClasses G → ℂ) : Prop :=
  w (ConjClasses.mk 1) = 1 ∧ ∀ C D, w C * w D = ∑ E, (num C D E : ℂ) * w E

/-- The family `|C| χ(C) / χ(e)`. -/
def family (χ : G → ℂ) (C : ConjClasses G) : ℂ := (cl C).card * χ (rep C) / χ 1

/-! ### The class sums -/

/-- The class sum `z_C`. -/
def zs (C : ConjClasses G) : MonoidAlgebra ℂ G := ∑ g ∈ cl C, single g 1

lemma coords_zs (C : ConjClasses G) (g : G) :
    coords (zs C) g = if ConjClasses.mk g = C then 1 else 0 := by
  have h (x : G) : coords (single x (1 : ℂ)) g = if x = g then 1 else 0 := by
    change (single x (1 : ℂ)).coeff g = _
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [eq_comm]
  rw [zs, map_sum, Finset.sum_apply]
  simp_rw [h]
  simp [cl]

/-- `z_C z_D = ∑ n_{CDE} z_E`: the number of pairs with the product `w` is constant on the classes. -/
lemma zs_mul (C D : ConjClasses G) : zs C * zs D = ∑ E, (num C D E : ℂ) • zs E := by
  let ρ : Representation ℂ G (MonoidAlgebra ℂ G) :=
    (Algebra.lmul ℂ (MonoidAlgebra ℂ G)).toMonoidHom.comp (MonoidAlgebra.of ℂ G)
  have hz (C : ConjClasses G) : z ρ C = Algebra.lmul ℂ (MonoidAlgebra ℂ G) (zs C) := by
    rw [zs, map_sum]; rfl
  have h := LinearMap.congr_fun (productZ ρ C D) 1
  simp_rw [hz, ← map_mul, ← map_smul, ← map_sum] at h
  simpa [num] using h

lemma zs_central (C : ConjClasses G) : zs C ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  refine Subalgebra.mem_center_iff.mpr fun b => ?_
  induction b using MonoidAlgebra.induction_on with
  | of g =>
    rw [zs, mul_sum, sum_mul]
    refine sum_bij' (fun x _ => g * x * g⁻¹) (fun x _ => g⁻¹ * x * g) ?_ ?_
      (by intros; group) (by intros; group) ?_
    · intro x hx
      simpa [cl, Characters.Shared.conjMk] using hx
    · intro x hx
      have := Characters.Shared.conjMk g⁻¹ x
      rw [inv_inv] at this
      simpa [cl, this] using hx
    · intro x _
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

lemma zs_one : zs (ConjClasses.mk (1 : G)) = 1 := by
  have : cl (ConjClasses.mk (1 : G)) = {1} := by
    ext x
    simp [cl, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, mul_inv_eq_one, mul_eq_left]
  rw [zs, this, sum_singleton]; rfl

/-- The centre of the group algebra. -/
abbrev Z (G : Type v) [Group G] : Subalgebra ℂ (MonoidAlgebra ℂ G) := Subalgebra.center ℂ _

lemma zs_independent : LinearIndependent ℂ fun C : ConjClasses G => (⟨zs C, zs_central C⟩ : Z G) := by
  refine .of_comp (coords.toLinearMap.comp (Z G).val.toLinearMap) ?_
  rw [Fintype.linearIndependent_iff]
  intro a h C
  have h' := congrFun h (rep C)
  change (∑ D, a D • coords (zs D)) (rep C) = 0 at h'
  rw [Finset.sum_apply] at h'
  simpa [coords_zs, rep_eq] using h'

/-- Step 1: the class sums are a basis of the centre. -/
def b (G : Type v) [Group G] [Fintype G] : Basis (ConjClasses G) ℂ (Z G) :=
  basisOfLinearIndependentOfCardEqFinrank zs_independent classes.symm

lemma b_val (C : ConjClasses G) : (b G C : MonoidAlgebra ℂ G) = zs C := by
  simp [b]

lemma b_mul (C D : ConjClasses G) : b G C * b G D = ∑ E, (num C D E : ℂ) • b G E := by
  apply Subtype.ext
  have : ((∑ E, (num C D E : ℂ) • b G E : Z G) : MonoidAlgebra ℂ G) = ∑ E, (num C D E : ℂ) • zs E := by
    rw [← Subalgebra.coe_val, map_sum]
    exact sum_congr rfl fun E _ => by rw [map_smul, Subalgebra.coe_val, b_val]
  rw [this, ← zs_mul, ← b_val, ← b_val]; rfl

lemma b_one : b G (ConjClasses.mk 1) = 1 := Subtype.ext ((b_val _).trans zs_one)

/-- Step 1: a family is the same as a homomorphism of algebras from the centre to `ℂ`. -/
lemma family_iff (w : ConjClasses G → ℂ) :
    IsFamily w ↔ ∃ W : Z G →ₐ[ℂ] ℂ, ∀ C, W (b G C) = w C := by
  constructor
  · rintro ⟨one, mul⟩
    let L : Z G →ₗ[ℂ] ℂ := (b G).constr ℂ w
    have hL (C : ConjClasses G) : L (b G C) = w C := (b G).constr_basis ℂ w C
    have h : (LinearMap.mul ℂ (Z G)).compr₂ L = (LinearMap.mul ℂ ℂ).compl₁₂ L L := by
      refine LinearMap.ext_basis (b G) (b G) fun C D => ?_
      change L (b G C * b G D) = L (b G C) * L (b G D)
      rw [hL, hL, mul, b_mul, map_sum]
      exact sum_congr rfl fun E _ => by rw [map_smul, hL, smul_eq_mul]
    exact ⟨AlgHom.ofLinearMap L (by rw [← b_one, hL, one])
      fun x y => LinearMap.congr_fun₂ h x y, hL⟩
  · rintro ⟨W, hW⟩
    refine ⟨by rw [← hW, b_one, map_one], fun C D => ?_⟩
    rw [← hW, ← hW, ← map_mul, b_mul, map_sum]
    exact sum_congr rfl fun E _ => by rw [map_smul, hW, smul_eq_mul]

/-! ### The centre is a product of lines -/

section
variable {J : Type v} {d : J → ℕ} (alg : MonoidAlgebra ℂ G ≃ₐ[ℂ] Mats d) (pos : ∀ i, 0 < d i)

omit [Fintype G] in
/-- An element of the centre is a scalar in every block. -/
lemma scalar_block (i : J) (x : Z G) :
    ∃ t : ℂ, algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) t = alg x i := by
  have h : alg x i ∈ Subalgebra.center ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
    refine Subalgebra.mem_center_iff.mpr fun m => ?_
    have := congrArg alg ((Subalgebra.mem_center_iff (R := ℂ)).mp x.2 (alg.symm (Pi.single i m)))
    rw [map_mul, map_mul, alg.apply_symm_apply] at this
    simpa using congrFun this i
  rw [Algebra.IsCentral.center_eq_bot] at h
  exact h

include pos in
omit [Fintype G] in
lemma scalar_injective (i : J) :
    Function.Injective (algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ)) := by
  have : Nonempty (Fin (d i)) := ⟨⟨0, pos i⟩⟩
  exact (algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ)).injective

/-- The projection of the centre to the coordinate of the `i`-th block. -/
def proj (i : J) : Z G →ₐ[ℂ] ℂ where
  toFun x := (scalar_block alg i x).choose
  map_one' := scalar_injective pos i <| by
    rw [(scalar_block alg i 1).choose_spec, map_one]; simp
  map_mul' x y := scalar_injective pos i <| by
    rw [(scalar_block alg i (x * y)).choose_spec, map_mul, (scalar_block alg i x).choose_spec,
      (scalar_block alg i y).choose_spec]; simp
  map_zero' := scalar_injective pos i <| by
    rw [(scalar_block alg i 0).choose_spec, map_zero]; simp
  map_add' x y := scalar_injective pos i <| by
    rw [(scalar_block alg i (x + y)).choose_spec, map_add, (scalar_block alg i x).choose_spec,
      (scalar_block alg i y).choose_spec]; simp
  commutes' r := scalar_injective pos i <| by
    rw [(scalar_block alg i (algebraMap ℂ (Z G) r)).choose_spec]
    change alg (algebraMap ℂ (MonoidAlgebra ℂ G) r) i = _
    rw [alg.commutes]; rfl

omit [Fintype G] in
lemma proj_spec (i : J) (x : Z G) :
    algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) (proj alg pos i x) = alg x i :=
  (scalar_block alg i x).choose_spec

/-- The identity `1_i` of a block, as an element of the centre. -/
def E (i : J) : Z G := ⟨e alg i, Subalgebra.mem_center_iff.mpr fun x => alg.injective <| by
  funext j
  by_cases h : j = i
  · subst h; simp [e]
  · simp [e, h]⟩

omit [Fintype G] in
lemma proj_E (i j : J) : proj alg pos j (E alg i) = if j = i then 1 else 0 := by
  apply scalar_injective pos j
  rw [proj_spec]
  change alg (alg.symm (Pi.single i 1)) j = _
  rw [alg.apply_symm_apply]
  split_ifs with h
  · subst h; simp
  · simp [h]

omit [Fintype G] in
include pos in
/-- An element of the centre is determined by its coordinates. -/
lemma ext_proj {x y : Z G} (h : ∀ i, proj alg pos i x = proj alg pos i y) : x = y := by
  apply Subtype.ext
  apply alg.injective
  funext i
  rw [← proj_spec alg pos, ← proj_spec alg pos, h]

omit [Fintype G] in
/-- Step 2: every homomorphism from the centre to `ℂ` is the projection to one coordinate. -/
lemma hom_eq_proj [Fintype J] (W : Z G →ₐ[ℂ] ℂ) : ∃ i, W = proj alg pos i := by
  have idem (i : J) : W (E alg i) = 0 ∨ W (E alg i) = 1 := by
    have : E alg i * E alg i = E alg i := ext_proj alg pos fun j => by
      rw [map_mul, proj_E]; split_ifs <;> simp
    have h := congrArg W this
    rw [map_mul] at h
    rcases eq_or_ne (W (E alg i)) 0 with h0 | h0
    · exact .inl h0
    · exact .inr (mul_right_cancel₀ h0 (h.trans (one_mul _).symm))
  have orth (i j : J) (ne : i ≠ j) : W (E alg i) * W (E alg j) = 0 := by
    rw [← map_mul, ← map_zero W]
    congr 1
    refine ext_proj alg pos fun k => ?_
    rw [map_mul, proj_E, proj_E, map_zero]
    split_ifs with h1 h2 <;> simp_all
  have expand (x : Z G) : x = ∑ i, proj alg pos i x • E alg i := ext_proj alg pos fun j => by
    rw [map_sum]; simp [proj_E]
  have total : ∑ i, W (E alg i) = 1 := by
    have h := congrArg W (expand 1)
    simpa using h.symm
  -- exactly one of the numbers `W(1_i)` is `1`
  obtain ⟨i, hi⟩ : ∃ i, W (E alg i) = 1 := by
    by_contra! none
    rw [sum_eq_zero fun i _ => (idem i).resolve_right (none i)] at total
    exact zero_ne_one total
  have other (j : J) (ne : j ≠ i) : W (E alg j) = 0 := by
    have := orth j i ne
    rwa [hi, mul_one] at this
  refine ⟨i, AlgHom.ext fun x => ?_⟩
  conv_lhs => rw [expand x]
  rw [map_sum, sum_eq_single i]
  · rw [map_smul, hi, smul_eq_mul, mul_one]
  · intro j _ ne; rw [map_smul, other j ne, smul_zero]
  · simp

omit [Fintype G] in
/-- Different projections are different. -/
lemma proj_injective {i j : J} (h : proj alg pos i = proj alg pos j) : i = j := by
  have := DFunLike.congr_fun h (E alg i)
  rw [proj_E, proj_E, ite_eq_left rfl] at this
  by_contra ne
  rw [ite_eq_right (Ne.symm ne)] at this
  exact one_ne_zero this

/-- Step 2: the class sum `z_C` acts on the `i`-th space as `|C| χ(C) / χ(e)`. -/
lemma proj_b (irr : ∀ i, IsIrreducible (R alg i)) (i : J) (C : ConjClasses G) :
    proj alg pos i (b G C) = family (R alg i).character C := by
  have := irr i
  have : Nonempty (Fin (d i)) := ⟨⟨0, pos i⟩⟩
  have h1 : act alg i (zs C) = ω (R alg i) C • (1 : End ℂ (Fin (d i) → ℂ)) := by
    rw [← scalar, zs, map_sum]; rfl
  have h2 : act alg i (zs C) = proj alg pos i (b G C) • (1 : End ℂ (Fin (d i) → ℂ)) := by
    rw [← b_val, act_apply, ← proj_spec alg pos, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
  exact smul_left_injective ℂ (one_ne_zero : (1 : End ℂ (Fin (d i) → ℂ)) ≠ 0) (h2.symm.trans h1)

end

/-- Part (a). -/
lemma part_a (w : ConjClasses G → ℂ) : IsFamily w ↔ ∃ χ ∈ Irr ℂ G, w = family χ := by
  obtain ⟨J, _, d, alg, pos, irr, _, range, _⟩ := blocks G
  rw [family_iff, ← range]
  constructor
  · rintro ⟨W, hW⟩
    obtain ⟨i, rfl⟩ := hom_eq_proj alg pos W
    exact ⟨_, ⟨i, rfl⟩, funext fun C => (hW C).symm.trans (proj_b alg pos irr i C)⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨proj alg pos i, proj_b alg pos irr i⟩

/-- Part (a), different characters give different families. -/
lemma family_injective : Set.InjOn (family (G := G)) (Irr ℂ G) := by
  obtain ⟨J, _, d, alg, pos, irr, _, range, _⟩ := blocks G
  rw [← range]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  have : i = j := proj_injective alg pos <| AlgHom.toLinearMap_injective <| (b G).ext fun C => by
    change proj alg pos i (b G C) = proj alg pos j (b G C)
    rw [proj_b alg pos irr, proj_b alg pos irr]
    exact congrFun h C
  rw [this]

omit [Fintype G] in
lemma value {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    χ x = χ y := by
  obtain ⟨n, ρ, _, rfl⟩ := hχ
  exact same ρ x y h

lemma cl_ne (C : ConjClasses G) : ((cl C).card : ℂ) ≠ 0 := by
  exact_mod_cast (card_pos.mpr ⟨rep C, by simp [cl, rep_eq]⟩).ne'

omit [Fintype G] in
lemma one_ne {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) : χ 1 ≠ 0 := by
  obtain ⟨n, hn, h⟩ := irr_one hχ
  rw [h]; exact_mod_cast (by omega : n ≠ 0)

/-- Orthogonality, collected over the classes: `∑ |C| |χ(C)|² = |G|`. -/
lemma norm_classes {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) :
    ∑ C : ConjClasses G, ((cl C).card : ℂ) * (‖χ (rep C)‖ ^ 2 : ℝ) = Nat.card G := by
  have h : ∑ g, χ g * conj (χ g) = Nat.card G := by
    obtain ⟨n, ρ, irr, rfl⟩ := hχ
    have := CharacterDetermines.orth ρ ρ irr irr
    rw [ite_eq_left ⟨.refl _⟩, Shared.ip, inv_mul_eq_one₀ (Shared.card_ne G)] at this
    rw [← this, Nat.card_eq_fintype_card]
  rw [← h]
  refine Eq.trans ?_ (sum_fiberwise univ ConjClasses.mk fun g => χ g * conj (χ g))
  refine sum_congr rfl fun C _ => ?_
  rw [sum_congr rfl (g := fun _ => χ (rep C) * conj (χ (rep C))) fun g hg => by
    rw [value hχ ((mem_filter.mp hg).2.trans (rep_eq C).symm)]]
  rw [sum_const, nsmul_eq_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

/-- Step 3, part (b). -/
lemma part_b {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) :
    χ 1 ^ 2 = Nat.card G / ∑ C, ((‖family χ C‖ ^ 2 : ℝ) : ℂ) / (cl C).card := by
  obtain ⟨n, hn, one⟩ := irr_one hχ
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have G0 : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have sum : ∑ C, ((‖family χ C‖ ^ 2 : ℝ) : ℂ) / (cl C).card = Nat.card G / χ 1 ^ 2 := by
    rw [← norm_classes hχ, sum_div]
    refine sum_congr rfl fun C _ => ?_
    have := cl_ne C
    rw [family, one, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    push_cast
    field_simp
  rw [sum, one]
  field_simp

/-! ### Step 4: the numbers determine the table -/

/-- The class `{e}` has the numbers of a neutral element. -/
lemma num_one (D E : ConjClasses G) : num (ConjClasses.mk 1) D E = if D = E then 1 else 0 := by
  have h := b_mul (ConjClasses.mk 1) D
  rw [b_one, one_mul] at h
  have := congrArg (fun x => (b G).repr x E) h
  simp only [map_sum, map_smul, Basis.repr_self, FunLike.coe_sum, Finset.sum_apply,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply, sum_ite_eq, mem_univ,
    ite_true] at this
  rcases eq_or_ne D E with rfl | h
  · rw [ite_eq_left rfl] at this ⊢; exact_mod_cast this.symm
  · simp only [h, h.symm, ite_false] at this ⊢; exact_mod_cast this.symm

/-- `{e}` is the only class with these numbers. -/
lemma eq_one_of_num {I : ConjClasses G} (h : ∀ D E, num I D E = if D = E then 1 else 0) :
    I = ConjClasses.mk 1 := by
  have := b_mul I (ConjClasses.mk 1)
  simp_rw [h] at this
  apply (b G).injective
  rw [b_one, mul_one] at this
  rw [this]
  simp [b_one]

/-- The class of the inverses. -/
def inv (C : ConjClasses G) : ConjClasses G := ConjClasses.mk (rep C)⁻¹

omit [Fintype G] in
lemma mk_inv {x : G} {C : ConjClasses G} (h : ConjClasses.mk x = C) : ConjClasses.mk x⁻¹ = inv C := by
  have := h.trans (rep_eq C).symm
  rw [inv, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at *
  obtain ⟨c, hc⟩ := this
  exact ⟨c, by rw [← hc]; group⟩

/-- `n_{CD{e}}` is `|C|` if `D` is the class of the inverses, and `0` otherwise. -/
lemma num_inv (C D : ConjClasses G) :
    num C D (ConjClasses.mk 1) = if D = inv C then (cl C).card else 0 := by
  have r1 : rep (ConjClasses.mk (1 : G)) = 1 := by
    have := rep_eq (ConjClasses.mk (1 : G))
    rwa [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] at this
  rw [num, r1]
  have mem (p : G × G) : p ∈ pairs C D 1 ↔
      ConjClasses.mk p.1 = C ∧ ConjClasses.mk p.2 = D ∧ p.2 = p.1⁻¹ := by
    simp [pairs, cl, and_assoc, mul_eq_one_iff_eq_inv']
  split_ifs with h
  · refine card_bij' (fun p _ => p.1) (fun x _ => (x, x⁻¹)) ?_ ?_ ?_ ?_
    · intro p hp; simpa [cl] using ((mem p).mp hp).1
    · intro x hx
      have hx' : ConjClasses.mk x = C := by simpa [cl] using hx
      exact (mem _).mpr ⟨hx', (mk_inv hx').trans h.symm, rfl⟩
    · intro p hp; exact Prod.ext rfl ((mem p).mp hp).2.2.symm
    · intros; rfl
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (mem p).mp hp
    exact h (by rw [← h2, h3, mk_inv h1])

/-- So the numbers give the size of a class. -/
lemma card_eq (C : ConjClasses G) : (cl C).card = ∑ D, num C D (ConjClasses.mk 1) := by
  simp [num_inv]

section
variable {H : Type*} [Group H] [Fintype H] (β : ConjClasses G ≃ ConjClasses H)
  (hβ : ∀ C D E, num (β C) (β D) (β E) = num C D E)
include hβ

lemma beta_one : β (ConjClasses.mk 1) = ConjClasses.mk 1 := by
  refine eq_one_of_num fun D E => ?_
  obtain ⟨D, rfl⟩ := β.surjective D
  obtain ⟨E, rfl⟩ := β.surjective E
  rw [hβ, num_one]
  simp

lemma beta_card (C : ConjClasses G) : (cl (β C)).card = (cl C).card := by
  rw [card_eq, card_eq, ← Equiv.sum_comp β, ← beta_one β hβ]
  simp_rw [hβ]

omit [Fintype G] [Fintype H] hβ in
lemma sum_cl (G : Type*) [Group G] [Fintype G] : ∑ C : ConjClasses G, (cl C).card = Nat.card G := by
  rw [Nat.card_eq_fintype_card, ← card_univ]
  exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

lemma beta_order : Nat.card H = Nat.card G := by
  rw [← sum_cl, ← sum_cl, ← Equiv.sum_comp β]
  exact sum_congr rfl fun C _ => beta_card β hβ C

/-- Every row of one table is a row of the other. -/
lemma transport {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) :
    ∃ ψ ∈ Irr ℂ H, ∀ g h, β (ConjClasses.mk g) = ConjClasses.mk h → ψ h = χ g := by
  have fam : IsFamily (family χ) := (part_a _).mpr ⟨χ, hχ, rfl⟩
  have fam' : IsFamily (fun C => family χ (β.symm C)) := by
    refine ⟨?_, fun C D => ?_⟩
    · change family χ (β.symm (ConjClasses.mk 1)) = 1
      rw [← beta_one β hβ, β.symm_apply_apply]; exact fam.1
    · change family χ (β.symm C) * family χ (β.symm D) = ∑ E, (num C D E : ℂ) * family χ (β.symm E)
      rw [fam.2, ← Equiv.sum_comp β]
      refine sum_congr rfl fun E _ => ?_
      rw [β.symm_apply_apply, ← hβ, β.apply_symm_apply, β.apply_symm_apply]
  obtain ⟨ψ, hψ, eq⟩ := (part_a _).mp fam'
  have eq' (C : ConjClasses G) : family ψ (β C) = family χ C := by
    rw [← congrFun eq (β C), β.symm_apply_apply]
  -- the degrees agree by (b)
  have deg : ψ 1 = χ 1 := by
    have sq : ψ 1 ^ 2 = χ 1 ^ 2 := by
      rw [part_b hψ, part_b hχ, beta_order β hβ, ← Equiv.sum_comp β]
      simp_rw [eq', beta_card β hβ]
    obtain ⟨m, _, hm⟩ := irr_one hψ
    obtain ⟨n, _, hn⟩ := irr_one hχ
    rw [hm, hn] at sq ⊢
    have : m ^ 2 = n ^ 2 := by exact_mod_cast sq
    exact_mod_cast Nat.pow_left_injective (by norm_num : 2 ≠ 0) this
  refine ⟨ψ, hψ, fun g h gh => ?_⟩
  have e := eq' (ConjClasses.mk g)
  have c0 := cl_ne (ConjClasses.mk g)
  have d0 := one_ne hχ
  rw [family, family, beta_card β hβ, deg, div_left_inj₀ d0, mul_right_inj' c0] at e
  rw [← value hχ (rep_eq (ConjClasses.mk g)), ← e]
  exact value hψ (gh.symm.trans (rep_eq _).symm)

/-- A bijection of the classes that preserves the numbers matches the two tables. -/
lemma tables : ∃ φ : Irr ℂ G ≃ Irr ℂ H,
    ∀ χ g h, β (ConjClasses.mk g) = ConjClasses.mk h → (φ χ).1 h = χ.1 g := by
  choose f mem hf using fun χ : Irr ℂ G => transport β hβ χ.2
  refine ⟨Equiv.ofBijective (fun χ => ⟨f χ, mem χ⟩) ⟨fun χ χ' eq => ?_, fun ψ => ?_⟩, hf⟩
  · refine Subtype.ext (funext fun g => ?_)
    rw [← hf χ g _ (rep_eq _).symm, ← hf χ' g _ (rep_eq _).symm]
    exact congrFun (congrArg Subtype.val eq) _
  · obtain ⟨χ, hχ, h⟩ := transport β.symm (fun C D E => by rw [← hβ]; simp) ψ.2
    refine ⟨⟨χ, hχ⟩, Subtype.ext (funext fun x => ?_)⟩
    let g := rep (β.symm (ConjClasses.mk x))
    have hg : ConjClasses.mk g = β.symm (ConjClasses.mk x) := rep_eq _
    exact (hf ⟨χ, hχ⟩ g x (by rw [hg, β.apply_symm_apply])).trans (h x g hg.symm)
end

/-- Certifies `grp.rows.class-numbers.proof`. The clauses are: the number of pairs does not depend on the
element of the class; the value of `family χ` on the class of `g`; part (a) in two halves; part (b); and the
last sentence, that a bijection of the classes of two groups that preserves the numbers `n_{CDE}` preserves
`{e}`, the sizes of the classes and the order, and matches the two character tables. -/
theorem classNumbers (G : Type v) [Group G] [Fintype G] :
    (∀ (C D : ConjClasses G) (x y : G), ConjClasses.mk x = ConjClasses.mk y →
      (pairs C D x).card = (pairs C D y).card) ∧
    (∀ χ ∈ Irr ℂ G, ∀ g : G,
      family χ (ConjClasses.mk g) = (cl (ConjClasses.mk g)).card * χ g / χ 1) ∧
    (∀ w : ConjClasses G → ℂ, IsFamily w ↔ ∃ χ ∈ Irr ℂ G, w = family χ) ∧
    (∀ χ ∈ Irr ℂ G, ∀ χ' ∈ Irr ℂ G, family χ = family χ' → χ = χ') ∧
    (∀ χ ∈ Irr ℂ G,
      χ 1 ^ 2 = Nat.card G / ∑ C, ((‖family χ C‖ ^ 2 : ℝ) : ℂ) / (cl C).card) ∧
    (∀ (H : Type u) [Group H] [Fintype H] (β : ConjClasses G ≃ ConjClasses H),
      (∀ C D E, num (β C) (β D) (β E) = num C D E) →
      β (ConjClasses.mk 1) = ConjClasses.mk 1 ∧ (∀ C, (cl (β C)).card = (cl C).card) ∧
      Nat.card H = Nat.card G ∧
      ∃ φ : Irr ℂ G ≃ Irr ℂ H,
        ∀ χ g h, β (ConjClasses.mk g) = ConjClasses.mk h → (φ χ).1 h = χ.1 g) :=
  ⟨counts, fun χ hχ g => by rw [family, value hχ (rep_eq (ConjClasses.mk g))], part_a,
    fun _ h _ h' e => family_injective h h' e, fun _ => part_b,
    fun _ _ _ β hβ => ⟨beta_one β hβ, beta_card β hβ, beta_order β hβ, tables β hβ⟩⟩

end Arche.Lessons.Next.N11Rows.ClassNumbers
