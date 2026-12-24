import Arche.Lessons.FiniteLinear.Classes

/-!
# The principal series

`grp.finite-linear.principal.proof`. The inner product `pair` is the one with the complex
conjugate, of `Arche.Lessons.Characters.Frobenius`.
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.Principal
open Matrix Module Representation
open Arche.Lessons.Induction.Support Arche.Lessons.Characters.Frobenius
open Arche.Lessons.FiniteLinear.Setting Arche.Lessons.FiniteLinear.Classes
open scoped Classical ComplexConjugate MatrixGroups
attribute [local instance 2000] Fintype.ofFinite

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] (b : Basis (Fin 2) F E)

include b in
/-- Class functions with the same values at the representatives are equal. -/
lemma ext_class {M : Type*} {f h : GL (Fin 2) F → M} (hf : ∀ g x, f (g * x * g⁻¹) = f x)
    (hh : ∀ g x, h (g * x * g⁻¹) = h x) (h1 : ∀ a, f (sc a) = h (sc a))
    (h2 : ∀ a, f (uu a) = h (uu a)) (h3 : ∀ a c, a ≠ c → f (dg a c) = h (dg a c))
    (h4 : ∀ z : Eˣ, Out F z → f (mz b z) = h (mz b z)) : f = h := by
  have key {x y : GL (Fin 2) F} (c : IsConj x y) (e : f y = h y) : f x = h x := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp c
    rwa [hf, hh] at e
  funext x
  rcases exhaustive b x with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, d, n, c⟩ | ⟨z, n, c⟩
  exacts [key c (h1 a), key c (h2 a), key c (h3 a d n), key c (h4 z n)]

/-! ### Step 1: the values -/

/-- A character of `F ∖ {0}`, extended by `0`. -/
def e0 (α : Fˣ →* ℂˣ) (a : F) : ℂ := if h : a = 0 then 0 else α (Units.mk0 a h)

omit [Finite F] in
@[simp] lemma e0_coe (α : Fˣ →* ℂˣ) (a : Fˣ) : e0 α a = α a := by
  rw [e0, dite_eq_right a.ne_zero]; congr; ext; rfl

/-- The character of `B`, extended by `0`. -/
def tb (α β : Fˣ →* ℂˣ) (y : GL (Fin 2) F) : ℂ :=
  if y.val 1 0 = 0 then e0 α (y.val 0 0) * e0 β (y.val 1 1) else 0

omit [Finite F] in
lemma tb_eq (α β : Fˣ →* ℂˣ) (y : GL (Fin 2) F) :
    (if m : y ∈ B F then (lin (chB α β)).character ⟨y, m⟩ else 0) = tb α β y := by
  unfold tb
  by_cases m : y ∈ B F
  · have d := det_B m
    rw [dite_eq_left m, ite_eq_left (mem_B.mp m), lin_char, chB_apply, e0, e0,
      dite_eq_right (left_ne_zero_of_mul d), dite_eq_right (right_ne_zero_of_mul d)]
    simp [diagB]
  · rw [dite_eq_right m, ite_eq_right fun h => m (mem_B.mpr h)]

omit [Finite F] in
/-- The `g` in one coset `B g` give the same value. -/
lemma tb_conj (α β : Fˣ →* ℂˣ) (c : B F) (y : GL (Fin 2) F) :
    tb α β (c.1 * y * c.1⁻¹) = tb α β y := by
  rw [← tb_eq, ← tb_eq]
  have m : c.1 * y * c.1⁻¹ ∈ B F ↔ y ∈ B F := by
    rw [Subgroup.mul_mem_cancel_right _ (inv_mem c.2), Subgroup.mul_mem_cancel_left _ c.2]
  by_cases h : y ∈ B F
  · rw [dite_eq_left h, dite_eq_left (m.mpr h)]
    exact (lin (chB α β)).char_conj ⟨y, h⟩ c
  · rw [dite_eq_right h, dite_eq_right (fun k => h (m.mp k))]

/-- Representatives of the cosets `B g`, one for each line `g⁻¹⟨e₁⟩`: the line of `e₁` for `none`
and the line of `(y, 1)` for `some y`. -/
def rep : Option F → GL (Fin 2) F
  | none => 1
  | some y => GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -y] (by simp [det_fin_two])

omit [Finite F] in
lemma rep_inv (y : F) : ((rep (some y))⁻¹).val = !![y, 1; 1, 0] := by
  have : (rep (some y))⁻¹ = GeneralLinearGroup.mkOfDetNeZero !![y, 1; 1, 0]
      (by simp [det_fin_two]) := by
    rw [inv_eq_iff_mul_eq_one]
    apply gl_ext
    change !![0, 1; 1, -y] * !![y, 1; 1, 0] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [this]; rfl

omit [Finite F] in
lemma rep_bij : Function.Bijective (fun p : B F × Option F => p.1.1 * rep p.2) := by
  have r0 (c : B F) (o : Option F) : (c.1 * rep o).val 1 0 = if o = none then 0 else c.1.val 1 1 := by
    have := mem_B.mp c.2
    cases o <;> simp [rep, Matrix.mul_apply, Fin.sum_univ_two, this]
  have r1 (c : B F) (y : F) : (c.1 * rep (some y)).val 1 1 = - c.1.val 1 1 * y := by
    have := mem_B.mp c.2
    simp [rep, Matrix.mul_apply, Fin.sum_univ_two, this]
  constructor
  · rintro ⟨c, o⟩ ⟨d, u⟩ h
    have h : c.1 * rep o = d.1 * rep u := h
    have hc := right_ne_zero_of_mul (det_B c.2)
    have hd := right_ne_zero_of_mul (det_B d.2)
    have h0 := congrArg (fun x : GL (Fin 2) F => x.val 1 0) h
    simp only [r0] at h0
    have ou : o = u := by
      cases o <;> cases u <;> simp only [reduceCtorEq, ite_true, ite_false] at h0
      · rfl
      · exact absurd h0.symm hd
      · exact absurd h0 hc
      · have h1 := congrArg (fun x : GL (Fin 2) F => x.val 1 1) h
        simp only [r1, h0] at h1
        rw [mul_left_cancel₀ (neg_ne_zero.mpr hd) h1]
    subst ou
    exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
  · intro g
    by_cases h : g.val 1 0 = 0
    · exact ⟨(⟨g, h⟩, none), mul_one g⟩
    · refine ⟨(⟨g * (rep (some (-g.val 1 1 / g.val 1 0)))⁻¹, ?_⟩, some (-g.val 1 1 / g.val 1 0)),
        inv_mul_cancel_right _ _⟩
      rw [mem_B, Units.val_mul, rep_inv]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; ring

/-- One term for each line that `x` fixes. The first term belongs to `⟨e₁⟩`; `(y, 1)` spans a fixed
line exactly if the condition holds, `x₁₀ y + x₁₁` is the eigenvalue on it and `x₀₀ - y x₁₀` the
eigenvalue on the quotient. -/
lemma value (α β : Fˣ →* ℂˣ) (x : GL (Fin 2) F) : (I α β).character x = tb α β x +
    ∑ y : F, if (x.val 0 0 - y * x.val 1 0) * y + (x.val 0 1 - y * x.val 1 1) = 0 then
      e0 α (x.val 1 0 * y + x.val 1 1) * e0 β (x.val 0 0 - y * x.val 1 0) else 0 := by
  have hB : (Nat.card (B F) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h : ∑ g : GL (Fin 2) F, tb α β (g * x * g⁻¹) =
      Nat.card (B F) * ∑ o : Option F, tb α β (rep o * x * (rep o)⁻¹) := by
    rw [← (Equiv.ofBijective _ (rep_bij (F := F))).sum_comp]
    have : ∀ p : B F × Option F, tb α β (p.1.1 * rep p.2 * x * (p.1.1 * rep p.2)⁻¹) =
        tb α β (rep p.2 * x * (rep p.2)⁻¹) := fun p => by
      rw [← tb_conj α β p.1 (rep p.2 * x * (rep p.2)⁻¹)]; congr 1; group
    simp only [Equiv.ofBijective_apply, this]
    have sp (φ : Option F → ℂ) : ∑ p : B F × Option F, φ p.2 = Nat.card (B F) * ∑ o, φ o :=
      calc ∑ p : B F × Option F, φ p.2 = ∑ p ∈ (Finset.univ : Finset (B F)) ×ˢ
              (Finset.univ : Finset (Option F)), φ p.2 :=
            Finset.sum_congr (by ext; simp) fun _ _ => rfl
        _ = _ := by rw [Finset.sum_product]; simp [Nat.card_eq_fintype_card]
    exact sp fun o => tb α β (rep o * x * (rep o)⁻¹)
  rw [I, coind_character, ind_subgroup]
  simp only [tb_eq]
  rw [h, inv_mul_cancel_left₀ hB]
  have s : ∑ o : Option F, tb α β (rep o * x * (rep o)⁻¹) =
      tb α β (rep none * x * (rep none)⁻¹) + ∑ y : F, tb α β (rep (some y) * x * (rep (some y))⁻¹) := by
    convert Fintype.sum_option (fun o : Option F => tb α β (rep o * x * (rep o)⁻¹)) using 1
    congr!
  rw [s]
  congr 1
  · simp [rep]
  · refine Finset.sum_congr rfl fun y _ => ?_
    unfold tb
    have m : (rep (some y) * x * (rep (some y))⁻¹).val =
        !![x.val 1 0 * y + x.val 1 1, x.val 1 0;
          (x.val 0 0 - y * x.val 1 0) * y + (x.val 0 1 - y * x.val 1 1),
          x.val 0 0 - y * x.val 1 0] := by
      rw [Units.val_mul, Units.val_mul, rep_inv]
      conv_lhs => rw [Matrix.eta_fin_two x.val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rep, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [m]; simp

lemma value_sc (α β : Fˣ →* ℂˣ) (a : Fˣ) :
    (I α β).character (sc a) = (Nat.card F + 1) * (α a * β a) := by
  rw [value]
  simp [tb, mul_comm, Nat.card_eq_fintype_card]; ring

lemma value_uu (α β : Fˣ →* ℂˣ) (a : Fˣ) : (I α β).character (uu a) = α a * β a := by
  rw [value]
  have (y : F) : ((a : F) * y + (1 - y * a) = 0) ↔ False := by
    rw [iff_false, show (a : F) * y + (1 - y * a) = 1 by ring]; exact one_ne_zero
  simp [tb, this]

lemma value_dg (α β : Fˣ →* ℂˣ) {a c : Fˣ} (h : a ≠ c) :
    (I α β).character (dg a c) = α a * β c + α c * β a := by
  rw [value]
  have (y : F) : ((a : F) * y + -(y * c) = 0) ↔ y = 0 := by
    rw [show (a : F) * y + -(y * c) = (a - c) * y by ring, mul_eq_zero, sub_eq_zero]
    exact or_iff_right fun e => h (Units.ext e)
  simp [tb, this]

lemma value_mz (α β : Fˣ →* ℂˣ) {z : Eˣ} (h : Out F z) :
    (I α β).character (mz b z) = 0 := by
  rw [I, coind_character, ind_subgroup]
  have (g : GL (Fin 2) F) : g * mz b z * g⁻¹ ∉ B F := mz_B b h (isConj_iff.mpr ⟨g, rfl⟩)
  simp [this]

/-! ### Step 2: the inner products -/

omit [Finite F] in
/-- Multiply out, add over all pairs first and subtract the terms with `a = b`. -/
lemma expand {ι : Type*} [Finite ι] [DecidableEq ι] (x y u v : ι → ℂ) :
    ∑ a, ∑ c, (if a ≠ c then (x a * y c + x c * y a) * (u a * v c + u c * v a) else 0) =
      2 * ((∑ a, x a * u a) * (∑ a, y a * v a) + (∑ a, x a * v a) * (∑ a, y a * u a)
        - 2 * ∑ a, x a * y a * (u a * v a)) := by
  have h (a : ι) : ∑ c, (if a ≠ c then (x a * y c + x c * y a) * (u a * v c + u c * v a) else 0) =
      ∑ c, (x a * y c + x c * y a) * (u a * v c + u c * v a) - 4 * (x a * y a * (u a * v a)) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_ite_eq_of_mem Finset.univ a
      (fun _ => 4 * (x a * y a * (u a * v a))) (Finset.mem_univ a), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases e : a = c
    · subst e; simp; ring
    · simp [e]
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have k (f g : ι → ℂ) : ∑ a, ∑ c, f a * g c = (∑ a, f a) * ∑ c, g c :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have m : ∑ a, ∑ c, (x a * y c + x c * y a) * (u a * v c + u c * v a) =
      ∑ a, ∑ c, (x a * u a) * (y c * v c) + ∑ a, ∑ c, (x a * v a) * (y c * u c) +
      ∑ a, ∑ c, (y a * u a) * (x c * v c) + ∑ a, ∑ c, (y a * v a) * (x c * u c) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  rw [m, k, k, k, k]; ring

lemma units_cast : (Nat.card Fˣ : ℂ) = Nat.card F - 1 := by
  rw [card_units, Nat.cast_sub Nat.card_pos, Nat.cast_one]

lemma order_ne : (Nat.card F : ℂ) * (Nat.card F - 1) ^ 2 * (Nat.card F + 1) ≠ 0 := by
  rw [← card_G']; exact_mod_cast Nat.card_pos.ne'

include b in
/-- Part (b). -/
lemma inner (α β γ δ : Fˣ →* ℂˣ) : pair (I α β).character (I γ δ).character =
    (if (α, β) = (γ, δ) then 1 else 0) + if (α, β) = (δ, γ) then 1 else 0 := by
  have := fin_E b
  unfold pair
  rw [sum_class b _ fun g x => by rw [char_conj, char_conj]]
  have z4 : ∑ z : Eˣ, (if Out F z then
      (I α β).character (mz b z) * conj ((I γ δ).character (mz b z)) else 0) = 0 :=
    Finset.sum_eq_zero fun z _ => by
      split_ifs with h
      · rw [value_mz b α β h, zero_mul]
      · rfl
  have z3 : ∑ a : Fˣ, ∑ c : Fˣ, (if a ≠ c then
      (I α β).character (dg a c) * conj ((I γ δ).character (dg a c)) else 0) =
      ∑ a : Fˣ, ∑ c : Fˣ, (if a ≠ c then ((α a : ℂ) * β c + α c * β a) *
        (conj (γ a : ℂ) * conj (δ c : ℂ) + conj (γ c : ℂ) * conj (δ a : ℂ)) else 0) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
      split_ifs with h
      · rw [value_dg α β h, value_dg γ δ h, map_add, map_mul, map_mul]
      · rfl
  let S : ℂ := ∑ a : Fˣ, (α a : ℂ) * β a * (conj (γ a : ℂ) * conj (δ a : ℂ))
  have z1 : ∑ a : Fˣ, (I α β).character (sc a) * conj ((I γ δ).character (sc a)) =
      (Nat.card F + 1) ^ 2 * S := by
    simp only [S, Finset.mul_sum, value_sc, map_mul, map_add, map_natCast, map_one]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have z2 : ∑ a : Fˣ, (I α β).character (uu a) * conj ((I γ δ).character (uu a)) = S := by
    simp only [S, value_uu, map_mul]
  have key : (Nat.card F : ℂ) * (Nat.card F - 1) ^ 2 * (Nat.card F + 1) ≠ 0 := order_ne
  have N : (∑ a : Fˣ, (α a : ℂ) * conj (γ a : ℂ)) * (∑ a : Fˣ, (β a : ℂ) * conj (δ a : ℂ)) +
      (∑ a : Fˣ, (α a : ℂ) * conj (δ a : ℂ)) * (∑ a : Fˣ, (β a : ℂ) * conj (γ a : ℂ)) =
      (Nat.card F - 1) ^ 2 * ((if (α, β) = (γ, δ) then 1 else 0) +
        if (α, β) = (δ, γ) then 1 else 0) := by
    simp only [sum_ch_conj, units_cast, Prod.mk.injEq, ite_and]
    split_ifs <;> ring
  rw [z1, z2, z3, z4, expand (fun a : Fˣ => (α a : ℂ)) (fun a => (β a : ℂ))
    (fun a => conj (γ a : ℂ)) (fun a => conj (δ a : ℂ)), N, ← Nat.card_eq_fintype_card, card_G',
    inv_mul_eq_iff_eq_mul₀ key]
  change _ * S + _ * S + _ * (2 * (_ - 2 * S)) + _ = _
  ring

/-! ### Step 3: the conclusions -/

section General
variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V)

/-- `ρ` is a direct sum of two irreducible representations that are not isomorphic. -/
def TwoParts : Prop := ∃ S T : Subrepresentation ρ,
    Representation.IsIrreducible S.toRepresentation ∧
    Representation.IsIrreducible T.toRepresentation ∧
    IsEmpty (S.toRepresentation.Equiv T.toRepresentation) ∧
    Nonempty (ρ.Equiv (S.toRepresentation.prod T.toRepresentation))

/-- The norm `1` means irreducible. -/
lemma irr_of_pr (h : pr ρ.character ρ.character = 1) : Representation.IsIrreducible ρ := by
  obtain ⟨n, σ, hσ, e⟩ := irr_of_norm (AddSubgroup.subset_closure (char_mem ρ)) h (char_one ρ)
  obtain ⟨i⟩ := iso_of_char σ ρ e.symm
  exact irr_congr σ ρ i

/-- If the sum of the squares of the multiplicities is `2`, two of them are `1`. -/
lemma two_parts (h : pr ρ.character ρ.character = 2) : ∃ S T : Subrepresentation ρ,
    Representation.IsIrreducible S.toRepresentation ∧ Representation.IsIrreducible T.toRepresentation ∧
    S.toRepresentation.character ≠ T.toRepresentation.character ∧
    ρ.character = S.toRepresentation.character + T.toRepresentation.character := by
  obtain ⟨n, S, hS, e⟩ := Induction.Support.splitChars ρ
  have sL (f : Fin n → G → ℂ) (a : G → ℂ) : pr (∑ i, f i) a = ∑ i, pr (f i) a :=
    map_sum (AddMonoidHom.mk' (fun c : G → ℂ => pr c a) fun c d => pr_add c d a) f Finset.univ
  have d (i j : Fin n) : pr (S i).toRepresentation.character (S j).toRepresentation.character =
      ((if (S i).toRepresentation.character = (S j).toRepresentation.character then 1 else 0 : ℕ) :
        ℂ) := by
    have := hS i
    have := hS j
    split_ifs with q
    · rw [q, pr_self (irr_mem _), Nat.cast_one]
    · rw [pr_ne _ _ q, Nat.cast_zero]
  have key (i : Fin n) : pr (S i).toRepresentation.character
      (∑ j, (S j).toRepresentation.character) = ∑ j, ((if (S j).toRepresentation.character =
        (S i).toRepresentation.character then 1 else 0 : ℕ) : ℂ) := by
    rw [pr_symm, sL]; exact Finset.sum_congr rfl fun j _ => d j i
  rw [e, sL, Finset.sum_congr rfl fun i _ => key i] at h
  have h : ∑ i, ∑ j, (if (S j).toRepresentation.character = (S i).toRepresentation.character
      then 1 else 0 : ℕ) = 2 := by exact_mod_cast h
  have n2 : n ≤ 2 := by
    rw [← h]
    calc n = ∑ i : Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        simp
  interval_cases n
  · simp at h
  · simp only [Fin.sum_univ_one, ite_true] at h; norm_num at h
  · refine ⟨S 0, S 1, hS 0, hS 1, fun q => ?_, by rw [e]; simp [Fin.sum_univ_two]⟩
    simp only [Fin.sum_univ_two, q, ite_true] at h; norm_num at h

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
  (σ : Representation ℂ G V₁) (τ : Representation ℂ G V₂)

omit [FiniteDimensional ℂ V₁] in
lemma exists_map [FiniteDimensional ℂ V₁] (h : pr ρ.character σ.character ≠ 0) :
    ∃ f : σ.IntertwiningMap ρ, f ≠ 0 := by
  rw [pr_char] at h
  exact finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero fun z => h (by rw [z, Nat.cast_zero]))

/-- A representation whose character is the sum of two different irreducible ones is isomorphic to
the direct sum. -/
lemma iso_prod [Representation.IsIrreducible σ] [Representation.IsIrreducible τ] (ne : σ.character ≠ τ.character)
    (h : ρ.character = σ.character + τ.character) : Nonempty (ρ.Equiv (σ.prod τ)) := by
  have ss : pr σ.character σ.character = 1 := pr_self (irr_mem σ)
  have tt : pr τ.character τ.character = 1 := pr_self (irr_mem τ)
  obtain ⟨f, hf⟩ := exists_map ρ σ (by rw [h, pr_add, ss, pr_ne _ _ ne.symm]; simp)
  obtain ⟨g, hg⟩ := exists_map ρ τ (by rw [h, pr_add, tt, pr_ne _ _ ne]; simp)
  obtain ⟨n, S, p, j, hS, _, hj⟩ := Induction.Support.splitSimple ρ
  obtain ⟨i, hi⟩ : ∃ i, (p i).comp g ≠ 0 := by
    by_contra! q
    apply hg
    ext w
    have := hj (g w)
    rw [Finset.sum_eq_zero fun i _ => ?_] at this
    · exact this.symm
    · have e : p i (g w) = 0 := congrArg (fun k : τ.IntertwiningMap _ => k w) (q i)
      rw [e, map_zero]
  have := hS i
  have bg := (Representation.IsIrreducible.bijective_or_eq_zero ((p i).comp g)).resolve_right hi
  have zf : (p i).comp f = 0 := (Representation.IsIrreducible.bijective_or_eq_zero ((p i).comp f)).resolve_left
    fun bf => ne ((char_iso (IntertwiningMap.ofBijective _ bf)).trans
      (char_iso (IntertwiningMap.ofBijective _ bg)).symm)
  have jf := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf
  let P : (σ.prod τ).IntertwiningMap ρ :=
    f.comp (IntertwiningMap.fst ℂ σ τ) + g.comp (IntertwiningMap.snd ℂ σ τ)
  have hP (x : V₁ × V₂) : P x = f x.1 + g x.2 := rfl
  have inj : Function.Injective P := by
    refine (injective_iff_map_eq_zero P).mpr fun x hx => ?_
    rw [hP] at hx
    have e := congrArg (p i) hx
    have e1 : p i (f x.1) = 0 := congrArg (fun k : σ.IntertwiningMap _ => k x.1) zf
    rw [map_add, e1, zero_add, map_zero] at e
    have x2 : x.2 = 0 := bg.1 (e.trans (map_zero ((p i).comp g)).symm)
    rw [x2, map_zero, add_zero] at hx
    exact Prod.ext (jf (hx.trans (map_zero f).symm)) x2
  have d : finrank ℂ (V₁ × V₂) = finrank ℂ V := by
    have := congrFun h 1
    simp only [Pi.add_apply, char_one] at this
    rw [finrank_prod]; exact_mod_cast this.symm
  exact ⟨(IntertwiningMap.ofBijective P
    ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := P.toLinearMap) d).mp
      inj⟩).symm⟩
end General

lemma degree (α β : Fˣ →* ℂˣ) :
    finrank ℂ (coindV (B F).subtype (lin (chB α β))) = Nat.card F + 1 := by
  have h := value_sc α β 1
  rw [sc_one, char_one] at h
  simp only [map_one, Units.val_one, mul_one] at h
  exact_mod_cast h

include b in
lemma char_iff (α β γ δ : Fˣ →* ℂˣ) : (I α β).character = (I γ δ).character ↔
    (γ, δ) = (α, β) ∨ (γ, δ) = (β, α) := by
  constructor
  · intro h
    have h1 := inner b α β α β
    have h2 := inner b α β γ δ
    rw [← h, h1, ite_eq_left rfl] at h2
    by_contra! q
    have q2 : (α, β) ≠ (δ, γ) := fun e => q.2 (by simp only [Prod.mk.injEq] at e ⊢; tauto)
    rw [ite_eq_right q.1.symm, ite_eq_right q2] at h2
    split_ifs at h2 <;> norm_num at h2
  · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · rfl
    · refine ext_class b (fun g x => char_conj _ x g) (fun g x => char_conj _ x g) ?_ ?_ ?_ ?_
      · intro a; rw [value_sc, value_sc, mul_comm (γ a : ℂ)]
      · intro a; rw [value_uu, value_uu, mul_comm]
      · intro a c h; rw [value_dg _ _ h, value_dg _ _ h]; ring
      · intro z h; rw [value_mz b _ _ h, value_mz b _ _ h]

/-- `grp.finite-linear.principal.proof`, parts (a), (b), (c) and (d). -/
theorem principal (α β γ δ : Fˣ →* ℂˣ) :
    -- (a)
    ((∀ a : Fˣ, (I α β).character (sc a) = (Nat.card F + 1) * (α a * β a)) ∧
      (∀ a : Fˣ, (I α β).character (uu a) = α a * β a) ∧
      (∀ a c : Fˣ, a ≠ c → (I α β).character (dg a c) = α a * β c + α c * β a) ∧
      ∀ z : Eˣ, Out F z → (I α β).character (mz b z) = 0) ∧
    -- (b)
    pair (I α β).character (I γ δ).character =
      (if (α, β) = (γ, δ) then 1 else 0) + (if (α, β) = (δ, γ) then 1 else 0) ∧
    -- (c)
    (α ≠ β → Representation.IsIrreducible (I α β)) ∧
    (Nonempty ((I α β).Equiv (I γ δ)) ↔ (γ, δ) = (α, β) ∨ (γ, δ) = (β, α)) ∧
    finrank ℂ (coindV (B F).subtype (lin (chB α β))) = Nat.card F + 1 ∧
    {χ | ∃ α β : Fˣ →* ℂˣ, α ≠ β ∧ (I α β).character = χ}.ncard =
      (Nat.card F - 1) * (Nat.card F - 2) / 2 ∧
    -- (d)
    TwoParts (I α α) := by
  have irr {α β : Fˣ →* ℂˣ} (h : α ≠ β) : Representation.IsIrreducible (I α β) := by
    apply irr_of_pr
    rw [← pair_eq_pr, inner b, ite_eq_left rfl, ite_eq_right, add_zero]
    exact fun e => h (congrArg Prod.fst e)
  refine ⟨⟨value_sc α β, value_uu α β, fun a c h => value_dg α β h, fun z h => value_mz b α β h⟩,
    inner b α β γ δ, irr, ?_, degree α β, ?_, ?_⟩
  · rw [← char_iff b]
    refine ⟨fun ⟨e⟩ => char_iso e, fun h => ?_⟩
    by_cases e : α = β
    · subst e
      rcases (char_iff b _ _ _ _).mp h with q | q <;> simp only [Prod.mk.injEq] at q <;>
        obtain ⟨rfl, rfl⟩ := q <;> exact ⟨.refl _⟩
    · have := irr e
      exact iso_of_char _ _ h.symm
  · have : Finite (Fˣ →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [card_dual]; exact Nat.card_pos.ne')
    have h := card_two_to_one swp (fun p : Off (Fˣ →* ℂˣ) => (I p.1.1 p.1.2).character) swp_ne
      fun p r => by
        rw [char_iff b, Subtype.ext_iff, Subtype.ext_iff]; rfl
    rw [card_off, card_dual, card_units] at h
    have e : {χ | ∃ α β : Fˣ →* ℂˣ, α ≠ β ∧ (I α β).character = χ} =
        Set.range fun p : Off (Fˣ →* ℂˣ) => (I p.1.1 p.1.2).character := by
      ext χ
      exact ⟨fun ⟨α, β, h, e⟩ => ⟨⟨(α, β), h⟩, e⟩, fun ⟨p, e⟩ => ⟨_, _, p.2, e⟩⟩
    rw [e, show Nat.card F - 2 = Nat.card F - 1 - 1 from rfl]
    omega
  · obtain ⟨S, T, hS, hT, ne, h⟩ := two_parts (I α α) (by
      rw [← pair_eq_pr, inner b, ite_eq_left rfl]; norm_num)
    exact ⟨S, T, hS, hT, ⟨fun e => ne (char_iso e)⟩, iso_prod _ _ _ ne h⟩

end Arche.Lessons.FiniteLinear.Principal
