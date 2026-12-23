import Arche.Lessons.FiniteLinear.Principal
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The Steinberg representation

`grp.finite-linear.steinberg.proof`. The lines through `0` in `F²` are the points of Mathlib's
`ℙ F (Fin 2 → F)`, on which `GL (Fin 2) F` acts by `g L`.
-/
noncomputable section
namespace Arche.Lessons.FiniteLinear.Steinberg
open Matrix Module Representation
open Arche.Lessons.Induction.Support Arche.Lessons.Characters.Frobenius
open Arche.Lessons.FiniteLinear.Setting Arche.Lessons.FiniteLinear.Classes
open Arche.Lessons.FiniteLinear.Principal
open scoped Classical ComplexConjugate MatrixGroups LinearAlgebra.Projectivization
attribute [local instance 2000] Fintype.ofFinite

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] (b : Basis (Fin 2) F E)

/-- The lines through `0` in `F²`. -/
abbrev Line (F : Type*) [Field F] := ℙ F (Fin 2 → F)

instance : Finite (Line F) := Quotient.finite _

lemma card_line : Nat.card (Line F) = Nat.card F + 1 :=
  Projectivization.card_of_finrank_two F (Fin 2 → F) (by simp)

/-- The representation on all functions on the set of the lines, `(g f)(L) = f(g⁻¹ L)`. -/
def fn (F : Type*) [Field F] : Representation ℂ (GL (Fin 2) F) (Line F → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun L => g⁻¹ • L
  map_one' := by ext f L; simp [LinearMap.funLeft_apply]
  map_mul' g h := by ext f L; simp [LinearMap.funLeft_apply, mul_smul]

omit [Finite F] in
@[simp] lemma fn_apply (g : GL (Fin 2) F) (f : Line F → ℂ) (L : Line F) : fn F g f L = f (g⁻¹ • L) := rfl

/-- The functions with the sum `0`. -/
def V0 (F : Type*) [Field F] [Finite F] : Submodule ℂ (Line F → ℂ) :=
  LinearMap.ker (∑ L : Line F, LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) L)

lemma mem_V0 {f : Line F → ℂ} : f ∈ V0 F ↔ ∑ L, f L = 0 := by
  simp [V0, LinearMap.mem_ker, LinearMap.sum_apply]

lemma sum_fn (g : GL (Fin 2) F) (f : Line F → ℂ) : ∑ L, fn F g f L = ∑ L, f L := by
  change ∑ L, f (g⁻¹ • L) = _
  exact Equiv.sum_comp (MulAction.toPerm g⁻¹) f

/-- The Steinberg representation, `(g f)(L) = f(g⁻¹ L)`. -/
def St (F : Type*) [Field F] [Finite F] : Representation ℂ (GL (Fin 2) F) (V0 F) where
  toFun g := (fn F g).restrict fun f hf => mem_V0.mpr ((sum_fn g f).trans (mem_V0.mp hf))
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun L => ?_)
    change f.1 ((1 : GL (Fin 2) F)⁻¹ • L) = f.1 L
    rw [inv_one, one_smul]
  map_mul' g h := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun L => ?_)
    change f.1 ((g * h)⁻¹ • L) = f.1 (h⁻¹ • g⁻¹ • L)
    rw [_root_.mul_inv_rev, mul_smul]

/-- The representation `St_α`: `g` acts on the same space as `α(det g) g`. -/
def StT (α : Fˣ →* ℂˣ) : Representation ℂ (GL (Fin 2) F) (V0 F) where
  toFun g := (dt α g : ℂ) • St F g
  map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
  map_mul' g h := by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

lemma StT_apply (α : Fˣ →* ℂˣ) (g : GL (Fin 2) F) : StT α g = (dt α g : ℂ) • St F g := rfl

lemma StT_char (α : Fˣ →* ℂˣ) (g : GL (Fin 2) F) :
    (StT α).character g = dt α g * (St F).character g := by
  rw [character, StT_apply, map_smul, smul_eq_mul]; rfl

/-! ### Step 1: the trivial character -/

/-- The character of the functions on the lines counts the fixed lines. -/
lemma fn_char (x : GL (Fin 2) F) :
    (fn F).character x = (Finset.univ.filter fun L : Line F => x • L = L).card := by
  rw [character, Induction.Support.splitTrace (fun L => LinearMap.proj (φ := fun _ : Line F => ℂ) L)
    (fun L => LinearMap.single ℂ (fun _ : Line F => ℂ) L)
    (fun f => by ext a; simp [Finset.sum_apply]), Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun L _ => ?_
  have h : (LinearMap.proj (φ := fun _ : Line F => ℂ) L).comp
      ((fn F x).comp (LinearMap.single ℂ (fun _ : Line F => ℂ) L)) =
      (if x • L = L then (1 : ℂ) else 0) • LinearMap.id := by
    refine LinearMap.ext_ring ?_
    change (Pi.single L (1 : ℂ) : Line F → ℂ) (x⁻¹ • L) = _
    have e : x⁻¹ • L = L ↔ x • L = L := by rw [inv_smul_eq_iff, eq_comm]
    by_cases q : x • L = L
    · rw [e.mpr q]; simp [q]
    · rw [Pi.single_eq_of_ne (fun z => q (e.mp z))]; simp [q]
  rw [h, map_smul, LinearMap.trace_id]; simp

/-- The line `⟨e₁⟩`. -/
def L0 (F : Type*) [Field F] : Line F := Projectivization.mk F ![1, 0] (by simp)

omit [Finite F] in
lemma smul_e1 (g : GL (Fin 2) F) : g • (![1, 0] : Fin 2 → F) = ![g.val 0 0, g.val 1 0] := by
  change g.val *ᵥ ![1, 0] = _
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

omit [Finite F] in
lemma stab_L0 (g : GL (Fin 2) F) : g • L0 F = L0 F ↔ g ∈ B F := by
  rw [L0, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff', mem_B]
  simp only [smul_e1]
  constructor
  · rintro ⟨a, ha⟩
    have := congrFun ha 1
    simpa using this.symm
  · intro h
    refine ⟨g.val 0 0, ?_⟩
    ext i
    fin_cases i <;> simp [h]

omit [Finite F] in
lemma trans_L0 (L : Line F) : ∃ g : GL (Fin 2) F, g⁻¹ • L0 F = L := by
  suffices ∃ g : GL (Fin 2) F, g • L0 F = L by
    obtain ⟨g, hg⟩ := this; exact ⟨g⁻¹, by rw [inv_inv, hg]⟩
  induction L using Projectivization.ind with
  | h v hv =>
    by_cases h : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun e => hv (by ext i; fin_cases i <;> simp [h, e])
      refine ⟨GeneralLinearGroup.mkOfDetNeZero !![v 0, 1; v 1, 0] (by simp [det_fin_two, h1]), ?_⟩
      rw [L0, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      rw [smul_e1]
      ext i
      fin_cases i <;> simp
    · refine ⟨GeneralLinearGroup.mkOfDetNeZero !![v 0, 0; v 1, 1] (by simp [det_fin_two, h]), ?_⟩
      rw [L0, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      rw [smul_e1]
      ext i
      fin_cases i <;> simp

/-- The value of `I(1, 1)` at `x` is the number of the lines that `x` fixes. -/
lemma fixed_lines (x : GL (Fin 2) F) :
    (I 1 1).character x = (Finset.univ.filter fun L : Line F => x • L = L).card := by
  have hB : (Nat.card (B F) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have m (g : GL (Fin 2) F) : g * x * g⁻¹ ∈ B F ↔ x • (g⁻¹ • L0 F) = g⁻¹ • L0 F := by
    rw [← stab_L0, mul_smul, mul_smul, smul_eq_iff_eq_inv_smul]
  have fib (L : Line F) : (Finset.univ.filter fun g : GL (Fin 2) F => g⁻¹ • L0 F = L).card =
      Nat.card (B F) := by
    obtain ⟨g, rfl⟩ := trans_L0 L
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun h => ⟨h.1 * g⁻¹, ?_⟩, fun c => ⟨c.1 * g, ?_⟩, fun h => ?_, fun c => ?_⟩
    · rw [← stab_L0, mul_smul]
      exact (congrArg (h.1 • ·) h.2.symm).trans (smul_inv_smul _ _)
    · rw [_root_.mul_inv_rev, mul_smul, (stab_L0 _).mpr (inv_mem c.2)]
    · simp
    · simp
  rw [I, coind_character, ind_subgroup, inv_mul_eq_iff_eq_mul₀ hB]
  calc _ = ∑ g : GL (Fin 2) F, if x • (g⁻¹ • L0 F) = g⁻¹ • L0 F then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases h : g * x * g⁻¹ ∈ B F
        · rw [dite_eq_left h, ite_eq_left ((m g).mp h), lin_char, chB_apply]; simp
        · rw [dite_eq_right h, ite_eq_right fun k => h ((m g).mpr k)]
    _ = ∑ L : Line F, ∑ g with g⁻¹ • L0 F = L, if x • L = L then (1 : ℂ) else 0 := by
        rw [← Finset.sum_fiberwise Finset.univ fun g : GL (Fin 2) F => g⁻¹ • L0 F]
        exact Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun g hg => by
          rw [(Finset.mem_filter.mp hg).2]
    _ = _ := by
        simp only [Finset.sum_const, fib, nsmul_eq_mul, ← Finset.mul_sum]
        simp

/-- The constants and the functions with the sum `0` are complements, because `q + 1 ≠ 0`. -/
lemma fn_split : (fn F).character = (lin 1).character + (St F).character := by
  have c : (Nat.card (Line F) : ℂ) ≠ 0 := by rw [card_line]; exact_mod_cast Nat.succ_ne_zero (Nat.card F)
  have cc (a : ℂ) : ∑ _L : Line F, a = Nat.card (Line F) * a := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  let e : (Line F → ℂ) ≃ₗ[ℂ] ℂ × V0 F :=
    { toFun := fun f => ((Nat.card (Line F) : ℂ)⁻¹ * ∑ L, f L,
        ⟨fun L => f L - (Nat.card (Line F) : ℂ)⁻¹ * ∑ L, f L, mem_V0.mpr (by
          rw [Finset.sum_sub_distrib, cc, mul_inv_cancel_left₀ c, sub_self])⟩)
      invFun := fun p L => p.1 + p.2.1 L
      map_add' := fun f h => by
        refine Prod.ext ?_ (Subtype.ext (funext fun L => ?_))
        · simp [Finset.sum_add_distrib, mul_add]
        · simp [Finset.sum_add_distrib, mul_add]; ring
      map_smul' := fun a f => by
        refine Prod.ext ?_ (Subtype.ext (funext fun L => ?_))
        · simp [← Finset.mul_sum]; ring
        · simp [← Finset.mul_sum]; ring
      left_inv := fun f => by ext L; simp
      right_inv := fun p => by
        have h : ∑ L, (p.1 + p.2.1 L) = Nat.card (Line F) * p.1 := by
          rw [Finset.sum_add_distrib, mem_V0.mp p.2.2, cc, add_zero]
        refine Prod.ext ?_ (Subtype.ext (funext fun L => ?_))
        · change (Nat.card (Line F) : ℂ)⁻¹ * ∑ L, (p.1 + p.2.1 L) = _
          rw [h, inv_mul_cancel_left₀ c]
        · change p.1 + p.2.1 L - (Nat.card (Line F) : ℂ)⁻¹ * ∑ L, (p.1 + p.2.1 L) = _
          rw [h, inv_mul_cancel_left₀ c, add_sub_cancel_left] }
  have E : (fn F).Equiv ((lin (1 : GL (Fin 2) F →* ℂˣ)).prod (St F)) := .mk e fun g => by
    refine LinearMap.ext fun f => ?_
    refine Prod.ext ?_ (Subtype.ext (funext fun L => ?_))
    · change (Nat.card (Line F) : ℂ)⁻¹ * ∑ L, fn F g f L = lin 1 g _
      rw [sum_fn, lin_apply]; simp [e]
    · change fn F g f L - (Nat.card (Line F) : ℂ)⁻¹ * ∑ L, fn F g f L = _
      rw [sum_fn]; rfl
  rw [char_iso E]
  funext g
  exact LinearMap.trace_prodMap' _ _

lemma I_split : (I (F := F) 1 1).character = (lin 1).character + (St F).character := by
  rw [← fn_split]; funext x; rw [fixed_lines, fn_char]

/-- Representations of degree `1` are irreducible. -/
lemma lin_pr {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) :
    pr (lin χ).character (lin χ).character = 1 := by
  have c : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold pr
  simp only [lin_char, map_inv, Units.mul_inv, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ c

lemma lin_irr {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) :
    Representation.IsIrreducible (lin χ) := irr_of_pr _ (lin_pr χ)

/-- If a sum of two different irreducible representations is `σ ⊕ τ` with `σ` irreducible, then `σ`
is one of the two and `τ` the other. -/
lemma other_part {G V V₁ V₂ : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂] (ρ : Representation ℂ G V)
    (σ : Representation ℂ G V₁) (τ : Representation ℂ G V₂) [Representation.IsIrreducible σ]
    (h2 : pr ρ.character ρ.character = 2) (h : ρ.character = σ.character + τ.character) :
    pr τ.character τ.character = 1 := by
  obtain ⟨S, T, hS, hT, _, e⟩ := two_parts ρ h2
  rw [h] at e
  have or : σ.character = S.toRepresentation.character ∨
      σ.character = T.toRepresentation.character := by
    by_contra! q
    have h1 := congrArg (fun f => pr f σ.character) e
    simp only [pr_add] at h1
    rw [pr_ne _ _ q.1.symm, pr_ne _ _ q.2.symm, pr_self (irr_mem σ), pr_char] at h1
    norm_cast at h1
    omega
  rcases or with q | q
  · rw [q] at e
    rw [add_left_cancel e]; exact pr_self (irr_mem _)
  · rw [q, add_comm] at e
    rw [add_right_cancel e]; exact pr_self (irr_mem _)

include b in
/-- `St` is irreducible, since `I(1, 1)` has two irreducible parts. -/
lemma St_pr : pr (St F).character (St F).character = 1 := by
  have := lin_irr (1 : GL (Fin 2) F →* ℂˣ)
  refine other_part (I (F := F) 1 1) (lin (1 : GL (Fin 2) F →* ℂˣ)) (St F) ?_ I_split
  rw [← pair_eq_pr, inner b, ite_eq_left rfl]; norm_num

/-! ### Step 2: the twist -/

/-- `α ∘ det` has absolute value `1`, so the product is irreducible too. -/
lemma twist_pr (α : Fˣ →* ℂˣ) :
    pr (StT α).character (StT α).character = pr (St F).character (St F).character := by
  unfold pr
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [StT_char, StT_char, map_inv, mul_mul_mul_comm, Units.mul_inv, one_mul]

include b in
lemma StT_irr (α : Fˣ →* ℂˣ) : Representation.IsIrreducible (StT α) :=
  irr_of_pr _ ((twist_pr α).trans (St_pr b))

omit [Finite F] in
lemma dt_sc (α : Fˣ →* ℂˣ) (a : Fˣ) : dt α (sc a) = α (a ^ 2) :=
  congrArg α (Units.ext (by simp [det_fin_two, sq]))
omit [Finite F] in
lemma dt_uu (α : Fˣ →* ℂˣ) (a : Fˣ) : dt α (uu a) = α (a ^ 2) :=
  congrArg α (Units.ext (by simp [det_fin_two, sq]))
omit [Finite F] in
lemma dt_dg (α : Fˣ →* ℂˣ) (a c : Fˣ) : dt α (dg a c) = α (a * c) :=
  congrArg α (Units.ext (by simp [det_fin_two]))
/-- `z ^ (q + 1)` as an element of `F` is the determinant of `m_z`. -/
lemma dt_mz (α : Fˣ →* ℂˣ) (z : Eˣ) {n : Fˣ} (hn : algebraMap F E n = (z : E) ^ (Nat.card F + 1)) :
    dt α (mz b z) = α n :=
  congrArg α (Units.ext ((algebraMap F E).injective ((mz_det b z).trans hn.symm)))

lemma St_char (x : GL (Fin 2) F) : (St F).character x = (I 1 1).character x - 1 := by
  rw [I_split]; simp

lemma StT_sc (α : Fˣ →* ℂˣ) (a : Fˣ) : (StT α).character (sc a) = Nat.card F * α (a ^ 2) := by
  rw [StT_char, St_char, value_sc, dt_sc]; simp; ring
lemma StT_uu (α : Fˣ →* ℂˣ) (a : Fˣ) : (StT α).character (uu a) = 0 := by
  rw [StT_char, St_char, value_uu]; simp
lemma StT_dg (α : Fˣ →* ℂˣ) {a c : Fˣ} (h : a ≠ c) : (StT α).character (dg a c) = α (a * c) := by
  rw [StT_char, St_char, value_dg _ _ h, dt_dg]; simp
lemma StT_mz (α : Fˣ →* ℂˣ) {z : Eˣ} (h : Out F z) :
    (StT α).character (mz b z) = - dt α (mz b z) := by
  rw [StT_char, St_char, value_mz b _ _ h]; simp

include b in
/-- The character of `I(α, α)` is `α ∘ det` times that of `I(1, 1)`. -/
lemma I_twist (α : Fˣ →* ℂˣ) :
    (I α α).character = (lin (dt α)).character + (StT α).character := by
  have h : (I α α).character = fun x => (dt α x : ℂ) * (I 1 1).character x := by
    refine ext_class b (fun g x => char_conj _ x g) (fun g x => ?_) ?_ ?_ ?_ ?_
    · rw [char_conj, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    · intro a; rw [value_sc, value_sc, dt_sc]; simp [sq]; ring
    · intro a; rw [value_uu, value_uu, dt_uu]; simp [sq]
    · intro a c h; rw [value_dg _ _ h, value_dg _ _ h, dt_dg]; simp; ring
    · intro z h; rw [value_mz b _ _ h, value_mz b _ _ h, mul_zero]
  rw [h, I_split]
  funext x
  rw [Pi.add_apply, Pi.add_apply, lin_char, lin_char, StT_char]; simp; ring

lemma StT_degree (α : Fˣ →* ℂˣ) : finrank ℂ (V0 F) = Nat.card F := by
  have h := StT_sc α 1
  rw [sc_one, char_one] at h
  simp only [one_pow, map_one, Units.val_one, mul_one] at h
  exact_mod_cast h

lemma dt_ne_StT (α γ : Fˣ →* ℂˣ) : (lin (dt α)).character ≠ (StT γ).character := fun h => by
  have := congrFun h (uu 1)
  rw [lin_char, StT_uu] at this
  exact Units.ne_zero _ this

/-! ### Step 3: different characters -/

include b in
/-- `I(α, α)` and `I(γ, γ)` have no common irreducible part. -/
lemma no_common {α γ : Fˣ →* ℂˣ} (h : α ≠ γ) :
    pr (lin (dt α)).character (lin (dt γ)).character = 0 ∧
    pr (StT α).character (StT γ).character = 0 := by
  have h0 : pr (I α α).character (I γ γ).character = 0 := by
    rw [← pair_eq_pr, inner b, ite_eq_right (fun e => h (congrArg Prod.fst e))]; simp
  rw [I_twist b, I_twist b, pr_add, pr_symm, pr_add, pr_symm (StT α).character, pr_add,
    pr_char, pr_char, pr_char, pr_char] at h0
  rw [pr_symm, pr_symm (StT α).character, pr_char, pr_char]
  norm_cast at h0 ⊢
  omega

/-- `grp.finite-linear.steinberg.proof`, parts (a), (b) and (c). -/
theorem steinberg (α : Fˣ →* ℂˣ) :
    -- the set of the lines has `q + 1` elements
    Nat.card (Line F) = Nat.card F + 1 ∧
    -- (a)
    Nonempty ((I α α).Equiv ((lin (dt α)).prod (StT α))) ∧
    -- (b)
    (Representation.IsIrreducible (StT α) ∧ finrank ℂ (V0 F) = Nat.card F ∧
      (∀ a : Fˣ, (StT α).character (sc a) = Nat.card F * α (a ^ 2)) ∧
      (∀ a : Fˣ, (StT α).character (uu a) = 0) ∧
      (∀ a c : Fˣ, a ≠ c → (StT α).character (dg a c) = α (a * c)) ∧
      ∀ z : Eˣ, Out F z → ∃ n : Fˣ, algebraMap F E n = (z : E) ^ (Nat.card F + 1) ∧
        (StT α).character (mz b z) = - α n) ∧
    -- (c)
    ((∀ γ : Fˣ →* ℂˣ, α ≠ γ → IsEmpty ((lin (dt α)).Equiv (lin (dt γ))) ∧
        IsEmpty ((StT α).Equiv (StT γ))) ∧
      {χ | ∃ α : Fˣ →* ℂˣ, (lin (dt α)).character = χ}.ncard = Nat.card F - 1 ∧
      {χ | ∃ α : Fˣ →* ℂˣ, (StT α).character = χ}.ncard = Nat.card F - 1) := by
  have := lin_irr (dt α)
  have := StT_irr b α
  have d1 {α γ : Fˣ →* ℂˣ} (h : α ≠ γ) : (lin (dt α)).character ≠ (lin (dt γ)).character :=
    fun e => by
      have := (no_common b h).1
      rw [e, lin_pr] at this; exact one_ne_zero this
  have d2 {α γ : Fˣ →* ℂˣ} (h : α ≠ γ) : (StT α).character ≠ (StT γ).character :=
    fun e => by
      have := (no_common b h).2
      rw [e, twist_pr, St_pr b] at this; exact one_ne_zero this
  refine ⟨card_line, iso_prod _ _ _ (dt_ne_StT α α) (I_twist b α), ⟨StT_irr b α, StT_degree α,
    StT_sc α, StT_uu α, fun a c h => StT_dg α h, fun z h => ?_⟩, fun γ h =>
    ⟨⟨fun e => d1 h (char_iso e)⟩, ⟨fun e => d2 h (char_iso e)⟩⟩, ?_, ?_⟩
  · refine ⟨GeneralLinearGroup.det (mz b z), mz_det b z, StT_mz b α h⟩
  · change (Set.range fun α : Fˣ →* ℂˣ => (lin (dt α)).character).ncard = _
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective fun α γ e => not_imp_not.mp d1 e,
      card_dual, card_units]
  · change (Set.range fun α : Fˣ →* ℂˣ => (StT α).character).ncard = _
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective fun α γ e => not_imp_not.mp d2 e,
      card_dual, card_units]

end Arche.Lessons.FiniteLinear.Steinberg
