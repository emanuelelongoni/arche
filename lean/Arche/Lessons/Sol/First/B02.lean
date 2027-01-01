import Mathlib
import Arche.Lessons.Permutations.AutOfS6
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Semidirect
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table
import Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1.Statistics

/-! Certificates for worked solutions and witnesses, batch B02. -/

namespace Arche.Lessons.Sol.First.B02

open Equiv

/-- `grp.foundations.false-power-of-size-is-neutral-in-a-monoid.witness`. The monoid is `ZMod 2`
under multiplication. -/
theorem monoidPowerOfSize :
    Nat.card (ZMod 2) = 2 ∧ (0 : ZMod 2) ^ 2 = 0 ∧ (0 : ZMod 2) ^ 2 ≠ 1 ∧
    (∀ k : ℕ, 0 < k → (0 : ZMod 2) ^ k ≠ 1) ∧
    ¬ Function.Injective (fun x : ZMod 2 => 0 * x) ∧ (∀ x : ZMod 2, 0 * x = 0) ∧
    (¬ ∀ (M : Type) [Monoid M] [Finite M] (x : M), x ^ Nat.card M = 1) ∧
    (∀ (M : Type*) [Monoid M] [Finite M] (x : Mˣ), (x : M) ^ Nat.card Mˣ = 1) := by
  have c : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have h2 : (0 : ZMod 2) ^ 2 ≠ 1 := by decide
  refine ⟨c, by decide, h2, ?_, ?_, fun x => zero_mul x, ?_, ?_⟩
  · intro k hk
    rw [zero_pow hk.ne']
    decide
  · intro h
    exact absurd (h (a₁ := 0) (a₂ := 1) (by simp)) (by decide)
  · intro h
    have := h (ZMod 2) 0
    rw [c] at this
    exact h2 this
  · intro M _ _ x
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]

/-! ### Isomorphisms from `D₃` to `S₃` -/

abbrev D := DihedralGroup 3
abbrev S := Perm (Fin 3)

def rot : Fin 2 → S := ![finRotate 3, (finRotate 3)⁻¹]
def refl3 : Fin 3 → S := ![swap 1 2, swap 0 2, swap 0 1]

def fwd (ρ τ : S) : D → S
  | .r i => ρ ^ i.val
  | .sr i => τ * ρ ^ i.val

lemma fwd_mul : ∀ a : Fin 2, ∀ b : Fin 3, ∀ x y : D,
    fwd (rot a) (refl3 b) (x * y) = fwd (rot a) (refl3 b) x * fwd (rot a) (refl3 b) y := by
  decide

lemma fwd_bij : ∀ a : Fin 2, ∀ b : Fin 3, Function.Bijective (fwd (rot a) (refl3 b)) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

noncomputable def iso (p : Fin 2 × Fin 3) : D ≃* S :=
  MulEquiv.ofBijective (MonoidHom.mk' (fwd (rot p.1) (refl3 p.2)) (fwd_mul p.1 p.2))
    (fwd_bij p.1 p.2)

lemma iso_r (p : Fin 2 × Fin 3) : iso p (.r 1) = rot p.1 := by
  change rot p.1 ^ (1 : ZMod 3).val = _
  rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]

lemma iso_s (p : Fin 2 × Fin 3) : iso p (.sr 0) = refl3 p.2 := by
  change refl3 p.2 * rot p.1 ^ (0 : ZMod 3).val = _
  rw [show (0 : ZMod 3).val = 0 from rfl, pow_zero, mul_one]

lemma gen (f g : D →* S) (hr : f (.r 1) = g (.r 1)) (hs : f (.sr 0) = g (.sr 0)) : f = g := by
  have key : ∀ i : ZMod 3, (DihedralGroup.r i : D) = .r 1 ^ i.val := by decide
  have key' : ∀ i : ZMod 3, (DihedralGroup.sr i : D) = .sr 0 * .r 1 ^ i.val := by decide
  ext1 x
  cases x with
  | r i => rw [key i, map_pow, map_pow, hr]
  | sr i => rw [key' i, map_mul, map_mul, map_pow, map_pow, hr, hs]

lemma images (φ : D ≃* S) : (∃ a, φ (.r 1) = rot a) ∧ (∃ b, φ (.sr 0) = refl3 b) := by
  have h1 : ∀ x : S, orderOf x = 3 → ∃ a, x = rot a := by
    intro x hx
    have h3 : x ^ 3 = 1 := by
      have := pow_orderOf_eq_one x
      rwa [hx] at this
    have h1 : x ≠ 1 := by
      rintro rfl; simp at hx
    clear hx; revert h1 h3; revert x; decide
  have h2 : ∀ x : S, orderOf x = 2 → ∃ b, x = refl3 b := by
    intro x hx
    have h3 : x ^ 2 = 1 := by
      have := pow_orderOf_eq_one x
      rwa [hx] at this
    have h1 : x ≠ 1 := by
      rintro rfl; simp at hx
    clear hx; revert h1 h3; revert x; decide
  refine ⟨h1 _ ?_, h2 _ ?_⟩
  · rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_r_one]
  · rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_sr]

/-- `x.grp.homs.isomorphisms.07.solution`. `finRotate 3` is the 3-cycle `(1 2 3)` in the
atom's numbering. -/
theorem isomorphismsD3S3 :
    Nat.card (D ≃* S) = 6 ∧
    (∀ φ : D ≃* S, (φ (.r 1) = finRotate 3 ∨ φ (.r 1) = (finRotate 3)⁻¹) ∧
      (φ (.sr 0) = swap 1 2 ∨ φ (.sr 0) = swap 0 2 ∨ φ (.sr 0) = swap 0 1)) ∧
    (∀ ρ ∈ [finRotate 3, (finRotate 3)⁻¹], ∀ τ ∈ [(swap 1 2 : S), swap 0 2, swap 0 1],
      ∃! φ : D ≃* S, φ (.r 1) = ρ ∧ φ (.sr 0) = τ) := by
  have uniq : ∀ φ ψ : D ≃* S, φ (.r 1) = ψ (.r 1) → φ (.sr 0) = ψ (.sr 0) → φ = ψ := by
    intro φ ψ hr hs
    have := gen φ.toMonoidHom ψ.toMonoidHom hr hs
    exact MulEquiv.ext fun x => DFunLike.congr_fun this x
  have inj : ∀ a a' : Fin 2, rot a = rot a' → a = a' := by decide
  have inj' : ∀ b b' : Fin 3, refl3 b = refl3 b' → b = b' := by decide
  have bij : Function.Bijective iso := by
    constructor
    · intro p q h
      have h1 : rot p.1 = rot q.1 := by rw [← iso_r, ← iso_r, h]
      have h2 : refl3 p.2 = refl3 q.2 := by rw [← iso_s, ← iso_s, h]
      exact Prod.ext (inj _ _ h1) (inj' _ _ h2)
    · intro φ
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := images φ
      exact ⟨(a, b), uniq _ _ (by rw [iso_r, ha]) (by rw [iso_s, hb])⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective iso bij)]
    simp
  · intro φ
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := images φ
    rw [ha, hb]
    constructor
    · fin_cases a <;> simp [rot]
    · fin_cases b <;> simp [refl3]
  · intro ρ hρ τ hτ
    have h1 : ∃ a, ρ = rot a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    have h2 : ∃ b, τ = refl3 b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
      rcases hτ with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    refine ⟨iso (a, b), ⟨iso_r _, iso_s _⟩, fun φ h => uniq _ _ ?_ ?_⟩
    · rw [h.1, iso_r]
    · rw [h.2, iso_s]

/-! ### `GL₂(F₃)` on the subgroups of order three -/

abbrev V := Fin 2 → ZMod 3
abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 3)
abbrev G3 := GL (Fin 2) (ZMod 3)
abbrev Lines := {H : AddSubgroup V // Nat.card H = 3}

def vec : Fin 4 → V := ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

lemma vec_order (i : Fin 4) : addOrderOf (vec i) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine addOrderOf_eq_prime ?_ ?_
  · revert i; decide
  · revert i; decide

def line (i : Fin 4) : Lines :=
  ⟨AddSubgroup.zmultiples (vec i), by rw [Nat.card_zmultiples, vec_order]⟩

lemma vec_three : ∀ i, (3 : ℤ) • vec i = 0 := by decide
lemma vec_two : ∀ i, (2 : ℤ) • vec i = -vec i := by decide
lemma vec_cover : ∀ x : V, x ≠ 0 → ∃ i, x = vec i ∨ x = -vec i := by decide

lemma mem_line (i : Fin 4) (w : V) (h : w ∈ AddSubgroup.zmultiples (vec i)) :
    w = 0 ∨ w = vec i ∨ w = -vec i := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have h3 := vec_three i
  have : k • vec i = (k % 3) • vec i := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
    rw [add_zsmul, mul_comm, mul_zsmul, h3, zsmul_zero, add_zero]
  rw [this]
  have h0 := Int.emod_nonneg k (show (3 : ℤ) ≠ 0 by decide)
  have h1 := Int.emod_lt_of_pos k (show (0 : ℤ) < 3 by decide)
  obtain e | e | e : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  · left; rw [e, zero_zsmul]
  · right; left; rw [e, one_zsmul]
  · right; right; rw [e]; exact vec_two i

lemma line_bij : Function.Bijective line := by
  constructor
  · intro i j h
    have hm : vec i ∈ AddSubgroup.zmultiples (vec j) := by
      have : AddSubgroup.zmultiples (vec i) = AddSubgroup.zmultiples (vec j) :=
        congrArg Subtype.val h
      exact this ▸ AddSubgroup.mem_zmultiples _
    have key : ∀ i j : Fin 4, (vec i = 0 ∨ vec i = vec j ∨ vec i = -vec j) → i = j := by decide
    exact key i j (mem_line j _ hm)
  · rintro ⟨H, hH⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨x, hx⟩, hx0⟩ := exists_ne (0 : H)
    have hx' : x ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨i, hi⟩ := vec_cover x hx'
    have hv : vec i ∈ H := by
      rcases hi with h | h
      · exact h ▸ hx
      · have := H.neg_mem hx
        rwa [h, neg_neg] at this
    refine ⟨i, Subtype.ext ?_⟩
    refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hv) ?_
    change Nat.card H ≤ Nat.card (AddSubgroup.zmultiples (vec i))
    rw [Nat.card_zmultiples, vec_order, hH]

instance : DistribMulAction G3 V where
  smul g v := (g : M2).mulVec v
  one_smul v := Matrix.one_mulVec v
  mul_smul g h v := (Matrix.mulVec_mulVec v (g : M2) (h : M2)).symm
  smul_zero g := Matrix.mulVec_zero (g : M2)
  smul_add g v w := Matrix.mulVec_add (g : M2) v w

open scoped Pointwise

instance : MulAction G3 Lines where
  smul g H := ⟨g • H.1,
    (show Nat.card (H.1.map (DistribSMul.toAddMonoidHom V g)) = 3 from
      (Nat.card_congr (AddSubgroup.equivMapOfInjective H.1 (DistribSMul.toAddMonoidHom V g)
        (fun _ _ e => MulAction.injective g e)).toEquiv).symm.trans H.2)⟩
  one_smul H := Subtype.ext (one_smul G3 H.1)
  mul_smul g h H := Subtype.ext (mul_smul g h H.1)

noncomputable def rho : G3 →* Perm (Fin 4) :=
  (Equiv.ofBijective line line_bij).symm.permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom G3 Lines)

lemma rho_ker (g : G3) : g ∈ rho.ker ↔ g = 1 ∨ g = -1 := by
  have h1 : g ∈ rho.ker ↔ ∀ i, g • line i = line i := by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h i
      have h' := DFunLike.congr_fun h i
      have h'' := congrArg (Equiv.ofBijective line line_bij) h'
      simp only [rho, MonoidHom.comp_apply, Perm.one_apply] at h''
      change (Equiv.ofBijective line line_bij)
        ((Equiv.ofBijective line line_bij).symm (g • line i)) = line i at h''
      rwa [Equiv.apply_symm_apply] at h''
    · intro h
      ext1 i
      change (Equiv.ofBijective line line_bij).symm (g • line i) = i
      rw [h i]
      exact (Equiv.ofBijective line line_bij).symm_apply_apply i
  rw [h1]
  constructor
  · intro h
    have key : ∀ A : M2, (∀ i, A.mulVec (vec i) = 0 ∨ A.mulVec (vec i) = vec i ∨
        A.mulVec (vec i) = -vec i) → (∀ i, A.mulVec (vec i) ≠ 0) → A = 1 ∨ A = -1 := by
      decide +kernel
    have h2 : ∀ i, (g : M2).mulVec (vec i) ∈ AddSubgroup.zmultiples (vec i) := by
      intro i
      have e : g • AddSubgroup.zmultiples (vec i) = AddSubgroup.zmultiples (vec i) :=
        congrArg Subtype.val (h i)
      have : g • vec i ∈ g • AddSubgroup.zmultiples (vec i) :=
        AddSubgroup.smul_mem_pointwise_smul _ _ _ (AddSubgroup.mem_zmultiples _)
      rwa [e] at this
    have h3 : ∀ i, (g : M2).mulVec (vec i) ≠ 0 := by
      intro i h0
      have h0' : g • vec i = 0 := h0
      have := congrArg (g⁻¹ • ·) h0'
      simp only [inv_smul_smul, smul_zero] at this
      have nz : ∀ i, vec i ≠ 0 := by decide
      exact nz i this
    rcases key g (fun i => mem_line i _ (h2 i)) h3 with e | e
    · exact Or.inl (Units.ext e)
    · exact Or.inr (Units.ext (by rw [e, Units.val_neg, Units.val_one]))
  · rintro (rfl | rfl) i
    · exact one_smul _ _
    · apply Subtype.ext
      change (-1 : G3) • AddSubgroup.zmultiples (vec i) = AddSubgroup.zmultiples (vec i)
      have e : ∀ v : V, (-1 : G3) • v = -v := by
        intro v
        change ((-1 : G3) : M2).mulVec v = -v
        rw [Units.val_neg, Units.val_one, Matrix.neg_mulVec, Matrix.one_mulVec]
      change AddSubgroup.map (DistribSMul.toAddMonoidHom V (-1 : G3))
        (AddSubgroup.zmultiples (vec i)) = _
      rw [AddMonoidHom.map_zmultiples]
      change AddSubgroup.zmultiples ((-1 : G3) • vec i) = _
      rw [e, AddSubgroup.zmultiples_neg]

lemma card_G3 : Nat.card G3 = 48 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_two]

/-- `x.grp.products.homs-and-automorphisms-of-products.16.solution`. -/
theorem linesOfF3Squared :
    Nat.card Lines = 4 ∧
    (∀ H : AddSubgroup V, Nat.card H = 3 ↔ ∃ i, H = AddSubgroup.zmultiples (vec i)) ∧
    ∃ ρ : G3 →* Perm (Fin 4),
      (∃ e : Fin 4 ≃ Lines, ∀ g i, (e (ρ g i)).1 = g • (e i).1) ∧
      (∀ g, g ∈ ρ.ker ↔ g = 1 ∨ g = -1) ∧ Function.Surjective ρ ∧
      Nonempty (G3 ⧸ ρ.ker ≃* Perm (Fin 4)) := by
  have surj : Function.Surjective rho := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have k : Nat.card rho.ker = 2 := by
      have e : (rho.ker : Set G3) = {1, -1} := by
        ext g
        exact rho_ker g
      change Nat.card (rho.ker : Set G3) = 2
      rw [e, Nat.card_coe_set_eq, Set.ncard_pair]
      intro h
      have := congrArg (fun u : G3 => (u : M2) 0 0) h
      simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq] at this
      exact absurd this (by decide)
    have r : Nat.card rho.range = 24 := by
      have := Subgroup.card_mul_index rho.ker
      rw [k, card_G3, Subgroup.index_ker] at this
      omega
    rw [← MonoidHom.range_eq_top]
    apply Subgroup.eq_top_of_card_eq
    rw [r, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  refine ⟨?_, ?_, rho, ⟨Equiv.ofBijective line line_bij, ?_⟩, rho_ker, surj,
    ⟨QuotientGroup.quotientKerEquivOfSurjective rho surj⟩⟩
  · rw [← Nat.card_congr (Equiv.ofBijective line line_bij), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · intro H
    constructor
    · intro h
      obtain ⟨i, hi⟩ := line_bij.2 ⟨H, h⟩
      exact ⟨i, (congrArg Subtype.val hi).symm⟩
    · rintro ⟨i, rfl⟩
      exact (line i).2
  · intro g i
    change ((Equiv.ofBijective line line_bij)
      ((Equiv.ofBijective line line_bij).symm (g • line i))).1 = g • (line i).1
    rw [Equiv.apply_symm_apply]
    rfl

/-! ### Unitriangular groups and Sylow subgroups -/

lemma cardGL {m : ℕ} {F : Type*} [Field F] (p : Matrix (Fin m) (Fin m) F → Prop) :
    Nat.card {g : GL (Fin m) F // p g} =
      Nat.card {A : Matrix (Fin m) (Fin m) F // A.det ≠ 0 ∧ p A} :=
  Nat.card_congr
    { toFun := fun g => ⟨g.1, ((Matrix.isUnit_iff_isUnit_det _).mp g.1.isUnit).ne_zero, g.2⟩
      invFun := fun A => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A.1 A.2.1, A.2.2⟩
      left_inv := fun _ => Subtype.ext (Units.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }

/-- Unitriangular: ones on the diagonal, zeros below it. -/
def Uni {m : ℕ} {F : Type*} [Zero F] [One F] (A : Matrix (Fin m) (Fin m) F) : Prop :=
  (∀ i, A i i = 1) ∧ ∀ i j, j < i → A i j = 0

instance {m : ℕ} {F : Type*} [Zero F] [One F] [DecidableEq F] (A : Matrix (Fin m) (Fin m) F) :
    Decidable (Uni A) :=
  have h : DecidablePred (fun i : Fin m => ∀ j, j < i → A i j = 0) := fun _ => inferInstance
  have : Decidable (∀ i j : Fin m, j < i → A i j = 0) := @Fintype.decidableForallFintype _ _ h _
  inferInstanceAs (Decidable ((∀ i, A i i = 1) ∧ ∀ i j : Fin m, j < i → A i j = 0))

lemma c3u : Fintype.card {A : M2 // A.det ≠ 0 ∧ Uni A} = 3 := by decide +kernel
lemma c3b : Fintype.card {A : M2 // A.det ≠ 0 ∧ A 1 0 = 0} = 12 := by decide +kernel
lemma c2u : Fintype.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // A.det ≠ 0 ∧ Uni A} = 2 := by
  decide +kernel

/-- `grp.sylow.false-unitriangular-for-other-primes.witness`. -/
theorem unitriangularOtherPrimes :
    (Nat.card G3 = 48 ∧ Nat.card {g : G3 // Uni (g : M2)} = 3 ∧
      Nat.card {g : G3 // (g : M2) 1 0 = 0} = 12 ∧
      ∀ P : Sylow 2 G3, Nat.card P = 16 ∧ (¬ ∀ g ∈ P, (g : M2) 1 0 = 0) ∧
        ¬ ∀ g ∈ P, Uni (g : M2)) ∧
    (Nat.card (GL (Fin 2) (ZMod 2)) = 6 ∧
      Nat.card {g : GL (Fin 2) (ZMod 2) // Uni (g : Matrix (Fin 2) (Fin 2) (ZMod 2))} = 2) ∧
    (Nat.card (GL (Fin 1) (ZMod 3)) = 2 ∧
      ∀ g : GL (Fin 1) (ZMod 3), Uni (g : Matrix (Fin 1) (Fin 1) (ZMod 3)) → g = 1) ∧
    ¬ ∀ (m : ℕ) (F : Type) [Field F] [Finite F] (r : ℕ), r.Prime →
        r ∣ Nat.card (GL (Fin m) F) →
        ∃ P : Sylow r (GL (Fin m) F), ∀ g ∈ P, Uni (g : Matrix (Fin m) (Fin m) F) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have u : Nat.card {g : G3 // Uni (g : M2)} = 3 := by
    rw [cardGL (m := 2) (F := ZMod 3) Uni, Nat.card_eq_fintype_card]
    exact c3u
  have b : Nat.card {g : G3 // (g : M2) 1 0 = 0} = 12 := by
    rw [cardGL (m := 2) (F := ZMod 3) (fun A => A 1 0 = 0), Nat.card_eq_fintype_card]
    exact c3b
  have syl : ∀ P : Sylow 2 G3, Nat.card P = 16 ∧ (¬ ∀ g ∈ P, (g : M2) 1 0 = 0) ∧
      ¬ ∀ g ∈ P, Uni (g : M2) := by
    intro P
    have c : Nat.card P = 16 := by
      rw [P.card_eq_multiplicity, card_G3]
      have : Nat.factorization 48 2 = 4 := by
        rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
          add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
      rw [this]
      norm_num
    have nb : ¬ ∀ g ∈ P, (g : M2) 1 0 = 0 := by
      intro h
      have := Nat.card_le_card_of_injective
        (fun x : P => (⟨x.1, h x.1 x.2⟩ : {g : G3 // (g : M2) 1 0 = 0}))
        (fun x y e => Subtype.ext (congrArg (fun z : {g : G3 // (g : M2) 1 0 = 0} => z.1) e))
      have h16 : Nat.card P ≤ 12 := this.trans_eq b
      omega
    exact ⟨c, nb, fun h => nb fun g hg => (h g hg).2 1 0 (by decide)⟩
  refine ⟨⟨card_G3, u, b, syl⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.card_GL_field]; simp [Fin.prod_univ_two]
  · rw [cardGL (m := 2) (F := ZMod 2) Uni, Nat.card_eq_fintype_card]
    exact c2u
  · rw [Matrix.card_GL_field]; simp
  · intro g h
    apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    simpa using h.1 0
  · intro h
    obtain ⟨P, hP⟩ := h 2 (ZMod 3) 2 Nat.prime_two (by rw [card_G3]; norm_num)
    exact (syl P).2.2 hP

/-! ### Minimal normal subgroups -/

def MinNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N

lemma minOfPrime {G : Type*} [CommGroup G] (N : Subgroup G) (h : (Nat.card N).Prime) :
    MinNormal N := by
  refine ⟨inferInstance, ?_, fun K _ hK => ?_⟩
  · rintro rfl
    rw [Subgroup.card_bot] at h
    exact Nat.not_prime_one h
  · have : Finite N := Nat.finite_of_card_ne_zero h.ne_zero
    rcases (Nat.dvd_prime h).mp (Subgroup.card_dvd_of_le hK) with e | e
    · exact Or.inl (Subgroup.eq_bot_of_card_eq K e)
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge hK e.ge)

private lemma lastDerived (G : Type*) [Group G] (m : ℕ)
    (h : Subgroup.derivedSeries G (m + 1) = ⊥) :
    (Subgroup.derivedSeries G m).Normal ∧
    ∀ a ∈ Subgroup.derivedSeries G m, ∀ b ∈ Subgroup.derivedSeries G m, a * b = b * a := by
  refine ⟨Subgroup.derivedSeries_normal G m, fun a ha b hb => ?_⟩
  rw [Subgroup.derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer] at h
  exact (Subgroup.mem_centralizer_iff.mp (h ha) b hb).symm

/-- `x.grp.solvable.minimal-normal-and-maximal-subgroups.03.solution`: (a) true, (b) false,
(c) false, (d) true. The
witnesses are `C₆` with its subgroups of orders 2 and 3, and `S₃`. -/
theorem minimalNormalTrueFalse :
    (∀ (G : Type*) [CommGroup G] [Finite G] (N : Subgroup G), MinNormal N →
      (Nat.card N).Prime) ∧
    (∃ M N : Subgroup (Multiplicative (ZMod 6)), MinNormal M ∧ MinNormal N ∧
      Nat.card M = 2 ∧ Nat.card N = 3) ∧
    (Group.IsSolvable (Perm (Fin 3)) ∧ Subgroup.center (Perm (Fin 3)) = ⊥) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G] (M N : Subgroup G),
      MinNormal M → MinNormal N →
      ∃ p a b : ℕ, p.Prime ∧ Nat.card M = p ^ a ∧ Nat.card N = p ^ b) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G],
      Subgroup.center G ≠ ⊥) ∧
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G],
      ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
    -- (d), first reason: a minimal normal subgroup exists, and every one is abelian
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] [Nontrivial G],
      (∃ N : Subgroup G, MinNormal N) ∧
      ∀ N : Subgroup G, MinNormal N → ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧
    -- (d), second reason: the last non-trivial term of the derived series
    (∀ (G : Type*) [Group G] (m : ℕ), Subgroup.derivedSeries G m ≠ ⊥ →
      Subgroup.derivedSeries G (m + 1) = ⊥ →
      (Subgroup.derivedSeries G m).Normal ∧
      ∀ a ∈ Subgroup.derivedSeries G m, ∀ b ∈ Subgroup.derivedSeries G m, a * b = b * a) := by
  have w6 : ∃ M N : Subgroup (Multiplicative (ZMod 6)), MinNormal M ∧ MinNormal N ∧
      Nat.card M = 2 ∧ Nat.card N = 3 := by
    have c : ∀ x : ZMod 6, ∀ n : ℕ, [Fact n.Prime] → n • x = 0 → x ≠ 0 →
        Nat.card (Subgroup.zpowers (Multiplicative.ofAdd x)) = n := by
      intro x n _ h1 h2
      rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf]
      exact addOrderOf_eq_prime h1 h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have c2 := c 3 2 (by decide) (by decide)
    have c3 := c 2 3 (by decide) (by decide)
    exact ⟨_, _, minOfPrime _ (by rw [c2]; exact Nat.prime_two),
      minOfPrime _ (by rw [c3]; exact Nat.prime_three), c2, c3⟩
  have sol : Group.IsSolvable (Perm (Fin 3)) := by
    have : IsCyclic (alternatingGroup (Fin 3)) :=
      isCyclic_of_prime_card (p := 3) (by rw [nat_card_alternatingGroup, Nat.card_fin]; rfl)
    let := IsCyclic.commGroup (α := alternatingGroup (Fin 3))
    refine Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype
      (Perm.sign : S →* ℤˣ) ?_
    rw [Subgroup.range_subtype]
    exact le_of_eq rfl
  have cen : Subgroup.center (Perm (Fin 3)) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro z hz
    have key : ∀ z : S, (∀ g : S, g * z = z * g) → z = 1 := by decide
    exact key z (Subgroup.mem_center_iff.mp hz)
  refine ⟨?_, w6, ⟨sol, cen⟩, ?_, ?_, ?_, ?_, fun G _ m _ h2 => lastDerived G m h2⟩
  · intro G _ _ N h
    obtain ⟨-, hne, hmin⟩ := h
    have c1 : Nat.card N ≠ 1 := fun e => hne (Subgroup.eq_bot_of_card_eq N e)
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd c1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p hd
    have ho : orderOf (x : G) = p := by rw [Subgroup.orderOf_coe, hx]
    have le : Subgroup.zpowers (x : G) ≤ N := Subgroup.zpowers_le.mpr x.2
    rcases hmin _ inferInstance le with e | e
    · rw [Subgroup.zpowers_eq_bot] at e
      rw [e, orderOf_one] at ho
      exact absurd ho.symm hp.one_lt.ne'
    · rw [← e, Nat.card_zpowers, ho]
      exact hp
  · intro h
    obtain ⟨M, N, mM, mN, c2, c3⟩ := w6
    obtain ⟨p, a, b, hp, h2, h3⟩ := h _ M N mM mN
    rw [c2] at h2
    rw [c3] at h3
    have d2 : p ∣ 2 := by
      rw [h2]
      exact dvd_pow_self p (by rintro rfl; simp at h2)
    have d3 : p ∣ 3 := by
      rw [h3]
      exact dvd_pow_self p (by rintro rfl; simp at h3)
    have : p ∣ 1 := (Nat.dvd_add_right d2).mp d3
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · intro h
    exact h (Perm (Fin 3)) cen
  · intro G _ _ _ _
    have ex : ∃ n, Subgroup.derivedSeries G n = ⊥ := Group.IsSolvable.solvable
    classical
    have hn := Nat.find_spec ex
    have n0 : Nat.find ex ≠ 0 := by
      intro e
      rw [e, Subgroup.derivedSeries_zero] at hn
      exact top_ne_bot hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero n0
    have h1 : Subgroup.derivedSeries G m ≠ ⊥ := Nat.find_min ex (by omega)
    have h2 : Subgroup.derivedSeries G (m + 1) = ⊥ := by
      rw [← Nat.succ_eq_add_one, ← hm]; exact hn
    exact ⟨_, (lastDerived G m h2).1, h1, (lastDerived G m h2).2⟩
  · intro G _ _ _ _
    constructor
    · obtain ⟨N, ⟨hN, hne⟩, hmin⟩ := Set.Finite.exists_minimal
        (s := {N : Subgroup G | N.Normal ∧ N ≠ ⊥}) (Set.toFinite _)
        ⟨⊤, inferInstance, top_ne_bot⟩
      refine ⟨N, hN, hne, fun K hK hle => ?_⟩
      by_cases h : K = ⊥
      · exact Or.inl h
      · exact Or.inr (le_antisymm hle (hmin ⟨hK, h⟩ hle))
    · intro N ⟨hN, hne, hmin⟩ a ha b hb
      have lt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hne
      have bot : ⁅N, N⁆ = ⊥ := (hmin _ inferInstance lt.le).resolve_right lt.ne
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at bot
      exact (Subgroup.mem_centralizer_iff.mp (bot ha) b hb).symm

/-! ### An automorphism of `S₆` that is not inner -/

open Arche.Lessons.Permutations in
/-- `grp.permutations.false-every-automorphism-of-sn-is-inner.witness`. -/
theorem automorphismNotInner :
    (∃ (H : Subgroup (Perm (Fin 6))) (α : MulAut (Perm (Fin 6))),
      (∃ f : Perm (Fin 5) →* Perm (Fin 6), Function.Injective f ∧ f.range = H) ∧
      H.index = 6 ∧ MulAction.IsPretransitive H (Fin 6) ∧
      (∃ b : (Perm (Fin 6) ⧸ H) ≃ Fin 6,
        α.toMonoidHom = b.permCongrHom.toMonoidHom.comp
          (MulAction.toPermHom (Perm (Fin 6)) (Perm (Fin 6) ⧸ H))) ∧
      (∃ i : Fin 6, H.map α.toMonoidHom = MulAction.stabilizer (Perm (Fin 6)) i) ∧
      (∀ σ, α ≠ MulAut.conj σ) ∧
      ∀ g : Perm (Fin 6), g.IsSwap → (α g).cycleType = Multiset.replicate 3 2) ∧
    Nat.card {g : Perm (Fin 6) // g.cycleType = {2}} = 15 ∧
    Nat.card {g : Perm (Fin 6) // g.cycleType = Multiset.replicate 3 2} = 15 ∧
    (∀ n : ℕ, n ≠ 6 → ∀ φ : MulAut (Perm (Fin n)), ∃ σ, φ = MulAut.conj σ) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → ∀ φ : MulAut (Perm (Fin n)), ∃ σ, φ = MulAut.conj σ) ∧
    ∀ n : ℕ, Nat.card {g : Perm (Fin n) // g.cycleType = {2}} = n * (n - 1) / 2 := by
  have count : ∀ n : ℕ,
      Nat.card {g : Perm (Fin n) // g.cycleType = {2}} = n * (n - 1) / 2 := by
    intro n
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType]
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [ite_eq_left (by simp)]
      simp only [Fintype.card_fin, Multiset.sum_singleton, Multiset.prod_singleton,
        Multiset.toFinset_singleton, Finset.prod_singleton, Multiset.count_singleton_self,
        Nat.factorial_one, mul_one, Nat.add_sub_cancel]
      rw [show (m + 2).factorial = (m + 2) * (m + 1) * m.factorial by
          rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc],
        show m + 2 - 2 = m by omega, show m + 1 + 1 = m + 2 by omega,
        Nat.mul_comm ((m + 2) * (m + 1)), Nat.mul_div_mul_left _ _ (Nat.factorial_pos m)]
  have w : ∃ (H : Subgroup (Perm (Fin 6))) (α : MulAut (Perm (Fin 6))),
      (∃ f : Perm (Fin 5) →* Perm (Fin 6), Function.Injective f ∧ f.range = H) ∧
      H.index = 6 ∧ MulAction.IsPretransitive H (Fin 6) ∧
      (∃ b : (Perm (Fin 6) ⧸ H) ≃ Fin 6,
        α.toMonoidHom = b.permCongrHom.toMonoidHom.comp
          (MulAction.toPermHom (Perm (Fin 6)) (Perm (Fin 6) ⧸ H))) ∧
      (∃ i : Fin 6, H.map α.toMonoidHom = MulAction.stabilizer (Perm (Fin 6)) i) ∧
      (∀ σ, α ≠ MulAut.conj σ) ∧
      ∀ g : Perm (Fin 6), g.IsSwap → (α g).cycleType = Multiset.replicate 3 2 := by
    obtain ⟨f, hf, hi, ht⟩ := AutOfS6.transitiveS5InS6
    obtain ⟨-, ⟨b⟩, h⟩ := AutOfS6.indexNCosetActionFromFive (by omega : 5 ≤ 6) f.range hi
    obtain ⟨α, hα, hst⟩ := h b
    have ni : ∀ σ, α ≠ MulAut.conj σ := by
      intro σ e
      rw [e] at hst
      have h2 := AutOfS6.conjugationMapsPointStabilizer σ
        (σ.symm (b ((1 : Perm (Fin 6)) : _ ⧸ f.range)))
      rw [Equiv.apply_symm_apply] at h2
      have h3 := Subgroup.map_injective (MulAut.conj σ).injective (hst.trans h2.symm)
      exact (AutOfS6.indexSixSubgroupTransitivity f.range hi).mp ht _ h3
    have out : α ∉ (MulAut.conj : Perm (Fin 6) →* MulAut (Perm (Fin 6))).range := by
      rintro ⟨σ, e⟩
      exact ni σ e.symm
    exact ⟨f.range, α, ⟨f, hf, rfl⟩, hi, ht, ⟨b, hα⟩, ⟨_, hst⟩, ni,
      fun g hg => AutOfS6.outerMapsSwapToTriple α out g hg⟩
  have rest : ∀ n : ℕ, n ≠ 6 → ∀ φ : MulAut (Perm (Fin n)), ∃ σ, φ = MulAut.conj σ := by
    intro n hn φ
    obtain ⟨σ, h⟩ := (AutOfSn.byTranspositions n hn).1 φ
    exact ⟨σ, h.symm⟩
  refine ⟨w, ?_, ?_, rest, ?_, count⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType]
    decide
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType]
    decide
  · intro h
    obtain ⟨H, α, -, -, -, -, -, ni, -⟩ := w
    obtain ⟨σ, e⟩ := h 6 (by omega) α
    exact ni σ e

/-! ### The number of groups of order `4p` -/

open Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2

/-- There are exactly `n` groups of order `m` up to isomorphism. -/
def GroupCount (m n : ℕ) : Prop :=
  ∃ (M : Fin n → Type) (_ : ∀ i, Group (M i)), (∀ i, Nat.card (M i) = m) ∧
    (∀ i j, Nonempty (M i ≃* M j) → i = j) ∧
    ∀ (G : Type) [Group G], Nat.card G = m → ∃ i, Nonempty (G ≃* M i)

lemma groupCount_le {m a b : ℕ} (ha : GroupCount m a) (hb : GroupCount m b) : a ≤ b := by
  obtain ⟨M, _, cm, dm, -⟩ := ha
  obtain ⟨N, _, -, -, tn⟩ := hb
  have h : ∀ i : Fin a, ∃ j : Fin b, Nonempty (M i ≃* N j) := fun i => tn (M i) (cm i)
  choose f hf using h
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨x⟩ := hf i
    obtain ⟨y⟩ := hf j
    rw [e] at x
    exact dm i j ⟨x.trans y.symm⟩
  simpa using Fintype.card_le_of_injective f inj

lemma count4p (p : ℕ) [Fact p.Prime] (h : 5 ≤ p) :
    GroupCount (4 * p) (if p % 4 = 1 then 5 else 4) := by
  have c4 : ∀ (G : Type) [Group G], Nat.card G = 4 * p → Shared.Classification p G :=
    fun G _ hG => (Semidirect.certificate h hG).1
  have base := c4 (Multiplicative (ZMod (4 * p))) (Nat.card_zmod _)
  obtain ⟨-, -, -, sizes, distinct, total⟩ := base
  have : Finite (Shared.Label p) := Nat.finite_of_card_ne_zero (by rw [total]; split <;> omega)
  let e : Fin (if p % 4 = 1 then 5 else 4) ≃ Shared.Label p :=
    (Finite.equivFinOfCardEq total).symm
  refine ⟨fun i => Shared.Model (e i), fun i => Shared.modelGroup (e i),
    fun i => sizes (e i), ?_, ?_⟩
  · rintro i j ⟨x⟩
    exact e.injective (distinct _ _ x)
  · intro G _ hG
    obtain ⟨-, -, ⟨l, hl, -⟩, -⟩ := c4 G hG
    refine ⟨e.symm l, ?_⟩
    change Nonempty (G ≃* Shared.Model (e (e.symm l)))
    rw [e.apply_symm_apply]
    exact hl

/-- `grp.classification.false-4p-count-constant.witness`. -/
theorem fourPCountNotConstant :
    GroupCount 20 5 ∧ GroupCount 28 4 ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → GroupCount (4 * p) (if p % 4 = 1 then 5 else 4)) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      Nat.card {t : (ZMod p)ˣ // orderOf t = 4} = if p % 4 = 1 then 2 else 0) ∧
    ¬ ∃ n : ℕ, ∀ p : ℕ, p.Prime → 5 ≤ p → GroupCount (4 * p) n := by
  have all : ∀ p : ℕ, p.Prime → 5 ≤ p →
      GroupCount (4 * p) (if p % 4 = 1 then 5 else 4) := by
    intro p hp h
    have : Fact p.Prime := ⟨hp⟩
    exact count4p p h
  have h5 : GroupCount 20 5 := all 5 Nat.prime_five (by omega)
  have h7 : GroupCount 28 4 := all 7 (by norm_num) (by omega)
  refine ⟨h5, h7, all, ?_, ?_⟩
  · intro p hp h
    have : Fact p.Prime := ⟨hp⟩
    have odd := hp.odd_of_ne_two (by omega)
    have c : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    have iff : 4 ∣ p - 1 ↔ p % 4 = 1 := by omega
    split
    next h1 =>
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
        IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) (by rw [c]; exact iff.mpr h1)]
      decide
    next h1 =>
      have : IsEmpty {t : (ZMod p)ˣ // orderOf t = 4} := by
        constructor
        rintro ⟨t, ht⟩
        have := orderOf_dvd_card (x := t)
        rw [ht, c] at this
        exact h1 (iff.mp this)
      simp
  · rintro ⟨n, hn⟩
    have a := hn 5 Nat.prime_five (by omega)
    have b := hn 7 (by norm_num) (by omega)
    have x := groupCount_le h5 a
    have y := groupCount_le b h7
    omega

/-! ### The group of order twelve with seven involutions -/

section Twelve

open Arche.Lessons.Astra.ClassificationFiveGroupsOfOrder1

/-- `x.tech.distinguish-by-an-invariant.04.solution`. `QuaternionGroup 3` is `Dic₃`. -/
theorem sevenInvolutions :
    (∀ (G : Type*) [Group G], Nat.card G = 12 → Nat.card {g : G // orderOf g = 2} = 7 →
      Nonempty (G ≃* DihedralGroup 6)) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧ Nat.card {g : DihedralGroup 6 // orderOf g = 2} = 7) ∧
    (Nat.card {g : Multiplicative (ZMod 12) // orderOf g = 2} = 1 ∧
      Nat.card {g : Multiplicative (ZMod 2) × Multiplicative (ZMod 6) // orderOf g = 2} = 3 ∧
      Nat.card {g : alternatingGroup (Fin 4) // orderOf g = 2} = 3 ∧
      Nat.card {g : QuaternionGroup 3 // orderOf g = 2} = 1) := by
  have key : ∀ (M : Type) [Group M] (a : ℕ) (l : List ℕ),
      Statistics.row M = (a, l) → Nat.card {g : M // orderOf g = 2} = l.getD 1 0 := by
    intro M _ a l h
    have := congrArg (fun r : ℕ × List ℕ => r.2.getD 1 0) h
    simpa [Statistics.row, Statistics.divisors, Statistics.count] using this
  have k12 := key _ _ _ Statistics.c12
  have k62 := key _ _ _ Statistics.c6c2
  have ka := key _ _ _ Statistics.a4
  have kd := key _ _ _ Statistics.d6
  have kq := key _ _ _ Statistics.dic3
  have tr : ∀ {X Y : Type _} [Group X] [Group Y] (e : X ≃* Y),
      Nat.card {g : X // orderOf g = 2} = Nat.card {g : Y // orderOf g = 2} := by
    intro X Y _ _ e
    exact Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
      change _ ↔ orderOf (e g) = 2
      rw [MulEquiv.orderOf_eq])
  have d7 : Nat.card {g : DihedralGroup 6 // orderOf g = 2} = 7 := kd
  refine ⟨?_, ⟨by rw [DihedralGroup.nat_card], d7⟩, k12, ?_, ka, kq⟩
  · intro G _ hG h7
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    have no : ∀ (M : Type) [Group M] (k : ℕ), Nat.card {g : M // orderOf g = 2} = k → k ≠ 7 →
        Nonempty (G ≃* M) → False := by
      rintro M _ k hk ne ⟨e⟩
      apply ne
      rw [← hk, ← h7]
      exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
        change _ ↔ orderOf (e g) = 2
        rw [MulEquiv.orderOf_eq])).symm
    rcases (Arche.Lessons.Astra.ClassificationOrderCompleteness1.Table.classification hG P).2.2
      with ⟨-, -, -, -, e⟩ | ⟨-, ⟨-, -, ⟨-, e⟩ | ⟨-, e⟩⟩ | ⟨-, -, ⟨-, e⟩ | ⟨-, e⟩⟩⟩
    · exact (no _ _ ka (by decide) e).elim
    · exact (no _ _ k12 (by decide) e).elim
    · exact (no _ _ kq (by decide) e).elim
    · exact (no _ _ k62 (by decide) e).elim
    · exact e
  · exact (tr (MulEquiv.prodComm)).trans k62

end Twelve

end Arche.Lessons.Sol.First.B02
