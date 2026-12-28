import Mathlib
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CommonEigenvector
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.MaschkeProjection

/-! Solutions of exercises on representations and Maschke's theorem (exercises 11 to 18). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Arche.Lessons.Sol.L5.B18

open Subgroup Representation
open Arche.Lessons.GroupProofs.ExtensionsCharacters1
open Arche.Lessons.GroupProofs.ExtensionsCharacters2

/-! ## Shared lemmas -/

/-- An irreducible representation is on a non-zero space. -/
lemma nontriv {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) [h : ρ.IsIrreducible] : Nontrivial V := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have e : (⊥ : Subrepresentation ρ) = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    exact Subsingleton.elim (α := Submodule F V) _ _
  exact bot_ne_top e

/-- An invariant subspace of an irreducible representation is `0` or everything. -/
lemma bot_or_top {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) [ρ.IsIrreducible] (W : Submodule F V)
    (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  rcases IsSimpleOrder.eq_bot_or_eq_top (⟨W, fun g v hv => hW g v hv⟩ : Subrepresentation ρ)
    with e | e
  · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
  · exact Or.inr (congrArg Subrepresentation.toSubmodule e)

/-- An irreducible representation of a finite group is finite-dimensional. -/
lemma fin_of_irred {F G V : Type*} [Field F] [Group G] [Finite G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) [ρ.IsIrreducible] : FiniteDimensional F V := by
  have := nontriv ρ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  set U := Submodule.span F (Set.range fun g : G => ρ g v) with hU
  have inv : ∀ g, ∀ w ∈ U, ρ g w ∈ U := by
    intro g w hw
    have : U ≤ U.comap (ρ g) := by
      rw [hU, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      refine Submodule.subset_span ⟨g * x, ?_⟩
      simp [map_mul]
    exact this hw
  rcases bot_or_top ρ U inv with h | h
  · have : v ∈ U := Submodule.subset_span ⟨1, by simp⟩
    rw [h, Submodule.mem_bot] at this
    exact absurd this hv
  · have : FiniteDimensional F U := FiniteDimensional.span_of_finite F (Set.finite_range _)
    rw [h] at this
    exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule F V) ≃ₗ[F] V)

/-! ## 11 -/

/-- x.grp.extensions.representations-and-maschke.11.solution -/
theorem maschke11 (G : Type*) [Group G] [Finite G] (V : Type*) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (hf : Function.Injective ρ) :
    IsCyclic (center G) := by
  have := nontriv ρ
  have := fin_of_irred ρ
  have scal : ∀ z : center G, ∃ c : ℂ, ∀ v, ρ z v = c • v := by
    intro z
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ (z : G))
    refine ⟨c, ?_⟩
    have inv : ∀ g, ∀ w ∈ Module.End.eigenspace (ρ (z : G)) c,
        ρ g w ∈ Module.End.eigenspace (ρ (z : G)) c := by
      intro g w hw
      rw [Module.End.mem_eigenspace_iff] at hw ⊢
      have hz : g * (z : G) = z * g := mem_center_iff.mp z.2 g
      rw [← Module.End.mul_apply, ← map_mul, ← hz, map_mul, Module.End.mul_apply, hw, map_smul]
    rcases bot_or_top ρ _ inv with h | h
    · exact absurd h hc
    · intro v
      have : v ∈ Module.End.eigenspace (ρ (z : G)) c := by rw [h]; trivial
      exact Module.End.mem_eigenspace_iff.mp this
  choose c hc using scal
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have uniq : ∀ a b : ℂ, a • v = b • v → a = b := fun a b h => smul_left_injective ℂ hv h
  let lam : center G →* ℂ :=
    { toFun := c
      map_one' := by
        refine uniq _ _ ?_
        rw [← hc]; simp
      map_mul' := fun a b => by
        refine uniq _ _ ?_
        rw [← hc, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hc b, map_smul, hc a,
          smul_smul, mul_comm] }
  refine isCyclic_of_injective_ringHom lam ?_
  intro a b h
  have : ρ (a : G) = ρ (b : G) := by
    refine LinearMap.ext fun w => ?_
    rw [hc a, hc b]
    show lam a • w = lam b • w
    rw [h]
  exact Subtype.ext (hf this)

/-! ## 12 -/

/-- A representation of a finite group on `ℂ²` in which two operators do not commute is
irreducible. -/
lemma irr_of_noncomm {G : Type*} [Group G] [Finite G]
    (ρ : Representation ℂ G (Fin 2 → ℂ)) (a b : G) (hab : ρ a * ρ b ≠ ρ b * ρ a) :
    ρ.IsIrreducible := by
  have key : ∀ W : Submodule ℂ (Fin 2 → ℂ), (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h0, h1⟩ := hcon
    have hcard : (Nat.card G : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]; exact Nat.card_pos.ne'
    obtain ⟨U, hU, hc⟩ := MaschkeProjection.maschke hcard ρ W hW
    have hdim := Submodule.finrank_add_eq_of_isCompl hc
    rw [Module.finrank_fin_fun] at hdim
    have hW0 : Module.finrank ℂ W ≠ 0 := fun h => h0 (Submodule.finrank_eq_zero.mp h)
    have hW2 : Module.finrank ℂ W ≠ 2 := fun h =>
      h1 (Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun]))
    have line : ∀ L : Submodule ℂ (Fin 2 → ℂ), Module.finrank ℂ L = 1 →
        (∀ g, ∀ w ∈ L, ρ g w ∈ L) → ∀ w ∈ L, ρ a (ρ b w) = ρ b (ρ a w) := by
      intro L hL hi w hw
      obtain ⟨⟨v, hv⟩, hv0, gen⟩ := finrank_eq_one_iff'.mp hL
      have eig : ∀ g, ∃ c : ℂ, ρ g v = c • v := by
        intro g
        obtain ⟨c, hc⟩ := gen ⟨_, hi g v hv⟩
        exact ⟨c, (congrArg Subtype.val hc).symm⟩
      obtain ⟨c, hc⟩ := eig a
      obtain ⟨d, hd⟩ := eig b
      obtain ⟨e, he⟩ := gen ⟨w, hw⟩
      have he' : e • v = w := congrArg Subtype.val he
      rw [← he']
      simp only [map_smul, hc, hd]
      rw [smul_comm d c]
    apply hab
    refine LinearMap.ext fun v => ?_
    have : v ∈ W ⊔ U := by rw [hc.sup_eq_top]; trivial
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp this
    simp only [Module.End.mul_apply, map_add]
    rw [line W (by omega) hW x hx, line U (by omega) hU y hy]
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun e => ?_⟩
    have : (⊥ : Submodule ℂ (Fin 2 → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top this
  refine ⟨fun S => ?_⟩
  rcases key S.toSubmodule (fun g w hw => S.apply_mem_toSubmodule g hw) with e | e
  · exact Or.inl (Subrepresentation.toSubmodule_injective e)
  · exact Or.inr (Subrepresentation.toSubmodule_injective e)

/-- A representation on `ℂ²` whose operators commute is reducible. -/
lemma red_of_comm {H : Type*} [Group H] (σ : Representation ℂ H (Fin 2 → ℂ))
    (hc : ∀ a b : H, a * b = b * a) : ¬ σ.IsIrreducible := by
  intro hi
  have comm : ∀ g h, σ g ∘ₗ σ h = σ h ∘ₗ σ g := by
    intro g h
    show σ g * σ h = σ h * σ g
    rw [← map_mul, ← map_mul, hc]
  obtain ⟨v, hv, χ, hχ⟩ :=
    ((CommonEigenvector.common_eigenvector (F := ℂ) (Fin 2 → ℂ)).2 H σ).2 comm
  have inv : ∀ g, ∀ w ∈ Submodule.span ℂ {v}, σ g w ∈ Submodule.span ℂ {v} := by
    intro g w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hχ]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  have h1 : Module.finrank ℂ (Submodule.span ℂ {v}) = 1 := finrank_span_singleton hv
  rcases bot_or_top σ _ inv with e | e
  · rw [e, finrank_bot] at h1; omega
  · rw [e, finrank_top, Module.finrank_fin_fun] at h1; omega

/-- Every representation on `ℂ²` of a group whose proper subgroups are abelian is reducible on each
proper subgroup. -/
lemma restrict_red {G : Type*} [Group G] (ρ : Representation ℂ G (Fin 2 → ℂ))
    (hab : ∀ H : Subgroup G, H ≠ ⊤ → ∀ a b : H, a * b = b * a) :
    ∀ H : Subgroup G, H ≠ ⊤ → ¬ Representation.IsIrreducible (ρ.comp H.subtype) :=
  fun H hH => red_of_comm _ (hab H hH)

lemma comm_of_card_dvd {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hH : H ≠ ⊤)
    (n : ℕ) (hn : Nat.card G = n) (h : ∀ d, d ∣ n → d ≠ n → d = 1 ∨ d.Prime ∨ d = 2 ^ 2) :
    ∀ a b : H, a * b = b * a := by
  have hd : Nat.card H ∣ n := hn ▸ Subgroup.card_subgroup_dvd_card H
  have hne : Nat.card H ≠ n := fun e => hH (Subgroup.eq_top_of_card_eq H (e.trans hn.symm))
  intro a b
  rcases h _ hd hne with h1 | hp | h4
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
    exact Subsingleton.elim _ _
  · have : Fact (Nat.card H).Prime := ⟨hp⟩
    have : IsCyclic H := isCyclic_of_prime_card (p := Nat.card H) rfl
    exact IsCyclic.commGroup.mul_comm a b
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h4
    exact this.is_comm.comm a b

def qA : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
def qB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- `a i ↦ A^i`, `xa i ↦ B A^i` -/
def qM : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) ℂ
  | .a i => qA ^ (show ZMod 4 from i).val
  | .xa i => qB * qA ^ (show ZMod 4 from i).val

lemma qA2 : qA ^ 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qA, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma qA4 : qA ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, qA2, neg_one_sq]

lemma qB2 : qB * qB = qA ^ 2 := by
  rw [qA2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [qB, Matrix.mul_apply, Fin.sum_univ_two]

lemma qAB : qA * qB = qB * qA ^ 3 := by
  rw [pow_succ, qA2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [qA, qB, Matrix.mul_apply, Fin.sum_univ_two]

lemma qpow (n : ℕ) : qA ^ (n % 4) = qA ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, qA4, one_pow, mul_one]

lemma qpowadd (i j : ZMod 4) : qA ^ (i + j).val = qA ^ i.val * qA ^ j.val := by
  rw [ZMod.val_add, qpow, pow_add]

lemma qpowB (n : ℕ) : qA ^ n * qB = qB * qA ^ (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, qAB, ← mul_assoc, ih, mul_assoc, ← pow_add, Nat.mul_succ]

lemma qpowBz (i : ZMod 4) : qA ^ i.val * qB = qB * qA ^ (-i).val := by
  have h : ∀ k : ZMod 4, (3 * k.val) % 4 = (-k).val := by decide
  rw [qpowB, ← qpow, h]

def qrep : Representation ℂ (QuaternionGroup 2) (Fin 2 → ℂ) where
  toFun g := Matrix.toLinAlgEquiv' (qM g)
  map_one' := by
    have : qM 1 = 1 := by
      show qA ^ (0 : ZMod 4).val = 1
      simp
    rw [this, map_one]
  map_mul' x y := by
    have : qM (x * y) = qM x * qM y := by
      rcases x with i | i <;> rcases y with j | j
      · change ZMod 4 at i j
        show qA ^ (i + j : ZMod 4).val = qA ^ i.val * qA ^ j.val
        rw [qpowadd]
      · change ZMod 4 at i j
        show qB * qA ^ (j - i : ZMod 4).val = qA ^ i.val * (qB * qA ^ j.val)
        rw [← mul_assoc, qpowBz, mul_assoc, ← qpowadd, neg_add_eq_sub]
      · change ZMod 4 at i j
        show qB * qA ^ (i + j : ZMod 4).val = qB * qA ^ i.val * qA ^ j.val
        rw [qpowadd, mul_assoc]
      · change ZMod 4 at i j
        show qA ^ ((2 : ZMod 4) + j - i).val = qB * qA ^ i.val * (qB * qA ^ j.val)
        rw [mul_assoc, ← mul_assoc (qA ^ i.val), qpowBz, mul_assoc, ← mul_assoc qB, qB2,
          ← qpowadd]
        have h2 : qA ^ 2 = qA ^ (2 : ZMod 4).val := rfl
        rw [h2, ← qpowadd]
        congr 2
        ring
    rw [this, map_mul]

lemma qApow (n : ℕ) : qA ^ n = !![Complex.I ^ n, 0; 0, (-Complex.I) ^ n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qA, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

lemma qM_inj : Function.Injective qM := by
  intro x y h
  have prim : IsPrimitiveRoot Complex.I 4 := by
    refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) Complex.I_pow_four (fun l h0 h4 e => ?_)
    interval_cases l
    · have := congrArg Complex.im e
      norm_num at this
    · rw [Complex.I_sq] at e
      norm_num at e
    · rw [pow_succ, Complex.I_sq] at e
      have := congrArg Complex.im e
      norm_num at this
  have key : ∀ i j : ZMod 4, Complex.I ^ i.val = Complex.I ^ j.val → i = j := fun i j e =>
    ZMod.val_injective 4 (prim.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) e)
  have a00 : ∀ i : ℕ, (qA ^ i) 0 0 = Complex.I ^ i := fun i => by rw [qApow]; rfl
  have b00 : ∀ i : ℕ, (qB * qA ^ i) 0 0 = 0 := fun i => by
    rw [qApow]; simp [qB, Matrix.mul_apply, Fin.sum_univ_two]
  have b10 : ∀ i : ℕ, (qB * qA ^ i) 1 0 = -Complex.I ^ i := fun i => by
    rw [qApow]; simp [qB, Matrix.mul_apply, Fin.sum_univ_two]
  have e00 := congrFun (congrFun h 0) 0
  have e10 := congrFun (congrFun h 1) 0
  rcases x with i | i <;> rcases y with j | j <;> change ZMod 4 at i j
  · change (qA ^ i.val) 0 0 = (qA ^ j.val) 0 0 at e00
    rw [a00, a00] at e00
    rw [key i j e00]
  · change (qA ^ i.val) 0 0 = (qB * qA ^ j.val) 0 0 at e00
    rw [a00, b00] at e00
    exact absurd e00 (pow_ne_zero _ Complex.I_ne_zero)
  · change (qB * qA ^ i.val) 0 0 = (qA ^ j.val) 0 0 at e00
    rw [a00, b00] at e00
    exact absurd e00.symm (pow_ne_zero _ Complex.I_ne_zero)
  · change (qB * qA ^ i.val) 1 0 = (qB * qA ^ j.val) 1 0 at e10
    rw [b10, b10, neg_inj] at e10
    rw [key i j e10]

def permE (v : Fin 2 → ℂ) : Fin 3 → ℂ := ![v 0, v 1, -v 0 - v 1]

lemma permE_sum (v : Fin 2 → ℂ) : ∑ i, permE v i = 0 := by
  simp [permE, Fin.sum_univ_three]

lemma permE_restrict (w : Fin 3 → ℂ) (hw : ∑ i, w i = 0) : permE (fun i => w i.castSucc) = w := by
  rw [Fin.sum_univ_three] at hw
  ext i; fin_cases i
  · rfl
  · rfl
  · show -w 0 - w 1 = w 2
    linear_combination -hw

/-- `S₃` on the plane of coordinate sum `0`, in the coordinates `(w₀, w₁)`. -/
def srep : Representation ℂ (Equiv.Perm (Fin 3)) (Fin 2 → ℂ) where
  toFun σ :=
    { toFun := fun v i => permE v (σ.symm i.castSucc)
      map_add' := fun u v => by
        have : ∀ k, permE (u + v) k = permE u k + permE v k := by
          intro k; fin_cases k <;> simp [permE]; ring
        funext i; exact this _
      map_smul' := fun c v => by
        have : ∀ k, permE (c • v) k = c * permE v k := by
          intro k; fin_cases k <;> simp [permE]; ring
        funext i; exact this _ }
  map_one' := by
    refine LinearMap.ext fun v => funext fun i => ?_
    show permE v i.castSucc = v i
    fin_cases i <;> rfl
  map_mul' σ τ := by
    refine LinearMap.ext fun v => funext fun i => ?_
    have h : permE (fun j => permE v (τ.symm j.castSucc)) = fun k => permE v (τ.symm k) := by
      refine permE_restrict (fun k => permE v (τ.symm k)) ?_
      rw [Equiv.sum_comp τ.symm (permE v), permE_sum]
    exact (congrFun h (σ.symm i.castSucc)).symm

/-- x.grp.extensions.representations-and-maschke.12.solution -/
theorem maschke12 :
    (Nat.card (QuaternionGroup 2) = 8 ∧ Function.Injective qrep ∧
      qrep (.a 1) = Matrix.toLin' !![Complex.I, 0; 0, -Complex.I] ∧
      qrep (.xa 0) = Matrix.toLin' !![0, 1; -1, 0] ∧
      qrep (.a 1 * .xa 0) = Matrix.toLin' !![0, Complex.I; Complex.I, 0] ∧
      qrep.IsIrreducible ∧
      ∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊤ →
        ¬ Representation.IsIrreducible (qrep.comp H.subtype)) ∧
    ((∀ (σ : Equiv.Perm (Fin 3)) (v : Fin 2 → ℂ) (i : Fin 2),
        srep σ v i = (![v 0, v 1, -v 0 - v 1] : Fin 3 → ℂ) (σ.symm i.castSucc)) ∧
      srep.IsIrreducible ∧
      ∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊤ →
        ¬ Representation.IsIrreducible (srep.comp H.subtype)) ∧
    (∀ (G : Type*) [Group G] [Finite G], (∃ a b : G, a * b ≠ b * a) →
      (∀ H : Subgroup G, H ≠ ⊤ → ∀ a b : H, a * b = b * a) →
      ∀ ρ : Representation ℂ G (Fin 2 → ℂ), ρ.IsIrreducible →
        ∀ H : Subgroup G, H ≠ ⊤ → ¬ Representation.IsIrreducible (ρ.comp H.subtype)) := by
  have hcard : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨⟨hcard, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨fun σ v i => rfl, ?_, ?_⟩,
    fun G _ _ _ hab ρ _ => restrict_red ρ hab⟩
  · intro x y h
    exact qM_inj (Matrix.toLinAlgEquiv'.injective h)
  · refine congrArg Matrix.toLin' ?_
    exact pow_one qA
  · refine congrArg Matrix.toLin' ?_
    show qB * qA ^ (0 : ZMod 4).val = qB
    simp
  · refine congrArg Matrix.toLin' ?_
    show qB * qA ^ (3 : ZMod 4).val = _
    have : (3 : ZMod 4).val = 3 := rfl
    rw [this, pow_succ, qA2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [qA, qB, Matrix.mul_apply, Fin.sum_univ_two]
  · refine irr_of_noncomm qrep (.a 1) (.xa 0) (fun h => ?_)
    have := LinearMap.congr_fun h ![1, 0]
    have := congrFun this 1
    change (qA ^ 1).mulVec ((qB * qA ^ 0).mulVec ![1, 0]) 1
      = (qB * qA ^ 0).mulVec ((qA ^ 1).mulVec ![1, 0]) 1 at this
    simp [qA, qB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    have := congrArg Complex.im this
    norm_num at this
  · refine restrict_red qrep (fun H hH => comm_of_card_dvd H hH 8 hcard ?_)
    intro d hd hne
    have : d ≤ 8 := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> first | omega | (right; left; norm_num)
  · refine irr_of_noncomm srep (Equiv.swap 0 1) (Equiv.swap 1 2) (fun h => ?_)
    have := congrFun (LinearMap.congr_fun h ![1, 0]) 0
    change permE (fun i => permE ![1, 0] ((Equiv.swap (1 : Fin 3) 2).symm i.castSucc))
        ((Equiv.swap (0 : Fin 3) 1).symm 0)
      = permE (fun i => permE ![1, 0] ((Equiv.swap (0 : Fin 3) 1).symm i.castSucc))
        ((Equiv.swap (1 : Fin 3) 2).symm 0) at this
    simp [permE, Equiv.swap_apply_def] at this
  · have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; rfl
    refine restrict_red srep (fun H hH => comm_of_card_dvd H hH 6 h6 ?_)
    intro d hd hne
    have : d ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> first | omega | (right; left; norm_num)

/-! ## 13 -/

/-- x.grp.extensions.representations-and-maschke.13.solution -/
theorem maschke13 (G : Type*) [Group G] [Finite G] (A : Subgroup G) (hA : ∀ a b : A, a * b = b * a)
    (V : Type*) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    FiniteDimensional ℂ V ∧ Module.finrank ℂ V ≤ A.index := by
  have := nontriv ρ
  have := fin_of_irred ρ
  refine ⟨this, ?_⟩
  have comm : ∀ a b : A, (ρ.comp A.subtype) a ∘ₗ (ρ.comp A.subtype) b
      = (ρ.comp A.subtype) b ∘ₗ (ρ.comp A.subtype) a := by
    intro a b
    show (ρ.comp A.subtype) a * (ρ.comp A.subtype) b
      = (ρ.comp A.subtype) b * (ρ.comp A.subtype) a
    rw [← map_mul, ← map_mul, hA]
  obtain ⟨v, hv, χ, hχ⟩ :=
    ((CommonEigenvector.common_eigenvector (F := ℂ) V).2 A (ρ.comp A.subtype)).2 comm
  have h : ∀ a : A, ∃ c : ℂ, ρ (a : G) v = c • v := fun a => ⟨_, hχ a⟩
  have : Fintype (G ⧸ A) := Fintype.ofFinite _
  set U := Submodule.span ℂ (Set.range fun q : G ⧸ A => ρ q.out v) with hU
  have mem : ∀ g : G, ρ g v ∈ U := by
    intro g
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul A g
    obtain ⟨c, hc⟩ := h a⁻¹
    have e : g = (QuotientGroup.mk g : G ⧸ A).out * ((a⁻¹ : A) : G) := by
      rw [ha]; simp
    have : ρ g v = c • ρ (QuotientGroup.mk g : G ⧸ A).out v := by
      conv_lhs => rw [e]
      rw [map_mul, Module.End.mul_apply, hc, map_smul]
    rw [this]
    exact U.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  have inv : ∀ g, ∀ w ∈ U, ρ g w ∈ U := by
    intro g w hw
    have : U ≤ U.comap (ρ g) := by
      rw [hU, Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      show ρ g (ρ q.out v) ∈ U
      rw [← Module.End.mul_apply, ← map_mul]
      exact mem _
    exact this hw
  rcases bot_or_top ρ U inv with e | e
  · have := mem 1
    rw [e, Submodule.mem_bot, map_one] at this
    exact absurd this hv
  · have := finrank_range_le_card (R := ℂ) (fun q : G ⧸ A => ρ q.out v)
    rw [Set.finrank, ← hU, e, finrank_top, ← Nat.card_eq_fintype_card] at this
    exact this

/-! ## 14 -/

lemma compl14 (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    (G : Type*) [Group G] [Finite G] (hG : ¬ p ∣ Nat.card G) (act : G → (V →+ V))
    (h1 : ∀ x, act 1 x = x) (hm : ∀ a b x, act (a * b) x = act a (act b x))
    (B : AddSubgroup V) (hB : ∀ g, ∀ b ∈ B, act g b ∈ B) :
    ∃ C : AddSubgroup V, (∀ g, ∀ c ∈ C, act g c ∈ C) ∧ (∀ x, x ∈ B → x ∈ C → x = 0) ∧
      ∀ x, ∃ b ∈ B, ∃ c ∈ C, b + c = x := by
  let ρ : Representation (ZMod p) G V :=
    { toFun := fun g => (act g).toZModLinearMap p
      map_one' := LinearMap.ext fun x => h1 x
      map_mul' := fun a b => LinearMap.ext fun x => hm a b x }
  have hcard : (Nat.card G : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hG
  let W : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p B
  have hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W := fun g w hw => hB g w hw
  obtain ⟨U, hU, hc⟩ := MaschkeProjection.maschke hcard ρ W hW
  refine ⟨U.toAddSubgroup, fun g c hc' => hU g c hc', fun x hx hx' => ?_, fun x => ?_⟩
  · have : x ∈ W ⊓ U := ⟨hx, hx'⟩
    rwa [hc.inf_eq_bot, Submodule.mem_bot] at this
  · have : x ∈ W ⊔ U := by rw [hc.sup_eq_top]; trivial
    obtain ⟨b, hb, c, hc', e⟩ := Submodule.mem_sup.mp this
    exact ⟨b, hb, c, hc', e⟩

/-- x.grp.extensions.representations-and-maschke.14.solution -/
theorem maschke14 (p : ℕ) (hp : p.Prime) (A : Type*) [CommGroup A] [Finite A]
    (hA : ∀ a : A, a ^ p = 1) (G : Type*) [Group G] [Finite G] (hG : ¬ p ∣ Nat.card G)
    [MulDistribMulAction G A] (B : Subgroup A)
    (hB : ∀ g : G, (fun a : A => g • a) '' (B : Set A) = B) :
    ∃ C : Subgroup A, (∀ g : G, (fun a : A => g • a) '' (C : Set A) = C) ∧
      B ⊓ C = ⊥ ∧ B ⊔ C = ⊤ ∧ Function.Bijective (fun x : B × C => (x.1 : A) * (x.2 : A)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hA' : ∀ x : Additive A, p • x = 0 := fun x => hA x.toMul
  let : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule hA'
  let act : G → (Additive A →+ Additive A) := fun g =>
    (MulDistribMulAction.toMonoidHom A g).toAdditive
  have hW : ∀ g, ∀ b ∈ B.toAddSubgroup, act g b ∈ B.toAddSubgroup := by
    intro g w hw
    have : g • w.toMul ∈ (fun a : A => g • a) '' (B : Set A) := ⟨w.toMul, hw, rfl⟩
    rw [hB] at this
    exact this
  obtain ⟨U, hU, h0, hdec⟩ := compl14 p (Additive A) G hG act
    (fun x => congrArg Additive.ofMul (one_smul G x.toMul))
    (fun a b x => congrArg Additive.ofMul (mul_smul a b x.toMul)) B.toAddSubgroup hW
  let C : Subgroup A := AddSubgroup.toSubgroup' U
  have hinf : B ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    exact Subgroup.mem_bot.mpr (h0 (Additive.ofMul a) ha.1 ha.2)
  have dec : ∀ a : A, ∃ b ∈ B, ∃ c ∈ C, b * c = a := by
    intro a
    obtain ⟨x, hx, y, hy, e⟩ := hdec (Additive.ofMul a)
    exact ⟨x.toMul, hx, y.toMul, hy, e⟩
  have hsup : B ⊔ C = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨b, hb, c, hcc, rfl⟩ := dec a
    exact Subgroup.mul_mem_sup hb hcc
  have Cinv : ∀ g : G, ∀ c ∈ C, g • c ∈ C := fun g c hc' => hU g (Additive.ofMul c) hc'
  refine ⟨C, fun g => ?_, hinf, hsup, ?_, ?_⟩
  · ext c
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact Cinv g d hd
    · intro hc'
      exact ⟨g⁻¹ • c, Cinv _ _ hc', smul_inv_smul g c⟩
  · exact Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hinf)
  · intro a
    obtain ⟨b, hb, c, hc', e⟩ := dec a
    exact ⟨(⟨b, hb⟩, ⟨c, hc'⟩), e⟩

/-! ## 15 -/

lemma count15 {F G V X : Type*} [Field F] [IsAlgClosed F] [Group G] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (ρ : Representation F G V) (σ : Representation F G X) [σ.IsIrreducible]
    {k : ℕ} (U : Fin k → Subrepresentation ρ)
    (hU : DirectSum.IsInternal fun i => (U i).toSubmodule)
    (hirr : ∀ i, (U i).toRepresentation.IsIrreducible) :
    Module.finrank F (IntertwiningMap σ ρ)
      = Nat.card {i : Fin k // Nonempty (Representation.Equiv σ (U i).toRepresentation)} := by
  classical
  let e : (Π i, (U i).toSubmodule) ≃ₗ[F] V :=
    (DirectSum.linearEquivFunOnFintype F (Fin k) fun i => (U i).toSubmodule).symm ≪≫ₗ
      LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (U i).toSubmodule) hU
  have esum : ∀ f, e f = ∑ i, (f i : V) := by
    intro f
    have : e.toLinearMap = ∑ i, (U i).toSubmodule.subtype ∘ₗ LinearMap.proj i := by
      refine LinearMap.pi_ext fun i x => ?_
      have l : e (Pi.single i x) = (x : V) := by
        show DirectSum.coeLinearMap (fun i => (U i).toSubmodule)
          ((DirectSum.linearEquivFunOnFintype F (Fin k) fun i => (U i).toSubmodule).symm
            (Pi.single i x)) = x
        rw [DirectSum.linearEquivFunOnFintype_symm_single, DirectSum.coeLinearMap_lof]
      rw [LinearEquiv.coe_coe, l, LinearMap.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    have := LinearMap.congr_fun this f
    simpa using this
  have eeq : ∀ g (f : Π i, (U i).toSubmodule),
      e (fun i => (U i).toRepresentation g (f i)) = ρ g (e f) := by
    intro g f
    rw [esum, esum, map_sum]
    rfl
  have esymm : ∀ g v i, e.symm (ρ g v) i = (U i).toRepresentation g (e.symm v i) := by
    intro g v i
    have : e.symm (ρ g v) = fun i => (U i).toRepresentation g (e.symm v i) := by
      apply e.injective
      rw [eeq, e.apply_symm_apply, e.apply_symm_apply]
    exact congrFun this i
  let fwd : IntertwiningMap σ ρ → Π i, IntertwiningMap σ (U i).toRepresentation := fun T i =>
    ⟨LinearMap.proj i ∘ₗ e.symm.toLinearMap ∘ₗ T.toLinearMap, fun g => by
      refine LinearMap.ext fun x => ?_
      show e.symm (T (σ g x)) i = (U i).toRepresentation g (e.symm (T x) i)
      rw [← esymm]
      have : T (σ g x) = ρ g (T x) := LinearMap.congr_fun (T.isIntertwining' g) x
      rw [this]⟩
  let bwd : (Π i, IntertwiningMap σ (U i).toRepresentation) → IntertwiningMap σ ρ := fun S =>
    ⟨e.toLinearMap ∘ₗ LinearMap.pi fun i => (S i).toLinearMap, fun g => by
      refine LinearMap.ext fun x => ?_
      show e (fun i => S i (σ g x)) = ρ g (e fun i => S i x)
      rw [← eeq]
      congr 1
      funext i
      exact LinearMap.congr_fun ((S i).isIntertwining' g) x⟩
  let E : IntertwiningMap σ ρ ≃ₗ[F] Π i, IntertwiningMap σ (U i).toRepresentation :=
    { toFun := fwd
      invFun := bwd
      map_add' := fun S T => by
        funext i
        apply IntertwiningMap.toLinearMap_injective (A := F)
        refine LinearMap.ext fun x => ?_
        show e.symm (S x + T x) i = e.symm (S x) i + e.symm (T x) i
        rw [map_add]; rfl
      map_smul' := fun c T => by
        funext i
        apply IntertwiningMap.toLinearMap_injective (A := F)
        refine LinearMap.ext fun x => ?_
        show e.symm (c • T x) i = c • e.symm (T x) i
        rw [map_smul]; rfl
      left_inv := fun T => by
        apply IntertwiningMap.toLinearMap_injective (A := F)
        refine LinearMap.ext fun x => ?_
        show e (e.symm (T x)) = T x
        rw [e.apply_symm_apply]
      right_inv := fun S => by
        funext i
        apply IntertwiningMap.toLinearMap_injective (A := F)
        refine LinearMap.ext fun x => ?_
        show e.symm (e fun i => S i x) i = S i x
        rw [e.symm_apply_apply] }
  have fin : ∀ i, FiniteDimensional F (IntertwiningMap σ (U i).toRepresentation) := fun i =>
    FiniteDimensional.of_injective
      ({ toFun := fun f => f.toLinearMap
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        IntertwiningMap σ (U i).toRepresentation →ₗ[F] (X →ₗ[F] (U i).toSubmodule))
      (IntertwiningMap.toLinearMap_injective σ (U i).toRepresentation)
  have one : ∀ i, Module.finrank F (IntertwiningMap σ (U i).toRepresentation)
      = if Nonempty (Representation.Equiv σ (U i).toRepresentation) then 1 else 0 := by
    intro i
    have := hirr i
    split_ifs with h
    · obtain ⟨φ⟩ := h
      let L : IntertwiningMap σ σ ≃ₗ[F] IntertwiningMap σ (U i).toRepresentation :=
        { toFun := fun f => φ.toIntertwiningMap.comp f
          invFun := fun f => φ.symm.toIntertwiningMap.comp f
          map_add' := fun a b => by
            apply IntertwiningMap.toLinearMap_injective (A := F)
            refine LinearMap.ext fun x => ?_
            show φ.toLinearEquiv (a x + b x) = φ.toLinearEquiv (a x) + φ.toLinearEquiv (b x)
            rw [map_add]
          map_smul' := fun c a => by
            apply IntertwiningMap.toLinearMap_injective (A := F)
            refine LinearMap.ext fun x => ?_
            show φ.toLinearEquiv (c • a x) = c • φ.toLinearEquiv (a x)
            rw [map_smul]
          left_inv := fun f => by
            apply IntertwiningMap.toLinearMap_injective (A := F)
            refine LinearMap.ext fun x => ?_
            show φ.toLinearEquiv.symm (φ.toLinearEquiv (f x)) = f x
            rw [LinearEquiv.symm_apply_apply]
          right_inv := fun f => by
            apply IntertwiningMap.toLinearMap_injective (A := F)
            refine LinearMap.ext fun x => ?_
            show φ.toLinearEquiv (φ.toLinearEquiv.symm (f x)) = f x
            rw [LinearEquiv.apply_symm_apply] }
      rw [← L.finrank_eq]
      exact IsIrreducible.finrank_intertwiningMap_self σ
    · have : Subsingleton (IntertwiningMap σ (U i).toRepresentation) := by
        refine subsingleton_of_forall_eq 0 fun f => ?_
        rcases IsIrreducible.bijective_or_eq_zero f with hb | h0
        · exact absurd ⟨IntertwiningMap.ofBijective f hb⟩ h
        · exact h0
      exact Module.finrank_zero_of_subsingleton
  rw [E.finrank_eq, Module.finrank_pi_fintype, Finset.sum_congr rfl fun i _ => one i,
    Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- x.grp.extensions.representations-and-maschke.15.solution -/
theorem maschke15 (F : Type*) [Field F] [IsAlgClosed F] (G : Type*) [Group G]
    (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (X : Type*) [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (ρ : Representation F G V) (σ : Representation F G X) [σ.IsIrreducible]
    {k : ℕ} (U : Fin k → Subrepresentation ρ)
    (hU : DirectSum.IsInternal fun i => (U i).toSubmodule)
    (hirr : ∀ i, (U i).toRepresentation.IsIrreducible) :
    Module.finrank F (IntertwiningMap σ ρ)
      = Nat.card {i : Fin k // Nonempty (Representation.Equiv σ (U i).toRepresentation)} ∧
    ∀ {l : ℕ} (W : Fin l → Subrepresentation ρ),
      (DirectSum.IsInternal fun j => (W j).toSubmodule) →
      (∀ j, (W j).toRepresentation.IsIrreducible) →
      Nat.card {j : Fin l // Nonempty (Representation.Equiv σ (W j).toRepresentation)}
        = Nat.card {i : Fin k // Nonempty (Representation.Equiv σ (U i).toRepresentation)} :=
  ⟨count15 ρ σ U hU hirr, fun W hW hi => by
    rw [← count15 ρ σ W hW hi, ← count15 ρ σ U hU hirr]⟩

/-! ## 16 -/

/-- the map `x ↦ ±x + b`, with `e = 0` for `+` -/
def E18 := (ZMod 3 × ZMod 3) × ZMod 2

instance : DecidableEq E18 := inferInstanceAs (DecidableEq ((ZMod 3 × ZMod 3) × ZMod 2))
instance : Fintype E18 := inferInstanceAs (Fintype ((ZMod 3 × ZMod 3) × ZMod 2))

def sg (e : ZMod 2) (b : ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 := if e = 0 then b else -b

instance : Mul E18 := ⟨fun x y => (x.1 + sg x.2 y.1, x.2 + y.2)⟩
instance : One E18 := ⟨(((0, 0), 0) : (ZMod 3 × ZMod 3) × ZMod 2)⟩
instance : Inv E18 := ⟨fun x => (-(sg x.2 x.1), x.2)⟩

instance : Group E18 :=
  Group.ofLeftAxioms
    (show ∀ a b c : E18, a * b * c = a * (b * c) by decide +kernel)
    (show ∀ a : E18, 1 * a = a by decide)
    (show ∀ a : E18, a⁻¹ * a = 1 by decide)

def tr : Multiplicative (ZMod 3 × ZMod 3) →* E18 where
  toFun b := ((b.toAdd, 0) : (ZMod 3 × ZMod 3) × ZMod 2)
  map_one' := rfl
  map_mul' _ _ := rfl

def tt : E18 := (((0, 0), 1) : (ZMod 3 × ZMod 3) × ZMod 2)

def maps : E18 →* Equiv.Perm (ZMod 3 × ZMod 3) where
  toFun g :=
    { toFun := fun x => sg g.2 x + g.1
      invFun := fun x => sg g.2 (x - g.1)
      left_inv := (show ∀ (g : E18) (x : ZMod 3 × ZMod 3),
        sg g.2 (sg g.2 x + g.1 - g.1) = x by decide) g
      right_inv := (show ∀ (g : E18) (x : ZMod 3 × ZMod 3),
        sg g.2 (sg g.2 (x - g.1)) + g.1 = x by decide) g }
  map_one' := Equiv.ext (show ∀ x : ZMod 3 × ZMod 3, sg (1 : E18).2 x + (1 : E18).1 = x by decide)
  map_mul' a b := Equiv.ext ((show ∀ (a b : E18) (x : ZMod 3 × ZMod 3),
    sg (a * b).2 x + (a * b).1 = sg a.2 (sg b.2 x + b.1) + a.1 by decide +kernel) a b)

lemma card18 : Nat.card E18 = 18 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma E18_center : center E18 = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [mem_center_iff] at hz
  have : ∀ z : E18, (∀ g : E18, g * z = z * g) → z = 1 := by decide +kernel
  exact mem_bot.mpr (this z hz)

lemma not_faithful (V : Type*) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E18 V)
    [ρ.IsIrreducible] : ¬ Function.Injective ρ := by
  intro hf
  have : Finite E18 := Finite.of_fintype _
  have := nontriv ρ
  have := fin_of_irred ρ
  obtain ⟨v, hv, χ, hχ⟩ := ((CommonEigenvector.common_eigenvector (F := ℂ) V).2 _
    (ρ.comp tr)).2 (fun g h => by
      show ρ (tr g) * ρ (tr h) = ρ (tr h) * ρ (tr g)
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm])
  have hχ' : ∀ a, ρ (tr a) v = (χ a : ℂ) • v := hχ
  have ni : ¬ Function.Injective χ := by
    intro hi
    have hi' : Function.Injective ((Units.coeHom ℂ).comp χ) :=
      fun a b h => hi (Units.ext h)
    have : IsCyclic (Multiplicative (ZMod 3 × ZMod 3)) := isCyclic_of_injective_ringHom _ hi'
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Multiplicative (ZMod 3 × ZMod 3))
    have h3 : ∀ x : Multiplicative (ZMod 3 × ZMod 3), x ^ 3 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (h3 g)
    rw [hg] at this
    have c : Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
      rw [Nat.card_eq_fintype_card]; rfl
    rw [c] at this
    omega
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp ni
  set a0 := a * b⁻¹ with ha0
  have a0ne : a0 ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  have l0 : χ a0 = 1 := by rw [ha0, map_mul, map_inv, hab, mul_inv_cancel]
  have conj : ∀ a, tr a * tt = tt * tr a⁻¹ := by decide +kernel
  have tt2 : tt * tt = 1 := by decide
  have gen : ∀ g : E18, (∃ a, g = tr a) ∨ ∃ a, g = tt * tr a := by
    unfold tr; decide +kernel
  set w := ρ tt v with hw
  have act : ∀ a, ρ (tr a) w = ((χ a⁻¹ : ℂˣ) : ℂ) • w := by
    intro a
    rw [hw, ← Module.End.mul_apply, ← map_mul, conj, map_mul, Module.End.mul_apply, hχ', map_smul]
  have back : ρ tt w = v := by
    rw [hw, ← Module.End.mul_apply, ← map_mul, tt2, map_one, Module.End.one_apply]
  set U := Submodule.span ℂ {v, w} with hU
  have vU : v ∈ U := Submodule.subset_span (Or.inl rfl)
  have wU : w ∈ U := Submodule.subset_span (Or.inr rfl)
  have trU : ∀ a, ∀ x ∈ U, ρ (tr a) x ∈ U := by
    intro a x hx
    have : U ≤ U.comap (ρ (tr a)) := by
      rw [hU, Submodule.span_le]
      rintro y (rfl | rfl)
      · show ρ (tr a) _ ∈ U
        rw [hχ']; exact U.smul_mem _ vU
      · show ρ (tr a) _ ∈ U
        rw [act]; exact U.smul_mem _ wU
    exact this hx
  have ttU : ∀ x ∈ U, ρ tt x ∈ U := by
    intro x hx
    have : U ≤ U.comap (ρ tt) := by
      rw [hU, Submodule.span_le]
      rintro y (rfl | rfl)
      · exact wU
      · show ρ tt w ∈ U
        rw [back]; exact vU
    exact this hx
  have inv : ∀ g, ∀ x ∈ U, ρ g x ∈ U := by
    intro g x hx
    rcases gen g with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact trU a x hx
    · rw [map_mul, Module.End.mul_apply]
      exact ttU _ (trU a x hx)
  have top : U = ⊤ := by
    rcases bot_or_top ρ U inv with e | e
    · rw [e, Submodule.mem_bot] at vU
      exact absurd vU hv
    · exact e
  have : ρ (tr a0) = 1 := by
    refine LinearMap.ext_on (s := {v, w}) (by rw [← hU, top]) ?_
    rintro x (rfl | rfl)
    · rw [hχ', l0]; simp
    · rw [act, map_inv, l0]; simp
  have : tr a0 = 1 := hf (by rw [this, map_one])
  have inj : ∀ a, tr a = 1 → a = 1 := by
    unfold tr; decide +kernel
  exact a0ne (inj _ this)

/-- x.grp.extensions.representations-and-maschke.16.solution -/
theorem maschke16 :
    (Nat.card E18 = 18 ∧ Function.Injective maps ∧
      (∀ g : E18, ∀ x, maps g x = (if g.2 = 0 then x else -x) + g.1) ∧
      center E18 = ⊥ ∧ IsCyclic (center E18) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E18 V),
        ρ.IsIrreducible → ¬ Function.Injective ρ) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G], IsCyclic (center G) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρ : Representation ℂ G V),
        ρ.IsIrreducible ∧ Function.Injective ρ := by
  have hc : IsCyclic (center E18) := by
    rw [E18_center]; infer_instance
  have nf : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E18 V),
      ρ.IsIrreducible → ¬ Function.Injective ρ := fun V _ _ ρ h => not_faithful V ρ
  refine ⟨⟨card18, ?_, fun g x => rfl, E18_center, hc, nf⟩, fun h => ?_⟩
  · have : ∀ a b : E18, (∀ x : ZMod 3 × ZMod 3, sg a.2 x + a.1 = sg b.2 x + b.1) → a = b := by
      decide +kernel
    exact fun a b e => this a b fun x => congrFun (congrArg DFunLike.coe e) x
  · have : Finite E18 := Finite.of_fintype _
    obtain ⟨V, _, _, ρ, hi, hf⟩ := h E18 hc
    exact nf V ρ hi hf

/-! ## 17 -/

/-- x.grp.extensions.representations-and-maschke.17.solution -/
theorem maschke17 (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (n : ℕ) (hn : 1 ≤ n)
    (hG : Nat.card G = p ^ n) :
    let ρ := Representation.ofMulAction (ZMod p) G G
    (∀ W : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G), (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W ≠ ⊥ → W ≠ ⊤ →
      ¬ ∃ U : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G), (∀ g, ∀ u ∈ U, ρ g u ∈ U) ∧ IsCompl W U) ∧
    ¬ ρ.IsIrreducible ∧
    ¬ ∃ U₁ U₂ : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G), (∀ g, ∀ u ∈ U₁, ρ g u ∈ U₁) ∧
      (∀ g, ∀ u ∈ U₂, ρ g u ∈ U₂) ∧ U₁ ≠ ⊥ ∧ U₂ ≠ ⊥ ∧ IsCompl U₁ U₂ := by
  intro ρ
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos hp.pos _).ne')
  have : Fintype G := Fintype.ofFinite G
  have hpg : IsPGroup p G := IsPGroup.of_card hG
  set s : MonoidAlgebra (ZMod p) G := .ofCoeff (Finsupp.equivFunOnFinite.symm (fun _ => 1)) with hs
  have sapp : ∀ g, s.coeff g = 1 := fun g => rfl
  have act : ∀ (g : G) (u : MonoidAlgebra (ZMod p) G) (x : G), (ρ g u).coeff x = u.coeff (g⁻¹ * x) := by
    intro g u x
    have h : (ρ g u).coeff = Finsupp.mapDomain (g • ·) u.coeff := rfl
    rw [h]
    exact Finsupp.mapDomain_equiv_apply (f := MulAction.toPerm g) u.coeff x
  have s0 : s ≠ 0 := by
    intro h
    have := congrArg (fun w : MonoidAlgebra (ZMod p) G => w.coeff 1) h
    simp [sapp] at this
  have sfix : ∀ g, ρ g s = s := by
    intro g
    refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
    rw [act, sapp, sapp]
  have fixed : ∀ u : MonoidAlgebra (ZMod p) G, (∀ g, ρ g u = u) → u = u.coeff 1 • s := by
    intro u hu
    refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
    have h := congrArg (fun w : MonoidAlgebra (ZMod p) G => w.coeff 1) (hu x⁻¹)
    simp only [act, inv_inv, mul_one] at h
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, sapp, smul_eq_mul, mul_one, h]
  have contains : ∀ U : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G), (∀ g, ∀ u ∈ U, ρ g u ∈ U) → U ≠ ⊥ →
      s ∈ U := by
    intro U hU hne
    let : MulAction G U :=
      { smul := fun g u => ⟨ρ g u, hU g u u.2⟩
        one_smul := fun u => Subtype.ext (by
          show ρ 1 (u : MonoidAlgebra (ZMod p) G) = u
          rw [map_one]; rfl)
        mul_smul := fun a b u => Subtype.ext (by
          show ρ (a * b) (u : MonoidAlgebra (ZMod p) G) = ρ a (ρ b u)
          rw [map_mul]; rfl) }
    have : Finite (MonoidAlgebra (ZMod p) G) :=
      Finite.of_equiv _ (Finsupp.equivFunOnFinite.symm.trans MonoidAlgebra.coeffEquiv.symm)
    have : Fintype U := Fintype.ofFinite _
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hne
    have hd : p ∣ Nat.card U := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
      exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := U)).ne'
    have h0 : (0 : U) ∈ MulAction.fixedPoints G U := fun g => Subtype.ext (by
      show ρ g 0 = 0
      rw [map_zero])
    obtain ⟨u, hu, hu0⟩ := hpg.exists_fixed_point_of_prime_dvd_card_of_fixed_point U hd h0
    have hfix : ∀ g, ρ g (u : MonoidAlgebra (ZMod p) G) = u := fun g => congrArg Subtype.val (hu g)
    have e := fixed _ hfix
    have a0 : (u : MonoidAlgebra (ZMod p) G).coeff 1 ≠ 0 := by
      intro h
      apply hu0
      refine (Subtype.ext ?_).symm
      show (u : MonoidAlgebra (ZMod p) G) = 0
      rw [e, h, zero_smul]
    have : (u : MonoidAlgebra (ZMod p) G) ∈ U := u.2
    rw [e] at this
    exact (U.smul_mem_iff a0).mp this
  have nocompl : ∀ W U : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G), (∀ g, ∀ w ∈ W, ρ g w ∈ W) →
      (∀ g, ∀ u ∈ U, ρ g u ∈ U) → W ≠ ⊥ → U ≠ ⊥ → ¬ IsCompl W U := by
    intro W U hW hU h0 h1 hc
    have : s ∈ W ⊓ U := ⟨contains W hW h0, contains U hU h1⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at this
    exact s0 this
  refine ⟨?_, ?_, ?_⟩
  · rintro W hW h0 h1 ⟨U, hU, hc⟩
    refine nocompl W U hW hU h0 (fun h => h1 ?_) hc
    have := hc.sup_eq_top
    rwa [h, sup_bot_eq] at this
  · intro hi
    have inv : ∀ g, ∀ w ∈ Submodule.span (ZMod p) {s}, ρ g w ∈ Submodule.span (ZMod p) {s} := by
      intro g w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_smul, sfix]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s)
    have h1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {s}) = 1 := finrank_span_singleton s0
    rcases bot_or_top ρ _ inv with e | e
    · rw [e, finrank_bot] at h1; omega
    · rw [e, finrank_top, (MonoidAlgebra.coeffLinearEquiv (ZMod p)).finrank_eq,
        Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, hG] at h1
      have : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
      omega
  · rintro ⟨U₁, U₂, h1, h2, n1, n2, hc⟩
    exact nocompl U₁ U₂ h1 h2 n1 n2 hc

/-! ## 18 -/

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

lemma dihedral_of {G : Type*} [Group G] (n : ℕ) [NeZero n] (c t : G) (hc : orderOf c = n)
    (ht : t * t = 1) (hr : t * c * t = c⁻¹) (hnot : t ∉ zpowers c)
    (hgen : ∀ g : G, g ∈ zpowers c ∨ t * g ∈ zpowers c) : Nonempty (G ≃* DihedralGroup n) := by
  have hcn : c ^ n = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have padd : ∀ i j : ZMod n, c ^ (i + j).val = c ^ i.val * c ^ j.val := by
    intro i j
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) n, pow_add, pow_mul, hcn, one_pow, mul_one]
  have pneg : ∀ i : ZMod n, c ^ (-i).val = (c ^ i.val)⁻¹ := by
    intro i
    apply eq_inv_of_mul_eq_one_left
    rw [← padd, neg_add_cancel, ZMod.val_zero, pow_zero]
  have tinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have swap : ∀ k : ℕ, c ^ k * t = t * (c ^ k)⁻¹ := by
    intro k
    have h1 : t * c ^ k * t = (c ^ k)⁻¹ := by
      have := conj_pow (i := k) (a := t) (b := c)
      rw [tinv] at this
      rw [← this, hr, inv_pow]
    rw [← h1]
    simp only [← mul_assoc, ht, one_mul]
  have psub : ∀ i j : ZMod n, c ^ (j - i).val = (c ^ i.val)⁻¹ * c ^ j.val := by
    intro i j
    rw [sub_eq_neg_add, padd, pneg]
  let f : DihedralGroup n → G
    | .r i => c ^ i.val
    | .sr i => t * c ^ i.val
  have fmul : ∀ x y, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · exact padd i j
    · show t * c ^ (j - i).val = c ^ i.val * (t * c ^ j.val)
      rw [psub, ← mul_assoc (c ^ i.val), swap, mul_assoc]
    · show t * c ^ (i + j).val = t * c ^ i.val * c ^ j.val
      rw [padd, mul_assoc]
    · show c ^ (j - i).val = t * c ^ i.val * (t * c ^ j.val)
      rw [psub, mul_assoc t, ← mul_assoc (c ^ i.val), swap]
      simp only [← mul_assoc, ht, one_mul]
  let F : DihedralGroup n →* G := MonoidHom.mk' f fmul
  have mem : ∀ g ∈ zpowers c, ∃ i : ZMod n, c ^ i.val = g := by
    intro g hg
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
    refine ⟨(k : ZMod n), ?_⟩
    rw [← zpow_natCast, ZMod.val_intCast, ← hc, zpow_mod_orderOf]
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) h
    · have h' : c ^ i.val = 1 := h
      have : n ∣ i.val := by
        have h2 := orderOf_dvd_of_pow_eq_one h'
        rwa [hc] at h2
      have : i.val = 0 := Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt i)
      rw [ZMod.val_eq_zero] at this
      rw [this]; rfl
    · have h' : t * c ^ i.val = 1 := h
      exfalso
      apply hnot
      have : t = (c ^ i.val)⁻¹ := eq_inv_of_mul_eq_one_left h'
      rw [this]
      exact inv_mem (pow_mem (mem_zpowers c) _)
  have surj : Function.Surjective F := by
    intro g
    rcases hgen g with h | h
    · obtain ⟨i, hi⟩ := mem g h
      exact ⟨.r i, hi⟩
    · obtain ⟨i, hi⟩ := mem _ h
      refine ⟨.sr i, ?_⟩
      show t * c ^ i.val = g
      rw [hi, ← mul_assoc, ht, one_mul]
  exact ⟨(MulEquiv.ofBijective F ⟨inj, surj⟩).symm⟩

lemma orth_iff (M : M2) : M ∈ Matrix.orthogonalGroup (Fin 2) ℝ ↔ M.transpose * M = 1 :=
  Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ

/-- a `2 × 2` orthogonal matrix is a rotation or a reflection according to its determinant -/
lemma orth_shape (M : M2) (h : M.transpose * M = 1) :
    (M.det = 1 ∧ M 1 1 = M 0 0 ∧ M 0 1 = -M 1 0) ∨
    (M.det = -1 ∧ M 1 1 = -M 0 0 ∧ M 0 1 = M 1 0) := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  have hd : M.det * M.det = 1 := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  rw [Matrix.det_fin_two] at hd ⊢
  rcases mul_self_eq_one_iff.mp hd with d | d
  · refine Or.inl ⟨d, ?_, ?_⟩
    · linear_combination (-M 1 1) * e00 + M 1 0 * e01 + M 0 0 * d
    · linear_combination (-M 0 1) * e00 + M 0 0 * e01 + (-M 1 0) * d
  · refine Or.inr ⟨d, ?_, ?_⟩
    · linear_combination (-M 1 1) * e00 + M 1 0 * e01 + M 0 0 * d
    · linear_combination (-M 0 1) * e00 + M 0 0 * e01 + (-M 1 0) * d

lemma classify (K : Subgroup (GL (Fin 2) ℝ)) [Finite K]
    (hK : ∀ k ∈ K, (k : M2).transpose * (k : M2) = 1) :
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (K ≃* Multiplicative (ZMod n))) ∨
    (∃ n : ℕ, 1 ≤ n ∧ Nonempty (K ≃* DihedralGroup n)) := by
  let d : K →* ℝˣ := Matrix.GeneralLinearGroup.det.comp K.subtype
  have dval : ∀ k : K, ((d k : ℝˣ) : ℝ) = ((k : GL (Fin 2) ℝ) : M2).det := fun k => rfl
  let K0 : Subgroup K := d.ker
  have mem0 : ∀ k : K, k ∈ K0 ↔ ((k : GL (Fin 2) ℝ) : M2).det = 1 := by
    intro k
    rw [MonoidHom.mem_ker, ← dval, Units.val_eq_one]
  have shape0 : ∀ k : K0, let M := (((k : K) : GL (Fin 2) ℝ) : M2)
      M 1 1 = M 0 0 ∧ M 0 1 = -M 1 0 := by
    intro k M
    have hdet : M.det = 1 := (mem0 k).mp k.2
    rcases orth_shape M (hK _ (k : K).2) with h | h
    · exact h.2
    · exact absurd (h.1.symm.trans hdet) (by norm_num)
  let z : K0 →* ℂ :=
    { toFun := fun k => ⟨(((k : K) : GL (Fin 2) ℝ) : M2) 0 0, (((k : K) : GL (Fin 2) ℝ) : M2) 1 0⟩
      map_one' := by
        apply Complex.ext <;> simp
      map_mul' := fun a b => by
        have ha := shape0 a
        apply Complex.ext
        · show ((((a : K) : GL (Fin 2) ℝ) : M2) * (((b : K) : GL (Fin 2) ℝ) : M2)) 0 0 = _
          rw [Matrix.mul_apply, Fin.sum_univ_two, ha.2, Complex.mul_re]
          ring
        · show ((((a : K) : GL (Fin 2) ℝ) : M2) * (((b : K) : GL (Fin 2) ℝ) : M2)) 1 0 = _
          rw [Matrix.mul_apply, Fin.sum_univ_two, ha.1, Complex.mul_im]
          ring }
  have zinj : Function.Injective z := by
    intro a b h
    have h0 : (((a : K) : GL (Fin 2) ℝ) : M2) 0 0 = (((b : K) : GL (Fin 2) ℝ) : M2) 0 0 :=
      congrArg Complex.re h
    have h1 : (((a : K) : GL (Fin 2) ℝ) : M2) 1 0 = (((b : K) : GL (Fin 2) ℝ) : M2) 1 0 :=
      congrArg Complex.im h
    have ha := shape0 a
    have hb := shape0 b
    refine Subtype.ext (Subtype.ext (Units.ext ?_))
    ext i j
    fin_cases i <;> fin_cases j
    · exact h0
    · show (((a : K) : GL (Fin 2) ℝ) : M2) 0 1 = (((b : K) : GL (Fin 2) ℝ) : M2) 0 1
      rw [ha.2, hb.2, h1]
    · exact h1
    · show (((a : K) : GL (Fin 2) ℝ) : M2) 1 1 = (((b : K) : GL (Fin 2) ℝ) : M2) 1 1
      rw [ha.1, hb.1, h0]
  have cyc : IsCyclic K0 := isCyclic_of_injective_ringHom z zinj
  by_cases hall : ∀ k : K, k ∈ K0
  · left
    have e : K0 ≃* K := (MulEquiv.subgroupCongr (eq_top_iff.mpr fun k _ => hall k)).trans
      Subgroup.topEquiv
    have : IsCyclic K := isCyclic_of_surjective e e.surjective
    exact ⟨Nat.card K, Nat.card_pos, ⟨(zmodCyclicMulEquiv this).symm⟩⟩
  · right
    push Not at hall
    obtain ⟨t, ht⟩ := hall
    have refl_of : ∀ k : K, k ∉ K0 → ((k : GL (Fin 2) ℝ) : M2).det = -1 ∧ k * k = 1 := by
      intro k hk
      rcases orth_shape _ (hK _ k.2) with h | h
      · exact absurd ((mem0 k).mpr h.1) hk
      refine ⟨h.1, Subtype.ext (Units.ext ?_)⟩
      have htr : ((k : GL (Fin 2) ℝ) : M2).transpose = ((k : GL (Fin 2) ℝ) : M2) := by
        ext i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact h.2.2.symm
        · exact h.2.2
        · rfl
      show ((k : GL (Fin 2) ℝ) : M2) * ((k : GL (Fin 2) ℝ) : M2) = 1
      have := hK _ k.2
      rwa [htr] at this
    have prod : ∀ k : K, k ∉ K0 → t * k ∈ K0 := by
      intro k hk
      rw [mem0]
      show (((t : GL (Fin 2) ℝ) : M2) * ((k : GL (Fin 2) ℝ) : M2)).det = 1
      rw [Matrix.det_mul, (refl_of t ht).1, (refl_of k hk).1]; norm_num
    obtain ⟨c, hc⟩ := cyc.exists_generator
    have zp : ∀ k : K, k ∈ K0 → k ∈ zpowers (c : K) := by
      intro k hk
      obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (hc ⟨k, hk⟩)
      exact mem_zpowers_iff.mpr ⟨m, by simpa using congrArg Subtype.val hm⟩
    have zsub : zpowers (c : K) ≤ K0 := zpowers_le.mpr c.2
    have tt1 := (refl_of t ht).2
    have rel : t * (c : K) * t = (c : K)⁻¹ := by
      have htc : t * (c : K) ∉ K0 := fun h => ht (by
        have := mul_mem h (inv_mem c.2)
        simpa using this)
      have := (refl_of _ htc).2
      apply eq_inv_of_mul_eq_one_left
      simpa only [mul_assoc] using this
    refine ⟨orderOf (c : K), orderOf_pos _, ?_⟩
    have : NeZero (orderOf (c : K)) := ⟨(orderOf_pos _).ne'⟩
    refine dihedral_of _ (c : K) t rfl tt1 rel (fun h => ht (zsub h)) (fun g => ?_)
    by_cases hg : g ∈ K0
    · exact Or.inl (zp g hg)
    · exact Or.inr (zp _ (prod g hg))

lemma invariant_form (G : Subgroup (GL (Fin 2) ℝ)) [Finite G] :
    ∃ S : M2, S.transpose = S ∧ (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) ∧
      ∀ g ∈ G, (g : M2).transpose * S * (g : M2) = S := by
  have : Fintype G := Fintype.ofFinite G
  refine ⟨∑ g : G, ((g : GL (Fin 2) ℝ) : M2).transpose * ((g : GL (Fin 2) ℝ) : M2), ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  · intro v hv
    have term : ∀ A : M2, v ⬝ᵥ (A.transpose * A).mulVec v = A.mulVec v ⬝ᵥ A.mulVec v := by
      intro A
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos (fun g _ => ?_) Finset.univ_nonempty
    rw [term]
    have nn : 0 ≤ ((g : GL (Fin 2) ℝ) : M2).mulVec v ⬝ᵥ ((g : GL (Fin 2) ℝ) : M2).mulVec v :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine lt_of_le_of_ne nn fun e => hv ?_
    have h0 := dotProduct_self_eq_zero.mp e.symm
    have := congrArg ((((g : GL (Fin 2) ℝ)⁻¹ : GL (Fin 2) ℝ) : M2).mulVec) h0
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  · intro h hh
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight (⟨h, hh⟩ : G)) _ _ fun g => ?_
    simp only [Equiv.coe_mulRight, Subgroup.coe_mul, Units.val_mul, Matrix.transpose_mul,
      Matrix.mul_assoc]

lemma conj_orth (G : Subgroup (GL (Fin 2) ℝ)) (S : M2) (hs : S.transpose = S)
    (hpos : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v)
    (hinv : ∀ g ∈ G, (g : M2).transpose * S * (g : M2) = S) :
    ∃ B : GL (Fin 2) ℝ, ∀ g ∈ G,
      ((B * g * B⁻¹ : GL (Fin 2) ℝ) : M2).transpose * ((B * g * B⁻¹ : GL (Fin 2) ℝ) : M2) = 1 := by
  set a := S 0 0 with ha
  set b := S 0 1 with hb
  set c := S 1 1 with hc
  have h10 : S 1 0 = b := by
    have := congrFun (congrFun hs 0) 1
    simpa [Matrix.transpose_apply] using this
  have apos : 0 < a := by
    have := hpos ![1, 0] (fun h => by simpa using congrFun h 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ← ha] using this
  have dpos : 0 < c - b ^ 2 / a := by
    have := hpos ![-b / a, 1] (fun h => by simpa using congrFun h 1)
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ← ha, ← hb, ← hc, h10] at this
    have e : -b / a * (a * (-b / a) + b) + (b * (-b / a) + c) = c - b ^ 2 / a := by
      field_simp
      ring
    linarith [e]
  set x := Real.sqrt a with hx
  set y := Real.sqrt (c - b ^ 2 / a) with hy
  have x0 : x ≠ 0 := (Real.sqrt_pos.mpr apos).ne'
  have y0 : y ≠ 0 := (Real.sqrt_pos.mpr dpos).ne'
  have x2 : x * x = a := Real.mul_self_sqrt apos.le
  have y2 : y * y = c - b ^ 2 / a := Real.mul_self_sqrt dpos.le
  set N : M2 := !![x, b / x; 0, y] with hN
  have NS : N.transpose * N = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN, Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hb, ← hc, h10]
    · exact x2
    · field_simp
    · field_simp
    · rw [y2, div_mul_div_comm, x2]; ring
  have Ndet : N.det ≠ 0 := by
    rw [hN, Matrix.det_fin_two_of]
    simp [x0, y0]
  set B : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero N Ndet with hB
  have Bval : (B : M2) = N := rfl
  refine ⟨B, fun g hg => ?_⟩
  set Bi : M2 := ((B⁻¹ : GL (Fin 2) ℝ) : M2) with hBi
  have r : N * Bi = 1 := by rw [← Bval]; exact B.mul_inv
  have l : Bi.transpose * N.transpose = 1 := by
    rw [← Matrix.transpose_mul, r, Matrix.transpose_one]
  rw [Units.val_mul, Units.val_mul, Bval, ← hBi]
  calc (N * (g : M2) * Bi).transpose * (N * (g : M2) * Bi)
      = Bi.transpose * ((g : M2).transpose * (N.transpose * N) * (g : M2)) * Bi := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Bi.transpose * (N.transpose * N) * Bi := by rw [NS, hinv g hg]
    _ = (Bi.transpose * N.transpose) * (N * Bi) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [l, r, Matrix.one_mul]

noncomputable def R (n : ℕ) : M2 := Algebra.leftMulMatrix Complex.basisOneI
  (Complex.exp (2 * Real.pi * Complex.I / n))

def Fm : M2 := !![1, 0; 0, -1]

lemma lmm (z : ℂ) : Algebra.leftMulMatrix Complex.basisOneI z = !![z.re, -z.im; z.im, z.re] :=
  Algebra.leftMulMatrix_complex z

lemma occur (n : ℕ) (hn : 1 ≤ n) :
    (∃ K : Subgroup (GL (Fin 2) ℝ), (∀ k ∈ K, (k : M2).transpose * (k : M2) = 1) ∧
      Nonempty (K ≃* Multiplicative (ZMod n))) ∧
    (∃ K : Subgroup (GL (Fin 2) ℝ), (∀ k ∈ K, (k : M2).transpose * (k : M2) = 1) ∧
      Nonempty (K ≃* DihedralGroup n)) := by
  have : NeZero n := ⟨by omega⟩
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have nz : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, prim.norm'_eq_one (by omega), one_pow]
  have nz' : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by rw [← Complex.normSq_apply]; exact nz
  have Rv : R n = !![ζ.re, -ζ.im; ζ.im, ζ.re] := by rw [R, ← hζ, lmm]
  have Ro : (R n).transpose * R n = 1 := by
    rw [Rv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination nz' | ring
  have Fo : Fm.transpose * Fm = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fm, Matrix.mul_apply, Fin.sum_univ_two]
  have Rdet : (R n).det = 1 := by
    rw [Rv, Matrix.det_fin_two_of]; linear_combination nz'
  have Fdet : Fm.det = -1 := by simp [Fm, Matrix.det_fin_two_of]
  set c : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (R n) (by rw [Rdet]; norm_num)
    with hc
  set t : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero Fm (by rw [Fdet]; norm_num)
    with ht
  have cv : (c : M2) = R n := rfl
  have tv : (t : M2) = Fm := rfl
  have ord : orderOf c = n := by
    rw [← orderOf_units, cv, R, ← hζ]
    show orderOf ((Algebra.leftMulMatrix Complex.basisOneI).toRingHom.toMonoidHom ζ) = n
    rw [orderOf_injective _ (Algebra.leftMulMatrix_injective Complex.basisOneI) ζ]
    exact prim.eq_orderOf.symm
  have closed : ∀ s : Set (GL (Fin 2) ℝ), (∀ x ∈ s, (x : M2).transpose * (x : M2) = 1) →
      ∀ k ∈ Subgroup.closure s, (k : M2).transpose * (k : M2) = 1 := by
    intro s hs k hk
    have mul : ∀ x y : GL (Fin 2) ℝ, (x : M2).transpose * (x : M2) = 1 →
        (y : M2).transpose * (y : M2) = 1 →
        ((x * y : GL (Fin 2) ℝ) : M2).transpose * ((x * y : GL (Fin 2) ℝ) : M2) = 1 := by
      intro x y hx hy
      rw [Units.val_mul, Matrix.transpose_mul]
      calc (y : M2).transpose * (x : M2).transpose * ((x : M2) * (y : M2))
          = (y : M2).transpose * ((x : M2).transpose * (x : M2)) * (y : M2) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hx, Matrix.mul_one, hy]
    induction hk using Subgroup.closure_induction with
    | mem x hx => exact hs x hx
    | one => simp
    | mul x y _ _ hx hy => exact mul x y hx hy
    | inv x _ hx =>
      have h1 : (x : M2).transpose = ((x⁻¹ : GL (Fin 2) ℝ) : M2) := by
        have := congrArg (fun m => m * ((x⁻¹ : GL (Fin 2) ℝ) : M2)) hx
        simpa [Matrix.mul_assoc] using this
      rw [← h1, Matrix.transpose_transpose, h1]
      exact x.mul_inv
  constructor
  · refine ⟨zpowers c, ?_, ?_⟩
    · rw [zpowers_eq_closure]
      refine closed _ fun x hx => ?_
      rw [Set.mem_singleton_iff.mp hx, cv]; exact Ro
    · have card : Nat.card (zpowers c) = n := by rw [Nat.card_zpowers, ord]
      exact ⟨(zmodMulEquivOfGenerator (G := zpowers c) (g := ⟨c, mem_zpowers c⟩)
        (fun x => by
          obtain ⟨m, hm⟩ := mem_zpowers_iff.mp x.2
          exact mem_zpowers_iff.mpr ⟨m, Subtype.ext (by simpa using hm)⟩) card).symm⟩
  · set K := Subgroup.closure ({c, t} : Set (GL (Fin 2) ℝ)) with hK
    have cK : c ∈ K := Subgroup.subset_closure (Or.inl rfl)
    have tK : t ∈ K := Subgroup.subset_closure (Or.inr rfl)
    refine ⟨K, closed _ (fun x hx => ?_), ?_⟩
    · rcases hx with rfl | hx
      · exact Ro
      · rw [Set.mem_singleton_iff.mp hx]; exact Fo
    have tt1 : t * t = 1 := by
      apply Units.ext
      show Fm * Fm = 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Fm, Matrix.mul_apply, Fin.sum_univ_two]
    have rel : t * c * t = c⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      apply Units.ext
      show Fm * R n * Fm * R n = 1
      rw [Rv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Fm, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination nz' | ring
    set c' : K := ⟨c, cK⟩ with hc'
    set t' : K := ⟨t, tK⟩ with ht'
    have ord' : orderOf c' = n := by rw [← Subgroup.orderOf_coe]; exact ord
    have tt' : t' * t' = 1 := Subtype.ext tt1
    have rel' : t' * c' * t' = c'⁻¹ := Subtype.ext rel
    have hnot : t' ∉ zpowers c' := by
      intro h
      obtain ⟨m, hm⟩ := mem_zpowers_iff.mp h
      have hm' : c ^ m = t := by simpa [hc', ht'] using congrArg Subtype.val hm
      have h1 : Matrix.GeneralLinearGroup.det c = 1 := Units.ext Rdet
      have h2 := congrArg Matrix.GeneralLinearGroup.det hm'
      rw [map_zpow, h1, one_zpow] at h2
      have h3 : (1 : ℝ) = Fm.det := congrArg Units.val h2
      rw [Fdet] at h3
      norm_num at h3
    refine dihedral_of n c' t' ord' tt' rel' hnot (fun g => ?_)
    have all : ∀ x ∈ K, ∀ (hx : x ∈ K), (⟨x, hx⟩ : K) ∈ zpowers c' ∨
        t' * ⟨x, hx⟩ ∈ zpowers c' := by
      intro x hx _
      have gen : ∀ y : K, y ∈ Subgroup.closure ({c', t'} : Set K) := by
        intro y
        have : Subgroup.closure (((↑) : K → GL (Fin 2) ℝ) ⁻¹' ({c, t} : Set (GL (Fin 2) ℝ))) = ⊤ :=
          Subgroup.closure_closure_coe_preimage
        have e : ((↑) : K → GL (Fin 2) ℝ) ⁻¹' ({c, t} : Set (GL (Fin 2) ℝ)) = {c', t'} := by
          ext z
          simp [hc', ht', Subtype.ext_iff]
        rw [← e, this]; trivial
      have tinv : t'⁻¹ = t' := inv_eq_of_mul_eq_one_right tt'
      have conj : ∀ m : ℤ, t' * c' ^ m * t' = (c' ^ m)⁻¹ := by
        intro m
        have := conj_zpow (i := m) (a := t') (b := c')
        rw [tinv] at this
        rw [← this, rel', inv_zpow]
      have P : ∀ y ∈ Subgroup.closure ({c', t'} : Set K), y ∈ zpowers c' ∨ t' * y ∈ zpowers c' := by
        intro y hy
        induction hy using Subgroup.closure_induction_right with
        | one => exact Or.inl (one_mem _)
        | mul_right y _ z hz ih =>
          rcases hz with rfl | hz
          · rcases ih with h | h
            · exact Or.inl (mul_mem h (mem_zpowers c'))
            · refine Or.inr ?_
              rw [← mul_assoc]; exact mul_mem h (mem_zpowers c')
          · rw [Set.mem_singleton_iff.mp hz]
            rcases ih with h | h
            · obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp h
              refine Or.inr ?_
              rw [← mul_assoc, conj]; exact inv_mem (zpow_mem (mem_zpowers c') _)
            · obtain ⟨m, hm⟩ := mem_zpowers_iff.mp h
              refine Or.inl ?_
              have : y * t' = (c' ^ m)⁻¹ := by
                rw [← conj, hm]; simp only [← mul_assoc, tt', one_mul]
              rw [this]; exact inv_mem (zpow_mem (mem_zpowers c') _)
        | mul_inv_cancel y _ z hz ih =>
          rcases hz with rfl | hz
          · rcases ih with h | h
            · exact Or.inl (mul_mem h (inv_mem (mem_zpowers c')))
            · refine Or.inr ?_
              rw [← mul_assoc]; exact mul_mem h (inv_mem (mem_zpowers c'))
          · rw [Set.mem_singleton_iff.mp hz, tinv]
            rcases ih with h | h
            · obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp h
              refine Or.inr ?_
              rw [← mul_assoc, conj]; exact inv_mem (zpow_mem (mem_zpowers c') _)
            · obtain ⟨m, hm⟩ := mem_zpowers_iff.mp h
              refine Or.inl ?_
              have : y * t' = (c' ^ m)⁻¹ := by
                rw [← conj, hm]; simp only [← mul_assoc, tt', one_mul]
              rw [this]; exact inv_mem (zpow_mem (mem_zpowers c') _)
      exact P _ (gen _)
    exact all g.1 g.2 g.2

def M18 : GL (Fin 2) ℝ :=
  ⟨!![0, -1; 1, -1], !![-1, 1; -1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def T18 : GL (Fin 2) ℝ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def S18 : M2 := !![2, -1; -1, 2]

lemma partA :
    let H := Subgroup.closure ({M18, T18} : Set (GL (Fin 2) ℝ))
    Nat.card H = 6 ∧ Nonempty (H ≃* DihedralGroup 3) ∧
    ¬ (∀ h ∈ H, (h : M2).transpose * (h : M2) = 1) ∧
    S18.transpose = S18 ∧ (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S18.mulVec v) ∧
    (∀ h ∈ H, (h : M2).transpose * S18 * (h : M2) = S18) := by
  intro H
  have MH : M18 ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have TH : T18 ∈ H := Subgroup.subset_closure (Or.inr rfl)
  have M3 : M18 ^ 3 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, pow_succ, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M18, Matrix.mul_apply, Fin.sum_univ_two]
  have M1 : M18 ≠ 1 := by
    intro h
    have h' : (M18 : M2) 0 0 = (1 : M2) 0 0 := by rw [h, Units.val_one]
    simp [M18] at h'
  have T2 : T18 * T18 = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T18, Matrix.mul_apply, Fin.sum_univ_two]
  have rel : T18 * M18 * T18 = M18⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    apply Units.ext
    show !![0, 1; 1, 0] * !![0, -1; 1, -1] * !![0, 1; 1, 0] * !![0, -1; 1, -1] = (1 : M2)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set c : H := ⟨M18, MH⟩ with hc
  set t : H := ⟨T18, TH⟩ with ht
  have ordc : orderOf c = 3 := by
    rw [← Subgroup.orderOf_coe]
    exact orderOf_eq_prime M3 M1
  have tt : t * t = 1 := Subtype.ext T2
  have rel' : t * c * t = c⁻¹ := Subtype.ext rel
  have hnot : t ∉ zpowers c := by
    intro h
    have h1 := orderOf_dvd_of_mem_zpowers h
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have t1 : t ≠ 1 := by
      intro h
      have h0 : T18 = 1 := congrArg Subtype.val h
      have h' : (T18 : M2) 0 0 = (1 : M2) 0 0 := by rw [h0, Units.val_one]
      simp [T18] at h'
    have : orderOf t = 2 := orderOf_eq_prime (by rw [pow_two]; exact tt) t1
    rw [this, ordc] at h1
    omega
  have gen : ∀ g : H, g ∈ zpowers c ∨ t * g ∈ zpowers c := by
    have tinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right tt
    have conj : ∀ m : ℤ, t * c ^ m * t = (c ^ m)⁻¹ := by
      intro m
      have := conj_zpow (i := m) (a := t) (b := c)
      rw [tinv] at this
      rw [← this, rel', inv_zpow]
    have top : Subgroup.closure ({c, t} : Set H) = ⊤ := by
      have : Subgroup.closure (((↑) : H → GL (Fin 2) ℝ) ⁻¹' ({M18, T18} : Set (GL (Fin 2) ℝ)))
          = ⊤ := Subgroup.closure_closure_coe_preimage
      have e : ((↑) : H → GL (Fin 2) ℝ) ⁻¹' ({M18, T18} : Set (GL (Fin 2) ℝ)) = {c, t} := by
        ext z
        simp [hc, ht, Subtype.ext_iff]
      rwa [e] at this
    let N : Subgroup H :=
      { carrier := {g | g ∈ zpowers c ∨ t * g ∈ zpowers c}
        one_mem' := Or.inl (one_mem _)
        mul_mem' := by
          have swap : ∀ x ∈ zpowers c, t * x = x⁻¹ * t := by
            intro x hx
            obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp hx
            rw [← conj]; simp only [mul_assoc, tt, mul_one]
          have refl : ∀ y : H, t * y ∈ zpowers c → y = t * (t * y) := fun y _ => by
            rw [← mul_assoc, tt, one_mul]
          rintro a b (ha | ha) (hb | hb)
          · exact Or.inl (mul_mem ha hb)
          · refine Or.inr ?_
            rw [← mul_assoc, swap a ha, mul_assoc]
            exact mul_mem (inv_mem ha) hb
          · refine Or.inr ?_
            rw [← mul_assoc]; exact mul_mem ha hb
          · refine Or.inl ?_
            have : a * b = (t * a)⁻¹ * (t * b) := by
              rw [mul_inv_rev, tinv, mul_assoc, ← mul_assoc t t, tt, one_mul]
              congr 1
              have h1 := swap _ ha
              rw [← mul_assoc, tt, one_mul, mul_inv_rev, tinv] at h1
              simpa only [mul_assoc, tt, mul_one] using h1
            rw [this]; exact mul_mem (inv_mem ha) hb
        inv_mem' := by
          rintro a (ha | ha)
          · exact Or.inl (inv_mem ha)
          · refine Or.inr ?_
            have : t * a⁻¹ = t * (t * a)⁻¹ * t := by
              rw [mul_inv_rev, tinv]; simp only [mul_assoc, tt, mul_one]
            rw [this]
            obtain ⟨m, hm⟩ := mem_zpowers_iff.mp ha
            rw [← hm, ← zpow_neg, conj]; exact inv_mem (zpow_mem (mem_zpowers c) _) }
    intro g
    have : Subgroup.closure ({c, t} : Set H) ≤ N := by
      rw [Subgroup.closure_le]
      rintro x (rfl | hx)
      · exact Or.inl (mem_zpowers c)
      · refine Or.inr ?_
        rw [Set.mem_singleton_iff.mp hx, tt]; exact one_mem _
    exact this (by rw [top]; trivial)
  have iso : Nonempty (H ≃* DihedralGroup 3) := dihedral_of 3 c t ordc tt rel' hnot gen
  have card : Nat.card H = 6 := by
    obtain ⟨e⟩ := iso
    rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  have inv : ∀ h ∈ H, (h : M2).transpose * S18 * (h : M2) = S18 := by
    intro h hh
    have mul : ∀ x y : GL (Fin 2) ℝ, (x : M2).transpose * S18 * (x : M2) = S18 →
        (y : M2).transpose * S18 * (y : M2) = S18 →
        ((x * y : GL (Fin 2) ℝ) : M2).transpose * S18 * ((x * y : GL (Fin 2) ℝ) : M2) = S18 := by
      intro x y hx hy
      rw [Units.val_mul, Matrix.transpose_mul]
      calc (y : M2).transpose * (x : M2).transpose * S18 * ((x : M2) * (y : M2))
          = (y : M2).transpose * ((x : M2).transpose * S18 * (x : M2)) * (y : M2) := by
            simp only [Matrix.mul_assoc]
        _ = S18 := by rw [hx, hy]
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · show (!![0, -1; 1, -1] : M2).transpose * S18 * !![0, -1; 1, -1] = S18
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [S18, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [Set.mem_singleton_iff.mp hx]
        show (!![0, 1; 1, 0] : M2).transpose * S18 * !![0, 1; 1, 0] = S18
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [S18, Matrix.mul_apply, Fin.sum_univ_two]
    | one => simp
    | mul x y _ _ hx hy => exact mul x y hx hy
    | inv x _ hx =>
      have := congrArg (fun m => ((x⁻¹ : GL (Fin 2) ℝ) : M2).transpose * m
        * ((x⁻¹ : GL (Fin 2) ℝ) : M2)) hx
      have r : (x : M2) * ((x⁻¹ : GL (Fin 2) ℝ) : M2) = 1 := x.mul_inv
      have l : ((x⁻¹ : GL (Fin 2) ℝ) : M2).transpose * (x : M2).transpose = 1 := by
        rw [← Matrix.transpose_mul, r, Matrix.transpose_one]
      rw [← this]
      calc ((x⁻¹ : GL (Fin 2) ℝ) : M2).transpose * ((x : M2).transpose * S18 * (x : M2))
              * ((x⁻¹ : GL (Fin 2) ℝ) : M2)
          = (((x⁻¹ : GL (Fin 2) ℝ) : M2).transpose * (x : M2).transpose) * S18
              * ((x : M2) * ((x⁻¹ : GL (Fin 2) ℝ) : M2)) := by simp only [Matrix.mul_assoc]
        _ = S18 := by rw [l, r, Matrix.one_mul, Matrix.mul_one]
  refine ⟨card, iso, ?_, ?_, ?_, inv⟩
  · intro h
    have := congrFun (congrFun (h _ MH) 1) 1
    norm_num [M18, Matrix.mul_apply, Fin.sum_univ_two] at this
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v hv
    have e : v ⬝ᵥ S18.mulVec v = v 0 ^ 2 + v 1 ^ 2 + (v 0 - v 1) ^ 2 := by
      simp [S18, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [e]
    have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hv (funext fun i => by fin_cases i; exacts [h.1, h.2])
    rcases this with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 0 - v 1)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]

/-- x.grp.extensions.representations-and-maschke.18.solution. An inner product on `ℝ²` is
`(u, v) ↦ u ⬝ᵥ S v` with `S` symmetric and `v ⬝ᵥ S v > 0` for `v ≠ 0`. -/
theorem maschke18 :
    -- (a)
    (∃ H : Subgroup (GL (Fin 2) ℝ), H = Subgroup.closure ({M18, T18} : Set (GL (Fin 2) ℝ)) ∧
      (M18 : M2) = !![0, -1; 1, -1] ∧ (T18 : M2) = !![0, 1; 1, 0] ∧
      Nat.card H = 6 ∧ Nonempty (H ≃* DihedralGroup 3) ∧
      ¬ (∀ h ∈ H, (h : M2) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) ∧
      ∃ S : M2, S = !![2, -1; -1, 2] ∧ S.transpose = S ∧
        (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) ∧
        ∀ h ∈ H, ∀ u v : Fin 2 → ℝ,
          (h : M2).mulVec u ⬝ᵥ S.mulVec ((h : M2).mulVec v) = u ⬝ᵥ S.mulVec v) ∧
    -- (b)
    (∀ G : Subgroup (GL (Fin 2) ℝ), Finite G → ∃ S : M2, S.transpose = S ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) ∧
      ∀ g ∈ G, ∀ u v : Fin 2 → ℝ,
        (g : M2).mulVec u ⬝ᵥ S.mulVec ((g : M2).mulVec v) = u ⬝ᵥ S.mulVec v) ∧
    -- (c)
    (∀ G : Subgroup (GL (Fin 2) ℝ), Finite G → ∀ S : M2, S.transpose = S →
      (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) →
      (∀ g ∈ G, ∀ u v : Fin 2 → ℝ,
        (g : M2).mulVec u ⬝ᵥ S.mulVec ((g : M2).mulVec v) = u ⬝ᵥ S.mulVec v) →
      ∃ B : GL (Fin 2) ℝ, ∀ g ∈ G,
        ((B * g * B⁻¹ : GL (Fin 2) ℝ) : M2) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) ∧
    -- (d)
    ((∀ G : Subgroup (GL (Fin 2) ℝ), Finite G →
        (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod n))) ∨
        (∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃* DihedralGroup n))) ∧
      ∀ n : ℕ, 1 ≤ n →
        (∃ K : Subgroup (GL (Fin 2) ℝ), (∀ k ∈ K, (k : M2) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) ∧
          Nonempty (K ≃* Multiplicative (ZMod n))) ∧
        (∃ K : Subgroup (GL (Fin 2) ℝ), (∀ k ∈ K, (k : M2) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) ∧
          Nonempty (K ≃* DihedralGroup n))) := by
  have form : ∀ (A S : M2) (u v : Fin 2 → ℝ),
      A.mulVec u ⬝ᵥ S.mulVec (A.mulVec v) = u ⬝ᵥ (A.transpose * S * A).mulVec v := by
    intro A S u v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u,
      Matrix.vecMul_transpose]
  have back : ∀ (A S : M2), (∀ u v : Fin 2 → ℝ,
      A.mulVec u ⬝ᵥ S.mulVec (A.mulVec v) = u ⬝ᵥ S.mulVec v) → A.transpose * S * A = S := by
    intro A S h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [form] at this
    simpa [Matrix.mulVec_single_one, single_dotProduct] using this
  have conj : ∀ G : Subgroup (GL (Fin 2) ℝ), Finite G → ∀ S : M2, S.transpose = S →
      (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) →
      (∀ g ∈ G, ∀ u v : Fin 2 → ℝ,
        (g : M2).mulVec u ⬝ᵥ S.mulVec ((g : M2).mulVec v) = u ⬝ᵥ S.mulVec v) →
      ∃ B : GL (Fin 2) ℝ, ∀ g ∈ G,
        ((B * g * B⁻¹ : GL (Fin 2) ℝ) : M2).transpose
          * ((B * g * B⁻¹ : GL (Fin 2) ℝ) : M2) = 1 :=
    fun G _ S hs hp hi => conj_orth G S hs hp fun g hg => back _ _ (hi g hg)
  have formInv : ∀ G : Subgroup (GL (Fin 2) ℝ), Finite G → ∃ S : M2, S.transpose = S ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ S.mulVec v) ∧
      ∀ g ∈ G, ∀ u v : Fin 2 → ℝ,
        (g : M2).mulVec u ⬝ᵥ S.mulVec ((g : M2).mulVec v) = u ⬝ᵥ S.mulVec v := by
    intro G _
    obtain ⟨S, hs, hp, hi⟩ := invariant_form G
    exact ⟨S, hs, hp, fun g hg u v => by rw [form, hi g hg]⟩
  refine ⟨?_, formInv, ?_, ?_, ?_⟩
  · obtain ⟨c, iso, no, hs, hp, hi⟩ := partA
    exact ⟨_, rfl, rfl, rfl, c, iso, fun h => no fun x hx => (orth_iff _).mp (h x hx), S18, rfl, hs, hp,
      fun h hh u v => by rw [form, hi h hh]⟩
  · intro G hG S hs hp hi
    obtain ⟨B, hB⟩ := conj G hG S hs hp hi
    exact ⟨B, fun g hg => (orth_iff _).mpr (hB g hg)⟩
  · intro G hG
    obtain ⟨S, hs, hp, hi⟩ := formInv G hG
    obtain ⟨B, hB⟩ := conj G hG S hs hp hi
    let K : Subgroup (GL (Fin 2) ℝ) := G.map (MulAut.conj B).toMonoidHom
    let e : G ≃* K := (MulAut.conj B).subgroupMap G
    have : Finite K := Finite.of_equiv G e.toEquiv
    have hK : ∀ k ∈ K, (k : M2).transpose * (k : M2) = 1 := by
      rintro k ⟨g, hg, rfl⟩
      exact hB g hg
    rcases classify K hK with ⟨n, hn, ⟨f⟩⟩ | ⟨n, hn, ⟨f⟩⟩
    · exact Or.inl ⟨n, hn, ⟨e.trans f⟩⟩
    · exact Or.inr ⟨n, hn, ⟨e.trans f⟩⟩
  · intro n hn
    obtain ⟨⟨K, hK, iK⟩, ⟨L, hL, iL⟩⟩ := occur n hn
    exact ⟨⟨K, fun k hk => (orth_iff _).mpr (hK k hk), iK⟩,
      ⟨L, fun k hk => (orth_iff _).mpr (hL k hk), iL⟩⟩

end Arche.Lessons.Sol.L5.B18
