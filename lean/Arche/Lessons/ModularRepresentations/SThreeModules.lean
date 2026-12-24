import Arche.Lessons.ModularRepresentations.Decomposition

/-! The simple modules of the symmetric group on three letters, in characteristic 3 and in
characteristic 0. Auxiliary to SThree.lean. -/

namespace Arche.Lessons.ModularRepresentations.SThreeModules

open Module IsLocalRing MonoidAlgebra Shared ProjectiveHead ProjectiveMaps Projective
  BrauerCharactersLift BrauerCharactersBasic DecompositionTraces
noncomputable section
set_option linter.unusedSectionVars false

/-- The group `S₃`. -/
abbrev G := Equiv.Perm (Fin 3)

/-! ### Three integral representations -/

/-- The degrees `1, 1, 2`. -/
abbrev deg : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2

/-- The matrices of `g`: `1`, the sign, and the matrix of `g` on the vectors with the sum `0` in
the basis `e₀ - e₂, e₁ - e₂`. -/
def mat : ∀ i : Fin 3, G → Matrix (Fin (deg i)) (Fin (deg i)) ℤ
  | 0 => fun _ => 1
  | 1 => fun g => Matrix.of fun _ _ => (Equiv.Perm.sign g : ℤ)
  | 2 => fun g => Matrix.of fun a b =>
      (if g b.castSucc = a.castSucc then 1 else 0) - (if g 2 = a.castSucc then 1 else 0)

theorem mat_one (i : Fin 3) : mat i 1 = 1 := by
  fin_cases i <;> decide

set_option maxRecDepth 4000 in
theorem mat_mul (i : Fin 3) (g h : G) : mat i (g * h) = mat i g * mat i h := by
  fin_cases i
  · exact (one_mul _).symm
  · ext a b
    change (Equiv.Perm.sign (g * h) : ℤ) = ∑ _ : Fin 1, (Equiv.Perm.sign g : ℤ) * Equiv.Perm.sign h
    simp
  · revert g h; decide

/-- The values of the characters: `1`; the sign; `2, 0, -1`. -/
def val (i : Fin 3) (g : G) : ℤ := (mat i g).trace

section Modules
variable (k : Type*) [Field k]

/-- The representation over `k`. -/
def repr (i : Fin 3) : Representation k G (Fin (deg i) → k) where
  toFun g := Matrix.mulVecLin ((Int.castRingHom k).mapMatrix (mat i g))
  map_one' := by rw [mat_one, map_one, Matrix.mulVecLin_one]; rfl
  map_mul' g h := by rw [mat_mul, map_mul, Matrix.mulVecLin_mul]; rfl

/-- The three modules over `k[S₃]`: the trivial one, the sign, and the module of degree 2. -/
def Mod (i : Fin 3) := (repr k i).asModule

instance (i : Fin 3) : AddCommGroup (Mod k i) := inferInstanceAs (AddCommGroup (Fin (deg i) → k))
instance (i : Fin 3) : Module k (Mod k i) := inferInstanceAs (Module k (Fin (deg i) → k))
instance (i : Fin 3) : Module k[G] (Mod k i) := inferInstanceAs (Module k[G] (repr k i).asModule)
instance (i : Fin 3) : IsScalarTower k k[G] (Mod k i) :=
  inferInstanceAs (IsScalarTower k k[G] (repr k i).asModule)
instance (i : Fin 3) : FiniteDimensional k (Mod k i) :=
  inferInstanceAs (FiniteDimensional k (Fin (deg i) → k))

theorem act_mod (i : Fin 3) (g : G) : act k (Mod k i) g = repr k i g :=
  LinearMap.ext fun x => ((repr k i).single_smul (1 : k) g x).trans (one_smul _ _)

theorem finrank_mod (i : Fin 3) : finrank k (Mod k i) = deg i := finrank_fin_fun k

theorem chi_mod (i : Fin 3) (g : G) : chi k (Mod k i) g = val i g := by
  rw [chi, act_mod]
  refine (Matrix.trace_mulVecLin_eq _).trans ?_
  exact (AddMonoidHom.map_trace (Int.castRingHom k).toAddMonoidHom (mat i g)).symm

/-- The action on a module of degree 1. -/
theorem act_line (i : Fin 2) (g : G) (x : Mod k i.castSucc) :
    act k (Mod k i.castSucc) g x = (val i.castSucc g : k) • x := by
  rw [act_mod]
  change ((Int.castRingHom k).mapMatrix (mat i.castSucc g)).mulVec x = _
  fin_cases i
  · funext a
    change Fin 1 at a
    obtain rfl : a = 0 := Subsingleton.elim _ _
    change ∑ b : Fin 1, (((1 : Matrix (Fin 1) (Fin 1) ℤ) 0 b : ℤ) : k) * x b =
      ((1 : Matrix (Fin 1) (Fin 1) ℤ).trace : k) * x (0 : Fin 1)
    simp
  · funext a
    change Fin 1 at a
    obtain rfl : a = 0 := Subsingleton.elim _ _
    change ∑ b : Fin 1, ((Equiv.Perm.sign g : ℤ) : k) * x b =
      ((∑ _ : Fin 1, (Equiv.Perm.sign g : ℤ) : ℤ) : k) * x (0 : Fin 1)
    simp

/-- A module of dimension 1 is simple. -/
theorem simple_line (i : Fin 2) : IsSimpleModule k[G] (Mod k i.castSucc) := by
  have h1 : finrank k (Mod k i.castSucc) = 1 := by rw [finrank_mod]; fin_cases i <;> rfl
  have : IsSimpleModule k (Mod k i.castSucc) := isSimpleModule_iff_finrank_eq_one.mpr h1
  have : Nontrivial (Mod k i.castSucc) := IsSimpleModule.nontrivial k _
  refine { eq_bot_or_eq_top := fun N => ?_ }
  refine (eq_bot_or_eq_top (N.restrictScalars k)).imp (fun h => ?_) fun h => ?_
  · exact (Submodule.restrictScalars_eq_bot_iff k k[G] _).mp h
  · exact (Submodule.restrictScalars_eq_top_iff k k[G] _).mp h

/-- The coordinates of a vector in the module of degree 2. -/
def co : Mod k 2 ≃ₗ[k] (Fin 2 → k) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem co_act (g : G) (x : Mod k 2) (a : Fin 2) : co k (act k (Mod k 2) g x) a =
    ((mat 2 g a 0 : ℤ) : k) * co k x 0 + ((mat 2 g a 1 : ℤ) : k) * co k x 1 := by
  rw [act_mod]
  exact Fin.sum_univ_two fun b : Fin 2 => ((mat 2 g a b : ℤ) : k) * co k x b

/-- The module of degree 2 is simple in characteristic 0: from a vector `(a, b)` in a submodule the
transpositions give `(b, a)`, `(2a + b, 0)` and `(0, a + 2b)`. -/
theorem simple_two [CharZero k] : IsSimpleModule k[G] (Mod k 2) := by
  have : Nontrivial (Mod k 2) := inferInstanceAs (Nontrivial (Fin 2 → k))
  refine { eq_bot_or_eq_top := fun N => or_iff_not_imp_left.mpr fun hN => ?_ }
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff N).mp hN
  have st (g : G) {x : Mod k 2} (hx : x ∈ N) : act k (Mod k 2) g x ∈ N := N.smul_mem _ hx
  have sc (c : k) {x : Mod k 2} (hx : x ∈ N) : c • x ∈ N := (N.restrictScalars k).smul_mem c hx
  let e (a : Fin 2) : Mod k 2 := (co k).symm (Pi.single a 1)
  have he (a : Fin 2) : co k (e a) = Pi.single a 1 := (co k).apply_symm_apply _
  let σ₀ : G := Equiv.swap 0 1
  let σ₁ : G := Equiv.swap 0 2
  let σ₂ : G := Equiv.swap 1 2
  have s0 : mat 2 σ₀ = !![0, 1; 1, 0] := by decide
  have s1 : mat 2 σ₁ = !![-1, -1; 0, 1] := by decide
  have s2 : mat 2 σ₂ = !![1, 0; -1, -1] := by decide
  have sw0 : act k (Mod k 2) σ₀ (e 0) = e 1 := by
    refine (co k).injective (funext fun a => ?_)
    rw [co_act, s0, he, he]; fin_cases a <;> simp
  have sw1 : act k (Mod k 2) σ₀ (e 1) = e 0 := by
    refine (co k).injective (funext fun a => ?_)
    rw [co_act, s0, he, he]; fin_cases a <;> simp
  have d1 : v - act k (Mod k 2) σ₁ v = (2 * co k v 0 + co k v 1) • e 0 := by
    refine (co k).injective (funext fun a => ?_)
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, co_act, s1, he]
    fin_cases a <;> simp
    ring
  have d2 : v - act k (Mod k 2) σ₂ v = (co k v 0 + 2 * co k v 1) • e 1 := by
    refine (co k).injective (funext fun a => ?_)
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, co_act, s2, he]
    fin_cases a <;> simp
    ring
  have m1 := N.sub_mem hv (st σ₁ hv)
  have m2 := N.sub_mem hv (st σ₂ hv)
  rw [d1] at m1
  rw [d2] at m2
  have both : e 0 ∈ N ∧ e 1 ∈ N := by
    by_cases h1 : 2 * co k v 0 + co k v 1 = 0
    · by_cases h2 : co k v 0 + 2 * co k v 1 = 0
      · have h3 : (3 : k) ≠ 0 := by norm_num
        have a0 : co k v 0 = 0 := by
          refine (mul_eq_zero.mp (?_ : (3 : k) * co k v 0 = 0)).resolve_left h3
          linear_combination 2 * h1 - h2
        have a1 : co k v 1 = 0 := by linear_combination h1 - 2 * a0
        refine absurd ((co k).injective ?_) v0
        rw [map_zero]
        funext a; fin_cases a; exacts [a0, a1]
      · have : e 1 ∈ N := by
          have := sc (co k v 0 + 2 * co k v 1)⁻¹ m2
          rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
        exact ⟨sw1 ▸ st _ this, this⟩
    · have : e 0 ∈ N := by
        have := sc (2 * co k v 0 + co k v 1)⁻¹ m1
        rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at this
      exact ⟨this, sw0 ▸ st _ this⟩
  refine eq_top_iff.mpr fun x _ => ?_
  have : x = co k x 0 • e 0 + co k x 1 • e 1 := by
    refine (co k).injective (funext fun a => ?_)
    rw [map_add, map_smul, map_smul, he, he]
    fin_cases a <;> simp
  rw [this]
  exact N.add_mem (sc _ both.1) (sc _ both.2)

/-- Modules with different characters are not isomorphic. -/
theorem distinct_of_val {i j : Fin 3} (g : G) (h : (val i g : k) ≠ val j g) :
    ¬ Nonempty (Mod k i ≃ₗ[k[G]] Mod k j) := fun ⟨e⟩ =>
  h (by rw [← chi_mod, ← chi_mod, chi_congr k e])

end Modules

/-- A family of simple modules without repetition is complete if it is as long as a complete list. -/
theorem list_of_card {A : Type*} [Ring A] {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ι → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)] {T : κ → Type*} [∀ i, AddCommGroup (T i)]
    [∀ i, Module A (T i)] (hT : IsSimpleList A T) (simple : ∀ i, IsSimpleModule A (S i))
    (distinct : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j)
    (h : ∀ f : ι → κ, Function.Injective f → (∀ i, Nonempty (T (f i) ≃ₗ[A] S i)) →
      Function.Surjective f) : IsSimpleList A S := by
  choose f hf using fun i => have := simple i; hT.complete (S i)
  have inj : Function.Injective f := fun i j hij => by
    obtain ⟨a⟩ := hf i
    obtain ⟨b⟩ := hf j
    rw [← hij] at b
    exact distinct i j ⟨a.symm.trans b⟩
  refine ⟨simple, distinct, fun m hm => ?_⟩
  obtain ⟨k, ⟨e⟩⟩ := hT.cover m hm
  obtain ⟨i, rfl⟩ := h f inj hf k
  obtain ⟨a⟩ := hf i
  exact ⟨i, ⟨a.symm.trans e⟩⟩

end
end Arche.Lessons.ModularRepresentations.SThreeModules
