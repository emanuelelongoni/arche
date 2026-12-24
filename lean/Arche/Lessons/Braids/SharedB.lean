import Arche.Lessons.Braids.Defs
import Mathlib.GroupTheory.FreeGroup.Center

/-!
# The action of the braid group on the free group (`grp.braids.automorphisms`)

The free group `F_n` is `FreeGroup (Fin n)`. As in `Defs`, all indices are shifted by one.
-/

namespace Arche.Lessons.Braids

variable {n : ℕ}

/-- The generator `x_{j+1}` of the free group, for every natural number `j < n`. -/
def X (n j : ℕ) : FreeGroup (Fin n) := if h : j < n then .of ⟨j, h⟩ else 1

lemma X_val (j : Fin n) : X n j = .of j := by simp [X]

/-- The homomorphism `s_i` of the free group. -/
def sHom (i : Fin (n - 1)) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun j =>
    if j.val = i.val then X n (i + 1)
    else if j.val = i.val + 1 then (X n (i + 1))⁻¹ * X n i * X n (i + 1) else .of j

/-- Its inverse. -/
def sInv (i : Fin (n - 1)) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun j =>
    if j.val = i.val + 1 then X n i
    else if j.val = i.val then X n i * X n (i + 1) * (X n i)⁻¹ else .of j

lemma sHom_X (i : Fin (n - 1)) (j : ℕ) :
    sHom i (X n j) = if j = i.val then X n (i + 1)
      else if j = i.val + 1 then (X n (i + 1))⁻¹ * X n i * X n (i + 1) else X n j := by
  by_cases h : j < n
  · simp [X, h, sHom]
  · have h1 : j ≠ i := by omega
    have h2 : j ≠ i + 1 := by omega
    simp [X, h, h1, h2]

lemma sInv_X (i : Fin (n - 1)) (j : ℕ) :
    sInv i (X n j) = if j = i.val + 1 then X n i
      else if j = i.val then X n i * X n (i + 1) * (X n i)⁻¹ else X n j := by
  by_cases h : j < n
  · simp [X, h, sInv]
  · have h1 : j ≠ i := by omega
    have h2 : j ≠ i + 1 := by omega
    simp [X, h, h1, h2]

lemma free_ext {G : Type*} [Group G] {f g : FreeGroup (Fin n) →* G}
    (h : ∀ j, j < n → f (X n j) = g (X n j)) : f = g :=
  FreeGroup.ext_hom _ _ fun j => by simpa [X_val] using h j.val j.2

lemma sInv_sHom (i : Fin (n - 1)) : (sInv i).comp (sHom i) = MonoidHom.id _ := by
  apply free_ext; intro j _
  rw [MonoidHom.comp_apply, sHom_X]
  split_ifs with h1 h2
  · subst h1; simp [sInv_X]
  · subst h2; simp [sInv_X, mul_assoc]
  · simp [sInv_X, h1, h2]

lemma sHom_sInv (i : Fin (n - 1)) : (sHom i).comp (sInv i) = MonoidHom.id _ := by
  apply free_ext; intro j _
  rw [MonoidHom.comp_apply, sInv_X]
  split_ifs with h1 h2
  · subst h1; simp [sHom_X]
  · subst h2; simp [sHom_X, mul_assoc]
  · simp [sHom_X, h1, h2]

/-- The automorphism `s_i`. -/
def sAut (i : Fin (n - 1)) : MulAut (FreeGroup (Fin n)) :=
  (sHom i).toMulEquiv (sInv i) (sInv_sHom i) (sHom_sInv i)

lemma sAut_X (i : Fin (n - 1)) (j : ℕ) :
    sAut i (X n j) = if j = i.val then X n (i + 1)
      else if j = i.val + 1 then (X n (i + 1))⁻¹ * X n i * X n (i + 1) else X n j := sHom_X i j

lemma aut_ext {f g : MulAut (FreeGroup (Fin n))} (h : ∀ j, j < n → f (X n j) = g (X n j)) :
    f = g := MulEquiv.toMonoidHom_injective (free_ext h)

lemma sAut_far (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    sAut i * sAut j = sAut j * sAut i := by
  apply aut_ext; intro k _
  have h1 : i.val ≠ j.val := by omega
  have h2 : i.val ≠ j.val + 1 := by omega
  have h3 : i.val + 1 ≠ j.val := by omega
  rw [MulAut.mul_apply, MulAut.mul_apply, sAut_X, sAut_X]
  by_cases a : k = i
  · subst a; simp [sAut_X, h1, h2, h3]
  by_cases b : k = i + 1
  · subst b; simp [sAut_X, h1, h2, h3]
  by_cases c : k = j
  · subst c; simp [sAut_X, h1.symm, h2.symm, h3.symm]
  by_cases d : k = j + 1
  · subst d; simp [sAut_X, h1.symm, h2.symm, h3.symm]
  simp [sAut_X, a, b, c, d]

lemma sAut_near (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    sAut i * sAut j * sAut i = sAut j * sAut i * sAut j := by
  apply aut_ext; intro k _
  simp only [MulAut.mul_apply]
  have z1 : i.val + 1 + 1 ≠ i.val := by omega
  have z2 : i.val ≠ i.val + 1 + 1 := by omega
  by_cases a : k = i
  · subst a; simp [sAut_X, ← h, z1, z2]
  by_cases b : k = i + 1
  · subst b; simp [sAut_X, ← h, z1, z2, mul_assoc]
  by_cases c : k = i + 2
  · subst c; simp [sAut_X, ← h, z1, z2, mul_assoc]
  have d : k ≠ i + 1 + 1 := c
  simp [sAut_X, ← h, a, b, d]

/-- The action of the braid group on the free group, with `σ_i ↦ s_i`. -/
def act (n : ℕ) : Braid n →* MulAut (FreeGroup (Fin n)) := lift sAut sAut_far sAut_near

@[simp] lemma act_σ (i : Fin (n - 1)) : act n (σ i) = sAut i := lift_σ ..

/-- `β(x_i)` is a conjugate of `x_{p(β)(i)}`. -/
theorem act_conj (b : Braid n) (i : Fin n) :
    IsConj (.of (p n b i)) (act n b (.of i)) := by
  induction b using braid_induction generalizing i with
  | one => exact .refl _
  | gen j =>
    rw [p_σ, act_σ, ← X_val, ← X_val, sAut_X, s, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, lo_val, hi_val]
    split_ifs with h1 h2
    · exact .refl _
    · exact isConj_iff.2 ⟨(X n (j + 1))⁻¹, by simp⟩
    · exact .refl _
  | inv j =>
    have e : (act n (σ j)⁻¹) (.of i) = sInv j (.of i) := by rw [map_inv, act_σ]; rfl
    rw [e, map_inv, p_σ, ← X_val, ← X_val, sInv_X, s, Equiv.swap_inv, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, lo_val, hi_val]
    split_ifs with h1 h2 h3
    all_goals first
      | omega
      | exact .refl _
      | exact isConj_iff.2 ⟨X n j, by simp⟩
  | mul a b ha hb =>
    rw [map_mul, map_mul, MulAut.mul_apply, Equiv.Perm.mul_apply]
    obtain ⟨c, hc⟩ := isConj_iff.1 (hb i)
    rw [← hc, map_mul, map_mul, map_inv]
    exact (ha _).trans (isConj_iff.2 ⟨_, rfl⟩)

/-- The product `x_1 x_2 ⋯ x_k`. -/
def prodX (n : ℕ) : ℕ → FreeGroup (Fin n)
  | 0 => 1
  | k + 1 => prodX n k * X n k

lemma prodX_eq (n : ℕ) : prodX n n = (List.ofFn fun j : Fin n => FreeGroup.of j).prod := by
  have : ∀ k (h : k ≤ n), prodX n k =
      (List.ofFn fun j : Fin k => FreeGroup.of (Fin.castLE h j)).prod := by
    intro k
    induction k with
    | zero => intro _; simp [prodX]
    | succ k ih =>
      intro h
      rw [prodX, ih (by omega), List.ofFn_succ', List.concat_eq_append, List.prod_append]
      have : k < n := h
      simp [X, this]; rfl
  exact this n le_rfl

/-- Every braid fixes the product `x_1 x_2 ⋯ x_n`. -/
theorem act_prod (b : Braid n) : act n b (List.ofFn fun j : Fin n => FreeGroup.of j).prod =
    (List.ofFn fun j : Fin n => FreeGroup.of j).prod := by
  rw [← prodX_eq]
  have gen : ∀ i : Fin (n - 1), sAut i (prodX n n) = prodX n n := by
    intro i
    have h1 : ∀ k, k ≤ i.val → sAut i (prodX n k) = prodX n k := by
      intro k
      induction k with
      | zero => intro _; simp [prodX]
      | succ k ih =>
        intro h
        rw [prodX, map_mul, ih (by omega), sAut_X, ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2 : ∀ d, sAut i (prodX n (i + 2 + d)) = prodX n (i + 2 + d) := by
      intro d
      induction d with
      | zero => simp [prodX, h1 i le_rfl, sAut_X, mul_assoc]
      | succ d ih =>
        rw [← add_assoc, prodX, map_mul, ih, sAut_X, ite_eq_right (by omega),
          ite_eq_right (by omega)]
    have := h2 (n - 2 - i)
    rwa [show i.val + 2 + (n - 2 - i) = n by omega] at this
  induction b using braid_induction with
  | one => simp
  | gen i => rw [act_σ, gen]
  | inv i => rw [map_inv, act_σ, MulAut.inv_apply, MulEquiv.symm_apply_eq, gen]
  | mul a b ha hb => rw [map_mul, MulAut.mul_apply, hb, ha]

end Arche.Lessons.Braids
