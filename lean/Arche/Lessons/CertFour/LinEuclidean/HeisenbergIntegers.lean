import Arche.Lessons.CertFour.LinEuclidean.HeisenbergPowers

namespace Arche.Lessons.CertFour.LinEuclidean.HeisenbergIntegers
open HeisenbergGroup
open scoped commutatorElement

def x : heis ℤ := el 1 0 0
def y : heis ℤ := el 0 1 0
def z : heis ℤ := el 0 0 1

/-- A map `f : ℤ → G` that turns sums into products is `n ↦ f(1)^n`. -/
lemma one_parameter {G : Type*} [Group G] (f : ℤ → G) (h : ∀ m n, f (m + n) = f m * f n) (n : ℤ) :
    f 1 ^ n = f n :=
  (MonoidHom.apply_mint _ (MonoidHom.mk' (fun m : Multiplicative ℤ => f m.toAdd)
    fun a b => h a.toAdd b.toAdd) (.ofAdd n)).symm

lemma x_zpow (a : ℤ) : x ^ a = el a 0 0 :=
  one_parameter (fun a => el a 0 0) (fun m n => by rw [el_mul, el_inj]; simp) a

lemma y_zpow (b : ℤ) : y ^ b = el 0 b 0 :=
  one_parameter (fun b => el 0 b 0) (fun m n => by rw [el_mul, el_inj]; simp) b

lemma z_zpow (c : ℤ) : z ^ c = el 0 0 c :=
  one_parameter (fun c => el 0 0 c) (fun m n => by rw [el_mul, el_inj]; simp) c

lemma word (a b c : ℤ) : x ^ a * y ^ b * z ^ c = el a b (c + a * b) := by
  rw [x_zpow, y_zpow, z_zpow, el_mul, el_mul, el_inj]; refine ⟨?_, ?_, ?_⟩ <;> ring

lemma z_eq : z = ⁅x, y⁆ := by rw [x, y, z, el_comm, el_inj]; simp

/-- The two generators of the free group. -/
abbrev gx : FreeGroup (Fin 2) := .of 0
abbrev gy : FreeGroup (Fin 2) := .of 1

/-- The two relators `[x, [x, y]]` and `[y, [x, y]]`; `x` and `y` are the generators `0` and `1`. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {⁅gx, ⁅gx, gy⁆⁆, ⁅gy, ⁅gx, gy⁆⁆}

abbrev G := PresentedGroup rels
def X : G := PresentedGroup.of 0
def Y : G := PresentedGroup.of 1
def Z : G := ⁅X, Y⁆

/-- von Dyck: the relators have value `e` in `H(ℤ)`. -/
def φ : G →* heis ℤ := PresentedGroup.toGroup (f := ![x, y]) (by
  have cz (g : heis ℤ) : ⁅g, z⁆ = 1 := by
    obtain ⟨a, b, c, rfl⟩ := exists_el g
    exact commutatorElement_eq_one_iff_mul_comm.2 (el_central 1 a b c).symm
  rintro r (rfl | rfl)
  · simp only [map_commutatorElement, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← z_eq, cz]
  · simp only [map_commutatorElement, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← z_eq, cz])

lemma φ_X : φ X = x := PresentedGroup.toGroup.of _
lemma φ_Y : φ Y = y := PresentedGroup.toGroup.of _
lemma φ_Z : φ Z = z := by rw [Z, map_commutatorElement, φ_X, φ_Y, z_eq]

/-- `Z` commutes with the generators, hence with everything. -/
lemma Z_central (g : G) : Commute Z g := by
  have rel {r} (h : r ∈ rels) : PresentedGroup.mk rels r = 1 := PresentedGroup.one_of_mem h
  have hX : Commute Z X := by
    have h : ⁅X, Z⁆ = 1 := by
      have := rel (r := ⁅gx, ⁅gx, gy⁆⁆) (by simp [rels])
      rwa [map_commutatorElement, map_commutatorElement] at this
    exact (commutatorElement_eq_one_iff_mul_comm.1 h).symm
  have hY : Commute Z Y := by
    have h : ⁅Y, Z⁆ = 1 := by
      have := rel (r := ⁅gy, ⁅gx, gy⁆⁆) (by simp [rels])
      rwa [map_commutatorElement, map_commutatorElement] at this
    exact (commutatorElement_eq_one_iff_mul_comm.1 h).symm
  have : g ∈ Subgroup.centralizer {Z} := by
    refine PresentedGroup.generated_by rels _ (fun i => ?_) g
    rw [Subgroup.mem_centralizer_singleton_iff]
    fin_cases i
    · exact hX.eq.symm
    · exact hY.eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 this).symm

/-- `x y^b x⁻¹ = z^b y^b`. -/
lemma conj_Y (b : ℤ) : X * Y ^ b * X⁻¹ = Z ^ b * Y ^ b := by
  have h : X * Y * X⁻¹ = Z * Y := by rw [Z, commutatorElement_def]; group
  rw [← conj_zpow, h, (Z_central Y).mul_zpow]

/-- The rules (‡): move `x^{±1}` to the left past `y^b`. -/
lemma past_X (b : ℤ) : Y ^ b * X = Z ^ (-b) * (X * Y ^ b) := by
  have h := conj_Y b
  rw [mul_inv_eq_iff_eq_mul] at h
  rw [h, zpow_neg]; simp only [mul_assoc, inv_mul_cancel_left]

lemma past_X_inv (b : ℤ) : Y ^ b * X⁻¹ = Z ^ b * (X⁻¹ * Y ^ b) := by
  have c : Z ^ b * X⁻¹ = X⁻¹ * Z ^ b := ((Z_central X⁻¹).zpow_left b).eq
  rw [← mul_assoc, c, mul_assoc, ← conj_Y b]; group

/-- Every element of the presented group is `x^a y^b z^c`, by induction on the length of a word. -/
lemma normal_form (g : G) : ∃ a b c : ℤ, g = X ^ a * Y ^ b * Z ^ c := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := rels))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  have zc (c : ℤ) (h : G) : Z ^ c * h = h * Z ^ c := ((Z_central h).zpow_left c).eq
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨0, 0, 0, by simp⟩
  | mul_right g _ s hs ih =>
    obtain ⟨a, b, c, rfl⟩ := ih
    obtain ⟨i, rfl⟩ := hs
    fin_cases i
    · refine ⟨a + 1, b, c - b, ?_⟩
      change X ^ a * Y ^ b * Z ^ c * X = _
      calc _ = X ^ a * (Y ^ b * X) * Z ^ c := by rw [mul_assoc, zc]; simp only [mul_assoc]
        _ = X ^ a * X * Y ^ b * (Z ^ (-b) * Z ^ c) := by rw [past_X, zc]; simp only [mul_assoc]
        _ = _ := by rw [← zpow_add_one, ← zpow_add]; congr 2; ring
    · refine ⟨a, b + 1, c, ?_⟩
      change X ^ a * Y ^ b * Z ^ c * Y = _
      rw [mul_assoc, zc, zpow_add_one]; simp only [mul_assoc]
  | mul_inv_cancel g _ s hs ih =>
    obtain ⟨a, b, c, rfl⟩ := ih
    obtain ⟨i, rfl⟩ := hs
    fin_cases i
    · refine ⟨a - 1, b, c + b, ?_⟩
      change X ^ a * Y ^ b * Z ^ c * X⁻¹ = _
      calc _ = X ^ a * (Y ^ b * X⁻¹) * Z ^ c := by rw [mul_assoc, zc]; simp only [mul_assoc]
        _ = X ^ a * X⁻¹ * Y ^ b * (Z ^ b * Z ^ c) := by rw [past_X_inv, zc]; simp only [mul_assoc]
        _ = _ := by rw [← zpow_sub_one, ← zpow_add, add_comm b]
    · refine ⟨a, b - 1, c, ?_⟩
      change X ^ a * Y ^ b * Z ^ c * Y⁻¹ = _
      rw [mul_assoc, zc, zpow_sub_one]; simp only [mul_assoc]

lemma φ_bijective : Function.Bijective φ := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨a, b, c, rfl⟩ := normal_form g
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, φ_X, φ_Y, φ_Z, word, el_one, el_inj] at hg
    obtain ⟨rfl, rfl, h⟩ := hg
    have : c = 0 := by simpa using h
    rw [this]; simp
  · intro h
    obtain ⟨a, b, c, rfl⟩ := exists_el h
    refine ⟨X ^ a * Y ^ b * Z ^ (c - a * b), ?_⟩
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, φ_X, φ_Y, φ_Z, word, sub_add_cancel]

/-- `γ₃` is trivial because `γ₂` is central. -/
lemma gamma_three : Subgroup.lowerCentralSeries (⊤ : Subgroup (heis ℤ)) 2 = ⊥ := by
  change ⁅⁅(⊤ : Subgroup (heis ℤ)), ⊤⁆, ⊤⁆ = ⊥
  rw [← commutator_def, commutator_eq, ← center_eq, Subgroup.commutator_eq_bot_iff_le_centralizer,
    Subgroup.coe_top, Subgroup.centralizer_univ]

lemma nilpotent : Group.IsNilpotent (heis ℤ) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨2, gamma_three⟩

lemma class_two : Group.nilpotencyClass (heis ℤ) = 2 := by
  have := nilpotent
  apply le_antisymm (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 gamma_three)
  by_contra h
  have h1 : Group.nilpotencyClass (heis ℤ) ≤ 1 := by omega
  have h2 := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 h1
  change ⁅(⊤ : Subgroup (heis ℤ)), ⊤⁆ = ⊥ at h2
  have hz : z ∈ commutator (heis ℤ) := by rw [commutator_eq]; exact ⟨1, rfl⟩
  rw [commutator_def, h2, Subgroup.mem_bot, z, el_one, el_inj] at hz
  exact one_ne_zero hz.2.2

lemma torsion_free (g : heis ℤ) (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
  obtain ⟨a, b, c, rfl⟩ := exists_el g
  rw [HeisenbergPowers.power, el_one, el_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ha : a = 0 := by simpa [hk.ne'] using h1
  have hb : b = 0 := by simpa [hk.ne'] using h2
  subst ha hb
  have hc : c = 0 := by simpa [hk.ne'] using h3
  rw [hc, el_one]

/-- Reduction of all entries modulo `m`. -/
def reduce (m : ℕ) : heis ℤ →* heis (ZMod m) :=
  ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod m))).comp (heis ℤ).subtype).codRestrict _ (by
    rintro ⟨g, a, b, c, h⟩
    refine ⟨a, b, c, ?_⟩
    ext i j
    change ((g.1 i j : ℤ) : ZMod m) = _
    rw [h]
    fin_cases i <;> fin_cases j <;> simp [tri])

lemma reduce_entry (m : ℕ) (g : heis ℤ) (i j : Fin 3) :
    (reduce m g : GL (Fin 3) (ZMod m)).1 i j = (((g : GL (Fin 3) ℤ).1 i j : ℤ) : ZMod m) := rfl

lemma reduce_el (m : ℕ) (a b c : ℤ) : reduce m (el a b c) = el (a : ZMod m) b c := by
  apply ext_el
  ext i j
  rw [reduce_entry, coe_el, coe_el]
  fin_cases i <;> fin_cases j <;> simp [tri]

/-- grp.linear.heisenberg-over-the-integers.proof-normal-form-in-the-presented-group -/
theorem heisenbergOverIntegers :
    z = ⁅x, y⁆ ∧
    -- 1
    ((∀ a b c : ℤ, x ^ a * y ^ b * z ^ c = el a b (c + a * b)) ∧
      ∀ g : heis ℤ, ∃! p : ℤ × ℤ × ℤ, g = x ^ p.1 * y ^ p.2.1 * z ^ p.2.2) ∧
    -- 2
    (∃ f : PresentedGroup ({⁅gx, ⁅gx, gy⁆⁆, ⁅gy, ⁅gx, gy⁆⁆} :
        Set (FreeGroup (Fin 2))) →* heis ℤ,
      f (.of 0) = x ∧ f (.of 1) = y ∧ Function.Bijective f) ∧
    -- 3
    (Group.IsNilpotent (heis ℤ) ∧ Group.nilpotencyClass (heis ℤ) = 2 ∧
      ∀ g : heis ℤ, IsOfFinOrder g → g = 1) ∧
    -- 4
    ∀ m : ℕ, 2 ≤ m → ∃ ρ : heis ℤ →* heis (ZMod m),
      (∀ g i j, (ρ g : GL (Fin 3) (ZMod m)).1 i j = (((g : GL (Fin 3) ℤ).1 i j : ℤ) : ZMod m)) ∧
      Function.Surjective ρ ∧
      ∀ a b c : ℤ, el a b c ∈ ρ.ker ↔ (m : ℤ) ∣ a ∧ (m : ℤ) ∣ b ∧ (m : ℤ) ∣ c := by
  refine ⟨z_eq, ⟨word, fun g => ?_⟩, ⟨φ, φ_X, φ_Y, φ_bijective⟩,
    ⟨nilpotent, class_two, torsion_free⟩, fun m _ => ⟨reduce m, reduce_entry m, fun h => ?_, ?_⟩⟩
  · obtain ⟨a, b, c, rfl⟩ := exists_el g
    refine ⟨(a, b, c - a * b), ?_, ?_⟩
    · change _ = x ^ a * y ^ b * z ^ (c - a * b)
      rw [word, sub_add_cancel]
    · rintro ⟨a', b', c'⟩ h
      change _ = x ^ a' * y ^ b' * z ^ c' at h
      rw [word, el_inj] at h
      obtain ⟨rfl, rfl, h⟩ := h
      rw [h]; simp
  · obtain ⟨a, b, c, rfl⟩ := exists_el h
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    exact ⟨el a b c, reduce_el m a b c⟩
  · intro a b c
    rw [MonoidHom.mem_ker, reduce_el, el_one, el_inj]
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]

end Arche.Lessons.CertFour.LinEuclidean.HeisenbergIntegers
