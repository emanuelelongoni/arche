import Mathlib

/-!
Certificates for worked solutions: the recognition of the Heisenberg group of order `p ^ 3`,
and the exercises on the symmetric group `S_3`.
-/

namespace Arche.Lessons.Sol.L8.B31

open Equiv Matrix

/-! ### The Heisenberg group -/

section Heisenberg

variable {p : ℕ}

/-- The matrix `U(a, b, c)`. -/
def Um (a b c : ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) := !![1, a, c; 0, 1, b; 0, 0, 1]

lemma Um_mul (a b c a' b' c' : ZMod p) :
    Um a b c * Um a' b' c' = Um (a + a') (b + b') (c + c' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Um, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma Um_one : Um (0 : ZMod p) 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Um]

/-- The group `H_p` of the matrices `U(a, b, c)`. -/
def Hp (p : ℕ) : Subgroup (Matrix (Fin 3) (Fin 3) (ZMod p))ˣ where
  carrier := {M | ∃ a b c, (M : Matrix (Fin 3) (Fin 3) (ZMod p)) = Um a b c}
  one_mem' := ⟨0, 0, 0, by simp [Um_one]⟩
  mul_mem' := by
    rintro M N ⟨a, b, c, h⟩ ⟨a', b', c', h'⟩
    exact ⟨_, _, _, by rw [Units.val_mul, h, h', Um_mul]⟩
  inv_mem' := by
    rintro M ⟨a, b, c, h⟩
    refine ⟨-a, -b, -c + a * b, ?_⟩
    apply Units.inv_eq_of_mul_eq_one_right
    rw [h, Um_mul, ← Um_one]
    congr 1 <;> ring

/-- `U(a, b, c)` as an element of `H_p`. -/
def Ue (a b c : ZMod p) : Hp p :=
  ⟨⟨Um a b c, Um (-a) (-b) (-c + a * b),
    by rw [Um_mul, ← Um_one]; congr 1 <;> ring,
    by rw [Um_mul, ← Um_one]; congr 1 <;> ring⟩, a, b, c, rfl⟩

lemma Ue_surj (M : Hp p) : ∃ a b c : ZMod p, M = Ue a b c := by
  obtain ⟨M, a, b, c, h⟩ := M
  exact ⟨a, b, c, Subtype.ext (Units.ext h)⟩

lemma Ue_inj {a b c a' b' c' : ZMod p} (h : Ue a b c = Ue a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h' : Um a b c = Um a' b' c' := congrArg (fun M : Hp p => (M.1.1)) h
  refine ⟨?_, ?_, ?_⟩
  · simpa [Um] using congrFun (congrFun h' 0) 1
  · simpa [Um] using congrFun (congrFun h' 1) 2
  · simpa [Um] using congrFun (congrFun h' 0) 2

lemma card_Hp [NeZero p] : Nat.card (Hp p) = p ^ 3 := by
  have e : ZMod p × ZMod p × ZMod p ≃ Hp p := Equiv.ofBijective (fun t => Ue t.1 t.2.1 t.2.2)
    ⟨fun s t h => by
      obtain ⟨h1, h2, h3⟩ := Ue_inj h
      exact Prod.ext h1 (Prod.ext h2 h3),
     fun M => by
      obtain ⟨a, b, c, h⟩ := Ue_surj M
      exact ⟨(a, b, c), h.symm⟩⟩
  rw [← Nat.card_congr e]
  simp
  ring

end Heisenberg

lemma pow_val_add {G : Type*} [Group G] {p : ℕ} [NeZero p] {g : G} (hg : g ^ p = 1)
    (a b : ZMod p) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  exact (pow_eq_pow_mod _ hg).symm

/-- x.grp.zoo.small-nonabelian-semidirect-products.16.solution -/
theorem heisenberg_recognition (p : ℕ) [hp : Fact p.Prime] (G : Type*) [Group G]
    (hcard : Nat.card G = p ^ 3) (hna : ¬ ∀ a b : G, a * b = b * a)
    (hexp : ∀ g : G, g ≠ 1 → orderOf g = p) :
    Nonempty (Hp p ≃* G) ∧ Nat.card (Subgroup.center G) = p ∧ p ≠ 2 := by
  have hp' : p.Prime := hp.out
  have : NeZero p := ⟨hp'.ne_zero⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp'.ne_zero)
  have hpow : ∀ g : G, g ^ p = 1 := by
    intro g
    by_cases h : g = 1
    · simp [h]
    · rw [← hexp g h]; exact pow_orderOf_eq_one g
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  have hnt : Nontrivial G := by
    refine Finite.one_lt_card_iff_nontrivial.mp ?_
    rw [hcard]; exact Nat.one_lt_pow (by norm_num) hp'.one_lt
  have hZnt := hpg.center_nontrivial
  obtain ⟨k, hk0, hk⟩ := (IsPGroup.nontrivial_iff_card (hpg.to_subgroup (Subgroup.center G))).mp hZnt
  have hmul : Nat.card (G ⧸ Subgroup.center G) * p ^ k = p ^ 3 := by
    rw [← hk, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, hcard]
  have hk3 : k ≤ 3 := by
    have : p ^ k ∣ p ^ 3 := Dvd.intro_left _ hmul
    exact (Nat.pow_dvd_pow_iff_le_right hp'.one_lt).mp this
  have hcyc : ¬ IsCyclic (G ⧸ Subgroup.center G) := by
    intro h
    let _ := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (Subgroup.center G))
      (by rw [QuotientGroup.ker_mk'])
    exact hna (fun a b => mul_comm a b)
  have hk1 : k = 1 := by
    have h3 : k ≠ 3 := by
      intro h
      rw [h] at hmul
      have h1 : Nat.card (G ⧸ Subgroup.center G) = 1 :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hp'.pos 3) (by rw [hmul, one_mul])
      have := (Nat.card_eq_one_iff_unique.mp h1).1
      exact hcyc inferInstance
    have h2 : k ≠ 2 := by
      intro h
      rw [h] at hmul
      have h1 : Nat.card (G ⧸ Subgroup.center G) = p :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hp'.pos 2) (by rw [hmul]; ring)
      exact hcyc (isCyclic_of_prime_card h1)
    omega
  have hZ : Nat.card (Subgroup.center G) = p := by rw [hk, hk1, pow_one]
  have hQ : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := by
    rw [hk1, pow_one] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp'.pos (by rw [hmul]; ring)
  have hQc := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ
  obtain ⟨x, y, hxy⟩ : ∃ x y : G, x * y ≠ y * x := by
    by_contra h
    push_neg at h
    exact hna h
  set z : G := x * y * x⁻¹ * y⁻¹ with hz
  have hzc : z ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff]
    have := hQc.is_comm.comm (x : G ⧸ Subgroup.center G) (y : G ⧸ Subgroup.center G)
    rw [hz]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [this]; group
  have hzcom : ∀ g : G, Commute z g := fun g => (Subgroup.mem_center_iff.mp hzc g).symm
  have hz1 : z ≠ 1 := by
    intro h
    apply hxy
    have := congrArg (fun t => t * y * x) h
    simpa [hz, mul_assoc] using this
  have hxy' : x * y = z * y * x := by rw [hz]; group
  have h1 : ∀ n : ℕ, x * y ^ n = z ^ n * y ^ n * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc x * y ^ (n + 1) = (x * y ^ n) * y := by rw [pow_succ, mul_assoc]
        _ = z ^ n * y ^ n * (x * y) := by rw [ih]; simp only [mul_assoc]
        _ = z ^ n * (y ^ n * z) * y * x := by rw [hxy']; simp only [mul_assoc]
        _ = z ^ n * (z * y ^ n) * y * x := by rw [(hzcom (y ^ n)).eq]
        _ = z ^ (n + 1) * y ^ (n + 1) * x := by
          rw [pow_succ z, pow_succ y]; simp only [mul_assoc]
  have h2 : ∀ m n : ℕ, x ^ m * y ^ n = z ^ (m * n) * y ^ n * x ^ m := by
    intro m n
    induction m with
    | zero => simp
    | succ m ih =>
      calc x ^ (m + 1) * y ^ n = x ^ m * (x * y ^ n) := by rw [pow_succ, mul_assoc]
        _ = (x ^ m * z ^ n) * y ^ n * x := by rw [h1]; simp only [mul_assoc]
        _ = z ^ n * (x ^ m * y ^ n) * x := by
          rw [← ((hzcom (x ^ m)).pow_left n).eq]; simp only [mul_assoc]
        _ = z ^ ((m + 1) * n) * y ^ n * x ^ (m + 1) := by
          rw [ih, add_mul, one_mul, add_comm (m * n), pow_add, pow_succ x]
          simp only [mul_assoc]
  let f : ZMod p → ZMod p → ZMod p → G := fun a b c => y ^ b.val * x ^ a.val * z ^ c.val
  have hf : ∀ a b c a' b' c', f a b c * f a' b' c' = f (a + a') (b + b') (c + c' + a * b') := by
    intro a b c a' b' c'
    have hzab : z ^ (a * b').val = z ^ (a.val * b'.val) := by
      rw [ZMod.val_mul]; exact (pow_eq_pow_mod _ (hpow z)).symm
    simp only [f]
    rw [pow_val_add (hpow y), pow_val_add (hpow x), pow_val_add (hpow z),
      pow_val_add (hpow z), hzab]
    calc y ^ b.val * x ^ a.val * z ^ c.val * (y ^ b'.val * x ^ a'.val * z ^ c'.val)
        = y ^ b.val * x ^ a.val * (z ^ c.val * (y ^ b'.val * x ^ a'.val)) * z ^ c'.val := by
          simp only [mul_assoc]
      _ = y ^ b.val * (x ^ a.val * y ^ b'.val) * x ^ a'.val * z ^ c.val * z ^ c'.val := by
          rw [((hzcom _).pow_left _).eq]; simp only [mul_assoc]
      _ = y ^ b.val * z ^ (a.val * b'.val) * y ^ b'.val * x ^ a.val * x ^ a'.val * z ^ c.val
            * z ^ c'.val := by rw [h2]; simp only [mul_assoc]
      _ = z ^ (a.val * b'.val) * (y ^ b.val * y ^ b'.val * (x ^ a.val * x ^ a'.val)
            * (z ^ c.val * z ^ c'.val)) := by
          rw [← ((hzcom (y ^ b.val)).pow_left _).eq]; simp only [mul_assoc]
      _ = _ := by
          rw [((hzcom _).pow_left _).eq]; simp only [mul_assoc]
  choose A B C hABC using (Ue_surj (p := p))
  have hfe : ∀ a b c, f (A (Ue a b c)) (B (Ue a b c)) (C (Ue a b c)) = f a b c := by
    intro a b c
    obtain ⟨e1, e2, e3⟩ := Ue_inj (hABC (Ue a b c)).symm
    rw [e1, e2, e3]
  let F : Hp p →* G := MonoidHom.mk' (fun M => f (A M) (B M) (C M)) (by
    intro M N
    obtain ⟨a, b, c, rfl⟩ := Ue_surj M
    obtain ⟨a', b', c', rfl⟩ := Ue_surj N
    have e : Ue a b c * Ue a' b' c' = Ue (a + a') (b + b') (c + c' + a * b') :=
      Subtype.ext (Units.ext (Um_mul _ _ _ _ _ _))
    rw [e, hfe, hfe, hfe, hf])
  have hzo : orderOf z = p := hexp z hz1
  have hzv : ∀ a : ZMod p, z ^ a.val = 1 → a = 0 := by
    intro a h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hzo] at hd
    exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt a))
  have hFinj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    intro M hM
    obtain ⟨a, b, c, rfl⟩ := Ue_surj M
    have hM' : y ^ b.val * x ^ a.val * z ^ c.val = 1 := by
      have : F (Ue a b c) = f a b c := hfe a b c
      rw [this] at hM
      exact hM
    have hb : b = 0 := by
      apply hzv
      have hyb : y ^ b.val = (x ^ a.val * z ^ c.val)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hM')
      have hc : Commute x (y ^ b.val) := by
        rw [hyb]
        exact ((Commute.self_pow x _).mul_right ((hzcom x).symm.pow_right _)).inv_right
      have := h1 b.val
      rw [hc.eq, mul_assoc] at this
      exact mul_right_cancel (b := y ^ b.val * x) (by rw [one_mul]; exact this.symm)
    have ha : a = 0 := by
      apply hzv
      rw [hb, ZMod.val_zero, pow_zero, one_mul] at hM'
      have hxa : x ^ a.val = (z ^ c.val)⁻¹ := eq_inv_of_mul_eq_one_left hM'
      have hc : Commute (x ^ a.val) y := by
        rw [hxa]; exact ((hzcom y).pow_left _).inv_left
      have := h2 a.val 1
      rw [pow_one, mul_one, hc.eq, mul_assoc] at this
      exact mul_right_cancel (b := y * x ^ a.val) (by rw [one_mul]; exact this.symm)
    have hc : c = 0 := by
      apply hzv
      simpa [ha, hb] using hM'
    subst ha hb hc
    exact Subtype.ext (Units.ext Um_one)
  have hFbij : Function.Bijective F :=
    (Nat.bijective_iff_injective_and_card F).mpr ⟨hFinj, by rw [card_Hp, hcard]⟩
  refine ⟨⟨MulEquiv.ofBijective F hFbij⟩, hZ, ?_⟩
  intro h2'
  apply hna
  intro a b
  have hinv : ∀ g : G, g⁻¹ = g := fun g =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_two, ← h2']; exact hpow g)
  calc a * b = (a * b)⁻¹ := (hinv _).symm
    _ = b * a := by rw [_root_.mul_inv_rev, hinv, hinv]

/-! ### `S_3` -/

/-- x.grp.zoo.symmetric-group-s3.01.solution -/
theorem s3_is_group_of_six :
    (∀ f g : Fin 3 → Fin 3, f.Bijective → g.Bijective → (f ∘ g).Bijective) ∧
    (∀ f g h : Fin 3 → Fin 3, (f ∘ g) ∘ h = f ∘ (g ∘ h)) ∧
    (Function.Bijective (id : Fin 3 → Fin 3) ∧ ∀ f : Fin 3 → Fin 3, id ∘ f = f ∧ f ∘ id = f) ∧
    (∀ f : Fin 3 → Fin 3, f.Bijective →
      ∃ g : Fin 3 → Fin 3, g.Bijective ∧ f ∘ g = id ∧ g ∘ f = id) ∧
    Nat.card {f : Fin 3 → Fin 3 // f.Bijective} = 6 ∧
    (∀ f : Fin 3 → Fin 3, f.Bijective ↔
      f = ![0, 1, 2] ∨ f = ![1, 0, 2] ∨ f = ![2, 1, 0] ∨ f = ![0, 2, 1] ∨
      f = ![1, 2, 0] ∨ f = ![2, 0, 1]) := by
  refine ⟨fun f g hf hg => hf.comp hg, fun _ _ _ => rfl, ⟨Function.bijective_id, fun _ => ⟨rfl, rfl⟩⟩,
    ?_, ?_, ?_⟩
  · intro f hf
    let e := Equiv.ofBijective f hf
    exact ⟨e.symm, e.symm.bijective, funext e.apply_symm_apply, funext e.symm_apply_apply⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · unfold Function.Bijective Function.Injective Function.Surjective; decide

abbrev S3 := Perm (Fin 3)

abbrev t12 : S3 := swap 0 1
abbrev t13 : S3 := swap 0 2
abbrev t23 : S3 := swap 1 2
abbrev c3 : S3 := swap 0 1 * swap 1 2
abbrev c3' : S3 := swap 0 2 * swap 1 2

lemma s3_cases : ∀ g : S3, g = 1 ∨ g = t12 ∨ g = t13 ∨ g = t23 ∨ g = c3 ∨ g = c3' := by
  decide

lemma orders :
    orderOf (1 : S3) = 1 ∧ orderOf t12 = 2 ∧ orderOf t13 = 2 ∧ orderOf t23 = 2 ∧
    orderOf c3 = 3 ∧ orderOf c3' = 3 := by
  have two : ∀ g : S3, g ≠ 1 → g ^ 2 = 1 → orderOf g = 2 := fun g h1 h2 =>
    orderOf_eq_prime h2 h1
  have three : ∀ g : S3, g ≠ 1 → g ^ 3 = 1 → orderOf g = 3 := fun g h1 h2 =>
    orderOf_eq_prime h2 h1
  exact ⟨orderOf_one, two _ (by decide) (by decide), two _ (by decide) (by decide),
    two _ (by decide) (by decide), three _ (by decide) (by decide),
    three _ (by decide) (by decide)⟩

/-- x.grp.zoo.symmetric-group-s3.02.solution -/
theorem s3_orders :
    (∀ g : S3, g = 1 ∨ g = t12 ∨ g = t13 ∨ g = t23 ∨ g = c3 ∨ g = c3') ∧
    (orderOf (1 : S3) = 1 ∧ orderOf t12 = 2 ∧ orderOf t13 = 2 ∧ orderOf t23 = 2 ∧
      orderOf c3 = 3 ∧ orderOf c3' = 3) ∧
    c3 ^ 2 = c3' ∧
    IsGreatest (Set.range (orderOf : S3 → ℕ)) 3 ∧
    (t12 ^ 3 = t12 ∧ t13 ^ 3 = t13 ∧ t23 ^ 3 = t23 ∧ t12 ≠ 1 ∧ t13 ≠ 1 ∧ t23 ≠ 1) ∧
    ¬ (∀ g : S3, g ^ 3 = 1) ∧
    IsLeast {n : ℕ | 0 < n ∧ ∀ g : S3, g ^ n = 1} 6 := by
  have ho := orders
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ho
  refine ⟨s3_cases, orders, by decide, ⟨⟨c3, h5⟩, ?_⟩, by decide, by decide, ⟨by norm_num, by decide⟩, ?_⟩
  · rintro _ ⟨g, rfl⟩
    rcases s3_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [h1, h2, h3, h4, h5, h6] <;> omega
  · rintro n ⟨hn, h⟩
    have a : 2 ∣ n := h2 ▸ orderOf_dvd_of_pow_eq_one (h t12)
    have b : 3 ∣ n := h5 ▸ orderOf_dvd_of_pow_eq_one (h c3)
    omega

/-! ### The symmetries of the triangle, as isometries of the plane `ℂ` -/

noncomputable section Triangle

open Complex

/-- The rotation by a third of a turn, as a unit complex number. -/
def ω : Circle := Circle.exp (2 * Real.pi / 3)

lemma ω3 : ω ^ 3 = 1 := by
  have : ω ^ 3 = Circle.exp (2 * Real.pi) := by
    rw [ω, pow_three, ← Circle.exp_add, ← Circle.exp_add]; congr 1; ring
  rw [this, Circle.exp_two_pi]

lemma ω_ne : ω ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
  have hpi := Real.pi_pos
  have : (3 * n - 1 : ℝ) * (2 * Real.pi) = 0 := by linear_combination (-3 : ℝ) * hn
  rcases mul_eq_zero.mp this with h' | h'
  · have : (3 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (3 * n : ℝ) = 1)
    omega
  · linarith

lemma ω2_ne : ω ^ 2 ≠ 1 := by
  intro h
  apply ω_ne
  have := ω3
  rw [pow_succ, h, one_mul] at this
  exact this

/-- Rotation by a third of a turn. -/
def ρ : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ω

/-- The reflection that fixes corner `ω ^ k`. -/
def σ (k : ℕ) : ℂ ≃ₗᵢ[ℝ] ℂ := conjLIE.trans (rotation (ω ^ (2 * k)))

lemma σ_apply (k : ℕ) (z : ℂ) : σ k z = (ω : ℂ) ^ (2 * k) * (starRingEnd ℂ) z := by
  show rotation (ω ^ (2 * k)) (conjLIE z) = _
  rw [rotation_apply, Circle.coe_pow, conjLIE_apply]

lemma ρ_apply (z : ℂ) : ρ z = (ω : ℂ) * z := by simp [ρ, rotation_apply]

lemma ρ2_apply (z : ℂ) : (ρ ^ 2) z = (ω : ℂ) ^ 2 * z := by
  rw [pow_two]
  show ρ (ρ z) = _
  rw [ρ_apply, ρ_apply]; ring

lemma w3 : (ω : ℂ) ^ 3 = 1 := by
  have := congrArg (fun t : Circle => (t : ℂ)) ω3
  simpa using this

lemma conj_w : (starRingEnd ℂ) (ω : ℂ) = (ω : ℂ) ^ 2 := by
  rw [← Circle.coe_inv_eq_conj]
  have : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact ω3)
  rw [this, Circle.coe_pow]

lemma wred (n : ℕ) : (ω : ℂ) ^ n = (ω : ℂ) ^ (n % 3) := pow_eq_pow_mod n w3

lemma σσ (j k : ℕ) (z : ℂ) : (σ j * σ k) z = (ω : ℂ) ^ (2 * j + k) * z := by
  show σ j (σ k z) = _
  rw [σ_apply, σ_apply, map_mul, map_pow, conj_w, Complex.conj_conj, ← mul_assoc, ← pow_mul,
    ← pow_add, wred, wred (2 * j + k)]
  congr 2
  omega

lemma σ01 : σ 0 * σ 1 = ρ := by
  apply LinearIsometryEquiv.ext
  intro z; rw [σσ, ρ_apply]; simp

lemma σ10 : σ 1 * σ 0 = ρ ^ 2 := by
  apply LinearIsometryEquiv.ext
  intro z; rw [σσ, ρ2_apply]

lemma σ_sq (k : ℕ) : σ k * σ k = 1 := by
  apply LinearIsometryEquiv.ext
  intro z
  rw [σσ, wred, show (2 * k + k) % 3 = 0 by omega, pow_zero, one_mul]
  rfl

lemma refl_ne_rot (a b : ℂ) (ha : a ≠ 0) (f g : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hf : ∀ z, f z = a * (starRingEnd ℂ) z) (hg : ∀ z, g z = b * z) : f ≠ g := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  have hI := DFunLike.congr_fun h Complex.I
  rw [hf, hg] at h1 hI
  simp at h1 hI
  subst h1
  have : a * Complex.I = 0 := by linear_combination (-1/2 : ℂ) * hI
  simp [ha] at this

lemma wpow_ne (k : ℕ) : (ω : ℂ) ^ k ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero ω)

lemma σ_ne_one (k : ℕ) : σ k ≠ 1 :=
  refl_ne_rot _ 1 (wpow_ne (2 * k)) _ _ (σ_apply k) (fun z => by simp)

lemma σ_ne_ρ (k : ℕ) : σ k ≠ ρ :=
  refl_ne_rot _ _ (wpow_ne (2 * k)) _ _ (σ_apply k) ρ_apply

lemma σ_ne_ρ2 (k : ℕ) : σ k ≠ ρ ^ 2 :=
  refl_ne_rot _ _ (wpow_ne (2 * k)) _ _ (σ_apply k) ρ2_apply

lemma wC : (ω : ℂ) ≠ 1 := fun h => ω_ne (Circle.ext (by simpa using h))

lemma wC2 : (ω : ℂ) ^ 2 ≠ 1 := fun h => ω2_ne (Circle.ext (by simpa using h))

lemma ρ_ne_one : ρ ≠ 1 := by
  intro h
  have := DFunLike.congr_fun h 1
  rw [ρ_apply] at this
  exact wC (by simpa using this)

lemma ρ2_ne_one : ρ ^ 2 ≠ 1 := by
  intro h
  have := DFunLike.congr_fun h 1
  rw [ρ2_apply] at this
  exact wC2 (by simpa using this)

lemma ρ2_ne_ρ : ρ ^ 2 ≠ ρ := by
  intro h
  rw [pow_two] at h
  exact ρ_ne_one (mul_left_cancel (a := ρ) (by rw [mul_one]; exact h))

lemma sub_two {G : Type*} [Group G] (s : G) (hs : s * s = 1) (h1 : s ≠ 1) :
    ∃ S : Subgroup G, (S : Set G) = {1, s} ∧ Nat.card S = 2 := by
  have hinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  let S : Subgroup G :=
    { carrier := {1, s}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hs]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [hinv] }
  refine ⟨S, rfl, ?_⟩
  show Nat.card ({1, s} : Set G) = 2
  rw [Nat.card_coe_set_eq]
  exact Set.ncard_pair h1.symm

/-- x.grp.zoo.symmetric-group-s3.03.solution -/
theorem reflection_subgroups :
    (∀ k < 3, σ k * σ k = 1 ∧ σ k ≠ 1 ∧
      ∃ S : Subgroup (ℂ ≃ₗᵢ[ℝ] ℂ), (S : Set (ℂ ≃ₗᵢ[ℝ] ℂ)) = {1, σ k} ∧ Nat.card S = 2) ∧
    (σ 0 1 = 1 ∧ σ 0 ω = (ω : ℂ) ^ 2 ∧ σ 0 ((ω : ℂ) ^ 2) = ω) ∧
    (σ 1 ω = ω ∧ σ 1 1 = (ω : ℂ) ^ 2 ∧ σ 1 ((ω : ℂ) ^ 2) = 1) ∧
    (σ 2 ((ω : ℂ) ^ 2) = (ω : ℂ) ^ 2 ∧ σ 2 1 = ω ∧ σ 2 ω = 1) := by
  refine ⟨fun k _ => ⟨σ_sq k, σ_ne_one k, sub_two _ (σ_sq k) (σ_ne_one k)⟩, ?_, ?_, ?_⟩ <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp only [σ_apply, map_pow, map_one, conj_w, ← pow_mul, mul_one, ← pow_succ, ← pow_add] <;>
    norm_num <;>
    rw [wred] <;> norm_num [w3]

/-- The reflection in the line at angle `α` to the real axis. -/
def mirror (α : ℝ) (z : ℂ) : ℂ := Circle.exp (2 * α) * (starRingEnd ℂ) z

/-- x.grp.zoo.symmetric-group-s3.04.solution -/
theorem product_of_reflection_subgroups :
    let S1 : Set (ℂ ≃ₗᵢ[ℝ] ℂ) := {1, σ 0}
    let S2 : Set (ℂ ≃ₗᵢ[ℝ] ℂ) := {1, σ 1}
    let P12 : Set (ℂ ≃ₗᵢ[ℝ] ℂ) := {g | ∃ x ∈ S1, ∃ y ∈ S2, g = x * y}
    let P21 : Set (ℂ ≃ₗᵢ[ℝ] ℂ) := {g | ∃ x ∈ S2, ∃ y ∈ S1, g = x * y}
    P12 = {1, σ 0, σ 1, ρ} ∧ P21 = {1, σ 0, σ 1, ρ ^ 2} ∧
    σ 0 * σ 1 = ρ ∧ σ 1 * σ 0 = ρ ^ 2 ∧
    Nat.card P12 = 4 ∧ ¬ (4 ∣ 6) ∧ ρ ∈ P12 ∧ ρ * ρ ∉ P12 ∧
    (¬ ∃ H : Subgroup (ℂ ≃ₗᵢ[ℝ] ℂ), (H : Set (ℂ ≃ₗᵢ[ℝ] ℂ)) = P12) ∧
    (∀ z, σ 0 z = mirror 0 z) ∧ (∀ z, σ 1 z = mirror (-(Real.pi / 3)) z) ∧
    (∀ α β z, mirror α (mirror β z) = Circle.exp (2 * (α - β)) * z) := by
  intro S1 S2 P12 P21
  have h12 : P12 = {1, σ 0, σ 1, ρ} := by
    ext g
    simp only [P12, S1, S2, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, one_mul, mul_one, σ01]
    tauto
  have h21 : P21 = {1, σ 0, σ 1, ρ ^ 2} := by
    ext g
    simp only [P21, S1, S2, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, one_mul, mul_one, σ10]
    tauto
  have h01 : σ 0 ≠ σ 1 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp only [σ_apply, map_one, mul_one] at this
    norm_num at this
    exact wC2 this.symm
  have hρ : ρ ∈ P12 := by rw [h12]; simp
  have hρ2 : ρ * ρ ∉ P12 := by
    rw [h12, ← pow_two]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ρ2_ne_one, (σ_ne_ρ2 0).symm, (σ_ne_ρ2 1).symm, ρ2_ne_ρ⟩
  refine ⟨h12, h21, σ01, σ10, ?_, by norm_num, hρ, hρ2, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_coe_set_eq, h12]
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair (σ_ne_ρ 1)]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h01, σ_ne_ρ 0⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨(σ_ne_one 0).symm, (σ_ne_one 1).symm, ρ_ne_one.symm⟩
  · rintro ⟨H, hH⟩
    have : ρ ∈ H := by rw [← SetLike.mem_coe, hH]; exact hρ
    exact hρ2 (hH ▸ H.mul_mem this this)
  · intro z; simp [σ_apply, mirror]
  · intro z
    have : (ω : ℂ) ^ 2 = (Circle.exp (2 * -(Real.pi / 3)) : ℂ) := by
      rw [← Circle.coe_pow]
      congr 1
      have h3 : ω ^ 2 = ω⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ω3)
      rw [h3, ω, ← Circle.exp_neg]; congr 1; ring
    rw [σ_apply, mirror, ← this]
  · intro α β z
    simp only [mirror, map_mul, Complex.conj_conj, ← Circle.coe_inv_eq_conj]
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_neg, ← Circle.exp_add]
    congr 3; ring

end Triangle

/-! ### The subgroup lattice in `GL₂(𝔽₂)` -/

abbrev G2 := GL (Fin 2) (ZMod 2)

def gm (a b c d : ZMod 2) (h : a * d - b * c = 1) : G2 :=
  ⟨!![a, b; c, d], !![d, -b; -c, a], by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    revert h; revert a b c d; decide, by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    revert h; revert a b c d; decide⟩

def P : G2 := gm 0 1 1 0 (by decide)
def Q : G2 := gm 1 1 0 1 (by decide)
def R : G2 := gm 1 0 1 1 (by decide)
def Um2 : G2 := gm 0 1 1 1 (by decide)
def V : G2 := gm 1 1 1 0 (by decide)

lemma g2_cases : ∀ g : G2, g = 1 ∨ g = P ∨ g = Q ∨ g = R ∨ g = Um2 ∨ g = V := by
  decide

def v1 : Fin 2 → ZMod 2 := ![1, 0]
def v2 : Fin 2 → ZMod 2 := ![0, 1]
def v3 : Fin 2 → ZMod 2 := ![1, 1]

def act (g : G2) (v : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 := (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v

/-- x.grp.zoo.symmetric-group-s3.05.solution -/
theorem gl2_lattice :
    (∀ H : Subgroup G2, (H : Set G2) = {1} ∨ (H : Set G2) = {1, P} ∨ (H : Set G2) = {1, Q} ∨
      (H : Set G2) = {1, R} ∨ (H : Set G2) = {1, Um2, V} ∨ H = ⊤) ∧
    (∃ A B C D : Subgroup G2, (A : Set G2) = {1, P} ∧ (B : Set G2) = {1, Q} ∧
      (C : Set G2) = {1, R} ∧ (D : Set G2) = {1, Um2, V} ∧
      (⊥ < A ∧ ⊥ < B ∧ ⊥ < C ∧ ⊥ < D) ∧ (A < ⊤ ∧ B < ⊤ ∧ C < ⊤ ∧ D < ⊤) ∧
      [A, B, C, D].Pairwise (fun X Y => ¬ X ≤ Y ∧ ¬ Y ≤ X) ∧
      (¬ A.Normal ∧ ¬ B.Normal ∧ ¬ C.Normal ∧ D.Normal) ∧
      (⊥ : Subgroup G2).Normal ∧ (⊤ : Subgroup G2).Normal) ∧
    (P * P = 1 ∧ Q * Q = 1 ∧ R * R = 1 ∧ Um2 ^ 2 = V ∧ Um2 ^ 2 ≠ 1 ∧ Um2 ^ 3 = 1) ∧
    (∀ v : Fin 2 → ZMod 2, v ≠ 0 ↔ v = v1 ∨ v = v2 ∨ v = v3) ∧
    (∀ v : Fin 2 → ZMod 2, v ≠ 0 →
      (act P v = v ↔ v = v3) ∧ (act Q v = v ↔ v = v1) ∧ (act R v = v ↔ v = v2)) ∧
    (act P v1 = v2 ∧ act P v2 = v1 ∧ act Q v2 = v3 ∧ act Q v3 = v2 ∧
      act R v1 = v3 ∧ act R v3 = v1) ∧
    (act Um2 v1 = v2 ∧ act Um2 v2 = v3 ∧ act Um2 v3 = v1 ∧
      act V v1 = v3 ∧ act V v3 = v2 ∧ act V v2 = v1) := by
  have sq : P * P = 1 ∧ Q * Q = 1 ∧ R * R = 1 := by decide
  have hU : Um2 ^ 2 = V := by decide
  have hV : V ^ 2 = Um2 := by decide
  have m : P * Q = Um2 ∧ Q * P = V ∧ P * R = V ∧ R * P = Um2 ∧ Q * R = Um2 ∧ R * Q = V ∧
      Um2 * P = R ∧ P * Um2 = Q ∧ Um2 * Q = P ∧ Q * Um2 = R ∧ Um2 * R = Q ∧ R * Um2 = P := by
    decide
  obtain ⟨m1, m2, m3, m4, m5, m6, n1, n2, n3, n4, n5, n6⟩ := m
  refine ⟨?_, ?_, ⟨sq.1, sq.2.1, sq.2.2, hU, by decide, by decide⟩, by unfold v1 v2 v3; decide,
    by unfold act v1 v2 v3; decide, by unfold act v1 v2 v3; decide, by unfold act v1 v2 v3; decide⟩
  · intro H
    have mul := fun a b (ha : a ∈ H) (hb : b ∈ H) => H.mul_mem ha hb
    have uv : Um2 ∈ H ↔ V ∈ H :=
      ⟨fun h => hU ▸ H.pow_mem h 2, fun h => hV ▸ H.pow_mem h 2⟩
    have all : P ∈ H → Q ∈ H → R ∈ H → Um2 ∈ H → H = ⊤ := by
      intro a b c d
      rw [eq_top_iff]
      intro g _
      rcases g2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [H.one_mem, a, b, c, d, uv.1 d]
    have two : (P ∈ H ∧ Q ∈ H) ∨ (P ∈ H ∧ R ∈ H) ∨ (Q ∈ H ∧ R ∈ H) ∨ (P ∈ H ∧ Um2 ∈ H) ∨
        (Q ∈ H ∧ Um2 ∈ H) ∨ (R ∈ H ∧ Um2 ∈ H) → H = ⊤ := by
      have fromP : P ∈ H → Um2 ∈ H → H = ⊤ := fun a d =>
        all a (n2 ▸ mul _ _ a d) (n1 ▸ mul _ _ d a) d
      have fromQ : Q ∈ H → Um2 ∈ H → H = ⊤ := fun a d =>
        fromP (n3 ▸ mul _ _ d a) d
      have fromR : R ∈ H → Um2 ∈ H → H = ⊤ := fun a d =>
        fromP (n6 ▸ mul _ _ a d) d
      rintro (⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩)
      · exact fromP a (m1 ▸ mul _ _ a b)
      · exact fromP a (m4 ▸ mul _ _ b a)
      · exact fromQ a (m5 ▸ mul _ _ a b)
      · exact fromP a b
      · exact fromQ a b
      · exact fromR a b
    have one : ∀ s : G2, s ∈ H → (∀ g ∈ H, g = 1 ∨ g = s) → (H : Set G2) = {1, s} := by
      intro s hs h
      ext g
      exact ⟨fun hg => h g hg, by rintro (rfl | rfl); exacts [H.one_mem, hs]⟩
    by_cases htop : H = ⊤
    · tauto
    by_cases a : P ∈ H
    · refine Or.inr (Or.inl (one P a fun g hg => ?_))
      rcases g2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (two (Or.inl ⟨a, hg⟩)) htop
      · exact absurd (two (Or.inr (Or.inl ⟨a, hg⟩))) htop
      · exact absurd (two (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hg⟩))))) htop
      · exact absurd (two (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, uv.2 hg⟩))))) htop
    by_cases b : Q ∈ H
    · refine Or.inr (Or.inr (Or.inl (one Q b fun g hg => ?_)))
      rcases g2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hg a
      · exact Or.inr rfl
      · exact absurd (two (Or.inr (Or.inr (Or.inl ⟨b, hg⟩)))) htop
      · exact absurd (two (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hg⟩)))))) htop
      · exact absurd (two (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, uv.2 hg⟩)))))) htop
    by_cases c : R ∈ H
    · refine Or.inr (Or.inr (Or.inr (Or.inl (one R c fun g hg => ?_))))
      rcases g2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hg a
      · exact absurd hg b
      · exact Or.inr rfl
      · exact absurd (two (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hg⟩)))))) htop
      · exact absurd (two (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, uv.2 hg⟩)))))) htop
    by_cases d : Um2 ∈ H
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      ext g
      constructor
      · intro hg
        rcases g2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, absurd hg a, absurd hg b, absurd hg c, Or.inr (Or.inl rfl),
          Or.inr (Or.inr rfl)]
      · rintro (rfl | rfl | rfl)
        exacts [H.one_mem, d, uv.1 d]
    · refine Or.inl ?_
      ext g
      constructor
      · intro hg
        rcases g2_cases g with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [rfl, absurd hg a, absurd hg b, absurd hg c, absurd hg d,
          absurd (uv.2 hg) d]
      · rintro rfl; exact H.one_mem
  · have mk : ∀ s : G2, s * s = 1 → ∃ A : Subgroup G2, (A : Set G2) = {1, s} := by
      intro s hs
      by_cases h : s = 1
      · exact ⟨⊥, by simp [h]⟩
      · obtain ⟨S, hS, -⟩ := sub_two s hs h
        exact ⟨S, hS⟩
    obtain ⟨A, hA⟩ := mk P sq.1
    obtain ⟨B, hB⟩ := mk Q sq.2.1
    obtain ⟨C, hC⟩ := mk R sq.2.2
    have mD : ∀ x ∈ ({1, Um2, V} : Finset G2), ∀ y ∈ ({1, Um2, V} : Finset G2),
        x * y ∈ ({1, Um2, V} : Finset G2) := by decide
    have iD : ∀ x ∈ ({1, Um2, V} : Finset G2), x⁻¹ ∈ ({1, Um2, V} : Finset G2) := by decide
    let D : Subgroup G2 :=
      { carrier := {1, Um2, V}
        one_mem' := Or.inl rfl
        mul_mem' := fun {x y} hx hy => by
          have := mD x (by simpa using hx) y (by simpa using hy)
          simpa using this
        inv_mem' := fun {x} hx => by
          have := iD x (by simpa using hx)
          simpa using this }
    have hD : (D : Set G2) = {1, Um2, V} := rfl
    have mA : ∀ g, g ∈ A ↔ g = 1 ∨ g = P := fun g => by rw [← SetLike.mem_coe, hA]; simp
    have mB : ∀ g, g ∈ B ↔ g = 1 ∨ g = Q := fun g => by rw [← SetLike.mem_coe, hB]; simp
    have mC : ∀ g, g ∈ C ↔ g = 1 ∨ g = R := fun g => by rw [← SetLike.mem_coe, hC]; simp
    have mDm : ∀ g, g ∈ D ↔ g = 1 ∨ g = Um2 ∨ g = V := fun g => by rw [← SetLike.mem_coe, hD]; simp
    have bot : ∀ (X : Subgroup G2) (s : G2), s ∈ X → s ≠ 1 → ⊥ < X := fun X s hs h =>
      bot_lt_iff_ne_bot.mpr fun e => h (by rw [e] at hs; simpa using hs)
    have top : ∀ (X : Subgroup G2) (s : G2), s ∉ X → X < ⊤ := fun X s h =>
      lt_top_iff_ne_top.mpr fun e => h (by rw [e]; trivial)
    have inc : ∀ (X Y : Subgroup G2) (s : G2), s ∈ X → s ∉ Y → ¬ X ≤ Y :=
      fun _ _ _ h1 h2 h => h2 (h h1)
    have d : P ≠ 1 ∧ Q ≠ 1 ∧ R ≠ 1 ∧ Um2 ≠ 1 ∧ P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧ P ≠ Um2 ∧ P ≠ V ∧
        Q ≠ Um2 ∧ Q ≠ V ∧ R ≠ Um2 ∧ R ≠ V := by decide
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13⟩ := d
    have pA : P ∈ A := (mA _).2 (Or.inr rfl)
    have qB : Q ∈ B := (mB _).2 (Or.inr rfl)
    have rC : R ∈ C := (mC _).2 (Or.inr rfl)
    have uD : Um2 ∈ D := (mDm _).2 (Or.inr (Or.inl rfl))
    have pB : P ∉ B := by rw [mB]; simp [d1, d5]
    have pC : P ∉ C := by rw [mC]; simp [d1, d6]
    have pD : P ∉ D := by rw [mDm]; simp [d1, d8, d9]
    have qA : Q ∉ A := by rw [mA]; simp [d2, d5.symm]
    have qC : Q ∉ C := by rw [mC]; simp [d2, d7]
    have qD : Q ∉ D := by rw [mDm]; simp [d2, d10, d11]
    have rA : R ∉ A := by rw [mA]; simp [d3, d6.symm]
    have rB : R ∉ B := by rw [mB]; simp [d3, d7.symm]
    have rD : R ∉ D := by rw [mDm]; simp [d3, d12, d13]
    have uA : Um2 ∉ A := by rw [mA]; simp [d4, d8.symm]
    have uB : Um2 ∉ B := by rw [mB]; simp [d4, d10.symm]
    have uC : Um2 ∉ C := by rw [mC]; simp [d4, d12.symm]
    have nn : ∀ (X : Subgroup G2) (s g : G2), s ∈ X → g * s * g⁻¹ ∉ X → ¬ X.Normal :=
      fun X s g hs h n => h (n.conj_mem s hs g)
    have c1 : Um2 * P * Um2⁻¹ = Q := by decide
    have c2 : Um2 * Q * Um2⁻¹ = R := by decide
    have c4 : Um2 * R * Um2⁻¹ = P := by decide
    have nD : D.Normal := by
      have key : ∀ g : G2, ∀ x ∈ ({1, Um2, V} : Finset G2), g * x * g⁻¹ ∈ ({1, Um2, V} : Finset G2) := by
        decide
      exact ⟨fun x hx g => by
        have := key g x (by simpa [mDm] using hx)
        simpa [mDm] using this⟩
    refine ⟨A, B, C, D, hA, hB, hC, hD,
      ⟨bot A P pA d1, bot B Q qB d2, bot C R rC d3, bot D Um2 uD d4⟩,
      ⟨top A Q qA, top B P pB, top C P pC, top D P pD⟩, ?_,
      ⟨nn A P Um2 pA (c1 ▸ qA), nn B Q Um2 qB (c2 ▸ rB), nn C R Um2 rC (c4 ▸ pC), nD⟩,
      inferInstance, inferInstance⟩
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
      ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl
      exacts [⟨inc _ _ P pA pB, inc _ _ Q qB qA⟩, ⟨inc _ _ P pA pC, inc _ _ R rC rA⟩,
        ⟨inc _ _ P pA pD, inc _ _ Um2 uD uA⟩]
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      exacts [⟨inc _ _ Q qB qC, inc _ _ R rC rB⟩, ⟨inc _ _ Q qB qD, inc _ _ Um2 uD uB⟩]
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      subst hX
      exact ⟨inc _ _ R rC rD, inc _ _ Um2 uD uC⟩

/-! ### True or false about `S_3` -/

lemma s3_normal (N : Subgroup S3) (hN : N.Normal) : N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
  have k : ∀ s : S3, s = t12 ∨ s = t13 ∨ s = t23 → s ∈ N → N = ⊤ := by
    intro s hs h
    rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
    intro t ht
    obtain ⟨a, b, hab, rfl⟩ := ht
    have conj : ∀ (a b : Fin 3), a ≠ b → ∀ s : S3, (s = t12 ∨ s = t13 ∨ s = t23) →
        ∃ g : S3, g * s * g⁻¹ = swap a b := by decide
    obtain ⟨g, hg⟩ := conj a b hab s hs
    rw [← hg]
    exact hN.conj_mem s h g
  by_cases h1 : t12 ∈ N
  · exact Or.inr (Or.inr (k _ (Or.inl rfl) h1))
  by_cases h2 : t13 ∈ N
  · exact Or.inr (Or.inr (k _ (Or.inr (Or.inl rfl)) h2))
  by_cases h3 : t23 ∈ N
  · exact Or.inr (Or.inr (k _ (Or.inr (Or.inr rfl)) h3))
  have alt : ∀ g : S3, g ∈ alternatingGroup (Fin 3) ↔ g = 1 ∨ g = c3 ∨ g = c3' := by
    intro g; rw [Perm.mem_alternatingGroup]; revert g; decide
  by_cases h4 : c3 ∈ N
  · refine Or.inr (Or.inl ?_)
    have e : c3 ^ 2 = c3' := by decide
    ext g
    rw [alt]
    constructor
    · intro hg
      rcases s3_cases g with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, absurd hg h1, absurd hg h2, absurd hg h3, Or.inr (Or.inl rfl),
        Or.inr (Or.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [N.one_mem, h4, e ▸ N.pow_mem h4 2]
  · refine Or.inl ?_
    rw [eq_bot_iff]
    intro g hg
    have e : c3' ^ 2 = c3 := by decide
    rcases s3_cases g with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Subgroup.one_mem _, absurd hg h1, absurd hg h2, absurd hg h3, absurd hg h4,
      absurd (e ▸ N.pow_mem hg 2) h4]

/-- x.grp.zoo.symmetric-group-s3.06.solution -/
theorem s3_true_or_false :
    -- (a) false
    ((¬ ∃ H : Subgroup S3, (H : Set S3) = {g | g ^ 2 = 1}) ∧
      {g : S3 | g ^ 2 = 1} = {1, t12, t13, t23} ∧ Nat.card {g : S3 | g ^ 2 = 1} = 4 ∧
      Nat.card S3 = 6 ∧ t12 * t13 = c3' ∧ c3' ^ 2 ≠ 1) ∧
    -- (b) false
    ((∀ (N : Subgroup S3) [N.Normal], ¬ Nonempty (S3 ⧸ N ≃* Multiplicative (ZMod 3))) ∧
      (∀ N : Subgroup S3, N.Normal → N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤) ∧
      (⊥ : Subgroup S3).index = 6 ∧ (alternatingGroup (Fin 3)).index = 2 ∧
      (⊤ : Subgroup S3).index = 1) ∧
    -- (c) true
    (∀ f : S3 →* Multiplicative (ZMod 3), f = 1) ∧
    -- (d) false
    ({g : S3 | orderOf g = 3} = {c3, c3'} ∧
      Subgroup.closure {g : S3 | orderOf g = 3} = alternatingGroup (Fin 3) ∧
      alternatingGroup (Fin 3) ≠ ⊤) ∧
    -- (e) true
    (Subgroup.closure {g : S3 | orderOf g = 2} = ⊤ ∧
      Subgroup.closure {t12, t13} = (⊤ : Subgroup S3) ∧
      Subgroup.closure {t12, t23} = (⊤ : Subgroup S3) ∧
      Subgroup.closure {t13, t23} = (⊤ : Subgroup S3)) := by
  have hc : ∀ f : S3 →* Multiplicative (ZMod 3), f = 1 := by
    intro f
    have h3 : ∀ y : Multiplicative (ZMod 3), y * y = 1 → y = 1 := by decide
    have : f.ker = ⊤ := by
      rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
      rintro t ⟨a, b, -, rfl⟩
      exact h3 _ (by rw [← map_mul, Equiv.swap_mul_self, map_one])
    ext g
    have : g ∈ f.ker := this ▸ Subgroup.mem_top g
    simpa using this
  have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have hAi : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  have hAne : alternatingGroup (Fin 3) ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hAi
    omega
  have o3 : {g : S3 | orderOf g = 3} = {c3, c3'} := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := orders
    ext g
    constructor
    · intro hg
      rcases s3_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Set.mem_setOf_eq, h1, h2, h3, h4] at hg
      any_goals omega
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [h5, h6]
  have gen : ∀ S : Set S3, t12 ∈ Subgroup.closure S → t13 ∈ Subgroup.closure S →
      t23 ∈ Subgroup.closure S → Subgroup.closure S = ⊤ := by
    intro S a b c
    rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
    intro t ht
    obtain ⟨x, y, hxy, rfl⟩ := ht
    have key : ∀ (x y : Fin 3), x ≠ y → swap x y = t12 ∨ swap x y = t13 ∨ swap x y = t23 := by
      decide
    rcases key x y hxy with h | h | h <;> rw [h]
    exacts [a, b, c]
  have m : ∀ (S : Set S3) (x : S3), x ∈ S → x ∈ Subgroup.closure S := fun S x h =>
    Subgroup.subset_closure h
  refine ⟨?_, ⟨?_, s3_normal, by rw [Subgroup.index_bot, h6], hAi, Subgroup.index_top⟩, hc,
    ⟨o3, ?_, hAne⟩, ?_, ?_, ?_, ?_⟩
  · have hs : {g : S3 | g ^ 2 = 1} = {1, t12, t13, t23} := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert g; decide
    refine ⟨?_, hs, ?_, h6, by decide, by decide⟩
    · rintro ⟨H, hH⟩
      have a : t12 ∈ H := by
        rw [← SetLike.mem_coe, hH]; show t12 ^ 2 = 1; decide
      have b : t13 ∈ H := by
        rw [← SetLike.mem_coe, hH]; show t13 ^ 2 = 1; decide
      have c : (t12 * t13) ^ 2 = 1 := by
        have := H.mul_mem a b
        rwa [← SetLike.mem_coe, hH] at this
      exact absurd c (by decide)
    · rw [hs, Nat.card_eq_fintype_card]; decide
  · intro N _ ⟨e⟩
    let f : S3 →* Multiplicative (ZMod 3) := e.toMonoidHom.comp (QuotientGroup.mk' N)
    have hs : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective N)
    obtain ⟨g, hg⟩ := hs (Multiplicative.ofAdd 1)
    rw [hc f, MonoidHom.one_apply] at hg
    exact absurd hg (by decide)
  · rw [o3]
    have alt : ∀ g : S3, g ∈ alternatingGroup (Fin 3) ↔ g = 1 ∨ g = c3 ∨ g = c3' := by
      intro g; rw [Perm.mem_alternatingGroup]; revert g; decide
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact (alt _).2 (Or.inr (Or.inl rfl))
      · exact (alt _).2 (Or.inr (Or.inr rfl))
    · intro g hg
      rcases (alt g).1 hg with rfl | rfl | rfl
      exacts [Subgroup.one_mem _, m _ _ (Or.inl rfl), m _ _ (Or.inr rfl)]
  · obtain ⟨-, h2, h3, h4, -, -⟩ := orders
    exact gen _ (m _ _ h2) (m _ _ h3) (m _ _ h4)
  · have e : t12 * t13 * t12 = t23 ∧ t12 * t23 * t12 = t13 ∧ t13 * t23 * t13 = t12 := by decide
    have a := m {t12, t13} t12 (Or.inl rfl)
    have b := m {t12, t13} t13 (Or.inr rfl)
    exact gen _ a b (e.1 ▸ mul_mem (mul_mem a b) a)
  · have e : t12 * t23 * t12 = t13 := by decide
    have a := m {t12, t23} t12 (Or.inl rfl)
    have b := m {t12, t23} t23 (Or.inr rfl)
    exact gen _ a (e ▸ mul_mem (mul_mem a b) a) b
  · have e : t13 * t23 * t13 = t12 := by decide
    have a := m {t13, t23} t13 (Or.inl rfl)
    have b := m {t13, t23} t23 (Or.inr rfl)
    exact gen _ (e ▸ mul_mem (mul_mem a b) a) a b

/-! ### The hexagon -/

abbrev D6 := DihedralGroup 6

open DihedralGroup

/-- What a symmetry does to the corner `w_k`. -/
def corner : D6 → ZMod 6 → ZMod 6
  | r i, k => k - i
  | sr i, k => i - k

def Hs : Finset D6 := {r 0, r 2, r 4, sr 0, sr 2, sr 4}
def Ks : Finset D6 := {r 0, r 2, r 4, sr 1, sr 3, sr 5}

def mkSub (S : Finset D6) (h1 : (1 : D6) ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (hi : ∀ a ∈ S, a⁻¹ ∈ S) : Subgroup D6 where
  carrier := {g | g ∈ S}
  one_mem' := h1
  mul_mem' := fun ha hb => hm _ ha _ hb
  inv_mem' := fun ha => hi _ ha

def HG : Subgroup D6 := mkSub Hs (by decide) (by decide) (by decide)
def KG : Subgroup D6 := mkSub Ks (by decide) (by decide) (by decide)

instance : DecidablePred (· ∈ HG) := fun g => inferInstanceAs (Decidable (g ∈ Hs))
instance : DecidablePred (· ∈ KG) := fun g => inferInstanceAs (Decidable (g ∈ Ks))

/-- The action on the three diagonals. -/
def diagF : D6 → ZMod 3 → ZMod 3
  | r i, k => k - ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) i
  | sr i, k => ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) i - k

lemma diag_mul : ∀ (g h : D6) (k : ZMod 3), diagF (g * h) k = diagF g (diagF h k) := by decide

def diag : D6 →* Perm (ZMod 3) where
  toFun g := ⟨diagF g, diagF g⁻¹,
    fun k => by rw [← diag_mul, inv_mul_cancel]; revert k; decide,
    fun k => by rw [← diag_mul, mul_inv_cancel]; revert k; decide⟩
  map_one' := by
    apply Equiv.ext
    show ∀ k, diagF 1 k = k
    decide
  map_mul' g h := by
    apply Equiv.ext
    exact diag_mul g h

def parF : D6 → ZMod 2
  | r i => ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) i
  | sr i => ZMod.castHom (by norm_num : 2 ∣ 6) (ZMod 2) i

def par : D6 →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd (parF g)) (by decide)

def δ : D6 → D6
  | r _ => 1
  | sr _ => r 3

/-- x.grp.zoo.symmetric-group-s3.07.solution -/
theorem hexagon_product :
    (∀ (g h : D6) (k : ZMod 6), corner (g * h) k = corner g (corner h k)) ∧
    ∃ H K : Subgroup D6,
      (∀ g, g ∈ H ↔ g = r 0 ∨ g = r 2 ∨ g = r 4 ∨ g = sr 0 ∨ g = sr 2 ∨ g = sr 4) ∧
      (∀ g, g ∈ K ↔ g = r 0 ∨ g = r 2 ∨ g = r 4 ∨ g = sr 1 ∨ g = sr 3 ∨ g = sr 5) ∧
      (∀ g, g ∈ H ↔ ∀ k ∈ ({0, 2, 4} : Finset (ZMod 6)), corner g k ∈ ({0, 2, 4} : Finset (ZMod 6))) ∧
      (∀ i : ZMod 6, sr i ∈ H ↔ ∃ k, corner (sr i) k = k) ∧
      (∀ i : ZMod 6, sr i ∈ K ↔ ∀ k, corner (sr i) k ≠ k) ∧
      Nonempty (H ≃* Perm (Fin 3)) ∧ Nonempty (K ≃* Perm (Fin 3)) ∧
      Subgroup.center H = ⊥ ∧ Subgroup.center K = ⊥ ∧
      (∀ g : D6, ∃ h ∈ H, ∃ k ∈ K, g = h * k) ∧
      (∀ g, (g ∈ H ∧ g ∈ K) ↔ g = r 0 ∨ g = r 2 ∨ g = r 4) ∧
      (∀ g, g ∈ K ↔ ∃ h ∈ H, g = h * δ h) ∧
      (Nat.card H = 6 ∧ Nat.card K = 6 ∧ Nat.card D6 = 12) ∧
      (∀ g : D6, g ∈ Subgroup.center D6 ↔ g = 1 ∨ g = r 3) ∧
      Nat.card (Subgroup.center D6) = 2 ∧
      Nonempty (D6 ≃* Perm (Fin 3) × Multiplicative (ZMod 2)) ∧
      (∃ g ∈ H, (∃ i, g = sr i) ∧ g * r 3 ∈ K ∧ g * (g * r 3) = r 3) := by
  have hH : Function.Bijective (diag.comp HG.subtype) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by decide⟩
    rw [injective_iff_map_eq_one]
    have key : ∀ g : D6, g ∈ HG → (∀ k, diagF g k = k) → g = 1 := by decide
    rintro ⟨g, hg⟩ h
    exact Subtype.ext (key g hg fun k => DFunLike.congr_fun h k)
  have hK : Function.Bijective (diag.comp KG.subtype) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by decide⟩
    rw [injective_iff_map_eq_one]
    have key : ∀ g : D6, g ∈ KG → (∀ k, diagF g k = k) → g = 1 := by decide
    rintro ⟨g, hg⟩ h
    exact Subtype.ext (key g hg fun k => DFunLike.congr_fun h k)
  have cH : ∀ z : D6, z ∈ HG → (∀ h ∈ HG, h * z = z * h) → z = 1 := by decide
  have cK : ∀ z : D6, z ∈ KG → (∀ h ∈ KG, h * z = z * h) → z = 1 := by decide
  have triv : ∀ S : Subgroup D6, (∀ z : D6, z ∈ S → (∀ h ∈ S, h * z = z * h) → z = 1) →
      Subgroup.center S = ⊥ := by
    intro S c
    rw [eq_bot_iff]
    intro z hz
    exact Subtype.ext (c z.1 z.2 fun h hh =>
      congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨h, hh⟩))
  have hZ : ∀ g : D6, g ∈ Subgroup.center D6 ↔ g = 1 ∨ g = r 3 := by
    intro g
    rw [Subgroup.mem_center_iff]
    revert g; decide
  have h12 : Nat.card D6 = 12 := by rw [DihedralGroup.nat_card]
  have hD : Function.Bijective (diag.prod par) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by decide⟩
    rw [injective_iff_map_eq_one]
    have key : ∀ g : D6, (∀ k, diagF g k = k) → parF g = 0 → g = 1 := by decide
    intro g h
    exact key g (fun k => DFunLike.congr_fun (congrArg Prod.fst h) k)
      (congrArg (fun x => Multiplicative.toAdd x.2) h)
  have hact : ∀ (g h : D6) (k : ZMod 6), corner (g * h) k = corner g (corner h k) := by decide
  refine ⟨hact, HG, KG, ?_, ?_, ?_, ?_, ?_, ⟨MulEquiv.ofBijective _ hH⟩, ⟨MulEquiv.ofBijective _ hK⟩,
    triv HG cH, triv KG cK, by decide, by decide, by decide, ?_, hZ, ?_,
    ⟨MulEquiv.ofBijective _ hD⟩, ⟨sr 0, by decide, ⟨0, rfl⟩, by decide, by decide⟩⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · refine ⟨?_, ?_, h12⟩ <;> rw [Nat.card_eq_fintype_card] <;> decide
  · have : (Subgroup.center D6 : Set D6) = {1, r 3} := Set.ext fun g => hZ g
    show Nat.card (Subgroup.center D6 : Set D6) = 2
    rw [this, Nat.card_coe_set_eq]
    exact Set.ncard_pair (by decide)

end Arche.Lessons.Sol.L8.B31
