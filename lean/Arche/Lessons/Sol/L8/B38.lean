import Mathlib

/-!
Certificates for witnesses of false claims about technique atoms (batch B38).
-/

set_option linter.style.haveILetI false

namespace Arche.Lessons.Sol.L8.B38

/-! ## Small groups -/

theorem comm_of_card_le_five (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 5) :
    ∀ a b : G, a * b = b * a := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have key : ∀ n, Nat.card G = n → (n = 1 ∨ n.Prime ∨ n = 2 ^ 2) → ∀ a b : G, a * b = b * a := by
    intro n hn hc a b
    rcases hc with h1 | hp | h4
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (hn.trans h1)).1
      exact Subsingleton.elim _ _
    · haveI := Fact.mk hp
      haveI := isCyclic_of_prime_card hn
      letI := IsCyclic.commGroup (α := G)
      exact mul_comm a b
    · haveI := Fact.mk Nat.prime_two
      letI := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) (hn.trans h4)
      exact mul_comm a b
  refine key _ rfl ?_
  interval_cases hh : Nat.card G
  · exact Or.inl rfl
  · exact Or.inr (Or.inl Nat.prime_two)
  · exact Or.inr (Or.inl Nat.prime_three)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl Nat.prime_five)

theorem comm_of_card_seven (G : Type*) [Group G] (h : Nat.card G = 7) :
    ∀ a b : G, a * b = b * a := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI := isCyclic_of_prime_card h
  letI := IsCyclic.commGroup (α := G)
  exact mul_comm

/-- A non-abelian group of order 6 is the symmetric group on three letters. -/
theorem six_iso (G : Type*) [Group G] (h : Nat.card G = 6) (hn : ¬ ∀ a b : G, a * b = b * a) :
    Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by omega)
  haveI := Fact.mk Nat.prime_two
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h]; norm_num)
  set H := Subgroup.zpowers t with hH
  have hHc : Nat.card H = 2 := by rw [hH, Nat.card_zpowers, ht]
  have hidx : H.index = 3 := by
    have := H.card_mul_index
    rw [hHc, h] at this; omega
  have hcore : H.normalCore = ⊥ := by
    by_contra hne
    have hle := H.normalCore_le
    have h1 : Nat.card H.normalCore ∣ 2 := hHc ▸ Subgroup.card_dvd_of_le hle
    have h2 : Nat.card H.normalCore = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp h1 with h3 | h3
      · exact absurd (Subgroup.card_eq_one.mp h3) hne
      · exact h3
    have heq : H.normalCore = H := Subgroup.eq_of_le_of_card_ge hle (by rw [h2, hHc])
    have hnorm : H.Normal := heq ▸ inferInstanceAs H.normalCore.Normal
    have htc : t ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hm : g * t * g⁻¹ ∈ H := hnorm.conj_mem t (Subgroup.mem_zpowers t) g
      have hne1 : g * t * g⁻¹ ≠ 1 := by
        intro e
        have : t = 1 := conj_eq_one_iff.mp e
        rw [this, orderOf_one] at ht; omega
      have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hm
      have : g * t * g⁻¹ = t := by
        rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · exfalso; apply hne1
          rw [← hk, hj, ← two_mul, zpow_mul, zpow_ofNat, ht2, one_zpow]
        · rw [← hk, hj, zpow_add, zpow_mul, zpow_ofNat, ht2, one_zpow, one_mul, zpow_one]
      calc g * t = g * t * g⁻¹ * g := by group
        _ = t * g := by rw [this]
    have hZ : H ≤ Subgroup.center G := by
      rw [hH, Subgroup.zpowers_le]; exact htc
    haveI := hnorm
    have hq : Nat.card (G ⧸ H) = 3 := by rw [← Subgroup.index_eq_card, hidx]
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    haveI := isCyclic_of_prime_card hq
    refine hn (fun a b => ?_)
    have := MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.mk' H)
      (by rw [QuotientGroup.ker_mk']; exact hZ)
    exact this.is_comm.comm a b
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hcore]
  have hq : Nat.card (G ⧸ H) = 3 := by rw [← Subgroup.index_eq_card, hidx]
  haveI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  let e : (G ⧸ H) ≃ Fin 3 := Finite.equivFinOfCardEq hq
  let f : G →* Equiv.Perm (Fin 3) :=
    (e.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (G ⧸ H))
  have hf : Function.Injective f := e.permCongrHom.injective.comp hinj
  have hb : Function.Bijective f := by
    haveI := Fintype.ofFinite G
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hf, ?_⟩
    rw [← Nat.card_eq_fintype_card, h, Fintype.card_perm, Fintype.card_fin]
    rfl
  exact ⟨MulEquiv.ofBijective f hb⟩

/-! ## The infinite dihedral group -/

section Dihedral

def rels : Set (FreeGroup Bool) := {FreeGroup.of false ^ 2, FreeGroup.of true ^ 2}

abbrev G0 := PresentedGroup rels

def a : G0 := PresentedGroup.of false
def b : G0 := PresentedGroup.of true

def act : Bool → Equiv.Perm ℤ
  | false => Equiv.neg ℤ
  | true => Equiv.subLeft 1

lemma act_rels : ∀ r ∈ rels, FreeGroup.lift act r = 1 := by
  intro r hr
  rcases hr with rfl | rfl <;>
  · ext x
    simp [act, sq, Equiv.Perm.mul_apply]

def rho : G0 →* Equiv.Perm ℤ := PresentedGroup.toGroup act_rels

lemma rho_a (x : ℤ) : rho a x = -x := by
  simp [rho, a, PresentedGroup.toGroup.of, act]

lemma rho_b (x : ℤ) : rho b x = 1 - x := by
  simp [rho, b, PresentedGroup.toGroup.of, act]

lemma rho_ab_pow (k : ℕ) (x : ℤ) : (rho (a * b) ^ k) x = x - k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      rw [map_mul, Equiv.Perm.mul_apply, rho_a, rho_b]
      push_cast; ring

lemma a2 : a * a = 1 := by
  have := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of false ^ 2) (by simp [rels])
  rw [map_pow, sq] at this; exact this

lemma b2 : b * b = 1 := by
  have := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of true ^ 2) (by simp [rels])
  rw [map_pow, sq] at this; exact this

def toD : Bool → DihedralGroup 0
  | false => .sr 0
  | true => .sr 1

lemma toD_rels : ∀ r ∈ rels, FreeGroup.lift toD r = 1 := by
  intro r hr
  rcases hr with rfl | rfl <;> simp [toD, sq]

def phi : G0 →* DihedralGroup 0 := PresentedGroup.toGroup toD_rels

lemma conj_ab (i : ℤ) : a * (a * b) ^ i * a = (a * b) ^ (-i) := by
  have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_right a2
  have hb : b⁻¹ = b := inv_eq_of_mul_eq_one_right b2
  have h : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    rw [mul_inv_rev, ha, hb, ← mul_assoc a a b, a2, one_mul]
  have := conj_zpow (a := a) (b := a * b) (i := i)
  rw [h, inv_zpow', ha] at this
  exact this.symm

lemma slide (i : ℤ) : (a * b) ^ i * a = a * (a * b) ^ (-i) := by
  calc (a * b) ^ i * a = (a * a) * (a * b) ^ i * a := by rw [a2, one_mul]
    _ = a * (a * (a * b) ^ i * a) := by group
    _ = a * (a * b) ^ (-i) := by rw [conj_ab]

def psiFun : DihedralGroup 0 → G0
  | .r i => (a * b) ^ (show ℤ from i)
  | .sr i => a * (a * b) ^ (show ℤ from i)

def psi : DihedralGroup 0 →* G0 :=
  MonoidHom.mk' psiFun (by
    rintro (i | i) (j | j)
    · show (a * b) ^ (show ℤ from i + j) = (a * b) ^ (show ℤ from i) * (a * b) ^ (show ℤ from j)
      exact zpow_add _ _ _
    · show a * (a * b) ^ (show ℤ from j - i)
        = (a * b) ^ (show ℤ from i) * (a * (a * b) ^ (show ℤ from j))
      rw [← mul_assoc ((a * b) ^ (show ℤ from i)), slide, mul_assoc, ← zpow_add]
      congr 2
      exact (neg_add_eq_sub (show ℤ from i) (show ℤ from j)).symm
    · show a * (a * b) ^ (show ℤ from i + j)
        = a * (a * b) ^ (show ℤ from i) * (a * b) ^ (show ℤ from j)
      rw [mul_assoc, ← zpow_add]
      rfl
    · show (a * b) ^ (show ℤ from j - i)
        = a * (a * b) ^ (show ℤ from i) * (a * (a * b) ^ (show ℤ from j))
      rw [← mul_assoc (a * (a * b) ^ (show ℤ from i)), conj_ab, ← zpow_add]
      congr 1
      exact (neg_add_eq_sub (show ℤ from i) (show ℤ from j)).symm)

lemma iso_dihedral : Nonempty (G0 ≃* DihedralGroup 0) := by
  have h1 : psi.comp phi = MonoidHom.id G0 := by
    refine PresentedGroup.ext (fun x => ?_)
    cases x
    · have : phi (PresentedGroup.of false) = .sr 0 := by
        simp [phi, PresentedGroup.toGroup.of, toD]
      rw [MonoidHom.comp_apply, this]
      show a * (a * b) ^ (0 : ℤ) = a
      simp
    · have : phi (PresentedGroup.of true) = .sr 1 := by
        simp [phi, PresentedGroup.toGroup.of, toD]
      rw [MonoidHom.comp_apply, this]
      show a * (a * b) ^ (1 : ℤ) = b
      rw [zpow_one, ← mul_assoc, a2, one_mul]
  have pa : phi a = .sr 0 := by simp [phi, a, PresentedGroup.toGroup.of, toD]
  have pb : phi b = .sr 1 := by simp [phi, b, PresentedGroup.toGroup.of, toD]
  have pab : phi (a * b) = .r 1 := by
    rw [map_mul, pa, pb, DihedralGroup.sr_mul_sr, sub_zero]
  have pz : ∀ i : ℤ, phi ((a * b) ^ i) = .r i := by
    intro i
    rw [map_zpow, pab, DihedralGroup.r_one_zpow]
    rfl
  have h2 : ∀ d, phi (psi d) = d := by
    rintro (i | i)
    · exact pz i
    · show phi (a * (a * b) ^ (show ℤ from i)) = .sr i
      rw [map_mul, pa, pz, DihedralGroup.sr_mul_r]
      congr 1
      exact zero_add _
  exact ⟨{ toFun := phi, invFun := psi, left_inv := fun g => DFunLike.congr_fun h1 g,
           right_inv := h2, map_mul' := map_mul phi }⟩

/-- tech.compare-sizes-to-force-equality.false-shapes-bound-the-order.witness -/
theorem shapes_bound_witness :
    (∀ x : ℤ, rho a x = -x ∧ rho b x = 1 - x ∧ rho a (rho a x) = x ∧ rho b (rho b x) = x
      ∧ rho (a * b) x = x - 1 ∧ rho (b * a) x = x + 1)
    ∧ Function.Injective (fun k : ℕ => rho (a * b) ^ k)
    ∧ orderOf (a * b) = 0 ∧ Infinite G0
    ∧ Nonempty (G0 ≃* DihedralGroup 0)
    ∧ (b * a ≠ 1 ∧ b * a ≠ a ∧ b * a ≠ b ∧ b * a ≠ a * b)
    ∧ (∃ f : G0 →* Multiplicative (ZMod 2 × ZMod 2), Function.Surjective f
        ∧ f a = Multiplicative.ofAdd (1, 0) ∧ f b = Multiplicative.ofAdd (0, 1))
    ∧ ¬ ((∀ g : G0, g = 1 ∨ g = a ∨ g = b ∨ g = a * b)
          ∨ Nonempty (G0 ≃* Multiplicative (ZMod 2 × ZMod 2))) := by
  have vals : ∀ x : ℤ, rho a x = -x ∧ rho b x = 1 - x ∧ rho a (rho a x) = x
      ∧ rho b (rho b x) = x ∧ rho (a * b) x = x - 1 ∧ rho (b * a) x = x + 1 := by
    intro x
    simp only [map_mul, Equiv.Perm.mul_apply, rho_a, rho_b]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> ring
  have inj : Function.Injective (fun k : ℕ => rho (a * b) ^ k) := by
    intro k l h
    have := DFunLike.congr_fun h 0
    simp only [rho_ab_pow] at this
    omega
  have ord : orderOf (a * b) = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n hn h
    have h1 := rho_ab_pow n 0
    rw [← map_pow, h] at h1
    simp at h1; omega
  have inf : Infinite G0 := by
    refine Infinite.of_injective (fun k : ℕ => (a * b) ^ k) (fun k l h => inj ?_)
    have := congrArg rho h
    simpa only [map_pow] using this
  have ne : b * a ≠ 1 ∧ b * a ≠ a ∧ b * a ≠ b ∧ b * a ≠ a * b := by
    have key : ∀ g : G0, rho g 0 ≠ 1 → b * a ≠ g := by
      intro g hg h
      apply hg
      rw [← h, (vals 0).2.2.2.2.2]; norm_num
    have key' : rho a 5 = -5 := rho_a 5
    refine ⟨key _ (by simp), key _ (by rw [(vals 0).1]; norm_num), ?_, key _ (by rw [(vals 0).2.2.2.2.1]; norm_num)⟩
    intro h
    have h1 := DFunLike.congr_fun (congrArg rho h) 5
    rw [(vals 5).2.2.2.2.2, (vals 5).2.1] at h1
    omega
  refine ⟨vals, inj, ord, inf, iso_dihedral, ne, ?_, ?_⟩
  · let g : Bool → Multiplicative (ZMod 2 × ZMod 2) := fun x =>
      cond x (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0))
    have hg : ∀ r ∈ rels, FreeGroup.lift g r = 1 := by
      intro r hr
      rcases hr with rfl | rfl <;> rw [map_pow, FreeGroup.lift_apply_of] <;> decide
    refine ⟨PresentedGroup.toGroup hg, ?_, PresentedGroup.toGroup.of hg, PresentedGroup.toGroup.of hg⟩
    intro y
    have hy : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y = 1 ∨ y = g false ∨ y = g true
        ∨ y = g false * g true := by decide
    have ga : PresentedGroup.toGroup hg a = g false := PresentedGroup.toGroup.of hg
    have gb : PresentedGroup.toGroup hg b = g true := PresentedGroup.toGroup.of hg
    rcases hy y with h | h | h | h
    · exact ⟨1, by rw [map_one, h]⟩
    · exact ⟨a, by rw [ga, h]⟩
    · exact ⟨b, by rw [gb, h]⟩
    · exact ⟨a * b, by rw [map_mul, ga, gb, h]⟩
  · rintro (h | ⟨⟨e⟩⟩)
    · rcases h (b * a) with h | h | h | h
      exacts [ne.1 h, ne.2.1 h, ne.2.2.1 h, ne.2.2.2 h]
    · have : Finite G0 := Finite.of_equiv _ e.symm.toEquiv
      exact this.not_infinite inf

end Dihedral

/-! ## Collection formula with a central commutator -/

open scoped commutatorElement

lemma pow_mul_swap {G : Type*} [Group G] (x y d : G) (hd : ∀ g : G, g * d = d * g)
    (h : y * x = d * (x * y)) (n : ℕ) : y ^ n * x = d ^ n * (x * y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have c : Commute y d := hd y
      calc y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ']; group
        _ = (y * d ^ n) * (x * y ^ n) := by rw [ih]; group
        _ = (d ^ n * y) * (x * y ^ n) := by rw [(c.pow_right n).eq]
        _ = d ^ n * (y * x) * y ^ n := by group
        _ = d ^ (n + 1) * (x * y ^ (n + 1)) := by rw [h, pow_succ, pow_succ' y]; group

lemma collect {G : Type*} [Group G] (x y : G) (hd : ∀ g : G, g * ⁅y, x⁆ = ⁅y, x⁆ * g) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ (n.choose 2) := by
  have h : y * x = ⁅y, x⁆ * (x * y) := by rw [commutatorElement_def]; group
  induction n with
  | zero => simp
  | succ n ih =>
      have hc : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      set d := ⁅y, x⁆ with hdd
      have c : ∀ (m : ℕ) (g : G), g * d ^ m = d ^ m * g := fun m g =>
        (Commute.pow_right (show Commute g d from hd g) m).eq
      calc (x * y) ^ (n + 1) = x ^ n * y ^ n * (d ^ (n.choose 2) * (x * y)) := by
            rw [pow_succ, ih, mul_assoc]
        _ = x ^ n * y ^ n * ((x * y) * d ^ (n.choose 2)) := by rw [c _ (x * y)]
        _ = x ^ n * (y ^ n * x) * y * d ^ (n.choose 2) := by group
        _ = x ^ n * (d ^ n * (x * y ^ n)) * y * d ^ (n.choose 2) := by
            rw [pow_mul_swap x y d hd h]
        _ = x ^ n * ((x * y ^ n) * d ^ n) * y * d ^ (n.choose 2) := by rw [c n (x * y ^ n)]
        _ = x ^ (n + 1) * y ^ n * (d ^ n * y) * d ^ (n.choose 2) := by rw [pow_succ]; group
        _ = x ^ (n + 1) * y ^ (n + 1) * (d ^ n * d ^ (n.choose 2)) := by
            rw [← c n y, pow_succ y]; simp only [mul_assoc]
        _ = x ^ (n + 1) * y ^ (n + 1) * d ^ ((n + 1).choose 2) := by
            rw [← pow_add, hc, add_comm (n.choose 2)]

/-! ## The symmetric group on three letters -/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The transposition (1 2), 0-indexed. -/
abbrev x3 : S3 := Equiv.swap 0 1
/-- The transposition (1 3). -/
abbrev y3 : S3 := Equiv.swap 0 2
/-- The 3-cycle (1 3 2). -/
abbrev z3 : S3 := Equiv.swap 0 1 * Equiv.swap 0 2

set_option maxRecDepth 100000 in
/-- tech.compute-with-central-commutators.false-odd-exponent-without-centrality.witness -/
theorem odd_exponent_witness :
    (∀ u v : S3, orderOf ⁅u, v⁆ ∣ 3 ∧ Equiv.Perm.sign ⁅u, v⁆ = 1)
    ∧ (x3 * y3 = z3 ∧ z3 0 = 2 ∧ z3 2 = 1 ∧ z3 1 = 0)
    ∧ (x3 * y3) ^ 3 = 1 ∧ x3 ^ 3 * y3 ^ 3 = z3 ∧ z3 ≠ 1
    ∧ (⁅y3, x3⁆ = z3 ∧ Subgroup.center S3 = ⊥ ∧ x3 * z3 * x3⁻¹ = z3⁻¹
        ∧ x3 ^ 3 * y3 ^ 3 * ⁅y3, x3⁆ ^ 3 = z3)
    ∧ ¬ (∀ (G : Type) [Group G] (n : ℕ), Odd n → (∀ u v : G, orderOf ⁅u, v⁆ ∣ n) →
          ∀ u v : G, (u * v) ^ n = u ^ n * v ^ n)
    ∧ (∀ (G : Type*) [CommGroup G] (n : ℕ) (u v : G), (u * v) ^ n = u ^ n * v ^ n)
    ∧ (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ u v : G, u * v = v * u)
    ∧ (∀ (G : Type*) [Group G], Nat.card G = 6 → (¬ ∀ u v : G, u * v = v * u) →
          Nonempty (G ≃* S3)) := by
  have hord : ∀ u v : S3, orderOf ⁅u, v⁆ ∣ 3 := by
    intro u v
    apply orderOf_dvd_of_pow_eq_one
    revert u v; decide
  have h1 : (x3 * y3) ^ 3 = 1 := by decide
  have h2 : x3 ^ 3 * y3 ^ 3 = z3 := by decide
  have h3 : z3 ≠ 1 := by decide
  refine ⟨fun u v => ⟨hord u v, by revert u v; decide⟩, by decide, h1, h2, h3,
    ⟨by decide, ?_, by decide, by decide⟩, ?_, fun G _ n u v => mul_pow u v n,
    fun G _ _ h => comm_of_card_le_five G (by omega), fun G _ h hn => six_iso G h hn⟩
  · rw [eq_bot_iff]
    intro z hz
    rw [Subgroup.mem_center_iff] at hz
    rw [Subgroup.mem_bot]
    revert hz; revert z; decide
  · intro h
    have := h S3 3 (by decide) hord x3 y3
    rw [h1, h2] at this
    exact h3 this.symm

/-! ## Squaring in class two -/

set_option maxRecDepth 100000 in
open DihedralGroup in
/-- tech.compute-with-central-commutators.false-squaring-in-class-two.witness -/
theorem squaring_witness :
    (∀ u v : DihedralGroup 4, (⁅u, v⁆ = 1 ∨ ⁅u, v⁆ = r 2) ∧ (∀ g, g * ⁅u, v⁆ = ⁅u, v⁆ * g)
        ∧ ⁅u, v⁆ ^ 2 = 1)
    ∧ (orderOf (r 1 : DihedralGroup 4) = 4 ∧ Nat.card (DihedralGroup 4) = 8
        ∧ (r 1 * sr 0 : DihedralGroup 4) = sr 3 ∧ (r 1 * sr 0 : DihedralGroup 4) ^ 2 = 1
        ∧ (r 1 : DihedralGroup 4) ^ 2 * (sr 0) ^ 2 = r 2 ∧ (r 2 : DihedralGroup 4) ≠ 1)
    ∧ (let i : QuaternionGroup 2 := .a 1
       let j : QuaternionGroup 2 := .xa 0
       let m : QuaternionGroup 2 := .a 2
       Nat.card (QuaternionGroup 2) = 8 ∧ i ^ 2 = m ∧ j ^ 2 = m ∧ (i * j) ^ 2 = m
         ∧ i ^ 2 * j ^ 2 = 1 ∧ m ≠ 1 ∧ m ^ 2 = 1
         ∧ ∀ u v : QuaternionGroup 2, (⁅u, v⁆ = 1 ∨ ⁅u, v⁆ = m) ∧ ∀ g, g * ⁅u, v⁆ = ⁅u, v⁆ * g)
    ∧ ¬ (∀ (G : Type) [Group G] (p : ℕ), p.Prime → (∀ u v g : G, g * ⁅u, v⁆ = ⁅u, v⁆ * g) →
          (∀ u v : G, orderOf ⁅u, v⁆ ∣ p) → ∀ u v : G, (u * v) ^ p = u ^ p * v ^ p)
    ∧ (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), (∀ u v g : G, g * ⁅u, v⁆ = ⁅u, v⁆ * g) →
          (∃ u v : G, (u * v) ^ p ≠ u ^ p * v ^ p) → 8 ≤ Nat.card G)
    ∧ (∀ (G : Type*) [Group G], (∀ u v g : G, g * ⁅u, v⁆ = ⁅u, v⁆ * g) →
          (∀ u v : G, ⁅u, v⁆ ^ 2 = 1) → ∀ u v : G, (u * v) ^ 4 = u ^ 4 * v ^ 4)
    ∧ (∃ z : DihedralGroup 4 × Multiplicative (ZMod 8), z ^ 4 ≠ 1)
    ∧ (∀ u v : alternatingGroup (Fin 4), ⁅u, v⁆ ^ 2 = 1)
    ∧ (∃ u v : alternatingGroup (Fin 4), orderOf u = 3 ∧ orderOf v = 2 ∧ orderOf (u * v) = 3
          ∧ (u * v) ^ 4 = u * v ∧ u ^ 4 * v ^ 4 = u ∧ u ≠ u * v) := by
  have hD : ∀ u v : DihedralGroup 4, (⁅u, v⁆ = 1 ∨ ⁅u, v⁆ = r 2) := by decide
  have hDc : ∀ u v g : DihedralGroup 4, g * ⁅u, v⁆ = ⁅u, v⁆ * g := by decide
  have hD2 : ∀ u v : DihedralGroup 4, ⁅u, v⁆ ^ 2 = 1 := by decide
  refine ⟨fun u v => ⟨hD u v, hDc u v, hD2 u v⟩,
    ⟨by rw [orderOf_r_one], by rw [Nat.card_eq_fintype_card, DihedralGroup.card], by decide,
      by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j m
    refine ⟨by rw [Nat.card_eq_fintype_card, QuaternionGroup.card], by decide, by decide,
      by decide, by decide, by decide, by decide, fun u v => ?_⟩
    revert u v; decide
  · intro h
    have := h (DihedralGroup 4) 2 Nat.prime_two hDc
      (fun u v => orderOf_dvd_of_pow_eq_one (hD2 u v)) (r 1) (sr 0)
    revert this; decide
  · intro G _ _ p hc ⟨u, v, huv⟩
    have nc : ¬ ∀ a b : G, a * b = b * a := by
      intro h
      exact huv ((show Commute u v from h u v).mul_pow p)
    by_contra hlt
    rcases (show Nat.card G ≤ 5 ∨ Nat.card G = 6 ∨ Nat.card G = 7 by omega) with h | h | h
    · exact nc (comm_of_card_le_five G h)
    · obtain ⟨e⟩ := six_iso G h nc
      apply nc
      intro a b
      have key : ∀ s t : S3, (∀ g : S3, g * ⁅s, t⁆ = ⁅s, t⁆ * g) → s * t = t * s := by decide
      apply e.injective
      rw [map_mul, map_mul]
      apply key
      intro g
      have := congrArg e (hc a b (e.symm g))
      simpa [map_commutatorElement] using this
    · exact nc (comm_of_card_seven G h)
  · intro G _ hc h2 u v
    have h6 : ⁅v, u⁆ ^ (Nat.choose 4 2) = 1 := by
      rw [show Nat.choose 4 2 = 2 * 3 by decide, pow_mul, h2, one_pow]
    rw [collect u v (hc v u), h6, mul_one]
  · refine ⟨(1, Multiplicative.ofAdd 1), fun h => ?_⟩
    have := congrArg Prod.snd h
    revert this; decide
  · intro u v; revert u v; decide
  · refine ⟨⟨Equiv.swap 0 2 * Equiv.swap 0 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ?_, ?_, ?_, by decide, by decide, by decide⟩
    · exact orderOf_eq_prime (by decide) (by decide)
    · exact orderOf_eq_prime (by decide) (by decide)
    · exact orderOf_eq_prime (by decide) (by decide)

/-! ## Fixed points -/

/-- tech.count-fixed-points-mod-p.false-a-fixed-point-for-free.witness -/
theorem fixed_point_for_free_witness :
    (let C := Multiplicative (ZMod 2)
     IsPGroup 2 C ∧ Nat.card C = 2 ∧ (∀ x : C, Multiplicative.ofAdd (1 : ZMod 2) • x ≠ x)
       ∧ Nat.card (MulAction.fixedPoints C C) = 0)
    ∧ (∀ (p : ℕ) (G : Type*) [Group G] [Nontrivial G], IsPGroup p G →
          MulAction.fixedPoints G G = ∅)
    ∧ (∀ (p : ℕ) (G : Type) [Group G] [MulAction G Empty], IsPGroup p G →
          p ∣ Nat.card Empty ∧ Nat.card (MulAction.fixedPoints G Empty) = 0)
    ∧ ¬ (∀ (p : ℕ) (G X : Type) [Group G] [MulAction G X] [Finite X], p.Prime → IsPGroup p G →
          p ∣ Nat.card X → p ≤ Nat.card (MulAction.fixedPoints G X))
    ∧ (∀ (G X : Type*) [Group G] [MulAction G X], Nonempty X → MulAction.fixedPoints G X = ∅ →
          Nontrivial G ∧ Nontrivial X) := by
  have key : ∀ (G : Type) [Group G] [Nontrivial G], MulAction.fixedPoints G G = ∅ := by
    intro G _ _
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (mul_eq_right.mp (hx g))
  have hC : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 1) (by simp)
  have h0 : Nat.card (MulAction.fixedPoints (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) = 0 := by
    haveI : Nontrivial (Multiplicative (ZMod 2)) := ⟨1, Multiplicative.ofAdd 1, by decide⟩
    rw [key]; simp
  refine ⟨⟨hC, by simp, by decide, h0⟩, ?_, ?_, ?_, ?_⟩
  · intro p G _ _ _
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (mul_eq_right.mp (hx g))
  · intro p G _ _ _
    simp
  · intro h
    have := h 2 (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) Nat.prime_two hC
      (by simp)
    rw [h0] at this
    omega
  · intro G X _ _ ⟨x⟩ h
    have hx : x ∉ MulAction.fixedPoints G X := by rw [h]; exact Set.notMem_empty x
    rw [MulAction.mem_fixedPoints, not_forall] at hx
    obtain ⟨g, hg⟩ := hx
    refine ⟨⟨g, 1, fun e => hg (by rw [e, one_smul])⟩, ⟨g • x, x, hg⟩⟩

/-- tech.count-fixed-points-mod-p.false-any-prime-divisor.witness -/
theorem any_prime_divisor_witness :
    (letI : MulAction S3 ℤˣ := MulAction.compHom ℤˣ (Equiv.Perm.sign (α := Fin 3))
     (∀ (s : S3) (x : ℤˣ), s • x = Equiv.Perm.sign s * x)
     ∧ (∀ x : ℤˣ, Equiv.swap (0 : Fin 3) 1 • x ≠ x)
     ∧ Nat.card (MulAction.fixedPoints S3 ℤˣ) = 0 ∧ Nat.card ℤˣ = 2 ∧ ¬ (0 ≡ 2 [MOD 3])
     ∧ Nat.card S3 = 6 ∧ 3 ∣ Nat.card S3
     ∧ (∀ x : ℤˣ, MulAction.orbit S3 x = Set.univ)
     ∧ (alternatingGroup (Fin 3)).index = 2
     ∧ Nat.card (alternatingGroup (Fin 3)) = 3
     ∧ (∀ s ∈ alternatingGroup (Fin 3), ∀ x : ℤˣ, s • x = x))
    ∧ ¬ (∀ (p : ℕ) (G X : Type) [Group G] [Finite G] [MulAction G X] [Finite X], p.Prime →
          p ∣ Nat.card G → Nat.card (MulAction.fixedPoints G X) ≡ Nat.card X [MOD p])
    ∧ (∀ (p : ℕ) (G X : Type*) [Group G] [Finite G] [MulAction G X] [Finite X], p.Prime →
          Nat.card G ≤ 5 → p ∣ Nat.card G →
          IsPGroup p G ∧ Nat.card (MulAction.fixedPoints G X) ≡ Nat.card X [MOD p])
    ∧ (∀ (G X : Type*) [Group G] [MulAction G X], Nat.card X ≤ 1 → Finite X →
          MulAction.fixedPoints G X = Set.univ)
    ∧ (∀ p n : ℕ, p.Prime → 0 < n → ((∀ d, d ∣ n → d ≠ 1 → p ∣ d) ↔ ∃ k, n = p ^ k)) := by
  letI act : MulAction S3 ℤˣ := MulAction.compHom ℤˣ (Equiv.Perm.sign (α := Fin 3))
  have hs : ∀ (s : S3) (x : ℤˣ), s • x = Equiv.Perm.sign s * x := fun s x => rfl
  have hsw : ∀ x : ℤˣ, Equiv.swap (0 : Fin 3) 1 • x ≠ x := by
    intro x
    rw [hs]; revert x; decide
  have hfix : MulAction.fixedPoints S3 ℤˣ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact hsw x (hx _)
  have h0 : Nat.card (MulAction.fixedPoints S3 ℤˣ) = 0 := by rw [hfix]; simp
  have h2 : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  have h6 : Nat.card S3 = 6 := by rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨⟨hs, hsw, h0, h2, by decide, h6, by rw [h6]; norm_num, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Set.eq_univ_iff_forall]
    intro y
    rcases Int.units_eq_one_or (y * x⁻¹) with h | h
    · exact ⟨1, by
        show (1 : S3) • x = y
        rw [one_smul]; exact (mul_inv_eq_one.mp h).symm⟩
    · refine ⟨Equiv.swap (0 : Fin 3) 1, ?_⟩
      show Equiv.swap (0 : Fin 3) 1 • x = y
      rw [hs, show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide, ← h,
        inv_mul_cancel_right]
  · exact alternatingGroup.index_eq_two
  · rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  · intro s hsA x
    rw [hs, Equiv.Perm.mem_alternatingGroup.mp hsA, one_mul]
  · intro h
    have := h 3 S3 ℤˣ Nat.prime_three (by rw [h6]; norm_num)
    rw [h0, h2] at this
    revert this; decide
  · intro p G X _ _ _ _ hp h5 hd
    haveI := Fact.mk hp
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hP : IsPGroup p G := by
      have : ∃ k, Nat.card G = p ^ k := by
        have hle := Nat.le_of_dvd hpos hd
        have h2 := hp.two_le
        have hp5 : p ≤ 5 := hle.trans h5
        generalize Nat.card G = n at *
        interval_cases p <;> interval_cases n <;> first
          | omega
          | exact ⟨1, (pow_one _).symm⟩
          | exact ⟨2, rfl⟩
      obtain ⟨k, hk⟩ := this
      exact IsPGroup.of_card hk
    exact ⟨hP, (hP.card_modEq_card_fixedPoints X).symm⟩
  · intro G X _ _ h _
    rw [Set.eq_univ_iff_forall]
    intro x g
    haveI := Finite.card_le_one_iff_subsingleton.mp h
    exact Subsingleton.elim _ _
  · intro p n hp hn
    constructor
    · intro h
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' (fun {q} hq hqn => ?_)⟩
      have := h q hqn hq.ne_one
      exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp this).symm
    · rintro ⟨k, rfl⟩ d hd h1
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      refine dvd_pow_self p (fun h => h1 (by rw [h, pow_zero]))

/-! ## Conjugates of a p-subgroup -/

def conjs {G : Type*} [Group G] (Q : Subgroup G) : Set (Subgroup G) :=
  Set.range (fun g : G => Q.map (MulAut.conj g).toMonoidHom)

lemma conjs_zpowers {G : Type*} [Group G] (t : G) :
    conjs (Subgroup.zpowers t) = Set.range (fun g : G => Subgroup.zpowers (g * t * g⁻¹)) := by
  unfold conjs
  congr 1
  funext g
  rw [MonoidHom.map_zpowers]
  rfl

lemma mem_zp {G : Type*} [Group G] (t : G) (ht : t * t = 1) (x : G) :
    x ∈ Subgroup.zpowers t ↔ x = 1 ∨ x = t := by
  constructor
  · rintro ⟨k, rfl⟩
    have ht2 : t ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact ht
    rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · left; show t ^ k = 1
      rw [hj, ← two_mul, zpow_mul, ht2, one_zpow]
    · right; show t ^ k = t
      rw [hj, zpow_add, zpow_mul, ht2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

lemma zp_inj {G : Type*} [Group G] {s t : G} (ht : t * t = 1) (hs1 : s ≠ 1)
    (h : Subgroup.zpowers s = Subgroup.zpowers t) : s = t := by
  have : s ∈ Subgroup.zpowers t := h ▸ Subgroup.mem_zpowers s
  rcases (mem_zp t ht s).mp this with h | h
  · exact absurd h hs1
  · exact h

lemma conjs_card_of_comm {G : Type*} [Group G] (h : ∀ a b : G, a * b = b * a) (Q : Subgroup G) :
    (conjs Q).ncard = 1 := by
  have : conjs Q = {Q} := by
    have e : ∀ g : G, Q.map (MulAut.conj g).toMonoidHom = Q := by
      intro g
      have : (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
        ext x
        show g * x * g⁻¹ = x
        rw [h g x, mul_inv_cancel_right]
      rw [this, Subgroup.map_id]
    unfold conjs
    rw [show (fun g : G => Q.map (MulAut.conj g).toMonoidHom) = fun _ => Q from funext e,
      Set.range_const]
  rw [this, Set.ncard_singleton]

lemma conjs_card_of_normal {G : Type*} [Group G] (Q : Subgroup G) [hQ : Q.Normal] :
    (conjs Q).ncard = 1 := by
  have e : ∀ g : G, Q.map (MulAut.conj g).toMonoidHom = Q := by
    intro g
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hQ.conj_mem y hy g
    · intro hx
      refine ⟨g⁻¹ * x * g, by simpa using hQ.conj_mem x hx g⁻¹, ?_⟩
      show g * (g⁻¹ * x * g) * g⁻¹ = x
      group
  have : conjs Q = {Q} := by
    unfold conjs
    rw [show (fun g : G => Q.map (MulAut.conj g).toMonoidHom) = fun _ => Q from funext e,
      Set.range_const]
  rw [this, Set.ncard_singleton]

lemma conjs_of_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    (conjs (P : Subgroup G)).ncard ≡ 1 [MOD p] := by
  have : conjs (P : Subgroup G) = Set.range (fun R : Sylow p G => (R : Subgroup G)) := by
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨g, rfl⟩
      exact ⟨g • P, rfl⟩
    · rintro _ ⟨R, rfl⟩
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P R
      exact ⟨g, rfl⟩
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective, Set.ncard_univ]
  · exact card_sylow_modEq_one p G
  · intro a b h
    exact Sylow.ext h

open DihedralGroup in
/-- tech.count-fixed-points-mod-p.false-only-itself-is-fixed.witness -/
theorem only_itself_witness :
    (let Q : Subgroup (DihedralGroup 4) := Subgroup.zpowers (sr 0)
     let Q' : Subgroup (DihedralGroup 4) := Subgroup.zpowers (sr 2)
     IsPGroup 2 Q ∧ (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = r 2 * sr 0
       ∧ (r 2 * sr 0 : DihedralGroup 4) = sr 2
       ∧ conjs Q = {Q, Q'} ∧ Q ≠ Q' ∧ (conjs Q).ncard = 2 ∧ ¬ (2 ≡ 1 [MOD 2])
       ∧ (∀ g ∈ Q, ∀ R ∈ conjs Q, R.map (MulAut.conj g).toMonoidHom = R)
       ∧ (∀ g : DihedralGroup 4, g * r 2 = r 2 * g)
       ∧ (sr 0 * sr 2 : DihedralGroup 4) = sr 2 * sr 0
       ∧ {z : DihedralGroup 4 | ∃ q ∈ Q, ∃ q' ∈ Q', q * q' = z} = {1, sr 0, sr 2, r 2}
       ∧ ({1, sr 0, sr 2, r 2} : Set (DihedralGroup 4)).ncard = 4)
    ∧ ¬ (∀ (p : ℕ) (G : Type) [Group G] [Finite G] (Q : Subgroup G), p.Prime → IsPGroup p Q →
          (conjs Q).ncard ≡ 1 [MOD p])
    ∧ (∀ (p : ℕ) (G : Type*) [Group G] [Finite G] (Q : Subgroup G), Nat.card G < 8 → p.Prime →
          IsPGroup p Q → (conjs Q).ncard ≡ 1 [MOD p])
    ∧ (∀ Q : Subgroup S3, Nat.card Q = 2 → (conjs Q).ncard = 3)
    ∧ (∀ Q : Subgroup S3, Nat.card Q = 3 → Q.Normal) := by
  have s0 : (sr 0 * sr 0 : DihedralGroup 4) = 1 := by decide
  have s2 : (sr 2 * sr 2 : DihedralGroup 4) = 1 := by decide
  have hne : Subgroup.zpowers (sr 0 : DihedralGroup 4) ≠ Subgroup.zpowers (sr 2) := by
    intro h
    have := zp_inj s2 (by decide) h
    revert this; decide
  have hconj : ∀ g : DihedralGroup 4, g * sr 0 * g⁻¹ = sr 0 ∨ g * sr 0 * g⁻¹ = sr 2 := by decide
  have hcj : conjs (Subgroup.zpowers (sr 0 : DihedralGroup 4))
      = {Subgroup.zpowers (sr 0), Subgroup.zpowers (sr 2)} := by
    rw [conjs_zpowers]
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨g, rfl⟩
      rcases hconj g with h | h <;> simp only [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro R (rfl | h)
      · exact ⟨1, by simp⟩
      · rw [Set.mem_singleton_iff] at h
        subst h
        refine ⟨r 1, ?_⟩
        show Subgroup.zpowers (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = _
        rw [show (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = sr 2 by decide]
  have h2 : (conjs (Subgroup.zpowers (sr 0 : DihedralGroup 4))).ncard = 2 := by
    rw [hcj, Set.ncard_pair hne]
  have hQ : IsPGroup 2 (Subgroup.zpowers (sr 0 : DihedralGroup 4)) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_eq_prime (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q Q'
    refine ⟨hQ, by decide, by decide, hcj, hne, h2, by decide, ?_, by decide, by decide, ?_, ?_⟩
    · intro g hg R hR
      rw [hcj] at hR
      have key : ∀ g t : DihedralGroup 4, (g = 1 ∨ g = sr 0) → (t = sr 0 ∨ t = sr 2) →
          g * t * g⁻¹ = t := by decide
      have hg' := (mem_zp _ s0 g).mp hg
      have : ∀ t : DihedralGroup 4, (t = sr 0 ∨ t = sr 2) →
          (Subgroup.zpowers t).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers t := by
        intro t ht
        rw [MonoidHom.map_zpowers]
        congr 1
        exact key g t hg' ht
      rcases hR with rfl | h
      · exact this _ (Or.inl rfl)
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact this _ (Or.inr rfl)
    · ext z
      constructor
      · rintro ⟨q, hq, q', hq', rfl⟩
        rcases (mem_zp _ s0 q).mp hq with rfl | rfl <;>
          rcases (mem_zp _ s2 q').mp hq' with rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inr (Or.inr (Or.inl (by decide)))
        · exact Or.inr (Or.inl (by decide))
        · exact Or.inr (Or.inr (Or.inr (show _ = _ by decide)))
      · have m1 : (1 : DihedralGroup 4) ∈ Q := one_mem _
        have m1' : (1 : DihedralGroup 4) ∈ Q' := one_mem _
        have m0 : (sr 0 : DihedralGroup 4) ∈ Q := Subgroup.mem_zpowers _
        have m2 : (sr 2 : DihedralGroup 4) ∈ Q' := Subgroup.mem_zpowers _
        rintro (rfl | rfl | rfl | h)
        · exact ⟨1, m1, 1, m1', one_mul _⟩
        · exact ⟨sr 0, m0, 1, m1', mul_one _⟩
        · exact ⟨1, m1, sr 2, m2, one_mul _⟩
        · rw [Set.mem_singleton_iff] at h
          subst h
          exact ⟨sr 0, m0, sr 2, m2, by decide⟩
    · rw [Set.ncard_eq_toFinset_card']
      decide
  · intro h
    have := h 2 (DihedralGroup 4) _ Nat.prime_two hQ
    rw [h2] at this
    revert this; decide
  · intro p G _ _ Q h8 hp hPQ
    haveI := Fact.mk hp
    by_cases hc : ∀ a b : G, a * b = b * a
    · rw [conjs_card_of_comm hc]
    have h6 : Nat.card G = 6 := by
      rcases (show Nat.card G ≤ 5 ∨ Nat.card G = 6 ∨ Nat.card G = 7 by omega) with h | h | h
      · exact absurd (comm_of_card_le_five G h) hc
      · exact h
      · exact absurd (comm_of_card_seven G h) hc
    obtain ⟨k, hk⟩ := hPQ.exists_card_eq
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : Q = ⊥ := Subgroup.card_eq_one.mp (by simpa using hk)
      subst this
      rw [conjs_card_of_normal]
    have hQd : p ^ k ∣ 6 := by rw [← hk, ← h6]; exact Q.card_subgroup_dvd_card
    have hpd : p ∣ 6 := (dvd_pow_self p hk0.ne').trans hQd
    have hnd : ¬ p ∣ Q.index := by
      intro hi
      have h1 := Q.card_mul_index
      rw [hk, h6] at h1
      have h2 : p ^ (k + 1) ∣ 6 := by
        rw [← h1, pow_succ]; exact mul_dvd_mul_left _ hi
      have h3 : p * p ∣ 6 := by
        rw [← sq]; exact (pow_dvd_pow p (by omega)).trans h2
      have h4 : p ≤ 6 := Nat.le_of_dvd (by norm_num) hpd
      have h5 := hp.two_le
      interval_cases p <;> omega
    exact conjs_of_sylow (hPQ.toSylow hnd)
  · intro Q hQc
    haveI := Fact.mk Nat.prime_two
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := Q) 2 (by rw [hQc])
    have ht' : orderOf (t : S3) = 2 := by rw [Subgroup.orderOf_coe, ht]
    have hQt : Q = Subgroup.zpowers (t : S3) := by
      symm
      refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr t.2) ?_
      rw [Nat.card_zpowers, ht', hQc]
    have htt : (t : S3) * t = 1 := by rw [← sq, ← ht']; exact pow_orderOf_eq_one _
    have ht1 : (t : S3) ≠ 1 := by
      intro e; rw [e, orderOf_one] at ht'; omega
    rw [hQt, conjs_zpowers]
    have inv3 : ∀ u : S3, u * u = 1 → u ≠ 1 → ∀ v : S3, v * v = 1 → v ≠ 1 →
        ∃ g : S3, g * u * g⁻¹ = v := by decide
    have set3 : Set.range (fun g : S3 => Subgroup.zpowers (g * (t : S3) * g⁻¹))
        = Subgroup.zpowers '' {u : S3 | u * u = 1 ∧ u ≠ 1} := by
      have cj : ∀ g u : S3, u * u = 1 → u ≠ 1 →
          (g * u * g⁻¹) * (g * u * g⁻¹) = 1 ∧ g * u * g⁻¹ ≠ 1 := by decide
      apply Set.eq_of_subset_of_subset
      · rintro _ ⟨g, rfl⟩
        exact ⟨_, cj g _ htt ht1, rfl⟩
      · rintro _ ⟨u, ⟨hu, hu1⟩, rfl⟩
        obtain ⟨g, hg⟩ := inv3 _ htt ht1 u hu hu1
        exact ⟨g, by simp only [hg]⟩
    rw [set3, Set.InjOn.ncard_image]
    · rw [Set.ncard_eq_toFinset_card']
      decide
    · intro u hu v hv h
      exact zp_inj hv.1 hu.2 h
  · intro Q hQc
    refine Subgroup.normal_of_index_eq_two ?_
    have := Q.card_mul_index
    rw [hQc, show Nat.card S3 = 6 by rw [Nat.card_eq_fintype_card]; rfl] at this
    omega

/-! ## Averaging over classes -/

/-- One representative of each conjugacy class. -/
def IsReps {G : Type*} [Group G] (R : Finset G) : Prop :=
  ∀ g : G, ∃! h, h ∈ R ∧ IsConj g h

/-- tech.count-two-ways.false-average-over-classes.witness -/
theorem average_over_classes_witness :
    (let R : Finset S3 := {1, Equiv.swap 0 1, z3}
     IsReps R ∧ R.card = 3
     ∧ Nat.card (MulAction.fixedBy (Fin 3) (1 : S3)) = 3
     ∧ Nat.card (MulAction.fixedBy (Fin 3) (Equiv.swap (0 : Fin 3) 1 : S3)) = 1
     ∧ Nat.card (MulAction.fixedBy (Fin 3) z3) = 0
     ∧ (∑ g ∈ R, (Nat.card (MulAction.fixedBy (Fin 3) g) : ℚ)) / R.card = 4 / 3
     ∧ (¬ ∃ n : ℤ, (n : ℚ) = 4 / 3)
     ∧ Nat.card (MulAction.orbitRel.Quotient S3 (Fin 3)) = 1
     ∧ (∑ g : S3, Nat.card (MulAction.fixedBy (Fin 3) g)) = 3 + 3 * 1 + 2 * 0
     ∧ (3 + 3 * 1 + 2 * 0 : ℚ) / 6 = 1)
    ∧ ¬ (∀ (G X : Type) [Group G] [Finite G] [MulAction G X] [Finite X] (R : Finset G), IsReps R →
          (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ)
            = (∑ g ∈ R, (Nat.card (MulAction.fixedBy X g) : ℚ)) / R.card)
    ∧ (∀ (G X : Type*) [CommGroup G] [Finite G] [MulAction G X] [Finite X] (R : Finset G),
          IsReps R → (Nat.card (MulAction.orbitRel.Quotient G X) : ℚ)
            = (∑ g ∈ R, (Nat.card (MulAction.fixedBy X g) : ℚ)) / R.card)
    ∧ (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ u v : G, u * v = v * u) := by
  have card_fixed : ∀ g : S3, Nat.card (MulAction.fixedBy (Fin 3) g)
      = (Finset.univ.filter (fun x : Fin 3 => g x = x)).card := by
    intro g
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun x => by simp [MulAction.mem_fixedBy, Equiv.Perm.smul_def])
  have c1 : Nat.card (MulAction.fixedBy (Fin 3) (1 : S3)) = 3 := by
    rw [card_fixed]; decide
  have c2 : Nat.card (MulAction.fixedBy (Fin 3) (Equiv.swap (0 : Fin 3) 1 : S3)) = 1 := by
    rw [card_fixed]; decide
  have c3 : Nat.card (MulAction.fixedBy (Fin 3) z3) = 0 := by
    rw [card_fixed]; decide
  have reps : IsReps ({1, Equiv.swap 0 1, z3} : Finset S3) := by
    have key : ∀ g : S3, ∃! h, h ∈ ({1, Equiv.swap 0 1, z3} : Finset S3)
        ∧ ∃ c : S3, c * g * c⁻¹ = h := by
      unfold ExistsUnique; decide
    intro g
    simpa only [isConj_iff] using key g
  have hR : ({1, Equiv.swap 0 1, z3} : Finset S3).card = 3 := by decide
  have avg : (∑ g ∈ ({1, Equiv.swap 0 1, z3} : Finset S3),
      (Nat.card (MulAction.fixedBy (Fin 3) g) : ℚ))
      / ({1, Equiv.swap 0 1, z3} : Finset S3).card = 4 / 3 := by
    rw [hR, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      c1, c2, c3]
    norm_num
  have orb : Nat.card (MulAction.orbitRel.Quotient S3 (Fin 3)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk'' 0⟩⟩
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    apply Quotient.sound'
    exact ⟨Equiv.swap a b, Equiv.swap_apply_right a b⟩
  have nint : ¬ ∃ n : ℤ, (n : ℚ) = 4 / 3 := by
    rintro ⟨n, hn⟩
    have h1 : (3 : ℚ) * n = 4 := by rw [hn]; norm_num
    have h2 : (3 : ℤ) * n = 4 := by exact_mod_cast h1
    omega
  refine ⟨⟨reps, hR, c1, c2, c3, avg, nint, orb, ?_, by norm_num⟩, ?_, ?_,
    fun G _ _ h => comm_of_card_le_five G (by omega)⟩
  · simp only [card_fixed]; decide
  · intro h
    have := h S3 (Fin 3) _ reps
    rw [avg, orb] at this
    norm_num at this
  · intro G X _ _ _ _ R hR'
    haveI := Fintype.ofFinite G
    haveI := Fintype.ofFinite X
    classical
    have hRu : R = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro g
      obtain ⟨h, ⟨hm, hc⟩, -⟩ := hR' g
      rwa [isConj_iff_eq.mp hc]
    have B := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
    rw [hRu, Finset.card_univ]
    have hpos : (Fintype.card G : ℚ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [eq_div_iff hpos]
    simp only [Nat.card_eq_fintype_card]
    exact_mod_cast B.symm

/-! ## The unitriangular group over Z/9 -/

@[ext] structure U where
  a : ZMod 9
  b : ZMod 9
  z : ZMod 9
deriving DecidableEq

instance : Group U where
  mul u v := ⟨u.a + v.a, u.b + v.b, u.z + v.z + u.a * v.b⟩
  one := ⟨0, 0, 0⟩
  inv u := ⟨-u.a, -u.b, -u.z + u.a * u.b⟩
  mul_assoc u v w := by
    ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · show (u.z + v.z + u.a * v.b) + w.z + (u.a + v.a) * w.b
        = u.z + (v.z + w.z + v.a * w.b) + u.a * (v.b + w.b)
      ring
  one_mul u := by
    ext
    · exact zero_add _
    · exact zero_add _
    · show 0 + u.z + 0 * u.b = u.z
      ring
  mul_one u := by
    ext
    · exact add_zero _
    · exact add_zero _
    · show u.z + 0 + u.a * 0 = u.z
      ring
  inv_mul_cancel u := by
    ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · show (-u.z + u.a * u.b) + u.z + (-u.a) * u.b = 0
      ring

lemma U_mul (u v : U) : u * v = ⟨u.a + v.a, u.b + v.b, u.z + v.z + u.a * v.b⟩ := rfl
lemma U_one : (1 : U) = ⟨0, 0, 0⟩ := rfl

def eU : U ≃ ZMod 9 × ZMod 9 × ZMod 9 where
  toFun u := (u.a, u.b, u.z)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite U := Finite.of_equiv _ eU.symm

def mat (u : U) : Matrix (Fin 3) (Fin 3) (ZMod 9) := !![1, u.a, u.z; 0, 1, u.b; 0, 0, 1]

lemma U_pow (u : U) (n : ℕ) :
    u ^ n = ⟨n * u.a, n * u.b, n * u.z + u.a * u.b * (n.choose 2 : ℕ)⟩ := by
  induction n with
  | zero => simp [U_one]
  | succ n ih =>
      have hc : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [pow_succ, ih, U_mul, hc]
      ext <;> simp <;> ring

/-- The lower bound `p ^ 6` for any witness. -/
lemma lower_bound (p : ℕ) (hp : p.Prime) (hodd : Odd p) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hc : ∀ u v g : G, g * ⁅u, v⁆ = ⁅u, v⁆ * g)
    (x y : G) (hxy : (x * y) ^ p ≠ x ^ p * y ^ p) : p ^ 6 ≤ Nat.card G := by
  haveI := Fact.mk hp
  set c := ⁅x, y⁆ with hcdef
  set m := orderOf c with hm
  have hdinv : ⁅y, x⁆ = c⁻¹ := (commutatorElement_inv x y).symm
  have hdvd : p ∣ p.choose 2 := hp.dvd_choose_self (by norm_num) (by
    have := hp.two_le
    rcases hodd with ⟨k, hk⟩; omega)
  have hcp : ¬ m ∣ p := by
    intro h
    apply hxy
    have h1 : c ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    obtain ⟨j, hj⟩ := hdvd
    rw [collect x y (hc y x), hdinv, hj, pow_mul, inv_pow, h1, inv_one, one_pow, mul_one]
  have hmp : p ^ 2 ≤ m := by
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) c
    rw [← hm] at hk
    rcases Nat.lt_or_ge k 2 with h | h
    · exfalso; apply hcp
      rw [hk]
      interval_cases k
      · simp
      · simp
    · rw [hk]; exact Nat.pow_le_pow_right hp.pos h
  have hcZ : c ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (hc x y)
  have hcomm : ∀ g : G, Commute g c := fun g => hc x y g
  have h1 : m ≤ Nat.card (Subgroup.center G) := by
    rw [hm, ← Nat.card_zpowers]
    exact Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr hcZ)
  have hxyc : x * y = c * (y * x) := by rw [hcdef, commutatorElement_def]; group
  have hi : ∀ i : ℕ, x ^ i * y = c ^ i * (y * x ^ i) := fun i =>
    pow_mul_swap y x c hcomm hxyc i
  have hj : ∀ j : ℕ, x * y ^ j = c ^ j * (y ^ j * x) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        calc x * y ^ (j + 1) = (x * y ^ j) * y := by rw [pow_succ, mul_assoc]
          _ = c ^ j * y ^ j * (x * y) := by rw [ih]; group
          _ = c ^ j * (y ^ j * c) * (y * x) := by rw [hxyc]; group
          _ = c ^ j * (c * y ^ j) * (y * x) := by rw [((hcomm y).pow_left j).eq]
          _ = c ^ (j + 1) * (y ^ (j + 1) * x) := by rw [pow_succ c, pow_succ y]; group
  set Z := Subgroup.center G with hZ
  set H := Subgroup.zpowers x ⊔ Z with hH
  have hxH : x ∈ H := Subgroup.mem_sup_left (Subgroup.mem_zpowers x)
  have hZH : Z ≤ H := le_sup_right
  have less : ∀ a b : Fin m, (a : ℕ) < b → 0 < (b : ℕ) - a ∧ ¬ m ∣ (b : ℕ) - a := by
    intro a b h
    refine ⟨by omega, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    have := b.isLt
    omega
  have h2 : m ≤ Z.relIndex H := by
    let f : Fin m → H ⧸ Z.subgroupOf H := fun i => QuotientGroup.mk (⟨x, hxH⟩ ^ (i : ℕ))
    have key : ∀ a b : Fin m, (a : ℕ) < b → f a ≠ f b := by
      intro a b h e
      obtain ⟨_, hnd⟩ := less a b h
      apply hnd
      have e' := QuotientGroup.eq.mp e
      rw [Subgroup.mem_subgroupOf] at e'
      have e'' : x ^ ((b : ℕ) - a) ∈ Z := by
        rw [pow_sub x h.le]
        have q : (x ^ (a : ℕ))⁻¹ * x ^ (b : ℕ) ∈ Z := by simpa using e'
        have r : Commute (x ^ (b : ℕ)) (x ^ (a : ℕ))⁻¹ := (Commute.pow_pow_self x _ _).inv_right
        rwa [r.eq]
      have hcom := Subgroup.mem_center_iff.mp e'' y
      have := hi ((b : ℕ) - a)
      rw [← hcom] at this
      exact orderOf_dvd_of_pow_eq_one (mul_eq_right.mp this.symm)
    have inj : Function.Injective f := by
      intro a b e
      rcases lt_trichotomy (a : ℕ) b with h | h | h
      · exact absurd e (key a b h)
      · exact Fin.ext h
      · exact absurd e.symm (key b a h)
    have := Nat.card_le_card_of_injective f inj
    rw [Nat.card_fin] at this
    exact this
  have h3 : m ≤ H.index := by
    let f : Fin m → G ⧸ H := fun i => QuotientGroup.mk (y ^ (i : ℕ))
    have key : ∀ a b : Fin m, (a : ℕ) < b → f a ≠ f b := by
      intro a b h e
      obtain ⟨_, hnd⟩ := less a b h
      apply hnd
      have e' := QuotientGroup.eq.mp e
      rw [← pow_sub y h.le |>.trans ((Commute.pow_pow_self y _ _).inv_right.eq)] at e'
      obtain ⟨s, hs, w, hw, hsw⟩ := Subgroup.mem_sup_of_normal_right.mp e'
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
      have hxs : Commute x (x ^ i * w) :=
        (Commute.self_zpow x i).mul_right (Subgroup.mem_center_iff.mp hw x)
      have := hj ((b : ℕ) - a)
      rw [← hsw] at this
      rw [hxs.eq] at this
      exact orderOf_dvd_of_pow_eq_one (mul_eq_right.mp this.symm)
    have inj : Function.Injective f := by
      intro a b e
      rcases lt_trichotomy (a : ℕ) b with h | h | h
      · exact absurd e (key a b h)
      · exact Fin.ext h
      · exact absurd e.symm (key b a h)
    have := Nat.card_le_card_of_injective f inj
    rw [Nat.card_fin] at this
    exact this
  have h4 : Nat.card Z * (Z.relIndex H * H.index) = Nat.card G := by
    rw [Subgroup.relIndex_mul_index hZH, Z.card_mul_index]
  calc p ^ 6 = p ^ 2 * (p ^ 2 * p ^ 2) := by ring
    _ ≤ Nat.card Z * (Z.relIndex H * H.index) :=
        Nat.mul_le_mul (hmp.trans h1) (Nat.mul_le_mul (hmp.trans h2) (hmp.trans h3))
    _ = Nat.card G := h4

/-- tech.compute-with-central-commutators.false-odd-p-without-exponent-p.witness -/
theorem odd_p_witness :
    (Function.Injective mat ∧ (∀ u v : U, mat (u * v) = mat u * mat v)
      ∧ (∀ M : Matrix (Fin 3) (Fin 3) (ZMod 9), (∃ u, mat u = M) ↔
          (∀ i, M i i = 1) ∧ (∀ i j, j < i → M i j = 0)))
    ∧ Nat.card U = 729 ∧ IsPGroup 3 U
    ∧ (∀ u v : U, ⁅u, v⁆ = ⟨0, 0, u.a * v.b - v.a * u.b⟩)
    ∧ (∀ u v g : U, g * ⁅u, v⁆ = ⁅u, v⁆ * g)
    ∧ (∀ g : U, g ∈ Subgroup.center U ↔ g.a = 0 ∧ g.b = 0)
    ∧ (let X : U := ⟨1, 0, 0⟩
       let Y : U := ⟨0, 1, 0⟩
       ⁅X, Y⁆ = ⟨0, 0, 1⟩ ∧ orderOf ⁅X, Y⁆ = 9 ∧ (X * Y) ^ 3 = ⟨3, 3, 6⟩
         ∧ X ^ 3 * Y ^ 3 = ⟨3, 3, 0⟩ ∧ (X * Y) ^ 3 ≠ X ^ 3 * Y ^ 3)
    ∧ (∀ (u : U) (n : ℕ), u ^ n = ⟨n * u.a, n * u.b, n * u.z + u.a * u.b * (n * (n - 1) / 2 : ℕ)⟩)
    ∧ (∀ u : U, u ^ 9 = 1)
    ∧ ¬ (∀ (p : ℕ) (G : Type) [Group G] [Finite G], p.Prime → Odd p → IsPGroup p G →
          (∀ u v g : G, g * ⁅u, v⁆ = ⁅u, v⁆ * g) → ∀ u v : G, (u * v) ^ p = u ^ p * v ^ p)
    ∧ (∀ (p : ℕ) (G : Type*) [Group G] [Finite G], p.Prime → Odd p → IsPGroup p G →
          (∀ u v g : G, g * ⁅u, v⁆ = ⁅u, v⁆ * g) → (∃ u v : G, (u * v) ^ p ≠ u ^ p * v ^ p) →
          p ^ 6 ≤ Nat.card G ∧ 729 ≤ Nat.card G) := by
  have hcomm : ∀ u v : U, ⁅u, v⁆ = ⟨0, 0, u.a * v.b - v.a * u.b⟩ := by
    intro u v
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, U_mul, U_mul, U_mul]
    ext <;> simp <;> ring
  have hcent : ∀ (w : ZMod 9) (g : U), g * ⟨0, 0, w⟩ = ⟨0, 0, w⟩ * g := by
    intro w g
    rw [U_mul, U_mul]
    ext <;> simp [add_comm]
  have hcard : Nat.card U = 729 := by
    rw [Nat.card_congr eU]
    simp
  have h3 : IsPGroup 3 U := IsPGroup.of_card (n := 6) (by rw [hcard]; norm_num)
  have hc : ∀ u v g : U, g * ⁅u, v⁆ = ⁅u, v⁆ * g := by
    intro u v g
    rw [hcomm]
    exact hcent _ g
  have h1 : ((⟨1, 0, 0⟩ : U) * ⟨0, 1, 0⟩) ^ 3 = ⟨3, 3, 6⟩ := by decide
  have h2 : (⟨1, 0, 0⟩ : U) ^ 3 * (⟨0, 1, 0⟩ : U) ^ 3 = ⟨3, 3, 0⟩ := by decide
  have h12 : (⟨3, 3, 6⟩ : U) ≠ ⟨3, 3, 0⟩ := by decide
  have hne : ((⟨1, 0, 0⟩ : U) * ⟨0, 1, 0⟩) ^ 3 ≠ (⟨1, 0, 0⟩ : U) ^ 3 * (⟨0, 1, 0⟩ : U) ^ 3 := by
    rw [h1, h2]; exact h12
  refine ⟨⟨?_, ?_, ?_⟩, hcard, h3, hcomm, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    ext
    · simpa [mat] using congrFun (congrFun h 0) 1
    · simpa [mat] using congrFun (congrFun h 1) 2
    · simpa [mat] using congrFun (congrFun h 0) 2
  · intro u v
    rw [U_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro M
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun i => ?_, fun i j h => ?_⟩
      · fin_cases i <;> simp [mat]
      · fin_cases i <;> fin_cases j <;> first
          | exact absurd h (by decide)
          | simp [mat]
    · rintro ⟨hd, hl⟩
      refine ⟨⟨M 0 1, M 1 2, M 0 2⟩, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> first
        | exact (hd _).symm
        | exact (hl _ _ (by decide)).symm
        | rfl
  · intro g
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      have hX := congrArg U.z (h ⟨1, 0, 0⟩)
      have hY := congrArg U.z (h ⟨0, 1, 0⟩)
      simp [U_mul] at hX hY
      refine ⟨?_, ?_⟩
      · exact hY
      · have : g.b = 0 := by
          have e : g.z + g.b = g.z := by simpa [add_comm] using hX
          simpa using e
        exact this
    · rintro ⟨ha, hb⟩ x
      have : g = ⟨0, 0, g.z⟩ := by ext <;> simp [ha, hb]
      rw [this]
      exact hcent _ x
  · intro X Y
    have e : ⁅X, Y⁆ = ⟨0, 0, 1⟩ := by
      rw [hcomm]; decide
    refine ⟨e, ?_, h1, h2, hne⟩
    rw [e]
    have : orderOf (⟨0, 0, 1⟩ : U) = 3 ^ (1 + 1) :=
      orderOf_eq_prime_pow (by decide) (by decide)
    simpa using this
  · intro u n
    rw [U_pow, Nat.choose_two_right]
  · intro u
    rw [U_pow, show Nat.choose 9 2 = 9 * 4 by decide]
    have h9 : (9 : ZMod 9) = 0 := by decide
    have h36 : ((9 * 4 : ℕ) : ZMod 9) = 0 := by decide
    rw [h36]
    ext <;> simp [U_one, h9]
  · intro h
    exact hne (h 3 U Nat.prime_three (by decide) h3 hc _ _)
  · intro p G _ _ hp hodd hG hc' ⟨u, v, huv⟩
    have hb := lower_bound p hp hodd G hG hc' u v huv
    refine ⟨hb, le_trans ?_ hb⟩
    have : 3 ≤ p := by
      have := hp.two_le
      rcases hodd with ⟨k, hk⟩; omega
    calc 729 = 3 ^ 6 := by norm_num
      _ ≤ p ^ 6 := Nat.pow_le_pow_left this 6

end Arche.Lessons.Sol.L8.B38
