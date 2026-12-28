import Mathlib
import Arche.Lessons.Nilpotent.SchmidtMinimalNonNilpotent
import Arche.Lessons.Nilpotent.DihedralLowerSeries

/-! Worked solutions of exercises on finite nilpotent groups. -/

namespace Arche.Lessons.Sol.L6.B23

open Subgroup
open scoped commutatorElement

/-! ## 10 -/

/-- x.grp.nilpotent.finite-characterisation.10.solution -/
theorem ex10 :
    (∀ (G : Type*) [Group G] [Finite G], (∀ M : Subgroup G, IsCoatom M → M.Normal) →
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal) ∧
    ((alternatingGroup (Fin 4)).Normal ∧
      Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4) := by
  constructor
  · intro G _ _ h p _ P
    by_contra hP
    have hN : normalizer ((P : Subgroup G) : Set G) ≠ ⊤ := fun e =>
      hP (normalizer_eq_top_iff.1 e)
    obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hN
    have := h M hM
    have hPM : (P : Subgroup G) ≤ M := le_normalizer.trans hle
    apply hM.1
    rw [eq_top_iff]
    intro g _
    let Q : Sylow p M := P.subtype hPM
    have hgPM : ((g • P : Sylow p G) : Subgroup G) ≤ M := by
      intro x hx
      rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
      have := this.conj_mem _ (hPM hx) g
      simpa [MulAut.smul_def, mul_assoc] using this
    obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M Q ((g • P).subtype hgPM)
    have hm' : ((m : G) • P : Sylow p G) = g • P := by
      apply Sylow.subtype_injective (P := (m : G) • P) (Q := g • P)
        (hP := Sylow.smul_le hPM m) (hQ := hgPM)
      rw [← hm]; exact (Sylow.smul_subtype hPM m).symm
    have hmg : (m : G)⁻¹ * g ∈ normalizer ((P : Subgroup G) : Set G) := by
      exact Sylow.smul_eq_iff_mem_normalizer.1 (by rw [mul_smul, ← hm', inv_smul_smul])
    have := M.mul_mem m.2 (hle hmg)
    rwa [mul_inv_cancel_left] at this
  · refine ⟨inferInstance, ?_⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hc : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    obtain ⟨P⟩ : Nonempty (Sylow 3 (alternatingGroup (Fin 4))) := inferInstance
    have hPc : Nat.card P = 3 := by
      rw [P.card_eq_multiplicity, hc]
      have : (12 : ℕ).factorization 3 = 1 := by
        rw [show (12 : ℕ) = 3 ^ 1 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_three,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
        simp
      rw [this, pow_one]
    have hidx : (P : Subgroup (alternatingGroup (Fin 4))).index = 4 := by
      have := (P : Subgroup (alternatingGroup (Fin 4))).card_mul_index
      rw [hc, show Nat.card ((P : Subgroup (alternatingGroup (Fin 4)))) = 3 from hPc] at this
      omega
    have hd := P.card_dvd_index
    have hm := card_sylow_modEq_one 3 (alternatingGroup (Fin 4))
    rw [hidx] at hd
    have h1 : Nat.card (Sylow 3 (alternatingGroup (Fin 4))) ≠ 1 := by
      intro h1
      have hsub : Subsingleton (Sylow 3 (alternatingGroup (Fin 4))) :=
        (Nat.card_eq_one_iff_unique.1 h1).1
      have key : ∀ x y : alternatingGroup (Fin 4), x ^ 3 = 1 → y ^ 3 = 1 → (x * y) ^ 3 = 1 := by
        have mem : ∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x ∈ (P : Subgroup _) := by
          intro x hx
          have : IsPGroup 3 (zpowers x) := by
            rintro ⟨y, hy⟩
            refine ⟨1, Subtype.ext ?_⟩
            obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hy
            show (x ^ k) ^ (3 ^ 1) = 1
            rw [pow_one, ← zpow_natCast (x ^ k), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx,
              one_zpow]
          obtain ⟨Q, hQ⟩ := this.exists_le_sylow
          rw [Subsingleton.elim P Q]
          exact hQ (mem_zpowers x)
        intro x y hx hy
        have h := _root_.pow_card_eq_one' (G := (P : Subgroup (alternatingGroup (Fin 4))))
          (x := ⟨x * y, mul_mem (mem x hx) (mem y hy)⟩)
        rw [show Nat.card (P : Subgroup (alternatingGroup (Fin 4))) = 3 from hPc] at h
        exact congrArg Subtype.val h
      revert key
      decide
    have hle := Nat.le_of_dvd (by norm_num) hd
    have : ∀ n, n ∣ 4 → n % 3 = 1 % 3 → n ≠ 1 → n = 4 := by
      intro n hn h3 h1
      have := Nat.le_of_dvd (by norm_num) hn
      interval_cases n <;> omega
    exact this _ hd hm h1

/-! ## 11 -/

/-- x.grp.nilpotent.finite-characterisation.11.solution -/
theorem ex11 :
    (∃ x : Multiplicative (ZMod 3) × DihedralGroup 4, orderOf x = 12) ∧
    ∀ x : Multiplicative (ZMod 3) × DihedralGroup 4, orderOf x = 12 →
      let y : Multiplicative (ZMod 3) × DihedralGroup 4 := (x.1, 1)
      let z : Multiplicative (ZMod 3) × DihedralGroup 4 := (1, x.2)
      x = y * z ∧ orderOf y = 3 ∧ orderOf z = 4 ∧
      (∀ u : ℤ, (y ^ u = 1 ∧ z ^ u = z) ↔ u % 12 = 9) ∧ z = x ^ (9 : ℤ) := by
  have d3 : ∀ a : Multiplicative (ZMod 3), a ^ 3 = 1 := by decide
  have d4 : ∀ b : DihedralGroup 4, b ^ 4 = 1 := by decide
  constructor
  · refine ⟨(Multiplicative.ofAdd 1, DihedralGroup.r 1), ?_⟩
    rw [Prod.orderOf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, DihedralGroup.orderOf_r_one]
    decide
  · intro x hx y z
    have hxyz : x = y * z := by ext <;> simp [y, z]
    have hy : orderOf y = orderOf x.1 := by
      show orderOf (x.1, (1 : DihedralGroup 4)) = _
      rw [Prod.orderOf]; simp
    have hz : orderOf z = orderOf x.2 := by
      show orderOf ((1 : Multiplicative (ZMod 3)), x.2) = _
      rw [Prod.orderOf]; simp
    have h1 : orderOf x.1 ∣ 3 := orderOf_dvd_of_pow_eq_one (d3 _)
    have h2 : orderOf x.2 ∣ 4 := orderOf_dvd_of_pow_eq_one (d4 _)
    have h12 : Nat.lcm (orderOf x.1) (orderOf x.2) = 12 := by rw [← Prod.orderOf]; exact hx
    have key : orderOf x.1 = 3 ∧ orderOf x.2 = 4 := by
      have a := Nat.le_of_dvd (by norm_num) h1
      have b := Nat.le_of_dvd (by norm_num) h2
      generalize orderOf x.1 = m at *
      generalize orderOf x.2 = n at *
      interval_cases m <;> interval_cases n <;> simp_all (config := {decide := true})
    have oy : orderOf y = 3 := hy.trans key.1
    have oz : orderOf z = 4 := hz.trans key.2
    have main : ∀ u : ℤ, (y ^ u = 1 ∧ z ^ u = z) ↔ u % 12 = 9 := by
      intro u
      have e : z ^ u = z ↔ z ^ (u - 1) = 1 := by
        rw [zpow_sub_one, mul_inv_eq_one]
      rw [e, ← orderOf_dvd_iff_zpow_eq_one, ← orderOf_dvd_iff_zpow_eq_one, oy, oz]
      push_cast
      omega
    refine ⟨hxyz, oy, oz, main, ?_⟩
    have h9 := (main 9).2 (by norm_num)
    have hc : Commute y z := by
      show y * z = z * y
      ext <;> simp [y, z]
    conv_rhs => rw [hxyz]
    rw [hc.mul_zpow, h9.1, h9.2, one_mul]

/-! ## 12 -/

/-- x.grp.nilpotent.finite-characterisation.12.solution -/
theorem ex12 :
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal]
      [Group.IsNilpotent H] [Group.IsNilpotent K], (Nat.card H).Coprime (Nat.card K) →
      (H ⊔ K).Normal ∧ Group.IsNilpotent (H ⊔ K : Subgroup G) ∧
        H ⊓ K = ⊥ ∧ Nonempty (H × K ≃* (H ⊔ K : Subgroup G))) ∧
    (∀ (G : Type*) [Group G] (N M : Subgroup G) [N.Normal] [M.Normal]
      [Group.IsNilpotent (G ⧸ N)] [Group.IsNilpotent (G ⧸ M)],
      Group.IsNilpotent (G ⧸ (N ⊓ M))) := by
  constructor
  · intro G _ _ H K _ _ _ _ hco
    have hbot : H ⊓ K = ⊥ := by
      rw [← Subgroup.card_eq_one]
      exact Nat.eq_one_of_dvd_coprimes hco (card_dvd_of_le inf_le_left)
        (card_dvd_of_le inf_le_right)
    have hcomm : ∀ (h : H) (k : K), Commute (h : G) (k : G) := fun h k =>
      commute_of_normal_of_disjoint H K inferInstance inferInstance
        (disjoint_iff.2 hbot) _ _ h.2 k.2
    let f : H × K →* G := H.subtype.noncommCoprod K.subtype hcomm
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      rintro ⟨h, k⟩ he
      have he' : (h : G) * k = 1 := he
      have hhk : (h : G) ∈ H ⊓ K := by
        refine ⟨h.2, ?_⟩
        rw [eq_inv_of_mul_eq_one_left he']; exact K.inv_mem k.2
      rw [hbot, mem_bot] at hhk
      rw [hhk, one_mul] at he'
      exact Prod.ext (Subtype.ext hhk) (Subtype.ext he')
    have hr : f.range = H ⊔ K := by
      apply le_antisymm
      · rintro _ ⟨⟨h, k⟩, rfl⟩
        exact mul_mem (Subgroup.mem_sup_left h.2) (Subgroup.mem_sup_right k.2)
      · refine sup_le (fun x hx => ⟨(⟨x, hx⟩, 1), ?_⟩) (fun x hx => ⟨(1, ⟨x, hx⟩), ?_⟩)
        · show x * 1 = x
          rw [mul_one]
        · show 1 * x = x
          rw [one_mul]
    let e : H × K ≃* (H ⊔ K : Subgroup G) :=
      (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hr)
    exact ⟨sup_normal H K, Group.nilpotent_of_mulEquiv e, hbot, ⟨e⟩⟩
  · intro G _ N M _ _ _ _
    let f : G →* (G ⧸ N) × (G ⧸ M) := (QuotientGroup.mk' N).prod (QuotientGroup.mk' M)
    have hk : f.ker = N ⊓ M := by
      simp [f, MonoidHom.ker_prod]
    have : Group.IsNilpotent (G ⧸ f.ker) :=
      Group.nilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivRange f).symm
    exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq hk)

/-! ## 13 -/

universe u

theorem nil_of_quot_upper (G : Type u) [Group G] (i : ℕ)
    (h : Group.IsNilpotent (G ⧸ upperCentralSeries G i)) : Group.IsNilpotent G := by
  obtain ⟨n, hn⟩ := nilpotent_iff_lowerCentralSeries.1 h
  have h1 : (⊤ : Subgroup G).lowerCentralSeries n ≤ upperCentralSeries G i := by
    intro x hx
    have hx' : QuotientGroup.mk' (upperCentralSeries G i) x ∈
        (⊤ : Subgroup (G ⧸ upperCentralSeries G i)).lowerCentralSeries n := by
      have hm : (⊤ : Subgroup G).map (QuotientGroup.mk' (upperCentralSeries G i)) = ⊤ :=
        map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
      rw [← hm, ← Subgroup.map_lowerCentralSeries]
      exact mem_map_of_mem _ hx
    rw [hn, mem_bot] at hx'
    exact (QuotientGroup.eq_one_iff x).1 hx'
  have h2 : ∀ k, k ≤ i → (⊤ : Subgroup G).lowerCentralSeries (n + k) ≤ upperCentralSeries G (i - k) := by
    intro k
    induction k with
    | zero => intro _; simpa using h1
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [show i - k = (i - (k + 1)) + 1 by omega] at ih'
      show ⁅(⊤ : Subgroup G).lowerCentralSeries (n + k), (⊤ : Subgroup G)⁆ ≤ _
      rw [commutator_le]
      intro x hx y _
      exact (mem_upperCentralSeries_succ_iff.1 (ih' hx)) y
  refine nilpotent_iff_lowerCentralSeries.2 ⟨n + i, ?_⟩
  have := h2 i le_rfl
  rwa [Nat.sub_self, upperCentralSeries_zero, le_bot_iff] at this

/-- x.grp.nilpotent.finite-characterisation.13.solution -/
theorem ex13 :
    (∀ (G : Type u) [Group G] [Finite G], Group.IsNilpotent (G ⧸ center G) →
      (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (P : Subgroup G).Normal) ∧ Group.IsNilpotent G) ∧
    (∀ (G : Type u) [Group G] (i : ℕ), Group.IsNilpotent (G ⧸ upperCentralSeries G i) →
      Group.IsNilpotent G) ∧
    (∀ (G : Type u) [Group G], Group.IsNilpotent (G ⧸ center G) → Group.IsNilpotent G) := by
  have c : ∀ (G : Type u) [Group G], Group.IsNilpotent (G ⧸ center G) → Group.IsNilpotent G := by
    intro G _ h
    have := h
    exact Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' (center G))
      (by rw [QuotientGroup.ker_mk'])
  refine ⟨fun G _ _ h => ?_, fun G _ i h => nil_of_quot_upper G i h, c⟩
  have hG := c G h
  refine ⟨fun p _ P => ?_, hG⟩
  have T : Group.IsNilpotent G ↔ ∀ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G),
      (P : Subgroup G).Normal := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 4
  exact T.1 hG p inferInstance P

/-! ## 14 -/

/-- x.grp.nilpotent.finite-characterisation.14.solution -/
theorem ex14 :
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G],
      (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) → IsCyclic G) ∧
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G],
      (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsMulCommutative P) → IsMulCommutative G) ∧
    ((∀ (p : ℕ) [Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin 3))), IsCyclic P) ∧
      ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro G _ _ _ h
    have : IsZGroup G := ⟨fun p hp P => by
      have : Fact p.Prime := ⟨hp⟩
      exact h p P⟩
    infer_instance
  · intro G _ _ hn h
    obtain ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 5).1 hn
    refine ⟨⟨fun a b => ?_⟩⟩
    apply e.symm.injective
    rw [map_mul, map_mul]
    funext p P
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have := h p P
    exact this.is_comm.comm _ _
  · intro p _ P
    have : IsZGroup (Equiv.Perm (Fin 3)) := IsZGroup.of_squarefree (by
      rw [Nat.card_eq_fintype_card, show Fintype.card (Equiv.Perm (Fin 3)) = 2 * 3 by decide]
      rw [Nat.squarefree_mul (by norm_num)]
      exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩)
    infer_instance

/-! ## 15 -/

@[ext] structure Heis where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Fintype

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, x.a * x.b - x.c⟩⟩

instance : Group Heis :=
  Group.ofLeftAxioms
    (fun x y z => by
      refine Heis.ext ?_ ?_ ?_
      · show x.a + y.a + z.a = x.a + (y.a + z.a); ring
      · show x.b + y.b + z.b = x.b + (y.b + z.b); ring
      · show x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b
          = x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
        ring)
    (fun x => by
      refine Heis.ext ?_ ?_ ?_
      · show 0 + x.a = x.a; ring
      · show 0 + x.b = x.b; ring
      · show 0 + x.c + 0 * x.b = x.c; ring)
    (fun x => by
      refine Heis.ext ?_ ?_ ?_
      · show -x.a + x.a = 0; ring
      · show -x.b + x.b = 0; ring
      · show x.a * x.b - x.c + x.c + -x.a * x.b = 0; ring)

/-- The matrix of an element of `Heis`. -/
def mat (x : Heis) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, x.a, x.c; 0, 1, x.b; 0, 0, 1]

theorem mat_mul (x y : Heis) : mat (x * y) = mat x * mat y := by
  have h : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `Heis` is the group of upper unitriangular matrices over the field of three elements. -/
theorem mat_spec : Function.Injective mat ∧
    ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 3),
      (∀ i, M i i = 1) → (∀ i j, j < i → M i j = 0) → ∃ x, mat x = M := by
  constructor
  · intro x y h
    exact Heis.ext (congrFun (congrFun h 0) 1) (congrFun (congrFun h 1) 2)
      (congrFun (congrFun h 0) 2)
  · intro M h1 h0
    refine ⟨⟨M 0 1, M 1 2, M 0 2⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat, h1, h0]

def corner : Subgroup Heis where
  carrier := {x | x.a = 0 ∧ x.b = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun {x y} hx hy =>
    ⟨show x.a + y.a = 0 by rw [hx.1, hy.1, add_zero],
      show x.b + y.b = 0 by rw [hx.2, hy.2, add_zero]⟩
  inv_mem' := fun {x} hx =>
    ⟨show -x.a = 0 by rw [hx.1, neg_zero], show -x.b = 0 by rw [hx.2, neg_zero]⟩

instance : DecidablePred (· ∈ corner) := fun x =>
  inferInstanceAs (Decidable (x.a = 0 ∧ x.b = 0))

theorem card_corner : Nat.card corner = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem heis_lcs1 : (⊤ : Subgroup Heis).lowerCentralSeries 1 = corner := by
  have le : ⁅(⊤ : Subgroup Heis), (⊤ : Subgroup Heis)⁆ ≤ corner := by
    rw [commutator_le]
    intro g _ h _
    have key : ∀ g h : Heis, ⁅g, h⁆ ∈ corner := by
      intro g h
      rw [commutatorElement_def]
      constructor
      · show g.a + h.a + -g.a + -h.a = 0; ring
      · show g.b + h.b + -g.b + -h.b = 0; ring
    exact key g h
  have ne : ⁅(⊤ : Subgroup Heis), (⊤ : Subgroup Heis)⁆ ≠ ⊥ := by
    intro h
    have := commutator_mem_commutator (H₁ := (⊤ : Subgroup Heis)) (H₂ := ⊤)
      (mem_top (⟨1, 0, 0⟩ : Heis)) (mem_top (⟨0, 1, 0⟩ : Heis))
    rw [h, mem_bot] at this
    revert this
    decide
  show ⁅(⊤ : Subgroup Heis), (⊤ : Subgroup Heis)⁆ = corner
  apply Subgroup.eq_of_le_of_card_ge le
  rw [card_corner]
  have hd := card_dvd_of_le le
  rw [card_corner] at hd
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
  · exact absurd (Subgroup.card_eq_one.1 h) ne
  · omega

theorem heis_lcs2 : (⊤ : Subgroup Heis).lowerCentralSeries 2 = ⊥ := by
  show ⁅(⊤ : Subgroup Heis).lowerCentralSeries 1, (⊤ : Subgroup Heis)⁆ = ⊥
  rw [heis_lcs1, eq_bot_iff, commutator_le]
  intro g hg h _
  have key : ∀ g h : Heis, g.a = 0 → g.b = 0 → ⁅g, h⁆ = 1 := by decide
  rw [mem_bot]
  exact key g h hg.1 hg.2

theorem d16_lcs (i : ℕ) (h : 1 ≤ i) : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries i
    = zpowers (DihedralGroup.r ((-2 : ZMod 8) ^ i)) := by
  have hr : ∀ x : DihedralGroup 8, x ∈ zpowers (DihedralGroup.r 1 : DihedralGroup 8) ↔
      ∃ k : ZMod 8, x = DihedralGroup.r k := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
      exact ⟨k, DihedralGroup.r_one_zpow k⟩
    · rintro ⟨k, rfl⟩
      refine mem_zpowers_iff.2 ⟨(k.val : ℤ), ?_⟩
      rw [DihedralGroup.r_one_zpow]
      simp
  have hs : DihedralGroup.sr 0 ∉ zpowers (DihedralGroup.r 1 : DihedralGroup 8) := by
    rw [hr]; rintro ⟨k, hk⟩; cases hk
  have hi : (zpowers (DihedralGroup.r 1 : DihedralGroup 8)).index = 2 := by
    have := (zpowers (DihedralGroup.r 1 : DihedralGroup 8)).card_mul_index
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one, DihedralGroup.nat_card] at this
    omega
  have hu : (DihedralGroup.sr 0 : DihedralGroup 8)⁻¹ * DihedralGroup.r 1 * DihedralGroup.sr 0
      = DihedralGroup.r 1 ^ (-1 : ℤ) := by
    rw [zpow_neg_one]; decide
  have := Nilpotent.DihedralLowerSeries.gamma_eq hi hs hu (i := i + 1) (by omega)
  have e : Nilpotent.DihedralLowerSeries.B (DihedralGroup.r 1 : DihedralGroup 8) (-1) (i + 1)
      = zpowers (DihedralGroup.r ((-2 : ZMod 8) ^ i)) := by
    unfold Nilpotent.DihedralLowerSeries.B
    rw [DihedralGroup.r_one_zpow]
    congr 2
    push_cast
    norm_num
  rw [← e, ← this]
  rfl

/-- x.grp.nilpotent.finite-characterisation.15.solution -/
theorem ex15 :
    let G := DihedralGroup 8 × Heis
    Nat.card G = 432 ∧
    Nat.card ((⊤ : Subgroup G).lowerCentralSeries 1) = 12 ∧
    Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2 ∧
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ ∧
    (∃ _ : Group.IsNilpotent G, Group.nilpotencyClass G = 3) ∧
    Subgroup.derivedSeries G 1 ≠ ⊥ ∧ Subgroup.derivedSeries G 2 = ⊥ := by
  intro G
  have c1 : Nat.card G = 432 := by
    rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_eq_fintype_card (α := Heis),
      show Fintype.card Heis = 27 by decide]
  have hprod : ∀ (H : Subgroup (DihedralGroup 8)) (K : Subgroup Heis),
      Nat.card (H.prod K) = Nat.card H * Nat.card K := by
    intro H K
    rw [Nat.card_congr (Subgroup.prodEquiv H K).toEquiv, Nat.card_prod]
  have l : ∀ n, (⊤ : Subgroup G).lowerCentralSeries n
      = ((⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries n).prod
        ((⊤ : Subgroup Heis).lowerCentralSeries n) := fun n =>
    Subgroup.top_lowerCentralSeries_prod n
  have d1 : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 1
      = zpowers (DihedralGroup.r 6) := by
    rw [d16_lcs 1 le_rfl]; rfl
  have d2 : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 2
      = zpowers (DihedralGroup.r 4) := by
    rw [d16_lcs 2 (by norm_num)]; rfl
  have d3 : (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥ := by
    rw [d16_lcs 3 (by norm_num), zpowers_eq_bot]; rfl
  have o6 : orderOf (DihedralGroup.r 6 : DihedralGroup 8) = 4 := by
    rw [DihedralGroup.orderOf_r]; decide
  have o4 : orderOf (DihedralGroup.r 4 : DihedralGroup 8) = 2 := by
    rw [DihedralGroup.orderOf_r]; decide
  have c2 : Nat.card ((⊤ : Subgroup G).lowerCentralSeries 1) = 12 := by
    rw [l, hprod, d1, heis_lcs1, Nat.card_zpowers, o6, card_corner]
  have c3 : Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2 := by
    rw [l, hprod, d2, heis_lcs2, Nat.card_zpowers, o4, Subgroup.card_bot]
  have heis3 : (⊤ : Subgroup Heis).lowerCentralSeries 3 = ⊥ := by
    show ⁅(⊤ : Subgroup Heis).lowerCentralSeries 2, (⊤ : Subgroup Heis)⁆ = ⊥
    rw [heis_lcs2, commutator_bot_left]
  have c4 : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
    rw [l, d3, heis3, bot_prod_bot]
  have hn : Group.IsNilpotent G := nilpotent_iff_lowerCentralSeries.2 ⟨3, c4⟩
  have hclass : Group.nilpotencyClass G = 3 := by
    apply le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 c4)
    by_contra h
    have := lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (show Group.nilpotencyClass G ≤ 2 by omega)
    rw [this, Subgroup.card_bot] at c3
    omega
  have e1 : Subgroup.derivedSeries G 1 = (⊤ : Subgroup G).lowerCentralSeries 1 := rfl
  refine ⟨c1, c2, c3, c4, ⟨hn, hclass⟩, ?_, ?_⟩
  · intro h
    rw [e1] at h
    rw [h, Subgroup.card_bot] at c2
    omega
  · show ⁅Subgroup.derivedSeries G 1, Subgroup.derivedSeries G 1⁆ = ⊥
    rw [e1, l, d1, heis_lcs1, eq_bot_iff, commutator_le]
    intro x hx y hy
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    obtain ⟨hx1, hx2⟩ := mem_prod.1 hx
    obtain ⟨hy1, hy2⟩ := mem_prod.1 hy
    refine Prod.ext ?_ ?_
    · obtain ⟨m, hm⟩ := mem_zpowers_iff.1 hx1
      obtain ⟨n, hn'⟩ := mem_zpowers_iff.1 hy1
      show x.1 * y.1 = y.1 * x.1
      rw [← hm, ← hn']
      exact (Commute.refl (DihedralGroup.r 6 : DihedralGroup 8)).zpow_zpow m n
    · have key : ∀ g h : Heis, g.a = 0 → g.b = 0 → g * h = h * g := by decide
      exact key _ _ hx2.1 hx2.2

/-! ## 16 -/

/-- Minimal non-nilpotent. -/
def Minimal (G : Type*) [Group G] : Prop :=
  ¬ Group.IsNilpotent G ∧ ∀ H : Subgroup G, H ≠ ⊤ → Group.IsNilpotent H

theorem commute_sylows {G : Type*} [Group G] [Finite G] {p q a b : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hG : Nat.card G = p ^ a * q ^ b)
    (hgen : ∀ x y : G, x ^ p ^ a = 1 → y ^ q ^ b = 1 → ¬ Commute x y → closure {x, y} = ⊤)
    (H : Subgroup G) (hH : H ≠ ⊤) (P : Sylow p H) (Q : Sylow q H) : (P : Subgroup H).Normal := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have cop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have ord : ∀ (r c d s : ℕ), r.Prime → r.Coprime s → Nat.card G = r ^ c * s ^ d →
      ∀ (R : Subgroup H), IsPGroup r R → ∀ x ∈ R, (x : G) ^ r ^ c = 1 := by
    intro r c d s hr hrs hc R hR x hx
    obtain ⟨k, hk⟩ := hR ⟨x, hx⟩
    have h1 : (x : G) ^ r ^ k = 1 := by
      have := congrArg (fun z : R => ((z : H) : G)) hk
      simpa using this
    have h2 : orderOf (x : G) ∣ r ^ k := orderOf_dvd_of_pow_eq_one h1
    have h3 : orderOf (x : G) ∣ r ^ c * s ^ d := hc ▸ orderOf_dvd_natCard _
    have h4 : (orderOf (x : G)).Coprime (s ^ d) :=
      Nat.Coprime.coprime_dvd_left h2 (Nat.Coprime.pow k d hrs)
    exact orderOf_dvd_iff_pow_eq_one.1 (h4.dvd_of_dvd_mul_right h3)
  have hc : ∀ x ∈ (P : Subgroup H), ∀ y ∈ (Q : Subgroup H), Commute x y := by
    intro x hx y hy
    have hx' := ord p a b q hp cop hG _ P.isPGroup' x hx
    have hy' := ord q b a p hq cop.symm (by rw [hG, mul_comm]) _ Q.isPGroup' y hy
    by_contra h
    have h' : ¬ Commute (x : G) (y : G) := fun c => h (Subtype.ext c)
    have := hgen _ _ hx' hy' h'
    apply hH
    rw [eq_top_iff, ← this, closure_le]
    rintro z (rfl | rfl)
    · exact x.2
    · exact y.2
  have hsup : (P : Subgroup H) ⊔ (Q : Subgroup H) = ⊤ := by
    rw [← Subgroup.index_eq_one]
    have h1 : ¬ p ∣ ((P : Subgroup H) ⊔ Q).index := fun h =>
      P.not_dvd_index (h.trans (index_dvd_of_le le_sup_left))
    have h2 : ¬ q ∣ ((P : Subgroup H) ⊔ Q).index := fun h =>
      Q.not_dvd_index (h.trans (index_dvd_of_le le_sup_right))
    have h3 : ((P : Subgroup H) ⊔ Q).index ∣ p ^ a * q ^ b :=
      hG ▸ (index_dvd_card _).trans (card_subgroup_dvd_card H)
    have c1 := Nat.Coprime.pow_right a (hp.coprime_iff_not_dvd.2 h1).symm
    have c2 := Nat.Coprime.pow_right b (hq.coprime_iff_not_dvd.2 h2).symm
    exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right c1 c2) h3
  rw [← normalizer_eq_top_iff, eq_top_iff, ← hsup]
  refine sup_le le_normalizer (fun y hy => ?_)
  apply Subgroup.centralizer_le_normalizer
  rw [mem_centralizer_iff]
  intro x hx
  exact hc x hx y hy

theorem minimal_of {G : Type*} [Group G] [Finite G] {p q a b : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (hG : Nat.card G = p ^ a * q ^ b) (x0 y0 : G) (h1 : x0 ^ p ^ a = 1)
    (h2 : y0 ^ q ^ b = 1) (hnc : ¬ Commute x0 y0)
    (hgen : ∀ x y : G, x ^ p ^ a = 1 → y ^ q ^ b = 1 → ¬ Commute x y → closure {x, y} = ⊤) :
    Minimal G := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have cop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  refine ⟨fun h => hnc ?_, fun H hH => ?_⟩
  · exact Group.IsNilpotent.commute_of_orderOf_coprime
      (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one h1)
        (Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h2) (cop.pow a b)))
  · have T : Group.IsNilpotent H ↔ ∀ (r : ℕ) (_ : Fact r.Prime) (P : Sylow r H),
        (P : Subgroup H).Normal := (Group.isNilpotent_of_finite_tfae (G := H)).out 1 4
    refine T.2 (fun r hr P => ?_)
    by_cases h1 : r = p
    · subst h1
      obtain ⟨Q⟩ : Nonempty (Sylow q H) := inferInstance
      exact commute_sylows hpq hG hgen H hH P Q
    by_cases h2 : r = q
    · subst h2
      obtain ⟨Q⟩ : Nonempty (Sylow p H) := inferInstance
      refine commute_sylows (p := r) (q := p) (a := b) (b := a) h1 (by rw [hG, mul_comm]) ?_ H hH P Q
      intro x y hx hy h
      rw [Set.pair_comm]
      exact hgen y x hy hx (fun c => h c.symm)
    have : (P : Subgroup H) = ⊥ := by
      rw [← Subgroup.card_eq_one]
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup'
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [hk, h0, pow_zero]
      have h3 : r ∣ p ^ a * q ^ b := by
        rw [← hG]
        refine dvd_trans ?_ (card_subgroup_dvd_card H)
        refine dvd_trans ?_ (card_subgroup_dvd_card (P : Subgroup H))
        rw [hk]; exact dvd_pow_self r h0.ne'
      rcases (Nat.Prime.dvd_mul hr.out).1 h3 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr.out hp).1 (hr.out.dvd_of_dvd_pow h)) h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr.out hq).1 (hr.out.dvd_of_dvd_pow h)) h2
    rw [this]; infer_instance

/-- What the table records for one group: minimal non-nilpotent, of order `p^a q^b`, with a normal
Sylow `p`-subgroup `N`, and `n` cyclic, non-normal Sylow `q`-subgroups whose `q`-th powers are central. -/
def Row (G : Type*) [Group G] (p a q b n : ℕ) (Φ : Subgroup G → Prop) : Prop :=
  Minimal G ∧ Nat.card G = p ^ a * q ^ b ∧
  (∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ a ∧ (∀ P : Sylow p G, (P : Subgroup G) = N) ∧ Φ N) ∧
  (∀ Q : Sylow q G, IsCyclic Q ∧ Nat.card Q = q ^ b ∧ ¬ (Q : Subgroup G).Normal ∧
    ∀ x ∈ (Q : Subgroup G), x ^ q ∈ center G) ∧
  Nat.card (Sylow q G) = n

theorem row_of {G : Type*} [Group G] [Fintype G] [DecidableEq G] (p a q b n : ℕ)
    [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (hG : Fintype.card G = p ^ a * q ^ b)
    (x0 y0 : G) (h1 : x0 ^ p ^ a = 1) (h2 : y0 ^ q ^ b = 1) (hnc : x0 * y0 ≠ y0 * x0)
    (hgen : ∀ x y : G, x ^ p ^ a = 1 → y ^ q ^ b = 1 → x * y ≠ y * x →
      y ^ q ^ (b - 1) ≠ 1 ∧ p ^ (a - 1) < [1, x, x * x, x * x * x, y * x * y⁻¹].toFinset.card)
    (hmul : ∀ x y : G, x ^ p ^ a = 1 → y ^ p ^ a = 1 → (x * y) ^ p ^ a = 1)
    (hcard : (Finset.univ.filter (fun x : G => x ^ p ^ a = 1)).card = p ^ a)
    (g : G) (hg : g ^ q ^ b = 1) (hg' : g ^ q ^ (b - 1) ≠ 1) (hb : 0 < b)
    (hc : ∀ x : G, x ^ q ^ b = 1 → ∀ y : G, y * x ^ q = x ^ q * y)
    (hn : ∀ m, m ∣ p ^ a → m % q = 1 → m ≠ 1 → m = n)
    (Φ : Subgroup G → Prop) (hΦ : ∀ N : Subgroup G, (∀ x, x ∈ N ↔ x ^ p ^ a = 1) → Φ N) :
    Row G p a q b n Φ := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have cop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hG' : Nat.card G = p ^ a * q ^ b := by rw [Nat.card_eq_fintype_card, hG]
  let N : Subgroup G :=
    { carrier := {x | x ^ p ^ a = 1}
      one_mem' := one_pow _
      mul_mem' := fun hx hy => hmul _ _ hx hy
      inv_mem' := fun {x} (hx : x ^ p ^ a = 1) => show x⁻¹ ^ p ^ a = 1 by rw [inv_pow, hx, inv_one] }
  have hN : ∀ x, x ∈ N ↔ x ^ p ^ a = 1 := fun x => Iff.rfl
  have hNn : N.Normal := by
    refine ⟨fun x hx y => ?_⟩
    show (y * x * y⁻¹) ^ p ^ a = 1
    rw [conj_pow, (hN x).1 hx, mul_one, mul_inv_cancel]
  have hNc : Nat.card N = p ^ a := by
    have : DecidablePred (· ∈ N) := fun x => decidable_of_iff _ (hN x).symm
    rw [Nat.card_eq_fintype_card, ← hcard]
    exact Fintype.card_of_subtype _ (fun x => by simp [hN])
  have hm : Minimal G := by
    refine minimal_of hpq hG' x0 y0 h1 h2 hnc (fun x y hx hy h => ?_)
    obtain ⟨hy', hcount⟩ := hgen x y hx hy h
    set H : Subgroup G := closure {x, y} with hH
    have xH : x ∈ H := subset_closure (by simp)
    have yH : y ∈ H := subset_closure (by simp)
    have zN : y * x * y⁻¹ ∈ N := hNn.conj_mem x ((hN x).2 hx) y
    have zH : y * x * y⁻¹ ∈ H := mul_mem (mul_mem yH xH) (inv_mem yH)
    have xN : x ∈ N := (hN x).2 hx
    have mem : ∀ w ∈ [1, x, x * x, x * x * x, y * x * y⁻¹], w ∈ H ⊓ N := by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact ⟨xH, xN⟩
      · exact ⟨mul_mem xH xH, mul_mem xN xN⟩
      · exact ⟨mul_mem (mul_mem xH xH) xH, mul_mem (mul_mem xN xN) xN⟩
      · exact ⟨zH, zN⟩
    have hbig : p ^ (a - 1) < Nat.card (H ⊓ N : Subgroup G) := by
      refine hcount.trans_le ?_
      classical
      rw [Nat.card_eq_fintype_card]
      refine le_of_le_of_eq (Finset.card_le_card (t := Finset.univ.filter (· ∈ H ⊓ N))
        (fun w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, mem w (List.mem_toFinset.1 hw)⟩)) ?_
      exact (Fintype.card_subtype _).symm
    have hNH : N ≤ H := by
      have hd := card_dvd_of_le (inf_le_right : H ⊓ N ≤ N)
      rw [hNc] at hd
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).1 hd
      have hka : k = a := by
        by_contra hne
        rw [e] at hbig
        exact (Nat.pow_le_pow_right hp.pos (show k ≤ a - 1 by omega)).not_gt hbig
      have : H ⊓ N = N := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [e, hka, hNc])
      rw [← this]; exact inf_le_left
    have hoy : orderOf y = q ^ b := by
      have hb' : b - 1 + 1 = b := Nat.sub_add_cancel hb
      have := orderOf_eq_prime_pow (p := q) (n := b - 1) hy' (by rwa [hb'])
      rwa [hb'] at this
    apply Subgroup.eq_top_of_le_card
    have d1 : p ^ a ∣ Nat.card H := hNc ▸ card_dvd_of_le hNH
    have d2 : q ^ b ∣ Nat.card H := hoy ▸ Subgroup.orderOf_dvd_natCard H yH
    rw [hG']
    exact Nat.le_of_dvd Nat.card_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (cop.pow a b) d1 d2)
  have sylc : ∀ (r s c d : ℕ) [Fact r.Prime], r.Coprime s → Nat.card G = r ^ c * s ^ d →
      ∀ P : Sylow r G, Nat.card P = r ^ c := by
    intro r s c d _ hrs hcard' P
    have hr : r.Prime := Fact.out
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup'
    have hk1 : r ^ k ∣ r ^ c := by
      refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow k d hrs) ?_
      rw [← hcard', ← hk]; exact card_subgroup_dvd_card _
    have hk2 : r ^ c ∣ r ^ k := by
      refine Nat.Coprime.dvd_of_dvd_mul_right (k := r ^ c) (n := (P : Subgroup G).index)
        (Nat.Coprime.pow_left c (hr.coprime_iff_not_dvd.2 P.not_dvd_index)) ?_
      rw [← hk, (P : Subgroup G).card_mul_index, hcard']
      exact dvd_mul_right _ _
    rw [hk]; exact Nat.dvd_antisymm hk1 hk2
  have hPN : ∀ P : Sylow p G, (P : Subgroup G) = N := by
    intro P
    have hP := sylc p q a b cop hG' P
    refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) (by rw [hNc]; exact hP.ge)
    have h := _root_.pow_card_eq_one' (G := (P : Subgroup G)) (x := ⟨x, hx⟩)
    rw [show Nat.card (P : Subgroup G) = p ^ a from hP] at h
    exact (hN x).2 (congrArg Subtype.val h)
  have hQc : ∀ Q : Sylow q G, Nat.card Q = q ^ b :=
    sylc q p b a cop.symm (by rw [hG', mul_comm])
  have hQnn : ∀ Q : Sylow q G, ¬ (Q : Subgroup G).Normal := by
    intro Q hQ
    apply hm.1
    have T : Group.IsNilpotent G ↔ ∀ (r : ℕ) (_ : Fact r.Prime) (P : Sylow r G),
        (P : Subgroup G).Normal := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 4
    refine T.2 (fun r hr P => ?_)
    by_cases h1 : r = p
    · subst h1; rw [hPN P]; exact hNn
    by_cases h2 : r = q
    · subst h2
      have := Sylow.unique_of_normal Q hQ
      rw [Subsingleton.elim P Q]; exact hQ
    have : (P : Subgroup G) = ⊥ := by
      rw [← Subgroup.card_eq_one]
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup'
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [hk, h0, pow_zero]
      have h3 : r ∣ p ^ a * q ^ b := by
        rw [← hG']
        refine dvd_trans ?_ (card_subgroup_dvd_card (P : Subgroup G))
        rw [hk]; exact dvd_pow_self r h0.ne'
      rcases (Nat.Prime.dvd_mul hr.out).1 h3 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr.out hp).1 (hr.out.dvd_of_dvd_pow h)) h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr.out hq).1 (hr.out.dvd_of_dvd_pow h)) h2
    rw [this]; infer_instance
  have ho : orderOf g = q ^ b := by
    have := orderOf_eq_prime_pow (p := q) (n := b - 1) hg' (by rwa [Nat.sub_add_cancel hb])
    rwa [Nat.sub_add_cancel hb] at this
  have hQcyc : ∀ Q : Sylow q G, IsCyclic Q := by
    intro Q
    have hz : Nat.card (zpowers g) = q ^ (Nat.card G).factorization q := by
      obtain ⟨R⟩ : Nonempty (Sylow q G) := inferInstance
      rw [← R.card_eq_multiplicity, hQc R, Nat.card_zpowers, ho]
    obtain ⟨c, hc'⟩ := MulAction.exists_smul_eq G (Sylow.ofCard (zpowers g) hz) Q
    have : IsCyclic (Sylow.ofCard (zpowers g) hz) :=
      inferInstanceAs (IsCyclic (zpowers g))
    exact isCyclic_of_surjective _
      (Sylow.equivSMul (Sylow.ofCard (zpowers g) hz) c |>.trans
        (MulEquiv.subgroupCongr (by rw [← hc']))).surjective
  refine ⟨hm, hG', ⟨N, hNn, hNc, hPN, hΦ N hN⟩, fun Q => ⟨hQcyc Q, hQc Q, hQnn Q, ?_⟩, ?_⟩
  · intro x hx
    have h := _root_.pow_card_eq_one' (G := (Q : Subgroup G)) (x := ⟨x, hx⟩)
    rw [show Nat.card (Q : Subgroup G) = q ^ b from hQc Q] at h
    rw [mem_center_iff]
    exact hc x (congrArg Subtype.val h)
  · obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
    have hidx : (Q : Subgroup G).index = p ^ a := by
      have h := (Q : Subgroup G).card_mul_index
      rw [show Nat.card (Q : Subgroup G) = q ^ b from hQc Q, hG', mul_comm (p ^ a)] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos b) h
    have hd := Q.card_dvd_index
    rw [hidx] at hd
    refine hn _ hd ?_ ?_
    · have := card_sylow_modEq_one q G
      rw [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] at this
      exact this
    · intro h
      have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.1 h).1
      exact hQnn Q (Sylow.normal_of_subsingleton Q)

/-- The semidirect product of `ZMod m` by `ZMod n`, a generator acting by multiplication by `k`. -/
@[ext] structure Met (m n : ℕ) (k : ZMod m) where
  x : ZMod m
  y : ZMod n
  deriving DecidableEq

namespace Met

variable {m n : ℕ} {k : ZMod m}

instance [NeZero m] [NeZero n] : Fintype (Met m n k) :=
  Fintype.ofEquiv (ZMod m × ZMod n)
    ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.x, a.y), fun _ => rfl, fun _ => rfl⟩

instance : Mul (Met m n k) := ⟨fun a b => ⟨a.x + k ^ a.y.val * b.x, a.y + b.y⟩⟩
instance : One (Met m n k) := ⟨⟨0, 0⟩⟩
instance : Inv (Met m n k) := ⟨fun a => ⟨-(k ^ (-a.y).val * a.x), -a.y⟩⟩

instance [NeZero n] [h : Fact (k ^ n = 1)] : Group (Met m n k) := by
  have add : ∀ u v : ZMod n, k ^ (u + v).val = k ^ u.val * k ^ v.val := by
    intro u v
    rw [ZMod.val_add, ← pow_eq_pow_mod _ h.out, pow_add]
  refine Group.ofLeftAxioms (fun a b c => ?_) (fun a => ?_) (fun a => ?_)
  · refine Met.ext ?_ (add_assoc _ _ _)
    show a.x + k ^ a.y.val * b.x + k ^ (a.y + b.y).val * c.x
      = a.x + k ^ a.y.val * (b.x + k ^ b.y.val * c.x)
    rw [add]; ring
  · refine Met.ext ?_ (zero_add _)
    show 0 + k ^ (0 : ZMod n).val * a.x = a.x
    simp
  · refine Met.ext ?_ (neg_add_cancel _)
    show -(k ^ (-a.y).val * a.x) + k ^ (-a.y).val * a.x = 0
    ring

end Met

instance : Fact ((2 : ZMod 7) ^ 3 = 1) := ⟨by decide⟩
instance : Fact ((2 : ZMod 3) ^ 8 = 1) := ⟨by decide⟩
instance : Fact ((2 : ZMod 5) ^ 4 = 1) := ⟨by decide⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem uniq (N d q n : ℕ) (h : ∀ m < N + 1, m ∣ N → m % q = 1 → m ≠ 1 → m = n) (e : d = N) (h0 : 0 < N) :
    ∀ m, m ∣ d → m % q = 1 → m ≠ 1 → m = n := by
  subst e
  intro m hm
  exact h m (Nat.lt_succ_of_le (Nat.le_of_dvd h0 hm)) hm

macro "row" x0:term:max y0:term:max g:term:max N:num : tactic => `(tactic|
  (refine row_of _ _ _ _ _ (by decide) (by decide +kernel) $x0 $y0 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) $g (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
      (uniq $N _ _ _ (by decide) (by norm_num) (by norm_num)) _ ?_))

theorem cyc_of {G : Type*} [Group G] {N : Subgroup G} {c : ℕ} (g : G) (hg : g ∈ N)
    (ho : orderOf g = c) (hc : Nat.card N = c) [Finite G] : IsCyclic N := by
  refine isCyclic_of_orderOf_eq_card ⟨g, hg⟩ ?_
  rw [Subgroup.orderOf_mk, ho, hc]

/-- A normal Sylow subgroup of prime order is cyclic. -/
theorem row_cyclic {G : Type*} [Group G] {p q b n : ℕ} [Fact p.Prime]
    (h : Row G p 1 q b n (fun _ => True)) : Row G p 1 q b n (fun N => IsCyclic N) := by
  obtain ⟨h1, h2, ⟨N, hn, hc, hs, -⟩, h3, h4⟩ := h
  exact ⟨h1, h2, ⟨N, hn, hc, hs, isCyclic_of_prime_card (p := p) (by rw [hc, pow_one])⟩, h3, h4⟩

theorem rowS3 : Row (DihedralGroup 3) 3 1 2 1 3 (fun N => IsCyclic N) := by
  apply row_cyclic
  row (DihedralGroup.r 1) (DihedralGroup.sr 0) (DihedralGroup.sr 0) 3
  intros; trivial

theorem rowD5 : Row (DihedralGroup 5) 5 1 2 1 5 (fun N => IsCyclic N) := by
  apply row_cyclic
  row (DihedralGroup.r 1) (DihedralGroup.sr 0) (DihedralGroup.sr 0) 5
  intros; trivial

theorem rowD7 : Row (DihedralGroup 7) 7 1 2 1 7 (fun N => IsCyclic N) := by
  apply row_cyclic
  row (DihedralGroup.r 1) (DihedralGroup.sr 0) (DihedralGroup.sr 0) 7
  intros; trivial

theorem rowD11 : Row (DihedralGroup 11) 11 1 2 1 11 (fun N => IsCyclic N) := by
  apply row_cyclic
  row (DihedralGroup.r 1) (DihedralGroup.sr 0) (DihedralGroup.sr 0) 11
  intros; trivial

theorem rowDic3 : Row (QuaternionGroup 3) 3 1 2 2 3 (fun N => IsCyclic N) := by
  apply row_cyclic
  row (QuaternionGroup.a 2) (QuaternionGroup.xa 0) (QuaternionGroup.xa 0) 3
  intros; trivial

theorem rowDic5 : Row (QuaternionGroup 5) 5 1 2 2 5 (fun N => IsCyclic N) := by
  apply row_cyclic
  row (QuaternionGroup.a 2) (QuaternionGroup.xa 0) (QuaternionGroup.xa 0) 5
  intros; trivial

theorem row21 : Row (Met 7 3 2) 7 1 3 1 7 (fun N => IsCyclic N) := by
  apply row_cyclic
  row (⟨1, 0⟩ : Met 7 3 2) (⟨0, 1⟩ : Met 7 3 2) (⟨0, 1⟩ : Met 7 3 2) 7
  intros; trivial

theorem row24 : Row (Met 3 8 2) 3 1 2 3 3 (fun N => IsCyclic N) := by
  apply row_cyclic
  row (⟨1, 0⟩ : Met 3 8 2) (⟨0, 1⟩ : Met 3 8 2) (⟨0, 1⟩ : Met 3 8 2) 3
  intros; trivial

def v1 : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
def t1 : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

theorem rowA4 : Row (alternatingGroup (Fin 4)) 2 2 3 1 4 (fun N => ∀ x ∈ N, x ^ 2 = 1) := by
  row v1 t1 t1 4
  intro N hN x hx
  have key : ∀ x : alternatingGroup (Fin 4), x ^ 2 ^ 2 = 1 → x ^ 2 = 1 := by decide +kernel
  exact key x ((hN x).1 hx)

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
def si : SL := ⟨!![0, 2; 1, 0], by decide⟩
def sj : SL := ⟨!![1, 1; 1, 2], by decide⟩
def st : SL := ⟨!![1, 1; 0, 1], by decide⟩

theorem rowSL : Row SL 2 3 3 1 4 (fun N => (∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x) ∧
    ∃! x, x ∈ N ∧ orderOf x = 2) := by
  row si st st 8
  intro N hN
  refine ⟨⟨si, (hN _).2 (by decide +kernel), sj, (hN _).2 (by decide +kernel),
    by decide +kernel⟩, ?_⟩
  have key : ∀ x : SL, x ^ 2 = 1 → x ≠ 1 → x = si ^ 2 := by decide +kernel
  have h1 : si ^ 2 ≠ 1 := by decide +kernel
  have h2 : (si ^ 2) ^ 2 = 1 := by decide +kernel
  refine ⟨si ^ 2, ⟨(hN _).2 (by decide +kernel), orderOf_eq_prime h2 h1⟩, ?_⟩
  rintro x ⟨-, hx⟩
  have hx2 := pow_orderOf_eq_one x
  rw [hx] at hx2
  refine key x hx2 ?_
  rintro rfl
  rw [orderOf_one] at hx
  omega

/-- A group with a proper non-nilpotent subgroup is not minimal. -/
theorem not_minimal {H G : Type*} [Group H] [Group G] (f : H →* G) (hf : Function.Injective f)
    (hs : ¬ Function.Surjective f) (hH : ¬ Group.IsNilpotent H) : ¬ Minimal G := by
  intro h
  have hr : f.range ≠ ⊤ := fun e => hs (MonoidHom.range_eq_top.1 e)
  have := h.2 _ hr
  exact hH (Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hf).symm)

theorem not_surj {H G : Type*} [Fintype H] [Fintype G] (f : H → G)
    (h : Fintype.card H < Fintype.card G) : ¬ Function.Surjective f := fun hs =>
  (Fintype.card_le_of_surjective f hs).not_gt h

def dm (n k : ℕ) : DihedralGroup n → DihedralGroup (k * n)
  | .r i => .r (k * i.val)
  | .sr i => .sr (k * i.val)

def fm : DihedralGroup 5 → Met 5 4 2
  | .r i => ⟨i, 0⟩
  | .sr i => ⟨-i, 2⟩

theorem others :
    ¬ Minimal (DihedralGroup 6) ∧ ¬ Minimal (DihedralGroup 9) ∧
    ¬ Minimal (Multiplicative (ZMod 3) × DihedralGroup 3) ∧ ¬ Minimal (DihedralGroup 10) ∧
    ¬ Minimal (Met 5 4 2) ∧ ¬ Minimal (Equiv.Perm (Fin 4)) ∧
    ¬ Minimal (Multiplicative (ZMod 2) × alternatingGroup (Fin 4)) := by
  have s3 := rowS3.1.1
  have d5 := rowD5.1.1
  have a4 := rowA4.1.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let f : DihedralGroup 3 →* DihedralGroup 6 := MonoidHom.mk' (dm 3 2) (by
      show ∀ a b : DihedralGroup 3, dm 3 2 (a * b) = dm 3 2 a * dm 3 2 b
      decide +kernel)
    exact not_minimal f (show Function.Injective (dm 3 2) by decide +kernel)
      (not_surj (dm 3 2) (by decide +kernel)) s3
  · let f : DihedralGroup 3 →* DihedralGroup 9 := MonoidHom.mk' (dm 3 3) (by
      show ∀ a b : DihedralGroup 3, dm 3 3 (a * b) = dm 3 3 a * dm 3 3 b
      decide +kernel)
    exact not_minimal f (show Function.Injective (dm 3 3) by decide +kernel)
      (not_surj (dm 3 3) (by decide +kernel)) s3
  · refine not_minimal (MonoidHom.inr _ _) (fun a b h => (Prod.ext_iff.1 h).2) (fun h => ?_) s3
    obtain ⟨x, hx⟩ := h (Multiplicative.ofAdd 1, 1)
    exact absurd (Prod.ext_iff.1 hx).1
      (show (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 by decide)
  · let f : DihedralGroup 5 →* DihedralGroup 10 := MonoidHom.mk' (dm 5 2) (by
      show ∀ a b : DihedralGroup 5, dm 5 2 (a * b) = dm 5 2 a * dm 5 2 b
      decide +kernel)
    exact not_minimal f (show Function.Injective (dm 5 2) by decide +kernel)
      (not_surj (dm 5 2) (by decide +kernel)) d5
  · let f : DihedralGroup 5 →* Met 5 4 2 := MonoidHom.mk' fm (by decide +kernel)
    exact not_minimal f (show Function.Injective fm by decide +kernel)
      (not_surj fm (by decide +kernel)) d5
  · exact not_minimal (alternatingGroup (Fin 4)).subtype Subtype.val_injective
      (not_surj (fun x : alternatingGroup (Fin 4) => x.1) (by decide +kernel)) a4
  · refine not_minimal (MonoidHom.inr _ _) (fun a b h => (Prod.ext_iff.1 h).2) (fun h => ?_) a4
    obtain ⟨x, hx⟩ := h (Multiplicative.ofAdd 1, 1)
    exact absurd (Prod.ext_iff.1 hx).1
      (show (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 by decide)

def pows (g : QuaternionGroup 3) : Finset (QuaternionGroup 3) :=
  (Finset.range 12).image (g ^ ·)

theorem pows_mem (g x : QuaternionGroup 3) (h : x ∈ pows g) : x ∈ zpowers g := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
  exact pow_mem (mem_zpowers g) i

theorem dic3 :
    (∀ H : Subgroup (QuaternionGroup 3), H ≠ ⊤ → ∃ g, H = zpowers g) ∧
    (∀ g : QuaternionGroup 3, zpowers g ≠ ⊤) ∧
    (Finset.univ.image pows).val.map Finset.card = {1, 2, 3, 4, 4, 4, 6} := by
  have hc : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨fun H hH => ?_, fun g h => ?_, by decide +kernel⟩
  · rw [show (∃ g, H = zpowers g) ↔ IsCyclic H from
      (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).trans ?_ |>.symm]
    swap
    · constructor
      · rintro ⟨g, hg⟩; exact ⟨g, hg.symm⟩
      · rintro ⟨g, hg⟩; exact ⟨g, hg.symm⟩
    have hd : Nat.card H ∣ 12 := hc ▸ card_subgroup_dvd_card H
    have hne : Nat.card H ≠ 12 := fun e => hH (H.eq_top_of_card_eq (e.trans hc.symm))
    have inv1 : ∀ x y : QuaternionGroup 3, x ^ 2 = 1 → y ^ 2 = 1 → x ≠ 1 → y ≠ 1 → x = y := by
      decide +kernel
    have cen : ∀ x : QuaternionGroup 3, x ^ 2 = 1 → ∀ y, x * y = y * x := by decide +kernel
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hcases : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨
        Nat.card H = 6 := by
      generalize Nat.card H = m at *
      interval_cases m <;> omega
    rcases hcases with h | h | h | h | h
    · have := Subgroup.card_eq_one.1 h
      subst this; infer_instance
    · exact isCyclic_of_prime_card (p := 2) h
    · exact isCyclic_of_prime_card (p := 3) h
    · by_contra hcy
      have sq : ∀ x : H, x ^ 2 = 1 := by
        intro x
        have h1 : orderOf x ∣ 2 ^ 2 := by
          have := orderOf_dvd_natCard x
          rwa [h] at this
        obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
        have : k ≠ 2 := by
          rintro rfl
          exact hcy (isCyclic_of_orderOf_eq_card x (by rw [e, h]; rfl))
        refine orderOf_dvd_iff_pow_eq_one.1 ?_
        rw [e]
        exact (pow_dvd_pow 2 (show k ≤ 1 by omega)).trans (by norm_num)
      have : Nat.card H ≤ 2 := by
        classical
        obtain ⟨a, ha⟩ : ∃ a : H, a ≠ 1 := by
          have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by omega)
          exact exists_ne 1
        have : (Finset.univ : Finset H) ⊆ {1, a} := by
          intro x _
          rw [Finset.mem_insert, Finset.mem_singleton]
          refine or_iff_not_imp_left.2 (fun hx => Subtype.ext ?_)
          exact inv1 x a (congrArg Subtype.val (sq x)) (congrArg Subtype.val (sq a))
            (fun e => hx (Subtype.ext e)) (fun e => ha (Subtype.ext e))
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        exact (Finset.card_le_card this).trans Finset.card_le_two
      omega
    · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [h]; norm_num)
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [h]; norm_num)
      have hxy : Commute x y := by
        refine Subtype.ext (cen x ?_ y)
        have := pow_orderOf_eq_one x
        rw [hx] at this
        exact congrArg Subtype.val this
      refine isCyclic_of_orderOf_eq_card (x * y) ?_
      rw [hxy.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; norm_num), hx, hy, h]
  · have : ∀ g : QuaternionGroup 3, ∃ x, ∀ k < 12, g ^ k ≠ x := by decide +kernel
    obtain ⟨x, hx⟩ := this g
    have hm : x ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.2 (h ▸ mem_top x)
    obtain ⟨i, hi⟩ := hm
    have h12 : ∀ g : QuaternionGroup 3, g ^ 12 = 1 := by decide +kernel
    exact hx (i % 12) (Nat.mod_lt _ (by norm_num)) (by rw [← pow_eq_pow_mod i (h12 g)]; exact hi)

/-- x.grp.nilpotent.finite-characterisation.16.solution -/
theorem ex16 :
    (Row (DihedralGroup 3) 3 1 2 1 3 (fun N => IsCyclic N) ∧
     Row (DihedralGroup 5) 5 1 2 1 5 (fun N => IsCyclic N) ∧
     Row (alternatingGroup (Fin 4)) 2 2 3 1 4 (fun N => ∀ x ∈ N, x ^ 2 = 1) ∧
     Row (QuaternionGroup 3) 3 1 2 2 3 (fun N => IsCyclic N) ∧
     Row (DihedralGroup 7) 7 1 2 1 7 (fun N => IsCyclic N) ∧
     Row (QuaternionGroup 5) 5 1 2 2 5 (fun N => IsCyclic N) ∧
     Row (Met 7 3 2) 7 1 3 1 7 (fun N => IsCyclic N) ∧
     Row (DihedralGroup 11) 11 1 2 1 11 (fun N => IsCyclic N) ∧
     Row (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) 2 3 3 1 4
       (fun N => (∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x) ∧ ∃! x, x ∈ N ∧ orderOf x = 2) ∧
     Row (Met 3 8 2) 3 1 2 3 3 (fun N => IsCyclic N)) ∧
    ((∀ H : Subgroup (QuaternionGroup 3), H ≠ ⊤ → ∃ g, H = zpowers g) ∧
      (∀ g : QuaternionGroup 3, zpowers g ≠ ⊤) ∧
      (Finset.univ.image pows).val.map Finset.card = {1, 2, 3, 4, 4, 4, 6}) ∧
    (¬ Minimal (DihedralGroup 6) ∧ ¬ Minimal (DihedralGroup 9) ∧
      ¬ Minimal (Multiplicative (ZMod 3) × DihedralGroup 3) ∧ ¬ Minimal (DihedralGroup 10) ∧
      ¬ Minimal (Met 5 4 2) ∧ ¬ Minimal (Equiv.Perm (Fin 4)) ∧
      ¬ Minimal (Multiplicative (ZMod 2) × alternatingGroup (Fin 4))) ∧
    (∀ (G : Type u) [Group G] [Finite G], Minimal G →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.card G = p ^ a * q ^ b) ∧
        (∀ Q : Sylow q G, Q.Normal) ∧ ∀ P : Sylow p G, IsCyclic P ∧ ¬ P.Normal) ∧
    (∀ (G : Type u) [Group G] [Finite G], Minimal G →
      (∀ (A B : Type u) [Group A] [Group B] [Nontrivial A] [Nontrivial B],
        IsEmpty (G ≃* A × B)) ∧
      ∃ (p : ℕ) (_ : Fact p.Prime) (P : Sylow p G), ¬ (P : Subgroup G).Normal) ∧
    (∀ (G : Type u) [Group G], Minimal G → ∀ (N : Subgroup G) [N.Normal],
      Group.IsNilpotent (G ⧸ N) ∨ Minimal (G ⧸ N)) := by
  refine ⟨⟨rowS3, rowD5, rowA4, rowDic3, rowD7, rowDic5, row21, rowD11, rowSL, row24⟩, dic3,
    others, ?_, ?_, ?_⟩
  · intro G _ _ h
    obtain ⟨p, q, hp, hq, hpq, ho, hQ, hP, -⟩ :=
      Arche.Lessons.Nilpotent.SchmidtMinimalNonNilpotent.schmidt G h.1 h.2
    exact ⟨p, q, hp, hq, hpq, ho, hQ, hP⟩
  · intro G _ _ h
    constructor
    · intro A B _ _ _ _
      refine ⟨fun e => h.1 ?_⟩
      have nA : Group.IsNilpotent A := by
        let f : A →* G := e.symm.toMonoidHom.comp (MonoidHom.inl A B)
        have hf : Function.Injective f := fun x y hxy => (Prod.ext_iff.1 (e.symm.injective hxy)).1
        have hr : f.range ≠ ⊤ := by
          intro he
          obtain ⟨b, hb⟩ := exists_ne (1 : B)
          obtain ⟨a, ha⟩ := MonoidHom.range_eq_top.1 he (e.symm (1, b))
          exact hb (Prod.ext_iff.1 (e.symm.injective ha)).2.symm
        have := h.2 _ hr
        exact Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hf).symm
      have nB : Group.IsNilpotent B := by
        let f : B →* G := e.symm.toMonoidHom.comp (MonoidHom.inr A B)
        have hf : Function.Injective f := fun x y hxy => (Prod.ext_iff.1 (e.symm.injective hxy)).2
        have hr : f.range ≠ ⊤ := by
          intro he
          obtain ⟨a, ha⟩ := exists_ne (1 : A)
          obtain ⟨b, hb⟩ := MonoidHom.range_eq_top.1 he (e.symm (a, 1))
          exact ha (Prod.ext_iff.1 (e.symm.injective hb)).1.symm
        have := h.2 _ hr
        exact Group.nilpotent_of_mulEquiv (MonoidHom.ofInjective hf).symm
      exact Group.nilpotent_of_mulEquiv e.symm
    · by_contra hc
      apply h.1
      have T : Group.IsNilpotent G ↔ ∀ (r : ℕ) (_ : Fact r.Prime) (P : Sylow r G),
          (P : Subgroup G).Normal := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 4
      refine T.2 (fun r hr P => ?_)
      by_contra hP
      exact hc ⟨r, hr, P, hP⟩
  · intro G _ h N _
    by_cases hn : Group.IsNilpotent (G ⧸ N)
    · exact Or.inl hn
    refine Or.inr ⟨hn, fun H hH => ?_⟩
    have hc : H.comap (QuotientGroup.mk' N) ≠ ⊤ := by
      intro he
      apply hH
      rw [eq_top_iff]
      intro x _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
      exact (show g ∈ H.comap (QuotientGroup.mk' N) by rw [he]; trivial)
    have := h.2 _ hc
    exact Group.nilpotent_of_surjective ((QuotientGroup.mk' N).subgroupComap H)
      (MonoidHom.subgroupComap_surjective_of_surjective _ _ (QuotientGroup.mk'_surjective N))

/-! ## 17 -/

/-- x.grp.nilpotent.finite-characterisation.17.solution -/
theorem ex17 :
    (∀ (G : Type*) [Group G] [Finite G] (K : ℕ → Subgroup G),
      (∀ p, p.Prime → p ∣ Nat.card G →
        (K p).Normal ∧ (Nat.card (K p)).Coprime p ∧ ∃ k, (K p).index = p ^ k) →
      Group.IsNilpotent G ∧ ∀ p, p.Prime → p ∣ Nat.card G →
        (K p : Set G) = {x | (orderOf x).Coprime p}) ∧
    (∀ (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] (p : ℕ), p.Prime → p ∣ Nat.card G →
      ∃ K : Subgroup G, K.Normal ∧ (Nat.card K).Coprime p ∧ ∃ k, K.index = p ^ k) := by
  constructor
  · intro G _ _ K hK
    have mem : ∀ p, p.Prime → p ∣ Nat.card G → ∀ x : G, (orderOf x).Coprime p → x ∈ K p := by
      intro p hp hd x hx
      obtain ⟨hn, -, k, hk⟩ := hK p hp hd
      have h1 : orderOf (QuotientGroup.mk' (K p) x) ∣ p ^ k := by
        rw [← hk, Subgroup.index]; exact orderOf_dvd_natCard _
      have h2 := orderOf_map_dvd (QuotientGroup.mk' (K p)) x
      have h3 := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right k hx) h2 h1
      rw [orderOf_eq_one_iff] at h3
      exact (QuotientGroup.eq_one_iff x).1 h3
    refine ⟨?_, fun p hp hd => ?_⟩
    swap
    · ext x
      refine ⟨fun h => ?_, fun h => mem p hp hd x h⟩
      exact Nat.Coprime.coprime_dvd_left (Subgroup.orderOf_dvd_natCard (K p) h) (hK p hp hd).2.1
    have T : Group.IsNilpotent G ↔ ∀ (r : ℕ) (_ : Fact r.Prime) (P : Sylow r G),
        (P : Subgroup G).Normal := (Group.isNilpotent_of_finite_tfae (G := G)).out 1 4
    refine T.2 (fun q hq P => ?_)
    let I : Subgroup G := ⨅ p ∈ (Nat.card G).primeFactors.erase q, K p
    have hI : ∀ x, x ∈ I ↔ ∀ p ∈ (Nat.card G).primeFactors.erase q, x ∈ K p := by
      intro x; simp only [I, mem_iInf]
    have hIn : I.Normal := by
      refine ⟨fun x hx g => (hI _).2 (fun p hp => ?_)⟩
      obtain ⟨-, hp'⟩ := Finset.mem_erase.1 hp
      exact (hK p (Nat.prime_of_mem_primeFactors hp') (Nat.dvd_of_mem_primeFactors hp')).1.conj_mem
        x ((hI _).1 hx p hp) g
    have hPI : (P : Subgroup G) ≤ I := by
      intro x hx
      refine (hI _).2 (fun p hp => ?_)
      obtain ⟨hne, hp'⟩ := Finset.mem_erase.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp'
      refine mem p pp (Nat.dvd_of_mem_primeFactors hp') x ?_
      obtain ⟨k, hk⟩ := P.isPGroup' ⟨x, hx⟩
      have : orderOf x ∣ q ^ k :=
        orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hk)
      exact Nat.Coprime.coprime_dvd_left this
        (Nat.Coprime.pow_left k ((Nat.coprime_primes hq.out pp).2 (Ne.symm hne)))
    have hIp : IsPGroup q I := by
      have : ∀ r, r.Prime → r ∣ Nat.card I → r = q := by
        intro r hr hd
        by_contra hne
        have hrG : r ∣ Nat.card G := hd.trans (card_subgroup_dvd_card I)
        have hmem : r ∈ (Nat.card G).primeFactors.erase q :=
          Finset.mem_erase.2 ⟨hne, Nat.mem_primeFactors.2 ⟨hr, hrG, Nat.card_pos.ne'⟩⟩
        have hle : I ≤ K r := fun x hx => (hI _).1 hx r hmem
        have := hd.trans (card_dvd_of_le hle)
        have c := (hK r hr hrG).2.1
        exact hr.one_lt.ne' (Nat.eq_one_of_dvd_coprimes c this dvd_rfl)
      refine IsPGroup.of_card (n := (Nat.card I).primeFactorsList.length) ?_
      exact Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (fun {d} hd hdd => this d hd hdd)
    have : I = (P : Subgroup G) := P.is_maximal'.eq_of_ge hIp hPI
    rw [← this]; exact hIn
  · intro G _ _ hn p hp hd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 5).1 hn
    have hmem : p ∈ (Nat.card G).primeFactors := Nat.mem_primeFactors.2 ⟨hp, hd, Nat.card_pos.ne'⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    let f : G →* (P : Subgroup G) :=
      ((Pi.evalMonoidHom (fun Q : Sylow p G => (Q : Subgroup G)) P).comp
        (Pi.evalMonoidHom (fun r : (Nat.card G).primeFactors =>
          ∀ Q : Sylow (r : ℕ) G, (Q : Subgroup G)) ⟨p, hmem⟩)).comp e.symm.toMonoidHom
    have hf : Function.Surjective f := by
      classical
      intro x
      refine ⟨e (Pi.mulSingle (M := fun r : (Nat.card G).primeFactors =>
        ∀ Q : Sylow (r : ℕ) G, (Q : Subgroup G)) ⟨p, hmem⟩
        (Pi.mulSingle (M := fun Q : Sylow p G => (Q : Subgroup G)) P x)), ?_⟩
      simp [f]
    have hidx : f.ker.index = Nat.card P := by
      rw [index_ker, MonoidHom.range_eq_top.2 hf, Subgroup.card_top]
    have hcard : Nat.card f.ker = (P : Subgroup G).index := by
      have h1 := f.ker.card_mul_index
      rw [hidx, ← (P : Subgroup G).card_mul_index, mul_comm] at h1
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup'
    refine ⟨f.ker, inferInstance, ?_, k, hidx.trans hk⟩
    rw [hcard]
    exact (hp.coprime_iff_not_dvd.2 P.not_dvd_index).symm

end Arche.Lessons.Sol.L6.B23
