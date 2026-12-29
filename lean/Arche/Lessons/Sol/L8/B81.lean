import Mathlib

/-!
Solutions of the exercises of the lesson on splitting with a section.
-/

namespace Arche.Lessons.Sol.L8.B81

open Subgroup

/-- A complement of a normal subgroup gives a semidirect decomposition, by conjugation. -/
theorem semidirect_of_complement {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]
    (h : IsComplement' N H) :
    ∃ φ : H →* MulAut N, (∀ (k : H) (n : N), ((φ k n : N) : G) = k * n * (k : G)⁻¹) ∧
      ∃ e : N ⋊[φ] H ≃* G, ∀ p, e p = (p.left : G) * (p.right : G) := by
  let φ : H →* MulAut N := (MulAut.conjNormal (H := N)).comp H.subtype
  refine ⟨φ, fun k n => by simp [φ], ?_⟩
  let f : N ⋊[φ] H →* G := SemidirectProduct.lift N.subtype H.subtype (by
    intro g
    ext n
    simp [φ])
  have hf : ∀ p, f p = (p.left : G) * (p.right : G) := fun p => rfl
  have bij : Function.Bijective f := by
    constructor
    · intro p q hpq
      rw [hf, hf] at hpq
      have h2 := h.1 (a₁ := (⟨_, p.left.2⟩, ⟨_, p.right.2⟩))
        (a₂ := (⟨_, q.left.2⟩, ⟨_, q.right.2⟩)) hpq
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h2
      exact SemidirectProduct.ext (Subtype.ext h2.1) (Subtype.ext h2.2)
    · intro g
      obtain ⟨⟨n, k⟩, e⟩ := h.2 g
      exact ⟨⟨⟨n.1, n.2⟩, ⟨k.1, k.2⟩⟩, by rw [hf]; exact e⟩
  exact ⟨MulEquiv.ofBijective f bij, hf⟩

/-! ### Exercise 1 -/

/-- The group `ℤ² / ⟨(6,4)⟩`. -/
abbrev A1 := (ℤ × ℤ) ⧸ AddSubgroup.zmultiples ((6, 4) : ℤ × ℤ)

/-- The class of a vector. -/
abbrev cl (v : ℤ × ℤ) : A1 := QuotientAddGroup.mk v

/-- `x.tech.split-with-a-section.01.solution` -/
theorem ex01 :
    ∃ f : A1 →+ ℤ, (∀ v : ℤ × ℤ, f (cl v) = 2 * v.1 - 3 * v.2) ∧ Function.Surjective f ∧
      f.ker = AddCommGroup.torsion A1 ∧
      AddCommGroup.torsion A1 = AddSubgroup.zmultiples (cl (3, 2)) ∧
      (∀ x : A1, x ∈ AddCommGroup.torsion A1 ↔ x = 0 ∨ x = cl (3, 2)) ∧
      addOrderOf (cl (3, 2)) = 2 ∧
      Nonempty (AddCommGroup.torsion A1 ≃+ ZMod 2) ∧
      Nonempty (A1 ≃+ AddCommGroup.torsion A1 × ℤ) ∧
      Nonempty (A1 ≃+ ZMod 2 × ℤ) ∧
      (∀ x : A1, f x = 1 ↔ x = cl (2, 1) ∨ x = cl (5, 3)) ∧
      (∀ C : AddSubgroup A1, IsCompl C (AddCommGroup.torsion A1) ↔
        C = AddSubgroup.zmultiples (cl (2, 1)) ∨ C = AddSubgroup.zmultiples (cl (5, 3))) ∧
      AddSubgroup.zmultiples (cl (2, 1)) ≠ AddSubgroup.zmultiples (cl (5, 3)) ∧
      AddSubgroup.zmultiples (cl (1, 1)) = AddSubgroup.zmultiples (cl (5, 3)) ∧
      (3 * 1 - 2 * 1 = (1 : ℤ)) ∧ ((6, 4) : ℤ × ℤ) = (2 : ℤ) • ((3, 2) : ℤ × ℤ) := by
  let g : ℤ × ℤ →+ ℤ :=
    { toFun := fun v => 2 * v.1 - 3 * v.2
      map_zero' := by simp
      map_add' := fun a b => by simp; ring }
  have hg : AddSubgroup.zmultiples ((6, 4) : ℤ × ℤ) ≤ g.ker := by
    rw [AddSubgroup.zmultiples_le]; simp [g]
  let f : A1 →+ ℤ := QuotientAddGroup.lift _ g hg
  have hf : ∀ v : ℤ × ℤ, f (cl v) = 2 * v.1 - 3 * v.2 := fun v => rfl
  have cl0 : ∀ v : ℤ × ℤ, cl v = 0 ↔ ∃ k : ℤ, v.1 = 6 * k ∧ v.2 = 4 * k := by
    intro v
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp [mul_comm], by simp [mul_comm]⟩
    · rintro ⟨k, h1, h2⟩
      exact ⟨k, Prod.ext (by simp [h1, mul_comm]) (by simp [h2, mul_comm])⟩
  have cleq : ∀ v w : ℤ × ℤ, cl v = cl w ↔
      ∃ k : ℤ, v.1 - w.1 = 6 * k ∧ v.2 - w.2 = 4 * k := by
    intro v w
    rw [← sub_eq_zero]
    exact cl0 (v - w)
  have ind : ∀ x : A1, ∃ v, x = cl v := fun x => by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x; exact ⟨v, rfl⟩
  have lift : ∀ (n : ℤ) (x : A1), f x = n → x = cl (2 * n, n) ∨ x = cl (2 * n + 3, n + 2) := by
    intro n x hx
    obtain ⟨v, rfl⟩ := ind x
    rw [hf] at hx
    obtain ⟨t, ht⟩ : ∃ t, v.2 - n = 2 * t := ⟨(v.2 - n) / 2, by omega⟩
    have h1 : v.1 - 2 * n = 3 * t := by omega
    obtain ⟨s, hs | hs⟩ := Int.even_or_odd' t
    · left; rw [cleq]; exact ⟨s, by simp; omega, by simp; omega⟩
    · right; rw [cleq]; exact ⟨s, by simp; omega, by simp; omega⟩
  have two : addOrderOf (cl (3, 2)) = 2 := by
    apply addOrderOf_eq_prime
    · show cl ((2 : ℕ) • ((3, 2) : ℤ × ℤ)) = 0
      rw [cl0]; exact ⟨1, by simp, by simp⟩
    · rw [Ne, cl0]; rintro ⟨k, h1, _⟩; simp at h1; omega
  have ker0 : ∀ x : A1, f x = 0 ↔ x = 0 ∨ x = cl (3, 2) := by
    intro x
    constructor
    · intro h
      rcases lift 0 x h with h | h
      · left; rw [h]; simp only [mul_zero]; rfl
      · right; rw [h]; norm_num
    · rintro (rfl | rfl)
      · simp
      · rw [hf]; norm_num
  have tor : f.ker = AddCommGroup.torsion A1 := by
    ext x
    rw [AddMonoidHom.mem_ker]
    change f x = 0 ↔ IsOfFinAddOrder x
    constructor
    · intro h
      rcases (ker0 x).1 h with rfl | rfl
      · exact IsOfFinAddOrder.zero
      · rw [← addOrderOf_pos_iff, two]; norm_num
    · intro h
      have := f.isOfFinAddOrder h
      obtain ⟨n, hn, e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 this
      exact (smul_eq_zero.1 e).resolve_left (by omega)
  have memT : ∀ x : A1, x ∈ AddCommGroup.torsion A1 ↔ x = 0 ∨ x = cl (3, 2) := by
    intro x; rw [← tor, AddMonoidHom.mem_ker, ker0]
  have torz : AddCommGroup.torsion A1 = AddSubgroup.zmultiples (cl (3, 2)) := by
    apply le_antisymm
    · intro x hx
      rcases (memT x).1 hx with rfl | rfl
      · exact zero_mem _
      · exact AddSubgroup.mem_zmultiples _
    · rw [AddSubgroup.zmultiples_le, memT]; exact Or.inr rfl
  have surj : Function.Surjective f := by
    intro n
    refine ⟨cl (2 * n, n), ?_⟩
    rw [hf]; show 2 * (2 * n) - 3 * n = n; ring
  have eT : Nonempty (AddCommGroup.torsion A1 ≃+ ZMod 2) := by
    have hc : Nat.card (AddCommGroup.torsion A1) = 2 := by
      rw [torz, Nat.card_zmultiples, two]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsAddCyclic (AddCommGroup.torsion A1) := isAddCyclic_of_prime_card hc
    exact ⟨(zmodAddCyclicAddEquiv this).symm.trans (ZMod.ringEquivCongr hc).toAddEquiv⟩
  have compl : ∀ u : A1, f u = 1 → IsCompl (AddSubgroup.zmultiples u) (AddCommGroup.torsion A1) := by
    intro u hu
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx1
      have h0 : f (k • u) = 0 := AddMonoidHom.mem_ker.1 (tor.symm.le hx2)
      rw [map_zsmul, hu] at h0
      simp at h0
      simp [h0]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [AddSubgroup.mem_sup]
      refine ⟨f x • u, AddSubgroup.zsmul_mem_zmultiples _ _, x - f x • u, ?_, by abel⟩
      refine tor.le (AddMonoidHom.mem_ker.2 ?_)
      rw [map_sub, map_zsmul, hu]; simp
  have f21 : f (cl (2, 1)) = 1 := by rw [hf]; norm_num
  have f53 : f (cl (5, 3)) = 1 := by rw [hf]; norm_num
  have one : ∀ x : A1, f x = 1 ↔ x = cl (2, 1) ∨ x = cl (5, 3) := by
    intro x
    constructor
    · intro h
      rcases lift 1 x h with h | h
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num
    · rintro (rfl | rfl)
      exacts [f21, f53]
  have all : ∀ C : AddSubgroup A1, IsCompl C (AddCommGroup.torsion A1) ↔
      C = AddSubgroup.zmultiples (cl (2, 1)) ∨ C = AddSubgroup.zmultiples (cl (5, 3)) := by
    intro C
    constructor
    · intro hC
      have : cl (2, 1) ∈ C ⊔ AddCommGroup.torsion A1 := by rw [hC.sup_eq_top]; trivial
      obtain ⟨c, hc, t, ht, e⟩ := AddSubgroup.mem_sup.1 this
      have fc : f c = 1 := by
        have h0 : f t = 0 := AddMonoidHom.mem_ker.1 (tor.symm.le ht)
        have := congrArg f e
        rw [map_add, h0, add_zero, f21] at this
        exact this
      have eq : C = AddSubgroup.zmultiples c := by
        apply le_antisymm
        · intro x hx
          have hz : x - f x • c ∈ C ⊓ AddCommGroup.torsion A1 := by
            refine AddSubgroup.mem_inf.2 ⟨C.sub_mem hx (C.zsmul_mem hc _), ?_⟩
            refine tor.le (AddMonoidHom.mem_ker.2 ?_)
            rw [map_sub, map_zsmul, fc]; simp
          rw [hC.inf_eq_bot, AddSubgroup.mem_bot, sub_eq_zero] at hz
          rw [hz]; exact AddSubgroup.zsmul_mem_zmultiples _ _
        · rwa [AddSubgroup.zmultiples_le]
      rcases (one c).1 fc with rfl | rfl
      · exact Or.inl eq
      · exact Or.inr eq
    · rintro (rfl | rfl)
      exacts [compl _ f21, compl _ f53]
  have ne : AddSubgroup.zmultiples (cl (2, 1)) ≠ AddSubgroup.zmultiples (cl (5, 3)) := by
    intro h
    have : cl (2, 1) ∈ AddSubgroup.zmultiples (cl (5, 3)) := by
      rw [← h]; exact AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    have hk1 := congrArg f hk
    rw [map_zsmul, f53, f21] at hk1
    simp at hk1
    rw [hk1, one_zsmul, cleq] at hk
    obtain ⟨m, h1, _⟩ := hk
    simp at h1; omega
  have same : AddSubgroup.zmultiples (cl (1, 1)) = AddSubgroup.zmultiples (cl (5, 3)) := by
    have : cl (1, 1) = -cl (5, 3) := by
      show cl (1, 1) = cl (-(5, 3))
      rw [cleq]; exact ⟨1, by simp, by simp⟩
    rw [this]
    apply le_antisymm
    · rw [AddSubgroup.zmultiples_le]; exact neg_mem (AddSubgroup.mem_zmultiples _)
    · rw [AddSubgroup.zmultiples_le]
      have := neg_mem (AddSubgroup.mem_zmultiples (-cl (5, 3)))
      rwa [neg_neg] at this
  have split : Nonempty (A1 ≃+ AddCommGroup.torsion A1 × ℤ) := by
    have mem : ∀ x : A1, x - f x • cl (2, 1) ∈ AddCommGroup.torsion A1 := by
      intro x
      refine tor.le (AddMonoidHom.mem_ker.2 ?_)
      rw [map_sub, map_zsmul, f21]; simp
    refine ⟨{ toFun := fun x => (⟨_, mem x⟩, f x)
              invFun := fun p => (p.1 : A1) + p.2 • cl (2, 1)
              left_inv := fun x => by simp
              right_inv := fun p => by
                have h0 : f (p.1 : A1) = 0 := AddMonoidHom.mem_ker.1 (tor.symm.le p.1.2)
                have h1 : f ((p.1 : A1) + p.2 • cl (2, 1)) = p.2 := by
                  rw [map_add, map_zsmul, h0, f21]; simp
                refine Prod.ext (Subtype.ext ?_) h1
                simp only [h1]; abel
              map_add' := fun x y => by
                refine Prod.ext (Subtype.ext ?_) (map_add f x y)
                simp only [Prod.fst_add, AddSubgroup.coe_add, map_add, add_zsmul]; abel }⟩
  refine ⟨f, hf, surj, tor, torz, memT, two, eT, split,
    ⟨split.some.trans (AddEquiv.prodCongr eT.some (AddEquiv.refl ℤ))⟩, one, all, ne, same,
    by norm_num, by simp⟩

/-! ### Exercise 2 -/

/-- `x.tech.split-with-a-section.02.solution` -/
theorem ex02 {G : Type*} [Group G] (hG : Nat.card G = 20) :
    Nat.card (Sylow 5 G) = 1 ∧
    ∃ P H : Subgroup G, P.Normal ∧ Nat.card P = 5 ∧ Nat.card H = 4 ∧
      (∀ Q : Subgroup G, Nat.card Q = 5 → Q = P) ∧ P ⊓ H = ⊥ ∧ P ⊔ H = ⊤ ∧ IsComplement' P H ∧
      ∃ φ : H →* MulAut P, (∀ (k : H) (n : P), ((φ k n : P) : G) = k * n * (k : G)⁻¹) ∧
        Nonempty (G ≃* P ⋊[φ] H) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 5 G) := inferInstance
  obtain ⟨H⟩ : Nonempty (Sylow 2 G) := inferInstance
  have cP : Nat.card (P : Subgroup G) = 5 := by
    rw [P.card_eq_multiplicity, hG]
    have : (20 : ℕ).factorization 5 = 1 := by
      rw [show (20 : ℕ) = 5 * 4 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization_self h5.out,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rw [this, pow_one]
  have cH : Nat.card (H : Subgroup G) = 4 := by
    rw [H.card_eq_multiplicity, hG]
    have : (20 : ℕ).factorization 2 = 2 := by
      rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization_pow h2.out,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rw [this]; norm_num
  have idx : (P : Subgroup G).index = 4 := by
    have := (P : Subgroup G).card_mul_index
    rw [cP, hG] at this; omega
  have n5 : Nat.card (Sylow 5 G) = 1 := by
    have d : Nat.card (Sylow 5 G) ∣ 4 := idx ▸ P.card_dvd_index
    have m : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
    have le := Nat.le_of_dvd (by norm_num) d
    unfold Nat.ModEq at m
    omega
  have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.1 n5).1
  have nP : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  have comp : IsComplement' (P : Subgroup G) (H : Subgroup G) := by
    apply isComplement'_of_coprime
    · rw [cP, cH, hG]
    · rw [cP, cH]; decide
  obtain ⟨φ, hφ, e, _⟩ := semidirect_of_complement (P : Subgroup G) (H : Subgroup G) comp
  refine ⟨n5, P, H, nP, cP, cH, ?_, comp.disjoint.eq_bot, comp.sup_eq_top, comp,
    φ, hφ, ⟨e.symm⟩⟩
  intro Q hQ
  have hp : IsPGroup 5 Q := IsPGroup.of_card (n := 1) (by rw [hQ, pow_one])
  obtain ⟨R, hR⟩ := hp.exists_le_sylow
  have : R = P := Subsingleton.elim _ _
  subst this
  exact Subgroup.eq_of_le_of_card_ge hR (by rw [cP, hQ])

/-! ### Exercise 4 -/

/-- The relator `a b a⁻¹ b⁻¹ c d c⁻¹ d⁻¹`. -/
def rels4 : Set (FreeGroup (Fin 4)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ *
    FreeGroup.of 2 * FreeGroup.of 3 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 3)⁻¹}

/-- `x.tech.split-with-a-section.04.solution` -/
theorem ex04 :
    let a : PresentedGroup rels4 := PresentedGroup.of 0
    let b : PresentedGroup rels4 := PresentedGroup.of 1
    let c : PresentedGroup rels4 := PresentedGroup.of 2
    let d : PresentedGroup rels4 := PresentedGroup.of 3
    ∃ (φ : PresentedGroup rels4 →* FreeGroup (Fin 2)) (σ : FreeGroup (Fin 2) →* PresentedGroup rels4),
      φ a = FreeGroup.of 0 ∧ φ b = 1 ∧ φ c = FreeGroup.of 1 ∧ φ d = 1 ∧
      Function.Surjective φ ∧ σ (FreeGroup.of 0) = a ∧ σ (FreeGroup.of 1) = c ∧
      φ.comp σ = MonoidHom.id _ ∧ Function.Injective σ ∧ σ.range = closure {a, c} ∧
      (∃ e : FreeGroup (Fin 2) ≃* closure ({a, c} : Set (PresentedGroup rels4)),
        (e (FreeGroup.of 0) : PresentedGroup rels4) = a ∧
        (e (FreeGroup.of 1) : PresentedGroup rels4) = c) ∧
      φ.ker = normalClosure {b, d} ∧ φ.ker.Normal ∧ IsComplement' φ.ker (closure {a, c}) ∧
      (∃ ψ : closure ({a, c} : Set (PresentedGroup rels4)) →* MulAut φ.ker,
        Nonempty (PresentedGroup rels4 ≃* φ.ker ⋊[ψ] closure ({a, c} : Set (PresentedGroup rels4)))) := by
  intro a b c d
  let f : Fin 4 → FreeGroup (Fin 2) := ![FreeGroup.of 0, 1, FreeGroup.of 1, 1]
  have hrel : ∀ r ∈ rels4, FreeGroup.lift f r = 1 := by
    rintro r rfl
    simp [f]
  let φ : PresentedGroup rels4 →* FreeGroup (Fin 2) := PresentedGroup.toGroup hrel
  let σ : FreeGroup (Fin 2) →* PresentedGroup rels4 := FreeGroup.lift ![a, c]
  have φa : φ a = FreeGroup.of 0 := PresentedGroup.toGroup.of hrel
  have φb : φ b = 1 := PresentedGroup.toGroup.of hrel
  have φc : φ c = FreeGroup.of 1 := PresentedGroup.toGroup.of hrel
  have φd : φ d = 1 := PresentedGroup.toGroup.of hrel
  have σ0 : σ (FreeGroup.of 0) = a := by simp [σ]
  have σ1 : σ (FreeGroup.of 1) = c := by simp [σ]
  have comp : φ.comp σ = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · simp [σ0, φa]
    · simp [σ1, φc]
  have compx : ∀ x, φ (σ x) = x := fun x => DFunLike.congr_fun comp x
  have inj : Function.Injective σ := Function.LeftInverse.injective compx
  have rng : σ.range = closure {a, c} := by
    rw [FreeGroup.range_lift_eq_closure]
    congr 1
    simp [Set.pair_comm]
  have ker : φ.ker = normalClosure {b, d} := by
    apply le_antisymm
    · intro x hx
      let q := QuotientGroup.mk' (normalClosure ({b, d} : Set (PresentedGroup rels4)))
      have qb : q b = 1 := (QuotientGroup.eq_one_iff _).2 (subset_normalClosure (by simp))
      have qd : q d = 1 := (QuotientGroup.eq_one_iff _).2 (subset_normalClosure (by simp))
      have : (q.comp σ).comp φ = q := by
        apply PresentedGroup.ext
        intro i
        fin_cases i
        · show q (σ (φ a)) = q a
          rw [φa, σ0]
        · show q (σ (φ b)) = q b
          rw [φb, map_one, map_one, qb]
        · show q (σ (φ c)) = q c
          rw [φc, σ1]
        · show q (σ (φ d)) = q d
          rw [φd, map_one, map_one, qd]
      have h := DFunLike.congr_fun this x
      simp only [MonoidHom.comp_apply] at h
      rw [show φ x = 1 from hx, map_one, map_one] at h
      exact (QuotientGroup.eq_one_iff _).1 h.symm
    · apply normalClosure_le_normal
      rintro x (rfl | rfl)
      · exact φb
      · exact φd
  have compl : IsComplement' φ.ker (closure {a, c}) := by
    rw [← rng]
    apply isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hx, y, rfl⟩
      have : y = 1 := by rw [← compx y]; exact hx
      simp [this]
    · rw [Set.eq_univ_iff_forall]
      intro x
      refine ⟨x * (σ (φ x))⁻¹, ?_, σ (φ x), ⟨_, rfl⟩, by simp⟩
      simp [compx]
  have e : ∃ e : FreeGroup (Fin 2) ≃* closure ({a, c} : Set (PresentedGroup rels4)),
      (e (FreeGroup.of 0) : PresentedGroup rels4) = a ∧
      (e (FreeGroup.of 1) : PresentedGroup rels4) = c :=
    ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr rng), σ0, σ1⟩
  obtain ⟨ψ, _, E, _⟩ := semidirect_of_complement φ.ker (closure {a, c}) compl
  exact ⟨φ, σ, φa, φb, φc, φd, fun x => ⟨σ x, compx x⟩, σ0, σ1, comp, inj, rng, e, ker,
    inferInstance, compl, ψ, ⟨E.symm⟩⟩

/-! ### Exercise 5 -/

open QuaternionGroup

/-- The relators of `Dic₃`: `a⁶`, `b² a⁻³`, `b a b⁻¹ a`. -/
def rels5 : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 6, FreeGroup.of 1 ^ 2 * (FreeGroup.of 0 ^ 3)⁻¹,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0}

/-- The presented group of the exercise is the quaternion group of order 12. -/
theorem dic3_presentation :
    ∃ e : PresentedGroup rels5 ≃* QuaternionGroup 3,
      e (PresentedGroup.of 0) = a 1 ∧ e (PresentedGroup.of 1) = xa 0 := by
  let f : Fin 2 → QuaternionGroup 3 := ![a 1, xa 0]
  have hrel : ∀ r ∈ rels5, FreeGroup.lift f r = 1 := by
    rintro r (rfl | rfl | rfl) <;> simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
      f, Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide
  let φ : PresentedGroup rels5 →* QuaternionGroup 3 := PresentedGroup.toGroup hrel
  set A : PresentedGroup rels5 := PresentedGroup.of 0 with hA
  set B : PresentedGroup rels5 := PresentedGroup.of 1 with hB
  have φA : φ A = a 1 := PresentedGroup.toGroup.of hrel
  have φB : φ B = xa 0 := PresentedGroup.toGroup.of hrel
  have r1 : A ^ 6 = 1 :=
    PresentedGroup.one_of_mem (rels := rels5) (x := FreeGroup.of 0 ^ 6) (Or.inl rfl)
  have r2 : B ^ 2 = A ^ 3 := by
    have := PresentedGroup.one_of_mem (rels := rels5)
      (x := FreeGroup.of 1 ^ 2 * (FreeGroup.of 0 ^ 3)⁻¹) (Or.inr (Or.inl rfl))
    exact mul_inv_eq_one.1 this
  have r3 : B * A * B⁻¹ = A⁻¹ := by
    have := PresentedGroup.one_of_mem (rels := rels5)
      (x := FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0)
      (Or.inr (Or.inr rfl))
    exact eq_inv_of_mul_eq_one_left this
  have pmod : ∀ m n : ℕ, m % 6 = n % 6 → A ^ m = A ^ n := by
    intro m n h
    rw [pow_eq_pow_mod m r1, pow_eq_pow_mod n r1, h]
  let p : ZMod 6 → PresentedGroup rels5 := fun i => A ^ i.val
  have padd : ∀ i j : ZMod 6, p (i + j) = p i * p j := by
    intro i j
    simp only [p, ← pow_add]
    apply pmod
    rw [ZMod.val_add, Nat.mod_mod]
  have p0 : p 0 = 1 := by simp [p]
  have psub : ∀ i j : ZMod 6, p (j - i) = (p i)⁻¹ * p j := by
    intro i j
    rw [eq_inv_mul_iff_mul_eq, ← padd]
    congr 1; abel
  have comm : ∀ i : ZMod 6, p i * B = B * (p i)⁻¹ := by
    intro i
    have h : B * A ^ i.val * B⁻¹ = (A ^ i.val)⁻¹ := by
      rw [← conj_pow, r3, inv_pow]
    have h' : A ^ i.val = B * (A ^ i.val)⁻¹ * B⁻¹ := by
      rw [← h]
      have hb2 : Commute (B ^ 2) (A ^ i.val) := by rw [r2]; exact Commute.pow_pow_self _ _ _
      calc A ^ i.val = B ^ 2 * A ^ i.val * (B ^ 2)⁻¹ := by rw [hb2.eq]; group
        _ = _ := by rw [pow_two]; group
    show A ^ i.val * B = B * (A ^ i.val)⁻¹
    conv_lhs => rw [h']
    group
  have p3 : p 3 = B ^ 2 := by
    rw [r2]; rfl
  let ψf : QuaternionGroup 3 → PresentedGroup rels5 := fun x =>
    match x with
    | .a i => p i
    | .xa i => B * p i
  let ψ : QuaternionGroup 3 →* PresentedGroup rels5 := MonoidHom.mk' ψf (by
    rintro (i | i) (j | j)
    · exact padd i j
    · show B * p (j - i) = p i * (B * p j)
      rw [psub, ← mul_assoc (p i), comm, mul_assoc]
    · show B * p (i + j) = B * p i * p j
      rw [padd, mul_assoc]
    · show p ((3 : ℕ) + j - i) = B * p i * (B * p j)
      rw [mul_assoc, ← mul_assoc (p i), comm, mul_assoc, ← mul_assoc B, ← pow_two, ← p3,
        ← psub, ← padd]
      congr 1; push_cast; ring)
  have h1 : ψ.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · show ψ (φ A) = A
      rw [φA]; show A ^ (1 : ZMod 6).val = A
      rw [show (1 : ZMod 6).val = 1 from rfl, pow_one]
    · show ψ (φ B) = B
      rw [φB]; show B * p 0 = B
      rw [p0, mul_one]
  have φp : ∀ i : ZMod 6, φ (p i) = a i := by
    intro i
    simp only [p, map_pow, φA, a_one_pow]
    congr 1
    exact ZMod.natCast_zmod_val i
  have h2 : ∀ y, φ (ψ y) = y := by
    rintro (i | i)
    · exact φp i
    · show φ (B * p i) = xa i
      rw [map_mul, φB, φp, xa_mul_a, zero_add]
  exact ⟨{ φ with invFun := ψ, left_inv := fun x => DFunLike.congr_fun h1 x, right_inv := h2 },
    φA, φB⟩

/-- `x.tech.split-with-a-section.05.solution` -/
theorem ex05 :
    ∃ x y : QuaternionGroup 3, x = a 1 ∧ y = xa 0 ∧
      (∃ e : PresentedGroup rels5 ≃* QuaternionGroup 3,
        e (PresentedGroup.of 0) = x ∧ e (PresentedGroup.of 1) = y) ∧
      Nat.card (QuaternionGroup 3) = 12 ∧
      (∀ g, ∃ i < 6, g = x ^ i ∨ g = x ^ i * y) ∧
      (∀ i : ℕ, (x ^ i * y) ^ 2 = x ^ 3 ∧ orderOf (x ^ i * y) = 4) ∧
      (∀ g : QuaternionGroup 3, orderOf g = 2 ↔ g = x ^ 3) ∧
      -- (a) true
      ((zpowers (x ^ 2)).Normal ∧ Nat.card (zpowers (x ^ 2)) = 3 ∧
        y ^ 2 = x ^ 3 ∧ y ^ 2 ∉ zpowers (x ^ 2) ∧ y ^ 4 = 1 ∧
        (zpowers (x ^ 2)).index = 4 ∧
        (∀ g : QuaternionGroup 3, ∃ k : ℕ, (y ^ k)⁻¹ * g ∈ zpowers (x ^ 2)) ∧
        zpowers (x ^ 2) ⊓ zpowers y = ⊥ ∧
        IsComplement' (zpowers (x ^ 2)) (zpowers y) ∧
        Nonempty (zpowers (x ^ 2) ≃* Multiplicative (ZMod 3)) ∧
        Nonempty (zpowers y ≃* Multiplicative (ZMod 4)) ∧
        ∃ φ : zpowers y →* MulAut (zpowers (x ^ 2)),
          Nonempty (QuaternionGroup 3 ≃* zpowers (x ^ 2) ⋊[φ] zpowers y)) ∧
      -- (b) false
      (Nat.card (zpowers (x ^ 3)) = 2 ∧ zpowers (x ^ 3) ≤ center (QuaternionGroup 3) ∧
        (zpowers (x ^ 3)).index = 6 ∧ y * x * y⁻¹ * x⁻¹ = (x ^ 2)⁻¹ ∧
        (x ^ 2)⁻¹ ∉ zpowers (x ^ 3) ∧
        (∃ f : QuaternionGroup 3 →* Equiv.Perm (Fin 3),
          Function.Surjective f ∧ f.ker = zpowers (x ^ 3)) ∧
        ¬ ∃ H, IsComplement' (zpowers (x ^ 3)) H) ∧
      -- (c) false
      ((zpowers x).index = 2 ∧ ¬ ∃ H, IsComplement' (zpowers x) H) := by
  have hx : orderOf (a 1 : QuaternionGroup 3) = 6 := by rw [orderOf_a_one]
  have hxa : ∀ i : ZMod 6, orderOf (xa i : QuaternionGroup 3) = 4 := fun i => orderOf_xa (n := 3) i
  have card : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have form : ∀ i : ℕ, (a 1 : QuaternionGroup 3) ^ i * xa 0 = xa (0 - (i : ZMod 6)) := by
    intro i; rw [a_one_pow]; rfl
  have only2 : ∀ g : QuaternionGroup 3, orderOf g = 2 ↔ g = a 1 ^ 3 := by
    intro g
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime_iff]
    revert g; decide
  have mem : ∀ (g h : QuaternionGroup 3), h ∈ zpowers g ↔ ∃ k < orderOf g, g ^ k = h := by
    intro g h
    rw [← (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite g).mem_powers_iff_mem_range_orderOf]
    simp
  have o2 : orderOf ((a 1 : QuaternionGroup 3) ^ 2) = 3 := by
    rw [orderOf_pow' _ (by norm_num), hx]; rfl
  have o3 : orderOf ((a 1 : QuaternionGroup 3) ^ 3) = 2 := by
    rw [orderOf_pow' _ (by norm_num), hx]; rfl
  have nA : (zpowers ((a 1 : QuaternionGroup 3) ^ 2)).Normal := by
    constructor
    intro n hn g
    rw [mem, o2] at hn ⊢
    revert g n
    decide
  have cA : Nat.card (zpowers ((a 1 : QuaternionGroup 3) ^ 2)) = 3 := by
    rw [Nat.card_zpowers, o2]
  have cB : Nat.card (zpowers (xa 0 : QuaternionGroup 3)) = 4 := by
    rw [Nat.card_zpowers, hxa]
  have compA : IsComplement' (zpowers ((a 1 : QuaternionGroup 3) ^ 2)) (zpowers (xa 0)) := by
    apply isComplement'_of_coprime
    · rw [cA, cB, card]
    · rw [cA, cB]; decide
  have idxA : (zpowers ((a 1 : QuaternionGroup 3) ^ 2)).index = 4 := by
    have := (zpowers ((a 1 : QuaternionGroup 3) ^ 2)).card_mul_index
    rw [cA, card] at this; omega
  have c3 : Nat.card (zpowers ((a 1 : QuaternionGroup 3) ^ 3)) = 2 := by
    rw [Nat.card_zpowers, o3]
  have i3 : (zpowers ((a 1 : QuaternionGroup 3) ^ 3)).index = 6 := by
    have := (zpowers ((a 1 : QuaternionGroup 3) ^ 3)).card_mul_index
    rw [c3, card] at this; omega
  have iX : (zpowers (a 1 : QuaternionGroup 3)).index = 2 := by
    have := (zpowers (a 1 : QuaternionGroup 3)).card_mul_index
    rw [Nat.card_zpowers, hx, card] at this; omega
  -- a subgroup of even order contains `a ^ 3`
  have has : ∀ H : Subgroup (QuaternionGroup 3), 2 ∣ Nat.card H → a 1 ^ 3 ∈ H := by
    intro H h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 h
    rw [← orderOf_coe, only2] at ht
    exact ht ▸ t.2
  have nob : ¬ ∃ H, IsComplement' (zpowers ((a 1 : QuaternionGroup 3) ^ 3)) H := by
    rintro ⟨H, hH⟩
    have hc := hH.card_mul_card
    rw [c3, card] at hc
    have m := has H ⟨3, by omega⟩
    have : (a 1 : QuaternionGroup 3) ^ 3 ∈ zpowers ((a 1 : QuaternionGroup 3) ^ 3) ⊓ H :=
      ⟨mem_zpowers _, m⟩
    rw [hH.disjoint.eq_bot, mem_bot] at this
    rw [this, orderOf_one] at o3
    omega
  have noc : ¬ ∃ H, IsComplement' (zpowers (a 1 : QuaternionGroup 3)) H := by
    rintro ⟨H, hH⟩
    have hc := hH.card_mul_card
    rw [Nat.card_zpowers, hx, card] at hc
    have m := has H ⟨1, by omega⟩
    have : (a 1 : QuaternionGroup 3) ^ 3 ∈ zpowers (a 1 : QuaternionGroup 3) ⊓ H :=
      ⟨pow_mem (mem_zpowers _) 3, m⟩
    rw [hH.disjoint.eq_bot, mem_bot] at this
    rw [this, orderOf_one] at o3
    omega
  have s3 : ∃ f : QuaternionGroup 3 →* Equiv.Perm (Fin 3),
      Function.Surjective f ∧ f.ker = zpowers ((a 1 : QuaternionGroup 3) ^ 3) := by
    let r : Equiv.Perm (Fin 3) := finRotate 3
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let F : QuaternionGroup 3 → Equiv.Perm (Fin 3) := fun q =>
      match q with
      | .a i => r ^ (show ZMod 6 from i).val
      | .xa i => s * r ^ (show ZMod 6 from i).val
    let f : QuaternionGroup 3 →* Equiv.Perm (Fin 3) := MonoidHom.mk' F (by decide)
    have surj : Function.Surjective f := by
      show Function.Surjective F
      unfold Function.Surjective
      decide
    refine ⟨f, surj, ?_⟩
    ext g
    rw [MonoidHom.mem_ker, mem, o3]
    revert g
    show ∀ g, F g = 1 ↔ _
    decide
  obtain ⟨φ, _, E, _⟩ := semidirect_of_complement _ _ compA
  refine ⟨a 1, xa 0, rfl, rfl, dic3_presentation, card, ?_, ?_, only2,
    ⟨nA, cA, by decide, ?_, by decide, idxA, ?_, compA.disjoint.eq_bot, compA, ?_, ?_, φ, ⟨E.symm⟩⟩,
    ⟨c3, ?_, i3, by decide, ?_, s3, nob⟩, iX, noc⟩
  · intro g
    have : ∀ g : QuaternionGroup 3, ∃ i : Fin 6, g = a 1 ^ (i : ℕ) ∨ g = a 1 ^ (i : ℕ) * xa 0 := by
      decide
    obtain ⟨i, hi⟩ := this g
    exact ⟨i, i.2, hi⟩
  · intro i
    rw [form]
    refine ⟨?_, hxa _⟩
    rw [xa_sq, a_one_pow]
  · rw [mem, o2]; decide
  · intro g
    have : ∀ g : QuaternionGroup 3, ∃ k : Fin 4, ∃ m : Fin 3,
        (a 1 ^ 2) ^ (m : ℕ) = (xa 0 ^ (k : ℕ))⁻¹ * g := by decide
    obtain ⟨k, m, h⟩ := this g
    exact ⟨k, h ▸ pow_mem (mem_zpowers _) _⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : IsCyclic (zpowers ((a 1 : QuaternionGroup 3) ^ 2)) := inferInstance
    exact ⟨(zmodCyclicMulEquiv this).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr cA).toAddEquiv)⟩
  · have : IsCyclic (zpowers (xa 0 : QuaternionGroup 3)) := inferInstance
    exact ⟨(zmodCyclicMulEquiv this).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr cB).toAddEquiv)⟩
  · rw [zpowers_le, mem_center_iff]
    decide
  · rw [mem, o3]; decide

/-! ### Exercise 6 -/

/-- `x.tech.split-with-a-section.06.solution` -/
theorem ex06 :
    ∃ A : AddSubgroup (ℤ × ℤ), (∀ v : ℤ × ℤ, v ∈ A ↔ v.2 ≡ 3 * v.1 [ZMOD 5]) ∧
      (∃ q : ℤ × ℤ →+ ZMod 5, Function.Surjective q ∧ q.ker = A ∧
        ∀ v : ℤ × ℤ, q v = ((v.2 - 3 * v.1 : ℤ) : ZMod 5)) ∧
      A.index = 5 ∧
      (∃ b : Module.Basis (Fin 2) ℤ A, (b 0 : ℤ × ℤ) = (1, 3) ∧ (b 1 : ℤ × ℤ) = (0, 5)) ∧
      (∃ p : A →+ ℤ, (∀ v : A, p v = (v : ℤ × ℤ).1) ∧ Function.Surjective p ∧
        ∀ v : A, p v = 0 ↔ (v : ℤ × ℤ) ∈ AddSubgroup.zmultiples ((0, 5) : ℤ × ℤ)) ∧
      AddSubgroup.zmultiples ((0, 5) : ℤ × ℤ) ⊓ AddSubgroup.zmultiples (1, 3) = ⊥ ∧
      AddSubgroup.zmultiples ((0, 5) : ℤ × ℤ) ⊔ AddSubgroup.zmultiples (1, 3) = A ∧
      (∀ v ∈ A, (5 : ℤ) ∣ v.2 - 3 * v.1 ∧
        v = v.1 • ((1, 3) : ℤ × ℤ) + ((v.2 - 3 * v.1) / 5) • ((0, 5) : ℤ × ℤ)) ∧
      Matrix.det !![(1 : ℤ), 3; 0, 5] = 5 := by
  let q : ℤ × ℤ →+ ZMod 5 :=
    (Int.castAddHom (ZMod 5)).comp
      { toFun := fun v : ℤ × ℤ => v.2 - 3 * v.1
        map_zero' := by simp
        map_add' := fun a b => by simp; ring }
  have hq : ∀ v : ℤ × ℤ, q v = ((v.2 - 3 * v.1 : ℤ) : ZMod 5) := fun v => rfl
  have mem : ∀ v : ℤ × ℤ, v ∈ q.ker ↔ (5 : ℤ) ∣ v.2 - 3 * v.1 := by
    intro v
    rw [AddMonoidHom.mem_ker, hq]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 5
  have surj : Function.Surjective q := by
    intro z
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(0, k), by rw [hq]; simp⟩
  have formula : ∀ v ∈ q.ker, (5 : ℤ) ∣ v.2 - 3 * v.1 ∧
      v = v.1 • ((1, 3) : ℤ × ℤ) + ((v.2 - 3 * v.1) / 5) • ((0, 5) : ℤ × ℤ) := by
    intro v hv
    have h := (mem v).1 hv
    refine ⟨h, Prod.ext (by simp) ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [Int.ediv_mul_cancel h]; ring
  have m13 : ((1, 3) : ℤ × ℤ) ∈ q.ker := by rw [mem]; simp
  have m05 : ((0, 5) : ℤ × ℤ) ∈ q.ker := by rw [mem]; simp
  have indep : ∀ s t : ℤ, s • ((1, 3) : ℤ × ℤ) + t • ((0, 5) : ℤ × ℤ) = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    simp [Prod.ext_iff] at h
    omega
  have idx : q.ker.index = 5 := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 surj, AddSubgroup.card_top,
      Nat.card_zmod]
  have basis : ∃ b : Module.Basis (Fin 2) ℤ q.ker,
      (b 0 : ℤ × ℤ) = (1, 3) ∧ (b 1 : ℤ × ℤ) = (0, 5) := by
    let w : Fin 2 → q.ker := ![⟨_, m13⟩, ⟨_, m05⟩]
    have li : LinearIndependent ℤ w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have := congrArg (Subtype.val : q.ker → ℤ × ℤ) hg
      rw [Fin.sum_univ_two] at this
      have h := indep (g 0) (g 1) this
      intro i; fin_cases i
      exacts [h.1, h.2]
    have sp : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
      intro v _
      have h := (formula v.1 v.2).2
      have : v = (v.1.1) • w 0 + ((v.1.2 - 3 * v.1.1) / 5) • w 1 := Subtype.ext h
      rw [this]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    exact ⟨Module.Basis.mk li sp, by rw [Module.Basis.mk_apply]; rfl,
      by rw [Module.Basis.mk_apply]; rfl⟩
  refine ⟨q.ker, fun v => ?_, ⟨q, surj, rfl, hq⟩, idx, basis, ?_, ?_, ?_, formula, ?_⟩
  · rw [mem, Int.modEq_iff_dvd, ← dvd_neg, neg_sub]
  · refine ⟨(AddMonoidHom.fst ℤ ℤ).comp q.ker.subtype, fun v => rfl, ?_, ?_⟩
    · intro k
      exact ⟨k • ⟨_, m13⟩, by simp⟩
    · intro v
      show (v : ℤ × ℤ).1 = 0 ↔ _
      rw [AddSubgroup.mem_zmultiples_iff]
      constructor
      · intro h
        have h2 := (formula v.1 v.2).2
        rw [h, zero_smul, zero_add] at h2
        exact ⟨_, h2.symm⟩
      · rintro ⟨k, hk⟩
        rw [← hk]; simp
  · rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    obtain ⟨s, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
    obtain ⟨t, ht⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
    simp [Prod.ext_iff] at ht
    have : s = 0 := by omega
    simp [this]
  · apply le_antisymm
    · exact sup_le (by rwa [AddSubgroup.zmultiples_le]) (by rwa [AddSubgroup.zmultiples_le])
    · intro v hv
      rw [(formula v hv).2, add_comm]
      exact AddSubgroup.add_mem_sup (AddSubgroup.zsmul_mem_zmultiples _ _)
        (AddSubgroup.zsmul_mem_zmultiples _ _)
  · rw [Matrix.det_fin_two_of]; norm_num

/-! ### Exercise 7 -/

theorem swap_sl2 : ∀ V : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2),
    (V : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![0, 1; 1, 0] → V * V = 1 ∧ V ≠ 1 := by
  decide

open Matrix in
/-- `x.tech.split-with-a-section.07.solution` -/
theorem ex07 :
    let π : SpecialLinearGroup (Fin 2) ℤ →* SpecialLinearGroup (Fin 2) (ZMod 2) :=
      SpecialLinearGroup.map (Int.castRingHom (ZMod 2))
    Function.Surjective π ∧
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 ∧
    (∀ M : SpecialLinearGroup (Fin 2) ℤ, orderOf M = 2 ↔ M = -1) ∧
    π (-1) = 1 ∧
    (∃ E E' : SpecialLinearGroup (Fin 2) ℤ, (E : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] ∧
      (E' : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] ∧ orderOf (π E) = 2 ∧ orderOf (π E') = 2 ∧
      orderOf (π E * π E') = 3 ∧ Subgroup.closure {π E, π E'} = ⊤) ∧
    (∃ W : SpecialLinearGroup (Fin 2) (ZMod 2),
      (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![0, 1; 1, 0] ∧ orderOf W = 2) ∧
    ¬ ∃ s : SpecialLinearGroup (Fin 2) (ZMod 2) →* SpecialLinearGroup (Fin 2) ℤ,
      π.comp s = MonoidHom.id _ := by
  intro π
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩
  let E' : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩
  have c6 : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have oE : orderOf (π E) = 2 := by
    rw [orderOf_eq_prime_iff]; decide
  have oE' : orderOf (π E') = 2 := by
    rw [orderOf_eq_prime_iff]; decide
  have oP : orderOf (π E * π E') = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [orderOf_eq_prime_iff]; decide
  have gen : Subgroup.closure {π E, π E'} = ⊤ := by
    have all : ∀ g : SpecialLinearGroup (Fin 2) (ZMod 2),
        g = 1 ∨ g = π E ∨ g = π E' ∨ g = π E * π E' ∨ g = π E' * π E ∨ g = π E * π E' * π E := by
      decide
    rw [eq_top_iff]
    intro g _
    have h1 : π E ∈ Subgroup.closure {π E, π E'} := Subgroup.subset_closure (by simp)
    have h2 : π E' ∈ Subgroup.closure {π E, π E'} := Subgroup.subset_closure (by simp)
    rcases all g with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [one_mem _, h1, h2, mul_mem h1 h2, mul_mem h2 h1, mul_mem (mul_mem h1 h2) h1]
  have surj : Function.Surjective π := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← gen, Subgroup.closure_le]
    rintro x (rfl | rfl)
    exacts [⟨E, rfl⟩, ⟨E', rfl⟩]
  have inv1 : ∀ M : SpecialLinearGroup (Fin 2) ℤ, M * M = 1 → M = 1 ∨ M = -1 := by
    intro M h
    have hm : (M : Matrix (Fin 2) (Fin 2) ℤ) * M = 1 := by
      simpa using congrArg (fun N : SpecialLinearGroup (Fin 2) ℤ =>
        (N : Matrix (Fin 2) (Fin 2) ℤ)) h
    have hd : (M : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := M.2
    rw [det_fin_two] at hd
    have e00 := congrFun (congrFun hm 0) 0
    have e01 := congrFun (congrFun hm 0) 1
    have e10 := congrFun (congrFun hm 1) 0
    have e11 := congrFun (congrFun hm 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
    rw [Matrix.one_apply_eq] at e00 e11
    rw [Matrix.one_apply_ne (by decide)] at e01 e10
    set p := (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with hp
    set q := (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hq
    set r := (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 with hr
    set s := (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 with hs
    have t0 : p + s ≠ 0 := by
      intro t
      have : s = -p := by omega
      rw [this] at hd
      nlinarith
    have q0 : q = 0 := by
      have : q * (p + s) = 0 := by linear_combination e01
      exact (mul_eq_zero.1 this).resolve_right t0
    have r0 : r = 0 := by
      have : r * (p + s) = 0 := by linear_combination e10
      exact (mul_eq_zero.1 this).resolve_right t0
    rw [q0, zero_mul, sub_zero] at hd
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hp, ← hq, ← hr, ← hs, a1, a2, q0, r0]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hp, ← hq, ← hr, ← hs, a1, a2, q0, r0]
  have only : ∀ M : SpecialLinearGroup (Fin 2) ℤ, orderOf M = 2 ↔ M = -1 := by
    intro M
    rw [orderOf_eq_prime_iff, pow_two]
    constructor
    · rintro ⟨h, hne⟩
      exact (inv1 M h).resolve_left hne
    · rintro rfl
      refine ⟨by simp, ?_⟩
      intro h
      have := congrArg (fun N : SpecialLinearGroup (Fin 2) ℤ =>
        (N : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
      simp at this
  have neg : π (-1) = 1 := by decide
  obtain ⟨W, hWm⟩ : ∃ W : SpecialLinearGroup (Fin 2) (ZMod 2),
      (W : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![0, 1; 1, 0] :=
    ⟨⟨!![0, 1; 1, 0], by rw [det_fin_two_of]; rfl⟩, rfl⟩
  have key := swap_sl2
  have oW : orderOf W = 2 := by
    rw [orderOf_eq_prime_iff, pow_two]; exact key W hWm
  refine ⟨surj, c6, only, neg, ⟨E, E', rfl, rfl, oE, oE', oP, gen⟩, ⟨W, hWm, oW⟩, ?_⟩
  rintro ⟨s, hs⟩
  have hW : π (s W) = W := DFunLike.congr_fun hs W
  have h2 : s W * s W = 1 := by
    rw [← map_mul, (key W hWm).1, map_one]
  have Wne : W ≠ 1 := (key W hWm).2
  rcases inv1 _ h2 with h | h
  · rw [h, map_one] at hW; exact Wne hW.symm
  · rw [h, neg] at hW; exact Wne hW.symm

/-! ### Exercise 8 -/

/-- The matrix `h(x, y, z)`. -/
def h8 (x y z : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![1, x, z; 0, 1, y; 0, 0, 1]

theorem h8_mul (x y z x' y' z' : ℤ) :
    h8 x y z * h8 x' y' z' = h8 (x + x') (y + y') (z + z' + x * y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h8, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem h8_one : h8 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h8]

theorem h8_inj {x y z x' y' z' : ℤ} (h : h8 x y z = h8 x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [h8] using congrFun (congrFun h 0) 1
  · simpa [h8] using congrFun (congrFun h 1) 2
  · simpa [h8] using congrFun (congrFun h 0) 2

/-- `h(x, y, z)` as an invertible matrix. -/
def u8 (x y z : ℤ) : (Matrix (Fin 3) (Fin 3) ℤ)ˣ where
  val := h8 x y z
  inv := h8 (-x) (-y) (x * y - z)
  val_inv := by
    rw [h8_mul, ← h8_one]; congr 1 <;> ring
  inv_val := by
    rw [h8_mul, ← h8_one]; congr 1 <;> ring

theorem u8_mul (x y z x' y' z' : ℤ) :
    u8 x y z * u8 x' y' z' = u8 (x + x') (y + y') (z + z' + x * y') :=
  Units.ext (h8_mul _ _ _ _ _ _)

/-- The group of all the matrices `h(x, y, z)`. -/
def H8 : Subgroup (Matrix (Fin 3) (Fin 3) ℤ)ˣ where
  carrier := {u | ∃ x y z, u = u8 x y z}
  one_mem' := ⟨0, 0, 0, Units.ext h8_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨x, y, z, rfl⟩ ⟨x', y', z', rfl⟩
    exact ⟨_, _, _, u8_mul _ _ _ _ _ _⟩
  inv_mem' := by
    rintro _ ⟨x, y, z, rfl⟩
    exact ⟨-x, -y, x * y - z, Units.ext rfl⟩

/-- `h(x, y, z)` in `H`. -/
def m8 (x y z : ℤ) : H8 := ⟨u8 x y z, x, y, z, rfl⟩

theorem m8_mul (x y z x' y' z' : ℤ) :
    m8 x y z * m8 x' y' z' = m8 (x + x') (y + y') (z + z' + x * y') :=
  Subtype.ext (u8_mul _ _ _ _ _ _)

theorem m8_surj (g : H8) : ∃ x y z, g = m8 x y z := by
  obtain ⟨x, y, z, h⟩ := g.2
  exact ⟨x, y, z, Subtype.ext h⟩

/-- The matrix of an element of `H`. -/
def mat8 (g : H8) : Matrix (Fin 3) (Fin 3) ℤ := Units.val (g.1 : (Matrix (Fin 3) (Fin 3) ℤ)ˣ)

theorem m8_inj {x y z x' y' z' : ℤ} (h : m8 x y z = m8 x' y' z') : x = x' ∧ y = y' ∧ z = z' :=
  h8_inj (congrArg (fun g : H8 => mat8 g) h)

/-- The automorphism `(y, z) ↦ (y, y + z)` of `ℤ²`. -/
def shear : MulAut (Multiplicative (ℤ × ℤ)) :=
  AddEquiv.toMultiplicative
    { toFun := fun v : ℤ × ℤ => (v.1, v.1 + v.2)
      invFun := fun v : ℤ × ℤ => (v.1, v.2 - v.1)
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_add' := fun a b => Prod.ext rfl (by simp; ring) }

/-- `x.tech.split-with-a-section.08.solution` -/
theorem ex08 :
    (∀ g : (Matrix (Fin 3) (Fin 3) ℤ)ˣ, g ∈ H8 ↔
      ∃ x y z : ℤ, (g : Matrix (Fin 3) (Fin 3) ℤ) = !![1, x, z; 0, 1, y; 0, 0, 1]) ∧
    (∀ x y z x' y' z' : ℤ, m8 x y z * m8 x' y' z' = m8 (x + x') (y + y') (z + z' + x * y')) ∧
    (∀ x y z : ℤ, ((m8 x y z : (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : Matrix (Fin 3) (Fin 3) ℤ)
      = !![1, x, z; 0, 1, y; 0, 0, 1]) ∧
    (∃ φ : H8 →* Multiplicative ℤ, Function.Surjective φ ∧
      (∀ x y z, φ (m8 x y z) = Multiplicative.ofAdd x) ∧
      (∀ g, g ∈ φ.ker ↔ ∃ y z, g = m8 0 y z) ∧
      (∃ e : φ.ker ≃* Multiplicative (ℤ × ℤ),
        ∀ (y z : ℤ) (h : m8 0 y z ∈ φ.ker), e ⟨_, h⟩ = Multiplicative.ofAdd (y, z)) ∧
      IsComplement' φ.ker (zpowers (m8 1 0 0))) ∧
    Nonempty (zpowers (m8 1 0 0) ≃* Multiplicative ℤ) ∧
    (∀ y z : ℤ, m8 1 0 0 * m8 0 y z * (m8 1 0 0)⁻¹ = m8 0 y (z + y)) ∧
    (∃ α : Multiplicative ℤ →* MulAut (Multiplicative (ℤ × ℤ)),
      (∀ y z : ℤ, α (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (y, z))
        = Multiplicative.ofAdd (y, y + z)) ∧
      α ≠ 1 ∧ Nonempty (H8 ≃* Multiplicative (ℤ × ℤ) ⋊[α] Multiplicative ℤ)) ∧
    (∀ y z : ℤ, Matrix.mulVec !![(1 : ℤ), 0; 1, 1] ![y, z] = ![y, y + z]) := by
  let φ : H8 →* Multiplicative ℤ := MonoidHom.mk'
    (fun g => Multiplicative.ofAdd (mat8 g 0 1)) (by
      intro g g'
      obtain ⟨x, y, z, rfl⟩ := m8_surj g
      obtain ⟨x', y', z', rfl⟩ := m8_surj g'
      rw [m8_mul]; rfl)
  have φm : ∀ x y z, φ (m8 x y z) = Multiplicative.ofAdd x := fun x y z => rfl
  have ker : ∀ g, g ∈ φ.ker ↔ ∃ y z, g = m8 0 y z := by
    intro g
    obtain ⟨x, y, z, rfl⟩ := m8_surj g
    rw [MonoidHom.mem_ker, φm, ofAdd_eq_one]
    constructor
    · rintro rfl; exact ⟨y, z, rfl⟩
    · rintro ⟨y', z', h⟩; exact (m8_inj h).1
  let α : Multiplicative ℤ →* MulAut (Multiplicative (ℤ × ℤ)) := zpowersHom _ shear
  have α1 : α (Multiplicative.ofAdd 1) = shear := by simp [α, zpowersHom_apply]
  let j : Multiplicative (ℤ × ℤ) →* H8 := MonoidHom.mk'
    (fun v => m8 0 v.toAdd.1 v.toAdd.2) (by
      intro v w
      rw [m8_mul]; simp)
  let X : H8 := m8 1 0 0
  let σ : Multiplicative ℤ →* H8 := zpowersHom _ X
  have X0 : m8 0 0 0 = 1 := Subtype.ext (Units.ext h8_one)
  have Xinv : X⁻¹ = m8 (-1) 0 0 := by
    apply inv_eq_of_mul_eq_one_right
    show m8 1 0 0 * m8 (-1) 0 0 = 1
    rw [m8_mul, ← X0]; rfl
  have conj : ∀ y z : ℤ, X * m8 0 y z * X⁻¹ = m8 0 y (z + y) := by
    intro y z
    rw [Xinv]
    show m8 1 0 0 * m8 0 y z * m8 (-1) 0 0 = _
    rw [m8_mul, m8_mul]; congr 1 <;> ring
  have φσ : ∀ k, φ (σ k) = k := by
    intro k
    show φ (X ^ k.toAdd) = k
    rw [map_zpow, show φ X = Multiplicative.ofAdd 1 from rfl, ← ofAdd_zsmul]
    simp
  have compat : ∀ g : Multiplicative ℤ,
      j.comp (α g).toMonoidHom = (MulAut.conj (σ g)).toMonoidHom.comp j := by
    have hX : ∀ v, j (shear v) = X * j v * X⁻¹ := by
      intro v
      show m8 0 _ _ = X * m8 0 _ _ * X⁻¹
      rw [conj]
      congr 1
      exact add_comm _ _
    have nat : ∀ n : ℤ, ∀ v, j ((shear ^ n) v) = X ^ n * j v * (X ^ n)⁻¹ := by
      intro n
      induction n using Int.induction_on with
      | zero => intro v; simp
      | succ n ih =>
        intro v
        rw [zpow_add_one, MulAut.mul_apply, ih, hX, zpow_add_one]; group
      | pred n ih =>
        intro v
        have : j (shear⁻¹ v) = X⁻¹ * j v * X := by
          have h := hX (shear⁻¹ v)
          rw [MulAut.apply_inv_self] at h
          rw [h]; group
        rw [zpow_sub_one, MulAut.mul_apply, ih, this, zpow_sub_one]; group
    intro g
    refine MonoidHom.ext fun v => ?_
    show j ((shear ^ g.toAdd) v) = X ^ g.toAdd * j v * (X ^ g.toAdd)⁻¹
    exact nat _ _
  let F : Multiplicative (ℤ × ℤ) ⋊[α] Multiplicative ℤ →* H8 := SemidirectProduct.lift j σ compat
  have F_apply : ∀ p, F p = j p.left * σ p.right := fun p => rfl
  have φj : ∀ v, φ (j v) = 1 := fun v => rfl
  have jinj : Function.Injective j := by
    intro v w h
    have := m8_inj h
    exact Multiplicative.toAdd.injective (Prod.ext this.2.1 this.2.2)
  have Fbij : Function.Bijective F := by
    constructor
    · intro p q h
      rw [F_apply, F_apply] at h
      have hr : p.right = q.right := by
        have := congrArg φ h
        rwa [map_mul, map_mul, φj, φj, one_mul, one_mul, φσ, φσ] at this
      rw [hr] at h
      exact SemidirectProduct.ext (jinj (mul_right_cancel h)) hr
    · intro g
      have : g * (σ (φ g))⁻¹ ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, φσ, mul_inv_cancel]
      obtain ⟨y, z, h⟩ := (ker _).1 this
      refine ⟨⟨Multiplicative.ofAdd (y, z), φ g⟩, ?_⟩
      rw [F_apply]
      show m8 0 y z * σ (φ g) = g
      rw [← h, inv_mul_cancel_right]
  have σinj : Function.Injective σ := Function.LeftInverse.injective φσ
  have σr : σ.range = zpowers X := by
    ext g
    rw [MonoidHom.mem_range, mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k.toAdd, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨Multiplicative.ofAdd k, rfl⟩
  have compl : IsComplement' φ.ker (zpowers X) := by
    apply isComplement'_of_disjoint_and_mul_eq_univ
    · rw [disjoint_iff, eq_bot_iff, ← σr]
      rintro g ⟨h1, k, rfl⟩
      have : k = 1 := by rw [← φσ k]; exact h1
      simp [this]
    · rw [Set.eq_univ_iff_forall]
      intro g
      refine ⟨g * (σ (φ g))⁻¹, ?_, σ (φ g), σr ▸ ⟨_, rfl⟩, by simp⟩
      simp [φσ]
  have jr : j.range = φ.ker := by
    ext g
    rw [MonoidHom.mem_range, ker]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, _, rfl⟩
    · rintro ⟨y, z, rfl⟩; exact ⟨Multiplicative.ofAdd (y, z), rfl⟩
  have eker : ∃ e : φ.ker ≃* Multiplicative (ℤ × ℤ),
      ∀ (y z : ℤ) (h : m8 0 y z ∈ φ.ker), e ⟨_, h⟩ = Multiplicative.ofAdd (y, z) := by
    refine ⟨((MonoidHom.ofInjective jinj).trans (MulEquiv.subgroupCongr jr)).symm, ?_⟩
    intro y z h
    rw [MulEquiv.symm_apply_eq]
    rfl
  refine ⟨?_, m8_mul, fun _ _ _ => rfl,
    ⟨φ, fun k => ⟨σ k, φσ k⟩, φm, ker, eker, compl⟩,
    ⟨((MonoidHom.ofInjective σinj).trans (MulEquiv.subgroupCongr σr)).symm⟩, conj,
    ⟨α, ?_, ?_, ⟨(MulEquiv.ofBijective F Fbij).symm⟩⟩, ?_⟩
  · intro g
    constructor
    · rintro ⟨x, y, z, h⟩; exact ⟨x, y, z, by rw [h]; rfl⟩
    · rintro ⟨x, y, z, h⟩; exact ⟨x, y, z, Units.ext h⟩
  · intro y z
    rw [α1]; rfl
  · intro h
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    rw [α1] at h1
    have h2 := DFunLike.congr_fun h1 (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
    have h3 := congrArg (fun v : Multiplicative (ℤ × ℤ) => v.toAdd.2) h2
    change (1 : ℤ) + 0 = 0 at h3
    omega
  · intro y z
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Exercise 9 -/

/-- `x.tech.split-with-a-section.09.solution` -/
theorem ex09 :
    -- the exponent is 4
    AddMonoid.exponent (ZMod 4 × ZMod 4) = 4 ∧
    addOrderOf ((1, 2) : ZMod 4 × ZMod 4) = 4 ∧
    -- (a) true
    (∀ C : AddSubgroup (ZMod 4 × ZMod 4), IsAddCyclic C → Nat.card C = 4 →
      ∃ D : AddSubgroup (ZMod 4 × ZMod 4), IsCompl C D) ∧
    IsCompl (AddSubgroup.zmultiples ((1, 2) : ZMod 4 × ZMod 4))
      (AddSubgroup.zmultiples (0, 1)) ∧
    (∀ v : ZMod 4 × ZMod 4, v ∈ AddSubgroup.zmultiples ((1, 2) : ZMod 4 × ZMod 4) ↔
      v = (0, 0) ∨ v = (1, 2) ∨ v = (2, 0) ∨ v = (3, 2)) ∧
    -- (b) false
    (∀ C : AddSubgroup (ZMod 4 × ZMod 4), C.index = 2 →
      ∀ x : ZMod 4 × ZMod 4, (2 : ℕ) • x ∈ C) ∧
    (∀ v : ZMod 4 × ZMod 4, (∃ x : ZMod 4 × ZMod 4, (2 : ℕ) • x = v) ↔
      v = (0, 0) ∨ v = (2, 0) ∨ v = (0, 2) ∨ v = (2, 2)) ∧
    (∀ v : ZMod 4 × ZMod 4, addOrderOf v = 2 ↔ v = (2, 0) ∨ v = (0, 2) ∨ v = (2, 2)) ∧
    (¬ ∃ N : AddSubgroup (ZMod 4 × ZMod 4), Nat.card N = 2 ∧ ∃ C, IsCompl N C) := by
  have card : Nat.card (ZMod 4 × ZMod 4) = 16 := by
    rw [Nat.card_prod, Nat.card_zmod]
  have comp : ∀ u v : ZMod 4 × ZMod 4,
      (∀ a b : Fin 4, (a : ℕ) • u + (b : ℕ) • v = 0 → (a : ℕ) • u = 0) →
      (∀ w : ZMod 4 × ZMod 4, ∃ a b : Fin 4, (a : ℕ) • u + (b : ℕ) • v = w) →
      IsCompl (AddSubgroup.zmultiples u) (AddSubgroup.zmultiples v) := by
    intro u v h1 h2
    have four : ∀ x : ZMod 4 × ZMod 4, (4 : ℕ) • x = 0 := by decide
    have red : ∀ x y : ZMod 4 × ZMod 4, y ∈ AddSubgroup.zmultiples x →
        ∃ a : Fin 4, (a : ℕ) • x = y := by
      intro x y hy
      rw [← (isOfFinAddOrder_of_finite x).mem_multiples_iff_mem_zmultiples] at hy
      obtain ⟨n, rfl⟩ := AddSubmonoid.mem_multiples_iff _ _ |>.1 hy
      refine ⟨⟨n % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
      exact (nsmul_eq_mod_nsmul n (four x)).symm
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hx, hy⟩
      obtain ⟨a, rfl⟩ := red _ _ hx
      obtain ⟨b, hb⟩ := red _ _ (neg_mem (show _ ∈ AddSubgroup.zmultiples v from hy))
      exact h1 a b (by rw [hb, add_neg_cancel])
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      obtain ⟨a, b, rfl⟩ := h2 w
      exact AddSubgroup.add_mem_sup (nsmul_mem (AddSubgroup.mem_zmultiples _) _)
        (nsmul_mem (AddSubgroup.mem_zmultiples _) _)
  have pick : ∀ u : ZMod 4 × ZMod 4, (2 : ℕ) • u ≠ 0 → ∃ v : ZMod 4 × ZMod 4,
      (∀ a b : Fin 4, (a : ℕ) • u + (b : ℕ) • v = 0 → (a : ℕ) • u = 0) ∧
      (∀ w : ZMod 4 × ZMod 4, ∃ a b : Fin 4, (a : ℕ) • u + (b : ℕ) • v = w) := by
    have : ∀ u : ZMod 4 × ZMod 4, (2 : ℕ) • u ≠ 0 → ∃ v ∈ [((0, 1) : ZMod 4 × ZMod 4), (1, 0)],
        (∀ a b : Fin 4, (a : ℕ) • u + (b : ℕ) • v = 0 → (a : ℕ) • u = 0) ∧
        (∀ w : ZMod 4 × ZMod 4, ∃ a b : Fin 4, (a : ℕ) • u + (b : ℕ) • v = w) := by
      decide +kernel
    intro u hu
    obtain ⟨v, _, h⟩ := this u hu
    exact ⟨v, h⟩
  have two : ∀ v : ZMod 4 × ZMod 4, addOrderOf v = 2 ↔ v = (2, 0) ∨ v = (0, 2) ∨ v = (2, 2) := by
    intro v
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [addOrderOf_eq_prime_iff]
    revert v; decide
  have half : ∀ C : AddSubgroup (ZMod 4 × ZMod 4), C.index = 2 →
      ∀ x : ZMod 4 × ZMod 4, (2 : ℕ) • x ∈ C := by
    intro C hC x
    rw [two_nsmul, AddSubgroup.add_mem_iff_of_index_two hC]
  have o12 : addOrderOf ((1, 2) : ZMod 4 × ZMod 4) = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact addOrderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have expo : AddMonoid.exponent (ZMod 4 × ZMod 4) = 4 := by
    apply Nat.dvd_antisymm
    · exact AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
        (show ∀ v : ZMod 4 × ZMod 4, (4 : ℕ) • v = 0 by decide)
    · have := AddMonoid.addOrder_dvd_exponent ((1, 2) : ZMod 4 × ZMod 4)
      rwa [o12] at this
  refine ⟨expo, o12, ?_, ?_, ?_, half, by decide, two, ?_⟩
  · intro C hC hcard
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq C).1 hC
    have o : addOrderOf g = 4 := by
      rw [← Nat.card_zmultiples, hg, hcard]
    have : (2 : ℕ) • g ≠ 0 := by
      intro h
      have := addOrderOf_dvd_of_nsmul_eq_zero h
      rw [o] at this; omega
    obtain ⟨v, h1, h2⟩ := pick g this
    exact ⟨_, hg ▸ comp g v h1 h2⟩
  · apply comp
    · decide
    · decide
  · intro v
    rw [← (isOfFinAddOrder_of_finite _).mem_multiples_iff_mem_zmultiples,
      (isOfFinAddOrder_of_finite _).mem_multiples_iff_mem_range_addOrderOf, o12]
    revert v; decide
  · rintro ⟨N, hN, C, hC⟩
    have bij : Function.Bijective (N.subtype.coprod C.subtype) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        rintro ⟨n, c⟩ hnc
        change (n : ZMod 4 × ZMod 4) + (c : ZMod 4 × ZMod 4) = 0 at hnc
        have hn : (n : ZMod 4 × ZMod 4) ∈ N ⊓ C := by
          refine AddSubgroup.mem_inf.2 ⟨n.2, ?_⟩
          rw [eq_neg_of_add_eq_zero_left hnc]
          exact C.neg_mem c.2
        rw [hC.inf_eq_bot, AddSubgroup.mem_bot] at hn
        rw [hn, zero_add] at hnc
        exact Prod.ext (Subtype.ext hn) (Subtype.ext hnc)
      · intro w
        have : w ∈ N ⊔ C := by rw [hC.sup_eq_top]; trivial
        obtain ⟨n, hn, c, hc, e⟩ := AddSubgroup.mem_sup.1 this
        exact ⟨(⟨n, hn⟩, ⟨c, hc⟩), e⟩
    have idx : C.index = 2 := by
      have h1 := Nat.card_congr (Equiv.ofBijective _ bij)
      rw [Nat.card_prod, hN, card] at h1
      have h2 := C.card_mul_index
      rw [card] at h2
      have h3 : Nat.card C = 8 := by omega
      rw [h3] at h2; omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_addOrderOf_dvd_card' (G := N) 2 (by rw [hN])
    rw [← AddSubgroup.addOrderOf_coe, two] at ht
    have tC : (t : ZMod 4 × ZMod 4) ∈ C := by
      have : ∀ v : ZMod 4 × ZMod 4, v = (2, 0) ∨ v = (0, 2) ∨ v = (2, 2) →
          ∃ x : ZMod 4 × ZMod 4, (2 : ℕ) • x = v := by decide
      obtain ⟨x, hx⟩ := this _ ht
      rw [← hx]; exact half C idx x
    have : (t : ZMod 4 × ZMod 4) ∈ N ⊓ C := ⟨t.2, tC⟩
    rw [hC.inf_eq_bot, AddSubgroup.mem_bot] at this
    rw [this] at ht
    revert ht; decide

end Arche.Lessons.Sol.L8.B81
