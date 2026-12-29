import Mathlib
import Arche.Lessons.Nilpotent.CoprimeOrdersCommute

/-!
Certificates for the worked solutions of exercises 9 to 15 of "choose an extremal object" and of
exercise 1 of "compare sizes to force equality".
-/

namespace Arche.Lessons.Sol.L8.B57

open scoped Pointwise

/-! ### Exercise 9 -/

/-- Residues generate `ZMod n` exactly when their gcd with `n` is one. -/
theorem residues_generate_iff (n : ℕ) (s : Finset ℤ) :
    AddSubgroup.closure ((fun a : ℤ => (a : ZMod n)) '' (s : Set ℤ)) = ⊤ ↔
      Int.gcd (s.gcd id) n = 1 := by
  set g := s.gcd id with hg
  obtain ⟨d, hd⟩ : ∃ d : ℤ, AddSubgroup.zmultiples d = AddSubgroup.closure (s : Set ℤ) :=
    (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).1 inferInstance
  have hdg : d ∣ g := by
    refine Finset.dvd_gcd fun x hx => ?_
    have : x ∈ AddSubgroup.zmultiples d := hd ▸ AddSubgroup.subset_closure hx
    exact Int.mem_zmultiples_iff.1 this
  have hgd : g ∣ d := by
    have h1 : AddSubgroup.closure (s : Set ℤ) ≤ AddSubgroup.zmultiples g := by
      rw [AddSubgroup.closure_le]
      intro x hx
      exact Int.mem_zmultiples_iff.2 (Finset.gcd_dvd (f := id) hx)
    rw [← hd] at h1
    exact Int.mem_zmultiples_iff.1 (h1 (AddSubgroup.mem_zmultiples d))
  have himg : AddSubgroup.closure ((fun a : ℤ => (a : ZMod n)) '' (s : Set ℤ))
      = AddSubgroup.zmultiples (d : ZMod n) := by
    have := AddMonoidHom.map_closure (Int.castAddHom (ZMod n)) (s : Set ℤ)
    rw [show (fun a : ℤ => (a : ZMod n)) = (Int.castAddHom (ZMod n)) from rfl, ← this, ← hd,
      AddMonoidHom.map_zmultiples]
    rfl
  rw [himg, ← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · intro h
    have h1 : (1 : ZMod n) ∈ AddSubgroup.zmultiples (d : ZMod n) := h ▸ AddSubgroup.mem_top _
    obtain ⟨k, hk⟩ := h1
    have : ((k * d : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) := by
      simpa [zsmul_eq_mul] using hk
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    obtain ⟨m, hm⟩ := this
    obtain ⟨e, he⟩ := hdg
    refine IsCoprime.symm ⟨m, k * (d / g), ?_⟩
    have hdg' : d / g * g = d := Int.ediv_mul_cancel hgd
    have : k * (d / g) * g = k * d := by rw [mul_assoc, hdg']
    rw [this, mul_comm m]
    omega
  · rintro ⟨a, b, hab⟩
    obtain ⟨e, he⟩ := hgd
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
    have hbase : ((a * g : ℤ) : ZMod n) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod n)) hab
      simpa using this
    obtain ⟨f, hf⟩ := hdg
    refine ⟨y * a * f, ?_⟩
    show (y * a * f) • (d : ZMod n) = (y : ZMod n)
    rw [zsmul_eq_mul]
    have : (y * a * f) * d = y * (a * g) := by rw [hf]; ring
    have := congrArg (fun z : ℤ => (z : ZMod n)) this
    push_cast at this hbase ⊢
    rw [this, hbase, mul_one]

private lemma exists_prime_of_ne_top {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (K : Subgroup G) (hK : K ≠ ⊤) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ (∀ y ∈ K, y ^ (Nat.card G / p) = 1) ∧
      ∃ z : G, z ^ (Nat.card G / p) ≠ 1 := by
  have hidx : K.index ≠ 1 := fun h => hK (Subgroup.index_eq_one.1 h)
  have hp := Nat.minFac_prime hidx
  have hmul := K.card_mul_index
  have hpd : K.index.minFac ∣ Nat.card G :=
    (Nat.minFac_dvd _).trans (Dvd.intro_left _ hmul)
  refine ⟨_, hp, hpd, fun y hy => ?_, ?_⟩
  · apply orderOf_dvd_iff_pow_eq_one.1
    have h1 : orderOf y ∣ Nat.card K := K.orderOf_dvd_natCard hy
    refine h1.trans ?_
    obtain ⟨m, hm⟩ := Nat.minFac_dvd K.index
    refine Dvd.intro m ?_
    symm
    apply Nat.div_eq_of_eq_mul_left hp.pos
    rw [← hmul]
    conv_lhs => rw [hm]
    ring
  · obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    refine ⟨z, fun h => ?_⟩
    have h1 := orderOf_dvd_of_pow_eq_one h
    rw [hz] at h1
    have h2 := Nat.div_lt_self (Nat.card_pos (α := G)) hp.one_lt
    have h3 : 0 < Nat.card G / K.index.minFac :=
      Nat.div_pos (Nat.le_of_dvd Nat.card_pos hpd) hp.pos
    exact absurd (Nat.le_of_dvd h3 h1) (not_le.2 h2)

private lemma thirty_le {p q r n : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hn : 0 < n)
    (h1 : p ∣ n) (h2 : q ∣ n) (h3 : r ∣ n) : 30 ≤ n := by
  have cpq := (Nat.coprime_primes hp hq).2 hpq
  have cpr := (Nat.coprime_primes hp hr).2 hpr
  have cqr := (Nat.coprime_primes hq hr).2 hqr
  have h : p * q * r ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left cpr cqr)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd cpq h1 h2) h3
  refine le_trans ?_ (Nat.le_of_dvd hn h)
  have key : ∀ a b c : ℕ, a.Prime → b.Prime → c.Prime → a < b → b < c → 30 ≤ a * b * c := by
    intro a b c ha hb hc hab hbc
    have a2 := ha.two_le
    have b3 : 3 ≤ b := by omega
    have c4 : 4 ≤ c := by omega
    have c5 : 5 ≤ c := by
      rcases Nat.lt_or_ge c 5 with h | h
      · have : c = 4 := by omega
        subst this; exact absurd hc (by decide)
      · exact h
    calc 30 = 2 * 3 * 5 := rfl
      _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul a2 b3) c5
  rcases lt_or_gt_of_ne hpq with a | a <;> rcases lt_or_gt_of_ne hpr with b | b <;>
    rcases lt_or_gt_of_ne hqr with c | c
  all_goals first
    | omega
    | (have := key p q r hp hq hr (by omega) (by omega); linarith)
    | (have := key p r q hp hr hq (by omega) (by omega); linarith)
    | (have := key q p r hq hp hr (by omega) (by omega); linarith)
    | (have := key q r p hq hr hp (by omega) (by omega); linarith)
    | (have := key r p q hr hp hq (by omega) (by omega); linarith)
    | (have := key r q p hr hq hp (by omega) (by omega); linarith)

private lemma cyclic_lower_bound (G : Type*) [Group G] [Finite G] [IsCyclic G] [DecidableEq G]
    (S : Finset G) (hS : S.card = 3) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hmin : ∀ T ⊂ S, Subgroup.closure (T : Set G) ≠ ⊤) : 30 ≤ Nat.card G := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hS
  have key : ∀ x ∈ ({a, b, c} : Finset G), ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧
      (∀ y ∈ ({a, b, c} : Finset G), y ≠ x → y ^ (Nat.card G / p) = 1) ∧
      ∃ z : G, z ^ (Nat.card G / p) ≠ 1 := by
    intro x hx
    obtain ⟨p, hp, hd, hK, hz⟩ := exists_prime_of_ne_top _
      (hmin _ (Finset.erase_ssubset hx))
    exact ⟨p, hp, hd, fun y hy hne => hK y
      (Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hy⟩))), hz⟩
  have distinct : ∀ x ∈ ({a, b, c} : Finset G), ∀ x' ∈ ({a, b, c} : Finset G), x ≠ x' →
      ∀ p : ℕ, (∀ y ∈ ({a, b, c} : Finset G), y ≠ x → y ^ (Nat.card G / p) = 1) →
      (∀ y ∈ ({a, b, c} : Finset G), y ≠ x' → y ^ (Nat.card G / p) = 1) →
      (∃ z : G, z ^ (Nat.card G / p) ≠ 1) → False := by
    intro x _ x' _ hne p h1 h2 ⟨z, hz⟩
    let : CommGroup G := IsCyclic.commGroup
    have : Subgroup.closure (({a, b, c} : Finset G) : Set G)
        ≤ (powMonoidHom (Nat.card G / p) : G →* G).ker := by
      rw [Subgroup.closure_le]
      intro y hy
      rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply]
      by_cases h : y = x
      · exact h2 y hy (h ▸ hne)
      · exact h1 y hy h
    rw [hgen] at this
    exact hz (this (Subgroup.mem_top z))
  obtain ⟨p, hp, pd, pk, pz⟩ := key a (by simp)
  obtain ⟨q, hq, qd, qk, _⟩ := key b (by simp)
  obtain ⟨r, hr, rd, rk, _⟩ := key c (by simp)
  refine thirty_le hp hq hr ?_ ?_ ?_ Nat.card_pos pd qd rd
  · intro h; subst h; exact distinct a (by simp) b (by simp) hab p pk qk pz
  · intro h; subst h; exact distinct a (by simp) c (by simp) hac p pk rk pz
  · intro h; subst h
    obtain ⟨_, _, _, _, qz⟩ := key b (by simp)
    have pz' : ∃ z : G, z ^ (Nat.card G / q) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨z, hz⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
      have h1 := orderOf_dvd_of_pow_eq_one (hcon z)
      rw [hz] at h1
      have h2 := Nat.div_lt_self (Nat.card_pos (α := G)) hq.one_lt
      have h3 : 0 < Nat.card G / q := Nat.div_pos (Nat.le_of_dvd Nat.card_pos qd) hq.pos
      exact absurd (Nat.le_of_dvd h3 h1) (not_le.2 h2)
    exact distinct b (by simp) c (by simp) hbc q qk rk pz'

open Multiplicative in
private lemma witness30 :
    let S : Finset (Multiplicative (ZMod 30)) := {ofAdd 6, ofAdd 10, ofAdd 15}
    S.card = 3 ∧ Subgroup.closure (S : Set (Multiplicative (ZMod 30))) = ⊤ ∧
      ∀ T ⊂ S, Subgroup.closure (T : Set (Multiplicative (ZMod 30))) ≠ ⊤ := by
  intro S
  refine ⟨by decide, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hg : (ofAdd 1 : Multiplicative (ZMod 30)) ∈ Subgroup.closure (S : Set _) := by
      have h : (ofAdd 1 : Multiplicative (ZMod 30)) = ofAdd 6 * ofAdd 10 * ofAdd 15 := by decide
      rw [h]
      refine mul_mem (mul_mem ?_ ?_) ?_ <;> exact Subgroup.subset_closure (by simp [S])
    have h : ∀ x : Multiplicative (ZMod 30), x = ofAdd 1 ^ (toAdd x).val := by decide
    rw [h x]
    exact pow_mem hg _
  · intro T hT htop
    obtain ⟨x, hxS, hxT⟩ := Finset.exists_of_ssubset hT
    have bound : ∀ m : ℕ, (∀ y ∈ S, y ≠ x → y ^ m = 1) →
        (ofAdd 1 : Multiplicative (ZMod 30)) ^ m ≠ 1 → False := by
      intro m h1 h2
      have : Subgroup.closure (T : Set (Multiplicative (ZMod 30)))
          ≤ (powMonoidHom m : Multiplicative (ZMod 30) →* _).ker := by
        rw [Subgroup.closure_le]
        intro y hy
        rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply]
        exact h1 y (hT.subset hy) (fun h => hxT (h ▸ hy))
      rw [htop] at this
      exact h2 (this (Subgroup.mem_top _))
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl
    · exact bound 6 (by decide) (by decide)
    · exact bound 10 (by decide) (by decide)
    · exact bound 15 (by decide) (by decide)

open Multiplicative in
/-- `x.tech.choose-an-extremal-object.09.solution` -/
theorem smallest_cyclic_three_generators :
    (IsCyclic (Multiplicative (ZMod 30)) ∧ Nat.card (Multiplicative (ZMod 30)) = 30 ∧
      (let S : Finset (Multiplicative (ZMod 30)) := {ofAdd 6, ofAdd 10, ofAdd 15}
       S.card = 3 ∧ Subgroup.closure (S : Set (Multiplicative (ZMod 30))) = ⊤ ∧
        ∀ T ⊂ S, Subgroup.closure (T : Set (Multiplicative (ZMod 30))) ≠ ⊤)) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G] [DecidableEq G] (S : Finset G),
      S.card = 3 → Subgroup.closure (S : Set G) = ⊤ →
      (∀ T ⊂ S, Subgroup.closure (T : Set G) ≠ ⊤) → 30 ≤ Nat.card G) ∧
    (∀ (n : ℕ) (s : Finset ℤ),
      AddSubgroup.closure ((fun a : ℤ => (a : ZMod n)) '' (s : Set ℤ)) = ⊤ ↔
        Int.gcd (s.gcd id) n = 1) :=
  ⟨⟨inferInstance, by simp, witness30⟩,
    fun G _ _ _ _ S h1 h2 h3 => cyclic_lower_bound G S h1 h2 h3, residues_generate_iff⟩

/-! ### Exercise 10 -/

private lemma centralizer_eq_iff {G : Type*} [Group G] (H : Subgroup G) :
    Subgroup.centralizer (H : Set G) = H ↔
      (IsMulCommutative H ∧ ∀ K : Subgroup G, IsMulCommutative K → H ≤ K → K = H) := by
  constructor
  · intro h
    refine ⟨?_, fun K hK hle => le_antisymm ?_ hle⟩
    · exact Subgroup.le_centralizer_iff_isMulCommutative.1 h.ge
    · have h1 : K ≤ Subgroup.centralizer (K : Set G) :=
        Subgroup.le_centralizer_iff_isMulCommutative.2 hK
      exact h1.trans ((Subgroup.centralizer_le (SetLike.coe_subset_coe.2 hle)).trans h.le)
  · rintro ⟨hH, hmax⟩
    have hle : H ≤ Subgroup.centralizer (H : Set G) :=
      Subgroup.le_centralizer_iff_isMulCommutative.2 hH
    refine le_antisymm (fun x hx => ?_) hle
    have hcomm : ∀ a ∈ (insert x (H : Set G)), ∀ b ∈ (insert x (H : Set G)), a * b = b * a := by
      intro a ha b hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hx b hb).symm
      · exact hx a ha
      · exact (hle hb a ha)
    have hK := Subgroup.isMulCommutative_closure (k := insert x (H : Set G))
      (fun a ha b hb _ => hcomm a ha b hb)
    have := hmax _ hK (fun y hy => Subgroup.subset_closure (Set.mem_insert_of_mem _ hy))
    rw [← this]
    exact Subgroup.subset_closure (Set.mem_insert _ _)

private abbrev S3 := Equiv.Perm (Fin 3)

private lemma s3_abelian (H : Subgroup S3) :
    IsMulCommutative H ↔ H = ⊥ ∨ H = Subgroup.zpowers (Equiv.swap 0 1) ∨
      H = Subgroup.zpowers (Equiv.swap 0 2) ∨ H = Subgroup.zpowers (Equiv.swap 1 2) ∨
      H = alternatingGroup (Fin 3) := by
  constructor
  · intro hH
    by_cases h : H = ⊥
    · exact Or.inl h
    right
    obtain ⟨⟨x, hx⟩, h1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h
    have hx1 : x ≠ 1 := fun e => h1 (Subtype.ext e)
    have dec : ∀ x y : S3, x ≠ 1 → x * y = y * x → y = 1 ∨ y = x ∨ y = x⁻¹ := by decide
    have hz : H = Subgroup.zpowers x := by
      refine le_antisymm (fun y hy => ?_) (Subgroup.zpowers_le.2 hx)
      have hc : x * y = y * x :=
        congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : H) ⟨y, hy⟩)
      rcases dec _ _ hx1 hc with rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · exact inv_mem (Subgroup.mem_zpowers _)
    have cases : ∀ x : S3, x ≠ 1 → x = Equiv.swap 0 1 ∨ x = Equiv.swap 0 2 ∨
        x = Equiv.swap 1 2 ∨ (x ∈ alternatingGroup (Fin 3)) := by
      simp only [Equiv.Perm.mem_alternatingGroup]; decide
    rcases cases _ hx1 with e | e | e | e
    · exact Or.inl (e ▸ hz)
    · exact Or.inr (Or.inl (e ▸ hz))
    · exact Or.inr (Or.inr (Or.inl (e ▸ hz)))
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [hz]
      refine le_antisymm (Subgroup.zpowers_le.2 e) (fun y hy => ?_)
      have d2 : ∀ x y : S3, x ≠ 1 → x ∈ alternatingGroup (Fin 3) →
          y ∈ alternatingGroup (Fin 3) → y = 1 ∨ y = x ∨ y = x⁻¹ := by
        simp only [Equiv.Perm.mem_alternatingGroup]; decide
      rcases d2 _ _ hx1 e hy with rfl | rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · exact inv_mem (Subgroup.mem_zpowers _)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    · have d : ∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3),
          a * b = b * a := by
        simp only [Equiv.Perm.mem_alternatingGroup]; decide
      exact ⟨⟨fun a b => Subtype.ext (d a.1 a.2 b.1 b.2)⟩⟩

/-- `x.tech.choose-an-extremal-object.10.solution` -/
theorem self_centralising_abelian :
    (∀ (G : Type*) [Group G] [Finite G], ∃ H : Subgroup G,
      IsMulCommutative H ∧ Subgroup.centralizer (H : Set G) = H) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), Subgroup.centralizer (H : Set G) = H ↔
      (IsMulCommutative H ∧ ∀ K : Subgroup G, IsMulCommutative K → H ≤ K → K = H)) ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 3)), IsMulCommutative H ↔
      H = ⊥ ∨ H = Subgroup.zpowers (Equiv.swap 0 1) ∨
      H = Subgroup.zpowers (Equiv.swap 0 2) ∨ H = Subgroup.zpowers (Equiv.swap 1 2) ∨
      H = alternatingGroup (Fin 3)) ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 3)), Subgroup.centralizer (H : Set (Equiv.Perm (Fin 3))) = H ↔
      H = Subgroup.zpowers (Equiv.swap 0 1) ∨
      H = Subgroup.zpowers (Equiv.swap 0 2) ∨ H = Subgroup.zpowers (Equiv.swap 1 2) ∨
      H = alternatingGroup (Fin 3)) ∧
    (Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 ∧
      Nat.card (alternatingGroup (Fin 3)) = 3) ∧
    Subgroup.centralizer ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) = ⊤ := by
  have hbot : Subgroup.centralizer ((⊥ : Subgroup S3) : Set S3) = ⊤ := by
    refine eq_top_iff.2 fun x _ y hy => ?_
    rw [SetLike.mem_coe, Subgroup.mem_bot] at hy
    simp [hy]
  have card2 : ∀ a b : Fin 3, a ≠ b → Nat.card (Subgroup.zpowers (Equiv.swap a b)) = 2 := by
    intro a b hab
    rw [Nat.card_zpowers]
    exact (Equiv.Perm.IsSwap.orderOf ⟨a, b, hab, rfl⟩)
  have cardA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨fun G _ _ => ?_, fun G _ H => centralizer_eq_iff H, s3_abelian, fun H => ?_,
    ⟨card2 0 1 (by decide), cardA⟩, hbot⟩
  · have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    obtain ⟨H, -, hH⟩ := (Set.toFinite {H : Subgroup G | IsMulCommutative H}).exists_le_maximal
      (show (⊥ : Subgroup G) ∈ {H : Subgroup G | IsMulCommutative H} from
        (inferInstance : IsMulCommutative (⊥ : Subgroup G)))
    exact ⟨H, hH.1, (centralizer_eq_iff H).2
      ⟨hH.1, fun K hK hle => le_antisymm (hH.2 hK hle) hle⟩⟩
  · have notbot : Subgroup.centralizer ((⊥ : Subgroup S3) : Set S3) ≠ ⊥ := by
      intro h
      have : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.centralizer ((⊥ : Subgroup S3) : Set S3) := by
        intro y hy
        rw [SetLike.mem_coe, Subgroup.mem_bot] at hy
        simp [hy]
      rw [h, Subgroup.mem_bot] at this
      exact absurd this (by decide)
    have self : ∀ H : Subgroup S3, (H = Subgroup.zpowers (Equiv.swap 0 1) ∨
        H = Subgroup.zpowers (Equiv.swap 0 2) ∨ H = Subgroup.zpowers (Equiv.swap 1 2) ∨
        H = alternatingGroup (Fin 3)) → Subgroup.centralizer (H : Set S3) = H := by
      intro H hH
      have hab : IsMulCommutative H := (s3_abelian H).2 (Or.inr hH)
      refine (centralizer_eq_iff H).2 ⟨hab, fun K hK hle => ?_⟩
      have h2 : Nat.card H = 2 ∨ Nat.card H = 3 := by
        rcases hH with rfl | rfl | rfl | rfl
        · exact Or.inl (card2 _ _ (by decide))
        · exact Or.inl (card2 _ _ (by decide))
        · exact Or.inl (card2 _ _ (by decide))
        · exact Or.inr cardA
      have hd := Subgroup.card_dvd_of_le hle
      have hK' : Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 3 := by
        rcases (s3_abelian K).1 hK with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl (card2 _ _ (by decide)))
        · exact Or.inr (Or.inl (card2 _ _ (by decide)))
        · exact Or.inr (Or.inl (card2 _ _ (by decide)))
        · exact Or.inr (Or.inr cardA)
      have : Nat.card K ≤ Nat.card H := by
        rcases h2 with h2 | h2 <;> rcases hK' with h3 | h3 | h3 <;> rw [h2, h3] at hd ⊢ <;> omega
      exact (Subgroup.eq_of_le_of_card_ge hle this).symm
    refine ⟨fun h => ?_, self H⟩
    have hab := ((centralizer_eq_iff H).1 h).1
    rcases (s3_abelian H).1 hab with rfl | h'
    · exact absurd h notbot
    · exact h'

/-! ### Exercise 11 -/

/-- `x.tech.choose-an-extremal-object.11.solution` -/
theorem union_of_conjugates_proper {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hH : H ≠ ⊤) :
    let C : Set (Subgroup G) := Set.range (fun g : G => H.map (MulAut.conj g).toMonoidHom)
    let U : Set G := {x | ∃ g : G, x ∈ H.map (MulAut.conj g).toMonoidHom}
    Nat.card C = (Subgroup.normalizer (H : Set G)).index ∧ (Subgroup.normalizer (H : Set G)).index ≤ H.index ∧
      U.ncard ≤ 1 + H.index * (Nat.card H - 1) ∧
      1 + H.index * (Nat.card H - 1) = Nat.card G - H.index + 1 ∧ 2 ≤ H.index ∧
      U.ncard ≤ Nat.card G - 1 ∧ ∃ x : G, ∀ g : G, x ∉ H.map (MulAut.conj g).toMonoidHom := by
  classical
  have := Fintype.ofFinite G
  intro C U
  have hfin : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have hC : Nat.card C = (Subgroup.normalizer (H : Set G)).index := by
    have key : ∀ a b : G, H.map (MulAut.conj a).toMonoidHom = H.map (MulAut.conj b).toMonoidHom
        ↔ a⁻¹ * b ∈ (Subgroup.normalizer (H : Set G)) := by
      intro a b
      have mem : ∀ (g x : G), x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ H := by
        intro g x
        rw [Subgroup.mem_map_equiv]
        simp [MulAut.conj_symm_apply]
      rw [Subgroup.mem_normalizer_iff]
      constructor
      · intro h x
        have := SetLike.ext_iff.1 h (b * x * b⁻¹)
        rw [mem, mem] at this
        have e1 : b⁻¹ * (b * x * b⁻¹) * b = x := by group
        have e2 : a⁻¹ * (b * x * b⁻¹) * a = a⁻¹ * b * x * (a⁻¹ * b)⁻¹ := by group
        rw [e1, e2] at this
        exact this.symm
      · intro h
        ext x
        rw [mem, mem]
        have := h (b⁻¹ * x * b)
        have e : a⁻¹ * b * (b⁻¹ * x * b) * (a⁻¹ * b)⁻¹ = a⁻¹ * x * a := by group
        rw [e] at this
        exact this.symm
    let f : G ⧸ (Subgroup.normalizer (H : Set G)) → C :=
      Quotient.lift (fun g => (⟨_, g, rfl⟩ : C)) (fun a b hab =>
        Subtype.ext ((key a b).2 (QuotientGroup.leftRel_apply.1 hab)))
    have hf : Function.Bijective f := by
      constructor
      · intro x y hxy
        induction x using Quotient.inductionOn with | _ a => ?_
        induction y using Quotient.inductionOn with | _ b => ?_
        exact QuotientGroup.eq.2 ((key a b).1 (congrArg Subtype.val hxy))
      · rintro ⟨_, g, rfl⟩
        exact ⟨QuotientGroup.mk g, rfl⟩
    exact (Nat.card_eq_of_bijective f hf).symm
  have hle : (Subgroup.normalizer (H : Set G)).index ≤ H.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le Subgroup.le_normalizer)
  have h2 : 2 ≤ H.index := by
    have h0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h1 : H.index ≠ 1 := fun h => hH (Subgroup.index_eq_one.1 h)
    omega
  have hcardH : 0 < Nat.card H := Nat.card_pos
  have hmul : H.index * Nat.card H = Nat.card G := by
    rw [mul_comm]; exact H.card_mul_index
  have heq : 1 + H.index * (Nat.card H - 1) = Nat.card G - H.index + 1 := by
    rw [Nat.mul_sub_one, hmul, add_comm]
  have hU : U.ncard ≤ 1 + H.index * (Nat.card H - 1) := by
    have hCfin : C.Finite := Set.toFinite _
    have sub : U ⊆ {1} ∪ ⋃ K ∈ hCfin.toFinset, ((K : Set G) \ {1}) := by
      rintro x ⟨g, hg⟩
      by_cases hx : x = 1
      · exact Or.inl hx
      · refine Or.inr (Set.mem_biUnion (x := H.map (MulAut.conj g).toMonoidHom) ?_ ⟨hg, hx⟩)
        exact hCfin.mem_toFinset.2 ⟨g, rfl⟩
    refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_singleton]
    refine Nat.add_le_add_left ?_ 1
    refine (Finset.set_ncard_biUnion_le _ _).trans ?_
    have each : ∀ K ∈ hCfin.toFinset, ((K : Set G) \ {1}).ncard = Nat.card H - 1 := by
      intro K hK
      obtain ⟨g, rfl⟩ := hCfin.mem_toFinset.1 hK
      rw [Set.ncard_sdiff_singleton_of_mem (one_mem _)]
      congr 1
      rw [← Nat.card_coe_set_eq]
      exact Subgroup.card_map_of_injective (MulAut.conj g).injective
    rw [Finset.sum_congr rfl each, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    rw [← Set.ncard_eq_toFinset_card C hCfin, ← Nat.card_coe_set_eq, hC]
    exact hle
  have hidx : H.index ≤ Nat.card G := by
    rw [← hmul]; exact Nat.le_mul_of_pos_right _ hcardH
  have hlt : U.ncard ≤ Nat.card G - 1 := by omega
  refine ⟨hC, hle, hU, heq, h2, hlt, ?_⟩
  by_contra hcon
  push Not at hcon
  have : U = Set.univ := Set.eq_univ_of_forall hcon
  rw [this, Set.ncard_univ] at hlt
  have := Nat.card_pos (α := G)
  omega

/-! ### Exercise 12 -/

/-- `x.tech.choose-an-extremal-object.12.solution` -/
theorem cyclic_of_few_roots {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (h : ∀ n : ℕ, 0 < n → (Finset.univ.filter fun a : G => a ^ n = 1).card ≤ n) :
    IsCyclic G ∧
    (∀ d ∈ (Fintype.card G).divisors,
      (Finset.univ.filter fun a : G => orderOf a = d).card = d.totient) ∧
    (∑ d ∈ (Fintype.card G).divisors, (Finset.univ.filter fun a : G => orderOf a = d).card)
      = Fintype.card G ∧
    (∑ d ∈ (Fintype.card G).divisors, d.totient) = Fintype.card G ∧
    (∃ a : G, orderOf a = Fintype.card G) ∧
    (∀ a : G, (∀ x : G, x ^ orderOf a = 1) → Subgroup.zpowers a = ⊤) := by
  have hc : IsCyclic G := isCyclic_of_card_pow_eq_one_le h
  have hpsi : ∀ d ∈ (Fintype.card G).divisors,
      (Finset.univ.filter fun a : G => orderOf a = d).card = d.totient := fun d hd =>
    IsCyclic.card_orderOf_eq_totient (Nat.mem_divisors.1 hd).1
  refine ⟨hc, hpsi, ?_, Nat.sum_totient _, ?_, fun a ha => ?_⟩
  · rw [Finset.sum_congr rfl hpsi, Nat.sum_totient]
  · obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    exact ⟨a, by rw [ha, Nat.card_eq_fintype_card]⟩
  · apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers]
    refine le_antisymm ?_ ?_
    · rw [Nat.card_eq_fintype_card]; exact orderOf_le_card_univ
    · rw [Nat.card_eq_fintype_card]
      have := h (orderOf a) (orderOf_pos a)
      rwa [Finset.filter_true_of_mem (fun x _ => ha x), Finset.card_univ] at this

/-! ### Exercise 13 -/

private lemma orders_of {G : Type*} [Group G] [Fintype G] [DecidableEq G] (L : Finset ℕ)
    (h1 : ∀ x : G, ∃ n ∈ L, 0 < n ∧ x ^ n = 1 ∧ ∀ m < n, 0 < m → x ^ m ≠ 1)
    (h2 : ∀ n ∈ L, ∃ x : G, 0 < n ∧ x ^ n = 1 ∧ ∀ m < n, 0 < m → x ^ m ≠ 1) :
    Finset.univ.image (orderOf : G → ℕ) = L ∧ Finset.univ.sup (orderOf : G → ℕ) = L.sup id ∧
      Monoid.exponent G = L.lcm id := by
  have h : Finset.univ.image (orderOf : G → ℕ) = L := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨n, hn, h0, h⟩ := h1 x
      rwa [(orderOf_eq_iff h0).2 h]
    · intro hn
      obtain ⟨x, h0, h⟩ := h2 n hn
      exact ⟨x, (orderOf_eq_iff h0).2 h⟩
  refine ⟨h, ?_, ?_⟩
  · rw [← h, Finset.sup_image]; rfl
  · rw [← h, Finset.lcm_image, ← Monoid.lcm_orderOf_eq_exponent]; rfl

private lemma exists_orderOf_eq_exponent (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ a : G, orderOf a = Monoid.exponent G := by
  have he : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hg : ∀ p ∈ (Monoid.exponent G).primeFactors,
      ∃ g : G, orderOf g = p ^ (Monoid.exponent G).factorization p := by
    intro p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact (Fact.out : p.Prime).exists_orderOf_eq_pow_factorization_exponent G
  have step : ∀ t : Finset ℕ, t ⊆ (Monoid.exponent G).primeFactors →
      ∃ a : G, orderOf a = ∏ p ∈ t, p ^ (Monoid.exponent G).factorization p := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by simp⟩
    | insert p t hp ih =>
      intro hsub
      obtain ⟨a, ha⟩ := ih ((Finset.subset_insert _ _).trans hsub)
      obtain ⟨g, hg'⟩ := hg p (hsub (Finset.mem_insert_self _ _))
      have cop : (orderOf g).Coprime (orderOf a) := by
        rw [hg', ha]
        refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow _ _ ?_
        exact (Nat.coprime_primes
          (Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self _ _)))
          (Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_of_mem hq)))).2
          (fun e => hp (e ▸ hq))
      have com : Commute g a :=
        Arche.Lessons.Nilpotent.CoprimeOrdersCommute.centralCommutatorOfCoprimeOrder G g a
          (isOfFinOrder_of_finite g) (isOfFinOrder_of_finite a) cop
      refine ⟨g * a, ?_⟩
      rw [com.orderOf_mul_eq_mul_orderOf_of_coprime cop, Finset.prod_insert hp, hg', ha]
  obtain ⟨a, ha⟩ := step _ subset_rfl
  refine ⟨a, ha.trans ?_⟩
  exact (Nat.prod_primeFactors_pow_factorization he).symm

private lemma max_dvd_exponent (G : Type*) [Group G] [Fintype G] :
    Finset.univ.sup (orderOf : G → ℕ) ∣ Monoid.exponent G := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨(1 : G), Finset.mem_univ _⟩
    (orderOf : G → ℕ)
  rw [hx]; exact Monoid.order_dvd_exponent x

private lemma max_eq_exponent_of (G : Type*) [Group G] [Fintype G] (a : G)
    (ha : orderOf a = Monoid.exponent G) :
    Finset.univ.sup (orderOf : G → ℕ) = Monoid.exponent G := by
  refine le_antisymm (Finset.sup_le fun x _ => ?_) (ha ▸ Finset.le_sup (Finset.mem_univ a))
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
    (Monoid.order_dvd_exponent x)

private lemma cyclic_of_pq {G : Type*} [Group G] [Fintype G] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hc : Nat.card G = p * q)
    (h : Finset.univ.sup (orderOf : G → ℕ) = Monoid.exponent G) : IsCyclic G := by
  have := Fact.mk hp
  have := Fact.mk hq
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hc ▸ dvd_mul_right p q)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hc ▸ dvd_mul_left q p)
  have hdvd : p * q ∣ Monoid.exponent G :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq)
      (ha ▸ Monoid.order_dvd_exponent a) (hb ▸ Monoid.order_dvd_exponent b)
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨(1 : G), Finset.mem_univ _⟩
    (orderOf : G → ℕ)
  rw [h] at hx
  refine isCyclic_of_orderOf_eq_card x (Nat.dvd_antisymm (orderOf_dvd_natCard x) ?_)
  rw [hc, ← hx]; exact hdvd

private lemma small_nilpotent (G : Type*) [Group G] [Fintype G] (hc : Nat.card G < 12)
    (h : Finset.univ.sup (orderOf : G → ℕ) = Monoid.exponent G) : Group.IsNilpotent G := by
  have pg : ∀ p k : ℕ, p.Prime → Nat.card G = p ^ k → Group.IsNilpotent G := by
    intro p k hp hk
    have := Fact.mk hp
    exact (IsPGroup.of_card hk).isNilpotent
  have pq : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nat.card G = p * q →
      Group.IsNilpotent G := by
    intro p q hp hq hpq hk
    have := cyclic_of_pq hp hq hpq hk h
    let : CommGroup G := IsCyclic.commGroup
    infer_instance
  have pos : 0 < Nat.card G := Nat.card_pos
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 ∨
      Nat.card G = 6 ∨ Nat.card G = 7 ∨ Nat.card G = 8 ∨ Nat.card G = 9 ∨ Nat.card G = 10 ∨
      Nat.card G = 11 := by omega
  rcases this with e | e | e | e | e | e | e | e | e | e | e
  · exact pg 2 0 Nat.prime_two e
  · exact pg 2 1 Nat.prime_two e
  · exact pg 3 1 Nat.prime_three e
  · exact pg 2 2 Nat.prime_two e
  · exact pg 5 1 Nat.prime_five e
  · exact pq 2 3 Nat.prime_two Nat.prime_three (by decide) e
  · exact pg 7 1 (by norm_num) e
  · exact pg 2 3 Nat.prime_two e
  · exact pg 3 2 Nat.prime_three e
  · exact pq 2 5 Nat.prime_two Nat.prime_five (by decide) e
  · exact pg 11 1 (by norm_num) e

open DihedralGroup QuaternionGroup in
/-- `x.tech.choose-an-extremal-object.13.solution` -/
theorem max_order_and_exponent :
    (let m : ∀ (G : Type) [Group G] [Fintype G], ℕ := fun G _ _ =>
        Finset.univ.sup (orderOf : G → ℕ)
     (Finset.univ.image (orderOf : Equiv.Perm (Fin 3) → ℕ) = {1, 2, 3} ∧
        m (Equiv.Perm (Fin 3)) = 3 ∧ Monoid.exponent (Equiv.Perm (Fin 3)) = 6) ∧
     (Finset.univ.image (orderOf : DihedralGroup 4 → ℕ) = {1, 2, 4} ∧
        m (DihedralGroup 4) = 4 ∧ Monoid.exponent (DihedralGroup 4) = 4) ∧
     (Finset.univ.image (orderOf : QuaternionGroup 2 → ℕ) = {1, 2, 4} ∧
        m (QuaternionGroup 2) = 4 ∧ Monoid.exponent (QuaternionGroup 2) = 4) ∧
     (Finset.univ.image (orderOf : alternatingGroup (Fin 4) → ℕ) = {1, 2, 3} ∧
        m (alternatingGroup (Fin 4)) = 3 ∧ Monoid.exponent (alternatingGroup (Fin 4)) = 6) ∧
     (Finset.univ.image (orderOf : DihedralGroup 6 → ℕ) = {1, 2, 3, 6} ∧
        m (DihedralGroup 6) = 6 ∧ Monoid.exponent (DihedralGroup 6) = 6) ∧
     (Finset.univ.image (orderOf : Equiv.Perm (Fin 4) → ℕ) = {1, 2, 3, 4} ∧
        m (Equiv.Perm (Fin 4)) = 4 ∧ Monoid.exponent (Equiv.Perm (Fin 4)) = 12)) ∧
    (orderOf (r 1 : DihedralGroup 6) = 6 ∧ orderOf (r 5 : DihedralGroup 6) = 6 ∧
      (r 1 : DihedralGroup 6)⁻¹ = r 5 ∧
      orderOf (r 2 : DihedralGroup 6) = 3 ∧ orderOf (r 4 : DihedralGroup 6) = 3 ∧
      orderOf (r 3 : DihedralGroup 6) = 2 ∧ ∀ i : ZMod 6, orderOf (sr i) = 2) ∧
    (∀ (G : Type*) [Group G] [Fintype G],
      Finset.univ.lcm (orderOf : G → ℕ) = Monoid.exponent G ∧
      Finset.univ.sup (orderOf : G → ℕ) ∣ Monoid.exponent G) ∧
    (∀ (G : Type*) [Group G] [Fintype G] [Group.IsNilpotent G],
      Finset.univ.sup (orderOf : G → ℕ) = Monoid.exponent G) ∧
    (Group.IsNilpotent (DihedralGroup 4) ∧ Group.IsNilpotent (QuaternionGroup 2)) ∧
    (¬ Group.IsNilpotent (DihedralGroup 6) ∧ Nat.card (DihedralGroup 6) = 12 ∧
      orderOf (r 2 : DihedralGroup 6) = 3 ∧ orderOf (sr 0 : DihedralGroup 6) = 2 ∧
      sr 0 * r 2 * sr 0 = (r 4 : DihedralGroup 6) ∧ (r 4 : DihedralGroup 6) ≠ r 2 ∧
      ¬ Commute (r 2 : DihedralGroup 6) (sr 0)) ∧
    (∀ (G : Type*) [Group G] [Fintype G], Nat.card G < 12 →
      Finset.univ.sup (orderOf : G → ℕ) = Monoid.exponent G → Group.IsNilpotent G) ∧
    (∀ (G : Type*) [Group G] [Fintype G] (p q : ℕ), p.Prime → q.Prime → p ≠ q →
      Nat.card G = p * q → Finset.univ.sup (orderOf : G → ℕ) = Monoid.exponent G →
      IsCyclic G) ∧
    (¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧ ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) ∧
      ¬ Group.IsNilpotent (Equiv.Perm (Fin 4))) ∧
    (Finset.univ.sup (orderOf : DihedralGroup 5 → ℕ) = 5 ∧
      Monoid.exponent (DihedralGroup 5) = 10 ∧ ¬ Group.IsNilpotent (DihedralGroup 5)) ∧
    (Nat.card (QuaternionGroup 3) = 12 ∧
      (∃ b c : QuaternionGroup 3, orderOf b = 4 ∧ orderOf c = 3 ∧
        (Subgroup.zpowers c).Normal ∧ b * c * b⁻¹ = c⁻¹) ∧
      Finset.univ.sup (orderOf : QuaternionGroup 3 → ℕ) = 6 ∧
      Monoid.exponent (QuaternionGroup 3) = 12 ∧ ¬ Group.IsNilpotent (QuaternionGroup 3)) ∧
    (∀ (G : Type*) [Group G] [Fintype G],
      Finset.univ.sup (orderOf : G → ℕ) = Monoid.exponent G ↔
        ∃ x : G, orderOf x = Monoid.exponent G) := by
  have S3o := orders_of (G := Equiv.Perm (Fin 3)) {1, 2, 3} (by decide) (by decide)
  have D4o := orders_of (G := DihedralGroup 4) {1, 2, 4} (by decide) (by decide)
  have Q8o := orders_of (G := QuaternionGroup 2) {1, 2, 4} (by decide) (by decide)
  have A4o := orders_of (G := alternatingGroup (Fin 4)) {1, 2, 3} (by decide) (by decide)
  have D6o := orders_of (G := DihedralGroup 6) {1, 2, 3, 6} (by decide) (by decide)
  have S4o := orders_of (G := Equiv.Perm (Fin 4)) {1, 2, 3, 4} (by decide) (by decide)
  have D5o := orders_of (G := DihedralGroup 5) {1, 2, 5} (by decide) (by decide)
  have T := orders_of (G := QuaternionGroup 3) {1, 2, 3, 4, 6} (by decide) (by decide)
  have nil : ∀ (G : Type) [Group G] [Fintype G] [Group.IsNilpotent G],
      Finset.univ.sup (orderOf : G → ℕ) = Monoid.exponent G := by
    intro G _ _ _
    obtain ⟨a, ha⟩ := exists_orderOf_eq_exponent G
    exact max_eq_exponent_of G a ha
  have notnil : ∀ (G : Type) [Group G] [Fintype G],
      Finset.univ.sup (orderOf : G → ℕ) ≠ Monoid.exponent G → ¬ Group.IsNilpotent G :=
    fun G _ _ h _ => h (nil G)
  have o : ∀ (x : DihedralGroup 6) (n : ℕ), (0 < n ∧ x ^ n = 1 ∧ ∀ m < n, 0 < m → x ^ m ≠ 1) →
      orderOf x = n := fun x n h => (orderOf_eq_iff h.1).2 h.2
  have D6c : ¬ Commute (r 2 : DihedralGroup 6) (sr 0) := by
    unfold Commute SemiconjBy; decide
  refine ⟨⟨S3o, D4o, Q8o, A4o, D6o, S4o⟩, ⟨o _ _ (by decide), o _ _ (by decide), by decide,
    o _ _ (by decide), o _ _ (by decide), o _ _ (by decide),
    fun i => o _ _ ((by decide : ∀ i : ZMod 6, 0 < 2 ∧ (sr i : DihedralGroup 6) ^ 2 = 1 ∧
      ∀ m < 2, 0 < m → (sr i : DihedralGroup 6) ^ m ≠ 1) i)⟩,
    fun G _ _ => ⟨by rw [← Monoid.lcm_orderOf_eq_exponent], max_dvd_exponent G⟩,
    fun G _ _ _ => ?_, ?_, ?_, fun G _ _ => small_nilpotent G,
    fun G _ _ p q hp hq hpq => cyclic_of_pq hp hq hpq, ?_, ?_, ?_, fun G _ _ => ?_⟩
  · obtain ⟨a, ha⟩ := exists_orderOf_eq_exponent G
    exact max_eq_exponent_of G a ha
  · have h4 : IsPGroup 2 (DihedralGroup 4) :=
      IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl)
    have h8 : IsPGroup 2 (QuaternionGroup 2) :=
      IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card]; rfl)
    exact ⟨h4.isNilpotent, h8.isNilpotent⟩
  · refine ⟨fun h => D6c ?_, by rw [DihedralGroup.nat_card], o _ _ (by decide),
      o _ _ (by decide), by decide, by decide, D6c⟩
    refine Arche.Lessons.Nilpotent.CoprimeOrdersCommute.centralCommutatorOfCoprimeOrder _ _ _
      (isOfFinOrder_of_finite _) (isOfFinOrder_of_finite _) ?_
    rw [o (r 2) 3 (by decide), o (sr 0) 2 (by decide)]
    decide
  · refine ⟨notnil _ ?_, notnil _ ?_, notnil _ ?_⟩
    · rw [S3o.2.1, S3o.2.2]; decide
    · rw [A4o.2.1, A4o.2.2]; decide
    · rw [S4o.2.1, S4o.2.2]; decide
  · refine ⟨D5o.2.1, D5o.2.2, notnil _ ?_⟩
    rw [D5o.2.1, D5o.2.2]; decide
  · have ob : orderOf (xa 0 : QuaternionGroup 3) = 4 := orderOf_xa 0
    have oc : orderOf (a 2 : QuaternionGroup 3) = 3 :=
      (orderOf_eq_iff (by norm_num)).2 (by decide)
    have conj : ∀ g : QuaternionGroup 3, g * a 2 * g⁻¹ = a 2 ∨ g * a 2 * g⁻¹ = (a 2)⁻¹ := by
      decide
    refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, ⟨xa 0, a 2, ob, oc, ?_, by decide⟩, T.2.1,
      T.2.2, notnil _ ?_⟩
    · constructor
      intro n hn g
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
      rw [← conj_zpow]
      rcases conj g with h | h <;> rw [h]
      · exact zpow_mem (Subgroup.mem_zpowers _) _
      · exact zpow_mem (inv_mem (Subgroup.mem_zpowers _)) _
    · rw [T.2.1, T.2.2]; decide
  · refine ⟨fun h => ?_, fun ⟨x, hx⟩ => max_eq_exponent_of G x hx⟩
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨(1 : G), Finset.mem_univ _⟩
      (orderOf : G → ℕ)
    exact ⟨x, hx.symm.trans h⟩

/-! ### Exercise 14 -/

private lemma minimal_supplement_maximal {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (H : Subgroup G) (hH : N ⊔ H = ⊤) (hmin : ∀ K ≤ H, N ⊔ K = ⊤ → K = H)
    (M : Subgroup H) (hM : IsCoatom M) : N.subgroupOf H ≤ M := by
  by_contra hne
  have htop : M ⊔ N.subgroupOf H = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_left (fun e => hne (e ▸ le_sup_right)))
  have h1 : H ≤ N ⊔ M.map H.subtype := by
    have h2 := congrArg (Subgroup.map H.subtype) htop
    rw [Subgroup.map_sup, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h2
    conv_lhs => rw [← h2]
    refine sup_le le_sup_right (le_trans ?_ le_sup_left)
    exact Subgroup.map_le_iff_le_comap.2 le_rfl
  have h3 : N ⊔ M.map H.subtype = ⊤ := by
    rw [eq_top_iff, ← hH]
    exact sup_le le_sup_left h1
  have h4 := hmin _ (Subgroup.map_subtype_le M) h3
  apply hM.1
  apply Subgroup.map_injective H.subtype_injective
  rw [h4, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private abbrev S4 := Equiv.Perm (Fin 4)

private lemma s4_part (V : Subgroup S4) (hV : ∀ σ : S4, σ ∈ V ↔ σ = 1 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      σ = Equiv.swap 0 3 * Equiv.swap 1 2) :
    V.Normal ∧ Nat.card V = 4 ∧
    (∀ H : Subgroup S4, V ⊔ H = ⊤ ↔ Nat.card H = 6 * Nat.card (H ⊓ V : Subgroup S4)) ∧
    (∀ H : Subgroup S4, Nat.card H = 6 ↔ ∃ i : Fin 4, H = MulAction.stabilizer S4 i) ∧
    (∀ H : Subgroup S4, Nat.card H = 12 → H = alternatingGroup (Fin 4)) ∧
    (V ≤ alternatingGroup (Fin 4) ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      V ⊔ alternatingGroup (Fin 4) ≠ ⊤) ∧
    (∀ i : Fin 4, MulAction.stabilizer S4 i ⊓ V = ⊥ ∧
      Nonempty (MulAction.stabilizer S4 i ≃* Equiv.Perm (Fin 3))) ∧
    (∀ H : Subgroup S4, (V ⊔ H = ⊤ ∧ ∀ K ≤ H, V ⊔ K = ⊤ → K = H) ↔
      ∃ i : Fin 4, H = MulAction.stabilizer S4 i) := by
  have conjV : ∀ g σ : S4, (σ = 1 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      σ = Equiv.swap 0 3 * Equiv.swap 1 2) → (g * σ * g⁻¹ = 1 ∨
      g * σ * g⁻¹ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      g * σ * g⁻¹ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      g * σ * g⁻¹ = Equiv.swap 0 3 * Equiv.swap 1 2) := by decide
  have Vn : V.Normal := ⟨fun n hn g => (hV _).2 (conjV g n ((hV _).1 hn))⟩
  have cardV : Nat.card V = 4 := by
    have : (V : Set S4) = (({1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2} : Finset S4) : Set S4) := by
      ext σ; simp [hV]
    have h := congrArg Set.ncard this
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at h
    exact h.trans (by decide)
  have cardS4 : Nat.card S4 = 24 := by rw [Nat.card_eq_fintype_card]; decide
  have stabcard : ∀ i : Fin 4, Nat.card (MulAction.stabilizer S4 i) = 6 := by
    have h : ∀ i : Fin 4, (Finset.univ.filter fun σ : S4 => σ i = i).card = 6 := by decide
    intro i
    rw [Nat.card_eq_fintype_card, ← h i]
    exact Fintype.card_of_subtype _ (fun σ => by simp [MulAction.mem_stabilizer_iff])
  have formula : ∀ H : Subgroup S4,
      Nat.card (V ⊔ H : Subgroup S4) * Nat.card (H ⊓ V : Subgroup S4) = 4 * Nat.card H := by
    intro H
    have h1 : Nat.card (H ⊓ V : Subgroup S4) * V.relIndex H = Nat.card H := by
      have := Subgroup.card_mul_index (V.subgroupOf H)
      rw [← Subgroup.inf_subgroupOf_left] at this
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : H ⊓ V ≤ H)).toEquiv,
        Subgroup.inf_subgroupOf_left] at this
    have h2 : Nat.card V * V.relIndex (V ⊔ H) = Nat.card (V ⊔ H : Subgroup S4) := by
      have := Subgroup.card_mul_index (V.subgroupOf (V ⊔ H))
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : V ≤ V ⊔ H)).toEquiv]
        at this
    have h3 : V.relIndex (V ⊔ H) = V.relIndex H := by
      rw [sup_comm]; exact Subgroup.relIndex_sup_right H V
    rw [← h2, h3, ← h1, cardV]; ring
  have supp : ∀ H : Subgroup S4,
      V ⊔ H = ⊤ ↔ Nat.card H = 6 * Nat.card (H ⊓ V : Subgroup S4) := by
    intro H
    have hf := formula H
    have hpos : 0 < Nat.card (H ⊓ V : Subgroup S4) := Nat.card_pos
    constructor
    · intro h
      rw [h, Subgroup.card_top, cardS4] at hf
      omega
    · intro h
      apply Subgroup.eq_top_of_card_eq
      rw [cardS4]
      apply Nat.eq_of_mul_eq_mul_right hpos
      omega
  have trivV : ∀ H : Subgroup S4, Nat.card H = 6 → H ⊓ V = ⊥ ∧
      ∃ c ∈ H, c ≠ 1 ∧ c ^ 3 = 1 := by
    intro H h6
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [h6]; norm_num)
    have c3 : (c : S4) ^ 3 = 1 := by
      have := pow_orderOf_eq_one c
      rw [hc] at this
      exact_mod_cast congrArg Subtype.val this
    have c1 : (c : S4) ≠ 1 := by
      intro h
      have : c = 1 := Subtype.ext h
      rw [this, orderOf_one] at hc
      omega
    refine ⟨?_, c, c.2, c1, c3⟩
    by_contra hne
    obtain ⟨⟨v, hv⟩, v1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
    have v1' : v ≠ 1 := fun e => v1 (Subtype.ext e)
    have d6 : Nat.card (H ⊓ V : Subgroup S4) ∣ 6 := h6 ▸ Subgroup.card_dvd_of_le inf_le_left
    have d4 : Nat.card (H ⊓ V : Subgroup S4) ∣ 4 := (Subgroup.card_dvd_of_le inf_le_right).trans (dvd_of_eq cardV)
    have d2 : Nat.card (H ⊓ V : Subgroup S4) ∣ 2 := Nat.dvd_gcd d6 d4
    have dec : ∀ c v : S4, c ^ 3 = 1 → c ≠ 1 → (v = 1 ∨
        v = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ v = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        v = Equiv.swap 0 3 * Equiv.swap 1 2) → v ≠ 1 → c * v * c⁻¹ ≠ v ∧ c * v * c⁻¹ ≠ 1 := by
      decide
    obtain ⟨w1, w2⟩ := dec c v c3 c1 ((hV _).1 hv.2) v1'
    have hw : c.1 * v * c.1⁻¹ ∈ H ⊓ V :=
      ⟨H.mul_mem (H.mul_mem c.2 hv.1) (H.inv_mem c.2), Vn.conj_mem _ hv.2 _⟩
    have h3 : 2 < Nat.card (H ⊓ V : Subgroup S4) := by
      have sub : (({1, v, c.1 * v * c.1⁻¹} : Finset S4) : Set S4) ⊆ (H ⊓ V : Subgroup S4) := by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact one_mem _
        · exact hv
        · exact hw
      have := Set.ncard_le_ncard sub
      rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at this
      refine lt_of_lt_of_le ?_ this
      rw [Finset.card_insert_of_notMem, Finset.card_pair w1.symm]
      · norm_num
      · simp [v1'.symm, w2.symm]
    exact absurd (Nat.le_of_dvd two_pos d2) (not_le.2 h3)
  have six : ∀ H : Subgroup S4, Nat.card H = 6 ↔ ∃ i : Fin 4, H = MulAction.stabilizer S4 i := by
    intro H
    refine ⟨fun h6 => ?_, fun ⟨i, hi⟩ => hi ▸ stabcard i⟩
    obtain ⟨_, c, cH, c1, c3⟩ := trivV H h6
    have fix : ∀ c : S4, c ^ 3 = 1 → ∃ i, c i = i := by decide
    obtain ⟨i, hi⟩ := fix c c3
    refine ⟨i, Subgroup.eq_of_le_of_card_ge (fun h hh => ?_) (by rw [stabcard, h6])⟩
    have hz : Nat.card (Subgroup.zpowers c) = 3 := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [Nat.card_zpowers, orderOf_eq_prime c3 c1]
    have hle : Subgroup.zpowers c ≤ H := Subgroup.zpowers_le.2 cH
    have idx : ((Subgroup.zpowers c).subgroupOf H).index = 2 := by
      have := Subgroup.card_mul_index ((Subgroup.zpowers c).subgroupOf H)
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hz, h6] at this
      omega
    have nor := Subgroup.normal_of_index_eq_two idx
    have hcon : h * c * h⁻¹ ∈ Subgroup.zpowers c := by
      have := nor.conj_mem ⟨c, cH⟩ (Subgroup.mem_subgroupOf.2 (Subgroup.mem_zpowers c)) ⟨h, hh⟩
      exact Subgroup.mem_subgroupOf.1 this
    have two : h * c * h⁻¹ = c ∨ h * c * h⁻¹ = c⁻¹ := by
      have hfin : IsOfFinOrder c := isOfFinOrder_of_finite c
      have := (hfin.mem_zpowers_iff_mem_range_orderOf).1 hcon
      rw [orderOf_eq_prime (hp := ⟨Nat.prime_three⟩) c3 c1] at this
      obtain ⟨k, hk, e⟩ := Finset.mem_image.1 this
      have k3 : k < 3 := Finset.mem_range.1 hk
      interval_cases k
      · rw [pow_zero] at e
        exact absurd (conj_eq_one_iff.1 e.symm) c1
      · rw [pow_one] at e
        exact Or.inl e.symm
      · right
        rw [← e]
        exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact c3)
    have dec : ∀ c h : S4, ∀ i, c ≠ 1 → c ^ 3 = 1 → c i = i →
        (h * c * h⁻¹ = c ∨ h * c * h⁻¹ = c⁻¹) → h i = i := by decide
    exact MulAction.mem_stabilizer_iff.2 (dec c h i c1 c3 hi two)
  have twelve : ∀ H : Subgroup S4, Nat.card H = 12 → H = alternatingGroup (Fin 4) := by
    intro H h
    refine Equiv.Perm.eq_alternatingGroup_of_index_eq_two ?_
    have := H.card_mul_index
    rw [h, cardS4] at this
    omega
  have VA : V ≤ alternatingGroup (Fin 4) := by
    intro σ hσ
    have d : ∀ σ : S4, (σ = 1 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      σ = Equiv.swap 0 3 * Equiv.swap 1 2) → Equiv.Perm.sign σ = 1 := by decide
    exact Equiv.Perm.mem_alternatingGroup.2 (d σ ((hV σ).1 hσ))
  have stab : ∀ i : Fin 4, MulAction.stabilizer S4 i ⊓ V = ⊥ :=
    fun i => (trivV _ (stabcard i)).1
  have stabsup : ∀ i : Fin 4, V ⊔ MulAction.stabilizer S4 i = ⊤ := by
    intro i
    rw [supp, stab, stabcard, Subgroup.card_bot]
  have iso : ∀ i : Fin 4, Nonempty (MulAction.stabilizer S4 i ≃* Equiv.Perm (Fin 3)) := by
    intro i
    have e : {x : Fin 4 // x ≠ i} ≃ Fin 3 := (finSuccAboveEquiv i).symm
    have f : Equiv.Perm {x : Fin 4 // x ≠ i} →* MulAction.stabilizer S4 i :=
      (Equiv.Perm.ofSubtype (p := fun x => x ≠ i)).codRestrict _ (fun σ =>
        MulAction.mem_stabilizer_iff.2
          (Equiv.Perm.ofSubtype_apply_of_not_mem σ (fun h => h rfl)))
    have finj : Function.Injective
        ((Equiv.Perm.ofSubtype (p := fun x : Fin 4 => x ≠ i)).codRestrict
          (MulAction.stabilizer S4 i) (fun σ => MulAction.mem_stabilizer_iff.2
            (Equiv.Perm.ofSubtype_apply_of_not_mem σ (fun h => h rfl)))) := fun a b h =>
      Equiv.Perm.ofSubtype_injective (congrArg Subtype.val h)
    have hc : Nat.card (Equiv.Perm {x : Fin 4 // x ≠ i}) =
        Nat.card (MulAction.stabilizer S4 i) := by
      rw [Nat.card_congr e.permCongr, stabcard, Nat.card_eq_fintype_card, Fintype.card_perm]
      rfl
    have bij := (Nat.bijective_iff_injective_and_card _).2 ⟨finj, hc⟩
    exact ⟨(MulEquiv.ofBijective _ bij).symm.trans e.permCongrHom⟩
  have cardA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have nsA : V ⊔ alternatingGroup (Fin 4) ≠ ⊤ := by
    intro h
    rw [sup_of_le_right VA] at h
    rw [h, Subgroup.card_top, cardS4] at cardA
    omega
  refine ⟨Vn, cardV, supp, six, twelve, ⟨VA, cardA, nsA⟩, fun i => ⟨stab i, iso i⟩, fun H => ?_⟩
  constructor
  · rintro ⟨hs, hmin⟩
    have h := (supp H).1 hs
    have d4 : Nat.card (H ⊓ V : Subgroup S4) ∣ 4 := (Subgroup.card_dvd_of_le inf_le_right).trans (dvd_of_eq cardV)
    have d24 : Nat.card H ∣ 24 := cardS4 ▸ H.card_subgroup_dvd_card
    have hk : Nat.card (H ⊓ V : Subgroup S4) = 1 ∨ Nat.card (H ⊓ V : Subgroup S4) = 2 ∨
        Nat.card (H ⊓ V : Subgroup S4) = 4 := by
      have h4 := Nat.le_of_dvd (by norm_num) d4
      have h0 : 0 < Nat.card (H ⊓ V : Subgroup S4) := Nat.card_pos
      have h3 : Nat.card (H ⊓ V : Subgroup S4) ≠ 3 := by
        intro e; rw [e] at d4; omega
      omega
    rcases hk with k | k | k <;> rw [k] at h
    · exact (six H).1 h
    · have e := twelve H h
      have : H ⊓ V = V := inf_eq_right.2 (e ▸ VA)
      rw [this, cardV] at k
      omega
    · have e : H = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [h, cardS4])
      have := hmin (MulAction.stabilizer S4 0) (e ▸ le_top) (stabsup 0)
      rw [← this, stabcard] at h
      omega
  · rintro ⟨i, rfl⟩
    refine ⟨stabsup i, fun K hK hs => Subgroup.eq_of_le_of_card_ge hK ?_⟩
    have h := (supp K).1 hs
    have h0 : 0 < Nat.card (K ⊓ V : Subgroup S4) := Nat.card_pos
    rw [stabcard]
    omega

private abbrev C4 := Multiplicative (ZMod 4)

open Multiplicative in
private lemma c4_part :
    let N : Subgroup C4 := Subgroup.zpowers (ofAdd 2)
    Nat.card N = 2 ∧ (∀ H : Subgroup C4, N ⊔ H = ⊤ ↔ H = ⊤) ∧ (⊤ ⊓ N : Subgroup C4) = N ∧
      N ≠ ⊥ ∧ (∀ M : Subgroup C4, IsCoatom M ↔ M = N) ∧ N ≤ frattini C4 := by
  intro N
  have two : orderOf (ofAdd 2 : C4) = 2 :=
    orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) (by decide) (by decide)
  have cardN : Nat.card N = 2 := by rw [Nat.card_zpowers, two]
  have card4 : Nat.card C4 = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  have Nne : N ≠ ⊤ := by
    intro h
    rw [h, Subgroup.card_top, card4] at cardN
    omega
  have Nbot : N ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at cardN
    omega
  have below : ∀ H : Subgroup C4, H ≠ ⊤ → H ≤ N := by
    intro H hH x hx
    by_contra hxN
    have d : ∀ x : C4, x = 1 ∨ x = ofAdd 2 ∨ x = ofAdd 1 ∨ x = ofAdd 3 := by decide
    have gen : ofAdd (1 : ZMod 4) ∈ H := by
      rcases d x with rfl | rfl | rfl | rfl
      · exact absurd (one_mem _) hxN
      · exact absurd (Subgroup.mem_zpowers _) hxN
      · exact hx
      · have : (ofAdd (3 : ZMod 4)) ^ 3 = ofAdd 1 := by decide
        exact this ▸ pow_mem hx 3
    refine hH (eq_top_iff.2 fun y _ => ?_)
    have h : ∀ y : C4, y = ofAdd 1 ^ (toAdd y).val := by decide
    rw [h y]
    exact pow_mem gen _
  have coatom : ∀ M : Subgroup C4, IsCoatom M ↔ M = N := by
    intro M
    constructor
    · intro hM
      by_contra hne
      exact Nne (hM.2 N (lt_of_le_of_ne (below M hM.1) hne))
    · rintro rfl
      refine ⟨Nne, fun K hK => ?_⟩
      by_contra h
      exact hK.not_ge (below K h)
  refine ⟨cardN, fun H => ?_, top_inf_eq _, Nbot, coatom, ?_⟩
  · constructor
    · intro h
      by_contra hH
      rw [sup_of_le_left (below H hH)] at h
      exact Nne h
    · rintro rfl
      exact sup_top_eq _
  · unfold frattini Order.radical
    exact le_iInf₂ fun M hM => ((coatom M).1 hM).ge

open Multiplicative in
/-- `x.tech.choose-an-extremal-object.14.solution` -/
theorem minimal_supplements :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      (∃ H : Subgroup G, (N : Set G) * (H : Set G) = Set.univ ∧
        ∀ K ≤ H, (N : Set G) * (K : Set G) = Set.univ → K = H) ∧
      (∀ H : Subgroup G, (N : Set G) * (H : Set G) = Set.univ →
        (∀ K ≤ H, (N : Set G) * (K : Set G) = Set.univ → K = H) →
        ∀ M : Subgroup H, IsCoatom M → N.subgroupOf H ≤ M)) ∧
    (∀ V : Subgroup (Equiv.Perm (Fin 4)), (∀ σ : Equiv.Perm (Fin 4), σ ∈ V ↔ σ = 1 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        σ = Equiv.swap 0 3 * Equiv.swap 1 2) →
      V.Normal ∧ Nat.card V = 4 ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 4)), V ⊔ H = ⊤ ↔
        Nat.card H = 6 * Nat.card (H ⊓ V : Subgroup (Equiv.Perm (Fin 4)))) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 4)), Nat.card H = 6 ↔
        ∃ i : Fin 4, H = MulAction.stabilizer (Equiv.Perm (Fin 4)) i) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 4)), Nat.card H = 12 → H = alternatingGroup (Fin 4)) ∧
      (V ≤ alternatingGroup (Fin 4) ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
        V ⊔ alternatingGroup (Fin 4) ≠ ⊤) ∧
      (∀ i : Fin 4, MulAction.stabilizer (Equiv.Perm (Fin 4)) i ⊓ V = ⊥ ∧
        Nonempty (MulAction.stabilizer (Equiv.Perm (Fin 4)) i ≃* Equiv.Perm (Fin 3))) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 4)),
        ((V : Set (Equiv.Perm (Fin 4))) * (H : Set (Equiv.Perm (Fin 4))) = Set.univ ∧
          ∀ K ≤ H, (V : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) = Set.univ →
            K = H) ↔
        ∃ i : Fin 4, H = MulAction.stabilizer (Equiv.Perm (Fin 4)) i)) ∧
    (∃ V : Subgroup (Equiv.Perm (Fin 4)), ∀ σ : Equiv.Perm (Fin 4), σ ∈ V ↔ σ = 1 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        σ = Equiv.swap 0 3 * Equiv.swap 1 2) ∧
    (let N : Subgroup (Multiplicative (ZMod 4)) := Subgroup.zpowers (ofAdd 2)
     Nat.card N = 2 ∧
      (∀ H : Subgroup (Multiplicative (ZMod 4)),
        (N : Set (Multiplicative (ZMod 4))) * (H : Set (Multiplicative (ZMod 4))) = Set.univ ↔
          H = ⊤) ∧
      (⊤ ⊓ N : Subgroup (Multiplicative (ZMod 4))) = N ∧ N ≠ ⊥ ∧
      (∀ M : Subgroup (Multiplicative (ZMod 4)), IsCoatom M ↔ M = N) ∧
      N ≤ frattini (Multiplicative (ZMod 4))) := by
  have conv : ∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal],
      (N : Set G) * (H : Set G) = Set.univ ↔ N ⊔ H = ⊤ := by
    intro G _ N H _
    rw [← Subgroup.normal_mul, Subgroup.coe_eq_univ]
  refine ⟨fun G _ _ N _ => ?_, fun V hV => ?_, ?_, ?_⟩
  · have conv' : ∀ H : Subgroup G, (N : Set G) * (H : Set G) = Set.univ ↔ N ⊔ H = ⊤ := by
      intro H
      rw [← Subgroup.normal_mul, Subgroup.coe_eq_univ]
    refine ⟨?_, fun H hH hmin M hM => ?_⟩
    · have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
      obtain ⟨H, -, hH⟩ := (Set.toFinite {H : Subgroup G | N ⊔ H = ⊤}).exists_le_minimal
        (show (⊤ : Subgroup G) ∈ {H : Subgroup G | N ⊔ H = ⊤} from sup_top_eq _)
      exact ⟨H, (conv' H).2 hH.1, fun K hK h => le_antisymm hK (hH.2 ((conv' K).1 h) hK)⟩
    · exact minimal_supplement_maximal N H ((conv' H).1 hH)
        (fun K hK h => hmin K hK ((conv' K).2 h)) M hM
  · obtain ⟨a, b, c, d, e, f, g, h⟩ := s4_part V hV
    refine ⟨a, b, c, d, e, f, g, fun H => ?_⟩
    have := a
    simp only [conv]
    exact h H
  · have mul : ∀ a b : S4, (a = 1 ∨
        a = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ a = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        a = Equiv.swap 0 3 * Equiv.swap 1 2) → (b = 1 ∨
        b = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ b = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        b = Equiv.swap 0 3 * Equiv.swap 1 2) → (a * b = 1 ∨
        a * b = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ a * b = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        a * b = Equiv.swap 0 3 * Equiv.swap 1 2) := by decide
    have inv : ∀ a : S4, (a = 1 ∨
        a = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ a = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        a = Equiv.swap 0 3 * Equiv.swap 1 2) → (a⁻¹ = 1 ∨
        a⁻¹ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ a⁻¹ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        a⁻¹ = Equiv.swap 0 3 * Equiv.swap 1 2) := by decide
    exact ⟨{ carrier := {σ | σ = 1 ∨
              σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
              σ = Equiv.swap 0 3 * Equiv.swap 1 2}
             one_mem' := Or.inl rfl
             mul_mem' := fun ha hb => mul _ _ ha hb
             inv_mem' := fun ha => inv _ ha }, fun σ => Iff.rfl⟩
  · intro N
    obtain ⟨a, b, c, d, e, f⟩ := c4_part
    refine ⟨a, fun H => ?_, c, d, e, f⟩
    rw [conv]
    exact b H

/-! ### Exercise 15 -/

private lemma two_pow_le {G : Type*} [Group G] [Finite G] [DecidableEq G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hmin : ∀ T ⊂ S, Subgroup.closure (T : Set G) ≠ ⊤) : 2 ^ S.card ≤ Nat.card G := by
  have step : ∀ T : Finset G, T ⊆ S → 2 ^ T.card ≤ Nat.card (Subgroup.closure (T : Set G)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hsub
      have hTS : T ⊆ S := (Finset.subset_insert _ _).trans hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self _ _)
      have hnot : a ∉ Subgroup.closure (T : Set G) := by
        intro h
        refine hmin _ (Finset.erase_ssubset haS) (eq_top_iff.2 ?_)
        rw [← hgen, Subgroup.closure_le]
        intro x hx
        by_cases e : x = a
        · subst e
          refine (Subgroup.closure_mono ?_) h
          intro y hy
          exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => ha (e ▸ hy), hTS hy⟩)
        · exact Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨e, hx⟩))
      have hlt : Subgroup.closure (T : Set G) < Subgroup.closure ((insert a T : Finset G) : Set G) := by
        refine lt_of_le_of_ne (Subgroup.closure_mono (by simp)) (fun e => hnot ?_)
        rw [e]
        exact Subgroup.subset_closure (by simp)
      obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hlt.le
      have hm2 : 2 ≤ m := by
        have h0 : 0 < Nat.card (Subgroup.closure ((insert a T : Finset G) : Set G)) := Nat.card_pos
        have h1 : m ≠ 0 := by
          rintro rfl; omega
        have h2 : m ≠ 1 := by
          rintro rfl
          exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by omega))
        omega
      rw [Finset.card_insert_of_notMem ha, pow_succ, hm]
      exact Nat.mul_le_mul (ih hTS) hm2
  have := step S subset_rfl
  rwa [hgen, Subgroup.card_top] at this

private lemma basis_example (k : ℕ) :
    ∃ S : Finset (Fin k → Multiplicative (ZMod 2)), S.card = k ∧
      Subgroup.closure (S : Set (Fin k → Multiplicative (ZMod 2))) = ⊤ ∧
      (∀ T ⊂ S, Subgroup.closure (T : Set (Fin k → Multiplicative (ZMod 2))) ≠ ⊤) ∧
      ∀ x ∈ S, Nat.card (Subgroup.closure
        ((S.erase x : Finset _) : Set (Fin k → Multiplicative (ZMod 2)))) = 2 ^ (k - 1) ∧
        ∃ i : Fin k, Subgroup.closure ((S.erase x : Finset _) : Set _) =
          (Pi.evalMonoidHom (fun _ : Fin k => Multiplicative (ZMod 2)) i).ker := by
  classical
  set b : Fin k → (Fin k → Multiplicative (ZMod 2)) :=
    fun i => Pi.mulSingle i (Multiplicative.ofAdd 1) with hb
  have ne1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have binj : Function.Injective b := by
    intro i j h
    by_contra hij
    have := congrFun h i
    simp only [hb, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij] at this
    exact ne1 this
  refine ⟨Finset.univ.image b, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ binj, Finset.card_univ, Fintype.card_fin]
  · rw [eq_top_iff]
    intro f _
    rw [← Finset.univ_prod_mulSingle f]
    refine prod_mem fun i _ => ?_
    have d : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    rcases d (f i) with h | h <;> rw [h]
    · rw [Pi.mulSingle_one]; exact one_mem _
    · exact Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_univ i)))
  · intro T hT htop
    obtain ⟨x, hx, hxT⟩ := Finset.exists_of_ssubset hT
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have : Subgroup.closure (T : Set (Fin k → Multiplicative (ZMod 2)))
        ≤ (Pi.evalMonoidHom (fun _ : Fin k => Multiplicative (ZMod 2)) i).ker := by
      rw [Subgroup.closure_le]
      intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hT.subset hy)
      have hij : i ≠ j := fun e => hxT (e ▸ hy)
      exact Pi.mulSingle_eq_of_ne hij _
    rw [htop] at this
    have h := this (Subgroup.mem_top (b i))
    rw [MonoidHom.mem_ker, Pi.evalMonoidHom_apply] at h
    simp only [hb, Pi.mulSingle_eq_same] at h
    exact ne1 h
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    set K := (Pi.evalMonoidHom (fun _ : Fin k => Multiplicative (ZMod 2)) i).ker with hK
    have eq : Subgroup.closure (((Finset.univ.image b).erase (b i) : Finset _) : Set _) = K := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro y hy
        obtain ⟨hne, hy⟩ := Finset.mem_erase.1 hy
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        have hij : i ≠ j := fun e => hne (e ▸ rfl)
        exact Pi.mulSingle_eq_of_ne hij _
      · intro f hf
        have hfi : f i = 1 := hf
        rw [← Finset.univ_prod_mulSingle f]
        refine prod_mem fun j _ => ?_
        have d : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
        rcases d (f j) with h | h
        · rw [h, Pi.mulSingle_one]; exact one_mem _
        · have hij : j ≠ i := by
            intro e
            rw [e, hfi] at h
            exact ne1 h.symm
          rw [h]
          refine Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_erase.2
            ⟨fun e => hij (binj e), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩))
    refine ⟨?_, i, eq⟩
    rw [eq]
    have surj : Function.Surjective
        (Pi.evalMonoidHom (fun _ : Fin k => Multiplicative (ZMod 2)) i) :=
      fun y => ⟨fun _ => y, rfl⟩
    have hidx : K.index = 2 := by
      rw [hK, Subgroup.index_ker, MonoidHom.range_eq_top.2 surj, Subgroup.card_top,
        Nat.card_eq_fintype_card]
      rfl
    have hm := K.card_mul_index
    rw [hidx, Nat.card_eq_fintype_card (α := Fin k → Multiplicative (ZMod 2)), Fintype.card_fun,
      Fintype.card_fin, show Fintype.card (Multiplicative (ZMod 2)) = 2 from rfl] at hm
    have hk : 1 ≤ k := by have := i.pos; omega
    have : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    omega

/-- `x.tech.choose-an-extremal-object.15.solution` -/
theorem minimal_generating_set_bound :
    (∀ (G : Type*) [Group G] [Finite G] [DecidableEq G] (S : Finset G),
      Subgroup.closure (S : Set G) = ⊤ → (∀ T ⊂ S, Subgroup.closure (T : Set G) ≠ ⊤) →
      2 ^ S.card ≤ Nat.card G) ∧
    (∀ k : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G) (S : Finset G), Nat.card G = 2 ^ k ∧
      S.card = k ∧ Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ T ⊂ S, Subgroup.closure (T : Set G) ≠ ⊤) ∧
    (∀ k : ℕ, ∃ S : Finset (Fin k → Multiplicative (ZMod 2)), S.card = k ∧
      Subgroup.closure (S : Set (Fin k → Multiplicative (ZMod 2))) = ⊤ ∧
      (∀ T ⊂ S, Subgroup.closure (T : Set (Fin k → Multiplicative (ZMod 2))) ≠ ⊤) ∧
      ∀ x ∈ S, Nat.card (Subgroup.closure
        ((S.erase x : Set (Fin k → Multiplicative (ZMod 2))))) = 2 ^ (k - 1) ∧
        ∃ i : Fin k, Subgroup.closure (S.erase x : Set (Fin k → Multiplicative (ZMod 2))) =
          (Pi.evalMonoidHom (fun _ : Fin k => Multiplicative (ZMod 2)) i).ker) := by
  refine ⟨fun G _ _ _ S => two_pow_le S, fun k => ?_, fun k => ?_⟩
  swap
  · obtain ⟨S, h1, h2, h3, h4⟩ := basis_example k
    refine ⟨S, h1, h2, h3, fun x hx => ?_⟩
    simpa only [Finset.coe_erase] using h4 x hx
  obtain ⟨S, h1, h2, h3, -⟩ := basis_example k
  refine ⟨_, inferInstance, inferInstance, S, ?_, h1, h2, h3⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  rfl

/-! ### Compare sizes, exercise 1 -/

/-- `x.tech.compare-sizes-to-force-equality.01.solution` -/
theorem equal_sizes_true_false :
    (∀ (G : Type*) [Group G] (H : Subgroup G) [Finite H] (g : G),
      H.map (MulAut.conj g).toMonoidHom ≤ H → H.map (MulAut.conj g).toMonoidHom = H) ∧
    (let t : Equiv.Perm ℚ := Equiv.addRight 1
     let g : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 two_ne_zero
     let H : Subgroup (Equiv.Perm ℚ) := Subgroup.zpowers t
     (∀ x, t x = x + 1) ∧ (∀ x, g x = 2 * x) ∧ (∀ x, (g * t * g⁻¹) x = x + 2) ∧
      H.map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (t ^ 2) ∧
      H.map (MulAut.conj g).toMonoidHom ≤ H ∧ t ∉ H.map (MulAut.conj g).toMonoidHom) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H ≤ K → H.index = K.index → H.index ≠ 0 →
      H = K) ∧
    (let H : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd 2)
     let K : Subgroup (Multiplicative ℤ) := ⊤
     Infinite (Multiplicative ℤ) ∧
      (∀ x, x ∈ H ↔ (2 : ℤ) ∣ Multiplicative.toAdd x) ∧ H ≤ K ∧
      (∃ e : K ≃ H, ∀ x : K, (e x : Multiplicative ℤ) = (x : Multiplicative ℤ) ^ 2) ∧
      Multiplicative.ofAdd (1 : ℤ) ∉ H ∧ H ≠ K) := by
  refine ⟨fun G _ H _ g hle => ?_, ?_, fun G _ H K hle hidx h0 => ?_, ?_⟩
  · refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
  · intro t g H
    have ht : ∀ x, t x = x + 1 := fun x => rfl
    have hg : ∀ x, g x = 2 * x := fun x => rfl
    have conj : g * t * g⁻¹ = t ^ 2 := by
      rw [mul_inv_eq_iff_eq_mul]
      ext x
      simp only [pow_two, Equiv.Perm.mul_apply, ht, hg]
      ring
    have key : ∀ x, (g * t * g⁻¹) x = x + 2 := by
      intro x
      rw [conj]
      simp only [pow_two, Equiv.Perm.mul_apply, ht]
      ring
    have map : H.map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (t ^ 2) := by
      rw [MonoidHom.map_zpowers]
      exact congrArg _ conj
    have le : H.map (MulAut.conj g).toMonoidHom ≤ H := by
      rw [map]
      exact Subgroup.zpowers_le.2 (pow_mem (Subgroup.mem_zpowers _) _)
    refine ⟨ht, hg, key, map, le, fun h => ?_⟩
    rw [map] at h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
    have pow : ∀ (n : ℤ) (x : ℚ), ((t ^ 2) ^ n) x = x + 2 * n := by
      intro n x
      have e : t ^ 2 = Equiv.addRight (2 : ℚ) := by
        ext y
        simp only [pow_two, Equiv.Perm.mul_apply, ht, Equiv.coe_addRight]
        ring
      rw [e, Equiv.zsmul_addRight]
      simp [mul_comm]
    have h1 := congrArg (fun p : Equiv.Perm ℚ => p 0) hn
    simp only [pow, ht, zero_add] at h1
    have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
    omega
  · have hmul := Subgroup.relIndex_mul_index hle
    have h1 : H.relIndex K = 1 := by
      rw [← hidx] at hmul
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) (by rw [one_mul]; exact hmul)
    exact le_antisymm hle (Subgroup.relIndex_eq_one.1 h1)
  · intro H K
    have mem : ∀ x : Multiplicative ℤ, x ∈ H ↔ (2 : ℤ) ∣ Multiplicative.toAdd x := by
      intro x
      rw [Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, by simp [mul_comm]⟩
      · rintro ⟨k, hk⟩
        refine ⟨k, Multiplicative.toAdd.injective ?_⟩
        simp [hk, mul_comm]
    have dbl : Function.Bijective (fun x : K =>
        (⟨x.1 ^ 2, (mem _).2 ⟨Multiplicative.toAdd x.1, by simp⟩⟩ : H)) := by
      constructor
      · intro x y h
        have h' := congrArg (fun z : H => Multiplicative.toAdd z.1) h
        simp only [toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat] at h'
        exact Subtype.ext (Multiplicative.toAdd.injective (by omega))
      · rintro ⟨y, hy⟩
        obtain ⟨k, hk⟩ := (mem y).1 hy
        refine ⟨⟨Multiplicative.ofAdd k, Subgroup.mem_top _⟩,
          Subtype.ext (Multiplicative.toAdd.injective ?_)⟩
        simp [hk]
    have one : Multiplicative.ofAdd (1 : ℤ) ∉ H := by
      intro h1
      have := (mem _).1 h1
      rw [toAdd_ofAdd] at this
      omega
    refine ⟨inferInstance, mem, le_top, ⟨Equiv.ofBijective _ dbl, fun x => rfl⟩, one, fun h => ?_⟩
    exact one (h ▸ Subgroup.mem_top _)

end Arche.Lessons.Sol.L8.B57
