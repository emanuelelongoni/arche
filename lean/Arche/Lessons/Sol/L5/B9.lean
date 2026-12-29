import Mathlib
import Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall
import Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Complements
import Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicLiftPower
import Arche.Lessons.GroupProofs.ExtensionsCohomology2.H1Cyclic
import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Semidirect

/-!
Certificates for the worked solutions of exercises 9 to 15 on derivations and Schur-Zassenhaus and
of exercise 1 on the extension problem.
-/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L5.B9

open Subgroup Multiplicative

/-! ### Extension problem, exercise 1 -/

/-- `x.grp.extensions.extension-problem.01.solution`. -/
theorem extensionProblem01 :
    (∀ g : DihedralGroup 4, g ∉ zpowers (DihedralGroup.r 1 : DihedralGroup 4) →
      ∀ x ∈ zpowers (DihedralGroup.r 1 : DihedralGroup 4), g * x * g⁻¹ = x⁻¹) ∧
    (∀ g : QuaternionGroup 2, g ∉ zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) →
      ∀ x ∈ zpowers (QuaternionGroup.a 1 : QuaternionGroup 2), g * x * g⁻¹ = x⁻¹) ∧
    (∀ g x : Multiplicative (ZMod 4) × Multiplicative (ZMod 2), g * x * g⁻¹ = x) ∧
    Nat.card {g : DihedralGroup 4 // orderOf g = 2} = 5 ∧
    Nat.card {g : QuaternionGroup 2 // orderOf g = 2} = 1 ∧
    (DihedralGroup.sr 0 : DihedralGroup 4) ^ 2 = 1 ∧
    (∀ g : QuaternionGroup 2, g ∉ zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) →
      g ^ 2 = QuaternionGroup.a 2 ∧ g ^ 2 ≠ 1 ∧ (g ^ 2) ^ 2 = 1) := by
  have md : ∀ x : DihedralGroup 4, x ∈ zpowers (DihedralGroup.r 1 : DihedralGroup 4) ↔
      ∃ i : ZMod 4, x = DihedralGroup.r i := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, DihedralGroup.r_one_zpow k⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(i.val : ℤ), by simp⟩
  have mq : ∀ x : QuaternionGroup 2, x ∈ zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ↔
      ∃ i : ZMod 4, x = QuaternionGroup.a i := by
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      have h : ∀ n : ℤ, ∃ i : ZMod 4, (QuaternionGroup.a 1 : QuaternionGroup 2) ^ n =
          QuaternionGroup.a i := by
        intro n
        induction n using Int.induction_on with
        | zero => exact ⟨0, rfl⟩
        | succ n ih =>
          obtain ⟨i, hi⟩ := ih
          exact ⟨i + 1, by rw [zpow_add_one, hi]; rfl⟩
        | pred n ih =>
          obtain ⟨i, hi⟩ := ih
          refine ⟨i + -1, ?_⟩
          rw [zpow_sub_one, hi]
          have : (QuaternionGroup.a 1 : QuaternionGroup 2)⁻¹ = QuaternionGroup.a (-1) := rfl
          rw [this]; rfl
      exact h k
    · rintro ⟨i, rfl⟩
      have h : ∀ i : ZMod 4, ∃ n : Fin 4, (QuaternionGroup.a 1 : QuaternionGroup 2) ^ n.val =
          QuaternionGroup.a i := by
        set_option maxRecDepth 20000 in decide
      obtain ⟨n, hn⟩ := h i
      exact hn ▸ pow_mem (mem_zpowers _) _
  have d1 : ∀ g : DihedralGroup 4, (∀ i : ZMod 4, g ≠ DihedralGroup.r i) →
      ∀ i : ZMod 4, g * DihedralGroup.r i * g⁻¹ = (DihedralGroup.r i)⁻¹ := by decide
  have q1 : ∀ g : QuaternionGroup 2, (∀ i : ZMod 4, g ≠ QuaternionGroup.a i) →
      ∀ i : ZMod 4, g * QuaternionGroup.a i * g⁻¹ = (QuaternionGroup.a i)⁻¹ := by
    set_option maxRecDepth 20000 in decide
  have q2 : ∀ g : QuaternionGroup 2, (∀ i : ZMod 4, g ≠ QuaternionGroup.a i) →
      g ^ 2 = QuaternionGroup.a 2 ∧ g ^ 2 ≠ 1 ∧ (g ^ 2) ^ 2 = 1 := by
    set_option maxRecDepth 20000 in decide
  have cd : Nat.card {g : DihedralGroup 4 // orderOf g = 2} = 5 := by
    have h : ∀ g : DihedralGroup 4, orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 := fun g =>
      orderOf_eq_prime_iff
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
    decide
  have cq : Nat.card {g : QuaternionGroup 2 // orderOf g = 2} = 1 := by
    have h : ∀ g : QuaternionGroup 2, orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 := fun g =>
      orderOf_eq_prime_iff
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
    set_option maxRecDepth 20000 in decide
  refine ⟨fun g hg x hx => ?_, fun g hg x hx => ?_, fun g x => ?_, cd, cq, by decide,
    fun g hg => q2 g fun i h => hg ((mq g).2 ⟨i, h⟩)⟩
  · obtain ⟨i, rfl⟩ := (md x).1 hx
    exact d1 g (fun j h => hg ((md g).2 ⟨j, h⟩)) i
  · obtain ⟨i, rfl⟩ := (mq x).1 hx
    exact q1 g (fun j h => hg ((mq g).2 ⟨j, h⟩)) i
  · rw [mul_comm g x, mul_inv_cancel_right]

/-! ### Exercise 10 -/

section Ten

variable {G : Type*} [Group G] (A K : Subgroup G) [A.Normal]

/-- `C_A(K)`. -/
abbrev CA : Subgroup G := A ⊓ centralizer (K : Set G)

/-- An element of `A` normalises the complement `K` exactly when it centralises it. -/
lemma kernel_normalizes (h : A.IsComplement' K) {a : G} (ha : a ∈ A) :
    a ∈ normalizer (K : Set G) ↔ a ∈ centralizer (K : Set G) := by
  constructor
  · intro hn
    rw [mem_centralizer_iff]
    intro k hk
    have h1 : a * k * a⁻¹ ∈ K := (mem_normalizer_iff.mp hn k).mp hk
    have h2 : a * k * a⁻¹ * k⁻¹ ∈ K := K.mul_mem h1 (K.inv_mem hk)
    have h3 : a * k * a⁻¹ * k⁻¹ ∈ A := by
      have : k * a⁻¹ * k⁻¹ ∈ A := Subgroup.Normal.conj_mem _ (A.inv_mem ha) k
      simpa [mul_assoc] using A.mul_mem ha this
    have h4 := disjoint_def.mp h.disjoint h3 h2
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h4
    exact h4.symm
  · intro hc
    rw [mem_normalizer_iff]
    intro k
    have comm : ∀ k ∈ K, a * k * a⁻¹ = k := fun k hk => by
      rw [← mem_centralizer_iff.mp hc k hk, mul_inv_cancel_right]
    constructor
    · intro hk; rw [comm k hk]; exact hk
    · intro hk
      have e := mem_centralizer_iff.mp hc _ hk
      have : a * k * a⁻¹ = k := by
        have e' : a * k * a⁻¹ * a = a * (a * k * a⁻¹) := by rw [← e]
        rw [inv_mul_cancel_right] at e'
        exact (mul_left_cancel e').symm
      rwa [this] at hk

lemma normalizer_eq (h : A.IsComplement' K) (g : G) :
    g ∈ normalizer (K : Set G) ↔ ∃ c ∈ CA A K, ∃ k ∈ K, c * k = g := by
  constructor
  · intro hg
    obtain ⟨⟨a, k⟩, e⟩ := h.2 g
    change (a : G) * (k : G) = g at e
    have hk : (k : G) ∈ normalizer (K : Set G) := le_normalizer k.2
    have ha : (a : G) ∈ normalizer (K : Set G) := by
      have := (normalizer (K : Set G)).mul_mem hg ((normalizer (K : Set G)).inv_mem hk)
      rwa [← e, mul_inv_cancel_right] at this
    exact ⟨a, ⟨a.2, (kernel_normalizes A K h a.2).mp ha⟩, k, k.2, e⟩
  · rintro ⟨c, hc, k, hk, rfl⟩
    exact (normalizer (K : Set G)).mul_mem ((kernel_normalizes A K h hc.1).mpr hc.2)
      (le_normalizer hk)

/-- Conjugation of a subgroup. -/
def cj (g : G) (L : Subgroup G) : Subgroup G := L.map (MulAut.conj g).toMonoidHom

lemma cj_mul (g h : G) (L : Subgroup G) : cj (g * h) L = cj g (cj h L) := by
  unfold cj
  rw [Subgroup.map_map]
  congr 1
  ext u
  change (g * h) * u * (g * h)⁻¹ = g * (h * u * h⁻¹) * g⁻¹
  group

lemma cj_eq_self (g : G) (L : Subgroup G) : cj g L = L ↔ g ∈ normalizer (L : Set G) := by
  rw [mem_normalizer_iff]
  constructor
  · intro e h
    constructor
    · intro hh
      have : g * h * g⁻¹ ∈ cj g L := ⟨h, hh, rfl⟩
      rwa [e] at this
    · intro hh
      have : g * h * g⁻¹ ∈ cj g L := e.symm ▸ hh
      obtain ⟨x, hx, ex⟩ := this
      change g * x * g⁻¹ = g * h * g⁻¹ at ex
      rwa [mul_left_cancel (mul_right_cancel ex)] at hx
  · intro hn
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hn x).mp hx
    · intro hy
      refine ⟨g⁻¹ * y * g, (hn _).mpr ?_, ?_⟩
      · have : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
        rwa [this]
      · change g * (g⁻¹ * y * g) * g⁻¹ = y
        group

lemma conj_card (h : A.IsComplement' K) :
    Nat.card (Set.range fun g : G => cj g K) = (CA A K).relIndex A := by
  let f : A ⧸ (CA A K).subgroupOf A → Set.range fun g : G => cj g K :=
    Quotient.lift (fun a : A => ⟨cj (a : G) K, (a : G), rfl⟩) (by
      intro a b hab
      have hab' := QuotientGroup.leftRel_apply.mp hab
      apply Subtype.ext
      have m : (a : G)⁻¹ * b ∈ normalizer (K : Set G) :=
        (kernel_normalizes A K h (mem_subgroupOf.mp hab').1).mpr (mem_subgroupOf.mp hab').2
      change cj (a : G) K = cj (b : G) K
      conv_rhs => rw [← mul_inv_cancel_left (a : G) (b : G), cj_mul, (cj_eq_self _ _).mpr m])
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro a b e
      apply Quotient.sound
      apply QuotientGroup.leftRel_apply.mpr
      have e' : cj (a : G) K = cj (b : G) K := congrArg Subtype.val e
      have m : (a : G)⁻¹ * b ∈ normalizer (K : Set G) := by
        rw [← cj_eq_self, cj_mul, ← e', ← cj_mul, inv_mul_cancel, (cj_eq_self _ _)]
        exact one_mem _
      have mA : (a : G)⁻¹ * b ∈ A := A.mul_mem (A.inv_mem a.2) b.2
      exact mem_subgroupOf.mpr ⟨mA, (kernel_normalizes A K h mA).mp m⟩
    · rintro ⟨_, g, rfl⟩
      obtain ⟨⟨a, k⟩, e⟩ := h.2 g
      change (a : G) * (k : G) = g at e
      refine ⟨QuotientGroup.mk a, Subtype.ext ?_⟩
      change cj (a : G) K = cj g K
      rw [← e, cj_mul, (cj_eq_self (k : G) K).mpr (le_normalizer k.2)]
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

lemma cj_complement (h : A.IsComplement' K) (g : G) : A.IsComplement' (cj g K) := by
  have hA : A.map (MulAut.conj g).toMonoidHom = A := by
    have : cj g A = A := (cj_eq_self g A).mpr (by rw [normalizer_eq_top]; trivial)
    exact this
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_def]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    have : y ∈ A := by
      have := Subgroup.Normal.conj_mem _ hx g⁻¹
      simpa [mul_assoc] using this
    rw [disjoint_def.mp h.disjoint this hy, map_one]
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨⟨a, k⟩, e⟩ := h.2 ((MulAut.conj g).symm x)
    change (a : G) * (k : G) = _ at e
    refine ⟨MulAut.conj g a, ?_, MulAut.conj g k, ⟨k, k.2, rfl⟩, ?_⟩
    · have : MulAut.conj g (a : G) ∈ A.map (MulAut.conj g).toMonoidHom := ⟨a, a.2, rfl⟩
      rwa [hA] at this
    · change MulAut.conj g (a : G) * MulAut.conj g (k : G) = x
      rw [← map_mul, e, MulEquiv.apply_symm_apply]

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.10.solution`. -/
theorem ex10 {G : Type*} [Group G] (A K : Subgroup G) [A.Normal] [IsMulCommutative A]
    (h : A.IsComplement' K) :
    (∀ g, g ∈ normalizer (K : Set G) ↔ ∃ c ∈ A ⊓ centralizer (K : Set G), ∃ k ∈ K, c * k = g) ∧
    (Finite G → Nat.card (Set.range fun g : G => K.map (MulAut.conj g).toMonoidHom) =
      (A ⊓ centralizer (K : Set G)).relIndex A) ∧
    (Finite G → Nat.Coprime (Nat.card A) A.index →
      {L : Subgroup G | A.IsComplement' L} =
        Set.range (fun g : G => K.map (MulAut.conj g).toMonoidHom) ∧
      Nat.card {L : Subgroup G // A.IsComplement' L} =
        (A ⊓ centralizer (K : Set G)).relIndex A) := by
  refine ⟨normalizer_eq A K h, fun _ => conj_card A K h, fun _ hc => ?_⟩
  have e : {L : Subgroup G | A.IsComplement' L} =
      Set.range (fun g : G => K.map (MulAut.conj g).toMonoidHom) := by
    ext L
    constructor
    · intro hL
      obtain ⟨a, ha⟩ :=
        (Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1.Hall.average A hc).2.1
          K L h hL
      exact ⟨a.val, ha⟩
    · rintro ⟨g, rfl⟩
      exact cj_complement A K h g
  refine ⟨e, ?_⟩
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun L => Set.ext_iff.mp e L)).trans (conj_card A K h)

end Ten

/-! ### Exercise 12 -/

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.12.solution`. -/
theorem ex12 :
    (∀ (G : Type*) [Group G] [Finite G],
      Nat.Coprime (Nat.card (center G)) (center G).index →
      Nonempty (G ≃* center G × (G ⧸ center G)) ∧ center (G ⧸ center G) = ⊥) ∧
    (¬ (∀ a b : Equiv.Perm (Fin 3) × Multiplicative (ZMod 5), a * b = b * a) ∧
      center (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) = Subgroup.prod ⊥ ⊤ ∧
      Nat.card (center (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) = 5 ∧
      (center (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).index = 6) ∧
    (Nat.card (center (DihedralGroup 4)) = 2 ∧ (center (DihedralGroup 4)).index = 4 ∧
      center (DihedralGroup 4 ⧸ center (DihedralGroup 4)) ≠ ⊥ ∧
      Nonempty (DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃*
        Multiplicative (ZMod 2 × ZMod 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ hc
    obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime (N := center G) hc
    let f : center G × K →* G :=
      { toFun := fun p => (p.1 : G) * (p.2 : G)
        map_one' := by simp
        map_mul' := fun p q => by
          have := mem_center_iff.mp q.1.2 (p.2 : G)
          change (p.1 : G) * q.1 * ((p.2 : G) * q.2) = p.1 * p.2 * (q.1 * q.2)
          rw [mul_assoc, mul_assoc, ← mul_assoc (q.1 : G), ← this, mul_assoc] }
    have bij : Function.Bijective f := hK
    let e := MulEquiv.ofBijective f bij
    have hZ : ∀ x : G, x ∈ center G → x ∈ K → x = 1 := fun x h1 h2 =>
      disjoint_def.mp hK.disjoint h1 h2
    have : K.Normal := by
      constructor
      intro k hk g
      obtain ⟨⟨z, l⟩, rfl⟩ := bij.2 g
      change (z : G) * l * k * ((z : G) * l)⁻¹ ∈ K
      have : (z : G) * l * k * ((z : G) * l)⁻¹ = (l : G) * k * (l : G)⁻¹ := by
        have c := mem_center_iff.mp z.2
        have r : (z : G) * l * k * ((z : G) * l)⁻¹ =
            z * ((l : G) * k * (l : G)⁻¹) * (z : G)⁻¹ := by group
        rw [r, ← c, mul_inv_cancel_right]
      rw [this]
      exact K.mul_mem (K.mul_mem l.2 hk) (K.inv_mem l.2)
    have iso : G ⧸ center G ≃* K := hK.symm.QuotientMulEquiv
    refine ⟨⟨e.symm.trans (MulEquiv.prodCongr (MulEquiv.refl _) iso.symm)⟩, ?_⟩
    have cK : center K = ⊥ := by
      rw [eq_bot_iff]
      intro k hk
      have : (k : G) ∈ center G := by
        rw [mem_center_iff]
        intro g
        obtain ⟨⟨z, l⟩, rfl⟩ := bij.2 g
        change (z : G) * l * k = k * ((z : G) * l)
        have h1 : (l : G) * k = k * l := congrArg Subtype.val (mem_center_iff.mp hk l)
        rw [mul_assoc, h1, ← mul_assoc, ← mem_center_iff.mp z.2 (k : G), mul_assoc]
      exact mem_bot.mpr (Subtype.ext (hZ _ this k.2))
    rw [eq_bot_iff]
    intro q hq
    have : iso q ∈ center K := by
      rw [mem_center_iff]
      intro l
      have := congrArg iso (mem_center_iff.mp hq (iso.symm l))
      simpa using this
    rw [cK, mem_bot] at this
    exact mem_bot.mpr (iso.injective (this.trans (map_one iso).symm))
  · have s3 : ∀ a : Equiv.Perm (Fin 3), (∀ b, b * a = a * b) → a = 1 := by decide
    have z : center (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) = Subgroup.prod ⊥ ⊤ := by
      ext ⟨a, c⟩
      rw [mem_center_iff, mem_prod, mem_bot]
      constructor
      · intro h
        exact ⟨s3 a fun b => congrArg Prod.fst (h (b, 1)), mem_top _⟩
      · rintro ⟨rfl, -⟩ ⟨b, d⟩
        exact Prod.ext (by simp) (mul_comm d c)
    have cz : Nat.card (center (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) = 5 := by
      rw [z, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, card_bot, card_top]
      simp [Nat.card_eq_fintype_card]
    refine ⟨fun h => ?_, z, cz, ?_⟩
    · have : ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by decide
      exact this fun a b => congrArg Prod.fst (h (a, 1) (b, 1))
    · have := (center (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))).card_mul_index
      rw [cz, Nat.card_prod] at this
      have s : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
        rw [Nat.card_eq_fintype_card]; decide
      have t : Nat.card (Multiplicative (ZMod 5)) = 5 := by
        rw [Nat.card_eq_fintype_card]; rfl
      rw [s, t] at this
      omega
  · have cz : Nat.card (center (DihedralGroup 4)) = 2 := by
      have e : ∀ x : DihedralGroup 4, x ∈ center (DihedralGroup 4) ↔ ∀ y, y * x = x * y :=
        fun x => mem_center_iff
      rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
      decide
    have ci : (center (DihedralGroup 4)).index = 4 := by
      have := (center (DihedralGroup 4)).card_mul_index
      rw [cz, DihedralGroup.nat_card] at this
      omega
    have klein : IsKleinFour (DihedralGroup 4 ⧸ center (DihedralGroup 4)) := by
      have c4 : Nat.card (DihedralGroup 4 ⧸ center (DihedralGroup 4)) = 4 := ci
      have sq : ∀ q : DihedralGroup 4 ⧸ center (DihedralGroup 4), q ^ 2 = 1 := by
        intro q
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_center_iff]
        revert y
        decide
      refine ⟨c4, ?_⟩
      have : Finite (DihedralGroup 4 ⧸ center (DihedralGroup 4)) :=
        Nat.finite_of_card_ne_zero (by rw [c4]; decide)
      have : Nontrivial (DihedralGroup 4 ⧸ center (DihedralGroup 4)) :=
        Finite.one_lt_card_iff_nontrivial.mp (by rw [c4]; decide)
      exact Monoid.exponent_eq_prime_iff Nat.prime_two |>.mpr
        fun q hq => orderOf_eq_prime (sq q) hq
    refine ⟨cz, ci, fun h => ?_, IsKleinFour.nonempty_mulEquiv⟩
    have m : (QuotientGroup.mk (DihedralGroup.r 1) :
        DihedralGroup 4 ⧸ center (DihedralGroup 4)) ∈ center _ := by
      rw [mem_center_iff]
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, mem_center_iff]
      revert y
      decide
    rw [h, mem_bot, QuotientGroup.eq_one_iff, mem_center_iff] at m
    have : ¬ ∀ y : DihedralGroup 4, y * DihedralGroup.r 1 = DihedralGroup.r 1 * y := by decide
    exact this m

/-! ### Exercise 15 -/

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.15.solution` (Gaschütz). -/
theorem ex15 {G : Type*} [Group G] [Finite G] (A H K : Subgroup G) [A.Normal]
    [IsMulCommutative A] (hAH : A ≤ H) (cop : Nat.Coprime (Nat.card A) H.index)
    (_hKH : K ≤ H) (disj : Disjoint A K)
    (prod : ∀ h ∈ H, ∃ a ∈ A, ∃ k ∈ K, a * k = h) :
    ∃ L : Subgroup G, A.IsComplement' L := by
  classical
  have := Fintype.ofFinite (G ⧸ H)
  -- the `A`-part of an element of `H`
  have ex : ∀ h : H, ∃ a : A, (a : G)⁻¹ * h ∈ K := by
    rintro ⟨h, hh⟩
    obtain ⟨a, ha, k, hk, rfl⟩ := prod h hh
    exact ⟨⟨a, ha⟩, by simpa using hk⟩
  choose δ hδ using ex
  have uniq : ∀ (h : H) (a : A), (a : G)⁻¹ * h ∈ K → δ h = a := by
    intro h a ha
    have m : (a : G)⁻¹ * δ h ∈ K := by
      have := K.mul_mem ha (K.inv_mem (hδ h))
      simpa [mul_assoc] using this
    have := disjoint_def.mp disj (A.mul_mem (A.inv_mem a.2) (δ h).2) m
    exact Subtype.ext (inv_mul_eq_one.mp this).symm
  let cA (g : G) (a : A) : A := ⟨g * a * g⁻¹, Subgroup.Normal.conj_mem _ a.2 g⟩
  have cocycle : ∀ h1 h2 : H, δ (h1 * h2) = δ h1 * cA h1 (δ h2) := by
    intro h1 h2
    apply uniq
    have m := K.mul_mem (K.mul_mem (K.mul_mem (hδ h2) (K.one_mem)) K.one_mem) K.one_mem
    have e : ((δ h1 * cA h1 (δ h2) : A) : G)⁻¹ * ((h1 * h2 : H) : G) =
        (h1 : G) * (δ h2 : G)⁻¹ * (h1 : G)⁻¹ * ((δ h1 : G)⁻¹ * h1) * h2 := by
      change ((δ h1 : G) * ((h1 : G) * (δ h2 : G) * (h1 : G)⁻¹))⁻¹ * ((h1 : G) * h2) = _
      group
    -- `(δ h1)⁻¹ h1 = k1`, and `h1 = δ h1 * k1`
    have k1 := hδ h1
    have e2 : (h1 : G) * (δ h2 : G)⁻¹ * (h1 : G)⁻¹ * ((δ h1 : G)⁻¹ * h1) * h2 =
        ((δ h1 : G)⁻¹ * h1) * ((δ h2 : G)⁻¹ * h2) := by
      have comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy =>
        congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : A) ⟨y, hy⟩)
      set k := (δ h1 : G)⁻¹ * h1 with hk
      have hh : (h1 : G) = δ h1 * k := by rw [hk, mul_inv_cancel_left]
      have c : k * (δ h2 : G)⁻¹ * k⁻¹ ∈ A :=
        Subgroup.Normal.conj_mem _ (A.inv_mem (δ h2).2) k
      have : (h1 : G) * (δ h2 : G)⁻¹ * (h1 : G)⁻¹ = k * (δ h2 : G)⁻¹ * k⁻¹ := by
        rw [hh]
        have r : (δ h1 : G) * k * (δ h2 : G)⁻¹ * ((δ h1 : G) * k)⁻¹ =
            (δ h1 : G) * (k * (δ h2 : G)⁻¹ * k⁻¹) * (δ h1 : G)⁻¹ := by group
        rw [r, comm _ (δ h1).2 _ c, mul_inv_cancel_right]
      rw [this]
      group
    rw [e, e2]
    exact K.mul_mem k1 (hδ h2)
  have onA : ∀ (a : A) (h : (a : G) ∈ H), δ ⟨a, h⟩ = a := fun a h =>
    uniq _ a (by simp)
  -- transversal of `H`
  let t : G ⧸ H → G := Quotient.out
  have ht : ∀ q, (QuotientGroup.mk (t q) : G ⧸ H) = q := fun q => QuotientGroup.out_eq' q
  have mem : ∀ (g : G) (q : G ⧸ H), (t q)⁻¹ * g * t (g⁻¹ • q) ∈ H := by
    intro g q
    have : (QuotientGroup.mk (t q) : G ⧸ H) = QuotientGroup.mk (g * t (g⁻¹ • q)) := by
      rw [ht]
      change q = g • (QuotientGroup.mk (t (g⁻¹ • q)) : G ⧸ H)
      rw [ht, smul_inv_smul]
    rw [mul_assoc]
    exact QuotientGroup.eq.mp this
  let η (g : G) (q : G ⧸ H) : H := ⟨_, mem g q⟩
  let term (g : G) (q : G ⧸ H) : A := cA (t q) (δ (η g q))
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  let θ (g : G) : A := ∏ q, term g q
  have cAmul : ∀ (g : G) (x y : A), cA g (x * y) = cA g x * cA g y := by
    intro g x y
    apply Subtype.ext
    change g * ((x : G) * y) * g⁻¹ = g * x * g⁻¹ * (g * y * g⁻¹)
    group
  let C (g : G) : A →* A := MonoidHom.mk' (cA g) (cAmul g)
  have θmul : ∀ g1 g2, θ (g1 * g2) = θ g1 * cA g1 (θ g2) := by
    intro g1 g2
    have split : ∀ q, term (g1 * g2) q = term g1 q * cA g1 (term g2 (g1⁻¹ • q)) := by
      intro q
      have hη : η (g1 * g2) q = η g1 q * η g2 (g1⁻¹ • q) := by
        apply Subtype.ext
        change (t q)⁻¹ * (g1 * g2) * t ((g1 * g2)⁻¹ • q) =
          ((t q)⁻¹ * g1 * t (g1⁻¹ • q)) *
            ((t (g1⁻¹ • q))⁻¹ * g2 * t (g2⁻¹ • g1⁻¹ • q))
        rw [mul_inv_rev, mul_smul]
        group
      change cA (t q) (δ (η (g1 * g2) q)) = _
      rw [hη, cocycle, cAmul]
      congr 1
      apply Subtype.ext
      change t q * ((η g1 q : G) * δ (η g2 (g1⁻¹ • q)) * (η g1 q : G)⁻¹) * (t q)⁻¹ =
        g1 * (t (g1⁻¹ • q) * δ (η g2 (g1⁻¹ • q)) * (t (g1⁻¹ • q))⁻¹) * g1⁻¹
      change t q * (((t q)⁻¹ * g1 * t (g1⁻¹ • q)) * δ (η g2 (g1⁻¹ • q)) *
        ((t q)⁻¹ * g1 * t (g1⁻¹ • q))⁻¹) * (t q)⁻¹ = _
      group
    change (∏ q, term (g1 * g2) q) = (∏ q, term g1 q) * C g1 (∏ q, term g2 q)
    rw [Finset.prod_congr rfl fun q _ => split q, Finset.prod_mul_distrib, map_prod]
    congr 1
    exact Equiv.prod_comp (MulAction.toPerm g1⁻¹) (fun q => C g1 (term g2 q))
  have θA : ∀ a : A, θ a = a ^ H.index := by
    intro a
    have : ∀ q, term a q = a := by
      intro q
      have fix : (a : G)⁻¹ • q = q := by
        conv_rhs => rw [← ht q]
        conv_lhs => rw [← ht q]
        change (QuotientGroup.mk ((a : G)⁻¹ * t q) : G ⧸ H) = QuotientGroup.mk (t q)
        rw [QuotientGroup.eq]
        have : ((a : G)⁻¹ * t q)⁻¹ * t q = (t q)⁻¹ * a * t q := by group
        rw [this]
        have := Subgroup.Normal.conj_mem _ a.2 (t q)⁻¹
        rw [inv_inv] at this
        exact hAH this
      have m : (t q)⁻¹ * a * t q ∈ A := by
        have := Subgroup.Normal.conj_mem _ a.2 (t q)⁻¹
        rwa [inv_inv] at this
      have hη : η a q = ⟨(t q)⁻¹ * a * t q, hAH m⟩ := by
        apply Subtype.ext
        change (t q)⁻¹ * a * t ((a : G)⁻¹ • q) = _
        rw [fix]
      change cA (t q) (δ (η a q)) = a
      rw [hη, onA ⟨_, m⟩ (hAH m)]
      apply Subtype.ext
      change t q * ((t q)⁻¹ * a * t q) * (t q)⁻¹ = a
      group
    change ∏ q, term a q = _
    rw [Finset.prod_congr rfl fun q _ => this q, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rfl
  have θ1 : θ 1 = 1 := by simpa using θA 1
  let L : Subgroup G :=
    { carrier := {g | θ g = 1}
      one_mem' := θ1
      mul_mem' := by
        intro x y hx hy
        change θ (x * y) = 1
        rw [θmul, hx, hy, one_mul]
        exact map_one (C x)
      inv_mem' := by
        intro x hx
        change θ x⁻¹ = 1
        have := θmul x x⁻¹
        rw [mul_inv_cancel, θ1, hx, one_mul] at this
        have inj : Function.Injective (cA x) := by
          intro u v e
          have := congrArg Subtype.val e
          exact Subtype.ext (mul_left_cancel (mul_right_cancel this))
        exact inj (this.symm.trans (map_one (C x)).symm) }
  have pow : Function.Bijective (fun a : A => a ^ H.index) :=
    (powCoprime cop).bijective
  refine ⟨L, isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rw [disjoint_def]
    intro x hx hxL
    have h1 : (⟨x, hx⟩ : A) ^ H.index = 1 := (θA ⟨x, hx⟩).symm.trans hxL
    have : (⟨x, hx⟩ : A) = 1 := pow.1 (by simpa using h1)
    exact congrArg Subtype.val this
  · refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨a, ha⟩ := pow.2 (θ g)
    refine ⟨a, a.2, (a : G)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    change θ ((a : G)⁻¹ * g) = 1
    have h1 : θ ((a⁻¹ : A) : G) = (a ^ H.index)⁻¹ := by rw [θA, inv_pow]
    have h2 : cA ((a⁻¹ : A) : G) (θ g) = θ g := by
      apply Subtype.ext
      change ((a⁻¹ : A) : G) * (θ g : G) * ((a⁻¹ : A) : G)⁻¹ = (θ g : G)
      have := congrArg Subtype.val (mul_comm a⁻¹ (θ g))
      change ((a⁻¹ : A) : G) * (θ g : G) = (θ g : G) * ((a⁻¹ : A) : G) at this
      rw [this, mul_inv_cancel_right]
    change θ (((a⁻¹ : A) : G) * g) = 1
    rw [θmul, h1, h2]
    rw [show a ^ H.index = θ g from ha, inv_mul_cancel]

/-! ### Exercise 9 -/

open Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared
open Arche.Lessons.Astra.ExtensionsDerivationsAndSchurZassenhaus1
open Arche.Lessons.Astra.ExtensionsSplitExtensions1.Section

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.09.solution`: the lines C, D, A, B, E, F
in this order, and the failure of X and Y in `S_3`. -/
theorem ex09 :
    (∀ (Q A G : Type*) [Group Q] [AddCommGroup A] [Group G] [DistribMulAction Q A]
      (E : GroupExtension (Multiplicative A) G Q) (s : E.Splitting)
      (act : ∀ (x : Q) (a : A), E.inl (ofAdd (x • a)) = s x * E.inl (ofAdd a) * (s x)⁻¹)
      (d d' : Z1 Q A) (g : G),
      (Complements.K E s act d').val = cj g (Complements.K E s act d).val →
      ∃ a : A, ∃ k ∈ (Complements.K E s act d).val,
        g = E.inl (ofAdd a) * k ∧
        cj k (Complements.K E s act d).val = (Complements.K E s act d).val ∧
        (Complements.K E s act d').val = cj (E.inl (ofAdd a)) (Complements.K E s act d).val ∧
        (∀ y : Q, E.inl (ofAdd a) * (E.inl (ofAdd (d.val y)) * s y) * (E.inl (ofAdd a))⁻¹ =
          E.inl (ofAdd (d.val y + a - y • a)) * s y) ∧
        (∀ y : Q, d'.val y = d.val y + (a - y • a)) ∧
        d' - d ∈ B1 Q A) ∧
    (∃ a ∈ alternatingGroup (Fin 3), ∃ t : Equiv.Perm (Fin 3), t.IsSwap ∧ a * t ≠ t * a) ∧
    (∀ L : Subgroup (Equiv.Perm (Fin 3)), (alternatingGroup (Fin 3)).IsComplement' L ↔
      ∃ t : Equiv.Perm (Fin 3), t.IsSwap ∧ L = zpowers t) ∧
    Nat.card {L : Subgroup (Equiv.Perm (Fin 3)) //
      (alternatingGroup (Fin 3)).IsComplement' L} = 3 ∧
    (∀ L M : Subgroup (Equiv.Perm (Fin 3)), (alternatingGroup (Fin 3)).IsComplement' L →
      (alternatingGroup (Fin 3)).IsComplement' M → ∃ g, cj g L = M) := by
  have sw : ∀ t : Equiv.Perm (Fin 3), t.IsSwap ↔ orderOf t = 2 := by
    intro t
    rw [orderOf_eq_prime_iff]
    unfold Equiv.Perm.IsSwap
    revert t
    decide
  have c3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have i2 : (alternatingGroup (Fin 3)).index = 2 := by
    have := (alternatingGroup (Fin 3)).card_mul_index
    rw [c3, c6] at this
    omega
  have cop : Nat.Coprime (Nat.card (alternatingGroup (Fin 3))) (alternatingGroup (Fin 3)).index := by
    rw [c3, i2]; decide
  have zc : ∀ t : Equiv.Perm (Fin 3), t.IsSwap → Nat.card (zpowers t) = 2 := fun t ht => by
    rw [Nat.card_zpowers, (sw t).mp ht]
  have comp : ∀ L : Subgroup (Equiv.Perm (Fin 3)), (alternatingGroup (Fin 3)).IsComplement' L ↔
      ∃ t : Equiv.Perm (Fin 3), t.IsSwap ∧ L = zpowers t := by
    intro L
    rw [Hall.by_order _ cop, i2]
    constructor
    · intro hL
      have : Nontrivial L := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, hx⟩ := exists_ne (1 : L)
      have o : orderOf x = 2 :=
        (Nat.dvd_prime Nat.prime_two).mp (hL ▸ orderOf_dvd_natCard x) |>.resolve_left
          (fun h => hx (orderOf_eq_one_iff.mp h))
      have ht : (x : Equiv.Perm (Fin 3)).IsSwap := (sw _).mpr (by rw [orderOf_coe, o])
      refine ⟨x, ht, (eq_of_le_of_card_ge (by rw [zpowers_le]; exact x.2) ?_).symm⟩
      rw [zc _ ht, hL]
    · rintro ⟨t, ht, rfl⟩
      exact zc t ht
  refine ⟨?_, ?_, comp, ?_, ?_⟩
  · intro Q A G _ _ _ _ E s act d d' g h
    have inK : ∀ y : Q, E.inl (ofAdd (d.val y)) * s y ∈ (Complements.K E s act d).val :=
      fun y => (Complements.members E s act d _).mpr ⟨y, rfl⟩
    have dec : ∃ a : A, ∃ k ∈ (Complements.K E s act d).val, g = E.inl (ofAdd a) * k := by
      obtain ⟨⟨⟨_, a, rfl⟩, k⟩, e⟩ := (Complements.K E s act d).property.2 g
      exact ⟨a.toAdd, k, k.2, e.symm⟩
    obtain ⟨a, k, hk, hg⟩ := dec
    have hD : cj k (Complements.K E s act d).val = (Complements.K E s act d).val :=
      (cj_eq_self _ _).mpr (le_normalizer hk)
    have hA : (Complements.K E s act d').val =
        cj (E.inl (ofAdd a)) (Complements.K E s act d).val := by
      rw [h, hg, cj_mul, hD]
    have hu : (Complements.K E s act d').val =
        (Complements.K E s act (d + principal Q A a)).val :=
      hA.trans (Complements.byKernel E s act d a)
    have hd : d' = d + principal Q A a :=
      (Complements.K E s act).injective (Subtype.ext hu)
    refine ⟨a, k, hk, hg, hD, hA, fun y => ?_, fun y => ?_, ⟨a, ?_⟩⟩
    · have com : E.inl (ofAdd a) * E.inl (ofAdd (d.val y)) =
          E.inl (ofAdd (d.val y)) * E.inl (ofAdd a) :=
        ((Commute.all (ofAdd a) (ofAdd (d.val y))).map E.inl).eq
      rw [ofAdd_sub, ofAdd_add, map_div, map_mul, act, ← mul_assoc (E.inl (ofAdd a)), com,
        div_eq_mul_inv]
      group
    · rw [hd]; rfl
    · rw [hd, add_sub_cancel_left]
  · refine ⟨finRotate 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide, Equiv.swap 0 1,
      ⟨0, 1, by decide, rfl⟩, by decide⟩
  · let T := {t : Equiv.Perm (Fin 3) // t.IsSwap}
    have cT : Nat.card T = 3 := by
      have : ∀ t : Equiv.Perm (Fin 3), t.IsSwap ↔ (t ^ 2 = 1 ∧ t ≠ 1) := fun t =>
        (sw t).trans orderOf_eq_prime_iff
      rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_fintype_card]
      decide
    let f : T → {L : Subgroup (Equiv.Perm (Fin 3)) //
        (alternatingGroup (Fin 3)).IsComplement' L} :=
      fun t => ⟨zpowers t.1, (comp _).mpr ⟨t.1, t.2, rfl⟩⟩
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨t, ht⟩ ⟨u, hu⟩ e
        have e' : zpowers t = zpowers u := congrArg Subtype.val e
        have m : u ∈ zpowers t := e' ▸ mem_zpowers u
        rw [← (isOfFinOrder_of_finite t).mem_powers_iff_mem_zpowers,
          (isOfFinOrder_of_finite t).mem_powers_iff_mem_range_orderOf, (sw t).mp ht] at m
        simp [Finset.range_add_one] at m
        rcases m with m | m
        · exact Subtype.ext m.symm
        · have := (sw u).mp hu
          rw [m, orderOf_one] at this
          omega
      · rintro ⟨L, hL⟩
        obtain ⟨t, ht, rfl⟩ := (comp L).mp hL
        exact ⟨⟨t, ht⟩, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans cT
  · intro L M hL hM
    have : IsMulCommutative (alternatingGroup (Fin 3)) := ⟨⟨by decide⟩⟩
    obtain ⟨a, ha⟩ := (Hall.average _ cop).2.1 L M hL hM
    exact ⟨a.val, ha⟩

/-! ### Complements in a semidirect product by a module -/

/-- The action of `Q` on the module `A`, written multiplicatively. -/
def act (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] :
    Q →* MulAut (Multiplicative A) where
  toFun x := (DistribMulAction.toAddEquiv A x).toMultiplicative
  map_one' := by
    ext a
    exact congrArg ofAdd (one_smul Q a.toAdd)
  map_mul' x y := by
    ext a
    exact congrArg ofAdd (mul_smul x y a.toAdd)

/-- `A ⋊ Q`. -/
abbrev SD (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A] :=
  Multiplicative A ⋊[act Q A] Q

section SD

variable (Q A : Type*) [Group Q] [AddCommGroup A] [DistribMulAction Q A]

abbrev ext : GroupExtension (Multiplicative A) (SD Q A) Q :=
  SemidirectProduct.toGroupExtension (act Q A)

abbrev sec : (ext Q A).Splitting := SemidirectProduct.inr_splitting (act Q A)

lemma sec_act (x : Q) (a : A) :
    (ext Q A).inl (ofAdd (x • a)) = sec Q A x * (ext Q A).inl (ofAdd a) * (sec Q A x)⁻¹ := by
  change (SemidirectProduct.inl (act Q A x (ofAdd a)) : SD Q A) =
    SemidirectProduct.inr x * SemidirectProduct.inl (ofAdd a) * (SemidirectProduct.inr x)⁻¹
  rw [SemidirectProduct.inl_aut, map_inv]

/-- The complements of `A` in `A ⋊ Q` are the graphs of the derivations. -/
noncomputable abbrev graphs : Z1 Q A ≃ Complements.Comps (ext Q A) :=
  Complements.K (ext Q A) (sec Q A) (sec_act Q A)

lemma mem_graphs (d : Z1 Q A) (g : SD Q A) :
    g ∈ (graphs Q A d).val ↔ ∃ x : Q, (⟨ofAdd (d.val x), x⟩ : SD Q A) = g := by
  rw [Complements.members]
  have : ∀ x : Q, (ext Q A).inl (ofAdd (d.val x)) * sec Q A x = ⟨ofAdd (d.val x), x⟩ :=
    fun x => (SemidirectProduct.mk_eq_inl_mul_inr _ _).symm
  exact exists_congr fun x => by rw [← this x]; rfl

lemma conj_graphs (u v : Z1 Q A) :
    (∃ g : SD Q A, cj g (graphs Q A u).val = (graphs Q A v).val) ↔ v - u ∈ B1 Q A :=
  Complements.iffB (ext Q A) (sec Q A) (sec_act Q A) u v

/-- Complements are counted by `Z^1`, classes by `H^1`, and each class has `|B^1|` members. -/
lemma counts :
    Nat.card {K : Subgroup (SD Q A) // (ext Q A).inl.range.IsComplement' K} =
      Nat.card (Z1 Q A) ∧
    Nat.card (Complements.Classes (ext Q A)) = Nat.card (H1 Q A) ∧
    (∀ u : Z1 Q A, Nat.card (Complements.orbit (graphs Q A u).val) = Nat.card (B1 Q A)) := by
  refine ⟨(Nat.card_congr (graphs Q A)).symm, ?_, fun u => ?_⟩
  · obtain ⟨e, _⟩ := Complements.correspondenceH (ext Q A) (sec Q A) (sec_act Q A)
    exact Nat.card_congr e
  · obtain ⟨e, _⟩ := Complements.classSize (ext Q A) (sec Q A) (sec_act Q A) u
    exact (Nat.card_congr e).symm

end SD

/-! ### Exercise 14 -/

/-- The module `F_p^2`. -/
def Col (p : ℕ) := ZMod p × ZMod p

instance (p : ℕ) : AddCommGroup (Col p) := inferInstanceAs (AddCommGroup (ZMod p × ZMod p))
instance (p : ℕ) : DecidableEq (Col p) := inferInstanceAs (DecidableEq (ZMod p × ZMod p))
instance (p : ℕ) [NeZero p] : Fintype (Col p) := inferInstanceAs (Fintype (ZMod p × ZMod p))

/-- `t^k (x, y) = (x + k y, y)`. -/
instance (p : ℕ) : DistribMulAction (Multiplicative (ZMod p)) (Col p) where
  smul k v := (v.1 + toAdd k * v.2, v.2)
  one_smul v := by
    change ((v.1 + 0 * v.2, v.2) : ZMod p × ZMod p) = v
    rw [zero_mul, add_zero]
    rfl
  mul_smul k l v := by
    change ((v.1 + (toAdd k + toAdd l) * v.2, v.2) : ZMod p × ZMod p) =
      (v.1 + toAdd l * v.2 + toAdd k * v.2, v.2)
    exact Prod.ext (by ring) rfl
  smul_zero k := by
    change (((0 : ZMod p) + toAdd k * 0, (0 : ZMod p)) : ZMod p × ZMod p) = (0, 0)
    simp
  smul_add k v w := by
    change ((v.1 + w.1 + toAdd k * (v.2 + w.2), v.2 + w.2) : ZMod p × ZMod p) =
      (v.1 + toAdd k * v.2 + (w.1 + toAdd k * w.2), v.2 + w.2)
    exact Prod.ext (by ring) rfl

lemma col_smul (p : ℕ) (k : Multiplicative (ZMod p)) (v : Col p) :
    k • v = ((v.1 + toAdd k * v.2, v.2) : ZMod p × ZMod p) := rfl

lemma col_card (p : ℕ) [NeZero p] : Nat.card (Col p) = p ^ 2 := by
  change Nat.card (ZMod p × ZMod p) = p ^ 2
  rw [Nat.card_prod, Nat.card_zmod, sq]

lemma col_line (p : ℕ) [NeZero p] (H : AddSubgroup (Col p)) (h : ∀ v : Col p, v ∈ H ↔ v.2 = 0) :
    Nat.card H = p := by
  let e : ZMod p ≃ H :=
    { toFun := fun x => ⟨((x, 0) : ZMod p × ZMod p), (h _).mpr rfl⟩
      invFun := fun v => v.1.1
      left_inv := fun x => rfl
      right_inv := fun v => Subtype.ext (Prod.ext rfl ((h _).mp v.2).symm) }
  rw [← Nat.card_congr e, Nat.card_zmod]

lemma col_sum (p : ℕ) (k : ZMod p) (v : Col p) (n : ℕ) :
    ∑ i ∈ Finset.range n, (ofAdd k) ^ i • v =
      (((n : ZMod p) * v.1 + (n.choose 2 : ℕ) * k * v.2, (n : ZMod p) * v.2) :
        ZMod p × ZMod p) := by
  induction n with
  | zero =>
    change (0 : ZMod p × ZMod p) = _
    simp
    rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    change ((_ + (v.1 + toAdd ((ofAdd k) ^ n) * v.2), _ + v.2) : ZMod p × ZMod p) = _
    have c : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, c]
    push_cast
    exact Prod.ext (by ring) (by ring)

/-- The unitriangular matrix of `((x, y), t^k)`. -/
def uni (p : ℕ) : SD (Multiplicative (ZMod p)) (Col p) →* Matrix (Fin 3) (Fin 3) (ZMod p) where
  toFun g := !![1, toAdd g.right, (toAdd g.left).1; 0, 1, (toAdd g.left).2; 0, 0, 1]
  map_one' := by
    change !![1, (0 : ZMod p), 0; 0, 1, 0; 0, 0, 1] = 1
    exact Matrix.one_fin_three.symm
  map_mul' g h := by
    have e1 : toAdd (g * h).right = toAdd g.right + toAdd h.right := rfl
    have e2 : (toAdd (g * h).left).1 =
        (toAdd g.left).1 + ((toAdd h.left).1 + toAdd g.right * (toAdd h.left).2) := rfl
    have e3 : (toAdd (g * h).left).2 = (toAdd g.left).2 + (toAdd h.left).2 := rfl
    rw [e1, e2, e3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.14.solution`. -/
theorem ex14 :
    (∀ p : ℕ, p.Prime →
      let Q := Multiplicative (ZMod p)
      let G := SD Q (Col p)
      let comps := {K : Subgroup G // (ext Q (Col p)).inl.range.IsComplement' K}
      let classes := Complements.Classes (ext Q (Col p))
      (∀ (k : ZMod p) (v : Col p), (ofAdd k : Q) • v =
        ((v.1 + k * v.2, v.2) : ZMod p × ZMod p)) ∧
      (∀ v : Col p, Arche.Lessons.GroupProofs.ExtensionsCohomology2.Shared.norm (ofAdd 1 : Q) v =
        (((p.choose 2 : ℕ) * v.2, 0) : ZMod p × ZMod p)) ∧
      (∀ v : Col p, v - (ofAdd 1 : Q) • v = ((-v.2, 0) : ZMod p × ZMod p)) ∧
      Nat.card G = p ^ 3 ∧ (¬ ∀ g h : G, g * h = h * g) ∧
      (p = 2 → Nat.card comps = 2 ∧ Nat.card classes = 1) ∧
      (p ≠ 2 → Nat.card comps = p ^ 2 ∧ Nat.card classes = p ∧
        (∀ K : comps, Nat.card (Complements.orbit K.1) = p) ∧
        (∀ g : G, g ≠ 1 → orderOf g = p)) ∧
      (∃ f : G →* Matrix (Fin 3) (Fin 3) (ZMod p), Function.Injective f ∧
        Set.range f = {M | M 0 0 = 1 ∧ M 1 1 = 1 ∧ M 2 2 = 1 ∧
          M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0})) ∧
    Nat.card {g : SD (Multiplicative (ZMod 2)) (Col 2) // g.right ≠ 1 ∧ orderOf g = 2} = 2 ∧
    Nonempty (SD (Multiplicative (ZMod 2)) (Col 2) ≃* DihedralGroup 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp Q G comps classes
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have cQ : Nat.card Q = p := Nat.card_zmod p
    have cA := col_card p
    have cG : Nat.card G = p ^ 3 := by
      change Nat.card (SD (Multiplicative (ZMod p)) (Col p)) = p ^ 3
      rw [SemidirectProduct.card]
      change Nat.card (Col p) * Nat.card (ZMod p) = p ^ 3
      rw [cA, Nat.card_zmod, ← pow_succ]
    let t : Q := ofAdd 1
    have ht : ∀ q : Q, q ∈ zpowers t := by
      intro q
      refine ⟨((toAdd q).val : ℤ), ?_⟩
      apply toAdd.injective
      change toAdd ((ofAdd (1 : ZMod p)) ^ ((toAdd q).val : ℤ)) = toAdd q
      rw [zpow_natCast, toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val]
    have normv : ∀ v : Col p, norm t v = (((p.choose 2 : ℕ) * v.2, 0) : ZMod p × ZMod p) := by
      intro v
      change partialNorm t (Nat.card Q) v = _
      rw [partialNorm_apply, cQ, col_sum, ZMod.natCast_self, zero_mul, zero_mul, zero_add, mul_one]
    have vanish : p ≠ 2 → (p.choose 2 : ZMod p) = 0 := fun h2 => by
      rw [ZMod.natCast_eq_zero_iff]
      exact hp.dvd_choose_self (by decide) (by have := hp.two_le; omega)
    have cZ : Nat.card (Z1 Q (Col p)) = Nat.card (norm (A := Col p) t).ker :=
      Nat.card_congr
        (Arche.Lessons.GroupProofs.ExtensionsCohomology2.H1Cyclic.value (Col p) ht).toEquiv
    have cB : Nat.card (B1 Q (Col p)) = p := by
      have k : Nat.card (principal Q (Col p)).ker = p := by
        refine col_line p _ fun v => ⟨fun h => ?_, fun h => ?_⟩
        · have e : v - t • v = 0 := congrArg (fun d : Z1 Q (Col p) => d.val t) h
          have e1 : v.1 - (v.1 + 1 * v.2) = 0 := congrArg Prod.fst e
          rwa [one_mul, sub_add_cancel_left, neg_eq_zero] at e1
        · apply Subtype.ext
          funext q
          change v - q • v = 0
          rw [sub_eq_zero, col_smul, h, mul_zero, add_zero, ← h]
          rfl
      have m := (principal Q (Col p)).ker.card_mul_index
      rw [AddSubgroup.index_ker, k, cA, sq] at m
      exact Nat.eq_of_mul_eq_mul_left hp.pos m
    have cH : Nat.card (Z1 Q (Col p)) = Nat.card (H1 Q (Col p)) * p := by
      have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (B1 Q (Col p))
      rwa [cB] at e
    obtain ⟨c1, c2, c3⟩ := counts Q (Col p)
    have diff : ∀ v : Col p, v - t • v = ((-v.2, 0) : ZMod p × ZMod p) := by
      intro v
      change ((v.1 - (v.1 + 1 * v.2), v.2 - v.2) : ZMod p × ZMod p) = (-v.2, 0)
      rw [one_mul, sub_self, sub_add_cancel_left]
    refine ⟨fun _ _ => rfl, normv, diff, cG, ?_, ?_, ?_, ?_⟩
    · intro h
      have e := congrArg (fun g : G => (toAdd g.left).1)
        (h (SemidirectProduct.inr t) (SemidirectProduct.inl (ofAdd ((0, 1) : ZMod p × ZMod p))))
      change (0 : ZMod p) + (0 + 1 * 1) = 0 + (0 + 0 * 0) at e
      simp at e
    · intro h2
      have k : Nat.card (norm (A := Col p) t).ker = p := by
        refine col_line p _ fun v => ?_
        rw [AddMonoidHom.mem_ker, normv]
        have one : (p.choose 2 : ZMod p) = 1 := by subst h2; simp
        rw [one, one_mul]
        constructor
        · intro h; exact congrArg Prod.fst h
        · intro h; rw [h]; rfl
      rw [cZ, k] at c1 cH
      refine ⟨c1.trans h2, c2.trans ?_⟩
      exact (Nat.eq_of_mul_eq_mul_right hp.pos (by rw [one_mul]; exact cH)).symm
    · intro h2
      have k : Nat.card (norm (A := Col p) t).ker = p ^ 2 := by
        have : (norm (A := Col p) t).ker = ⊤ := by
          rw [eq_top_iff]
          intro v _
          rw [AddMonoidHom.mem_ker, normv, vanish h2, zero_mul]
          rfl
        rw [this, AddSubgroup.card_top, cA]
      rw [cZ, k] at c1 cH
      refine ⟨c1, c2.trans ?_, fun K => ?_, fun g hg => ?_⟩
      · exact (Nat.eq_of_mul_eq_mul_right hp.pos (by rw [← sq]; exact cH)).symm
      · obtain ⟨u, rfl⟩ := (graphs Q (Col p)).surjective K
        exact (c3 u).trans cB
      · refine orderOf_eq_prime ?_ hg
        have pw : ∀ n : ℕ, (g ^ n).left =
              ofAdd (∑ i ∈ Finset.range n, g.right ^ i • toAdd g.left) ∧
            (g ^ n).right = g.right ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            refine ⟨?_, by rw [pow_succ, SemidirectProduct.mul_right, ih.2, pow_succ]⟩
            rw [pow_succ, SemidirectProduct.mul_left, ih.1, ih.2, Finset.sum_range_succ, ofAdd_add]
            rfl
        apply SemidirectProduct.ext
        · rw [(pw p).1]
          change ofAdd (∑ i ∈ Finset.range p, (ofAdd (toAdd g.right)) ^ i • toAdd g.left) = 1
          rw [col_sum, ZMod.natCast_self, zero_mul, zero_mul, zero_add, vanish h2, zero_mul,
            zero_mul]
          rfl
        · have e : g.right ^ Nat.card Q = 1 := pow_card_eq_one'
          rw [cQ] at e
          exact (pw p).2.trans e
    · refine ⟨uni p, ?_, ?_⟩
      · intro g h e
        have e1 := congrFun (congrFun e 0) 1
        have e2 := congrFun (congrFun e 0) 2
        have e3 := congrFun (congrFun e 1) 2
        apply SemidirectProduct.ext
        · exact toAdd.injective (Prod.ext e2 e3)
        · exact toAdd.injective e1
      · ext M
        constructor
        · rintro ⟨g, rfl⟩
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩
          refine ⟨⟨ofAdd ((M 0 2, M 1 2) : ZMod p × ZMod p), ofAdd (M 0 1)⟩, ?_⟩
          change !![1, M 0 1, M 0 2; 0, 1, M 1 2; 0, 0, 1] = M
          conv_rhs => rw [Matrix.eta_fin_three M]
          rw [h1, h2, h3, h4, h5, h6]
  · let f : {g : SD (Multiplicative (ZMod 2)) (Col 2) // g.right ≠ 1 ∧ orderOf g = 2} →
        ZMod 2 := fun g => (toAdd g.1.left).1
    have key : ∀ g : SD (Multiplicative (ZMod 2)) (Col 2), g.right ≠ 1 ∧ orderOf g = 2 ↔
        g.right = ofAdd 1 ∧ (toAdd g.left).2 = 0 := by
      intro g
      have o : orderOf g = 2 ↔ g * g = 1 ∧ g ≠ 1 := by
        rw [orderOf_eq_prime_iff, sq]
      have r : g.right ≠ 1 ↔ g.right = ofAdd 1 := by
        generalize g.right = x
        revert x
        decide
      rw [o, r]
      constructor
      · rintro ⟨h1, h2, -⟩
        refine ⟨h1, ?_⟩
        have e : (toAdd (g * g).left).1 = 0 := by rw [h2]; rfl
        have m : (toAdd (g * g).left).1 =
            (toAdd g.left).1 + ((toAdd g.left).1 + toAdd g.right * (toAdd g.left).2) := rfl
        rw [m, h1, toAdd_ofAdd, one_mul] at e
        have two : ∀ x y : ZMod 2, x + (x + y) = 0 → y = 0 := by decide
        exact two _ _ e
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_, fun h => ?_⟩
        · apply SemidirectProduct.ext
          · apply toAdd.injective
            have m1 : (toAdd (g * g).left).1 =
                (toAdd g.left).1 + ((toAdd g.left).1 + toAdd g.right * (toAdd g.left).2) := rfl
            have m2 : (toAdd (g * g).left).2 = (toAdd g.left).2 + (toAdd g.left).2 := rfl
            have two : ∀ x : ZMod 2, x + (x + 0) = 0 := by decide
            refine Prod.ext ?_ ?_
            · rw [m1, h2, mul_zero]; exact two _
            · rw [m2, h2, add_zero]; rfl
          · rw [SemidirectProduct.mul_right, h1]
            rfl
        · rw [h] at h1
          exact absurd h1 (by rw [SemidirectProduct.one_right]; decide)
    have bij : Function.Bijective f := by
      constructor
      · intro g h e
        obtain ⟨g1, g2⟩ := (key _).mp g.2
        obtain ⟨h1, h2⟩ := (key _).mp h.2
        apply Subtype.ext
        apply SemidirectProduct.ext
        · exact toAdd.injective (Prod.ext e (g2.trans h2.symm))
        · exact g1.trans h1.symm
      · intro x
        exact ⟨⟨⟨ofAdd ((x, 0) : ZMod 2 × ZMod 2), ofAdd 1⟩, (key _).mpr ⟨rfl, rfl⟩⟩, rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_zmod]
  · let a : SD (Multiplicative (ZMod 2)) (Col 2) :=
      ⟨ofAdd ((0, 1) : ZMod 2 × ZMod 2), ofAdd 1⟩
    let b : SD (Multiplicative (ZMod 2)) (Col 2) := ⟨1, ofAdd 1⟩
    let f : DihedralGroup 4 → SD (Multiplicative (ZMod 2)) (Col 2) := fun g => match g with
      | .r i => a ^ (ZMod.val (n := 4) i)
      | .sr i => b * a ^ (ZMod.val (n := 4) i)
    have mul : ∀ x y, f (x * y) = f x * f y := by
      set_option maxRecDepth 20000 in decide
    have bij : Function.Bijective (MonoidHom.mk' f mul) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · change Function.Injective f
        set_option maxRecDepth 20000 in decide
      · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, DihedralGroup.nat_card,
          SemidirectProduct.card]
        change 2 * 4 = Nat.card (Col 2) * Nat.card (ZMod 2)
        rw [col_card, Nat.card_zmod]
        rfl
    exact ⟨(MulEquiv.ofBijective _ bij).symm⟩

/-! ### Exercise 11: the infinite example -/

open Arche.Sections Arche.Lessons.LowDegree.BaerSum
open Arche.Lessons.GroupProofs.ExtensionsCohomology2

lemma sign_smul (a : ℤ) : (-1 : ℤˣ) • a = -a := by
  rw [Units.smul_def]; simp

lemma sign_gen : ∀ q : ℤˣ, q ∈ zpowers (-1 : ℤˣ) := by
  intro q
  rcases Int.units_eq_one_or q with rfl | rfl
  · exact one_mem _
  · exact mem_zpowers _

/-- The derivation with `d(t) = k`. -/
def signDer (k : ℤ) : Z1 ℤˣ ℤ :=
  ⟨fun u => if u = 1 then 0 else k, by
    intro x y
    rcases Int.units_eq_one_or x with rfl | rfl <;>
      rcases Int.units_eq_one_or y with rfl | rfl <;>
      simp [show (-1 : ℤˣ) ≠ 1 by decide]⟩

lemma signDer_value (d : Z1 ℤˣ ℤ) : d = signDer (d.val (-1)) := by
  apply Subtype.ext
  funext u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact derivation_one d
  · rfl

lemma signDer_at (k : ℤ) : (signDer k).val (-1) = k := by
  change (if (-1 : ℤˣ) = 1 then (0 : ℤ) else k) = k
  rw [ite_eq_right (by decide)]

lemma sign_principal (v : Z1 ℤˣ ℤ) : v ∈ B1 ℤˣ ℤ ↔ (2 : ℤ) ∣ v.val (-1) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    change a - (-1 : ℤˣ) • a = 2 * a
    rw [sign_smul]
    omega
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [signDer_value v, signDer_value (principal ℤˣ ℤ a)]
    congr 1
    change a - (-1 : ℤˣ) • a = v.val (-1)
    rw [sign_smul, ha]
    omega

lemma sign_splits {G : Type*} [Group G] (S : GroupExtension (Multiplicative ℤ) G ℤˣ) [Acts S] :
    Nonempty S.Splitting := by
  obtain ⟨u, hu⟩ := S.rightHom_surjective (-1)
  have h2 : u ^ 2 ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, hu]
    decide
  obtain ⟨a, ha⟩ := h2
  have inv : u * inc S (toAdd a) * u⁻¹ = inc S ((-1 : ℤˣ) • toAdd a) := by
    rw [← hu]
    exact Acts.conj u (toAdd a)
  have ha' : inc S (toAdd a) = u ^ 2 := ha
  have comm : u * u ^ 2 * u⁻¹ = u ^ 2 := by group
  rw [sign_smul, ha', comm, ← ha'] at inv
  have z : toAdd a = -toAdd a := congrArg toAdd (S.inl_injective inv)
  have a1 : a = 1 := toAdd.injective (show toAdd a = 0 by omega)
  have sq : u ^ 2 = 1 := by rw [← ha, a1, map_one]
  have ord : orderOf u ∣ orderOf (-1 : ℤˣ) := by
    have : orderOf (-1 : ℤˣ) = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by decide) (by decide)
    rw [this]
    exact orderOf_dvd_of_pow_eq_one sq
  let f : ℤˣ →* G := monoidHomOfForallMemZpowers sign_gen ord
  have fg : f (-1) = u := monoidHomOfForallMemZpowers_apply_gen sign_gen ord
  refine ⟨{ f with rightInverse_rightHom := fun x => ?_ }⟩
  change S.rightHom (f x) = x
  rcases Int.units_eq_one_or x with rfl | rfl
  · rw [map_one, map_one]
  · rw [fg, hu]

theorem ex11_integers :
    Nonempty (H1 ℤˣ ℤ ≃+ ZMod 2) ∧ (∀ h : H2 ℤˣ ℤ, h = 0) ∧
    Nonempty (SD ℤˣ ℤ ≃* DihedralGroup 0) ∧
    (∀ K : Subgroup (SD ℤˣ ℤ), (ext ℤˣ ℤ).inl.range.IsComplement' K ↔
      ∃ k : ℤ, ∀ g, g ∈ K ↔ g = 1 ∨ g = ⟨ofAdd k, -1⟩) ∧
    (∀ (k k' : ℤ) (K K' : Subgroup (SD ℤˣ ℤ)),
      (∀ g, g ∈ K ↔ g = 1 ∨ g = ⟨ofAdd k, -1⟩) →
      (∀ g, g ∈ K' ↔ g = 1 ∨ g = ⟨ofAdd k', -1⟩) →
      (K = K' ↔ k = k') ∧ ((∃ g, cj g K = K') ↔ (2 : ℤ) ∣ k' - k)) ∧
    (∀ k : ℤ, ∃ K : Subgroup (SD ℤˣ ℤ), (ext ℤˣ ℤ).inl.range.IsComplement' K ∧
      ∀ g, g ∈ K ↔ g = 1 ∨ g = ⟨ofAdd k, -1⟩) ∧
    (∀ (G : Type) [Group G] (S : GroupExtension (Multiplicative ℤ) G ℤˣ) [Acts S],
      Nonempty S.Splitting) := by
  have mem : ∀ (k : ℤ) (g : SD ℤˣ ℤ), g ∈ (graphs ℤˣ ℤ (signDer k)).val ↔
      g = 1 ∨ g = ⟨ofAdd k, -1⟩ := by
    intro k g
    have v1 : (⟨ofAdd ((signDer k).val 1), 1⟩ : SD ℤˣ ℤ) = 1 := by
      rw [derivation_one]; rfl
    have v2 : (⟨ofAdd ((signDer k).val (-1)), -1⟩ : SD ℤˣ ℤ) = ⟨ofAdd k, -1⟩ := by
      rw [signDer_at]
    rw [mem_graphs]
    constructor
    · rintro ⟨x, rfl⟩
      rcases Int.units_eq_one_or x with rfl | rfl
      · exact Or.inl v1
      · exact Or.inr v2
    · rintro (rfl | rfl)
      · exact ⟨1, v1⟩
      · exact ⟨-1, v2⟩
  have eqK : ∀ (k : ℤ) (K : Subgroup (SD ℤˣ ℤ)),
      (∀ g, g ∈ K ↔ g = 1 ∨ g = ⟨ofAdd k, -1⟩) → K = (graphs ℤˣ ℤ (signDer k)).val := by
    intro k K h
    ext g
    rw [h, mem]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun k => ⟨(graphs ℤˣ ℤ (signDer k)).val,
    (graphs ℤˣ ℤ (signDer k)).2, mem k⟩, fun G _ S _ => sign_splits S⟩
  · let f : Z1 ℤˣ ℤ →+ ZMod 2 :=
      { toFun := fun d => ((d.val (-1) : ℤ) : ZMod 2)
        map_zero' := Int.cast_zero
        map_add' := fun a b => Int.cast_add _ _ }
    have surj : Function.Surjective f := by
      intro x
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
      refine ⟨signDer n, ?_⟩
      change (((signDer n).val (-1) : ℤ) : ZMod 2) = n
      rw [signDer_at]
    have ker : B1 ℤˣ ℤ = f.ker := by
      ext d
      rw [sign_principal, AddMonoidHom.mem_ker]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f surj)⟩
  · intro h
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective h
    apply (QuotientAddGroup.eq_zero_iff c).2
    apply CyclicLiftPower.coboundary_of_norm sign_gen
    have z : (phi (-1 : ℤˣ) c).1 = 0 := by
      have h := (phi (-1 : ℤˣ) c).2
      change (-1 : ℤˣ) • (phi (-1 : ℤˣ) c).1 = (phi (-1 : ℤˣ) c).1 at h
      rw [sign_smul] at h
      omega
    have : phi (-1 : ℤˣ) c = 0 := Subtype.ext z
    rw [this]
    exact zero_mem _
  · let f : SD ℤˣ ℤ → DihedralGroup 0 := fun g =>
      if g.right = 1 then .r (toAdd g.left : ℤ) else .sr (-(toAdd g.left) : ℤ)
    have f1 : ∀ a : ℤ, f ⟨ofAdd a, 1⟩ = .r a := fun a => ite_eq_left rfl
    have f2 : ∀ a : ℤ, f ⟨ofAdd a, -1⟩ = .sr (-a : ℤ) := fun a =>
      ite_eq_right (show (-1 : ℤˣ) ≠ 1 by decide)
    have form : ∀ g : SD ℤˣ ℤ, ∃ a : ℤ, g = ⟨ofAdd a, 1⟩ ∨ g = ⟨ofAdd a, -1⟩ := by
      rintro ⟨a, u⟩
      refine ⟨toAdd a, ?_⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have m1 : ∀ (a b : ℤ) (u : ℤˣ), (⟨ofAdd a, 1⟩ * ⟨ofAdd b, u⟩ : SD ℤˣ ℤ) =
        ⟨ofAdd (a + b), u⟩ := by
      intro a b u
      refine SemidirectProduct.ext ?_ (one_mul u)
      change ofAdd (a + (1 : ℤˣ) • b) = ofAdd (a + b)
      rw [one_smul]
    have m2 : ∀ (a b : ℤ) (u : ℤˣ), (⟨ofAdd a, -1⟩ * ⟨ofAdd b, u⟩ : SD ℤˣ ℤ) =
        ⟨ofAdd (a - b), -u⟩ := by
      intro a b u
      refine SemidirectProduct.ext ?_ (neg_one_mul u)
      change ofAdd (a + (-1 : ℤˣ) • b) = ofAdd (a - b)
      rw [sign_smul, sub_eq_add_neg]
    have mul : ∀ x y, f (x * y) = f x * f y := by
      intro x y
      obtain ⟨a, rfl | rfl⟩ := form x <;> obtain ⟨b, rfl | rfl⟩ := form y
      · rw [m1, f1, f1, f1]
        exact (DihedralGroup.r_mul_r (n := 0) a b).symm
      · rw [m1, f2, f1, f2]
        exact (congrArg (DihedralGroup.sr (n := 0)) (show -(a + b) = -b - a by omega)).trans
          (DihedralGroup.r_mul_sr (n := 0) a (-b)).symm
      · rw [m2, f2, f2, f1]
        exact (congrArg (DihedralGroup.sr (n := 0)) (show -(a - b) = -a + b by omega)).trans
          (DihedralGroup.sr_mul_r (n := 0) (-a) b).symm
      · rw [m2, neg_neg, f1, f2, f2]
        exact (congrArg (DihedralGroup.r (n := 0)) (show a - b = -b - -a by omega)).trans
          (DihedralGroup.sr_mul_sr (n := 0) (-a) (-b)).symm
    have bij : Function.Bijective (MonoidHom.mk' f mul) := by
      constructor
      · intro x y e
        change f x = f y at e
        obtain ⟨a, rfl | rfl⟩ := form x <;> obtain ⟨b, rfl | rfl⟩ := form y <;>
          simp only [f1, f2] at e
        · injection e with e
          exact congrArg (fun z : ℤ => (⟨ofAdd z, 1⟩ : SD ℤˣ ℤ)) e
        · exact nomatch e
        · exact nomatch e
        · injection e with e
          have e' : -a = -b := e
          exact congrArg (fun z : ℤ => (⟨ofAdd z, -1⟩ : SD ℤˣ ℤ)) (neg_injective e')
      · rintro (i | i)
        · exact ⟨⟨ofAdd (i : ℤ), 1⟩, f1 _⟩
        · let j : ℤ := i
          refine ⟨⟨ofAdd (-j), -1⟩, ?_⟩
          exact (f2 (-j)).trans (congrArg (DihedralGroup.sr (n := 0)) (neg_neg j))
    exact ⟨MulEquiv.ofBijective _ bij⟩
  · intro K
    constructor
    · intro h
      obtain ⟨d, hd⟩ := (graphs ℤˣ ℤ).surjective ⟨K, h⟩
      refine ⟨d.val (-1), fun g => ?_⟩
      rw [signDer_value d] at hd
      rw [← mem, hd]
    · rintro ⟨k, h⟩
      rw [eqK k K h]
      exact (graphs ℤˣ ℤ (signDer k)).2
  · intro k k' K K' h h'
    rw [eqK k K h, eqK k' K' h']
    constructor
    · constructor
      · intro e
        have := (graphs ℤˣ ℤ).injective (Subtype.ext e)
        rw [← signDer_at k, this, signDer_at]
      · rintro rfl
        rfl
    · rw [conj_graphs, sign_principal]
      change (2 : ℤ) ∣ (signDer k').val (-1) - (signDer k).val (-1) ↔ _
      rw [signDer_at, signDer_at]

/-! ### Exercise 11: the finite example -/

abbrev S3 := Equiv.Perm (Fin 3)
abbrev V3 := Fin 3 → ZMod 3

/-- The vectors of coordinate sum zero. -/
def W : AddSubgroup V3 where
  carrier := {v | v 0 + v 1 + v 2 = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2) = 0
    have ha' : a 0 + a 1 + a 2 = 0 := ha
    have hb' : b 0 + b 1 + b 2 = 0 := hb
    linear_combination ha' + hb'
  neg_mem' {a} ha := by
    change -a 0 + -a 1 + -a 2 = 0
    have ha' : a 0 + a 1 + a 2 = 0 := ha
    linear_combination -ha'

instance : DecidablePred (· ∈ W) := fun v =>
  inferInstanceAs (Decidable (v 0 + v 1 + v 2 = 0))

/-- `(x • v)_{x i} = v_i`. -/
def perm (x : S3) (v : V3) : V3 := fun i => v (x.symm i)

lemma perm_mem : ∀ (x : S3) (v : V3), v ∈ W → perm x v ∈ W := by decide

instance : DistribMulAction S3 W where
  smul x v := ⟨perm x v.1, perm_mem x v.1 v.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- `d^w(x) = x • w - w`. -/
def dw : V3 →+ Z1 S3 W where
  toFun w := ⟨fun x => ⟨perm x w - w,
      (by decide : ∀ (x : S3) (w : V3), perm x w - w ∈ W) x w⟩, by
    intro x y
    apply Subtype.ext
    exact (by decide : ∀ (x y : S3) (w : V3),
      perm (x * y) w - w = (perm x w - w) + perm x (perm y w - w)) x y w⟩
  map_zero' := by
    apply Subtype.ext; funext x; apply Subtype.ext
    exact sub_zero _
  map_add' a b := by
    apply Subtype.ext; funext x; apply Subtype.ext
    change (perm x a + perm x b) - (a + b) = (perm x a - a) + (perm x b - b)
    abel

lemma dw_surjective : Function.Surjective dw := by
  intro d
  let ρ : S3 := finRotate 3
  let τ : S3 := Equiv.swap 0 1
  have dec : ∀ a b : W, b + τ • b = 0 → (b + τ • a) + (τ * ρ) • (b + τ • a) = 0 →
      ∃ w : V3, perm ρ w - w = a.1 ∧ perm τ w - w = b.1 := by decide
  have r1 : d.val τ + τ • d.val τ = 0 := by
    rw [← d.2, show τ * τ = 1 by decide, derivation_one]
  have r2 : (d.val τ + τ • d.val ρ) + (τ * ρ) • (d.val τ + τ • d.val ρ) = 0 := by
    rw [← d.2 τ ρ, ← d.2, show τ * ρ * (τ * ρ) = 1 by decide, derivation_one]
  obtain ⟨w, wa, wb⟩ := dec (d.val ρ) (d.val τ) r1 r2
  refine ⟨w, ?_⟩
  let T : Submonoid S3 :=
    { carrier := {x | (dw w).val x = d.val x}
      one_mem' := by
        change (dw w).val 1 = d.val 1
        rw [derivation_one, derivation_one]
      mul_mem' := by
        intro x y hx hy
        change (dw w).val (x * y) = d.val (x * y)
        rw [(dw w).2, d.2, hx, hy] }
  have tρ : ρ ∈ T := Subtype.ext wa
  have tτ : τ ∈ T := Subtype.ext wb
  apply Subtype.ext
  funext x
  obtain ⟨i, j, rfl⟩ : ∃ i j : Fin 3, x = τ ^ j.val * ρ ^ i.val :=
    (by decide : ∀ x : S3, ∃ i j : Fin 3, x = τ ^ j.val * ρ ^ i.val) x
  exact T.mul_mem (pow_mem tτ _) (pow_mem tρ _)

/-- Every extension of `W` by `S_3` with this action splits. -/
lemma splits {G : Type*} [Group G] (S : GroupExtension (Multiplicative W) G S3) [Acts S] :
    Nonempty S.Splitting := by
  let ρ : S3 := finRotate 3
  let τ : S3 := Equiv.swap 0 1
  have three : ∀ w : W, w + w + w = 0 := by decide
  have orbit : ∀ w : W, w + ρ⁻¹ • w + (ρ⁻¹ ^ 2) • w = 0 := by decide
  have fixed_both : ∀ z : W, ρ • z = z → τ • z = z := by decide
  have double : ∀ z : W, z + z = 0 → z = 0 := fun z h => by
    have := three z
    rwa [h, zero_add] at this
  have conj : ∀ (g : G) (a : W), g * inc S a * g⁻¹ = inc S (S.rightHom g • a) := Acts.conj
  have ρ3 : ρ ^ 3 = 1 := by decide
  have τρ : τ * ρ * τ⁻¹ = ρ⁻¹ := by decide
  have τρ' : τ * ρ⁻¹ * τ⁻¹ = ρ := by decide
  have τ2 : τ * τ = 1 := by decide
  have τi : τ⁻¹ = τ := by decide
  obtain ⟨g1, hg1⟩ := S.rightHom_surjective ρ
  obtain ⟨u0, hu0⟩ := S.rightHom_surjective τ
  -- a lift of `τ` of order two
  obtain ⟨u, hu, uu⟩ : ∃ u : G, S.rightHom u = τ ∧ u * u = 1 := by
    obtain ⟨b, hb⟩ := kernel S (e := u0 * u0) (by rw [map_mul, hu0, τ2])
    have fix : τ • b = b := by
      apply inj (S := S)
      rw [← hu0, ← conj, hb]
      group
    refine ⟨inc S b * u0, by rw [map_mul, below, one_mul, hu0], ?_⟩
    have e : inc S b * u0 * (inc S b * u0) = inc S b * (u0 * inc S b * u0⁻¹) * (u0 * u0) := by
      group
    rw [e, conj, hu0, fix, ← hb, ← inc_add, ← inc_add, three, inc_zero]
  have ui : u⁻¹ = u := inv_eq_of_mul_eq_one_right uu
  -- every lift of `ρ` has order three
  have cube : ∀ g : G, S.rightHom g = ρ → g ^ 3 = 1 := by
    intro g hg
    obtain ⟨z, hz⟩ := kernel S (e := g ^ 3) (by rw [map_pow, hg, ρ3])
    have fix : ρ • z = z := by
      apply inj (S := S)
      rw [← hg, ← conj, hz]
      group
    have h3 : (u * g * u⁻¹) ^ 3 = inc S z := by
      rw [conj_pow, ← hz, conj, hu, fixed_both z fix]
    obtain ⟨w, hw⟩ := kernel S (e := u * g * u⁻¹ * g) (by
      rw [map_mul, map_mul, map_mul, map_inv, hu, hg, τρ, inv_mul_cancel])
    have h4 : u * g * u⁻¹ = inc S w * g⁻¹ := by rw [hw, mul_inv_cancel_right]
    have hi : S.rightHom g⁻¹ = ρ⁻¹ := by rw [map_inv, hg]
    have h5 : (inc S w * g⁻¹) ^ 3 = (g ^ 3)⁻¹ := by
      rw [change_lift S hi, inv_pow]
      have : partialNorm ρ⁻¹ 3 w = 0 := by
        rw [partialNorm_apply, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one, pow_zero, one_smul, pow_one]
        exact orbit w
      rw [this, inc_zero, one_mul]
    rw [h4, h5, ← hz, ← inc_neg] at h3
    have := inj (S := S) h3
    have zz : z + z = 0 := by
      nth_rewrite 1 [← this]
      exact neg_add_cancel z
    rw [← hz, double z zz, inc_zero]
  -- a lift of `ρ` inverted by `u`
  obtain ⟨g, hg, inverted⟩ : ∃ g : G, S.rightHom g = ρ ∧ u * g * u⁻¹ = g⁻¹ := by
    obtain ⟨m, hm⟩ := kernel S (e := u * g1⁻¹ * u⁻¹ * g1⁻¹) (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hu, hg1, τρ', mul_inv_cancel])
    have phi1 : u * g1⁻¹ * u⁻¹ = inc S m * g1 := by rw [hm, inv_mul_cancel_right]
    have um : u * inc S (-m) * u⁻¹ = inc S (-(τ • m)) := by rw [conj, hu, smul_neg]
    have back : g1 = inc S (m - ρ • τ • m) * g1 := by
      have e : u * (inc S m * g1)⁻¹ * u⁻¹ = g1 := by
        rw [← phi1, ui]
        group
      have e' : u * (inc S m * g1)⁻¹ * u⁻¹ =
          (u * g1⁻¹ * u⁻¹) * (u * inc S (-m) * u⁻¹) := by
        rw [inc_neg]; group
      have e'' : g1 * inc S (-(τ • m)) = inc S (ρ • -(τ • m)) * g1 := by
        rw [← hg1, ← conj, inv_mul_cancel_right]
      conv_lhs => rw [← e, e', phi1, um, mul_assoc, e'', ← mul_assoc, ← inc_add, smul_neg,
        ← sub_eq_add_neg]
    have hm2 : m - ρ • τ • m = 0 := by
      apply inj (S := S)
      rw [inc_zero]
      exact mul_right_cancel (b := g1) (by rw [one_mul]; exact back.symm)
    have hm3 : ρ • τ • m = m := (sub_eq_zero.mp hm2).symm
    refine ⟨inc S (-m) * g1, by rw [map_mul, below, one_mul, hg1], ?_⟩
    have key : u * (inc S (-m) * g1)⁻¹ * u⁻¹ = inc S (-m) * g1 := by
      have e : u * (inc S (-m) * g1)⁻¹ * u⁻¹ =
          (u * g1⁻¹ * u⁻¹) * (u * inc S m * u⁻¹) := by
        rw [inc_neg]; group
      have e'' : g1 * inc S (τ • m) = inc S (ρ • τ • m) * g1 := by
        rw [← hg1, ← conj, inv_mul_cancel_right]
      rw [e, phi1, conj, hu, mul_assoc, e'', hm3, ← mul_assoc, ← inc_add]
      congr 2
      have := three m
      exact eq_neg_of_add_eq_zero_left this
    have := congrArg (fun y => y⁻¹) key
    simpa [mul_assoc] using this
  -- the complement, as a copy of the dihedral group of order six
  have g3 : g ^ 3 = 1 := cube g hg
  let P : ZMod 3 → G := fun i => g ^ (ZMod.val (n := 3) i)
  have Pmod : ∀ n : ℕ, g ^ (n % 3) = g ^ n := fun n => (pow_eq_pow_mod n g3).symm
  have Padd : ∀ i j : ZMod 3, P (i + j) = P i * P j := fun i j => by
    change g ^ (ZMod.val (n := 3) (i + j)) = _
    rw [ZMod.val_add, Pmod, pow_add]
  have P0 : P 0 = 1 := pow_zero g
  have Pneg : ∀ i : ZMod 3, P (-i) = (P i)⁻¹ := fun i =>
    eq_inv_of_mul_eq_one_left (by rw [← Padd, neg_add_cancel, P0])
  have uP : ∀ i : ZMod 3, u * P i * u⁻¹ = P (-i) := fun i => by
    rw [Pneg]
    change u * g ^ _ * u⁻¹ = (g ^ _)⁻¹
    rw [← conj_pow, inverted, inv_pow]
  have Pu : ∀ i : ZMod 3, P i * u = u * P (-i) := fun i => by
    have := uP (-i)
    rw [neg_neg] at this
    rw [← this, ui, mul_assoc (u * P (-i)), uu, mul_one]
  let f : DihedralGroup 3 → G := fun x => match x with
    | .r i => P i
    | .sr i => u * P i
  have mul : ∀ x y, f (x * y) = f x * f y := by
    rintro (i | i) (j | j)
    · exact Padd i j
    · change u * P (j - i) = P i * (u * P j)
      rw [← mul_assoc, Pu, mul_assoc, ← Padd, neg_add_eq_sub]
    · change u * P (i + j) = u * P i * P j
      rw [Padd, mul_assoc]
    · change P (j - i) = u * P i * (u * P j)
      have : u * P i * (u * P j) = (u * P i * u⁻¹) * P j := by
        rw [ui]; simp only [mul_assoc]
      rw [this, uP, ← Padd, neg_add_eq_sub]
  let F : DihedralGroup 3 →* G := MonoidHom.mk' f mul
  let q : DihedralGroup 3 → S3 := fun x => match x with
    | .r i => ρ ^ (ZMod.val (n := 3) i)
    | .sr i => τ * ρ ^ (ZMod.val (n := 3) i)
  have πF : ∀ x, S.rightHom (F x) = q x := by
    rintro (i | i)
    · change S.rightHom (g ^ _) = _
      rw [map_pow, hg]
    · change S.rightHom (u * g ^ _) = _
      rw [map_mul, map_pow, hu, hg]
  have qb : Function.Bijective q := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [DihedralGroup.card]; rfl⟩
    change Function.Injective (fun x : DihedralGroup 3 => q x)
    decide
  have bij : Function.Bijective (S.rightHom.comp F) := by
    have : ⇑(S.rightHom.comp F) = q := funext πF
    rw [this]; exact qb
  let e := MulEquiv.ofBijective _ bij
  exact ⟨{ F.comp e.symm.toMonoidHom with
    rightInverse_rightHom := fun x => e.apply_symm_apply x }⟩

theorem ex11_finite :
    Nat.card W = 9 ∧
    Nat.card (Z1 S3 W) = 9 ∧ Nat.card (B1 S3 W) = 3 ∧ Nat.card (H1 S3 W) = 3 ∧
    Nat.card {w : W // ∀ x : S3, x • w = w} = 3 ∧
    (∀ h : H2 S3 W, h = 0) ∧
    Function.Surjective dw ∧
    (∀ w w' : V3, dw w = dw w' ↔ ∀ x : S3, perm x (w - w') = w - w') ∧
    (∀ w w' : V3, (∀ x : S3, perm x (w - w') = w - w') ↔ ∃ c : ZMod 3, w - w' = fun _ => c) ∧
    (∀ (G : Type*) [Group G] (S : GroupExtension (Multiplicative W) G S3) [Acts S],
      Nonempty S.Splitting) ∧
    Nat.card {K : Subgroup (SD S3 W) // (ext S3 W).inl.range.IsComplement' K} = 9 ∧
    Nat.card (Complements.Classes (ext S3 W)) = 3 ∧
    (∀ K : Subgroup (SD S3 W), (ext S3 W).inl.range.IsComplement' K → ∃ w : V3, ∀ g, g ∈ K ↔
      ∃ x : S3, g.right = x ∧ ((toAdd g.left).1 : V3) = perm x w - w) ∧
    (∀ w w' : V3, (∃ g : SD S3 W, cj g (graphs S3 W (dw w)).val = (graphs S3 W (dw w')).val) ↔
      w 0 + w 1 + w 2 = w' 0 + w' 1 + w' 2) ∧
    (∀ u : Z1 S3 W, Nat.card (Complements.orbit (graphs S3 W u).val) = 3) := by
  have cV : Nat.card V3 = 27 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have cW : Nat.card W = 9 := by
    rw [Nat.card_eq_fintype_card]; decide
  have kerdw : ∀ w : V3, w ∈ dw.ker ↔ ∀ x : S3, perm x w = w := by
    intro w
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro h x
      have := congrArg (fun d : Z1 S3 W => (d.val x : V3)) h
      exact sub_eq_zero.mp this
    · intro h
      apply Subtype.ext; funext x; apply Subtype.ext
      exact sub_eq_zero.mpr (h x)
  have constant : ∀ w : V3, (∀ x : S3, perm x w = w) ↔ ∃ c : ZMod 3, w = fun _ => c := by
    decide
  have cker : Nat.card dw.ker = 3 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight kerdw), Nat.card_eq_fintype_card]
    decide
  have cZ : Nat.card (Z1 S3 W) = 9 := by
    have m := dw.ker.card_mul_index
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr dw_surjective,
      AddSubgroup.card_top, cker, cV] at m
    omega
  have fixcard : Nat.card {w : W // ∀ x : S3, x • w = w} = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have cB : Nat.card (B1 S3 W) = 3 := by
    have k : Nat.card (principal S3 W).ker = 3 := by
      have : ∀ w : W, w ∈ (principal S3 W).ker ↔ ∀ x : S3, x • w = w := by
        intro w
        rw [AddMonoidHom.mem_ker]
        constructor
        · intro h x
          have := congrArg (fun d : Z1 S3 W => d.val x) h
          exact (sub_eq_zero.mp this).symm
        · intro h
          apply Subtype.ext; funext x
          exact sub_eq_zero.mpr (h x).symm
      rw [Nat.card_congr (Equiv.subtypeEquivRight this), fixcard]
    have m := (principal S3 W).ker.card_mul_index
    rw [AddSubgroup.index_ker, k, cW] at m
    change Nat.card (principal S3 W).range = 3
    omega
  have cH : Nat.card (H1 S3 W) = 3 := by
    have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (B1 S3 W)
    rw [cB, cZ] at e
    have e' : 9 = Nat.card (H1 S3 W) * 3 := e
    omega
  obtain ⟨c1, c2, c3⟩ := counts S3 W
  refine ⟨cW, cZ, cB, cH, fixcard, ?_, dw_surjective, ?_, fun w w' => constant _, ?_,
    c1.trans cZ, c2.trans cH, ?_, ?_, fun u => (c3 u).trans cB⟩
  · intro h
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective h
    apply (QuotientAddGroup.eq_zero_iff c).2
    obtain ⟨s⟩ := splits (Twist.ext' c)
    have := CyclicQuotient.class_of_splitting _ s
    rw [CyclicQuotient.class_twist] at this
    exact (QuotientAddGroup.eq_zero_iff c).1 this
  · intro w w'
    rw [← kerdw, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  · intro G _ S _
    exact splits S
  · intro K hK
    obtain ⟨d, hd⟩ := (graphs S3 W).surjective ⟨K, hK⟩
    obtain ⟨w, rfl⟩ := dw_surjective d
    refine ⟨w, fun g => ?_⟩
    have : K = (graphs S3 W (dw w)).val := (congrArg Subtype.val hd).symm
    rw [this, mem_graphs]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl, rfl⟩
    · rintro ⟨x, h1, h2⟩
      refine ⟨x, SemidirectProduct.ext ?_ h1.symm⟩
      exact toAdd.injective (Subtype.ext h2.symm)
  · intro w w'
    rw [conj_graphs]
    have sums : ∀ v : V3, v ∈ W ↔ v 0 + v 1 + v 2 = 0 := fun _ => Iff.rfl
    constructor
    · rintro ⟨b, hb⟩
      have : dw (w' - w + b.1) = 0 := by
        rw [map_add, map_sub, ← hb]
        apply Subtype.ext; funext x; apply Subtype.ext
        change (b.1 - perm x b.1) + (perm x b.1 - b.1) = 0
        abel
      have c := (constant _).mp ((kerdw _).mp this)
      have m : w' - w + b.1 ∈ W := by
        obtain ⟨c, hc⟩ := c
        rw [hc]
        exact (by decide : ∀ c : ZMod 3, (fun _ : Fin 3 => c) ∈ W) c
      have m' : w' - w ∈ W := by
        have := W.sub_mem m b.2
        rwa [add_sub_cancel_right] at this
      rw [sums] at m'
      simp only [Pi.sub_apply] at m'
      linear_combination -m'
    · intro h
      have m : w - w' ∈ W := by
        rw [sums]
        simp only [Pi.sub_apply]
        linear_combination h
      refine ⟨⟨w - w', m⟩, ?_⟩
      apply Subtype.ext; funext x; apply Subtype.ext
      change (w - w') - perm x (w - w') = (perm x w' - w') - (perm x w - w)
      have : perm x (w - w') = perm x w - perm x w' := rfl
      rw [this]
      abel

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.11.solution`: the two examples. -/
theorem ex11 :
    (Nonempty (H1 ℤˣ ℤ ≃+ ZMod 2) ∧ (∀ h : H2 ℤˣ ℤ, h = 0) ∧
      Nonempty (SD ℤˣ ℤ ≃* DihedralGroup 0) ∧
      (∀ K : Subgroup (SD ℤˣ ℤ), (ext ℤˣ ℤ).inl.range.IsComplement' K ↔
        ∃ k : ℤ, ∀ g, g ∈ K ↔ g = 1 ∨ g = ⟨ofAdd k, -1⟩) ∧
      (∀ (k k' : ℤ) (K K' : Subgroup (SD ℤˣ ℤ)),
        (∀ g, g ∈ K ↔ g = 1 ∨ g = ⟨ofAdd k, -1⟩) →
        (∀ g, g ∈ K' ↔ g = 1 ∨ g = ⟨ofAdd k', -1⟩) →
        (K = K' ↔ k = k') ∧ ((∃ g, cj g K = K') ↔ (2 : ℤ) ∣ k' - k)) ∧
      (∀ k : ℤ, ∃ K : Subgroup (SD ℤˣ ℤ), (ext ℤˣ ℤ).inl.range.IsComplement' K ∧
        ∀ g, g ∈ K ↔ g = 1 ∨ g = ⟨ofAdd k, -1⟩) ∧
      (∀ (G : Type) [Group G] (S : GroupExtension (Multiplicative ℤ) G ℤˣ) [Acts S],
        Nonempty S.Splitting)) ∧
    (Nat.card W = 9 ∧
      Nat.card (Z1 S3 W) = 9 ∧ Nat.card (B1 S3 W) = 3 ∧ Nat.card (H1 S3 W) = 3 ∧
      Nat.card {w : W // ∀ x : S3, x • w = w} = 3 ∧
      (∀ h : H2 S3 W, h = 0) ∧
      Function.Surjective dw ∧
      (∀ w w' : V3, dw w = dw w' ↔ ∀ x : S3, perm x (w - w') = w - w') ∧
      (∀ w w' : V3, (∀ x : S3, perm x (w - w') = w - w') ↔
        ∃ c : ZMod 3, w - w' = fun _ => c) ∧
      (∀ (G : Type) [Group G] (S : GroupExtension (Multiplicative W) G S3) [Acts S],
        Nonempty S.Splitting) ∧
      Nat.card {K : Subgroup (SD S3 W) // (ext S3 W).inl.range.IsComplement' K} = 9 ∧
      Nat.card (Complements.Classes (ext S3 W)) = 3 ∧
      (∀ K : Subgroup (SD S3 W), (ext S3 W).inl.range.IsComplement' K → ∃ w : V3, ∀ g,
        g ∈ K ↔ ∃ x : S3, g.right = x ∧ ((toAdd g.left).1 : V3) = perm x w - w) ∧
      (∀ w w' : V3, (∃ g : SD S3 W, cj g (graphs S3 W (dw w)).val = (graphs S3 W (dw w')).val) ↔
        w 0 + w 1 + w 2 = w' 0 + w' 1 + w' 2) ∧
      (∀ u : Z1 S3 W, Nat.card (Complements.orbit (graphs S3 W u).val) = 3)) :=
  ⟨ex11_integers, ex11_finite⟩

/-! ### Exercise 13 -/

section Thirteen
open Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1
open Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2
open Arche.Drills.Items.TwentyAndTwentyEight (count)

/-- `F_20`, as the semidirect product of `F_5` by its units: the maps `z ↦ λ z + β`. -/
abbrev F20 := SD (ZMod 5)ˣ (ZMod 5)

/-- The action of `F20` on `F_5` by affine maps. -/
def affine : F20 →* Equiv.Perm (ZMod 5) where
  toFun g := (MulAction.toPerm g.right).trans (Equiv.addRight (toAdd g.left))
  map_one' := by
    apply Equiv.ext
    intro z
    change (1 : (ZMod 5)ˣ) • z + 0 = z
    rw [one_smul, add_zero]
  map_mul' g h := by
    apply Equiv.ext
    intro z
    change (g.right * h.right) • z + (toAdd g.left + g.right • toAdd h.left) =
      g.right • (h.right • z + toAdd h.left) + toAdd g.left
    rw [mul_smul, smul_add]
    abel

lemma affine_apply (g : F20) (z : ZMod 5) :
    affine g z = (g.right : ZMod 5) * z + toAdd g.left := rfl

lemma affine_injective : Function.Injective affine := by
  intro g h e
  have e0 : affine g 0 = affine h 0 := by rw [e]
  have e1 : affine g 1 = affine h 1 := by rw [e]
  rw [affine_apply, affine_apply, mul_zero, mul_zero, zero_add, zero_add] at e0
  rw [affine_apply, affine_apply, mul_one, mul_one, e0] at e1
  apply SemidirectProduct.ext
  · exact toAdd.injective e0
  · exact Units.ext (add_right_cancel e1)

lemma card_F20 : Nat.card F20 = 20 := by
  rw [SemidirectProduct.card]
  change Nat.card (ZMod 5) * Nat.card (ZMod 5)ˣ = 20
  rw [Nat.card_zmod, Nat.card_eq_fintype_card]
  rfl

lemma involutions_F20 : Nat.card {g : F20 // orderOf g = 2} = 5 := by
  have key : ∀ g : F20, orderOf g = 2 ↔ g.right = -1 := by
    rintro ⟨b, u⟩
    obtain ⟨b, rfl⟩ := ofAdd.surjective b
    have o : orderOf (⟨ofAdd b, u⟩ : F20) = 2 ↔
        (⟨ofAdd b, u⟩ : F20) * ⟨ofAdd b, u⟩ = 1 ∧ (⟨ofAdd b, u⟩ : F20) ≠ 1 := by
      rw [orderOf_eq_prime_iff, sq]
    have mm : (⟨ofAdd b, u⟩ : F20) * ⟨ofAdd b, u⟩ = 1 ↔
        b + (u : ZMod 5) * b = 0 ∧ u * u = 1 := by
      constructor
      · intro h
        exact ⟨congrArg (fun g : F20 => toAdd g.left) h,
          congrArg (fun g : F20 => g.right) h⟩
      · rintro ⟨h1, h2⟩
        exact SemidirectProduct.ext (toAdd.injective h1) h2
    have ne : (⟨ofAdd b, u⟩ : F20) ≠ 1 ↔ ¬ (b = 0 ∧ u = 1) := by
      apply not_congr
      constructor
      · intro h
        exact ⟨congrArg (fun g : F20 => toAdd g.left) h, congrArg (fun g : F20 => g.right) h⟩
      · rintro ⟨rfl, rfl⟩; rfl
    rw [o, mm, ne]
    change (b + (u : ZMod 5) * b = 0 ∧ u * u = 1) ∧ ¬(b = 0 ∧ u = 1) ↔ u = -1
    clear o mm ne
    revert b u
    decide
  let e : {g : F20 // orderOf g = 2} ≃ ZMod 5 :=
    { toFun := fun g => toAdd g.1.left
      invFun := fun b => ⟨⟨ofAdd b, -1⟩, (key _).mpr rfl⟩
      left_inv := fun g => Subtype.ext (SemidirectProduct.ext rfl ((key _).mp g.2).symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

/-- `x.grp.extensions.derivations-and-schur-zassenhaus.13.solution`. -/
theorem ex13 :
    (∀ (G : Type*) [Group G], Nat.card G = 20 →
      ∃ (N K : Subgroup G) (φ : K →* MulAut N), Nat.card N = 5 ∧ IsCyclic N ∧ Nat.card K = 4 ∧
        Nonempty (G ≃* N ⋊[φ] K)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 20 →
      Nonempty (G ≃* Multiplicative (ZMod 20)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 10) × Multiplicative (ZMod 2)) ∨
      Nonempty (G ≃* DihedralGroup 10) ∨ Nonempty (G ≃* QuaternionGroup 5) ∨
      Nonempty (G ≃* F20)) ∧
    (Nat.card (Multiplicative (ZMod 20)) = 20 ∧
      Nat.card (Multiplicative (ZMod 10) × Multiplicative (ZMod 2)) = 20 ∧
      Nat.card (DihedralGroup 10) = 20 ∧ Nat.card (QuaternionGroup 5) = 20 ∧
      Nat.card F20 = 20) ∧
    (IsCyclic (Multiplicative (ZMod 20)) ∧
      (∀ x y : Multiplicative (ZMod 10) × Multiplicative (ZMod 2), x * y = y * x) ∧
      ¬ IsCyclic (Multiplicative (ZMod 10) × Multiplicative (ZMod 2)) ∧
      (¬ ∀ x y : DihedralGroup 10, x * y = y * x) ∧
      (¬ ∀ x y : QuaternionGroup 5, x * y = y * x) ∧ (¬ ∀ x y : F20, x * y = y * x) ∧
      Nat.card {g : QuaternionGroup 5 // orderOf g = 2} = 1 ∧
      Nat.card {g : F20 // orderOf g = 2} = 5 ∧
      Nat.card {g : DihedralGroup 10 // orderOf g = 2} = 11) ∧
    (Function.Injective affine ∧ ∀ σ : Equiv.Perm (ZMod 5), σ ∈ affine.range ↔
      ∃ (l : (ZMod 5)ˣ) (b : ZMod 5), ∀ z, σ z = (l : ZMod 5) * z + b) ∧
    Nonempty (DihedralGroup 5 × Multiplicative (ZMod 2) ≃* DihedralGroup 10) := by
  have nf : ¬ ∀ x y : F20, x * y = y * x := by
    intro h
    have e := congrArg (fun g : F20 => toAdd g.left)
      (h ⟨ofAdd (0 : ZMod 5), -1⟩ ⟨ofAdd (1 : ZMod 5), 1⟩)
    change (0 : ZMod 5) + (-1) * 1 = 1 + 1 * 0 at e
    have d : ¬ ((0 : ZMod 5) + (-1) * 1 = 1 + 1 * 0) := by decide
    exact d e
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have odd : Odd 5 := by decide
  have rc := BasicRows.cyclic (p := 5) odd
  have rp := BasicRows.pair (p := 5) odd
  have rd := BasicRows.dihedral (p := 5) odd
  have rq := BasicRows.dicyclic (p := 5) odd
  have nd : ¬ ∀ x y : DihedralGroup 10, x * y = y * x := fun h =>
    absurd (rd.abelian.mp h) (by decide)
  have nq : ¬ ∀ x y : QuaternionGroup 5, x * y = y * x := fun h =>
    absurd (rq.abelian.mp h) (by decide)
  have cp : Nat.card (Multiplicative (ZMod 10) × Multiplicative (ZMod 2)) = 20 := rp.size
  have nc : ¬ IsCyclic (Multiplicative (ZMod 10) × Multiplicative (ZMod 2)) := by
    intro h
    have c20 : Nat.card (Multiplicative (ZMod 20)) = 20 := rc.size
    let e : Multiplicative (ZMod 10) × Multiplicative (ZMod 2) ≃* Multiplicative (ZMod 20) :=
      mulEquivOfCyclicCardEq (cp.trans c20.symm)
    have h1 : count (Multiplicative (ZMod 20)) 2 = 1 := rc.invol
    have h3 : count (Multiplicative (ZMod 10) × Multiplicative (ZMod 2)) 2 = 3 := rp.invol
    have : count (Multiplicative (ZMod 10) × Multiplicative (ZMod 2)) 2 =
        count (Multiplicative (ZMod 20)) 2 :=
      Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
        change orderOf g = 2 ↔ orderOf (e g) = 2
        rw [e.orderOf_eq])
    omega
  -- the faithful model is `F_20`
  have faithful : ∀ h : 5 % 4 = 1,
      Nonempty (Shared.Model (Shared.Label.faithful (p := 5) h) ≃* F20) := by
    intro h
    obtain ⟨⟨-, -, ⟨l, ⟨e⟩, -⟩, -⟩, -⟩ :=
      Semidirect.certificate (p := 5) (G := F20) le_rfl card_F20
    have no : ∀ (M : Type) [Group M] (z i j : ℕ) (c : Bool), Distinct.Row 5 M c z i j →
        (F20 ≃* M) → i = 5 := by
      intro M _ z i j c r f
      have : count F20 2 = count M 2 :=
        Nat.card_congr (f.toEquiv.subtypeEquiv fun g => by
          change orderOf g = 2 ↔ orderOf (f g) = 2
          rw [f.orderOf_eq])
      rw [r.invol] at this
      exact this.symm.trans involutions_F20
    cases l with
    | cyclic => exact absurd (no _ _ _ _ _ rc e) (by decide)
    | product => exact absurd (no _ _ _ _ _ rp e) (by decide)
    | dihedral => exact absurd (no _ _ _ _ _ rd e) (by decide)
    | dic => exact absurd (no _ _ _ _ _ rq e) (by decide)
    | faithful h' => exact ⟨e.symm⟩
  refine ⟨?_, ?_, ⟨rc.size, cp, rd.size, rq.size, card_F20⟩,
    ⟨inferInstance, mul_comm, nc, nd, nq, nf, rq.invol, involutions_F20, rd.invol⟩,
    ⟨affine_injective, ?_⟩, ?_⟩
  · intro G _ hG
    obtain ⟨-, N, K, φ, cN, cK, -, iso⟩ :=
      Semidirect.certificate (p := 5) (G := G) le_rfl hG
    exact ⟨N, K, φ, cN, isCyclic_of_prime_card cN, cK, iso⟩
  · intro G _ hG
    obtain ⟨⟨-, -, ⟨l, ⟨e⟩, -⟩, -⟩, -⟩ :=
      Semidirect.certificate (p := 5) (G := G) le_rfl hG
    cases l with
    | cyclic => exact Or.inl ⟨e⟩
    | product => exact Or.inr (Or.inl ⟨e⟩)
    | dihedral => exact Or.inr (Or.inr (Or.inl ⟨e⟩))
    | dic => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩)))
    | faithful h =>
      obtain ⟨f⟩ := faithful h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans f⟩)))
  · intro σ
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.right, toAdd g.left, fun z => affine_apply g z⟩
    · rintro ⟨l, b, h⟩
      refine ⟨⟨ofAdd b, l⟩, Equiv.ext fun z => ?_⟩
      rw [h]; rfl
  · let f : DihedralGroup 5 × Multiplicative (ZMod 2) → DihedralGroup 10 := fun x =>
      (match x.1 with
        | .r i => DihedralGroup.r (2 * (ZMod.val (n := 5) i : ZMod 10))
        | .sr i => DihedralGroup.sr (2 * (ZMod.val (n := 5) i : ZMod 10))) *
      DihedralGroup.r (5 * (ZMod.val (n := 2) (toAdd x.2) : ZMod 10))
    have mul : ∀ x y, f (x * y) = f x * f y := by
      set_option maxRecDepth 20000 in decide
    have bij : Function.Bijective (MonoidHom.mk' f mul) := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by rw [Fintype.card_prod, DihedralGroup.card, DihedralGroup.card]; rfl⟩
      change Function.Injective f
      set_option maxRecDepth 20000 in decide
    exact ⟨MulEquiv.ofBijective _ bij⟩

end Thirteen

end Arche.Lessons.Sol.L5.B9
