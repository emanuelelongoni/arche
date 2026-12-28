import Mathlib

/-!
# Worked solutions: classes and subgroups, colourings (batch B07)
-/

namespace Arche.Lessons.Sol.L3.B07

open scoped Pointwise

/-- x.grp.actions.classes-and-subgroups.07.solution: the proof, in the order C, A, B, E, D, F. -/
theorem order_lines {G : Type*} [Group G] (H : Subgroup G) [H.Normal] {p : ℕ} (hp : p.Prime)
    (hH : H.index = p) (x : G) (c : G) (hc : c ∉ H) (hcx : Commute c x) :
    (∃ K : Subgroup G, (K : Set G) = (H : Set G) * (Subgroup.centralizer {x} : Set G) ∧ H ≤ K ∧
      H.index = K.index * H.relIndex K ∧ (K = H ∨ K = ⊤) ∧ K ≠ H ∧ K = ⊤) ∧
    (∀ g : G, ∃ h ∈ H, ∃ d ∈ Subgroup.centralizer {x}, g = h * d ∧ g * x * g⁻¹ = h * x * h⁻¹) ∧
    conjugatesOf x = {y | ∃ h ∈ H, h * x * h⁻¹ = y} ∧
    (∀ h : G, Commute (c * h) x ↔ Commute h x) := by
  have hcoset : ∀ h : G, Commute (c * h) x ↔ Commute h x := fun h =>
    ⟨fun e => by simpa using hcx.inv_left.mul_left e, fun e => hcx.mul_left e⟩
  set C := Subgroup.centralizer ({x} : Set G) with hC
  set K := H ⊔ C with hK
  have hKset : (K : Set G) = (H : Set G) * (C : Set G) := Subgroup.normal_mul H C
  have hHK : H ≤ K := le_sup_left
  have hmul : H.index = K.index * H.relIndex K := by
    rw [mul_comm]; exact (Subgroup.relIndex_mul_index hHK).symm
  have hcC : c ∈ C := by
    rw [hC, Subgroup.mem_centralizer_singleton_iff]; exact hcx.eq
  have hne : K ≠ H := fun h => hc (h ▸ (le_sup_right : C ≤ K) hcC)
  have hcases : K = H ∨ K = ⊤ := by
    have hdvd : K.index ∣ p := hH ▸ Subgroup.index_dvd_of_le hHK
    rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
    · exact Or.inr (Subgroup.index_eq_one.1 h1)
    · left
      rw [hH, h1] at hmul
      have : H.relIndex K = 1 := by
        have := hp.pos
        exact Nat.eq_of_mul_eq_mul_left this (by rw [mul_one]; exact hmul.symm)
      exact le_antisymm (Subgroup.relIndex_eq_one.1 this) hHK
  have htop : K = ⊤ := hcases.resolve_left hne
  have hdec : ∀ g : G, ∃ h ∈ H, ∃ d ∈ C, g = h * d ∧ g * x * g⁻¹ = h * x * h⁻¹ := by
    intro g
    have hg : g ∈ (K : Set G) := by rw [htop]; trivial
    rw [hKset] at hg
    obtain ⟨h, hh, d, hd, rfl⟩ := Set.mem_mul.1 hg
    refine ⟨h, hh, d, hd, rfl, ?_⟩
    have hdx : d * x = x * d := Subgroup.mem_centralizer_singleton_iff.1 hd
    have : d * x * d⁻¹ = x := by rw [hdx, mul_inv_cancel_right]
    calc h * d * x * (h * d)⁻¹ = h * (d * x * d⁻¹) * h⁻¹ := by group
      _ = h * x * h⁻¹ := by rw [this]
  refine ⟨⟨K, hKset, hHK, hmul, hcases, hne, htop⟩, hdec, ?_, hcoset⟩
  ext y
  show IsConj x y ↔ ∃ h ∈ H, h * x * h⁻¹ = y
  rw [isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨h, hh, _, _, _, e⟩ := hdec g
    exact ⟨h, hh, e.symm⟩
  · rintro ⟨h, _, e⟩
    exact ⟨h, e⟩

/-- x.grp.actions.classes-and-subgroups.07.solution: lines G and H are false. -/
theorem order_lines_wrong :
    let H := alternatingGroup (Fin 4)
    let x : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let t : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    H.Normal ∧ H.index = 2 ∧ x ∈ H ∧ c ∉ H ∧ Commute c x ∧ t ∈ H ∧
      c * t = Equiv.swap 1 2 ∧ ¬ Commute (c * t) x ∧
      Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 4)))) = 8 := by
  intro H x c t
  refine ⟨inferInstance, alternatingGroup.index_eq_two, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · unfold Commute SemiconjBy; decide
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · decide
  · unfold Commute SemiconjBy; decide
  · have e : Nat.card (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 4)))) =
        Nat.card {g : Equiv.Perm (Fin 4) // g * x = x * g} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun g => Subgroup.mem_centralizer_singleton_iff)
    rw [e, Nat.card_eq_fintype_card]
    decide

/-- The class of `x` under conjugation by the elements of `N`. -/
def classIn {G : Type*} [Group G] (N : Subgroup G) (x : G) : Set G :=
  {z | ∃ n ∈ N, n * x * n⁻¹ = z}

lemma image_classIn {G : Type*} [Group G] (N : Subgroup G) (x g : G) :
    (fun z => g * z * g⁻¹) '' classIn N x =
      classIn (N.map (MulAut.conj g).toMonoidHom) (g * x * g⁻¹) := by
  ext w
  constructor
  · rintro ⟨z, ⟨n, hn, rfl⟩, rfl⟩
    refine ⟨g * n * g⁻¹, ⟨n, hn, by simp⟩, ?_⟩
    group
  · rintro ⟨m, ⟨n, hn, rfl⟩, rfl⟩
    refine ⟨n * x * n⁻¹, ⟨n, hn, rfl⟩, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
    group

/-- x.grp.actions.classes-and-subgroups.08.solution: the missing step (2) and step (3). -/
theorem missing_step {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (x g : G) :
    (fun z => g * z * g⁻¹) '' classIn N x = classIn N (g * x * g⁻¹) ∧
    Set.BijOn (fun z => g * z * g⁻¹) (classIn N x) (classIn N (g * x * g⁻¹)) ∧
    Cardinal.mk (classIn N x) = Cardinal.mk (classIn N (g * x * g⁻¹)) := by
  have hN : N.map (MulAut.conj g).toMonoidHom = N := by
    apply le_antisymm
    · rintro _ ⟨n, hn, rfl⟩
      exact (inferInstance : N.Normal).conj_mem n hn g
    · intro n hn
      refine ⟨g⁻¹ * n * g, ?_, ?_⟩
      · simpa using (inferInstance : N.Normal).conj_mem n hn g⁻¹
      · simp [mul_assoc]
  have himg := image_classIn N x g
  rw [hN] at himg
  have hinj : Function.Injective (fun z : G => g * z * g⁻¹) := fun a b h =>
    mul_left_cancel (mul_right_cancel h)
  refine ⟨himg, ?_, ?_⟩
  · rw [← himg]; exact hinj.injOn.bijOn_image
  · rw [← himg]; exact (Cardinal.mk_image_eq hinj).symm

/-- x.grp.actions.classes-and-subgroups.08.solution: without normality the image is the class of
`g x g⁻¹` in `g N g⁻¹`, which need not be a class of `N`. -/
theorem without_normality :
    (∀ (G : Type) [Group G] (N : Subgroup G) (x g : G),
      (fun z => g * z * g⁻¹) '' classIn N x =
        classIn (N.map (MulAut.conj g).toMonoidHom) (g * x * g⁻¹)) ∧
    ∃ (N : Subgroup (Equiv.Perm (Fin 3))) (x g : Equiv.Perm (Fin 3)), x ∈ N ∧
      ∀ z ∈ N, classIn (N.map (MulAut.conj g).toMonoidHom) (g * x * g⁻¹) ≠ classIn N z := by
  refine ⟨fun G _ N x g => image_classIn N x g, ?_⟩
  set x : Equiv.Perm (Fin 3) := Equiv.swap 0 1 with hx
  set g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2 with hg
  refine ⟨Subgroup.zpowers x, x, g, Subgroup.mem_zpowers x, ?_⟩
  intro z hz h
  have h1 : g * x * g⁻¹ ∈ classIn ((Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom)
      (g * x * g⁻¹) := ⟨1, one_mem _, by simp⟩
  rw [h] at h1
  obtain ⟨n, hn, e⟩ := h1
  have h2 : g * x * g⁻¹ ∈ Subgroup.zpowers x := e ▸ mul_mem (mul_mem hn hz) (inv_mem hn)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h2
  have h3 : Commute (g * x * g⁻¹) x := hk ▸ (Commute.refl x).zpow_left k
  have h4 : ¬ (g * x * g⁻¹) * x = x * (g * x * g⁻¹) := by rw [hx, hg]; decide
  exact h4 h3.eq

/-! ### Exercise 13 -/

/-- The group of order two. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The generator of `C2`. -/
abbrev τ : C2 := Multiplicative.ofAdd 1

lemma C2_cases (z : C2) : z = 1 ∨ z = τ := by revert z; decide

lemma tau_ne_one : τ ≠ 1 := by decide

lemma tau_mul_tau : τ * τ = 1 := by decide

/-- The homomorphism from `C2` sending the generator to an element of square one. -/
def fromC2 {M : Type*} [Monoid M] (a : M) (ha : a * a = 1) : C2 →* M where
  toFun z := if z = 1 then 1 else a
  map_one' := if_pos rfl
  map_mul' y z := by
    rcases C2_cases y with rfl | rfl <;> rcases C2_cases z with rfl | rfl <;>
      simp [tau_ne_one, tau_mul_tau, ha]

lemma fromC2_tau {M : Type*} [Monoid M] (a : M) (ha : a * a = 1) : fromC2 a ha τ = a :=
  by simp [fromC2, tau_ne_one]

/-- The action of `C2` on an abelian group by inversion. -/
def invAct (A : Type*) [CommGroup A] : C2 →* MulAut A :=
  fromC2 (MulEquiv.inv A) (by ext x; simp [MulAut.mul_apply])

lemma invAct_tau {A : Type*} [CommGroup A] (x : A) : invAct A τ x = x⁻¹ := by
  rw [invAct, fromC2_tau]; rfl

/-- x.grp.actions.classes-and-subgroups.13.solution, part (a). -/
theorem part_a {G : Type*} [Group G] (H : Subgroup G) (h2 : H.index = 2)
    (hC : ∀ h ∈ H, h ≠ 1 → Subgroup.centralizer {h} ≤ H) (a : G) (ha : a ∉ H) :
    orderOf a = 2 ∧ ∀ h ∈ H, a * h * a⁻¹ = h⁻¹ := by
  have sq : ∀ b : G, b ∉ H → b * b = 1 := by
    intro b hb
    by_contra hne
    have hmem : b * b ∈ H := by
      rw [Subgroup.mul_mem_iff_of_index_two h2]
    exact hb (hC _ hmem hne (Subgroup.mem_centralizer_singleton_iff.2 (mul_assoc b b b).symm))
  have haa := sq a ha
  refine ⟨?_, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [pow_two]; exact haa) (fun h => ha (h ▸ one_mem H))
  · intro h hh
    have hah : a * h ∉ H := fun hm => ha ((Subgroup.mul_mem_cancel_right H hh).1 hm)
    have h1 := sq _ hah
    have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_left haa
    apply eq_inv_of_mul_eq_one_left
    rw [hinv]
    simpa [mul_assoc] using h1

/-- x.grp.actions.classes-and-subgroups.13.solution, part (b). -/
theorem part_b {G : Type*} [Group G] [Finite G] (H : Subgroup G) (h2 : H.index = 2)
    (hC : ∀ h ∈ H, h ≠ 1 → Subgroup.centralizer {h} ≤ H) :
    (∀ h ∈ H, ∀ k ∈ H, h * k = k * h) ∧ Odd (Nat.card H) := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ H := by
    by_contra h
    push Not at h
    have : H = ⊤ := (Subgroup.eq_top_iff' H).2 h
    rw [this, Subgroup.index_top] at h2
    omega
  have hinv := (part_a H h2 hC a ha).2
  refine ⟨?_, ?_⟩
  · intro h hh k hk
    have e1 := hinv (h * k) (mul_mem hh hk)
    have e2 : a * (h * k) * a⁻¹ = (a * h * a⁻¹) * (a * k * a⁻¹) := by group
    rw [e2, hinv h hh, hinv k hk] at e1
    have := congrArg (·⁻¹) e1
    simpa using this.symm
  · rw [← Nat.not_even_iff_odd]
    intro he
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 he.two_dvd
    have hh1 : (h : G) ≠ 1 := by
      intro e
      have : h = 1 := Subtype.ext e
      rw [this, orderOf_one] at hh
      omega
    have hsq : (h : G) * h = 1 := by
      have : h ^ 2 = 1 := hh ▸ pow_orderOf_eq_one h
      rw [pow_two] at this
      exact congrArg Subtype.val this
    have e := hinv h h.2
    rw [inv_eq_of_mul_eq_one_left hsq] at e
    have hcomm : a * (h : G) = h * a := by
      have := congrArg (· * a) e
      simpa [mul_assoc] using this
    exact ha (hC h h.2 hh1 (Subgroup.mem_centralizer_singleton_iff.2 hcomm))

/-- x.grp.actions.classes-and-subgroups.13.solution, part (c). -/
theorem part_c {A : Type*} [CommGroup A] [Finite A] (hodd : Odd (Nat.card A)) :
    (SemidirectProduct.inl : A →* A ⋊[invAct A] C2).range.index = 2 ∧
    {g : A ⋊[invAct A] C2 | g ∉ (SemidirectProduct.inl : A →* A ⋊[invAct A] C2).range} =
      conjugatesOf (SemidirectProduct.inr τ) ∧
    ∀ h ∈ (SemidirectProduct.inl : A →* A ⋊[invAct A] C2).range, h ≠ 1 →
      Subgroup.centralizer {h} = (SemidirectProduct.inl : A →* A ⋊[invAct A] C2).range := by
  have hker : (SemidirectProduct.inl : A →* A ⋊[invAct A] C2).range =
      (SemidirectProduct.rightHom : A ⋊[invAct A] C2 →* C2).ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  have hmem : ∀ g : A ⋊[invAct A] C2,
      g ∈ (SemidirectProduct.inl : A →* A ⋊[invAct A] C2).range ↔ g.right = 1 := fun g => by rw [hker]; rfl
  have hsqrt : ∀ b : A, ∃ c : A, c * c = b := by
    intro b
    obtain ⟨m, hm⟩ := hodd
    refine ⟨b ^ (m + 1), ?_⟩
    rw [← pow_add, show m + 1 + (m + 1) = Nat.card A + 1 by omega, pow_succ,
      pow_card_eq_one', one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hker, Subgroup.index_ker,
      MonoidHom.range_eq_top.2 SemidirectProduct.rightHom_surjective, Subgroup.card_top]
    simp
  · ext g
    show g ∉ (SemidirectProduct.inl : A →* A ⋊[invAct A] C2).range ↔
      IsConj (SemidirectProduct.inr τ) g
    rw [hmem, isConj_iff]
    constructor
    · intro hg
      have hr : g.right = τ := (C2_cases _).resolve_left hg
      obtain ⟨c, hc⟩ := hsqrt g.left
      refine ⟨SemidirectProduct.inl c, ?_⟩
      apply SemidirectProduct.ext
      · simp [invAct_tau, hc]
      · simp [hr]
    · rintro ⟨c, rfl⟩
      simp [tau_ne_one]
  · intro h hh hne
    obtain ⟨u, rfl⟩ := hh
    have hu : u ≠ 1 := fun e => hne (by rw [e, map_one])
    ext g
    rw [Subgroup.mem_centralizer_singleton_iff, hmem]
    constructor
    · intro hg
      rcases C2_cases g.right with h1 | h1
      · exact h1
      · exfalso
        have := congrArg SemidirectProduct.left hg
        simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, h1, invAct_tau, map_one, MulAut.one_apply] at this
        rw [mul_comm u] at this
        have hinv : u⁻¹ = u := mul_left_cancel this
        have hsq : u * u = 1 := by
          calc u * u = u⁻¹ * u := by rw [hinv]
            _ = 1 := inv_mul_cancel u
        have d2 : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hsq)
        rcases (Nat.dvd_prime Nat.prime_two).1 d2 with d | d
        · exact hu (orderOf_eq_one_iff.1 d)
        · have := orderOf_dvd_natCard u
          rw [d] at this
          exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)
    · intro hg
      apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, hg, map_one, MulAut.one_apply, mul_comm]
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_comm]

/-- x.grp.actions.classes-and-subgroups.13.solution: the groups of (a) and (b) are exactly the
semidirect products of (c). -/
theorem two_directions {G : Type*} [Group G] [Finite G] (H : Subgroup G) (h2 : H.index = 2)
    (hC : ∀ h ∈ H, h ≠ 1 → Subgroup.centralizer {h} ≤ H) :
    ∃ ψ : C2 →* MulAut H, (∀ h : H, ψ τ h = h⁻¹) ∧ Nonempty (H ⋊[ψ] C2 ≃* G) := by
  obtain ⟨hcomm, _⟩ := part_b H h2 hC
  obtain ⟨a, ha⟩ : ∃ a, a ∉ H := by
    by_contra h
    push Not at h
    have : H = ⊤ := (Subgroup.eq_top_iff' H).2 h
    rw [this, Subgroup.index_top] at h2
    omega
  obtain ⟨hord, hinv⟩ := part_a H h2 hC a ha
  have haa : a * a = 1 := by rw [← pow_two, ← hord]; exact pow_orderOf_eq_one a
  letI : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun x y => Subtype.ext (hcomm x x.2 y y.2) }
  refine ⟨invAct H, fun h => invAct_tau h, ?_⟩
  have hcompat : ∀ z : C2, H.subtype.comp (invAct H z).toMonoidHom =
      (MulAut.conj (fromC2 a haa z)).toMonoidHom.comp H.subtype := by
    intro z
    ext h
    rcases C2_cases z with rfl | rfl
    · simp
    · simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
        invAct_tau, fromC2_tau, MulAut.conj_apply, Subgroup.coe_subtype, InvMemClass.coe_inv]
      exact (hinv h h.2).symm
  set f : H ⋊[invAct H] C2 →* G := SemidirectProduct.lift H.subtype (fromC2 a haa) hcompat with hf
  have hval : ∀ w, f w = (w.left : G) * fromC2 a haa w.right := fun w => rfl
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro w hw
    rw [hval] at hw
    rcases C2_cases w.right with h1 | h1
    · rw [h1, map_one, mul_one] at hw
      exact SemidirectProduct.ext (Subtype.ext hw) h1
    · rw [h1, fromC2_tau] at hw
      exfalso
      apply ha
      rw [eq_inv_of_mul_eq_one_right hw]
      exact inv_mem w.left.2
  · intro g
    by_cases hg : g ∈ H
    · refine ⟨SemidirectProduct.inl ⟨g, hg⟩, ?_⟩
      rw [hf, SemidirectProduct.lift_inl]; rfl
    · have hm : g * a ∈ H := by
        rw [Subgroup.mul_mem_iff_of_index_two h2]; exact iff_of_false hg ha
      refine ⟨SemidirectProduct.inl ⟨g * a, hm⟩ * SemidirectProduct.inr τ, ?_⟩
      rw [map_mul, hf, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr, fromC2_tau]
      show g * a * a = g
      rw [mul_assoc, haa, mul_one]

/-- x.grp.actions.classes-and-subgroups.13.solution: `D_n` is the case `A = C_n`. -/
theorem dihedral_case (n : ℕ) :
    Nonempty (DihedralGroup n ≃* Multiplicative (ZMod n) ⋊[invAct (Multiplicative (ZMod n))] C2) := by
  let f : DihedralGroup n → Multiplicative (ZMod n) ⋊[invAct (Multiplicative (ZMod n))] C2 :=
    fun d => match d with
      | .r i => ⟨Multiplicative.ofAdd i, 1⟩
      | .sr i => ⟨Multiplicative.ofAdd (-i), τ⟩
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' f ?_) ⟨?_, ?_⟩⟩
  · rintro (i | i) (j | j) <;> apply SemidirectProduct.ext <;>
      simp [f, invAct_tau, ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg, add_comm] <;> decide
  · rintro (i | i) (j | j) h <;>
      have h1 := congrArg SemidirectProduct.left h <;>
      have h2 := congrArg SemidirectProduct.right h <;>
      simp [f, tau_ne_one, tau_ne_one.symm] at h1 h2 ⊢ <;> exact h1
  · rintro ⟨u, z⟩
    rcases C2_cases z with rfl | rfl
    · exact ⟨.r u.toAdd, rfl⟩
    · refine ⟨.sr (-u.toAdd), ?_⟩
      show f (.sr (-u.toAdd)) = _
      simp [f]

/-! ### Exercise 14 -/

/-- `C_3 × C_3`. -/
abbrev A9 := Multiplicative (ZMod 3 × ZMod 3)

/-- The example of order 18. -/
abbrev G18 := A9 ⋊[invAct A9] C2

instance : DecidableEq G18 := fun a b =>
  decidable_of_iff (a.left = b.left ∧ a.right = b.right)
    ⟨fun h => SemidirectProduct.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance : Fintype G18 := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

lemma card_G18 : Nat.card G18 = 18 := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]; simp

/-- x.grp.actions.classes-and-subgroups.14.solution: the example of order 18. -/
theorem example18 :
    let H : Subgroup G18 := (SemidirectProduct.inl : A9 →* G18).range
    Nat.card G18 = 18 ∧ H.index = 2 ∧ Nat.card H = 9 ∧ ¬ IsCyclic H ∧ Odd (Nat.card H) ∧
      (∀ h ∈ H, ∀ k ∈ H, h * k = k * h) ∧
      {g : G18 | g ∉ H} = conjugatesOf (SemidirectProduct.inr τ) ∧
      Nat.card {g : G18 // g ∉ H} = 9 ∧
      (Finset.univ.image fun g : G18 => Finset.univ.image fun x : G18 => x * g * x⁻¹).val.map
        Finset.card = {1, 2, 2, 2, 2, 9} ∧
      (∀ v : A9, v ≠ 1 → (SemidirectProduct.inl v : G18) ≠ SemidirectProduct.inl v⁻¹ ∧
        conjugatesOf (SemidirectProduct.inl v : G18) =
          {SemidirectProduct.inl v, SemidirectProduct.inl v⁻¹}) := by
  intro H
  have hodd : Odd (Nat.card A9) := by
    rw [Nat.card_eq_fintype_card]; decide
  obtain ⟨h2, hcl, _⟩ := part_c hodd
  have e : A9 ≃* H := MonoidHom.ofInjective SemidirectProduct.inl_injective
  have hH : Nat.card H = 9 := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; rfl
  have hcyc : ¬ IsCyclic H := by
    intro h
    have : IsCyclic A9 := isCyclic_of_surjective e.symm e.symm.surjective
    have h9 := IsCyclic.exponent_eq_card (α := A9)
    have h3 : Monoid.exponent A9 ∣ 3 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
    have : Nat.card A9 = 9 := by rw [Nat.card_eq_fintype_card]; rfl
    rw [h9, this] at h3
    exact absurd (Nat.le_of_dvd (by norm_num) h3) (by norm_num)
  refine ⟨card_G18, h2, hH, hcyc, by rw [hH]; decide, ?_, hcl, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  · have := Subgroup.card_mul_index H
    rw [card_G18, hH] at this
    have hc := Nat.card_congr (Equiv.sumCompl (fun g : G18 => g ∈ H))
    rw [Nat.card_sum, card_G18] at hc
    have hH' : Nat.card {g : G18 // g ∈ H} = 9 := hH
    omega
  · decide +kernel
  · have key : ∀ v : A9, v ≠ 1 →
        (SemidirectProduct.inl v : G18) ≠ SemidirectProduct.inl v⁻¹ ∧
        ∀ y : G18, (∃ c : G18, c * SemidirectProduct.inl v * c⁻¹ = y) ↔
          y = SemidirectProduct.inl v ∨ y = SemidirectProduct.inl v⁻¹ := by
      decide +kernel
    intro v hv
    refine ⟨(key v hv).1, ?_⟩
    ext y
    show IsConj (SemidirectProduct.inl v : G18) y ↔ _
    rw [isConj_iff, (key v hv).2 y]
    rfl

/-- x.grp.actions.classes-and-subgroups.14.solution: no smaller group will do. -/
theorem no_smaller {G : Type*} [Group G] [Finite G] (H : Subgroup G) (h2 : H.index = 2)
    (hcl : ∃ a : G, {g : G | g ∉ H} = conjugatesOf a) (hcyc : ¬ IsCyclic H) :
    18 ≤ Nat.card G := by
  classical
  obtain ⟨a, hcl⟩ := hcl
  have ha : a ∉ H := by
    have : a ∈ conjugatesOf a := mem_conjugatesOf_self
    rw [← hcl] at this
    exact this
  have ha1 : a ≠ 1 := fun h => ha (h ▸ one_mem H)
  have hcard := Subgroup.card_mul_index H
  rw [h2] at hcard
  have hcompl : Nat.card (conjugatesOf a) = Nat.card H := by
    rw [← hcl]
    have hc := Nat.card_congr (Equiv.sumCompl (fun g : G => g ∈ H))
    rw [Nat.card_sum] at hc
    have e1 : Nat.card {g : G // g ∈ H} = Nat.card H := rfl
    have e2 : Nat.card ({g : G | g ∉ H} : Set G) = Nat.card {g : G // ¬ g ∈ H} := rfl
    omega
  have horb : MulAction.orbit (ConjAct G) a = conjugatesOf a := by
    ext y
    rw [ConjAct.mem_orbit_conjAct]
    exact ⟨IsConj.symm, IsConj.symm⟩
  have hstab : Nat.card (MulAction.stabilizer (ConjAct G) a) =
      Nat.card (Subgroup.centralizer ({a} : Set G)) := by
    refine Nat.card_congr (Equiv.subtypeEquiv ConjAct.ofConjAct.toEquiv fun c => ?_)
    rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def,
      Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
    rfl
  have hos : Nat.card (conjugatesOf a) * Nat.card (Subgroup.centralizer ({a} : Set G)) =
      Nat.card G := by
    rw [← hstab, ← horb, ← Nat.card_prod]
    exact Nat.card_congr ((MulAction.orbitProdStabilizerEquivGroup (ConjAct G) a).trans
      ConjAct.ofConjAct.toEquiv)
  have hC2 : Nat.card (Subgroup.centralizer ({a} : Set G)) = 2 := by
    rw [hcompl, ← hcard] at hos
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hos
  have hCa : ∀ c : G, c * a = a * c → c = 1 ∨ c = a := by
    intro c hc
    by_contra hne
    rw [not_or] at hne
    have h3 : ({1, a, c} : Set G) ⊆ (Subgroup.centralizer ({a} : Set G) : Set G) := by
      rintro x (rfl | rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_centralizer_singleton_iff.2 rfl
      · exact Subgroup.mem_centralizer_singleton_iff.2 hc
    have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
    have h5 : ({1, a, c} : Set G).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair (Ne.symm hne.2)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨Ne.symm ha1, Ne.symm hne.1⟩
    have h6 : ((Subgroup.centralizer ({a} : Set G) : Set G)).ncard = 2 := by
      rw [← Nat.card_coe_set_eq]; exact hC2
    omega
  have hC : ∀ h ∈ H, h ≠ 1 → Subgroup.centralizer {h} ≤ H := by
    intro h hh h1 c hc
    by_contra hcH
    have hcc : c ∈ conjugatesOf a := by rw [← hcl]; exact hcH
    obtain ⟨g, hg⟩ := isConj_iff.1 (show IsConj a c from hcc)
    have hch : c * h = h * c := Subgroup.mem_centralizer_singleton_iff.1 hc
    set k := g⁻¹ * h * g with hk
    have hka : k * a = a * k := by
      have : (g * a * g⁻¹) * h = h * (g * a * g⁻¹) := by rw [hg, hch]
      have := congrArg (fun t => g⁻¹ * t * g) this
      simpa [hk, mul_assoc] using this.symm
    have hHn : H.Normal := Subgroup.normal_of_index_eq_two h2
    have hkH : k ∈ H := by simpa [hk] using hHn.conj_mem h hh g⁻¹
    rcases hCa k hka with e | e
    · apply h1
      have := congrArg (fun t => g * t * g⁻¹) e
      simpa [hk, mul_assoc] using this
    · exact ha (e ▸ hkH)
  obtain ⟨_, hodd⟩ := part_b H h2 hC
  have h9 : 9 ≤ Nat.card H := by
    by_contra hlt
    apply hcyc
    have hpos : 0 < Nat.card H := Nat.card_pos
    obtain ⟨m, hm⟩ := hodd
    have : Nat.card H = 1 ∨ Nat.card H = 3 ∨ Nat.card H = 5 ∨ Nat.card H = 7 := by omega
    rcases this with e | e | e | e
    · have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 e).1
      infer_instance
    · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      exact isCyclic_of_prime_card e
    · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact isCyclic_of_prime_card e
    · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      exact isCyclic_of_prime_card e
  omega

/-! ### Exercise 15 -/

/-- x.grp.actions.classes-and-subgroups.15.solution: the two inequalities; the left one is strict. -/
theorem class_number_index_two {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (h2 : H.index = 2) :
    Nat.card (ConjClasses H) < 2 * Nat.card (ConjClasses G) ∧
      Nat.card (ConjClasses G) ≤ 2 * Nat.card (ConjClasses H) := by
  have hcard := Subgroup.card_mul_index H
  rw [h2] at hcard
  have hG := card_comm_eq_card_conjClasses_mul_card G
  have hH := card_comm_eq_card_conjClasses_mul_card H
  have hHpos : 0 < Nat.card H := Nat.card_pos
  obtain ⟨a, ha⟩ : ∃ a, a ∉ H := by
    by_contra h
    push Not at h
    have : H = ⊤ := (Subgroup.eq_top_iff' H).2 h
    rw [this, Subgroup.index_top] at h2
    omega
  constructor
  · let f : {p : H × H // Commute p.1 p.2} → {p : G × G // Commute p.1 p.2} :=
      fun p => ⟨(p.1.1, p.1.2), p.2.map H.subtype⟩
    have hf : Function.Injective f := by
      intro p q h
      have h' := Prod.ext_iff.1 (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2))
    have hns : (⟨(a, 1), Commute.one_right a⟩ : {p : G × G // Commute p.1 p.2}) ∉ Set.range f := by
      rintro ⟨p, h⟩
      have h' : (p.1.1 : G) = a := (Prod.ext_iff.1 (congrArg Subtype.val h)).1
      exact ha (h' ▸ p.1.1.2)
    have : Fintype G := Fintype.ofFinite G
    classical
    have hlt : Nat.card {p : H × H // Commute p.1 p.2} <
        Nat.card {p : G × G // Commute p.1 p.2} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem f hf hns
    rw [hG, hH, ← hcard] at hlt
    apply Nat.lt_of_mul_lt_mul_right (a := Nat.card H)
    calc _ < _ := hlt
      _ = 2 * Nat.card (ConjClasses G) * Nat.card H := by ring
  · -- commuting pairs of `G` are at most four times those of `H`
    have coset : ∀ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) ≤
        2 * Nat.card {y : H // (y : G) * x = x * y} := by
      intro x
      set C := Subgroup.centralizer ({x} : Set G)
      have hrel : (H.subgroupOf C).index ≤ 2 := by
        by_cases hc : ∃ c ∈ C, c ∉ H
        · obtain ⟨c, hcC, hcH⟩ := hc
          have : (H.subgroupOf C).index = 2 := by
            rw [Subgroup.index_eq_two_iff]
            refine ⟨⟨c, hcC⟩⁻¹, fun b => ?_⟩
            simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv,
              Subgroup.mul_mem_iff_of_index_two h2, inv_mem_iff]
            by_cases hb : (b : G) ∈ H <;> simp [hb, hcH, xor_def]
          omega
        · have : H.subgroupOf C = ⊤ := by
            rw [Subgroup.eq_top_iff']
            intro b
            by_contra hb
            exact hc ⟨b, b.2, hb⟩
          rw [this, Subgroup.index_top]; omega
      have h1 := Subgroup.card_mul_index (H.subgroupOf C)
      have h3 : Nat.card (H.subgroupOf C) = Nat.card {y : H // (y : G) * x = x * y} := by
        refine Nat.card_congr
          { toFun := fun b => ⟨⟨b.1.1, b.2⟩, Subgroup.mem_centralizer_singleton_iff.1 b.1.2⟩
            invFun := fun y => ⟨⟨y.1.1, Subgroup.mem_centralizer_singleton_iff.2 y.2⟩, y.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [← h1, h3, mul_comm]
      exact Nat.mul_le_mul_right _ hrel
    have : Fintype G := Fintype.ofFinite G
    classical
    have e1 : Nat.card {p : G × G // Commute p.1 p.2} =
        ∑ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) := by
      rw [← Nat.card_sigma]
      refine Nat.card_congr
        { toFun := fun p => ⟨p.1.1, ⟨p.1.2, Subgroup.mem_centralizer_singleton_iff.2 p.2.eq.symm⟩⟩
          invFun := fun q => ⟨(q.1, q.2.1),
            (Subgroup.mem_centralizer_singleton_iff.1 q.2.2).symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have e2 : ∑ x : G, Nat.card {y : H // (y : G) * x = x * y} =
        ∑ y : H, Nat.card (Subgroup.centralizer ({(y : G)} : Set G)) := by
      rw [← Nat.card_sigma, ← Nat.card_sigma]
      refine Nat.card_congr
        { toFun := fun q => ⟨q.2.1, ⟨q.1, Subgroup.mem_centralizer_singleton_iff.2 q.2.2.symm⟩⟩
          invFun := fun q => ⟨q.2.1, ⟨q.1, (Subgroup.mem_centralizer_singleton_iff.1 q.2.2).symm⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have e3 : ∑ y : H, Nat.card {z : H // (z : G) * (y : G) = y * z} =
        Nat.card {p : H × H // Commute p.1 p.2} := by
      rw [← Nat.card_sigma]
      refine Nat.card_congr
        { toFun := fun q => ⟨(q.1, q.2.1), (Subtype.ext q.2.2.symm : q.1 * q.2.1 = q.2.1 * q.1)⟩
          invFun := fun p => ⟨p.1.1, ⟨p.1.2, (congrArg Subtype.val p.2.eq).symm⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have key : Nat.card {p : G × G // Commute p.1 p.2} ≤
        4 * Nat.card {p : H × H // Commute p.1 p.2} := by
      calc Nat.card {p : G × G // Commute p.1 p.2}
          = ∑ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) := e1
        _ ≤ ∑ x : G, 2 * Nat.card {y : H // (y : G) * x = x * y} :=
            Finset.sum_le_sum fun x _ => coset x
        _ = 2 * ∑ y : H, Nat.card (Subgroup.centralizer ({(y : G)} : Set G)) := by
            rw [← Finset.mul_sum, e2]
        _ ≤ 2 * ∑ y : H, 2 * Nat.card {z : H // (z : G) * (y : G) = y * z} :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun y _ => coset y)
        _ = 4 * Nat.card {p : H × H // Commute p.1 p.2} := by
            rw [← Finset.mul_sum, e3]; ring
    rw [hG, hH, ← hcard] at key
    apply Nat.le_of_mul_le_mul_right (c := Nat.card H * 2) _ (by omega)
    calc _ ≤ _ := key
      _ = 2 * Nat.card (ConjClasses H) * (Nat.card H * 2) := by ring

lemma card_conjClasses_comm (M : Type*) [CommGroup M] : Nat.card (ConjClasses M) = Nat.card M :=
  Nat.card_congr (ConjClasses.mkEquiv (α := M)).symm

/-- x.grp.actions.classes-and-subgroups.15.solution: the right bound is reached by the trivial
subgroup of `C_2`, and `C_5` in `D_5` has 5 classes against 4. -/
theorem class_number_examples :
    ((⊥ : Subgroup C2).index = 2 ∧
      Nat.card (ConjClasses C2) = 2 * Nat.card (ConjClasses (⊥ : Subgroup C2))) ∧
    (let H : Subgroup (DihedralGroup 5) := Subgroup.zpowers (DihedralGroup.r 1);
      H.index = 2 ∧ IsCyclic H ∧ Nat.card H = 5 ∧ Nat.card (ConjClasses H) = 5 ∧
        Nat.card (ConjClasses (DihedralGroup 5)) = 4) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Subgroup.index_bot]; simp
  · rw [card_conjClasses_comm]
    have : Nat.card (ConjClasses (⊥ : Subgroup C2)) = 1 := by
      have : Subsingleton (ConjClasses (⊥ : Subgroup C2)) :=
        ConjClasses.mk_surjective.subsingleton
      exact Nat.card_of_subsingleton (ConjClasses.mk 1)
    rw [this]; simp
  · intro H
    have h5 : Nat.card H = 5 := by
      rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
    have hi : H.index = 2 := by
      have := Subgroup.card_mul_index H
      rw [h5, DihedralGroup.nat_card] at this
      omega
    have hcyc : IsCyclic H := Subgroup.isCyclic_zpowers _
    refine ⟨hi, hcyc, h5, ?_, ?_⟩
    · letI := hcyc.commGroup
      exact (card_conjClasses_comm H).trans h5
    · rw [Nat.card_eq_fintype_card]; decide

/-! ### Exercise 17 -/

/-- x.grp.actions.classes-and-subgroups.17.solution: the claim on unit fractions. -/
theorem unit_fraction_bound (k : ℕ) : ∀ s : Multiset ℕ, s.card = k → (∀ m ∈ s, 0 < m) →
    ∀ a b : ℕ, 0 < a → 0 < b → (s.map fun m : ℕ => (1 : ℚ) / m).sum = (a : ℚ) / b →
    ∀ m ∈ s, m ≤ (k * b) ^ 2 ^ (k - 1) := by
  induction k with
  | zero =>
    intro s hs _ a b _ _ _ m hm
    rw [Multiset.card_eq_zero] at hs
    simp [hs] at hm
  | succ n ih =>
    intro s hs hpos a b ha hb hsum m hm
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    have hne : s.toFinset.Nonempty := ⟨m, Multiset.mem_toFinset.2 hm⟩
    set m0 := s.toFinset.min' hne with hm0
    have hm0s : m0 ∈ s := Multiset.mem_toFinset.1 (s.toFinset.min'_mem hne)
    have hmin : ∀ x ∈ s, m0 ≤ x := fun x hx => s.toFinset.min'_le x (Multiset.mem_toFinset.2 hx)
    have hm0pos := hpos _ hm0s
    have hm0q : (0 : ℚ) < m0 := by exact_mod_cast hm0pos
    have hle : (s.map fun m : ℕ => (1 : ℚ) / m).sum ≤ (n + 1 : ℕ) * (1 / m0) := by
      have := Multiset.sum_le_card_nsmul (s.map fun m : ℕ => (1 : ℚ) / m) (1 / m0) (by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
        exact one_div_le_one_div_of_le hm0q (by exact_mod_cast hmin x hx))
      rwa [Multiset.card_map, hs, nsmul_eq_mul] at this
    have ham : a * m0 ≤ (n + 1) * b := by
      rw [hsum, mul_one_div, div_le_div_iff₀ hbq hm0q] at hle
      exact_mod_cast hle
    have hm0le : m0 ≤ (n + 1) * b := le_trans (Nat.le_mul_of_pos_left _ ha) ham
    have hbase : 0 < (n + 1) * b := Nat.mul_pos (Nat.succ_pos n) hb
    have hm0bound : m0 ≤ ((n + 1) * b) ^ 2 ^ (n + 1 - 1) :=
      le_trans hm0le (Nat.le_self_pow (by positivity) _)
    rw [← Multiset.cons_erase hm0s] at hm
    rcases Multiset.mem_cons.1 hm with h | hmt
    · rw [h]; exact hm0bound
    set t := s.erase m0 with ht
    have htc : t.card = n := by
      rw [ht, Multiset.card_erase_of_mem hm0s, hs]; rfl
    have htpos : ∀ x ∈ t, 0 < x := fun x hx => hpos x (Multiset.mem_of_mem_erase hx)
    have htsum : (t.map fun m : ℕ => (1 : ℚ) / m).sum = (a : ℚ) / b - 1 / m0 := by
      rw [← hsum]
      conv_rhs => rw [← Multiset.cons_erase hm0s, Multiset.map_cons, Multiset.sum_cons]
      rw [← ht]; ring
    have htgt : 0 < (t.map fun m : ℕ => (1 : ℚ) / m).sum := by
      have h1 : (1 : ℚ) / m ∈ t.map fun m : ℕ => (1 : ℚ) / m := Multiset.mem_map_of_mem _ hmt
      have h2 : (1 : ℚ) / m ≤ (t.map fun m : ℕ => (1 : ℚ) / m).sum := by
        refine Multiset.single_le_sum (fun y hy => ?_) _ h1
        obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hy
        positivity
      have h3 : (0 : ℚ) < m := by exact_mod_cast htpos m hmt
      exact lt_of_lt_of_le (by positivity) h2
    have hlt : b < a * m0 := by
      rw [htsum, sub_pos, div_lt_div_iff₀ hm0q hbq, one_mul] at htgt
      exact_mod_cast htgt
    have hsum' : (t.map fun m : ℕ => (1 : ℚ) / m).sum =
        ((a * m0 - b : ℕ) : ℚ) / ((b * m0 : ℕ) : ℚ) := by
      rw [htsum, Nat.cast_sub hlt.le]
      push_cast
      field_simp
    have hn : 0 < n := by
      rw [← htc]; exact Multiset.card_pos_iff_exists_mem.2 ⟨m, hmt⟩
    have h := ih t htc htpos _ _ (Nat.sub_pos_of_lt hlt) (Nat.mul_pos hb hm0pos) hsum' m hmt
    refine le_trans h ?_
    have hb' : n * (b * m0) ≤ ((n + 1) * b) ^ 2 :=
      calc n * (b * m0) ≤ (n + 1) * (b * ((n + 1) * b)) :=
            Nat.mul_le_mul (Nat.le_succ n) (Nat.mul_le_mul_left _ hm0le)
        _ = ((n + 1) * b) ^ 2 := by ring
    calc (n * (b * m0)) ^ 2 ^ (n - 1) ≤ (((n + 1) * b) ^ 2) ^ 2 ^ (n - 1) :=
          Nat.pow_le_pow_left hb' _
      _ = ((n + 1) * b) ^ 2 ^ (n + 1 - 1) := by
          rw [← pow_mul]
          congr 1
          rw [Nat.add_sub_cancel, ← pow_succ', show n - 1 + 1 = n by omega]

/-- x.grp.actions.classes-and-subgroups.17.solution: a finite group with exactly `k` classes has
order at most `k ^ 2 ^ (k - 1)`. -/
theorem order_le_of_classes {G : Type*} [Group G] [Finite G] (k : ℕ)
    (hk : Nat.card (ConjClasses G) = k) : Nat.card G ≤ k ^ 2 ^ (k - 1) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hdvd : ∀ c : ConjClasses G, c.carrier.ncard ∣ Nat.card G := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    have horb : MulAction.orbit (ConjAct G) g = (ConjClasses.mk g).carrier :=
      ConjAct.orbit_eq_carrier_conjClasses g
    rw [← Nat.card_coe_set_eq, ← horb]
    have e := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) g)
    rw [Nat.card_prod] at e
    have e' : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
    exact ⟨_, (e.trans e').symm⟩
  have hcpos : ∀ c : ConjClasses G, 0 < c.carrier.ncard := fun c =>
    Nat.pos_of_dvd_of_pos (hdvd c) hGpos
  have : Fintype (ConjClasses G) := Fintype.ofFinite _
  set s : Multiset ℕ := Finset.univ.val.map fun c : ConjClasses G => Nat.card G / c.carrier.ncard
    with hs
  have hsc : s.card = k := by
    rw [hs, Multiset.card_map, ← hk, Nat.card_eq_fintype_card]; rfl
  have hspos : ∀ m ∈ s, 0 < m := by
    intro m hm
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.1 hm
    exact Nat.div_pos (Nat.le_of_dvd hGpos (hdvd c)) (hcpos c)
  have hsum : (s.map fun m : ℕ => (1 : ℚ) / m).sum = ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by
    rw [hs, Multiset.map_map]
    show ∑ c : ConjClasses G, (1 : ℚ) / ((Nat.card G / c.carrier.ncard : ℕ) : ℚ) = _
    have hterm : ∀ c : ConjClasses G, (1 : ℚ) / ((Nat.card G / c.carrier.ncard : ℕ) : ℚ)
        = (c.carrier.ncard : ℚ) / (Nat.card G : ℚ) := by
      intro c
      rw [Nat.cast_div (hdvd c) (by exact_mod_cast (hcpos c).ne'), one_div_div]
    rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.sum_div, ← Nat.cast_sum]
    have h := Group.sum_card_conj_classes_eq_card G
    rw [finsum_eq_sum_of_fintype] at h
    rw [h, div_self (by exact_mod_cast hGpos.ne'), Nat.cast_one, div_one]
  have hmem : Nat.card G ∈ s := by
    refine Multiset.mem_map.2 ⟨ConjClasses.mk 1, Finset.mem_univ _, ?_⟩
    have : (ConjClasses.mk (1 : G)).carrier = {1} := by
      ext x
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_one_left, Set.mem_singleton_iff]
    rw [this, Set.ncard_singleton, Nat.div_one]
  have h := unit_fraction_bound k s hsc hspos 1 1 one_pos one_pos hsum _ hmem
  rwa [mul_one] at h

/-- x.grp.actions.classes-and-subgroups.17.solution: the values of the bound for `k ≤ 4`. -/
theorem bound_values : (1 : ℕ) ^ 2 ^ (1 - 1) = 1 ∧ (2 : ℕ) ^ 2 ^ (2 - 1) = 4 ∧
    (3 : ℕ) ^ 2 ^ (3 - 1) = 81 ∧ (4 : ℕ) ^ 2 ^ (4 - 1) = 65536 := by decide

/-! ### Necklaces -/

/-- Colourings of `p` beads arranged in a circle with `k` colours. -/
def Beads (p k : ℕ) := ZMod p → Fin k

instance (p k : ℕ) [NeZero p] : Fintype (Beads p k) :=
  inferInstanceAs (Fintype (ZMod p → Fin k))

instance (p k : ℕ) : MulAction (Multiplicative (ZMod p)) (Beads p k) where
  smul g f := fun x => (show ZMod p → Fin k from f) (x - g.toAdd)
  one_smul f := funext fun x => by
    show (show ZMod p → Fin k from f) (x - 0) = _
    rw [sub_zero]
  mul_smul g h f := funext fun x => by
    show (show ZMod p → Fin k from f) (x - (g.toAdd + h.toAdd)) =
      (show ZMod p → Fin k from f) (x - g.toAdd - h.toAdd)
    rw [sub_sub]

lemma fixed_iff_const (p k : ℕ) [Fact p.Prime] (g : Multiplicative (ZMod p)) (hg : g ≠ 1)
    (f : Beads p k) : g • f = f ↔ ∃ c : Fin k, f = fun _ => c := by
  constructor
  · intro h
    have hg0 : g.toAdd ≠ 0 := fun e => hg (by simpa using e)
    let F : ZMod p → Fin k := f
    have step : ∀ x, F (x - g.toAdd) = F x := fun x => congrFun h x
    have hn : ∀ n : ℕ, F (-(n : ZMod p) * g.toAdd) = F 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih, ← step (-(n : ZMod p) * g.toAdd)]
        congr 1; push_cast; ring
    refine ⟨F 0, funext fun y => ?_⟩
    have := hn (-y * g.toAdd⁻¹).val
    rw [ZMod.natCast_zmod_val] at this
    have e : -(-y * g.toAdd⁻¹) * g.toAdd = y := by
      simp [hg0]
    rw [e] at this
    exact this
  · rintro ⟨c, rfl⟩
    rfl

lemma necklaces (p k : ℕ) [Fact p.Prime] :
    Nat.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod p)) (Beads p k)) * p =
      k ^ p + (p - 1) * k := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Fintype (MulAction.orbitRel.Quotient (Multiplicative (ZMod p)) (Beads p k)) :=
    Fintype.ofFinite _
  have B := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Multiplicative (ZMod p)) (Beads p k)
  have hp : Fintype.card (Multiplicative (ZMod p)) = p := by simp
  rw [hp] at B
  rw [Nat.card_eq_fintype_card, ← B]
  have h1 : Fintype.card (MulAction.fixedBy (Beads p k) (1 : Multiplicative (ZMod p))) = k ^ p := by
    have e : MulAction.fixedBy (Beads p k) (1 : Multiplicative (ZMod p)) ≃ (ZMod p → Fin k) :=
      Equiv.subtypeUnivEquiv fun f => one_smul _ f
    rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h2 : ∀ g : Multiplicative (ZMod p), g ≠ 1 →
      Fintype.card (MulAction.fixedBy (Beads p k) g) = k := by
    intro g hg
    have e : Fin k ≃ MulAction.fixedBy (Beads p k) g :=
      Equiv.ofBijective (fun c => ⟨fun _ => c, rfl⟩) ⟨fun c d h => by
          exact congrFun (show (fun _ : ZMod p => c) = fun _ => d from congrArg Subtype.val h) 0,
        fun f => by
          obtain ⟨c, hc⟩ := (fixed_iff_const p k g hg f.1).1 f.2
          exact ⟨c, Subtype.ext hc.symm⟩⟩
    rw [← Fintype.card_congr e, Fintype.card_fin]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Multiplicative (ZMod p))), h1,
    Finset.sum_congr rfl fun g hg => h2 g (Finset.ne_of_mem_erase hg), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hp, smul_eq_mul]

/-- x.grp.actions.colourings.01.solution: 20, 315 and 51 necklaces, the formula for a prime number
of beads, and the orbits of the colourings that are not of one colour have `p` elements. -/
theorem necklace_counts :
    Nat.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod 7)) (Beads 7 2)) = 20 ∧
    Nat.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod 7)) (Beads 7 3)) = 315 ∧
    Nat.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod 5)) (Beads 5 3)) = 51 ∧
    (∀ (p k : ℕ) [Fact p.Prime],
      Nat.card (MulAction.orbitRel.Quotient (Multiplicative (ZMod p)) (Beads p k)) * p =
        k ^ p + (p - 1) * k) ∧
    ∀ (p k : ℕ) [Fact p.Prime] (f : Beads p k), (¬ ∃ c : Fin k, f = fun _ => c) →
      MulAction.stabilizer (Multiplicative (ZMod p)) f = ⊥ ∧
      Nat.card (MulAction.orbit (Multiplicative (ZMod p)) f) = p := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, fun p k _ => necklaces p k, ?_⟩
  · have := necklaces 7 2; norm_num at this; omega
  · have := necklaces 7 3; norm_num at this; omega
  · have := necklaces 5 3; norm_num at this; omega
  · intro p k _ f hf
    have hs : MulAction.stabilizer (Multiplicative (ZMod p)) f = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      by_contra h
      exact hf ((fixed_iff_const p k g h f).1 hg)
    refine ⟨hs, ?_⟩
    have e := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (Multiplicative (ZMod p)) f)
    rw [Nat.card_prod, hs, Subgroup.card_bot, mul_one] at e
    rw [e]
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    simp

/-- x.grp.actions.classes-and-subgroups.07.solution: every part together. -/
theorem order_lines_all :
    (type_of% @order_lines) ∧
    (type_of% @order_lines_wrong) :=
  ⟨@order_lines, @order_lines_wrong⟩

/-- x.grp.actions.classes-and-subgroups.13.solution: every part together. -/
theorem part_a_all :
    (type_of% @part_a) ∧
    (type_of% @part_b) ∧
    (type_of% @part_c) ∧
    (type_of% @two_directions) ∧
    (type_of% @dihedral_case) :=
  ⟨@part_a, @part_b, @part_c, @two_directions, @dihedral_case⟩

/-- x.grp.actions.classes-and-subgroups.14.solution: every part together. -/
theorem example18_all :
    (type_of% @example18) ∧
    (type_of% @no_smaller) :=
  ⟨@example18, @no_smaller⟩

/-- x.grp.actions.classes-and-subgroups.15.solution: every part together. -/
theorem class_number_index_two_all :
    (type_of% @class_number_index_two) ∧
    (type_of% @class_number_examples) :=
  ⟨@class_number_index_two, @class_number_examples⟩

/-- x.grp.actions.classes-and-subgroups.17.solution: every part together. -/
theorem unit_fraction_bound_all :
    (type_of% @unit_fraction_bound) ∧
    (type_of% @order_le_of_classes) ∧
    (type_of% @bound_values) :=
  ⟨@unit_fraction_bound, @order_le_of_classes, @bound_values⟩

end Arche.Lessons.Sol.L3.B07
