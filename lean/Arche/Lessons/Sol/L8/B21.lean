import Mathlib
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Autos
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Normal
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Derived
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count

/-!
Certificates for worked solutions of exercises on `D_n` and on the Klein four-group.
-/

namespace Arche.Lessons.Sol.L8.B21

open DihedralGroup Subgroup
open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1

/-- x.grp.zoo.dihedral-subgroups-and-centre.14.solution -/
theorem aut_dihedral :
    Nat.card (MulAut (DihedralGroup 3)) = 6 ∧
    Nat.card (MulAut (DihedralGroup 5)) = 20 ∧
    Nat.card (MulAut (DihedralGroup 6)) = 12 ∧
    Nat.card (MulAut (DihedralGroup 8)) = 32 ∧
    Nat.card (MulAut (DihedralGroup 12)) = 48 ∧
    (∃ φ : MulAut (DihedralGroup 5) →* Equiv.Perm (ZMod 5),
      Function.Injective φ ∧
      (∀ p : Equiv.Perm (ZMod 5), p ∈ φ.range ↔
        ∃ a : (ZMod 5)ˣ, ∃ b : ZMod 5, ∀ x, p x = a.val * x + b) ∧
      (∀ u v u' v' : ZMod 5, u ≠ v → u' ≠ v' →
        ∃! f : MulAut (DihedralGroup 5), φ f u = u' ∧ φ f v = v')) ∧
    Nat.card {q : ZMod 5 × ZMod 5 // q.1 ≠ q.2} = 20 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have c : ∀ n : ℕ, 3 ≤ n → Nat.card (MulAut (DihedralGroup n)) = n * n.totient :=
    fun n hn => Autos.count (n := n) hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c 3 (by norm_num)]; decide
  · rw [c 5 (by norm_num)]; decide
  · rw [c 6 (by norm_num)]; decide
  · rw [c 8 (by norm_num)]; decide
  · rw [c 12 (by norm_num)]; decide
  · let e := Autos.iso (n := 5) (by norm_num)
    let φ : MulAut (DihedralGroup 5) →* Equiv.Perm (ZMod 5) :=
      (Autos.affine (n := 5)).comp e.symm.toMonoidHom
    have inj : Function.Injective φ := (Autos.aff_inj (n := 5)).comp e.symm.injective
    have range : ∀ p : Equiv.Perm (ZMod 5), p ∈ φ.range ↔
        ∃ a : (ZMod 5)ˣ, ∃ b : ZMod 5, ∀ x, p x = a.val * x + b := by
      intro p
      rw [← Autos.affine_range (n := 5) p]
      constructor
      · rintro ⟨f, rfl⟩; exact ⟨e.symm f, rfl⟩
      · rintro ⟨g, rfl⟩
        exact ⟨e g, by simp [φ]⟩
    refine ⟨φ, inj, range, fun u v u' v' huv h' => ?_⟩
    have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
    have h'' : u' - v' ≠ 0 := sub_ne_zero.mpr h'
    set a : ZMod 5 := (u' - v') * (u - v)⁻¹ with ha
    have ha0 : a ≠ 0 := mul_ne_zero h'' (inv_ne_zero huv')
    have hau : a * (u - v) = u' - v' := by rw [ha, inv_mul_cancel_right₀ huv']
    let p : Equiv.Perm (ZMod 5) :=
      (Equiv.mulLeft₀ a ha0).trans (Equiv.addRight (u' - a * u))
    have pe : ∀ x, p x = a * x + (u' - a * u) := fun x => rfl
    obtain ⟨f, hf⟩ := (range p).mpr ⟨Units.mk0 a ha0, u' - a * u, fun x => pe x⟩
    have hu : p u = u' := by rw [pe]; ring
    have hv : p v = v' := by rw [pe]; linear_combination -hau
    refine ⟨f, ⟨by rw [hf, hu], by rw [hf, hv]⟩, fun g hg => ?_⟩
    apply inj
    rw [hf]
    obtain ⟨c, d, hcd⟩ := (range (φ g)).mp ⟨g, rfl⟩
    have h1 := hg.1
    have h2 := hg.2
    rw [hcd] at h1 h2
    have hc : (c : ZMod 5) = a := by
      have : (c : ZMod 5) * (u - v) = a * (u - v) := by rw [hau, ← h1, ← h2]; ring
      exact mul_right_cancel₀ huv' this
    have hd : d = u' - a * u := by rw [← hc, ← h1]; ring
    ext x
    rw [hcd, pe, hc, hd]
  · rw [Nat.card_eq_fintype_card]; decide

section Quot

lemma derived_R (n d : ℕ) : Derived.R n d = Subgroups.R n d := by
  unfold Derived.R Subgroups.R; rw [r_one_pow]

variable (n : ℕ) [NeZero n]

lemma quotient_cases (N : Subgroup (DihedralGroup n)) [N.Normal] :
    Subsingleton (DihedralGroup n ⧸ N) ∨
    Nonempty (DihedralGroup n ⧸ N ≃* Multiplicative (ZMod 2)) ∨
    ∃ d, d ∣ n ∧ Nonempty (DihedralGroup n ⧸ N ≃* DihedralGroup d) := by
  have res := Normal.unions n
  rcases (res.1 N).mp inferInstance with ⟨d, hd, h⟩ | h | ⟨he, h⟩
  · right; right
    have cert := (Derived.certificate (n := n)).1 d hd
    obtain ⟨e, _⟩ := cert.2.2.2
    have := cert.1
    exact ⟨d, hd, ⟨(QuotientGroup.quotientMulEquivOfEq (h.trans (derived_R n d).symm)).trans e⟩⟩
  · left
    subst h
    exact QuotientGroup.subsingleton_quotient_top
  · right; left
    have hi : N.index = 2 := by
      rcases h with h | h <;> rw [h]
      · exact (res.2.2.1 he 0).2
      · exact (res.2.2.1 he 1).2
    have hc : Nat.card (DihedralGroup n ⧸ N) = 2 := hi
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (DihedralGroup n ⧸ N) := isCyclic_of_prime_card hc
    exact ⟨mulEquivOfCyclicCardEq (by rw [hc]; simp)⟩

end Quot

/-- x.grp.zoo.dihedral-subgroups-and-centre.15.solution -/
theorem dihedral_quotients :
    (∀ (n : ℕ) [NeZero n] (N : Subgroup (DihedralGroup n)) [N.Normal],
      Subsingleton (DihedralGroup n ⧸ N) ∨
      Nonempty (DihedralGroup n ⧸ N ≃* Multiplicative (ZMod 2)) ∨
      ∃ d, d ∣ n ∧ Nonempty (DihedralGroup n ⧸ N ≃* DihedralGroup d)) ∧
    (∀ (n : ℕ) [NeZero n] (G : Type*) [Group G] (f : DihedralGroup n →* G),
      Function.Surjective f →
      Subsingleton G ∨ Nonempty (G ≃* Multiplicative (ZMod 2)) ∨
      ∃ d, d ∣ n ∧ Nonempty (G ≃* DihedralGroup d)) ∧
    Nonempty (DihedralGroup 1 ≃* Multiplicative (ZMod 2)) ∧
    (∀ (n : ℕ) [NeZero n], (zpowers (r (1 : ZMod n))).Normal ∧
      ∀ (N : Subgroup (DihedralGroup n)) [N.Normal], N = zpowers (r 1) →
        Nonempty (DihedralGroup n ⧸ N ≃* DihedralGroup 1)) ∧
    (∀ (N : Subgroup (DihedralGroup 6)) [N.Normal],
      Subsingleton (DihedralGroup 6 ⧸ N) ∨
      Nonempty (DihedralGroup 6 ⧸ N ≃* Multiplicative (ZMod 2)) ∨
      Nonempty (DihedralGroup 6 ⧸ N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
      Nonempty (DihedralGroup 6 ⧸ N ≃* DihedralGroup 3) ∨
      Nonempty (DihedralGroup 6 ⧸ N ≃* DihedralGroup 6)) ∧
    (∀ m : ℕ, (∃ N : Subgroup (DihedralGroup 6), N.Normal ∧ Nat.card (DihedralGroup 6 ⧸ N) = m) ↔
      m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 12) := by
  have c1 : Nat.card (DihedralGroup 1) = 2 := by rw [DihedralGroup.nat_card]
  have e1 : Nonempty (DihedralGroup 1 ≃* Multiplicative (ZMod 2)) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (DihedralGroup 1) := isCyclic_of_prime_card c1
    exact ⟨mulEquivOfCyclicCardEq (by rw [c1]; simp)⟩
  have e2 : Nonempty (DihedralGroup 2 ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    ⟨IsKleinFour.mulEquiv' (Equiv.ofBijective
      (fun g : DihedralGroup 2 => match g with
        | .r i => (Multiplicative.ofAdd i, 1)
        | .sr i => (Multiplicative.ofAdd i, Multiplicative.ofAdd (1 : ZMod 2)))
      (by decide)) (by decide) (by
        rw [Monoid.exponent_eq_prime_iff Nat.prime_two |>.mpr]
        intro g hg
        have : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ^ 2 = 1 := by decide
        exact orderOf_eq_prime (this g) hg)⟩
  refine ⟨fun n _ N _ => quotient_cases n N, ?_, e1, ?_, ?_, ?_⟩
  · intro n _ G _ f hf
    let e := QuotientGroup.quotientKerEquivOfSurjective f hf
    rcases quotient_cases n f.ker with h | ⟨⟨g⟩⟩ | ⟨d, hd, ⟨g⟩⟩
    · exact Or.inl (e.symm.injective.subsingleton)
    · exact Or.inr (Or.inl ⟨e.symm.trans g⟩)
    · exact Or.inr (Or.inr ⟨d, hd, ⟨e.symm.trans g⟩⟩)
  · intro n _
    have cert := (Derived.certificate (n := n)).1 1 (one_dvd n)
    have hR : Subgroups.R n 1 = zpowers (r (1 : ZMod n)) := by
      unfold Subgroups.R; rw [Nat.cast_one]
    have hR' : Derived.R n 1 = zpowers (r (1 : ZMod n)) := (derived_R n 1).trans hR
    refine ⟨hR' ▸ cert.1, fun N _ hN => ?_⟩
    have := cert.1
    obtain ⟨e, _⟩ := cert.2.2.2
    exact ⟨(QuotientGroup.quotientMulEquivOfEq (hN.trans hR'.symm)).trans e⟩
  · intro N _
    rcases quotient_cases 6 N with h | h | ⟨d, hd, ⟨g⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hle := Nat.le_of_dvd (by norm_num) hd
      interval_cases d
      · simp at hd
      · obtain ⟨e⟩ := e1
        exact Or.inr (Or.inl ⟨g.trans e⟩)
      · obtain ⟨e⟩ := e2
        exact Or.inr (Or.inr (Or.inl ⟨g.trans e⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g⟩)))
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨g⟩)))
  · intro m
    have q : ∀ d, d ∣ 6 → ∃ N : Subgroup (DihedralGroup 6), N.Normal ∧
        Nat.card (DihedralGroup 6 ⧸ N) = 2 * d := by
      intro d hd
      have h := (Derived.certificate (n := 6)).1 d hd
      exact ⟨_, h.1, h.2.2.1⟩
    constructor
    · rintro ⟨N, hN, rfl⟩
      rcases quotient_cases 6 N with h | ⟨⟨g⟩⟩ | ⟨d, hd, ⟨g⟩⟩
      · exact Or.inl (Nat.card_of_subsingleton (1 : DihedralGroup 6 ⧸ N))
      · rw [Nat.card_congr g.toEquiv]; simp
      · rw [Nat.card_congr g.toEquiv, DihedralGroup.nat_card]
        have hle := Nat.le_of_dvd (by norm_num) hd
        interval_cases d <;> simp_all
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · refine ⟨⊤, inferInstance, ?_⟩
        have : Subsingleton (DihedralGroup 6 ⧸ (⊤ : Subgroup (DihedralGroup 6))) :=
          QuotientGroup.subsingleton_quotient_top
        exact Nat.card_of_subsingleton 1
      · exact q 1 (by decide)
      · exact q 2 (by decide)
      · exact q 3 (by decide)
      · exact q 6 (by decide)

section Classes

open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Subgroups

/-- The subgroup `g H g⁻¹`. -/
def cj {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

lemma mem_cj {G : Type*} [Group G] (g x : G) (H : Subgroup G) :
    x ∈ cj g H ↔ g⁻¹ * x * g ∈ H := by
  unfold cj
  rw [Subgroup.mem_map_equiv]
  simp [mul_assoc]

lemma cj_one {G : Type*} [Group G] (H : Subgroup G) : cj 1 H = H := by
  ext x; simp [mem_cj]

lemma cj_cj {G : Type*} [Group G] (g h : G) (H : Subgroup G) : cj g (cj h H) = cj (g * h) H := by
  ext x; simp [mem_cj, mul_assoc]

/-- Conjugacy of subgroups. -/
def conjSetoid (G : Type*) [Group G] : Setoid (Subgroup G) where
  r H K := ∃ g : G, K = cj g H
  iseqv := by
    refine ⟨fun H => ⟨1, (cj_one H).symm⟩, ?_, ?_⟩
    · rintro H K ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [cj_cj, inv_mul_cancel, cj_one]⟩
    · rintro H K L ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, cj_cj _ _ _⟩

lemma cj_normal {G : Type*} [Group G] (g : G) (H : Subgroup G) [H.Normal] : cj g H = H := by
  ext x
  rw [mem_cj]
  constructor
  · intro h
    have := (‹H.Normal›).conj_mem _ h g
    simpa [mul_assoc] using this
  · intro h
    have := (‹H.Normal›).conj_mem _ h g⁻¹
    simpa [mul_assoc] using this

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma cj_H (j : ZMod n) (d : ℕ) (k : ZMod n) :
    cj (r j) (H n d k) = H n d (k - 2 * j) := by
  unfold cj Subgroups.H
  rw [MonoidHom.map_closure, Set.image_pair]
  have h1 : (MulAut.conj (r j)).toMonoidHom (r (d : ZMod n)) = r (d : ZMod n) := by
    show r j * r (d : ZMod n) * (r j)⁻¹ = r (d : ZMod n)
    rw [inv_r, r_mul_r, r_mul_r]; congr 1; ring
  have h2 : (MulAut.conj (r j)).toMonoidHom (sr k) = sr (k - 2 * j) := by
    show r j * sr k * (r j)⁻¹ = sr (k - 2 * j)
    rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring
  rw [h1, h2]

omit [NeZero n] in
/-- Every subgroup with reflections is conjugate to `H d 0`, or to `H d 1` when `d` is even. -/
lemma conj_normalform {d : ℕ} (hd : d ∣ n) (k : ℕ) :
    ∃ g : DihedralGroup n, H n d k = cj g (H n d 0) ∨
      (2 ∣ d ∧ H n d k = cj g (H n d 1)) := by
  have key : ∀ (j a b : ZMod n), red hd (a - 2 * j) = red hd b → H n d b = cj (r j) (H n d a) := by
    intro j a b h
    rw [cj_H]
    exact ((H_eq hd _ _).mpr h).symm
  have hk2 : k = k % 2 + 2 * (k / 2) := (Nat.mod_add_div k 2).symm
  have hcast : (k : ZMod n) = ((k % 2 : ℕ) : ZMod n) + 2 * ((k / 2 : ℕ) : ZMod n) := by
    conv_lhs => rw [hk2]
    push_cast; ring
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · refine ⟨r (-((k / 2 : ℕ) : ZMod n)), Or.inl (key _ _ _ ?_)⟩
    rw [hcast, h]; congr 1; push_cast; ring
  · by_cases he : 2 ∣ d
    · refine ⟨r (-((k / 2 : ℕ) : ZMod n)), Or.inr ⟨he, key _ _ _ ?_⟩⟩
      rw [hcast, h]; congr 1; push_cast; ring
    · have ho : d % 2 = 1 := by omega
      refine ⟨r (-(((k / 2 : ℕ) : ZMod n) + (((d + 1) / 2 : ℕ) : ZMod n))), Or.inl (key _ _ _ ?_)⟩
      have h2 : (2 : ZMod n) * (((d + 1) / 2 : ℕ) : ZMod n) = (d : ZMod n) + 1 := by
        have : 2 * ((d + 1) / 2) = d + 1 := by omega
        exact_mod_cast congrArg (fun t : ℕ => (t : ZMod n)) this
      have hd0 : red hd (d : ZMod n) = 0 := by rw [map_natCast, ZMod.natCast_self]
      have e : (0 : ZMod n) - 2 * -(((k / 2 : ℕ) : ZMod n) + (((d + 1) / 2 : ℕ) : ZMod n))
          = (k : ZMod n) + (d : ZMod n) := by
        rw [hcast, h]
        push_cast [] at h2 ⊢
        linear_combination h2
      rw [e, map_add, hd0, add_zero]

omit [NeZero n] in
lemma not_conj_parity {d : ℕ} (hd : d ∣ n) (h2 : 2 ∣ d) (g : DihedralGroup n) :
    H n d 1 ≠ cj g (H n d 0) := by
  intro h
  have hn : 2 ∣ n := h2.trans hd
  have par : ∀ i : ZMod n, ∃ m : ZMod n, g⁻¹ * sr i * g = sr m ∧
      ZMod.castHom hn (ZMod 2) m = ZMod.castHom hn (ZMod 2) i := by
    intro i
    have two : (2 : ZMod 2) = 0 := by decide
    cases g with
    | r j =>
      refine ⟨i + 2 * j, ?_, ?_⟩
      · rw [inv_r, r_mul_sr, sr_mul_r]; congr 1; ring
      · rw [map_add, map_mul, map_ofNat, two, zero_mul, add_zero]
    | sr j =>
      refine ⟨2 * j - i, ?_, ?_⟩
      · rw [inv_sr, sr_mul_sr, r_mul_sr]; congr 1; ring
      · rw [map_sub, map_mul, map_ofNat, two, zero_mul, zero_sub, ZMod.neg_eq_self_mod_two]
  have h1 : sr (1 : ZMod n) ∈ cj g (H n d 0) := h ▸ sr_self n d 1
  rw [mem_cj] at h1
  obtain ⟨m, hm, hp⟩ := par 1
  rw [hm, sr_mem_H hd, map_zero] at h1
  have := congrArg (ZMod.castHom h2 (ZMod 2)) h1
  rw [map_zero] at this
  have comp : (ZMod.castHom h2 (ZMod 2)).comp (red hd) = ZMod.castHom hn (ZMod 2) :=
    Subsingleton.elim _ _
  rw [← RingHom.comp_apply, comp, hp, map_one] at this
  exact one_ne_zero this

lemma even_divisors (n : ℕ) [NeZero n] :
    (n.divisors.filter (2 ∣ ·)).card = if 2 ∣ n then (n / 2).divisors.card else 0 := by
  split
  · rename_i h
    obtain ⟨m, rfl⟩ := h
    have hm : m ≠ 0 := by
      intro h
      exact NeZero.ne (2 * m) (by omega)
    have : (2 * m).divisors.filter (2 ∣ ·) = m.divisors.image (2 * ·) := by
      ext x
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, _⟩, y, rfl⟩
        exact ⟨y, ⟨(mul_dvd_mul_iff_left two_ne_zero).mp hx, hm⟩, rfl⟩
      · rintro ⟨y, ⟨hy, _⟩, rfl⟩
        exact ⟨⟨mul_dvd_mul_left 2 hy, by omega⟩, dvd_mul_right _ _⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ two_ne_zero h),
      Nat.mul_div_cancel_left _ two_pos]
  · rename_i h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx h2
    exact h (h2.trans (Nat.dvd_of_mem_divisors hx))

theorem class_count (n : ℕ) [NeZero n] :
    Nat.card (Quotient (conjSetoid (DihedralGroup n))) =
      2 * n.divisors.card + if 2 ∣ n then (n / 2).divisors.card else 0 := by
  let mk : Subgroup (DihedralGroup n) → Quotient (conjSetoid (DihedralGroup n)) :=
    Quotient.mk (conjSetoid _)
  have dv : ∀ d : n.divisors, (d : ℕ) ∣ n := fun d => Nat.dvd_of_mem_divisors d.2
  have dv' : ∀ d : n.divisors.filter (2 ∣ ·), (d : ℕ) ∣ n ∧ 2 ∣ (d : ℕ) := fun d => by
    have := Finset.mem_filter.mp d.2
    exact ⟨Nat.dvd_of_mem_divisors this.1, this.2⟩
  let F : n.divisors ⊕ n.divisors ⊕ n.divisors.filter (2 ∣ ·) →
      Quotient (conjSetoid (DihedralGroup n)) :=
    Sum.elim (fun d => mk (R n d)) (Sum.elim (fun d => mk (H n d 0)) (fun d => mk (H n d 1)))
  have nR : ∀ d, (R n d).Normal := fun d => Normal.testR d
  have RR : ∀ (d e : ℕ), d ∣ n → e ∣ n → ∀ g, R n e = cj g (R n d) → d = e := by
    intro d e hd he g h
    have := nR d
    rw [cj_normal] at h
    exact (R_eq he hd h).symm
  have RH : ∀ (d e : ℕ) (k : ZMod n) g, H n e k ≠ cj g (R n d) := by
    intro d e k g h
    have := nR d
    rw [cj_normal] at h
    exact no_sr n d k (h ▸ sr_self n e k)
  have HH : ∀ (d e : ℕ) (k l : ZMod n), d ∣ n → e ∣ n → ∀ g, H n e l = cj g (H n d k) → d = e := by
    intro d e k l hd he g h
    have hm : cj g (H n d k ⊓ R n 1) = cj g (H n d k) ⊓ cj g (R n 1) := by
      unfold cj
      exact Subgroup.map_inf_eq _ _ _ (MulAut.conj g).injective
    have := nR 1
    rw [meet hd, cj_normal g (R n 1), ← h, meet he] at hm
    have := nR d
    rw [cj_normal] at hm
    exact R_eq hd he hm
  have bij : Function.Bijective F := by
    constructor
    · rintro (d | d | d) (e | e | e) h <;> obtain ⟨g, hg⟩ := Quotient.exact h
      · exact congrArg Sum.inl (Subtype.ext (RR _ _ (dv d) (dv e) g hg))
      · exact (RH _ _ _ g hg).elim
      · exact (RH _ _ _ g hg).elim
      · exact (RH _ _ _ g⁻¹ (by rw [hg, cj_cj, inv_mul_cancel, cj_one])).elim
      · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (HH _ _ _ _ (dv d) (dv e) g hg))
      · have he := HH _ _ _ _ (dv d) (dv' e).1 g hg
        rw [← he] at hg
        exact (not_conj_parity (dv d) (he ▸ (dv' e).2) g hg).elim
      · exact (RH _ _ _ g⁻¹ (by rw [hg, cj_cj, inv_mul_cancel, cj_one])).elim
      · have he := HH _ _ _ _ (dv' d).1 (dv e) g hg
        rw [← he] at hg
        exact (not_conj_parity (dv' d).1 (dv' d).2 g⁻¹
          (by rw [hg, cj_cj, inv_mul_cancel, cj_one])).elim
      · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (HH _ _ _ _ (dv' d).1 (dv' e).1 g hg))
    · intro q
      induction q using Quotient.inductionOn with
      | h S =>
        obtain ⟨d, hd, rfl | ⟨k, hk, rfl⟩⟩ := classify S
        · exact ⟨Sum.inl ⟨d, Nat.mem_divisors.mpr ⟨hd, NeZero.ne n⟩⟩, rfl⟩
        obtain ⟨g, h | ⟨h2, h⟩⟩ := conj_normalform hd k
        · exact ⟨Sum.inr (Sum.inl ⟨d, Nat.mem_divisors.mpr ⟨hd, NeZero.ne n⟩⟩),
            Quotient.sound ⟨g, h⟩⟩
        · exact ⟨Sum.inr (Sum.inr ⟨d, Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hd, NeZero.ne n⟩, h2⟩⟩), Quotient.sound ⟨g, h⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_sum, Nat.card_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [even_divisors]
  ring

lemma same_order_iff (n : ℕ) [NeZero n] :
    (∀ A B : Subgroup (DihedralGroup n), Nat.card A = Nat.card B →
      ∃ g : DihedralGroup n, B = cj g A) ↔ Odd n := by
  constructor
  · intro h
    by_contra ho
    have he : 2 ∣ n := (Nat.not_odd_iff_even.mp ho).two_dvd
    obtain ⟨g, hg⟩ := h (H n n 0) (H n n 1) (by
      rw [card_H (dvd_refl n), card_H (dvd_refl n)])
    exact not_conj_parity (dvd_refl n) he g hg
  · intro ho A B hc
    have hn : n % 2 = 1 := Nat.odd_iff.mp ho
    have odd_div : ∀ d, d ∣ n → ¬ 2 ∣ d := fun d hd h2 => by
      have := h2.trans hd; omega
    have rot : ∀ d, d ∣ n → ¬ 2 ∣ Nat.card (R n d) := fun d hd => by
      rw [card_R hd]; exact odd_div _ (Nat.div_dvd_of_dvd hd)
    have refl' : ∀ d, d ∣ n → ∀ k : ZMod n, 2 ∣ Nat.card (H n d k) := fun d hd k => by
      rw [card_H hd]; exact dvd_mul_right _ _
    have same : ∀ d e, d ∣ n → e ∣ n → n / d = n / e → d = e := fun d e hd he h => by
      exact (Nat.div_div_self hd (NeZero.ne n)).symm.trans
        ((congrArg (n / ·) h).trans (Nat.div_div_self he (NeZero.ne n)))
    obtain ⟨d, hd, rfl | ⟨k, hk, rfl⟩⟩ := classify A <;>
      obtain ⟨e, he, rfl | ⟨l, hl, rfl⟩⟩ := classify B
    · rw [card_R hd, card_R he] at hc
      obtain rfl := same d e hd he hc
      exact ⟨1, (cj_one _).symm⟩
    · exact absurd (hc ▸ refl' e he l) (rot d hd)
    · exact absurd (hc.symm ▸ refl' d hd k) (rot e he)
    · rw [card_H hd, card_H he] at hc
      obtain rfl := same d e hd he (by omega)
      have nf : ∀ m : ℕ, ∃ g : DihedralGroup n, H n d m = cj g (H n d 0) := fun m => by
        obtain ⟨g, h | ⟨h2, _⟩⟩ := conj_normalform hd m
        · exact ⟨g, h⟩
        · exact absurd h2 (odd_div d hd)
      obtain ⟨g, hg⟩ := nf k
      obtain ⟨g', hg'⟩ := nf l
      exact ⟨g' * g⁻¹, by rw [hg, cj_cj, inv_mul_cancel_right, ← hg']⟩

/-- x.grp.zoo.dihedral-subgroups-and-centre.16.solution -/
theorem dihedral_subgroup_classes :
    -- (a)
    (Nat.card (Quotient (conjSetoid (DihedralGroup 1))) = 2 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 2))) = 5 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 3))) = 4 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 4))) = 8 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 5))) = 4 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 6))) = 10 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 7))) = 4 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 8))) = 11) ∧
    Function.Bijective (fun i : Fin 8 => Quotient.mk (conjSetoid (DihedralGroup 4))
      (![⊥, zpowers (r 2), zpowers (r 1), ⊤, closure {r 2, sr 0}, closure {r 2, sr 1},
        zpowers (sr 0), zpowers (sr 1)] i)) ∧
    -- (b)
    (∀ (n : ℕ) [NeZero n],
      (Odd n → Nat.card (Quotient (conjSetoid (DihedralGroup n))) = 2 * n.divisors.card) ∧
      (Even n → Nat.card (Quotient (conjSetoid (DihedralGroup n))) =
        2 * n.divisors.card + (n / 2).divisors.card)) ∧
    -- (c)
    (∀ (n : ℕ) [NeZero n],
      (∀ A B : Subgroup (DihedralGroup n), Nat.card A = Nat.card B →
        ∃ g : DihedralGroup n, B = cj g A) ↔ Odd n) ∧
    -- closing remarks
    (∀ (n : ℕ) [NeZero n],
      Nat.card (Quotient (conjSetoid (DihedralGroup n))) ≤ 3 * n.divisors.card ∧
      Nat.card (Subgroup (DihedralGroup n)) = n.divisors.card + ∑ d ∈ n.divisors, d ∧
      (n ≤ 2 → Nat.card (Quotient (conjSetoid (DihedralGroup n))) =
        Nat.card (Subgroup (DihedralGroup n))) ∧
      (3 ≤ n → Nat.card (Quotient (conjSetoid (DihedralGroup n))) <
        Nat.card (Subgroup (DihedralGroup n)))) := by
  have vals : Nat.card (Quotient (conjSetoid (DihedralGroup 1))) = 2 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 2))) = 5 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 3))) = 4 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 4))) = 8 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 5))) = 4 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 6))) = 10 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 7))) = 4 ∧
     Nat.card (Quotient (conjSetoid (DihedralGroup 8))) = 11 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [class_count] <;> decide
  refine ⟨vals, ?_, ?_, fun n _ => same_order_iff n, ?_⟩
  · have e1 : (⊥ : Subgroup (DihedralGroup 4)) = R 4 4 := (R_bot (n := 4)).symm
    have e2 : zpowers (r 2 : DihedralGroup 4) = R 4 2 := rfl
    have e3 : zpowers (r 1 : DihedralGroup 4) = R 4 1 := by unfold Subgroups.R; rw [Nat.cast_one]
    have e4 : (⊤ : Subgroup (DihedralGroup 4)) = H 4 1 0 := (H_top (n := 4)).symm
    have e5 : closure {r 2, sr 0} = H 4 2 0 := rfl
    have e6 : closure {r 2, sr 1} = H 4 2 1 := rfl
    have z : ∀ k : ZMod 4, zpowers (sr k) = H 4 4 k := by
      intro k
      unfold Subgroups.H
      have : (r ((4 : ℕ) : ZMod 4) : DihedralGroup 4) = 1 := by
        rw [ZMod.natCast_self, r_zero]
      rw [this, Subgroup.closure_insert_one, zpowers_eq_closure]
    set L : Fin 8 → Subgroup (DihedralGroup 4) :=
      ![⊥, zpowers (r 2), zpowers (r 1), ⊤, closure {r 2, sr 0}, closure {r 2, sr 1},
        zpowers (sr 0), zpowers (sr 1)] with hL
    have cov : ∀ S : Subgroup (DihedralGroup 4), ∃ i : Fin 8, ∃ g, S = cj g (L i) := by
      intro S
      have self : ∀ i : Fin 8, S = L i → ∃ i : Fin 8, ∃ g, S = cj g (L i) :=
        fun i h => ⟨i, 1, by rw [cj_one]; exact h⟩
      obtain ⟨d, hd, hS⟩ := classify S
      have hle := Nat.le_of_dvd (by norm_num) hd
      have hpos := Nat.pos_of_dvd_of_pos hd (by norm_num : 0 < 4)
      have d124 : d = 1 ∨ d = 2 ∨ d = 4 := by
        interval_cases d <;> omega
      rcases hS with rfl | ⟨k, hk, rfl⟩
      · rcases d124 with rfl | rfl | rfl
        · exact self 2 e3.symm
        · exact self 1 e2.symm
        · exact self 0 e1.symm
      · obtain ⟨g, h | ⟨h2, h⟩⟩ := conj_normalform hd k
        · rcases d124 with rfl | rfl | rfl
          · exact ⟨3, g, h.trans (congrArg (cj g) e4.symm)⟩
          · exact ⟨4, g, h.trans (congrArg (cj g) e5.symm)⟩
          · exact ⟨6, g, h.trans (congrArg (cj g) (z 0).symm)⟩
        · rcases d124 with rfl | rfl | rfl
          · exact absurd h2 (by decide)
          · exact ⟨5, g, h.trans (congrArg (cj g) e6.symm)⟩
          · exact ⟨7, g, h.trans (congrArg (cj g) (z 1).symm)⟩
    have surj : Function.Surjective (fun i : Fin 8 => Quotient.mk (conjSetoid (DihedralGroup 4)) (L i)) := by
      intro q
      induction q using Quotient.inductionOn with
      | h S =>
        obtain ⟨i, g, h⟩ := cov S
        refine ⟨i, Quotient.sound ⟨g, h⟩⟩
    have : Finite (Quotient (conjSetoid (DihedralGroup 4))) := Finite.of_surjective _ surj
    exact (Nat.bijective_iff_surjective_and_card _).mpr ⟨surj, by rw [vals.2.2.2.1]; simp⟩
  · intro n _
    rw [class_count]
    constructor
    · intro h
      have : ¬ 2 ∣ n := fun h2 => (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2)) h
      rw [ite_eq_right this, add_zero]
    · intro h
      rw [ite_eq_left h.two_dvd]
  · intro n _
    have sub := (Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count.certificate n).1
    have le : Nat.card (Quotient (conjSetoid (DihedralGroup n))) ≤ 3 * n.divisors.card := by
      rw [class_count, ← even_divisors]
      have := Finset.card_filter_le n.divisors (2 ∣ ·)
      omega
    refine ⟨le, sub, ?_, ?_⟩
    · intro hn
      have : n = 1 ∨ n = 2 := by have := NeZero.ne n; omega
      rcases this with rfl | rfl
      · rw [vals.1, sub]; decide
      · rw [vals.2.1, sub]; decide
    · intro hn
      let mk : Subgroup (DihedralGroup n) → Quotient (conjSetoid (DihedralGroup n)) :=
        Quotient.mk (conjSetoid _)
      have surj : Function.Surjective mk := Quotient.mk_surjective
      have ni : ¬ Function.Injective mk := by
        intro inj
        have h : H n n 2 = H n n 0 := by
          refine inj (Quotient.sound ⟨r 1, ?_⟩)
          rw [cj_H]
          refine (H_eq (dvd_refl n) _ _).mpr ?_
          rw [show (2 : ZMod n) - 2 * 1 = 0 by ring]
        have h2 := (H_eq (dvd_refl n) _ _).mp h
        rw [map_ofNat, map_zero] at h2
        have h3 : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h2
        rw [ZMod.natCast_eq_zero_iff] at h3
        have := Nat.le_of_dvd two_pos h3
        omega
      have : Finite (Subgroup (DihedralGroup n)) :=
        Finite.of_injective (fun A => (A : Set (DihedralGroup n))) SetLike.coe_injective
      have : Fintype (Subgroup (DihedralGroup n)) := Fintype.ofFinite _
      have : Finite (Quotient (conjSetoid (DihedralGroup n))) := Finite.of_surjective mk surj
      have : Fintype (Quotient (conjSetoid (DihedralGroup n))) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_surjective_not_injective mk surj ni

end Classes

section Klein

local notation "V4" => Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
local notation "C4" => Multiplicative (ZMod 4)

lemma sqV4 : ∀ x : V4, x ^ 2 = 1 := by decide

lemma c4_of_order {G : Type*} [Group G] [Finite G] (hc : Nat.card G = 4) (x : G)
    (hx : orderOf x = 4) : Nonempty (G ≃* C4) := by
  have : IsCyclic G := isCyclic_of_orderOf_eq_card x (hx.trans hc.symm)
  exact ⟨mulEquivOfCyclicCardEq (by rw [hc]; simp)⟩

lemma v4_of_squares {G : Type*} [Group G] (hc : Nat.card G = 4) (h : ∀ x : G, x * x = 1) :
    Nonempty (G ≃* V4) := by
  have nt : Nontrivial G := by
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    exact Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have he : Monoid.exponent G = 2 := by
    rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
    intro g hg
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by rw [pow_two]; exact h g) hg
  have : IsKleinFour G := ⟨hc, he⟩
  have : IsKleinFour V4 := by
    refine ⟨by simp, ?_⟩
    rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
    intro g hg
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (sqV4 g) hg
  exact IsKleinFour.nonempty_mulEquiv

/-- The complex number `i` as a unit. -/
noncomputable def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The quarter turn of the plane. -/
def quarter : Equiv.Perm (ℝ × ℝ) where
  toFun q := (-q.2, q.1)
  invFun q := (q.2, -q.1)
  left_inv q := by simp
  right_inv q := by simp

/-- The reflections in the two axes, which are the diagonals of the rhombus. -/
def flipX : Equiv.Perm (ℝ × ℝ) := (Equiv.refl ℝ).prodCongr (Equiv.neg ℝ)
def flipY : Equiv.Perm (ℝ × ℝ) := (Equiv.neg ℝ).prodCongr (Equiv.refl ℝ)

/-- x.grp.zoo.klein-four-and-elementary-abelian.01.solution -/
theorem which_groups :
    -- (a), (b), (c)
    Nonempty ((ZMod 5)ˣ ≃* C4) ∧ Nonempty ((ZMod 10)ˣ ≃* C4) ∧ Nonempty ((ZMod 12)ˣ ≃* V4) ∧
    -- (d)
    ((zpowers iUnit : Set ℂˣ) = {1, iUnit, -1, -iUnit} ∧ Nonempty (zpowers iUnit ≃* C4)) ∧
    -- (e)
    ((zpowers quarter : Set (Equiv.Perm (ℝ × ℝ))) =
      {1, quarter, quarter ^ 2, quarter ^ 3} ∧ Nonempty (zpowers quarter ≃* C4)) ∧
    -- (f)
    ((closure {flipX, flipY} : Set (Equiv.Perm (ℝ × ℝ))) = {1, flipX, flipY, flipX * flipY} ∧
      (∀ q : ℝ × ℝ, (flipX * flipY) q = (-q.1, -q.2)) ∧
      Nonempty (closure {flipX, flipY} ≃* V4)) := by
  have zp : ∀ {G : Type} [Group G] (x : G), orderOf x = 4 →
      (zpowers x : Set G) = {1, x, x ^ 2, x ^ 3} ∧ Nonempty (zpowers x ≃* C4) := by
    intro G _ x hx
    classical
    have hf : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
    constructor
    · ext y
      rw [SetLike.mem_coe, ← hf.mem_powers_iff_mem_zpowers,
        hf.mem_powers_iff_mem_range_orderOf, hx]
      simp only [Finset.mem_image, Finset.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        interval_cases k <;> simp
      · rintro (h | h | h | h) <;> rw [h]
        exacts [⟨0, by omega, pow_zero x⟩, ⟨1, by omega, pow_one x⟩, ⟨2, by omega, rfl⟩,
          ⟨3, by omega, rfl⟩]
    · have hc : Nat.card (zpowers x) = 4 := by rw [Nat.card_zpowers, hx]
      have : Finite (zpowers x) := Nat.finite_of_card_ne_zero (by omega)
      exact c4_of_order hc ⟨x, mem_zpowers x⟩ (by rw [Subgroup.orderOf_mk]; exact hx)
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o4 : ∀ {G : Type} [Monoid G] (x : G), x ^ 2 ≠ 1 → x ^ 4 = 1 → orderOf x = 4 := by
    intro G _ x h2 h4
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine c4_of_order (by rw [Nat.card_eq_fintype_card]; decide)
      (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)) (o4 _ (by decide) (by decide))
  · refine c4_of_order (by rw [Nat.card_eq_fintype_card]; decide)
      (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 10)) (o4 _ (by decide) (by decide))
  · exact v4_of_squares (by rw [Nat.card_eq_fintype_card]; decide) (by decide)
  · have i2 : iUnit ^ 2 = -1 := by ext; simp [iUnit]
    have i3 : iUnit ^ 3 = -iUnit := by rw [pow_succ, i2, neg_one_mul]
    have hi : orderOf iUnit = 4 := by
      refine o4 _ ?_ ?_
      · rw [i2]
        intro h
        have := congrArg (fun u : ℂˣ => (u : ℂ).re) h
        norm_num at this
      · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, i2, neg_one_sq]
    have := zp iUnit hi
    rwa [i2, i3] at this
  · refine zp quarter (o4 _ ?_ ?_)
    · intro h
      have := congrArg (fun f : Equiv.Perm (ℝ × ℝ) => (f (1, 0)).1) h
      simp [pow_two, quarter] at this
      norm_num at this
    · ext q <;> simp [pow_succ, quarter]
  · have hx : flipX * flipX = 1 := by
      ext q <;> simp [flipX]
    have hy : flipY * flipY = 1 := by
      ext q <;> simp [flipY]
    have hxy : flipY * flipX = flipX * flipY := by
      ext q <;> simp [flipX, flipY]
    have hm : ∀ q : ℝ × ℝ, (flipX * flipY) q = (-q.1, -q.2) := fun q => by
      rfl
    have h1 : flipX ≠ 1 := fun h => by
      have := congrArg (fun f : Equiv.Perm (ℝ × ℝ) => (f (0, 1)).2) h
      simp [flipX] at this
      norm_num at this
    have h2 : flipY ≠ 1 := fun h => by
      have := congrArg (fun f : Equiv.Perm (ℝ × ℝ) => (f (1, 0)).1) h
      simp [flipY] at this
      norm_num at this
    have h3 : flipX ≠ flipY := fun h => by
      have := congrArg (fun f : Equiv.Perm (ℝ × ℝ) => (f (1, 0)).1) h
      simp [flipX, flipY] at this
      norm_num at this
    have h4 : flipX * flipY ≠ 1 := fun h => h3 (by
      have := congrArg (· * flipY) h
      simpa [mul_assoc, hy] using this)
    have h5 : flipX ≠ flipX * flipY := fun h => h2 (left_eq_mul.mp h)
    have h6 : flipY ≠ flipX * flipY := fun h => h1 (right_eq_mul.mp h)
    let K : Subgroup (Equiv.Perm (ℝ × ℝ)) :=
      { carrier := {1, flipX, flipY, flipX * flipY}
        one_mem' := Or.inl rfl
        mul_mem' := by
          have a1 : ∀ z : Equiv.Perm (ℝ × ℝ), flipX * (flipX * z) = z := fun z => by
            rw [← mul_assoc, hx, one_mul]
          have a2 : ∀ z : Equiv.Perm (ℝ × ℝ), flipY * (flipY * z) = z := fun z => by
            rw [← mul_assoc, hy, one_mul]
          have a3 : ∀ z : Equiv.Perm (ℝ × ℝ), flipY * (flipX * z) = flipX * (flipY * z) :=
            fun z => by rw [← mul_assoc, hxy, mul_assoc]
          rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
            simp [mul_assoc, hx, hy, hxy, a1, a3]
        inv_mem' := by
          have ix : flipX⁻¹ = flipX := inv_eq_of_mul_eq_one_right hx
          have iy : flipY⁻¹ = flipY := inv_eq_of_mul_eq_one_right hy
          rintro a (rfl | rfl | rfl | rfl) <;> simp [mul_inv_rev, ix, iy, hxy] }
    have hK : closure {flipX, flipY} = K := by
      refine le_antisymm ((closure_le _).mpr ?_) ?_
      · rintro z (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have mx : flipX ∈ closure {flipX, flipY} := subset_closure (Set.mem_insert _ _)
        have my : flipY ∈ closure {flipX, flipY} :=
          subset_closure (Set.mem_insert_of_mem _ rfl)
        rintro z (rfl | rfl | rfl | rfl)
        exacts [one_mem _, mx, my, mul_mem mx my]
    refine ⟨by rw [hK]; rfl, hm, ?_⟩
    rw [hK]
    refine v4_of_squares ?_ ?_
    · show Nat.card ({1, flipX, flipY, flipX * flipY} : Set (Equiv.Perm (ℝ × ℝ))) = 4
      rw [Nat.card_coe_set_eq]
      rw [Set.ncard_insert_of_notMem (by simp [h1.symm, h2.symm, h4.symm]),
        Set.ncard_insert_of_notMem (by simp [h3, h5]), Set.ncard_pair h6]
    · rintro ⟨z, (rfl | rfl | rfl | rfl)⟩ <;> apply Subtype.ext
      · exact one_mul 1
      · exact hx
      · exact hy
      · show flipX * flipY * (flipX * flipY) = 1
        rw [mul_assoc, ← mul_assoc flipY, hxy, mul_assoc, hy, mul_one, hx]

/-- x.grp.zoo.klein-four-and-elementary-abelian.02.solution -/
theorem subgroups_of_ZpZp (p : ℕ) [Fact p.Prime] :
    (∀ H : AddSubgroup (ZMod p × ZMod p), Nat.card H = 1 ∨ Nat.card H = p ∨ Nat.card H = p ^ 2) ∧
    Nat.card {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = 1} = 1 ∧
    Nat.card {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} = p + 1 ∧
    Nat.card {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p ^ 2} = 1 ∧
    (∀ H : AddSubgroup (ZMod p × ZMod p), Nat.card H = p ↔
      H = AddSubgroup.zmultiples (0, 1) ∨ ∃ m : ZMod p, H = AddSubgroup.zmultiples (1, m)) := by
  have hp : p.Prime := Fact.out
  have tot : Nat.card (ZMod p × ZMod p) = p ^ 2 := by rw [Nat.card_prod, Nat.card_zmod, pow_two]
  have orders : ∀ H : AddSubgroup (ZMod p × ZMod p),
      Nat.card H = 1 ∨ Nat.card H = p ∨ Nat.card H = p ^ 2 := by
    intro H
    have := H.card_addSubgroup_dvd_card
    rw [tot, Nat.dvd_prime_pow hp] at this
    obtain ⟨k, hk, h⟩ := this
    interval_cases k <;> simp [h]
  have ord : ∀ x : ZMod p × ZMod p, x ≠ 0 → Nat.card (AddSubgroup.zmultiples x) = p := by
    intro x hx
    rw [Nat.card_zmultiples]
    refine addOrderOf_eq_prime ?_ hx
    ext <;> simp
  let F : Option (ZMod p) → AddSubgroup (ZMod p × ZMod p) :=
    fun o => AddSubgroup.zmultiples (o.elim (0, 1) (fun m => (1, m)))
  have nz : ∀ o : Option (ZMod p), o.elim ((0, 1) : ZMod p × ZMod p) (fun m => (1, m)) ≠ 0 := by
    intro o h
    cases o with
    | none => exact one_ne_zero (congrArg Prod.snd h)
    | some m => exact one_ne_zero (congrArg Prod.fst h)
  have Fc : ∀ o, Nat.card (F o) = p := fun o => ord _ (nz o)
  have eq_of : ∀ (x : ZMod p × ZMod p) (H : AddSubgroup (ZMod p × ZMod p)),
      x ≠ 0 → x ∈ H → Nat.card H = p → AddSubgroup.zmultiples x = H := by
    intro x H hx hm hc
    refine AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hm) ?_
    rw [hc, ord x hx]
  have surj : ∀ H : AddSubgroup (ZMod p × ZMod p), Nat.card H = p → ∃ o, F o = H := by
    intro H hc
    have hb : H ≠ ⊥ := by
      intro h
      rw [h, AddSubgroup.card_bot] at hc
      exact hp.ne_one hc.symm
    obtain ⟨x, hx, hx0⟩ := H.bot_or_exists_ne_zero.resolve_left hb
    by_cases ha : x.1 = 0
    · refine ⟨none, eq_of _ H (nz none) ?_ hc⟩
      have h2 : x.2 ≠ 0 := fun h => hx0 (Prod.ext ha h)
      have := H.nsmul_mem hx (x.2⁻¹).val
      have e : (x.2⁻¹).val • x = ((0, 1) : ZMod p × ZMod p) := by
        ext
        · simp [ha]
        · simp [h2]
      rwa [e] at this
    · refine ⟨some (x.1⁻¹ * x.2), eq_of _ H (nz _) ?_ hc⟩
      have := H.nsmul_mem hx (x.1⁻¹).val
      have e : (x.1⁻¹).val • x = ((1, x.1⁻¹ * x.2) : ZMod p × ZMod p) := by
        ext
        · simp [ha]
        · simp
      rwa [e] at this
  have inj : Function.Injective F := by
    intro a b h
    have m : a.elim ((0, 1) : ZMod p × ZMod p) (fun m => (1, m)) ∈ F b :=
      h ▸ AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp m
    have k1 := congrArg Prod.fst hk
    have k2 := congrArg Prod.snd hk
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        simp at k1 k2
        rw [k1, zero_mul] at k2
        exact absurd k2 zero_ne_one
    | some a =>
      cases b with
      | none => simp at k1
      | some b =>
        simp at k1 k2
        rw [k1, one_mul] at k2
        rw [k2]
  have iffp : ∀ H : AddSubgroup (ZMod p × ZMod p), Nat.card H = p ↔ ∃ o, F o = H :=
    fun H => ⟨surj H, fun ⟨o, h⟩ => h ▸ Fc o⟩
  refine ⟨orders, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊥, AddSubgroup.card_bot⟩, fun H => Subtype.ext (AddSubgroup.card_eq_one.mp H.2)⟩
  · let G : Option (ZMod p) → {H : AddSubgroup (ZMod p × ZMod p) // Nat.card H = p} :=
      fun o => ⟨F o, Fc o⟩
    have : Function.Bijective G := by
      refine ⟨fun a b h => inj (congrArg Subtype.val h), ?_⟩
      rintro ⟨H, hH⟩
      obtain ⟨o, h⟩ := surj H hH
      exact ⟨o, Subtype.ext h⟩
    rw [← Nat.card_congr (Equiv.ofBijective G this), Finite.card_option, Nat.card_zmod]
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨⊤, by rw [AddSubgroup.card_top, tot]⟩, fun H => Subtype.ext ?_⟩
    exact AddSubgroup.eq_top_of_card_eq _ (H.2.trans tot.symm)
  · intro H
    rw [iffp]
    constructor
    · rintro ⟨_ | m, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, rfl⟩
    · rintro (rfl | ⟨m, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some m, rfl⟩

/-- x.grp.zoo.klein-four-and-elementary-abelian.02.solution (the list for `p = 3`) -/
theorem subgroups_order_three (H : AddSubgroup (ZMod 3 × ZMod 3)) :
    Nat.card H = 3 ↔ H = AddSubgroup.zmultiples (1, 0) ∨ H = AddSubgroup.zmultiples (1, 1) ∨
      H = AddSubgroup.zmultiples (1, 2) ∨ H = AddSubgroup.zmultiples (0, 1) := by
  have h3 : ∀ m : ZMod 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [(subgroups_of_ZpZp 3).2.2.2.2 H]
  constructor
  · rintro (h | ⟨m, h⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · rcases h3 m with rfl | rfl | rfl
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  · rintro (h | h | h | h)
    exacts [Or.inr ⟨_, h⟩, Or.inr ⟨_, h⟩, Or.inr ⟨_, h⟩, Or.inl h]

/-- x.grp.zoo.klein-four-and-elementary-abelian.03.solution -/
theorem klein_lattice (V : Type*) [Group V] [IsKleinFour V] (a b : V) (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) :
    (∀ g : V, g = 1 ∨ g = a ∨ g = b ∨ g = a * b) ∧
    ((⊥ : Subgroup V) : Set V) = {1} ∧
    (zpowers a : Set V) = {1, a} ∧ (zpowers b : Set V) = {1, b} ∧
    (zpowers (a * b) : Set V) = {1, a * b} ∧ ((⊤ : Subgroup V) : Set V) = Set.univ ∧
    (∀ H : Subgroup V, H = ⊥ ∨ H = zpowers a ∨ H = zpowers b ∨ H = zpowers (a * b) ∨ H = ⊤) ∧
    [(⊥ : Subgroup V), zpowers a, zpowers b, zpowers (a * b), ⊤].Nodup ∧
    (∀ H K : Subgroup V, H ⋖ K ↔
      (H = ⊥ ∧ (K = zpowers a ∨ K = zpowers b ∨ K = zpowers (a * b))) ∨
      (K = ⊤ ∧ (H = zpowers a ∨ H = zpowers b ∨ H = zpowers (a * b)))) := by
  have sq : ∀ x : V, x * x = 1 := fun x => by
    have := Monoid.pow_exponent_eq_one x
    rwa [IsKleinFour.exponent_two, pow_two] at this
  have hab1 : a * b ≠ 1 := fun h => hab (by
    have := congrArg (· * b) h
    simpa [mul_assoc, sq] using this)
  have haab : a ≠ a * b := fun h => hb (left_eq_mul.mp h)
  have hbab : b ≠ a * b := fun h => ha (right_eq_mul.mp h)
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [IsKleinFour.card_four]; omega)
  have all : ∀ g : V, g = 1 ∨ g = a ∨ g = b ∨ g = a * b := by
    intro g
    have h : ({1, a, b, a * b} : Set V) = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, IsKleinFour.card_four,
        Set.ncard_insert_of_notMem (by simp [ha.symm, hb.symm, hab1.symm]),
        Set.ncard_insert_of_notMem (by simp [hab, haab]), Set.ncard_pair hbab]
    have := Set.mem_univ g
    rwa [← h] at this
  have zp : ∀ x : V, x ≠ 1 → (zpowers x : Set V) = {1, x} := by
    intro x hx
    let K : Subgroup V :=
      { carrier := {1, x}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro u v (rfl | rfl) (rfl | rfl) <;> simp [sq]
        inv_mem' := by
          rintro u (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right (sq _)] }
    have : zpowers x = K := by
      refine le_antisymm (zpowers_le.mpr (Or.inr rfl)) ?_
      rintro y (rfl | rfl)
      exacts [one_mem _, mem_zpowers _]
    rw [this]; rfl
  have memz : ∀ x : V, x ≠ 1 → ∀ y, y ∈ zpowers x ↔ y = 1 ∨ y = x := by
    intro x hx y
    rw [← SetLike.mem_coe, zp x hx]; rfl
  have nb : ∀ x : V, x ≠ 1 → (⊥ : Subgroup V) < zpowers x := fun x hx =>
    bot_lt_iff_ne_bot.mpr (by simpa using hx)
  have two : ∀ H : Subgroup V, a ∈ H → b ∈ H → H = ⊤ := by
    intro H h1 h2
    refine eq_top_iff.mpr fun g _ => ?_
    rcases all g with rfl | rfl | rfl | rfl
    exacts [one_mem _, h1, h2, mul_mem h1 h2]
  have key : ∀ H : Subgroup V, ∀ x y : V, x ≠ y → (x = a ∨ x = b ∨ x = a * b) →
      (y = a ∨ y = b ∨ y = a * b) → x ∈ H → y ∈ H → H = ⊤ := by
    intro H x y hxy hx hy mx my
    have c1 : a * (a * b) = b := by rw [← mul_assoc, sq, one_mul]
    have c2 : a * b * b = a := by rw [mul_assoc, sq, mul_one]
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx] at mx hxy <;>
      rw [hy] at my hxy
    all_goals first
      | exact absurd rfl hxy
      | exact two H mx my
      | exact two H my mx
      | exact two H mx (c1 ▸ mul_mem mx my)
      | exact two H my (c1 ▸ mul_mem my mx)
      | exact two H (c2 ▸ mul_mem mx my) my
      | exact two H (c2 ▸ mul_mem my mx) mx
  have cls : ∀ H : Subgroup V,
      H = ⊥ ∨ H = zpowers a ∨ H = zpowers b ∨ H = zpowers (a * b) ∨ H = ⊤ := by
    intro H
    by_cases hH : H = ⊥
    · exact Or.inl hH
    obtain ⟨x, mx, hx⟩ := H.bot_or_exists_ne_one.resolve_left hH
    have hx' : x = a ∨ x = b ∨ x = a * b := (all x).resolve_left hx
    by_cases h2 : ∃ y ∈ H, y ≠ 1 ∧ y ≠ x
    · obtain ⟨y, my, hy, hyx⟩ := h2
      exact Or.inr (Or.inr (Or.inr (Or.inr
        (key H x y hyx.symm hx' ((all y).resolve_left hy) mx my))))
    have e : H = zpowers x := by
      refine le_antisymm (fun y my => ?_) (zpowers_le.mpr mx)
      rw [memz x hx]
      by_contra hc
      rw [not_or] at hc
      exact h2 ⟨y, my, hc.1, hc.2⟩
    rcases hx' with h | h | h <;> rw [h] at e
    exacts [Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e)), Or.inr (Or.inr (Or.inr (Or.inl e)))]
  have nt : ∀ x : V, x ≠ 1 → (x = a ∨ x = b ∨ x = a * b) → zpowers x ≠ ⊤ := by
    intro x hx hx' h
    have m : ∀ y : V, y = 1 ∨ y = x := fun y => (memz x hx y).mp (h ▸ mem_top y)
    have h1 := (m a).resolve_left ha
    have h2 := (m b).resolve_left hb
    exact hab (h1.trans h2.symm)
  have ne : ∀ x y : V, x ≠ 1 → x ≠ y → zpowers x ≠ zpowers y := by
    intro x y hx hxy h
    have : x ∈ zpowers y := h ▸ mem_zpowers x
    by_cases hy : y = 1
    · subst hy
      rw [zpowers_one_eq_bot, mem_bot] at this
      exact hx this
    · rcases (memz y hy x).mp this with h | h
      exacts [hx h, hxy h]
  have p3 : ∀ H : Subgroup V, (H = zpowers a ∨ H = zpowers b ∨ H = zpowers (a * b)) →
      ∃ x : V, x ≠ 1 ∧ (x = a ∨ x = b ∨ x = a * b) ∧ H = zpowers x := by
    rintro H (h | h | h)
    exacts [⟨a, ha, Or.inl rfl, h⟩, ⟨b, hb, Or.inr (Or.inl rfl), h⟩,
      ⟨a * b, hab1, Or.inr (Or.inr rfl), h⟩]
  have mid : ∀ H : Subgroup V, H ≠ ⊥ → H ≠ ⊤ →
      (H = zpowers a ∨ H = zpowers b ∨ H = zpowers (a * b)) := by
    intro H h1 h2
    rcases cls H with h | h | h | h | h
    exacts [absurd h h1, Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), absurd h h2]
  have small : ∀ x : V, x ≠ 1 → ∀ H : Subgroup V, H < zpowers x → H = ⊥ := by
    intro x hx H h
    refine (Subgroup.eq_bot_iff_forall _).mpr fun y my => ?_
    rcases (memz x hx y).mp (h.le my) with rfl | rfl
    · rfl
    · exact absurd (le_antisymm h.le (zpowers_le.mpr my)) h.ne
  have big : ∀ x : V, x ≠ 1 → (x = a ∨ x = b ∨ x = a * b) → ∀ K : Subgroup V,
      zpowers x < K → K = ⊤ := by
    intro x hx hx' K h
    obtain ⟨y, my, hy⟩ := SetLike.exists_of_lt h
    rw [memz x hx, not_or] at hy
    exact key K x y (Ne.symm hy.2) hx' ((all y).resolve_left hy.1) (h.le (mem_zpowers x)) my
  have bt : (⊥ : Subgroup V) ≠ ⊤ := fun h => ha (by
    have : a ∈ (⊥ : Subgroup V) := h ▸ mem_top a
    exact mem_bot.mp this)
  have nbot : ∀ x : V, x ≠ 1 → zpowers x ≠ ⊥ := fun x hx => (nb x hx).ne'
  refine ⟨all, Subgroup.coe_bot, zp a ha, zp b hb, zp _ hab1, Subgroup.coe_top, cls, ?_, ?_⟩
  · have t := nt
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨(nbot a ha).symm, (nbot b hb).symm, (nbot _ hab1).symm, bt⟩,
      ⟨ne a b ha hab, ne a _ ha haab, t a ha (Or.inl rfl)⟩,
      ⟨ne b _ hb hbab, t b hb (Or.inr (Or.inl rfl))⟩, t _ hab1 (Or.inr (Or.inr rfl))⟩
  · intro H K
    constructor
    · intro h
      by_cases h1 : H = ⊥
      · left
        refine ⟨h1, ?_⟩
        subst h1
        refine mid K h.lt.ne' fun hK => ?_
        subst hK
        exact h.2 (nb a ha) (lt_of_le_of_ne le_top (nt a ha (Or.inl rfl)))
      · right
        have h2 : H ≠ ⊤ := fun e => by
          subst e
          exact not_top_lt h.lt
        have m := mid H h1 h2
        obtain ⟨x, hx, hx', e⟩ := p3 H m
        exact ⟨big x hx hx' K (e ▸ h.lt), m⟩
    · rintro (⟨rfl, m⟩ | ⟨rfl, m⟩)
      · obtain ⟨x, hx, _, rfl⟩ := p3 K m
        exact ⟨nb x hx, fun L h1 h2 => h1.ne' (small x hx L h2)⟩
      · obtain ⟨x, hx, hx', rfl⟩ := p3 H m
        exact ⟨lt_of_le_of_ne le_top (nt x hx hx'), fun L h1 h2 => h2.ne (big x hx hx' L h1)⟩

lemma quotient_exponent (p : ℕ) [Fact p.Prime] (E : Type*) [CommGroup E]
    (h : ∀ x : E, x ^ p = 1) (N : Subgroup E) :
    (∀ x y : E ⧸ N, x * y = y * x) ∧ ∀ x : E ⧸ N, x ≠ 1 → orderOf x = p := by
  refine ⟨fun x y => mul_comm x y, fun x hx => orderOf_eq_prime ?_ hx⟩
  induction x using QuotientGroup.induction_on with
  | H z => rw [← QuotientGroup.mk_pow, h, QuotientGroup.mk_one]

/-- x.grp.zoo.klein-four-and-elementary-abelian.04.solution -/
theorem true_or_false :
    -- (a) true
    (∀ (G : Type*) [Group G], Nat.card G = 4 → ∀ x y : G, x * y = y * x) ∧
    -- (b) false
    (¬ ∃ H : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      Nonempty (H ≃* C4)) ∧
    -- (c) false
    (¬ ∃ p : ℕ, p.Prime ∧ ∀ x : Multiplicative (ZMod 2) × C4, x ≠ 1 → orderOf x = p) ∧
    -- (d) true
    (∀ N : Subgroup V4, N.Normal ∧ ∀ [N.Normal],
      (∀ x y : V4 ⧸ N, x * y = y * x) ∧ (∀ x : V4 ⧸ N, x ≠ 1 → orderOf x = 2) ∧
      (N = ⊥ → Nonempty (V4 ⧸ N ≃* V4)) ∧
      (Nat.card N = 2 → Nonempty (V4 ⧸ N ≃* Multiplicative (ZMod 2))) ∧
      (N = ⊤ → Subsingleton (V4 ⧸ N))) ∧
    -- quotients of elementary abelian groups in general
    (∀ (p : ℕ) [Fact p.Prime] (E : Type*) [CommGroup E], (∀ x : E, x ^ p = 1) →
      ∀ N : Subgroup E, (∀ x y : E ⧸ N, x * y = y * x) ∧
        ∀ x : E ⧸ N, x ≠ 1 → orderOf x = p) := by
  refine ⟨?_, ?_, ?_, ?_, fun p _ E _ h N => quotient_exponent p E h N⟩
  · intro G _ h x y
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h]; rfl)
    exact mul_comm' x y
  · rintro ⟨H, ⟨e⟩⟩
    have sq : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
        x * x = 1 := by decide
    have h1 : e.symm (Multiplicative.ofAdd (1 : ZMod 4)) *
        e.symm (Multiplicative.ofAdd (1 : ZMod 4)) = 1 := Subtype.ext (sq _)
    have h2 := congrArg e h1
    rw [map_mul, e.apply_symm_apply, map_one e] at h2
    exact absurd h2 (by decide)
  · rintro ⟨p, hp, h⟩
    have h1 := h (Multiplicative.ofAdd 1, 1) (by decide)
    have h2 := h (1, Multiplicative.ofAdd 1) (by decide)
    have o1 : orderOf ((Multiplicative.ofAdd 1, 1) : Multiplicative (ZMod 2) × C4) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have o2 : orderOf ((1, Multiplicative.ofAdd 1) : Multiplicative (ZMod 2) × C4) = 4 :=
      orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    omega
  · intro N
    refine ⟨inferInstance, fun {_} => ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have g := quotient_exponent 2 V4 sqV4 N
    have card : Nat.card (V4 ⧸ N) * Nat.card N = 4 := by
      rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup]; simp
    refine ⟨g.1, g.2, ?_, ?_, ?_⟩
    · intro h
      exact ⟨(QuotientGroup.quotientMulEquivOfEq h).trans QuotientGroup.quotientBot⟩
    · intro h
      have hc : Nat.card (V4 ⧸ N) = 2 := by rw [h] at card; omega
      have : IsCyclic (V4 ⧸ N) := isCyclic_of_prime_card hc
      exact ⟨mulEquivOfCyclicCardEq (by rw [hc]; simp)⟩
    · intro h
      subst h
      exact QuotientGroup.subsingleton_quotient_top

/-- If three subgroups of order `4` cover a group of order `8` and contain a normal subgroup of
order `2`, they are the preimages of the subgroups of order `2` of the quotient. -/
lemma preimages {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 8) (N A B C : Subgroup G)
    [N.Normal] (hN : Nat.card N = 2) (hA : Nat.card A = 4) (hB : Nat.card B = 4)
    (hC : Nat.card C = 4) (nA : N ≤ A) (nB : N ≤ B) (nC : N ≤ C)
    (cov : ∀ g : G, g ∈ A ∨ g ∈ B ∨ g ∈ C) (Q : Subgroup (G ⧸ N)) :
    Nat.card Q = 2 ↔ Q.comap (QuotientGroup.mk' N) = A ∨ Q.comap (QuotientGroup.mk' N) = B ∨
      Q.comap (QuotientGroup.mk' N) = C := by
  have cq : Nat.card (G ⧸ N) = 4 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [hG, hN] at this; omega
  have fs : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective _
  have hc : Nat.card (Q.comap (QuotientGroup.mk' N)) = 2 * Nat.card Q := by
    have h1 := (Q.comap (QuotientGroup.mk' N)).index_mul_card
    have h2 := Q.index_mul_card
    rw [Subgroup.index_comap_of_surjective Q fs, hG] at h1
    rw [cq] at h2
    have : 0 < Q.index := Nat.pos_of_ne_zero (fun h => by rw [h] at h2; omega)
    refine Nat.eq_of_mul_eq_mul_left this ?_
    rw [h1, mul_left_comm, h2]
    norm_num
  have le : N ≤ Q.comap (QuotientGroup.mk' N) := by
    intro x hx
    rw [Subgroup.mem_comap, show QuotientGroup.mk' N x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  constructor
  · intro h
    set K := Q.comap (QuotientGroup.mk' N) with hK
    have hK4 : Nat.card K = 4 := by omega
    have : ∃ x ∈ K, x ∉ N := by
      by_contra h'
      have : K ≤ N := fun x hx => by
        by_contra hn; exact h' ⟨x, hx, hn⟩
      have := card_dvd_of_le this
      rw [hK4, hN] at this
      exact absurd this (by decide)
    obtain ⟨x, hx, hxN⟩ := this
    have det : ∀ M : Subgroup G, N ≤ M → x ∈ M → Nat.card M = 4 → N ⊔ zpowers x = M := by
      intro M h1 h2 h3
      have hle : N ⊔ zpowers x ≤ M := sup_le h1 (zpowers_le.mpr h2)
      refine Subgroup.eq_of_le_of_card_ge hle ?_
      have d1 := card_dvd_of_le hle
      have d2 := card_dvd_of_le (le_sup_left : N ≤ N ⊔ zpowers x)
      rw [h3] at d1 ⊢
      rw [hN] at d2
      have ne : Nat.card (N ⊔ zpowers x : Subgroup G) ≠ 2 := by
        intro h2'
        have : N = N ⊔ zpowers x := Subgroup.eq_of_le_of_card_ge le_sup_left (by omega)
        exact hxN (this.symm ▸ (le_sup_right : zpowers x ≤ N ⊔ zpowers x) (mem_zpowers x))
      obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show Nat.card (N ⊔ zpowers x : Subgroup G) ∣ 2 ^ 2 by simpa using d1)
      interval_cases k <;> omega
    have eK := det K le hx hK4
    rcases cov x with m | m | m
    · exact Or.inl (eK.symm.trans (det A nA m hA))
    · exact Or.inr (Or.inl (eK.symm.trans (det B nB m hB)))
    · exact Or.inr (Or.inr (eK.symm.trans (det C nC m hC)))
  · intro h
    have : Nat.card (Q.comap (QuotientGroup.mk' N)) = 4 := by
      rcases h with h | h | h <;> rw [h] <;> assumption
    omega

/-- x.grp.zoo.klein-four-and-elementary-abelian.05.solution -/
theorem union_of_three :
    -- D4
    (¬ ∀ x y : DihedralGroup 4, x * y = y * x) ∧
    (∃ A B C : Subgroup (DihedralGroup 4),
      (A : Set (DihedralGroup 4)) = {1, r 1, r 2, r 3} ∧
      (B : Set (DihedralGroup 4)) = {1, r 2, sr 0, sr 2} ∧
      (C : Set (DihedralGroup 4)) = {1, r 2, sr 3, sr 1} ∧
      A ≠ ⊤ ∧ B ≠ ⊤ ∧ C ≠ ⊤ ∧
      (∀ g, g ∈ A ∨ g ∈ B ∨ g ∈ C) ∧
      -- the pattern: preimages of the three subgroups of order 2 of the quotient
      ∃ _ : (zpowers (r 2 : DihedralGroup 4)).Normal,
        Nat.card (zpowers (r 2 : DihedralGroup 4)) = 2 ∧
        IsKleinFour (DihedralGroup 4 ⧸ zpowers (r 2 : DihedralGroup 4)) ∧
        (∀ K : Subgroup (DihedralGroup 4),
          zpowers (r 2 : DihedralGroup 4) ≤ K → Nat.card K = 4 → K = A ∨ K = B ∨ K = C) ∧
        (∀ Q : Subgroup (DihedralGroup 4 ⧸ zpowers (r 2 : DihedralGroup 4)), Nat.card Q = 2 ↔
          Q.comap (QuotientGroup.mk' _) = A ∨ Q.comap (QuotientGroup.mk' _) = B ∨
          Q.comap (QuotientGroup.mk' _) = C)) ∧
    -- Q8
    ((¬ ∀ x y : QuaternionGroup 2, x * y = y * x) ∧
      (∃ _ : (zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)).Normal,
        Nat.card (zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)) = 2 ∧
        IsKleinFour (QuaternionGroup 2 ⧸ zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)) ∧
        ∀ Q : Subgroup (QuaternionGroup 2 ⧸ zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)),
          Nat.card Q = 2 ↔
          Q.comap (QuotientGroup.mk' _) = zpowers (QuaternionGroup.a 1) ∨
          Q.comap (QuotientGroup.mk' _) = zpowers (QuaternionGroup.xa 0) ∨
          Q.comap (QuotientGroup.mk' _) =
            zpowers (QuaternionGroup.a 1 * QuaternionGroup.xa 0)) ∧
      (zpowers (QuaternionGroup.a 1 : QuaternionGroup 2) ≠ ⊤ ∧
      zpowers (QuaternionGroup.xa 0 : QuaternionGroup 2) ≠ ⊤ ∧
      zpowers (QuaternionGroup.a 1 * QuaternionGroup.xa 0 : QuaternionGroup 2) ≠ ⊤) ∧
      ∀ g : QuaternionGroup 2, g ∈ zpowers (QuaternionGroup.a 1) ∨
        g ∈ zpowers (QuaternionGroup.xa 0) ∨
        g ∈ zpowers (QuaternionGroup.a 1 * QuaternionGroup.xa 0)) ∧
    -- C8
    (Nat.card (Multiplicative (ZMod 8)) = 8 ∧
      ∀ S : Set (Subgroup (Multiplicative (ZMod 8))), (∀ H ∈ S, H ≠ ⊤) →
        ∃ g, ∀ H ∈ S, g ∉ H) := by
  let mkS : (s : Finset (DihedralGroup 4)) → (1 ∈ s) → (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) →
      (∀ x ∈ s, x⁻¹ ∈ s) → Subgroup (DihedralGroup 4) := fun s h1 hm hi =>
    { carrier := s
      one_mem' := h1
      mul_mem' := fun a b => hm _ a _ b
      inv_mem' := fun a => hi _ a }
  let A := mkS {1, r 1, r 2, r 3} (by decide) (by decide) (by decide)
  let B := mkS {1, r 2, sr 0, sr 2} (by decide) (by decide) (by decide)
  let C := mkS {1, r 2, sr 3, sr 1} (by decide) (by decide) (by decide)
  have mA : ∀ g, g ∈ A ↔ g ∈ ({1, r 1, r 2, r 3} : Finset (DihedralGroup 4)) := fun _ => Iff.rfl
  have mB : ∀ g, g ∈ B ↔ g ∈ ({1, r 2, sr 0, sr 2} : Finset (DihedralGroup 4)) := fun _ => Iff.rfl
  have mC : ∀ g, g ∈ C ↔ g ∈ ({1, r 2, sr 3, sr 1} : Finset (DihedralGroup 4)) := fun _ => Iff.rfl
  refine ⟨by decide, ⟨A, B, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show ((_ : Finset (DihedralGroup 4)) : Set (DihedralGroup 4)) = _
    simp
  · show ((_ : Finset (DihedralGroup 4)) : Set (DihedralGroup 4)) = _
    simp
  · show ((_ : Finset (DihedralGroup 4)) : Set (DihedralGroup 4)) = _
    simp
  · intro h
    have : (sr 0 : DihedralGroup 4) ∈ A := h ▸ mem_top _
    rw [mA] at this; revert this; decide
  · intro h
    have : (r 1 : DihedralGroup 4) ∈ B := h ▸ mem_top _
    rw [mB] at this; revert this; decide
  · intro h
    have : (r 1 : DihedralGroup 4) ∈ C := h ▸ mem_top _
    rw [mC] at this; revert this; decide
  · intro g
    rw [mA, mB, mC]; revert g; decide
  · have hN : ∀ g : DihedralGroup 4, g ∈ zpowers (r 2 : DihedralGroup 4) ↔ g = 1 ∨ g = r 2 := by
      intro g
      have hf : IsOfFinOrder (r 2 : DihedralGroup 4) := isOfFinOrder_of_finite _
      have ho : orderOf (r 2 : DihedralGroup 4) = 2 :=
        orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) (by decide) (by decide)
      rw [← hf.mem_powers_iff_mem_zpowers, hf.mem_powers_iff_mem_range_orderOf, ho]
      simp [Finset.range_add_one, or_comm]
    have nN : (zpowers (r 2 : DihedralGroup 4)).Normal := by
      constructor
      intro x hx g
      rw [hN] at hx ⊢
      rcases hx with rfl | rfl
      · left; simp
      · right; revert g; decide
    have cN : Nat.card (zpowers (r 2 : DihedralGroup 4)) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) (by decide) (by decide)
    refine ⟨nN, cN, ?_⟩
    have cq : Nat.card (DihedralGroup 4 ⧸ zpowers (r 2 : DihedralGroup 4)) = 4 := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup (zpowers (r 2 : DihedralGroup 4))
      rw [cN, DihedralGroup.nat_card] at this
      omega
    have kq : IsKleinFour (DihedralGroup 4 ⧸ zpowers (r 2 : DihedralGroup 4)) := by
      refine ⟨cq, ?_⟩
      have : Nontrivial (DihedralGroup 4 ⧸ zpowers (r 2 : DihedralGroup 4)) :=
        Finite.one_lt_card_iff_nontrivial.mp (by omega)
      rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
      intro q hq
      refine orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) ?_ hq
      induction q using QuotientGroup.induction_on with
      | H z =>
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hN]
        clear hq
        revert z; decide
    have card4 : ∀ (s : Finset (DihedralGroup 4)) (K : Subgroup (DihedralGroup 4)),
        (∀ g, g ∈ K ↔ g ∈ s) → Nat.card K = s.card := by
      intro s K h
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight h)
    have above : ∀ K : Subgroup (DihedralGroup 4),
        zpowers (r 2 : DihedralGroup 4) ≤ K → Nat.card K = 4 → K = A ∨ K = B ∨ K = C := by
      intro K hK hc
      have r2 : (r 2 : DihedralGroup 4) ∈ K := hK (mem_zpowers _)
      have : ∃ x ∈ K, x ≠ 1 ∧ x ≠ r 2 := by
        by_contra h
        have : K ≤ zpowers (r 2 : DihedralGroup 4) := by
          intro x hx
          rw [hN]
          by_contra h'
          rw [not_or] at h'
          exact h ⟨x, hx, h'.1, h'.2⟩
        have := card_dvd_of_le this
        rw [hc, cN] at this
        exact absurd this (by decide)
      obtain ⟨x, hx, h1, h2⟩ := this
      have pick : ∀ M : Subgroup (DihedralGroup 4), Nat.card M = 4 →
          (∀ g ∈ M, g = 1 ∨ g = r 2 ∨ g = x ∨ g = x * r 2) → K = M := by
        intro M hM h
        refine (Subgroup.eq_of_le_of_card_ge (show M ≤ K from fun g hg => ?_) (by omega)).symm
        rcases h g hg with rfl | rfl | rfl | rfl
        exacts [one_mem _, r2, hx, mul_mem hx r2]
      have cases : ∀ x : DihedralGroup 4, x ≠ 1 → x ≠ r 2 →
          (∀ g ∈ ({1, r 1, r 2, r 3} : Finset (DihedralGroup 4)),
            g = 1 ∨ g = r 2 ∨ g = x ∨ g = x * r 2) ∨
          (∀ g ∈ ({1, r 2, sr 0, sr 2} : Finset (DihedralGroup 4)),
            g = 1 ∨ g = r 2 ∨ g = x ∨ g = x * r 2) ∨
          (∀ g ∈ ({1, r 2, sr 3, sr 1} : Finset (DihedralGroup 4)),
            g = 1 ∨ g = r 2 ∨ g = x ∨ g = x * r 2) := by decide
      rcases cases x h1 h2 with h | h | h
      · exact Or.inl (pick A (by rw [card4 _ A mA]; decide) h)
      · exact Or.inr (Or.inl (pick B (by rw [card4 _ B mB]; decide) h))
      · exact Or.inr (Or.inr (pick C (by rw [card4 _ C mC]; decide) h))
    refine ⟨kq, above, fun Q => ?_⟩
    set f := QuotientGroup.mk' (zpowers (r 2 : DihedralGroup 4)) with hf
    have fs : Function.Surjective f := QuotientGroup.mk'_surjective _
    have hc : Nat.card (Q.comap f) = 2 * Nat.card Q := by
      have h1 := (Q.comap f).index_mul_card
      have h2 := Q.index_mul_card
      rw [Subgroup.index_comap_of_surjective Q fs, DihedralGroup.nat_card] at h1
      rw [cq] at h2
      have : 0 < Q.index := Nat.pos_of_ne_zero (fun h => by rw [h] at h2; omega)
      refine Nat.eq_of_mul_eq_mul_left this ?_
      rw [h1, mul_left_comm, h2]
    constructor
    · intro h
      refine above _ ?_ (by omega)
      intro x hx
      rw [Subgroup.mem_comap, show f x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    · intro h
      have : Nat.card (Q.comap f) = 4 := by
        rcases h with h | h | h <;> rw [h]
        · rw [card4 _ A mA]; decide
        · rw [card4 _ B mB]; decide
        · rw [card4 _ C mC]; decide
      omega
  · have key : ∀ x : QuaternionGroup 2, orderOf x = 4 → zpowers x ≠ ⊤ := by
      intro x hx h
      have := congrArg (fun H : Subgroup (QuaternionGroup 2) => Nat.card H) h
      simp only [Nat.card_zpowers, Subgroup.card_top, hx] at this
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card] at this
      omega
    have o4 : ∀ x : QuaternionGroup 2, x ^ 2 ≠ 1 → x ^ 4 = 1 → orderOf x = 4 := fun x h2 h4 =>
      orderOf_eq_prime_pow (hp := ⟨Nat.prime_two⟩) (p := 2) (n := 1) h2 h4
    have pw : ∀ x g : QuaternionGroup 2, (∃ k : Fin 4, x ^ (k : ℕ) = g) → g ∈ zpowers x := by
      rintro x g ⟨k, rfl⟩
      exact npow_mem_zpowers x k
    have cov : ∀ g : QuaternionGroup 2,
        (∃ k : Fin 4, (QuaternionGroup.a 1 : QuaternionGroup 2) ^ (k : ℕ) = g) ∨
        (∃ k : Fin 4, (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ (k : ℕ) = g) ∨
        (∃ k : Fin 4,
          (QuaternionGroup.a 1 * QuaternionGroup.xa 0 : QuaternionGroup 2) ^ (k : ℕ) = g) := by
      decide
    have cov' : ∀ g : QuaternionGroup 2, g ∈ zpowers (QuaternionGroup.a 1) ∨
        g ∈ zpowers (QuaternionGroup.xa 0) ∨
        g ∈ zpowers (QuaternionGroup.a 1 * QuaternionGroup.xa 0) := by
      intro g
      rcases cov g with h | h | h
      exacts [Or.inl (pw _ _ h), Or.inr (Or.inl (pw _ _ h)), Or.inr (Or.inr (pw _ _ h))]
    have i4 : orderOf (QuaternionGroup.a 1 : QuaternionGroup 2) = 4 :=
      o4 _ (by decide) (by decide)
    have j4 : orderOf (QuaternionGroup.xa 0 : QuaternionGroup 2) = 4 :=
      o4 _ (by decide) (by decide)
    have k4 : orderOf (QuaternionGroup.a 1 * QuaternionGroup.xa 0 : QuaternionGroup 2) = 4 :=
      o4 _ (by decide) (by decide)
    have z2 : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
      orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) (by decide) (by decide)
    have c2 : Nat.card (zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)) = 2 := by
      rw [Nat.card_zpowers, z2]
    have c8 : Nat.card (QuaternionGroup 2) = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have nZ : (zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)).Normal := by
      have central : ∀ g : QuaternionGroup 2,
          g * QuaternionGroup.a 2 = QuaternionGroup.a 2 * g := by decide
      constructor
      rintro x ⟨k, rfl⟩ g
      have h : Commute g (QuaternionGroup.a 2 : QuaternionGroup 2) := central g
      dsimp only
      rw [(h.zpow_right k).eq, mul_inv_cancel_right]
      exact zpow_mem (mem_zpowers _) k
    have le : ∀ x : QuaternionGroup 2, x ^ 2 = QuaternionGroup.a 2 →
        zpowers (QuaternionGroup.a 2 : QuaternionGroup 2) ≤ zpowers x :=
      fun x h => zpowers_le.mpr (h ▸ npow_mem_zpowers x 2)
    have kq : IsKleinFour (QuaternionGroup 2 ⧸ zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)) := by
      have cq : Nat.card (QuaternionGroup 2 ⧸ zpowers (QuaternionGroup.a 2 : QuaternionGroup 2))
          = 4 := by
        have := Subgroup.card_eq_card_quotient_mul_card_subgroup
          (zpowers (QuaternionGroup.a 2 : QuaternionGroup 2))
        rw [c2, c8] at this
        omega
      refine ⟨cq, ?_⟩
      have : Nontrivial (QuaternionGroup 2 ⧸ zpowers (QuaternionGroup.a 2 : QuaternionGroup 2)) :=
        Finite.one_lt_card_iff_nontrivial.mp (by omega)
      rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
      intro q hq
      refine orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) ?_ hq
      clear hq
      induction q using QuotientGroup.induction_on with
      | H z =>
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        have sq : ∀ w : QuaternionGroup 2, w ^ 2 = 1 ∨ w ^ 2 = QuaternionGroup.a 2 := by decide
        rcases sq z with h | h <;> rw [h]
        exacts [one_mem _, mem_zpowers _]
    refine ⟨by decide, ⟨nZ, c2, kq, fun Q => ?_⟩, ⟨key _ i4, key _ j4, key _ k4⟩, cov'⟩
    exact preimages c8 _ _ _ _ c2 (by rw [Nat.card_zpowers, i4]) (by rw [Nat.card_zpowers, j4])
      (by rw [Nat.card_zpowers, k4]) (le _ (by decide)) (le _ (by decide)) (le _ (by decide)) cov' Q
  · refine ⟨by simp, fun S hS => ⟨Multiplicative.ofAdd 1, fun H hH h => hS H hH ?_⟩⟩
    refine eq_top_iff.mpr fun x _ => ?_
    have : x = Multiplicative.ofAdd (1 : ZMod 8) ^ (Multiplicative.toAdd x).val := by
      apply Multiplicative.toAdd.injective
      simp
    rw [this]
    exact pow_mem h _

end Klein

end Arche.Lessons.Sol.L8.B21
