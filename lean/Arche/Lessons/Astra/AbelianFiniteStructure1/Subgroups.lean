import Arche.Lessons.CertFour.AbDual.Types

namespace Arche.Lessons.Astra.AbelianFiniteStructure1.Subgroups
open Arche.Lessons.CertFour.AbDual Shared Types

variable {l m : ℕ}

def tally (a : Fin l → ℕ) (k : ℕ) := (Finset.univ.filter fun i => k < a i).card

def Below (b : Fin l → ℕ) (a : Fin m → ℕ) :=
  ∃ h : l ≤ m, ∀ i, b i ≤ a (Fin.castLE h i)

theorem compare {b : Fin l → ℕ} {a : Fin m → ℕ} (hb : Antitone b) (ha : Antitone a)
    (pb : ∀ i, 0 < b i) (pa : ∀ i, 0 < a i) :
    (∀ k, tally b k ≤ tally a k) ↔ Below b a := by
  constructor
  · intro h
    have hl : l ≤ m := by simpa [tally, pb, pa] using h 0
    refine ⟨hl, fun i => ?_⟩
    by_contra! hi
    let j := Fin.castLE hl i
    have lt : (Finset.Iic i).card ≤ tally b (a j) :=
      Finset.card_le_card fun t ht =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans_le (hb (Finset.mem_Iic.mp ht))⟩
    have gt : tally a (a j) ≤ (Finset.Iio j).card := by
      refine Finset.card_le_card fun t ht => Finset.mem_Iio.mpr ?_
      exact lt_of_not_ge fun ht' => (Finset.mem_filter.mp ht).2.not_ge (ha ht')
    have bad := lt.trans ((h _).trans gt)
    rw [Fin.card_Iic, Fin.card_Iio] at bad
    exact Nat.not_succ_le_self i.val bad
  · rintro ⟨hl, he⟩ k
    apply Finset.card_le_card_of_injOn (Fin.castLE hl)
    · exact fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le (he i)⟩
    · exact (Fin.castLE_injective hl).injOn

variable {G K : Type*} [CommGroup G] [Finite G] [CommGroup K] [Finite K]

/-- Sorted positive exponents whose tallies are those of the p-primary elementary divisors. -/
def Profile (G : Type*) [CommGroup G] (p : ℕ) (a : Fin m → ℕ) : Prop :=
  Antitone a ∧ (∀ i, 0 < a i) ∧ ∃ (s : ℕ) (Z : Fin s → Subgroup G),
    IsInternalProduct Z ∧ (∀ i, IsCyclic (Z i)) ∧ (∀ i, IsPrimePow (Nat.card (Z i))) ∧
    ∀ k, tally a k = count (fun i => Nat.card (Z i)) p (k+1)

def Dom (K G : Type*) [CommGroup K] [CommGroup G] (p : ℕ) : Prop :=
  ∀ k : ℕ, Nat.card (layer K p (p^k)) ≤ Nat.card (layer G p (p^k))

theorem sorted {p : ℕ} (hp : p.Prime) {a : Fin m → ℕ} {b : Fin l → ℕ}
    (ha : Profile G p a) (hb : Profile K p b) : Dom K G p ↔ Below b a := by
  obtain ⟨aa, pa, s, Z, iz, cz, qz, hz⟩ := ha
  obtain ⟨ab, pb, t, Y, iy, cy, qy, hy⟩ := hb
  rw [← compare ab aa pb pa]
  apply forall_congr'
  intro k
  rw [card_layer iz cz qz p hp k, card_layer iy cy qy p hp k, hz, hy,
    Nat.pow_le_pow_iff_right hp.one_lt]

/-- Counting the layer by the kernel and by the image of successive powers.
Raising the larger torsion group to the previous power has exactly the
smaller torsion group as kernel and the layer as image. -/
theorem ratios (G : Type*) [CommGroup G] [Finite G] (p k : ℕ) :
    Nat.card (layer G p (p^k)) * Nat.card (tors G (p^k)) = Nat.card (tors G (p^(k+1))) ∧
    Nat.card (layer G p (p^k)) * Nat.card (pows G (p^(k+1))) = Nat.card (pows G (p^k)) := by
  have h := card_layer_mul G p (p^k)
  rw [← pow_succ] at h
  refine ⟨h, Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := tors G (p^k))) ?_⟩
  rw [← mul_assoc, mul_comm (Nat.card (tors G (p^k))), h,
    card_tors_mul_card_pows, card_tors_mul_card_pows]

def Bounds (G : Type*) [CommGroup G] (p : ℕ) : Prop :=
  ∀ H : Subgroup G, Dom H G p ∧ Dom (G ⧸ H) G p ∧
    ∀ {l m : ℕ} (a : Fin m → ℕ) (b : Fin l → ℕ), Profile G p a →
      (Profile H p b ∨ Profile (G ⧸ H) p b) → Below b a

private theorem finish {p : ℕ} (hp : p.Prime)
    (h : ∀ H : Subgroup G, Dom H G p ∧ Dom (G ⧸ H) G p) : Bounds G p := by
  intro H
  refine ⟨(h H).1, (h H).2, ?_⟩
  intro l m a b ha hb
  exact hb.elim (fun h' => (sorted hp ha h').mp (h H).1)
    (fun h' => (sorted hp ha h').mp (h H).2)

/-- A matched cyclic factor of order d embeds by the power |Z|/d of the
generator and is a quotient by reduction to order d. Take products, then
the image and quotient by the kernel of the resulting maps. -/
theorem kernels (G : Type*) [CommGroup G] [Finite G] :
    (∀ p : ℕ, p.Prime → Bounds G p) ∧
    (∀ (K : Type*) [CommGroup K] [Finite K], (∀ p : ℕ, p.Prime → Dom K G p) →
      (∃ S : Subgroup G, Nonempty (S ≃* K)) ∧ ∃ N : Subgroup G, Nonempty ((G ⧸ N) ≃* K)) := by
  constructor
  · intro p hp
    apply finish hp
    intro H
    exact ⟨fun k => layer_le_of_injective H.subtype H.subtype_injective p (p^k),
      fun k => layer_le_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
        p (p^k)⟩
  · intro K _ _ h
    obtain ⟨⟨f, hf⟩, g, hg⟩ := exists_maps G K h
    exact ⟨⟨f.range, ⟨(MonoidHom.ofInjective hf).symm⟩⟩,
      g.ker, ⟨QuotientGroup.quotientKerEquivOfSurjective g hg⟩⟩

private def restrict (f : K →* G) (p : ℕ) : pows K p →* pows G p :=
  (f.comp (pows K p).subtype).codRestrict (pows G p) (by
    rintro ⟨_, y, rfl⟩
    exact ⟨f y, (map_pow f y p).symm⟩)

private theorem shift (G : Type*) [CommGroup G] (p k : ℕ) :
    Nat.card (layer (pows G p) p (p^k)) = Nat.card (layer G p (p^(k+1))) := by
  rw [pow_succ']
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x => (⟨x.1.1, ?_, ?_⟩ : layer G p (p * p^k))) ⟨?_, ?_⟩
  · exact congrArg Subtype.val x.2.1
  · obtain ⟨y, hy⟩ := x.2.2
    obtain ⟨z, hz⟩ := y.2
    refine ⟨z, ?_⟩
    change z ^ (p * p^k) = _
    rw [pow_mul, show z ^ p = (y : G) from hz]
    exact congrArg Subtype.val hy
  · intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  · rintro ⟨x, hx, z, hz⟩
    change z ^ (p * p^k) = x at hz
    rw [pow_mul] at hz
    let y : pows G p := ⟨z ^ p, z, rfl⟩
    refine ⟨⟨y ^ (p^k), ?_, y, rfl⟩, Subtype.ext hz⟩
    apply Subtype.ext
    change ((z ^ p) ^ (p^k)) ^ p = 1
    rw [hz]
    exact hx

private theorem smaller (G : Type*) [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (h : p ∣ Nat.card G) : Nat.card (pows G p) < Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p h
  have big : 1 < Nat.card (tors G p) := by
    by_contra! hn
    have one := (Nat.card_eq_one_iff_unique.mp (le_antisymm hn Nat.card_pos)).1
    let y : tors G p := ⟨x, orderOf_dvd_iff_pow_eq_one.mp hx.dvd⟩
    have ho : x = 1 := congrArg Subtype.val (one.elim y 1)
    rw [ho, orderOf_one] at hx
    exact hp.ne_one hx.symm
  rw [← card_tors_mul_card_pows G p]
  exact lt_mul_of_one_lt_left Nat.card_pos big

private theorem trivialLayer (G : Type*) [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime)
    (h : ¬ p ∣ Nat.card G) (k : ℕ) : Nat.card (layer G p (p^k)) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨1, fun x => Subtype.ext ?_⟩
  change (x : G) = 1
  apply orderOf_eq_one_iff.mp
  have hd : orderOf (x : G) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr x.2.1
  exact (Nat.dvd_prime hp |>.mp hd).resolve_right fun he =>
    h (he ▸ orderOf_dvd_natCard (x : G))

universe u v

private def Related (K : Type v) (G : Type u) [CommGroup K] [CommGroup G] :=
  (∃ f : K →* G, Function.Injective f) ∨ (∃ g : G →* K, Function.Surjective g)

omit [Finite G] [Finite K] in
private theorem pass {p : ℕ} (h : Related K G) : Related (pows K p) (pows G p) := by
  rcases h with ⟨f,hf⟩ | ⟨g,hg⟩
  · exact Or.inl ⟨restrict f p, fun _ _ eq => Subtype.ext (hf (congrArg Subtype.val eq))⟩
  · right
    refine ⟨restrict g p, ?_⟩
    rintro ⟨_, y, rfl⟩
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨⟨x ^ p, x, rfl⟩, Subtype.ext (map_pow g x p)⟩

/-- Strong induction on the ambient order. Only the first level uses
the direct comparisons, and the higher levels come from smaller groups. -/
private theorem descend {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∀ (G : Type u) [CommGroup G] [Finite G], Nat.card G = n →
      ∀ (K : Type v) [CommGroup K] [Finite K], Related K G → Dom K G p := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hn K _ _ h k
    by_cases hd : p ∣ Nat.card G
    · cases k with
      | zero =>
        rcases h with ⟨f,hf⟩ | ⟨g,hg⟩
        · exact layer_le_of_injective f hf p _
        · exact layer_le_of_surjective g hg p _
      | succ k =>
        rw [← shift K p k, ← shift G p k]
        exact ih _ ((smaller G hp hd).trans_eq hn) (pows G p) rfl (pows K p) (pass h) k
    · have dvd : Nat.card K ∣ Nat.card G := by
        rcases h with ⟨f,hf⟩ | ⟨g,hg⟩
        · exact Subgroup.card_dvd_of_injective f hf
        · exact Subgroup.card_dvd_of_surjective hg
      rw [trivialLayer G hp hd, trivialLayer K hp (fun he => hd (he.trans dvd))]

theorem inductionThroughPowers (G : Type*) [CommGroup G] [Finite G] (p : ℕ)
    (hp : p.Prime) : Bounds G p := by
  apply finish hp
  intro H
  exact ⟨descend hp _ G rfl H (.inl ⟨H.subtype, H.subtype_injective⟩),
    descend hp _ G rfl (G ⧸ H) (.inr ⟨QuotientGroup.mk' H, QuotientGroup.mk'_surjective H⟩)⟩

/-- The intrinsic condition used in both statements compares the actual
counts from any primary cyclic decompositions, without choosing a sorting. -/
theorem counts {p : ℕ} (hp : p.Prime) (Z : Fin m → Subgroup G) (Y : Fin l → Subgroup K)
    (iz : IsInternalProduct Z) (iy : IsInternalProduct Y)
    (cz : ∀ i, IsCyclic (Z i)) (cy : ∀ i, IsCyclic (Y i))
    (qz : ∀ i, IsPrimePow (Nat.card (Z i))) (qy : ∀ i, IsPrimePow (Nat.card (Y i))) :
    Dom K G p ↔ ∀ k : ℕ, count (fun i => Nat.card (Y i)) p (k+1) ≤
      count (fun i => Nat.card (Z i)) p (k+1) := by
  apply forall_congr'
  intro k
  rw [card_layer iz cz qz p hp k, card_layer iy cy qy p hp k,
    Nat.pow_le_pow_iff_right hp.one_lt]

end Arche.Lessons.Astra.AbelianFiniteStructure1.Subgroups
