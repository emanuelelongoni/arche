import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.PGroup

namespace Arche.Lessons.Astra.SylowSylowSubgroups3.Roots

private theorem pow_eq_one_of_dvd {x : ℂˣ} {m n : ℕ} (hm : x ^ m = 1) (h : m ∣ n) :
    x ^ n = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul, hm, one_pow]

def dyadic : Subgroup ℂˣ where
  carrier := {z | ∃ k : ℕ, z ^ (2 ^ k) = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' {x y} := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨max i j, ?_⟩
    rw [mul_pow, pow_eq_one_of_dvd hi (pow_dvd_pow 2 (le_max_left i j)),
      pow_eq_one_of_dvd hj (pow_dvd_pow 2 (le_max_right i j)), one_mul]
  inv_mem' {x} := by
    rintro ⟨k, hk⟩
    exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

theorem mem_dyadic (z : ℂˣ) : z ∈ dyadic ↔ ∃ k : ℕ, (z : ℂ) ^ (2 ^ k) = 1 := by
  change (∃ k : ℕ, z ^ (2 ^ k) = 1) ↔ _
  exact exists_congr fun k =>
    (mem_rootsOfUnity (2 ^ k) z).symm.trans (mem_rootsOfUnity' (2 ^ k) z)

theorem complex_membership (z : ℂ) :
    (∃ w : dyadic, (w.val : ℂ) = z) ↔ ∃ k : ℕ, z ^ (2 ^ k) = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact (mem_dyadic w.val).mp w.property
  · rintro ⟨k, hk⟩
    have hz : z ≠ 0 := by
      intro he
      simp only [he, zero_pow (by positivity : 2 ^ k ≠ 0), zero_ne_one] at hk
    let u : ℂˣ := Units.mk0 z hz
    exact ⟨⟨u, (mem_dyadic u).mpr ⟨k, hk⟩⟩, rfl⟩

theorem pgroup : IsPGroup 2 dyadic := by
  intro z
  obtain ⟨k, hk⟩ := z.property
  exact ⟨k, Subtype.ext hk⟩

def layer (k : ℕ) : Subgroup dyadic :=
  (rootsOfUnity (2 ^ k) ℂ).comap dyadic.subtype

theorem layer_image (k : ℕ) : (layer k).map dyadic.subtype = rootsOfUnity (2 ^ k) ℂ := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    exact ⟨⟨z, ⟨k, (mem_rootsOfUnity _ _).mp hz⟩⟩, hz, rfl⟩

instance (k : ℕ) : Finite (layer k) :=
  Finite.of_injective
    (fun z : layer k => (⟨z.val.val, z.property⟩ : rootsOfUnity (2 ^ k) ℂ))
    (fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun z : rootsOfUnity (2 ^ k) ℂ => z.val) h)))

theorem layer_card (k : ℕ) : Nat.card (layer k) = 2 ^ k := by
  let : NeZero (2 ^ k : ℕ) := ⟨by positivity⟩
  rw [← Subgroup.card_subtype dyadic (layer k), layer_image, Complex.card_rootsOfUnity]

theorem layer_lt (k : ℕ) : layer k < layer (k + 1) := by
  apply lt_of_le_of_ne
  · intro x hx
    apply (mem_rootsOfUnity _ _).mpr
    exact pow_eq_one_of_dvd ((mem_rootsOfUnity _ _).mp hx) (pow_dvd_pow 2 (Nat.le_succ k))
  · intro h
    have hc := congrArg (fun H : Subgroup dyadic => Nat.card H) h
    rw [layer_card, layer_card, pow_succ] at hc
    have hp : 0 < (2 : ℕ)^k := by positivity
    omega

theorem finite_image (F : Subgroup dyadic) [Finite F] :
    F.map dyadic.subtype = rootsOfUnity (Nat.card F) ℂ := by
  let : NeZero (Nat.card F) := ⟨Nat.card_pos.ne'⟩
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨z, hz, rfl⟩
    apply (mem_rootsOfUnity _ _).mpr
    have he := pow_card_eq_one' (x := (⟨z,hz⟩ : F))
    exact congrArg (fun x : F => x.val.val) he
  · rw [Subgroup.card_subtype]
    exact card_rootsOfUnity ℂ (Nat.card F)

theorem finite_classification (F : Subgroup dyadic) [Finite F] :
    ∃ k : ℕ, F = layer k ∧ Nat.card F = 2 ^ k := by
  let r := Nat.card F
  have hr : r ≠ 0 := Nat.card_pos.ne'
  have hp := Complex.isPrimitiveRoot_exp r hr
  let z := (hp.isUnit hr).unit
  have hz : IsPrimitiveRoot z r := hp.isUnit_unit hr
  have hm : z ∈ F.map dyadic.subtype := by
    rw [finite_image F]
    exact hz.mem_rootsOfUnity
  obtain ⟨y, _, hey⟩ := hm
  obtain ⟨j, hj⟩ := y.property
  change (y : ℂˣ) = z at hey
  rw [hey] at hj
  have hd : r ∣ 2 ^ j := by
    rw [hz.eq_orderOf]
    exact orderOf_dvd_of_pow_eq_one hj
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  refine ⟨k, ?_, hk⟩
  apply Subgroup.map_injective (f := dyadic.subtype) dyadic.subtype_injective
  rw [finite_image, layer_image]
  change rootsOfUnity r ℂ = _
  rw [hk]

theorem infinite : Infinite dyadic := by
  refine not_finite_iff_infinite.mp fun hf => ?_
  have h := Subgroup.card_le_card_group (layer (Nat.card dyadic))
  rw [layer_card] at h
  exact Nat.lt_two_pow_self.not_ge h

theorem certificate :
    (∀ z : ℂ, (∃ w : dyadic, (w.val : ℂ) = z) ↔ ∃ k : ℕ, z ^ (2 ^ k) = 1) ∧
    Infinite dyadic ∧ IsPGroup 2 dyadic ∧
    (∀ k : ℕ, Finite (layer k) ∧ Nat.card (layer k) = 2 ^ k ∧
      (layer k).map dyadic.subtype = rootsOfUnity (2 ^ k) ℂ ∧ layer k < layer (k + 1)) ∧
    (∀ F : Subgroup dyadic, Finite F → F.map dyadic.subtype = rootsOfUnity (Nat.card F) ℂ ∧
      ∃ k : ℕ, F = layer k ∧ Nat.card F = 2 ^ k) ∧
    (∀ F : Subgroup dyadic, Finite F →
      ∃ H : Subgroup dyadic, Finite H ∧ F < H ∧ Nat.card H = 2 * Nat.card F) ∧
    IsPGroup 2 (⊤ : Subgroup dyadic) := by
  refine ⟨complex_membership, infinite, pgroup, fun k => ⟨inferInstance, layer_card k, layer_image k, layer_lt k⟩,
    fun F _ => ⟨finite_image F, finite_classification F⟩, ?_, pgroup.to_subgroup ⊤⟩
  intro F hF
  obtain ⟨k, rfl, _⟩ := finite_classification F
  refine ⟨layer (k + 1), inferInstance, layer_lt k, ?_⟩
  rw [layer_card, layer_card, pow_succ, Nat.mul_comm]

end Arche.Lessons.Astra.SylowSylowSubgroups3.Roots
