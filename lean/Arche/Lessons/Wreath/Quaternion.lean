import Arche.Lessons.Wreath.Embedding
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Complement

/-!
The quaternion group of order 8 inside the wreath product of a cyclic group of order 4 by a group
with two elements. In Mathlib's `QuaternionGroup 2` we have `i = a 1`, `j = xa 0`, `-1 = a 2`.
-/

namespace Arche.Lessons.Wreath.Quaternion

open RegularWreathProduct QuaternionGroup Subgroup Arche.Lessons.Wreath.Embedding

abbrev E := QuaternionGroup 2
abbrev i : E := a 1
abbrev j : E := xa 0
abbrev k : E := i * j
abbrev neg : E := a 2
/-- The quotient with the two elements `0` and `1`, written additively in the prose. -/
abbrev Q := Multiplicative (ZMod 2)
abbrev q0 : Q := Multiplicative.ofAdd 0
abbrev q1 : Q := Multiplicative.ofAdd 1

/-- The subgroup `N = ⟨i⟩`. -/
abbrev N : Subgroup E := zpowers i

/-- The quotient map with kernel `N`. -/
def π : E →* Q where
  toFun e := match e with
    | a _ => q0
    | xa _ => q1
  map_one' := rfl
  map_mul' := by decide

lemma mem_N : ∀ e, e ∈ N ↔ π e = 1 := by
  have h1 : ∀ e : E, π e = 1 → e = i ^ 0 ∨ e = i ^ 1 ∨ e = i ^ 2 ∨ e = i ^ 3 := by decide
  intro e
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp h
    rw [map_zpow, show π i = 1 from rfl, one_zpow]
  · intro h
    rcases h1 e h with rfl | rfl | rfl | rfl <;> exact pow_mem (mem_zpowers i) _

lemma neg_mem : neg ∈ N := (mem_N _).mpr rfl

/-- The representatives `s(0) = 1` and `s(1) = j`. -/
def s (x : Q) : E := if x = 1 then 1 else j

lemma hs : ∀ x, π (s x) = x := by decide

/-- The embedding for these representatives. -/
def Φ : E →* N ≀ᵣ Q := Phi π N mem_N s hs

/-- The function `Q → N` with the values `(u, v)` at `0` and `1`. -/
def pair (u v : N) : Q → N := fun x => if x = 1 then u else v

def nI : N := ⟨i, mem_zpowers i⟩
def nNeg : N := ⟨neg, neg_mem⟩

lemma ext_pair {f : Q → N} {u v : N} (h0 : (f q0).1 = u) (h1 : (f q1).1 = v) :
    f = pair u v := by
  have two : ∀ x : Q, x = q0 ∨ x = q1 := by decide
  funext x
  rcases two x with rfl | rfl
  · exact Subtype.ext h0
  · exact Subtype.ext h1

lemma Φ_i : Φ i = ⟨pair nI (nNeg * nI), q0⟩ :=
  RegularWreathProduct.ext (ext_pair (by decide) (by decide)) rfl

lemma Φ_j : Φ j = ⟨pair nNeg 1, q1⟩ :=
  RegularWreathProduct.ext (ext_pair (by decide) (by decide)) rfl

lemma Φ_neg : Φ neg = ⟨pair nNeg nNeg, q0⟩ :=
  RegularWreathProduct.ext (ext_pair (by decide) (by decide)) rfl

/-- The element of `Q` exchanges the two entries: a product with the second entry `1` on the left. -/
lemma exchange (u v u' v' : N) (q : Q) :
    (⟨pair u v, q1⟩ : N ≀ᵣ Q) * ⟨pair u' v', q⟩ = ⟨pair u v * pair v' u', q1 * q⟩ :=
  RegularWreathProduct.ext (by
    have two : ∀ x : Q, x = q0 ∨ x = q1 := by decide
    funext x
    rcases two x with rfl | rfl
    · rfl
    · show v * pair u' v' (q1⁻¹ * q1) = _
      rw [inv_mul_cancel]
      rfl) rfl

/-- The generator `((1,1),1)` of the complement. -/
def c : N ≀ᵣ Q := ⟨pair 1 1, q1⟩

lemma c_eq : c = inl q1 :=
  RegularWreathProduct.ext (by funext x; simp [c, pair]) rfl

lemma zpowers_c : zpowers c = (inl : Q →* N ≀ᵣ Q).range := by
  ext w
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp h
    exact ⟨q1 ^ n, by rw [map_zpow, c_eq]⟩
  · rintro ⟨x, rfl⟩
    have two : ∀ x : Q, x = q1 ^ 0 ∨ x = q1 ^ 1 := by decide
    rcases two x with rfl | rfl <;> rw [map_pow, ← c_eq] <;> exact pow_mem (mem_zpowers c) _

/-- grp.wreath.eg-quaternion. The quotient by `N = ⟨i⟩` has two elements, the extension does not
split, and the embedding, the order 32, the checked relation and the complement are as stated. -/
theorem quaternionInWreath :
    -- the extension
    (Function.Surjective π ∧ π.ker = N ∧ Nat.card Q = 2 ∧ Nat.card N = 4) ∧
    -- `-1` is the only element of order 2, it lies in `N`, and there is no splitting
    ((∀ e : E, orderOf e = 2 ↔ e = neg) ∧ neg ∈ N ∧
      ¬ ∃ σ : Q →* E, π.comp σ = MonoidHom.id Q) ∧
    -- the embedding and its values
    (Function.Injective Φ ∧ rightHom.comp Φ = π ∧
      Φ i = ⟨pair nI (nNeg * nI), q0⟩ ∧ Φ j = ⟨pair nNeg 1, q1⟩) ∧
    -- the order, the exchange of the entries, and one relation
    (Nat.card (N ≀ᵣ Q) = 32 ∧
      (∀ u v : N, (inl q1 : N ≀ᵣ Q) * ⟨pair u v, q0⟩ * (inl q1)⁻¹ = ⟨pair v u, q0⟩) ∧
      Φ j ^ 2 = ⟨pair nNeg 1 * pair 1 nNeg, q0⟩ ∧
      Φ j ^ 2 = ⟨pair nNeg nNeg, q0⟩ ∧ Φ j ^ 2 = Φ neg) ∧
    -- the complement of the base is not in the image
    (IsComplement' (rightHom : N ≀ᵣ Q →* Q).ker (zpowers c) ∧ ¬ zpowers c ≤ Φ.range ∧
      ∀ e : E, (Φ e).right = q1 →
        (e = j ∨ e = neg * j ∨ e = k ∨ e = neg * k) ∧ orderOf e = 4) := by
  have sq : ∀ e : E, (e ^ 2 = 1 ∧ e ≠ 1) ↔ e = neg := by decide
  have ord2 : ∀ e : E, orderOf e = 2 ↔ e = neg := fun e => by
    rw [← sq e, orderOf_eq_prime_iff]
  have nosplit : ¬ ∃ σ : Q →* E, π.comp σ = MonoidHom.id Q := by
    rintro ⟨σ, h⟩
    have h1 : π (σ q1) = q1 := DFunLike.congr_fun h q1
    have o : orderOf (σ q1) = 2 := by
      rw [orderOf_eq_prime_iff]
      refine ⟨by rw [← map_pow]; exact map_one σ, fun e => ?_⟩
      rw [e] at h1
      exact absurd h1 (by decide)
    rw [(ord2 _).mp o] at h1
    exact absurd h1 (by decide)
  have cardN : Nat.card N = 4 := by
    rw [Nat.card_zpowers, orderOf_a]; decide
  have cardQ : Nat.card Q = 2 := by simp [Nat.card_eq_fintype_card, Q]
  have j2 : Φ j ^ 2 = ⟨pair nNeg 1 * pair 1 nNeg, q0⟩ := by
    rw [pow_two, Φ_j, exchange]; rfl
  have prod : pair nNeg 1 * pair 1 nNeg = pair nNeg nNeg := ext_pair (by decide) (by decide)
  have right_one : ∀ e : E, (Φ e).right = q1 →
      (e = j ∨ e = neg * j ∨ e = k ∨ e = neg * k) ∧ orderOf e = 4 := by
    intro e he
    have l : ∀ e : E, π e = q1 → (e = j ∨ e = neg * j ∨ e = k ∨ e = neg * k) ∧
        ¬ e ^ 2 ^ 1 = 1 ∧ e ^ 2 ^ (1 + 1) = 1 := by decide
    obtain ⟨h1, h2, h3⟩ := l e he
    exact ⟨h1, orderOf_eq_prime_pow h2 h3⟩
  refine ⟨⟨fun x => ⟨s x, hs x⟩, by ext e; exact (mem_N e).symm, cardQ, cardN⟩,
    ⟨ord2, neg_mem, nosplit⟩, ⟨Phi_injective _ _ _ _ _, rfl, Φ_i, Φ_j⟩,
    ⟨by rw [RegularWreathProduct.card, cardN, cardQ]; norm_num, ?_, j2, by rw [j2, prod],
      by rw [j2, prod, Φ_neg]⟩, ?_, ?_, right_one⟩
  · intro u v
    rw [mul_inv_eq_iff_eq_mul, ← c_eq, c, exchange]
    refine RegularWreathProduct.ext ?_ rfl
    funext x
    show pair 1 1 x * pair v u x = pair v u x * pair 1 1 (q0⁻¹ * x)
    simp [pair]
  · rw [zpowers_c]
    apply isComplement'_of_disjoint_and_mul_eq_univ
    · rw [Subgroup.disjoint_def]
      rintro _ h ⟨x, rfl⟩
      have : x = 1 := h
      rw [this, map_one]
    · refine Set.eq_univ_of_forall fun w => ⟨⟨w.left, 1⟩, rfl, inl w.right, ⟨_, rfl⟩, ?_⟩
      ext x <;> simp
  · -- an element of the image over `1` has the order 4, but `c² = 1`
    intro h
    obtain ⟨e, he⟩ := h (mem_zpowers c)
    have o := (right_one e (by rw [he]; rfl)).2
    have c2 : c ^ 2 = 1 := by rw [c_eq, ← map_pow]; exact map_one _
    have : e ^ 2 = 1 := Phi_injective π N mem_N s hs (by
      show Φ (e ^ 2) = Φ 1
      rw [map_pow, he, c2, map_one])
    have := orderOf_dvd_of_pow_eq_one this
    rw [o] at this
    omega

end Arche.Lessons.Wreath.Quaternion
