import Mathlib
import Arche.Lessons.Permutations.SymmetricNormal

namespace Arche.Lessons.Permutations.HomomorphicImages

open Equiv

variable {G : Type*} [Group G]

/-- Source: grp.permutations.homomorphic-images-of-sn.
The transposition `(1 2)` in the prose exchanges `0` and `1` in `Fin n`. -/
def firstSwap {n : ℕ} (h : 2 ≤ n) : Perm (Fin n) :=
  swap ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Source: grp.permutations.homomorphic-images-of-sn. The first transposition is odd. -/
private theorem sign_firstSwap {n : ℕ} (h : 2 ≤ n) : Perm.sign (firstSwap h) = -1 := by
  apply Perm.sign_swap
  intro heq
  have := congrArg Fin.val heq
  contradiction

/-- Source: grp.permutations.homomorphic-images-of-sn.
The full kernel is equivalent to sending every element to the identity. -/
private theorem ker_top_iff_trivial {H : Type*} [Group H] (f : H →* G) :
    f.ker = ⊤ ↔ ∀ x, f x = 1 := by
  simp [MonoidHom.ker_eq_top_iff, MonoidHom.ext_iff]

/-- Source: grp.permutations.homomorphic-images-of-sn, part 1.
Apply simplicity through Mathlib's normal subgroup classification for the alternating group. -/
theorem alternatingFromFive {n : ℕ} (h : 5 ≤ n) (f : alternatingGroup (Fin n) →* G) :
    Function.Injective f ∨ ∀ σ, f σ = 1 := by
  have hker : f.ker = ⊥ ∨ f.ker = ⊤ :=
    alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by simpa using h)
  simpa only [f.ker_eq_bot_iff, ker_top_iff_trivial] using hker

/-- Source: grp.permutations.homomorphic-images-of-sn, part 2.
In the middle case, the parity rule already holds from degree two on.
For odd `σ`, the product of `firstSwap h` and `σ` is even, giving the same coset
calculation as in the prose. The range cardinality follows from the kernel index. -/
theorem alternatingKernel {n : ℕ} (h : 2 ≤ n) (f : Perm (Fin n) →* G)
    (hk : f.ker = alternatingGroup (Fin n)) :
    let t := f (firstSwap h)
    t ≠ 1 ∧ t * t = 1 ∧
      (∀ σ, Perm.sign σ = 1 → f σ = 1) ∧
      (∀ σ, Perm.sign σ = -1 → f σ = t) ∧ Nat.card f.range = 2 := by
  dsimp only
  have even : ∀ σ, Perm.sign σ = 1 → f σ = 1 := by
    intro σ hs
    have hm : σ ∈ alternatingGroup (Fin n) := Perm.mem_alternatingGroup.mpr hs
    exact MonoidHom.mem_ker.mp (hk.symm ▸ hm)
  have ht : f (firstSwap h) ≠ 1 := by
    intro heq
    have hm : firstSwap h ∈ f.ker := MonoidHom.mem_ker.mpr heq
    have hs := Perm.mem_alternatingGroup.mp (hk ▸ hm)
    rw [sign_firstSwap] at hs
    norm_num at hs
  have hswap : firstSwap h * firstSwap h = 1 := Equiv.swap_mul_self _ _
  have hsq : f (firstSwap h) * f (firstSwap h) = 1 := by
    rw [← map_mul, hswap, map_one]
  refine ⟨ht, hsq, even, ?_, ?_⟩
  · intro σ hs
    have hm := even (firstSwap h * σ) (by rw [map_mul, sign_firstSwap, hs]; simp)
    rw [map_mul] at hm
    calc
      f σ = 1 * f σ := (one_mul _).symm
      _ = f (firstSwap h) * (f (firstSwap h) * f σ) := by rw [← mul_assoc, hsq]
      _ = f (firstSwap h) := by rw [hm, mul_one]
  · have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (show 1 < n by omega))
    rw [← Subgroup.index_ker, hk, alternatingGroup.index_eq_two]

/-- Source: grp.permutations.homomorphic-images-of-sn, part 2.
The three mutually exclusive cases correspond to the three possible kernels. -/
theorem symmetricFromFive {n : ℕ} (h : 5 ≤ n) (f : Perm (Fin n) →* G) :
    let I := Function.Injective f
    let K := f.ker = alternatingGroup (Fin n)
    let T := ∀ σ, f σ = 1
    (I ∧ ¬ K ∧ ¬ T) ∨ (¬ I ∧ K ∧ ¬ T) ∨ (¬ I ∧ ¬ K ∧ T) := by
  obtain ⟨hbot, htop⟩ := SymmetricNormal.alternatingStrictlyBetween h
  have hb : (⊥ : Subgroup (Perm (Fin n))) ≠ alternatingGroup (Fin n) := ne_of_lt hbot
  have ht : alternatingGroup (Fin n) ≠ (⊤ : Subgroup (Perm (Fin n))) := ne_of_lt htop
  have hbt : (⊥ : Subgroup (Perm (Fin n))) ≠ ⊤ := ne_of_lt (lt_trans hbot htop)
  dsimp only
  simp only [← f.ker_eq_bot_iff, ← ker_top_iff_trivial f]
  rcases (SymmetricNormal.normalSubgroupsFromFive h f.ker).mp inferInstance with hk | hk | hk
  · exact Or.inl ⟨hk, hk ▸ hb, hk ▸ hbt⟩
  · exact Or.inr (Or.inl ⟨hk ▸ Ne.symm hb, hk, hk ▸ ht⟩)
  · exact Or.inr (Or.inr ⟨hk ▸ Ne.symm hbt, hk ▸ Ne.symm ht, hk⟩)

/-- Source: grp.permutations.homomorphic-images-of-sn, part 3.
Compose sign with the map on integer units sending `-1` to `t`. -/
theorem involutionHom {n : ℕ} (h : 2 ≤ n) (t : G) (htwo : t * t = 1) (hne : t ≠ 1) :
    ∃! f : Perm (Fin n) →* G, f.ker = alternatingGroup (Fin n) ∧ f (firstSwap h) = t := by
  classical
  let u : ℤˣ →* G :=
    { toFun := fun s => if s = 1 then 1 else t
      map_one' := by simp
      map_mul' := by
        intro a b
        rcases Int.units_eq_one_or a with rfl | ha
        · simp
        rcases Int.units_eq_one_or b with rfl | hb
        · simp
        · rw [ha, hb]
          norm_num [htwo] }
  let f : Perm (Fin n) →* G := u.comp Perm.sign
  have hf (σ : Perm (Fin n)) : f σ = if Perm.sign σ = 1 then 1 else t := rfl
  have hk : f.ker = alternatingGroup (Fin n) := by
    ext σ
    rw [MonoidHom.mem_ker, Perm.mem_alternatingGroup, hf]
    by_cases hs : Perm.sign σ = 1 <;> simp [hs, hne]
  refine ⟨f, ⟨hk, ?_⟩, ?_⟩
  · rw [hf, sign_firstSwap]
    norm_num
  · intro g hg
    obtain ⟨_, _, heven, hodd, _⟩ := alternatingKernel h g hg.1
    ext σ
    rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs
    · simp [hf, hs, heven σ hs]
    · rw [hodd σ hs, hg.2, hf, hs]
      norm_num

/-- Source: grp.permutations.homomorphic-images-of-sn, parts 1–3.
This collects the classifications, middle-case formula, and uniqueness for a given involution. -/
theorem homomorphicImagesFromFive {n : ℕ} (h : 5 ≤ n) :
    (∀ f : alternatingGroup (Fin n) →* G, Function.Injective f ∨ ∀ σ, f σ = 1) ∧
    (∀ f : Perm (Fin n) →* G,
      let I := Function.Injective f
      let K := f.ker = alternatingGroup (Fin n)
      let T := ∀ σ, f σ = 1
      ((I ∧ ¬ K ∧ ¬ T) ∨ (¬ I ∧ K ∧ ¬ T) ∨ (¬ I ∧ ¬ K ∧ T)) ∧
      (K →
        let t := f (firstSwap (by omega))
        t ≠ 1 ∧ t * t = 1 ∧
          (∀ σ, Perm.sign σ = 1 → f σ = 1) ∧
          (∀ σ, Perm.sign σ = -1 → f σ = t) ∧ Nat.card f.range = 2)) ∧
    (∀ t : G, t * t = 1 → t ≠ 1 →
      ∃! f : Perm (Fin n) →* G,
        f.ker = alternatingGroup (Fin n) ∧ f (firstSwap (by omega)) = t) := by
  exact ⟨alternatingFromFive h,
    fun f => ⟨symmetricFromFive h f, alternatingKernel (by omega) f⟩,
    involutionHom (by omega)⟩

/-- Source: grp.permutations.false-homomorphic-images-of-sn-for-all-n.witness.
Use the quotient projections by Mathlib's Klein four subgroup and its image in `S₄`.
The range orders are computed from the kernel indices. The nontrivial kernel and
nontrivial range rule out injectivity and triviality. -/
theorem witnessAtFour :
    (∃ (Q : Type) (_ : Group Q) (f : Perm (Fin 4) →* Q),
      Nat.card f.range = 6 ∧ ¬ Function.Injective f ∧ ¬ (∀ σ, f σ = 1)) ∧
    (∃ (Q : Type) (_ : Group Q) (f : alternatingGroup (Fin 4) →* Q),
      Nat.card f.range = 3 ∧ ¬ Function.Injective f ∧ ¬ (∀ σ, f σ = 1)) := by
  let A := alternatingGroup (Fin 4)
  let K := alternatingGroup.kleinFour (Fin 4)
  have hc : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have : K.Characteristic := alternatingGroup.characteristic_kleinFour hc
  let V := K.map A.subtype
  have hK : Nat.card K = 4 := alternatingGroup.kleinFour_card_of_card_eq_four hc
  have hV : Nat.card V = 4 :=
    (Nat.card_congr (K.equivMapOfInjective A.subtype Subtype.val_injective).toEquiv).symm.trans hK
  constructor
  · refine ⟨_, inferInstance, QuotientGroup.mk' V, ?_⟩
    rw [← Subgroup.index_ker, ← MonoidHom.ker_eq_bot_iff, ← ker_top_iff_trivial,
      QuotientGroup.ker_mk']
    have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, hc]; decide
    have hv := V.index_mul_card
    rw [hV, hS] at hv
    refine ⟨by omega, ?_, ?_⟩
    · intro heq
      rw [heq, Subgroup.card_bot] at hV
      omega
    · intro heq
      rw [heq, Subgroup.card_top, hS] at hV
      omega
  · refine ⟨_, inferInstance, QuotientGroup.mk' K, ?_⟩
    rw [← Subgroup.index_ker, ← MonoidHom.ker_eq_bot_iff, ← ker_top_iff_trivial,
      QuotientGroup.ker_mk']
    have hA := alternatingGroup.card_of_card_eq_four hc
    have hk := K.index_mul_card
    rw [hK, hA] at hk
    refine ⟨by omega, ?_, ?_⟩
    · intro heq
      rw [heq, Subgroup.card_bot] at hK
      omega
    · intro heq
      rw [heq, Subgroup.card_top, hA] at hK
      omega

/-- Source: grp.permutations.false-homomorphic-images-of-sn-for-all-n.witness.
For degrees below four the alternating group has order one or prime order. -/
theorem alternatingThroughThree {n : ℕ} (h : n ≤ 3) (f : alternatingGroup (Fin n) →* G) :
    Function.Injective f ∨ ∀ σ, f σ = 1 := by
  by_cases hs : n ≤ 2
  · left
    have heq : alternatingGroup (Fin n) = ⊥ :=
      alternatingGroup.eq_bot_of_card_le_two (by simpa using hs)
    have : Subsingleton (alternatingGroup (Fin n)) := by rw [heq]; infer_instance
    intro a b _
    exact Subsingleton.elim a b
  · have hn : n = 3 := by omega
    subst n
    have hc : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    have : Fact (Nat.card (alternatingGroup (Fin 3))).Prime := ⟨by rw [hc]; decide⟩
    simpa only [f.ker_eq_bot_iff, ker_top_iff_trivial] using
      f.ker.eq_bot_or_eq_top_of_prime_card

/-- Source: grp.permutations.false-homomorphic-images-of-sn-for-all-n.witness.
In degree three every even permutation lies in any normal subgroup containing a given
nonidentity element. The finite check exhibits it as the identity, that element, its
square, or its product with a conjugate. -/
private theorem evenProductsAtThree :
    ∀ x y : Perm (Fin 3), x ≠ 1 → Perm.sign y = 1 →
      y = 1 ∨ y = x ∨ y = x * x ∨ ∃ z, y = x * (z * x * z⁻¹) := by
  decide +kernel

/-- Source: grp.permutations.false-homomorphic-images-of-sn-for-all-n.witness.
As in the prose, use the three possible kernels in degree three. The normal subgroup
step uses finite multiplication and conjugation, then the alternating subgroup's index. -/
theorem symmetricThroughThree {n : ℕ} (h : n ≤ 3) (f : Perm (Fin n) →* G) :
    Function.Injective f ∨ (∀ σ, f σ = 1) ∨ Nat.card f.range = 2 := by
  interval_cases n
  · left
    intro a b _
    exact Subsingleton.elim a b
  · left
    intro a b _
    exact Subsingleton.elim a b
  · have hc : Nat.card (Perm (Fin 2)) = 2 := by rw [Nat.card_perm, Nat.card_fin]; decide
    have : Fact (Nat.card (Perm (Fin 2))).Prime := ⟨by rw [hc]; decide⟩
    have hk := f.ker.eq_bot_or_eq_top_of_prime_card
    exact hk.elim (fun hb => Or.inl (f.ker_eq_bot_iff.mp hb))
      (fun ht => Or.inr (Or.inl ((ker_top_iff_trivial f).mp ht)))
  · rcases eq_or_ne f.ker ⊥ with hb | hb
    · exact Or.inl (f.ker_eq_bot_iff.mp hb)
    rcases eq_or_ne f.ker ⊤ with ht | ht
    · exact Or.inr (Or.inl ((ker_top_iff_trivial f).mp ht))
    right
    right
    have hn : f.ker.Normal := inferInstance
    have : Nontrivial f.ker := f.ker.nontrivial_iff_ne_bot.mpr hb
    obtain ⟨⟨x, hx⟩, hxne⟩ := exists_ne (1 : f.ker)
    have hxne' : x ≠ 1 := fun heq => hxne (Subtype.ext heq)
    have hle : alternatingGroup (Fin 3) ≤ f.ker := by
      intro y hy
      rcases evenProductsAtThree x y hxne' (Perm.mem_alternatingGroup.mp hy) with
        rfl | rfl | rfl | ⟨z, rfl⟩
      · exact f.ker.one_mem
      · exact hx
      · exact f.ker.mul_mem hx hx
      · exact f.ker.mul_mem hx (hn.conj_mem x hx z)
    have hcoatom : IsCoatom (alternatingGroup (Fin 3)) :=
      Subgroup.isCoatom_of_index_prime (by rw [alternatingGroup.index_eq_two]; exact Nat.prime_two)
    have heq := le_antisymm ((isCoatom_iff_ge_of_le.mp hcoatom).2 f.ker ht hle) hle
    rw [← Subgroup.index_ker, heq, alternatingGroup.index_eq_two]

end Arche.Lessons.Permutations.HomomorphicImages
