import Mathlib
import Arche.Lessons.Permutations.AlternatingSimple
import Arche.Lessons.Homomorphisms.SimpleGroups
import Arche.Lessons.Homomorphisms.KernelsAndProjections
import Arche.Lessons.Homomorphisms.Homomorphisms
import Arche.Lessons.Homomorphisms.Isomorphisms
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
  -- out-of-an: grp.permutations.an-simple and grp.homs.homs-from-simple
  have simple := AlternatingSimple.simpleFromFive h
  exact Homomorphisms.SimpleGroups.homFromSimpleByKernel
    ⟨simple.toNontrivial, fun N hn => simple.eq_bot_or_eq_top_of_normal N⟩ f

/-- grp.permutations.homomorphic-images-of-sn.proof-the-kernel-is-a-normal-subgroup. kernel-an: count the actual values. -/
private theorem parityRange {n : ℕ} (h : 2 ≤ n) (f : Perm (Fin n) →* G)
    (hk : f.ker = alternatingGroup (Fin n)) :
    let t := f (firstSwap h)
    t ≠ 1 ∧ t * t = 1 ∧
      (∀ σ, Perm.sign σ = 1 → f σ = 1) ∧
      (∀ σ, Perm.sign σ = -1 → f σ = t) ∧ Nat.card f.range = 2 ∧
      ∀ y, y ∈ f.range ↔ y = 1 ∨ y = t := by
  dsimp only
  have ht : f (firstSwap h) ≠ 1 := by
    intro heq
    have hm : firstSwap h ∈ f.ker := MonoidHom.mem_ker.mpr heq
    have hs := Perm.mem_alternatingGroup.mp (hk ▸ hm)
    rw [sign_firstSwap] at hs
    norm_num at hs
  have hswap : firstSwap h * firstSwap h = 1 := Equiv.swap_mul_self _ _
  have hsq : f (firstSwap h) * f (firstSwap h) = 1 := by
    rw [← map_mul, hswap, map_one]
  have even : ∀ σ, Perm.sign σ = 1 → f σ = 1 := by
    intro σ hs
    have hm : σ ∈ alternatingGroup (Fin n) := Perm.mem_alternatingGroup.mpr hs
    exact MonoidHom.mem_ker.mp (hk.symm ▸ hm)
  have odd : ∀ σ, Perm.sign σ = -1 → f σ = f (firstSwap h) := by
    intro σ hs
    -- quoted result: grp.permutations.alternating-group, the odd coset
    have factor : σ = firstSwap h * (firstSwap h * σ) := by rw [← mul_assoc, hswap, one_mul]
    have hm := even (firstSwap h * σ) (by rw [map_mul, sign_firstSwap, hs]; simp)
    exact (congrArg f factor).trans (by rw [map_mul, hm, mul_one])
  have values (y : G) : y ∈ f.range ↔ y = 1 ∨ y = f (firstSwap h) := by
    constructor
    · rintro ⟨σ,rfl⟩
      exact (Int.units_eq_one_or (Perm.sign σ)).imp (even σ) (odd σ)
    · rintro (rfl | rfl)
      · exact f.range.one_mem
      · exact ⟨_,rfl⟩
  refine ⟨ht,hsq,even,odd,?_,values⟩
  apply (Nat.card_eq_two_iff' (1 : f.range)).mpr
  refine ⟨⟨_,(values _).mpr (.inr rfl)⟩, fun h => ht (congrArg Subtype.val h), ?_⟩
  intro y hy
  exact Subtype.ext (((values y.val).mp y.property).resolve_left (fun e => hy (Subtype.ext e)))

/-- grp.permutations.homomorphic-images-of-sn.proof-the-kernel-is-a-normal-subgroup. Parity formula and image size from kernel-an. -/
theorem alternatingKernel {n : ℕ} (h : 2 ≤ n) (f : Perm (Fin n) →* G)
    (hk : f.ker = alternatingGroup (Fin n)) :
    let t := f (firstSwap h)
    t ≠ 1 ∧ t * t = 1 ∧
      (∀ σ, Perm.sign σ = 1 → f σ = 1) ∧
      (∀ σ, Perm.sign σ = -1 → f σ = t) ∧ Nat.card f.range = 2 := by
  obtain ⟨a,b,c,d,e,_⟩ := parityRange h f hk
  exact ⟨a,b,c,d,e⟩

/-- Source: grp.permutations.homomorphic-images-of-sn, part 2.
The three mutually exclusive cases correspond to the three possible kernels. -/
theorem symmetricFromFive {n : ℕ} (h : 5 ≤ n) (f : Perm (Fin n) →* G) :
    let I := Function.Injective f
    let K := f.ker = alternatingGroup (Fin n)
    let T := ∀ σ, f σ = 1
    (I ∧ ¬ K ∧ ¬ T) ∨ (¬ I ∧ K ∧ ¬ T) ∨ (¬ I ∧ ¬ K ∧ T) := by
  -- kernels (core): grp.homs.kernel-normal and grp.permutations.normal-subgroups-of-sn
  have cases := (SymmetricNormal.normalSubgroupsFromFive h f.ker).mp
    (Homomorphisms.KernelsAndProjections.kernelNormalByConjugation f)
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have ab : a ≠ b := by intro e; have := congrArg Fin.val e; contradiction
  have bc : b ≠ c := by intro e; have := congrArg Fin.val e; exact (by decide : (1 : ℕ) ≠ 2) this
  have ac : a ≠ c := by intro e; have := congrArg Fin.val e; contradiction
  let cycle := swap a b * swap b c
  have hbot : ⊥ < alternatingGroup (Fin n) := by
    apply bot_lt_iff_ne_bot.mpr
    intro eq
    have mem : cycle ∈ alternatingGroup (Fin n) := by
      rw [Perm.mem_alternatingGroup, show cycle = swap a b * swap b c from rfl, map_mul,
        Perm.sign_swap ab, Perm.sign_swap bc]
      simp
    rw [eq, Subgroup.mem_bot] at mem
    have moved : cycle a = b := by simp [cycle, swap_apply_of_ne_of_ne ab ac]
    rw [mem] at moved
    exact ab moved
  have htop : alternatingGroup (Fin n) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have mem : swap a b ∈ alternatingGroup (Fin n) := eq.symm ▸ Subgroup.mem_top _
    rw [Perm.mem_alternatingGroup, Perm.sign_swap ab] at mem
    norm_num at mem
  have hb : (⊥ : Subgroup (Perm (Fin n))) ≠ alternatingGroup (Fin n) := ne_of_lt hbot
  have ht : alternatingGroup (Fin n) ≠ (⊤ : Subgroup (Perm (Fin n))) := ne_of_lt htop
  have hbt : (⊥ : Subgroup (Perm (Fin n))) ≠ ⊤ := ne_of_lt (lt_trans hbot htop)
  dsimp only
  simp only [Homomorphisms.homInjectiveIffTrivialKernelByCollision, ← ker_top_iff_trivial f]
  rcases cases with hk | hk | hk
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

/-- grp.permutations.homomorphic-images-of-sn.proof-the-kernel-is-a-normal-subgroup. images: restriction to the range and the singleton image. -/
private theorem imageCases {D : Type*} [Group D] (f : D →* G) :
    (Function.Injective f → Nonempty (D ≃* f.range)) ∧
    ((∀ x, f x = 1) → Nat.card f.range = 1) := by
  refine ⟨fun hi => ⟨Homomorphisms.Isomorphisms.embeddingOntoImage f hi⟩, ?_⟩
  intro ht
  have eq : f.ker = ⊤ := (ker_top_iff_trivial f).mpr ht
  rw [MonoidHom.ker_eq_top_iff] at eq
  rw [eq, MonoidHom.range_one, Subgroup.card_bot]

/-- grp.permutations.homomorphic-images-of-sn.proof-the-kernel-is-a-normal-subgroup. All five steps, including evaluation at the first swap. -/
theorem kernelIsNormalSubgroup {n : ℕ} (h : 5 ≤ n) :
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
        f.ker = alternatingGroup (Fin n) ∧ f (firstSwap (by omega)) = t) ∧
    Function.Injective (alternatingGroup (Fin n)).subtype ∧
    Function.Injective (MonoidHom.id (Perm (Fin n))) ∧
    (∀ f : alternatingGroup (Fin n) →* G,
      (Function.Injective f → Nonempty (alternatingGroup (Fin n) ≃* f.range)) ∧
      ((∀ x, f x = 1) → Nat.card f.range = 1)) ∧
    (∀ f : Perm (Fin n) →* G,
      (Function.Injective f → Nonempty (Perm (Fin n) ≃* f.range)) ∧
      ((∀ x, f x = 1) → Nat.card f.range = 1) ∧
      (f.ker = alternatingGroup (Fin n) → ∀ y, y ∈ f.range ↔
        y = 1 ∨ y = f (firstSwap (by omega)))) ∧
    (∀ t : G, t * t = 1 ↔ ∃! f : Perm (Fin n) →* G,
      ¬ Function.Injective f ∧ f (firstSwap (by omega)) = t) := by
  -- out-of-an
  have alt := alternatingFromFive (G := G) h
  -- kernels
  have classify := symmetricFromFive (G := G) h
  -- kernel-an
  have h2 : 2 ≤ n := by omega
  have parity := parityRange (G := G) h2
  -- each-occurs
  have occurs := involutionHom (G := G) h2
  -- images
  refine ⟨alt, fun f => ⟨classify f, alternatingKernel h2 f⟩, occurs,
    Subtype.val_injective, Function.injective_id, imageCases,
    fun f => ⟨(imageCases f).1, (imageCases f).2, fun hk => (parity f hk).2.2.2.2.2⟩, ?_⟩
  intro t
  constructor
  · intro sq
    by_cases ht : t = 1
    · subst t
      have triv : ∀ σ, (1 : Perm (Fin n) →* G) σ = 1 := fun _ => rfl
      refine ⟨1, ⟨?_,rfl⟩, ?_⟩
      · rcases classify 1 with q | q | q
        · exact (q.2.2 triv).elim
        · exact q.1
        · exact q.1
      · rintro f ⟨ni,he⟩
        rcases classify f with q | q | q
        · exact (ni q.1).elim
        · exact ((parity f q.2.1).1 he).elim
        · exact MonoidHom.ext q.2.2
    obtain ⟨f,⟨hk,he⟩,uniq⟩ := occurs t sq ht
    refine ⟨f,⟨?_,he⟩,?_⟩
    · rcases classify f with q | q | q
      · exact (q.2.1 hk).elim
      · exact q.1
      · exact q.1
    · rintro g ⟨ni,eg⟩
      rcases classify g with q | q | q
      · exact (ni q.1).elim
      · exact uniq g ⟨q.2.1,eg⟩
      · exact (ht (eg.symm.trans (q.2.2 _))).elim
  · rintro ⟨f,⟨ni,rfl⟩,_⟩
    rcases classify f with q | q | q
    · exact (ni q.1).elim
    · exact (parity f q.2.1).2.1
    · rw [q.2.2, one_mul]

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
