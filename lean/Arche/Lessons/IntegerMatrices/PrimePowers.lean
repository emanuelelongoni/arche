import Arche.Lessons.IntegerMatrices.Reduction
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic

/-! Step 3 of `grp.congruence.not-every-subgroup.proof`: a homomorphism from `SL_2(ℤ/m)` onto a
simple group gives one from `SL_2(ℤ/p)` for a prime `p`, unless the simple group is a `p`-group. -/

namespace Arche.Lessons.IntegerMatrices.PrimePowers

open Matrix Function

/-- If a direct product is mapped onto a simple group, one of the factors is. The images of the
factors are normal and generate the group, so they are not all trivial. -/
lemma one_factor {ι : Type*} [Finite ι] [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
    {A : Type*} [Group A] [IsSimpleGroup A] (g : (∀ i, G i) →* A) (hg : Surjective g) :
    ∃ i, Surjective (g.comp (MonoidHom.mulSingle G i)) := by
  by_contra! hno
  -- the image of each factor is normal
  have hn : ∀ i, (g.comp (MonoidHom.mulSingle G i)).range.Normal := fun i => by
    constructor
    rintro _ ⟨a, rfl⟩ b
    obtain ⟨c, rfl⟩ := hg b
    refine ⟨c i * a * (c i)⁻¹, ?_⟩
    change g (Pi.mulSingle i _) = g c * g (Pi.mulSingle i a) * (g c)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.mulSingle_eq_of_ne h]
  have hbot : ∀ i, (g.comp (MonoidHom.mulSingle G i)).range = ⊥ := fun i =>
    ((hn i).eq_bot_or_eq_top).resolve_right fun h => hno i (MonoidHom.range_eq_top.mp h)
  -- the images generate the group
  have hker : ∀ x, x ∈ g.ker := fun x => by
    refine Subgroup.pi_mem_of_mulSingle_mem x fun i => ?_
    have : g (Pi.mulSingle i (x i)) ∈ (g.comp (MonoidHom.mulSingle G i)).range := ⟨x i, rfl⟩
    rw [hbot i] at this
    exact this
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨x, rfl⟩ := hg a
  exact ha (hker x)

/-- Matrices whose entries are lists of residues, as in the Chinese remainder theorem. -/
def glue {ι : Type*} {R : Type*} [CommRing R] {T : ι → Type*} [∀ i, CommRing (T i)]
    (e : R ≃+* ∀ i, T i) : (∀ i, SpecialLinearGroup (Fin 2) (T i)) →* SpecialLinearGroup (Fin 2) R where
  toFun M := ⟨Matrix.of fun a b => e.symm fun i => M i a b, by
    apply e.injective
    funext i
    have := (M i).2
    rw [det_fin_two] at this ⊢
    simpa using this⟩
  map_one' := by
    ext a b
    apply e.injective; funext i
    by_cases h : a = b <;> simp [h, Matrix.one_apply]
  map_mul' M N := by
    apply Subtype.ext
    ext a b
    apply e.injective; funext i
    change e (e.symm fun i => ((M i).1 * (N i).1) a b) i =
      e (((Matrix.of fun a b => e.symm fun i => M i a b) *
        (Matrix.of fun a b => e.symm fun i => N i a b) : Matrix (Fin 2) (Fin 2) R) a b) i
    simp [Matrix.mul_apply]

lemma glue_surjective {ι : Type*} {R : Type*} [CommRing R] {T : ι → Type*} [∀ i, CommRing (T i)]
    (e : R ≃+* ∀ i, T i) : Surjective (glue e) := by
  intro A
  refine ⟨fun i => A.map ((Pi.evalRingHom T i).comp e.toRingHom), ?_⟩
  ext a b
  apply e.injective; funext i
  change e (e.symm fun i => e (A a b) i) i = _
  simp

/-- The first reduction of step 3, by the Chinese remainder theorem. -/
lemma to_prime_power {A : Type*} [Group A] [IsSimpleGroup A] {m : ℕ} (hm : m ≠ 0)
    (g : SpecialLinearGroup (Fin 2) (ZMod m) →* A) (hg : Surjective g) :
    ∃ p k : ℕ, p.Prime ∧ k ≠ 0 ∧
      ∃ h : SpecialLinearGroup (Fin 2) (ZMod (p ^ k)) →* A, Surjective h := by
  classical
  obtain ⟨i, hi⟩ := one_factor (g.comp (glue (ZMod.equivPi m hm))) (hg.comp (glue_surjective _))
  have hp := Nat.mem_primeFactors.mp i.2
  exact ⟨i, m.factorization i, hp.1, (hp.1.factorization_pos_of_dvd hp.2.2 hp.2.1).ne', _, hi⟩

section Kernel
variable {p k : ℕ}

/-- The reduction from `ℤ/p^k` to `ℤ/p`. -/
abbrev red (hk : k ≠ 0) : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p hk) (ZMod p)

/-- The same reduction for matrices. -/
abbrev redM (hk : k ≠ 0) : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k)) →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (red hk).mapMatrix

/-- The matrices `pB` are nilpotent. -/
lemma nilpotent (hk : k ≠ 0) [Fact p.Prime] {b : Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))}
    (hb : (red hk).mapMatrix b = 0) : IsNilpotent b := by
  have : ∀ i j, ∃ c, b i j = (p : ZMod (p ^ k)) * c := fun i j => by
    have h0 : red hk (b i j) = 0 := congrFun (congrFun hb i) j
    have hz : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    rw [← ZMod.natCast_zmod_val (b i j), map_natCast, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨d, hd⟩ := h0
    exact ⟨d, by rw [← ZMod.natCast_zmod_val (b i j), hd]; push_cast; rfl⟩
  choose B hB using this
  have e : b = (p : ZMod (p ^ k)) • Matrix.of B := by ext i j; simp [hB]
  refine ⟨k, ?_⟩
  rw [e, smul_pow]
  have : (p : ZMod (p ^ k)) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (p ^ k)
  rw [this, zero_smul]

/-- The matrices `1 + pB` form a group whose order is a power of `p`. -/
lemma units_pGroup (hk : k ≠ 0) [Fact p.Prime] :
    IsPGroup p (Units.map (redM (p := p) hk).toMonoidHom).ker := by
  have hz : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let r := redM (p := p) hk
  let e : (Units.map r.toMonoidHom).ker ≃ r.toAddMonoidHom.ker :=
    { toFun := fun u => ⟨(u.1 : Matrix _ _ _) - 1, by
        have h : r u.1 = 1 := congrArg Units.val u.2
        change r _ = 0; rw [map_sub, h, map_one, sub_self]⟩
      invFun := fun b => ⟨((nilpotent hk b.2).isUnit_one_add).unit, by
        apply Units.ext
        change r (1 + b.1) = 1
        rw [map_add, map_one, show r b.1 = 0 from b.2, add_zero]⟩
      left_inv := fun u => by apply Subtype.ext; apply Units.ext; simp
      right_inv := fun b => by apply Subtype.ext; simp }
  have hd : Nat.card r.toAddMonoidHom.ker ∣ p ^ (k * 4) := by
    have h := AddSubgroup.card_addSubgroup_dvd_card r.toAddMonoidHom.ker
    have hc : Nat.card (Matrix (Fin 2) (Fin 2) (ZMod (p ^ k))) = p ^ (k * 4) := by
      change Nat.card (Fin 2 → Fin 2 → ZMod (p ^ k)) = _
      simp only [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
      congr 1; ring
    rwa [hc] at h
  exact IsPGroup.of_card_dvd_pow (n := k * 4) (by rw [Nat.card_congr e]; exact hd)

/-- The kernel `Q` of `SL_2(ℤ/p^k) → SL_2(ℤ/p)` is a `p`-group. -/
lemma kernel_pGroup (hk : k ≠ 0) [Fact p.Prime] :
    IsPGroup p (SpecialLinearGroup.map (n := Fin 2) (red (p := p) hk)).ker := by
  let j : (SpecialLinearGroup.map (n := Fin 2) (red (p := p) hk)).ker →*
      (Units.map (redM (p := p) hk).toMonoidHom).ker :=
    ((SpecialLinearGroup.toGL).comp (Subgroup.subtype _)).codRestrict _ fun A => by
      apply Units.ext
      exact congrArg Subtype.val A.2
  refine (units_pGroup hk).of_injective j fun A B h => ?_
  apply Subtype.ext; apply Subtype.ext
  exact congrArg (fun u => u.1.1) h

end Kernel

/-- **Step 3.** If `SL_2(ℤ/m)` is mapped onto a simple group `A`, which is not a `p`-group for any
prime `p`, then `SL_2(ℤ/p)` is mapped onto `A` for some prime `p`. -/
theorem to_prime {A : Type*} [Group A] [IsSimpleGroup A] (hA : ∀ p, p.Prime → ¬ IsPGroup p A)
    {m : ℕ} (hm : m ≠ 0) (g : SpecialLinearGroup (Fin 2) (ZMod m) →* A) (hg : Surjective g) :
    ∃ p : ℕ, p.Prime ∧ ∃ h : SpecialLinearGroup (Fin 2) (ZMod p) →* A, Surjective h := by
  obtain ⟨p, k, hp, hk, h, hh⟩ := to_prime_power hm g hg
  have := Fact.mk hp
  set r := SpecialLinearGroup.map (n := Fin 2) (red (p := p) hk) with hr
  -- the image of `Q` is a normal `p`-subgroup
  have hn : (r.ker.map h).Normal := Subgroup.Normal.map inferInstance h hh
  have hQ : r.ker.map h = ⊥ := by
    refine hn.eq_bot_or_eq_top.resolve_right fun ht => hA p hp ?_
    have := (kernel_pGroup (p := p) hk).map h
    rw [← hr, ht] at this
    exact this.of_equiv Subgroup.topEquiv
  -- the reduction is surjective, so `h` factors through `SL_2(ℤ/p)`
  have hrs : Surjective r := by
    intro B
    obtain ⟨C, rfl⟩ := Reduction.elementary_suffice (Reduction.generated 2 p hp.one_lt.le) B
    refine ⟨SpecialLinearGroup.map (Int.castRingHom (ZMod (p ^ k))) C, ?_⟩
    ext i j
    simp [hr]
  refine ⟨p, hp, r.liftOfSurjective hrs ⟨h, ?_⟩, fun a => ?_⟩
  · exact (Subgroup.map_eq_bot_iff _).mp hQ
  · obtain ⟨x, rfl⟩ := hh a
    exact ⟨r x, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x⟩

end Arche.Lessons.IntegerMatrices.PrimePowers
