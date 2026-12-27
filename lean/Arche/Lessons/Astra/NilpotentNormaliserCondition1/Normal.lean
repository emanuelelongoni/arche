import Mathlib
import Arche.Lessons.Nilpotent.DihedralLowerSeries


namespace Arche.Lessons.Astra.NilpotentNormaliserCondition1.Normal

open Group Subgroup
variable {G : Type*} [Group G]

lemma beyond {H D : Subgroup G} (out : ¬ D ≤ H) (central : ⁅D,⊤⁆ ≤ H) :
    H < normalizer H := by
  have le : D ≤ normalizer H := le_normalizer_iff_commutator_le_right.mpr
    ((commutator_mono le_rfl le_top).trans central)
  exact lt_iff_le_not_ge.mpr ⟨le_normalizer,fun ge => out (le.trans ge)⟩

lemma first (H : Subgroup G) (outside : ∃ n, ¬ upperCentralSeries G n ≤ H) :
    H < normalizer H := by
  classical
  have e := Nat.find_spec outside
  generalize he : Nat.find outside = n at e
  cases n with
  | zero => exact (e bot_le).elim
  | succ n =>
    have prev : upperCentralSeries G n ≤ H :=
      not_not.mp (Nat.find_min outside (show n < Nat.find outside by omega))
    exact beyond e ((commutator_upperCentralSeries_top_le G n).trans prev)

lemma upper [IsNilpotent G] : NormalizerCondition G := by
  intro H h
  exact first H ⟨nilpotencyClass G,by rw [upperCentralSeries_nilpotencyClass]; exact h.not_ge⟩

lemma lower [IsNilpotent G] : NormalizerCondition G := by
  classical
  intro H h
  have enter : ∃ n, (⊤ : Subgroup G).lowerCentralSeries n ≤ H :=
    ⟨nilpotencyClass G,by rw [lowerCentralSeries_nilpotencyClass]; exact bot_le⟩
  have e := Nat.find_spec enter
  generalize he : Nat.find enter = n at e
  cases n with
  | zero => exact (h.not_ge e).elim
  | succ n =>
    exact beyond (Nat.find_min enter (show n < Nat.find enter by omega)) e

lemma quotient [IsNilpotent G] : NormalizerCondition G := by
  apply @nilpotent_center_quotient_ind (fun T _ _ => NormalizerCondition T) G _ _
  · intro T _ _ H h
    exact (h.ne (Subsingleton.elim _ _)).elim
  · intro T _ _ ih H h
    by_cases z : center T ≤ H
    · let q := QuotientGroup.mk' (center T)
      have k : q.ker ≤ H := by simpa [q] using z
      have onto : Function.Surjective q := QuotientGroup.mk_surjective
      have back : (H.map q).comap q = H := comap_map_eq_self k
      have prop : H.map q < ⊤ := lt_top_iff_ne_top.mpr fun e => h.ne (by
        rw [← back,e,comap_top])
      have strict := ih _ prop
      have lift : (H.map q).comap q < (normalizer (H.map q)).comap q :=
        lt_of_le_of_ne (comap_mono strict.le) (fun e => strict.ne (comap_injective onto e))
      rwa [comap_normalizer_eq_of_surjective _ onto,back] at lift
    · exact lt_iff_le_not_ge.mpr ⟨le_normalizer,fun ge => z ((center_le_normalizer H).trans ge)⟩

open Arche.Lessons.Nilpotent.DihedralLowerSeries

-- Every element of this subgroup lies in some finite upper term of the ambient product.
abbrev D (i : ℕ) := DihedralGroup (2^(i+1))
abbrev W := ∀ i, D i
def K := ⨆ n, upperCentralSeries W n

lemma loc : NormalizerCondition K := by
  intro H h
  apply first
  by_contra! all
  have restrict (n : ℕ) (x : K) (hx : x.val ∈ upperCentralSeries W n) :
      x ∈ upperCentralSeries K n := by
    induction n generalizing x with
    | zero =>
      rw [upperCentralSeries_zero,mem_bot] at hx ⊢
      exact Subtype.ext hx
    | succ n ih =>
      apply mem_upperCentralSeries_succ_iff.mpr
      exact fun y => ih _ (mem_upperCentralSeries_succ_iff.mp hx y.val)
  apply h.not_ge
  intro x _
  obtain ⟨n,hn⟩ := (mem_iSup_of_directed (upperCentralSeries_mono W).directed_le).mp x.property
  exact all n (restrict n x hn)

def proj (i : ℕ) : K →* D i where
  toFun x := x.val i
  map_one' := rfl
  map_mul' _ _ := rfl

lemma onto (i : ℕ) : Function.Surjective (proj i) := by
  have single (n : ℕ) (x : W) (supp : ∀ j, j ≠ i → x j = 1)
      (hx : x i ∈ upperCentralSeries (D i) n) : x ∈ upperCentralSeries W n := by
    induction n generalizing x with
    | zero =>
      rw [upperCentralSeries_zero,mem_bot] at hx ⊢
      funext j
      by_cases h : j = i
      · subst j; exact hx
      · exact supp j h
    | succ n ih =>
      apply mem_upperCentralSeries_succ_iff.mpr
      intro y
      apply ih
      · intro j ne
        change x j * y j * (x j)⁻¹ * (y j)⁻¹ = 1
        rw [supp j ne]; simp
      · exact mem_upperCentralSeries_succ_iff.mp hx (y i)
  intro x
  have nil : IsNilpotent (D i) := (class_dihedral (Nat.succ_pos i)).1
  let z : W := Pi.mulSingle i x
  have e : z i = x := Pi.mulSingle_eq_same _ _
  have mem := single (nilpotencyClass (D i)) z (fun _ ne => Pi.mulSingle_eq_of_ne ne _)
    (by rw [upperCentralSeries_nilpotencyClass]; exact mem_top _)
  exact ⟨⟨z,le_iSup (upperCentralSeries W) _ mem⟩,e⟩

lemma unbounded : ¬ IsNilpotent K := by
  intro h
  have le := nilpotencyClass_le_of_surjective (proj (nilpotencyClass K)) (onto _)
  have e : nilpotencyClass (D (nilpotencyClass K)) = nilpotencyClass K + 1 :=
    (class_dihedral (Nat.succ_pos _)).2
  rw [e] at le
  omega

lemma converse [Finite G] : NormalizerCondition G → IsNilpotent G :=
  (Group.isNilpotent_of_finite_tfae (G := G)).out 2 1 |>.mp

abbrev S := Equiv.Perm (Fin 3)
lemma solv : Group.IsSolvable S ∧ ¬ NormalizerCondition S := by
  constructor
  · let s := Equiv.Perm.sign (α := Fin 3)
    have card : Nat.card s.ker = 3 := by
      change Nat.card (alternatingGroup (Fin 3)) = 3
      rw [nat_card_alternatingGroup,Nat.card_fin]; rfl
    have := isCyclic_of_prime_card card
    exact Group.isSolvable_of_ker_le_range s.ker.subtype s fun g hg => ⟨⟨g,hg⟩,rfl⟩
  intro n
  have := converse n
  let a : S := Equiv.swap 0 1
  let b : S := a * Equiv.swap 1 2
  have ha : orderOf a = 2 := orderOf_eq_prime (by unfold a; decide) (by unfold a; decide)
  have hb : orderOf b = 3 := orderOf_eq_prime (by unfold b a; decide) (by unfold b a; decide)
  have eq := (IsNilpotent.commute_of_orderOf_coprime (x := a) (y := b)
    (by rw [ha,hb];decide)).eq
  exact (by unfold b a;decide : a*b ≠ b*a) eq

universe u

def Claim : Prop :=
  (∀ (T : Type u) [Group T] [IsNilpotent T], NormalizerCondition T) ∧
  (∀ (T : Type u) [Group T] [Finite T], NormalizerCondition T → IsNilpotent T) ∧
  (Group.IsSolvable S ∧ ¬ NormalizerCondition S) ∧
  (Infinite K ∧ NormalizerCondition K ∧ ¬ IsNilpotent K)

lemma assemble (proof : ∀ (T : Type u) [Group T] [IsNilpotent T], NormalizerCondition T) :
    Claim.{u} :=
  ⟨proof,fun _ _ _ => converse,solv,⟨fun _ => unbounded (converse loc)⟩,loc,unbounded⟩

theorem firstUpper : Claim.{u} := assemble.{u} fun _ _ _ => upper
theorem throughCenter : Claim.{u} := assemble.{u} fun _ _ _ => quotient
theorem lastLower : Claim.{u} := assemble.{u} fun _ _ _ => lower

end Arche.Lessons.Astra.NilpotentNormaliserCondition1.Normal
