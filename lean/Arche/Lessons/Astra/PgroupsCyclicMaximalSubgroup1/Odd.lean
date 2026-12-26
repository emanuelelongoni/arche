import Mathlib

namespace Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Odd

variable {p m : ℕ} [Fact p.Prime]

abbrev U (p m : ℕ) := (ZMod (p^m))ˣ

def red (p : ℕ) {m : ℕ} (hm : 1 ≤ m) : U p m →* (ZMod p)ˣ :=
  ZMod.unitsMap (dvd_pow_self _ (by omega : m ≠ 0))

def principal (p m : ℕ) : U p m :=
  ZMod.unitOfCoprime (1+p) (Nat.Coprime.pow_right m (by rw [add_comm,Nat.coprime_self_add_left]; simp))

lemma size (hm : 1 ≤ m) : Nat.card (U p m) = p^(m-1) * (p-1) := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow (Fact.out) hm]

lemma principal_in (hm : 1 ≤ m) : principal p m ∈ (red p hm).ker := by
  rw [MonoidHom.mem_ker,red,ZMod.unitsMap_def,← Units.val_inj,Units.coe_map,Units.val_one,
    principal,ZMod.coe_unitOfCoprime]
  simp [-ZMod.castHom_apply]

lemma principal_order (hm : 1 ≤ m)
    (hc : ∀ j : ℕ, (1+p)^(p^j) ≡ 1 + p^(j+1) [MOD p^(j+2)]) :
    orderOf (principal p m) = p^(m-1) := by
  have hp := (Fact.out : p.Prime)
  have conv (k : ℕ) : (principal p m)^k = 1 ↔ (1+p)^k ≡ 1 [MOD p^m] := by
    rw [← Units.val_inj,Units.val_pow_eq_pow_val,principal,ZMod.coe_unitOfCoprime,Units.val_one,
      ← Nat.cast_pow,← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
  have top : (principal p m)^(p^(m-1)) = 1 := by
    rw [conv]
    have h := (hc (m-1)).of_dvd (pow_dvd_pow p (by omega : m ≤ m-1+2))
    rw [Nat.sub_add_cancel hm] at h
    exact h.trans (by simp [Nat.ModEq])
  obtain _|_|j := m
  · omega
  · simp only [Nat.sub_self,pow_zero,pow_one] at top ⊢
    rw [top,orderOf_one]
  · apply orderOf_eq_prime_pow _ top
    rw [conv]
    intro h
    have e := (hc j).symm.trans h
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,add_eq_left,
      ZMod.natCast_eq_zero_iff] at e
    exact (not_le_of_gt (pow_lt_pow_right₀ hp.one_lt (by omega : j+1 < j+2)))
      (Nat.le_of_dvd (pow_pos hp.pos _) e)

lemma principal_group (hm : 1 ≤ m) (ord : orderOf (principal p m) = p^(m-1)) :
    Subgroup.zpowers (principal p m) = (red p hm).ker := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (principal_in hm))
  rw [Nat.card_zpowers,ord]
  have e := (red p hm).ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr (show Function.Surjective (red p hm) from ZMod.unitsMap_surjective _),
    Subgroup.card_top,size hm,Nat.card_eq_fintype_card (α := (ZMod p)ˣ),ZMod.card_units] at e
  exact (Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) e).le

lemma cyclic (hm : 1 ≤ m) (ord : orderOf (principal p m) = p^(m-1)) : IsCyclic (U p m) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨a,ha⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod p)ˣ)
  obtain ⟨g,hg⟩ := (show Function.Surjective (red p hm) from ZMod.unitsMap_surjective _) a
  have dv := orderOf_map_dvd (red p hm) g
  rw [hg,ha,Nat.card_eq_fintype_card,ZMod.card_units] at dv
  have h := orderOf_pow_orderOf_div (orderOf_pos g).ne' dv
  apply isCyclic_iff_exists_orderOf_eq_natCard.mpr
  refine ⟨principal p m * g^(orderOf g / (p-1)),?_⟩
  rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime,ord,h,size hm]
  rw [ord,h]
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos one_pos)

def entry (p m : ℕ) (k : Fin p) : ZMod (p^m) := 1 + ↑(k.val * p^(m-1))

lemma injective (hm : 1 ≤ m) : Function.Injective (entry p m) := by
  have hp := (Fact.out : p.Prime)
  have lt (i : Fin p) : i.val*p^(m-1) < p^m :=
    calc
      _ < p*p^(m-1) := Nat.mul_lt_mul_of_pos_right i.isLt (pow_pos hp.pos _)
      _ = p^m := by rw [← pow_succ',Nat.sub_add_cancel hm]
  intro i j h
  have e := congrArg ZMod.val (add_left_cancel (show (1 : ZMod (p^m)) + ↑(i.val * p^(m-1)) =
    1 + ↑(j.val * p^(m-1)) from h))
  rw [ZMod.val_natCast_of_lt (lt i),ZMod.val_natCast_of_lt (lt j)] at e
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) e)

omit [Fact p.Prime] in
lemma candidate (hm : 2 ≤ m) (k : Fin p) : entry p m k ^ p = 1 := by
  let d : ZMod (p^m) := ↑(k.val * p^(m-1))
  have dd : d*d = 0 := by
    unfold d
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,mul_mul_mul_comm,← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have aux (n : ℕ) : (1+d)^n = 1 + n*d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,Nat.cast_succ,add_mul,mul_assoc _ d,mul_add d,dd]
      ring
  change (1+d)^p = _
  rw [aux,add_eq_left]
  unfold d
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega)]
  exact dvd_mul_left _ _

lemma roots (hm : 2 ≤ m) [IsCyclic (U p m)] :
    (∀ x : ZMod (p^m), x^p = 1 ↔ ∃ k, entry p m k = x) ∧
    ∀ (k : Fin p) (x : U p m), x.val = entry p m k → (orderOf x = p ↔ k.val ≠ 0) := by
  have hp := (Fact.out : p.Prime)
  let f : Fin p → {x : U p m // x^p = 1} := fun k =>
    ⟨(IsUnit.of_pow_eq_one (candidate hm k) hp.ne_zero).unit,Units.ext (candidate hm k)⟩
  have inj : Function.Injective f := fun i j h =>
    injective (by omega : 1 ≤ m) (congrArg (fun y => y.val.val) h)
  have bij := inj.bijective_of_nat_card_le (by
    rw [Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le hp.pos)
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := bij.2 ⟨(IsUnit.of_pow_eq_one hx hp.ne_zero).unit,Units.ext hx⟩
      exact ⟨k,congrArg (fun y => y.val.val) hk⟩
    · rintro ⟨k,rfl⟩; exact candidate hm k
  intro k x ex
  have eq : x = (f k).val := Units.ext ex
  have zero : (f ⟨0,hp.pos⟩).val = 1 := by
    apply Units.ext
    change entry p m ⟨0,hp.pos⟩ = 1
    simp [entry]
  rw [eq,orderOf_eq_prime_iff,and_iff_right (f k).property]
  constructor
  · intro h a
    exact h ((congrArg (fun j => (f j).val) (Fin.ext a : k = ⟨0,hp.pos⟩)).trans zero)
  · intro h a
    exact h (congrArg Fin.val (inj (show f k = f ⟨0,hp.pos⟩ from Subtype.ext (a.trans zero.symm))))

def Result (p : ℕ) {m : ℕ} (hm : 1 ≤ m) : Prop :=
  Nat.card (U p m) = p^(m-1) * (p-1) ∧ IsCyclic (U p m) ∧
  (principal p m).val = 1 + (p : ZMod (p^m)) ∧ orderOf (principal p m) = p^(m-1) ∧
  Subgroup.zpowers (principal p m) = (red p hm).ker ∧ Nat.card (red p hm).ker = p^(m-1) ∧
  (∀ x : U p m, x ∈ (red p hm).ker ↔ (x.val.val : ZMod p) = 1) ∧
  (2 ≤ m → Function.Injective (entry p m) ∧
    (∀ x : ZMod (p^m), x^p = 1 ↔ ∃ k, entry p m k = x) ∧
    ∀ (k : Fin p) (x : U p m), x.val = entry p m k → (orderOf x = p ↔ k.val ≠ 0))

theorem certificate (hm : 1 ≤ m)
    (hc : ∀ j : ℕ, (1+p)^(p^j) ≡ 1 + p^(j+1) [MOD p^(j+2)]) : Result p hm := by
  have ord := principal_order hm hc
  have eq := principal_group hm ord
  have cyc := cyclic hm ord
  refine ⟨size hm,cyc,by simp [principal],ord,eq,?_,?_,fun h => ⟨injective hm,roots h⟩⟩
  · rw [← eq,Nat.card_zpowers,ord]
  · intro x
    rw [MonoidHom.mem_ker,red,← Units.val_inj,ZMod.unitsMap_val,ZMod.cast_eq_val,Units.val_one]

end Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Odd
