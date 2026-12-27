import Mathlib

namespace Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Rationals

open AddSubgroup

/-- The cyclic basis definition (iii) of an internal sum of cyclic subgroups. -/
def SumCyclic (S : AddSubgroup ℚ) : Prop :=
  ∃ X : Set ℚ, 0 ∉ X ∧ AddSubgroup.closure X = S ∧
  ∀ s : Finset ℚ, (s : Set ℚ) ⊆ X → ∀ n : ℚ → ℤ,
    ∑ x ∈ s, n x • x = 0 → ∀ x ∈ s, n x • x = 0

theorem integers {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    AddSubgroup.closure (a '' (s : Set ι)) = zmultiples ((s.gcd fun i => (a i).natAbs : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmultiples_zero_eq_bot]
  | @insert i s _ ih =>
    rw [Finset.coe_insert,Set.image_insert_eq,← Set.singleton_union,AddSubgroup.closure_union,
      ← zmultiples_eq_closure,ih,Int.zmultiples_sup,Finset.gcd_insert]
    simp [Int.gcd]
    rfl

theorem common {ι : Type*} (s : Finset ι) (a : ι → ℤ) (b : ℕ) (_hb : 0 < b) :
    AddSubgroup.closure ((fun i => (a i : ℚ)/b) '' (s : Set ι)) =
      zmultiples ((s.gcd fun i => (a i).natAbs : ℕ) / (b : ℚ)) := by
  let μ : ℤ →+ ℚ := { toFun := fun z => z/b,
                       map_zero' := by simp,
                       map_add' := by intro x y; simp [add_div] }
  have e := congrArg (AddSubgroup.map μ) (integers s a)
  rw [AddMonoidHom.map_closure, Set.image_image, AddMonoidHom.map_zmultiples] at e
  simpa [μ] using e

lemma fg (S : AddSubgroup ℚ) : S.FG ↔ IsAddCyclic S := by
  rw [S.fg_iff,S.isAddCyclic_iff_exists_zmultiples_eq]
  constructor
  · rintro ⟨t,rfl,ht⟩
    let s := ht.toFinset
    let b := ∏ x ∈ s, x.den
    have hb : 0 < b := Finset.prod_pos fun x _ => x.den_pos
    let a := fun x : ℚ => x.num * (↑(b / x.den) : ℤ)
    have eq : (fun i => (a i : ℚ)/b) '' (s : Set ℚ) = (s : Set ℚ) := by
      have he (x : ℚ) (hx : x ∈ s) : (a x : ℚ)/b = x := by
        have hdiv : x.den ∣ b := Finset.dvd_prod_of_mem Rat.den hx
        rw [div_eq_iff (by positivity : (b : ℚ) ≠ 0)]
        simp only [a,Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num,mul_assoc,
          ← Nat.cast_mul,Nat.mul_div_cancel' hdiv]
      ext x
      exact ⟨fun ⟨y,hy,e⟩ => (e.symm.trans (he y hy)).symm ▸ hy,fun hx => ⟨x,hx,he x hx⟩⟩
    have m := common s a b hb
    rw [eq,show (s : Set ℚ) = t from ht.coe_toFinset] at m
    exact ⟨_,m.symm⟩
  · rintro ⟨g,rfl⟩
    exact ⟨{g}, (zmultiples_eq_closure _).symm,Set.finite_singleton _⟩

lemma commonMultiple {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b : ℤ, a • x = b • y ∧ a • x ≠ 0 := by
  refine ⟨y.num * x.den,x.num * y.den,?_,?_⟩
  · simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,mul_assoc,Rat.den_mul_eq_num]
    exact mul_comm _ _
  · simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,mul_assoc,Rat.den_mul_eq_num]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hy))
      (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hx))

theorem meet (H K : AddSubgroup ℚ) (h : H ≠ ⊥) (k : K ≠ ⊥) :
    ∃ z ∈ H, z ∈ K ∧ z ≠ 0 := by
  obtain ⟨x,h0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp h
  obtain ⟨y,k0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp k
  obtain ⟨a,b,e,ne⟩ := commonMultiple (show (x : ℚ) ≠ 0 from fun e => h0 (Subtype.ext e)) (show (y : ℚ) ≠ 0 from fun e => k0 (Subtype.ext e))
  exact ⟨_,H.zsmul_mem x.property a,e.symm ▸ K.zsmul_mem y.property b,ne⟩

theorem indecomp (S : AddSubgroup ℚ) (hs : S ≠ ⊥) : S ≠ ⊥ ∧
    ∀ H K : AddSubgroup ℚ, H ⊔ K = S → H ⊓ K = ⊥ → H = ⊥ ∨ K = ⊥ := by
  refine ⟨hs,fun H K _ hk => ?_⟩
  by_contra! e
  obtain ⟨z,h,k,n⟩ := meet H K e.1 e.2
  exact n (mem_bot.mp (hk ▸ (show z ∈ H ⊓ K from ⟨h,k⟩)))

theorem summands (S : AddSubgroup ℚ) : SumCyclic S ↔ IsAddCyclic S := by
  constructor
  · rintro ⟨X,h0,rfl,ind⟩
    have one : X.Subsingleton := by
      intro x hx y hy
      by_contra ne
      obtain ⟨a,b,e,n⟩ := commonMultiple (show x ≠ 0 from fun h => h0 (h ▸ hx))
        (show y ≠ 0 from fun h => h0 (h ▸ hy))
      have key := ind {x,y} (by simp only [Finset.coe_insert, Finset.coe_singleton]; exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)) (fun z => if z = x then a else -b)
        (by simp only [Finset.sum_insert (by simpa using ne : x ∉ ({y} : Finset ℚ)), Finset.sum_singleton, ite_true, ite_eq_right (Ne.symm ne), neg_smul, e,add_neg_cancel]) x (by simp)
      exact n (by simpa using key)
    exact (fg _).mp ((AddSubgroup.fg_iff _).mpr ⟨X,rfl,one.finite⟩)
  · intro h
    obtain ⟨x,rfl⟩ := S.isAddCyclic_iff_exists_zmultiples_eq.mp h
    by_cases e : x = 0
    · refine ⟨∅,by simp,by simp [e,zmultiples_zero_eq_bot],?_⟩
      simp
    refine ⟨{x},by simp [Ne.symm e],(zmultiples_eq_closure x).symm,?_⟩
    intro s hsub n hn y hy
    have es : s = {y} := by
      have h : y = x := hsub hy
      ext z
      simp only [Finset.mem_singleton]
      exact ⟨fun hz => (show z = x from hsub hz).trans h.symm,fun hz => hz.symm ▸ hy⟩
    simpa [es] using hn

def Full (S : AddSubgroup ℚ) (p : ℕ) : Prop := ∀ x ∈ S, ∃ y ∈ S, p • y = x

lemma obstruction (S : AddSubgroup ℚ) (hs : S ≠ ⊥) (p : ℕ) (hp : 2 ≤ p)
    (h : Full S p) : ¬ IsAddCyclic S := by
  intro hc
  obtain ⟨x,rfl⟩ := S.isAddCyclic_iff_exists_zmultiples_eq.mp hc
  have hx : x ≠ 0 := fun e => hs (zmultiples_eq_bot.mpr e)
  obtain ⟨_,⟨k,rfl⟩,he⟩ := h x (mem_zmultiples x)
  change p • (k • x) = x at he
  rw [nsmul_eq_mul,zsmul_eq_mul,← mul_assoc] at he
  have h1 : (p : ℚ) * k = 1 := mul_right_cancel₀ hx (he.trans (one_mul x).symm)
  have hz : (p : ℤ) * k = 1 := by exact_mod_cast h1
  have hn := congrArg Int.natAbs hz
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] at hn
  have : p ∣ 1 := ⟨_,hn.symm⟩
  exact (by omega : p ≠ 1) (Nat.dvd_one.mp this)

/-- Z[1/m] as the subgroup of rationals with an integer numerator over a power of m. -/
def inverted (m : ℕ) (hm : 2 ≤ m) : AddSubgroup ℚ where
  carrier := {x | ∃ (a : ℤ) (k : ℕ), x = (a : ℚ)/(m : ℚ)^k}
  zero_mem' := ⟨0,0,by simp⟩
  neg_mem' := by
    rintro _ ⟨a,k,rfl⟩
    exact ⟨-a,k,by simp [neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨a,k,rfl⟩ ⟨b,j,rfl⟩
    refine ⟨a*m^j+b*m^k,k+j,?_⟩
    push_cast
    rw [pow_add]
    have hm' : (m : ℚ) ≠ 0 := by positivity
    field_simp

theorem noncyclicInverted (m : ℕ) (hm : 2 ≤ m) : ¬ IsAddCyclic (inverted m hm) := by
  obtain ⟨p,hp,d,hmd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have ne : inverted m hm ≠ ⊥ := by
    intro e
    have h : (1 : ℚ) ∈ inverted m hm := ⟨1,0,by simp⟩
    rw [e,mem_bot] at h
    exact one_ne_zero h
  apply obstruction _ ne p hp.two_le
  rintro _ ⟨a,k,rfl⟩
  refine ⟨_,⟨a*d,k+1,rfl⟩,?_⟩
  rw [nsmul_eq_mul,pow_succ]
  push_cast
  have m0 : (m : ℚ) ≠ 0 := by positivity
  field_simp
  have hm' : (m : ℚ) = p*d := by exact_mod_cast hmd
  rw [hm']
  ring

theorem noncyclicQ : ¬ IsAddCyclic (⊤ : AddSubgroup ℚ) := by
  apply obstruction _ top_ne_bot 2 le_rfl
  exact fun x _ => ⟨x/2,mem_top _,by rw [nsmul_eq_mul]; norm_num; ring⟩

theorem certificate :
    (∀ (k : ℕ) (a : Fin k → ℤ) (b : ℕ), 0 < b →
      AddSubgroup.closure (Set.range (fun i => (a i : ℚ)/b)) =
        zmultiples ((Finset.univ.gcd fun i => (a i).natAbs : ℕ) / (b : ℚ))) ∧
    (∀ H K : AddSubgroup ℚ, H ≠ ⊥ → K ≠ ⊥ → ∃ z ∈ H, z ∈ K ∧ z ≠ 0) ∧
    (∀ S : AddSubgroup ℚ, S ≠ ⊥ → S ≠ ⊥ ∧
      ∀ H K : AddSubgroup ℚ, H ⊔ K = S → H ⊓ K = ⊥ → H = ⊥ ∨ K = ⊥) ∧
    (∀ S : AddSubgroup ℚ, (SumCyclic S ↔ IsAddCyclic S) ∧ (S.FG ↔ IsAddCyclic S)) ∧
    (∀ S : AddSubgroup ℚ, S ≠ ⊥ → ∀ p : ℕ, p.Prime → Full S p → ¬ IsAddCyclic S) ∧
    ¬ IsAddCyclic ℚ ∧ (∀ m : ℕ, ∀ hm : 2 ≤ m, ¬ IsAddCyclic (inverted m hm)) := by
  refine ⟨fun k a b hb => ?_,meet,indecomp,fun S => ⟨summands S,fg S⟩,
    fun S hs p hp => obstruction S hs p hp.two_le,?_,noncyclicInverted⟩
  · simpa only [Finset.coe_univ,Set.image_univ] using common Finset.univ a b hb
  · exact fun h => noncyclicQ ((AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mpr
      (isAddCyclic_iff_exists_zmultiples_eq_top.mp h))

theorem noTwo :
    (∀ S : AddSubgroup ℚ, ¬ IsAddCyclic S → ¬ SumCyclic S) ∧
    ¬ SumCyclic ⊤ ∧ ∀ m : ℕ, ∀ hm : 2 ≤ m, ¬ SumCyclic (inverted m hm) :=
  ⟨fun S => mt (summands S).mp,mt (summands _).mp noncyclicQ,
    fun m hm => mt (summands _).mp (noncyclicInverted m hm)⟩

end Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Rationals
