import Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Invariants
namespace Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Classification

open Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Invariants
open scoped Classical
noncomputable section

abbrev Seq := Nat.Primes → ℕ∞
def heights (S : Groups) : Seq :=
  fun p => ⨆ k : ℕ, ⨆ _ : p.val^k ∈ D S, (k : ℕ∞)
def allowed (M : Seq) : Set ℕ := {d | 0 < d ∧ ∀ p : Nat.Primes, (d.factorization p.val : ℕ∞) ≤ M p}
def admissible (r : ℕ) (M : Seq) := ∀ p : Nat.Primes, p.val ∣ r → M p = 0

lemma height (S : Groups) (p : Nat.Primes) (k : ℕ) : (k : ℕ∞) ≤ heights S p ↔ p.val^k ∈ D S := by
  constructor
  · cases k with
    | zero => simp [oneD S]
    | succ k =>
      intro hk
      by_contra h
      have bound : heights S p ≤ (k : ℕ∞) := by
        apply iSup_le
        intro i
        apply iSup_le
        intro hi
        apply ENat.natCast_le_natCast.mpr
        exact le_of_not_gt fun e => h (divisor S hi (pow_dvd_pow _ e))
      have := ENat.natCast_le_natCast.mp (hk.trans bound)
      omega
  · exact fun h => le_iSup₂_of_le k h le_rfl

lemma denominators (S : Groups) : D S = allowed (heights S) := by
  ext d
  constructor
  · intro hd
    exact ⟨den_pos S hd,fun p => (height S p _).mpr (divisor S hd
      ((p.property.pow_dvd_iff_le_factorization (den_pos S hd).ne').mpr le_rfl))⟩
  · rintro ⟨hd,h⟩
    exact (powers S hd).mpr fun p hp _ => (height S ⟨p,hp⟩ _).mp (h ⟨p,hp⟩)

lemma valid (S : Groups) : admissible (z S) (heights S) := by
  intro p hp
  have h : ¬ (1 : ℕ∞) ≤ heights S p := by
    intro ha
    have hb := (height S p 1).mp (by simpa using ha)
    rw [pow_one] at hb
    exact p.property.coprime_iff_not_dvd.mp (coprime S hb).symm hp
  exact le_antisymm (ENat.lt_natCast_add_one_iff (n := 0) |>.mp (by simpa using lt_of_not_ge h)) zero_le

lemma okOne (M : Seq) : 1 ∈ allowed M := ⟨by decide,fun p => by simp⟩
lemma okDvd {M : Seq} {a b : ℕ} (hb : b ∈ allowed M) (h : a ∣ b) : a ∈ allowed M := by
  have ha := Nat.pos_of_dvd_of_pos h hb.1
  exact ⟨ha,fun p => (ENat.natCast_le_natCast.mpr
    ((Nat.factorization_le_iff_dvd ha.ne' hb.1.ne').mpr h p.val)).trans (hb.2 p)⟩

lemma okLcm {M : Seq} {a b : ℕ} (ha : a ∈ allowed M) (hb : b ∈ allowed M) :
    a.lcm b ∈ allowed M := by
  refine ⟨Nat.lcm_pos ha.1 hb.1,fun p => ?_⟩
  rw [Nat.factorization_lcm ha.1.ne' hb.1.ne',Finsupp.sup_apply]
  exact (max_choice (a.factorization p.val) (b.factorization p.val)).elim
    (fun h => h.symm ▸ ha.2 p) (fun h => h.symm ▸ hb.2 p)

lemma okPow (M : Seq) (p : Nat.Primes) (k : ℕ) :
    p.val^k ∈ allowed M ↔ (k : ℕ∞) ≤ M p := by
  constructor
  · intro h
    simpa [p.property.factorization_pow] using h.2 p
  · intro h
    refine ⟨pow_pos p.property.pos _,fun q => ?_⟩
    by_cases eq : p = q
    · subst q
      simpa [p.property.factorization_pow] using h
    · have hne : p.val ≠ q.val := fun he => eq (Subtype.ext he)
      simp [p.property.factorization_pow,hne]

def model (r : ℕ) (M : Seq) : AddSubgroup ℚ where
  carrier := {x | ∃ d ∈ allowed M, ∃ a : ℤ, x = (a : ℚ)*r/d}
  zero_mem' := ⟨1,okOne M,0,by simp⟩
  neg_mem' := by
    rintro _ ⟨d,h,a,rfl⟩
    exact ⟨d,h,-a,by simp [neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨d,hd,a,rfl⟩ ⟨b,hb,c,rfl⟩
    have hl := okLcm hd hb
    obtain ⟨u,hu⟩ := Nat.dvd_lcm_left d b
    obtain ⟨v,hv⟩ := Nat.dvd_lcm_right d b
    refine ⟨_,hl,a*u+c*v,?_⟩
    have pd := hd.1
    have pb := hb.1
    have pl := hl.1
    have e (a : ℤ) (x y : ℕ) (hx : 0 < x) (hy : d.lcm b = x*y) :
        (a : ℚ)*r/x = (a*y : ℚ)*r/(d.lcm b : ℕ) := by
      have hy' : 0 < y := Nat.pos_of_mul_pos_left (hy ▸ pl)
      rw [hy,Nat.cast_mul]
      field_simp
    rw [e a d u pd hu,e c b v pb hv]
    push_cast
    ring

lemma scaling (r : ℕ) (M : Seq) (x : ℚ) :
    x ∈ model r M ↔ ∃ y ∈ model 1 M, x = r*y := by
  constructor
  · rintro ⟨d,h,a,rfl⟩
    exact ⟨(a : ℚ)/d,⟨d,h,a,by simp⟩,by ring⟩
  · rintro ⟨_,⟨d,h,a,rfl⟩,rfl⟩
    exact ⟨d,h,a,by push_cast; ring⟩

lemma base (r : ℕ) (M : Seq) : (r : ℚ) ∈ model r M := ⟨1,okOne M,1,by simp⟩
def group (r : ℕ) (hr : 0 < r) (M : Seq) : Groups :=
  ⟨model r M,by
    intro he
    have h := base r M
    rw [he,AddSubgroup.mem_bot] at h
    exact (by positivity : (r : ℚ) ≠ 0) h⟩

variable {r : ℕ} {M : Seq} (hr : 0 < r) (hm : admissible r M)
lemma relprime (h : admissible r M) {d : ℕ} (hd : d ∈ allowed M) : Nat.Coprime r d := by
  apply Nat.coprime_of_dvd
  intro p hp hp1 hp2
  have hy := hd.2 ⟨p,hp⟩
  rw [h ⟨p,hp⟩ hp1] at hy
  have hz := (hp.dvd_iff_one_le_factorization hd.1.ne').mp hp2
  exact (by simpa using (ENat.natCast_le_natCast.mpr hz).trans hy : False)

lemma denom {d : ℕ} {a : ℤ} (hd : 0 < d) (ha : a.natAbs.Coprime d) :
    ((a : ℚ)/d).den = d := by
  have h := Rat.den_div_eq_of_coprime (a := a) (b := d) (by positivity) (by simpa)
  simpa using h

include hm in
lemma cancel {x : ℚ} (h : x ∈ model r M) :
    ∃ a : ℤ, x.den ∈ allowed M ∧ x = (a : ℚ)*r/x.den := by
  obtain ⟨d,hd,a,rfl⟩ := h
  let y := (a : ℚ)/d
  have hdvd : y.den ∣ d := by
    have h := Rat.den_dvd a d
    rw [Rat.divInt_eq_div,Int.cast_natCast] at h
    exact Int.natCast_dvd_natCast.mp h
  have hy := okDvd hd hdvd
  have eq : (a : ℚ)*r/d = ((y.num * (r : ℤ) : ℤ) : ℚ)/y.den := by
    push_cast
    rw [mul_comm (y.num : ℚ), mul_div_assoc (r : ℚ), y.num_div_den]
    unfold y
    ring
  have e := denom (a := y.num * r) hy.1 (by
    simpa [Int.natAbs_mul] using y.reduced.mul_left (relprime hm hy))
  rw [eq,e]
  exact ⟨y.num,hy,by push_cast; rfl⟩

include hr hm in
lemma recover : z (group r hr M) = r ∧ D (group r hr M) = allowed M ∧
    heights (group r hr M) = M := by
  let S := group r hr M
  have hz : z S = r := by
    apply le_antisymm (least S hr (base _ _))
    obtain ⟨a,_,he⟩ := cancel hm (x := z S) (member S)
    simp at he
    have h : (z S : ℤ) = a*r := by exact_mod_cast he
    have hd : (r : ℤ) ∣ z S := ⟨a,by rw [mul_comm,h]⟩
    exact Nat.le_of_dvd (positive S) (by exact_mod_cast hd)
  have hd : D S = allowed M := by
    ext d
    constructor
    · rintro ⟨a,hp,hc,h⟩
      obtain ⟨_,e,_⟩ := cancel hm h
      rwa [denom hp hc] at e
    · intro h
      exact ⟨r,h.1,by simpa using relprime hm h,⟨d,h,1,by simp⟩⟩
  refine ⟨hz,hd,?_⟩
  funext p
  change heights S p = M p
  apply le_antisymm <;> apply ENat.forall_natCast_le_iff_le.mp <;> intro a <;>
    rw [height,hd,okPow] <;> exact id


lemma restore (S : Groups) : S.val = model (z S) (heights S) := by
  ext x
  rw [(sets S x).2,denominators S]
  rfl

abbrev Pairs := {t : ℕ × Seq // 0 < t.1 ∧ admissible t.1 t.2}
def readPair (S : Groups) : Pairs := ⟨(z S,heights S),positive S,valid S⟩
def make (t : Pairs) : Groups := group t.val.1 t.property.1 t.val.2
def classification : Groups ≃ Pairs where
  toFun := readPair
  invFun := make
  left_inv S := Subtype.ext (restore S).symm
  right_inv t := by
    have e := recover t.property.1 t.property.2
    exact Subtype.ext (Prod.ext e.1 e.2.2)

def bad : Seq := fun p => if p.val = 2 then 1 else 0
lemma smallDen (d : ℕ) : d ∈ allowed bad ↔ d ∣ 2 := by
  constructor
  · intro h
    apply (Nat.factorization_le_iff_dvd h.1.ne' (by decide : 2 ≠ 0)).mp
    intro p
    by_cases hp : Nat.Prime p
    · have h1 := h.2 ⟨p,hp⟩
      by_cases e : p = 2
      · subst p
        simpa [bad,Nat.prime_two.factorization_self] using h1
      · have hn : ¬p ∣ 2 := fun hd => e ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
        simpa [bad,e,Nat.factorization_eq_zero_of_not_dvd hn] using h1
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro h
    apply okDvd (b := 2) _ h
    refine ⟨by decide,fun p => ?_⟩
    by_cases e : p.val = 2
    · simp [bad,e,Nat.prime_two.factorization_self]
    · have hn : ¬p.val ∣ 2 := fun hd => e ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp hd)
      simp [bad,e,Nat.factorization_eq_zero_of_not_dvd hn]

lemma exampleInt : model 2 bad = AddSubgroup.zmultiples (1 : ℚ) := by
  ext x
  constructor
  · rintro ⟨d,hd,a,rfl⟩
    have hp := hd.1
    obtain ⟨c,hc⟩ := (smallDen d).mp hd
    exact ⟨a*c,by dsimp only; rw [zsmul_eq_mul,hc]; push_cast; field_simp⟩
  · rintro ⟨a,rfl⟩
    exact ⟨2,(smallDen 2).mpr dvd_rfl,a,by dsimp only; rw [zsmul_eq_mul]; norm_num⟩

theorem certificate :
    (∀ S : Groups, D S = allowed (heights S) ∧ admissible (z S) (heights S) ∧
      S.val = model (z S) (heights S) ∧
      ∀ x : ℚ, x ∈ S.val ↔ ∃ d ∈ allowed (heights S), ∃ q : ℤ, q.natAbs.Coprime d ∧
        x = (q : ℚ)*z S/d) ∧
    (∀ r : ℕ, ∀ hr : 0 < r, ∀ M : Seq,
      (∀ x : ℚ, x ∈ model r M ↔ ∃ y ∈ model 1 M, x = r*y) ∧
      (admissible r M → z (group r hr M) = r ∧ D (group r hr M) = allowed M ∧
        heights (group r hr M) = M)) ∧
    Function.Bijective readPair ∧ Function.LeftInverse make readPair ∧
    Function.RightInverse make readPair ∧
    ¬admissible 2 bad ∧ (∀ d, d ∈ allowed bad ↔ d ∣ 2) ∧
    model 2 bad = AddSubgroup.zmultiples (1 : ℚ) ∧
    z (group 2 (by decide) bad) = 1 ∧ heights (group 2 (by decide) bad) = 0 := by
  refine ⟨fun S => ⟨denominators S,valid S,restore S,fun x => ?_⟩,
    fun r h M => ⟨scaling r M,recover h⟩,
    classification.bijective,classification.left_inv,classification.right_inv,
    ?_,smallDen,exampleInt,?_⟩
  · rw [← denominators]
    exact (sets S x).1
  · intro h
    simpa [bad] using h ⟨2,Nat.prime_two⟩ dvd_rfl
  · let S := group 2 (by decide) bad
    have he : S.val = AddSubgroup.zmultiples (1 : ℚ) := exampleInt
    have hz : z S = 1 := le_antisymm (least S (by decide) (by
      rw [he,Nat.cast_one];exact AddSubgroup.mem_zmultiples _)) (positive S)
    refine ⟨hz,?_⟩
    funext p
    change heights S p = 0
    apply le_antisymm _ zero_le
    apply ENat.forall_natCast_le_iff_le.mp
    intro k hk
    obtain ⟨a,hd,hc,ha⟩ := (height S p k).mp hk
    rw [he] at ha
    obtain ⟨b,hb⟩ := ha
    dsimp only at hb
    have h1 := denom hd hc
    rw [← hb,zsmul_eq_mul,mul_one,Rat.den_intCast] at h1
    have hk0 : k = 0 := by
      by_contra e
      exact p.property.not_dvd_one (h1.symm ▸ dvd_pow_self p.val e : p.val ∣ 1)
    simp [hk0]

end

end Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Classification
