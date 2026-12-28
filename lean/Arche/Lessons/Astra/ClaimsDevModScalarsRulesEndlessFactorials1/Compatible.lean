import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Compatible
noncomputable section
universe u
variable {A : Type u} [AddCommGroup A]

def send {n : ℕ} {a : A} (h : n • a = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨AddMonoidHom.mk' (fun z : ℤ => z • a) (by simp [add_smul]), by simpa⟩

lemma send_nat {n : ℕ} {a : A} (h : n • a = 0) (j : ℕ) :
    send h (j : ZMod n) = j • a := by
  have he : send h ((j : ℤ) : ZMod n) = (j : ℤ) • a := by unfold send; rw [ZMod.lift_coe]; rfl
  simpa using he

lemma send_val {n : ℕ} [NeZero n] {a : A} (h : n • a = 0) (j : ZMod n) :
    send h j = j.val • a := by simpa using send_nat h j.val

lemma agree {m n : ℕ} [NeZero n] {a : A} (h : n • a = 0)
    {x : ZMod m} {y : ZMod n} (hr : (x.val : ZMod n) = y) :
    x.val • a = y.val • a := by rw [← send_nat h, hr, send_val]

lemma kill {a : A} {m n : ℕ} (h : n • a = 0) (d : n ∣ m) : m • a = 0 := by
  obtain ⟨k,rfl⟩ := d
  rw [mul_comm, mul_smul, h, smul_zero]


/-- The index starts at zero, so the first modulus is ten. -/
abbrev ten (i : ℕ) : ℕ := 10^(i+1)
abbrev Digits := ∀ i : ℕ, ZMod (ten i)
def Fits (r : Digits) : Prop := ∀ i, ((r (i+1)).val : ZMod (ten i)) = r i
def Good (B : Type u) := ∃ k : ℕ, Nat.card B = 10^k
abbrev Rule := ∀ (B : Type u) [AddCommGroup B], Good B → B → B

def Natural (T : Rule.{u}) : Prop :=
  ∀ {B C : Type u} [AddCommGroup B] [AddCommGroup C] (b : Good B) (c : Good C)
    (f : B →+ C) (x : B), f (T B b x) = T C c (f x)

def Acts (T : Rule.{u}) (r : Digits) : Prop :=
  ∀ (B : Type u) [AddCommGroup B] (b : Good B) (x : B) (i : ℕ),
    ten i • x = 0 → T B b x = (r i).val • x

abbrev Clock (i : ℕ) := ULift.{u} (ZMod (ten i))
lemma goodClock (i : ℕ) : Good (Clock.{u} i) :=
  ⟨i+1, by rw [Clock, Nat.card_ulift, Nat.card_zmod]⟩

def read (T : Rule.{u}) : Digits :=
  fun i => (T (Clock i) (goodClock i) (ULift.up 1)).down

lemma natural_acts (T : Rule.{u}) (hT : Natural T) : Acts T (read T) := by
  intro B _ b x i hx
  have e := hT (goodClock i) b ((send hx).comp AddEquiv.ulift.toAddMonoidHom) (ULift.up 1)
  change send hx (read T i) = T B b (send hx 1) at e
  rw [send_val, show send hx 1 = x by simpa using send_nat hx 1] at e
  exact e.symm

lemma digitsAt {T : Rule.{u}} {r : Digits} (h : Acts T r) (i j : ℕ) (d : ten i ∣ ten j) :
    read T i = ((r j).val : ZMod (ten i)) := by
  have hx : ten i • (ULift.up 1 : Clock.{u} i) = 0 := by
    apply AddEquiv.ulift.injective
    change ten i • (1 : ZMod (ten i)) = 0
    simp [nsmul_eq_mul]
  have he := h (Clock i) (goodClock i) (ULift.up 1) j (kill hx d)
  unfold read
  rw [he]
  change (r j).val • (1 : ZMod (ten i)) = _
  rw [nsmul_eq_mul, mul_one]

lemma chosen {B : Type u} [AddCommGroup B] (b : Good B) (x : B) :
    ten b.choose • x = 0 := by
  apply kill (n := Nat.card B) (by simp)
  exact dvd_trans (dvd_of_eq b.choose_spec) (pow_dvd_pow _ (Nat.le_succ _))

lemma consistent {r : Digits} (hr : Fits r) {x : A} (i j : ℕ) (h : i ≤ j)
    (hi : ten i • x = 0) : (r j).val • x = (r i).val • x := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    exact (agree (kill hi (show ten i ∣ ten j from pow_dvd_pow _ (by omega))) (hr j)).trans ih

lemma construct {r : Digits} (hr : Fits r) : ∃ T : Rule.{u}, Acts T r := by
  refine ⟨fun _ _ b x => (r b.choose).val • x, ?_⟩
  intro B _ b x i hi
  rcases le_total i b.choose with h|h
  · exact consistent hr i b.choose h hi
  · exact (consistent hr b.choose i h (chosen b x)).symm

lemma acts_natural {T : Rule.{u}} {r : Digits} (h : Acts T r) : Natural T := by
  intro B C _ _ b c f x
  have hx := chosen b x
  rw [h B b x _ hx, map_nsmul, h C c _ b.choose (by rw [← map_nsmul, hx, map_zero])]

theorem decimal :
    (∀ T : Rule.{u}, Natural T → ∃! r : Digits, Fits r ∧ Acts T r) ∧
    (∀ r : Digits, Fits r → ∃! T : Rule.{u}, Natural T ∧ Acts T r) := by
  constructor
  · intro T hT
    have h := natural_acts T hT
    refine ⟨read T, ⟨fun i => (digitsAt h i (i+1) (pow_dvd_pow _ (by omega))).symm, h⟩, ?_⟩
    intro r hr
    funext i
    simpa using (digitsAt hr.2 i i dvd_rfl).symm
  · intro r hr
    obtain ⟨T,h⟩ := construct.{u} hr
    refine ⟨T, ⟨acts_natural h, h⟩, ?_⟩
    intro S hs
    funext B _ b x
    exact (hs.2 B b x _ (chosen b x)).trans (h B b x _ (chosen b x)).symm

abbrev C := AddCircle (1:ℚ)
abbrev Rem := ∀ n : ℕ+, ZMod n.val
def Coherent (r : Rem) : Prop :=
  ∀ n m : ℕ+, n.val ∣ m.val → ((r m).val : ZMod n.val) = r n

def root (n : ℕ+) : ZMod n.val →+ C :=
  ZMod.lift n.val ⟨AddMonoidHom.mk' (fun j ↦ ↑(j / n.val : ℚ)) (by simp [add_div]), by simp⟩

lemma root_int (n : ℕ+) (j : ℤ) :
    root n (j : ZMod n.val) = ↑(j / n.val : ℚ) := by simp [root]

lemma root_val (n : ℕ+) (j : ZMod n.val) :
    root n j = ↑(j.val / n.val : ℚ) := by simpa using root_int n j.val

lemma root_inj (n : ℕ+) : Function.Injective (root n) := by
  intro x y hxy
  have : (0 : ℚ) < n.val := Nat.cast_pos.mpr n.property
  rwa [root_val, root_val, AddCircle.coe_eq_coe_iff_of_mem_Ico,
    div_left_inj₀ this.ne', Nat.cast_inj, (ZMod.val_injective _).eq_iff] at hxy <;>
    exact ⟨by positivity, by simpa only [zero_add, div_lt_one this, Nat.cast_lt] using ZMod.val_lt _⟩

lemma torsion (n : ℕ+) (x : C) : n.val • x = 0 ↔ ∃ j, root n j = x := by
  constructor
  · induction x using QuotientAddGroup.induction_on with
    | _ y =>
      change n.val • (y : C) = 0 → _
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [root_int]
      rw [nsmul_eq_mul, zsmul_eq_mul, mul_one] at hj
      rw [hj, mul_div_cancel_left₀ _ (by positivity)]
  · rintro ⟨j,rfl⟩
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

lemma covered (x : C) : ∃ n : ℕ+, n.val • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    refine ⟨⟨y.den,y.den_pos⟩, (torsion _ _).mpr ⟨y.num, ?_⟩⟩
    exact (root_int ⟨y.den,y.den_pos⟩ y.num).trans (congrArg (fun z : ℚ => (z : C)) y.num_div_den)

def Formula (h : C →+ C) (r : Rem) : Prop :=
  ∀ (n : ℕ+) (k : ℤ), h ↑((k : ℚ)/n.val) = ↑(((r n).val : ℚ)*k/n.val)

lemma criterion {h : C →+ C} {r : Rem} : Formula h r ↔
    ∀ (n : ℕ+) (x : C), n.val • x = 0 → h x = (r n).val • x := by
  have e (n : ℕ+) (k : ℤ) : (r n).val • (↑((k:ℚ)/n.val) : C) =
      ↑(((r n).val : ℚ)*k/n.val) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_assoc]
  constructor
  · intro hh n x hx
    obtain ⟨j,rfl⟩ := (torsion n x).mp hx
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective j
    rw [root_int, hh, e]
  · intro hh n k
    rw [← e, ← root_int]
    exact hh n _ ((torsion _ _).mpr ⟨_,rfl⟩)

lemma compatible {h : C →+ C} {r : Rem} (hr : Formula h r) : Coherent r := by
  intro n m d
  have hx := (torsion n _).mpr ⟨1,rfl⟩
  have he := ((criterion.mp hr) m _ (kill hx d)).symm.trans ((criterion.mp hr) n _ hx)
  rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
    ZMod.natCast_zmod_val] at he
  exact root_inj n he

lemma determined {h : C →+ C} {r : Rem} :
    Formula h r ↔ ∀ n, root n (r n) = h (root n 1) := by
  rw [criterion]
  constructor
  · intro hh n
    rw [hh n _ ((torsion n _).mpr ⟨1,rfl⟩), ← map_nsmul, nsmul_eq_mul, mul_one,
      ZMod.natCast_zmod_val]
  · intro hh n x hx
    obtain ⟨j,rfl⟩ := (torsion n _).mp hx
    have e : j.val • (1 : ZMod n.val) = j := by simp [nsmul_eq_mul]
    conv_lhs => rw [← e, map_nsmul, map_nsmul, ← hh n]
    rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, mul_comm]

lemma realise {r : Rem} (hr : Coherent r) : ∃ h : C →+ C, Formula h r := by
  let F (x : C) := (r (covered x).choose).val • x
  have hf (n : ℕ+) (x : C) (hx : n.val • x = 0) : F x = (r n).val • x := by
    let m := (covered x).choose
    have hm : m.val • x = 0 := (covered x).choose_spec
    have dm : m.val ∣ (m*n).val := dvd_mul_right _ _
    have dn : n.val ∣ (m*n).val := dvd_mul_left _ _
    exact (agree hm (hr m (m*n) dm)).symm.trans (agree hx (hr n (m*n) dn))
  have ha : ∀ x y, F (x+y) = F x + F y := by
    intro x y
    obtain ⟨m,hm⟩ := covered x
    obtain ⟨n,hn⟩ := covered y
    have hx := kill hm (show m.val ∣ (m*n).val from dvd_mul_right _ _)
    have hy := kill hn (show n.val ∣ (m*n).val from dvd_mul_left _ _)
    rw [hf (m*n) (x+y) (by rw [smul_add,hx,hy,add_zero]), hf (m*n) x hx, hf (m*n) y hy, smul_add]
  exact ⟨AddMonoidHom.mk' F ha, criterion.mpr hf⟩

theorem fractions :
    (∀ h : C →+ C, (∃! r : Rem, Formula h r) ∧ (∀ r, Formula h r → Coherent r)) ∧
    (∀ r : Rem, Coherent r → ∃! h : C →+ C, Formula h r) := by
  constructor
  · intro h
    have he (n : ℕ+) : ∃ j, root n j = h (root n 1) := by
      apply (torsion _ _).mp
      rw [← map_nsmul, (torsion n _).mpr ⟨1,rfl⟩, map_zero]
    choose r hr using he
    refine ⟨⟨r, determined.mpr hr, ?_⟩, fun _ hf => compatible hf⟩
    intro s hs
    funext n
    exact root_inj n ((determined.mp hs n).trans (hr n).symm)
  · intro r hr
    obtain ⟨h,hh⟩ := realise hr
    refine ⟨h, hh, ?_⟩
    intro g hg
    apply AddMonoidHom.ext
    intro x
    obtain ⟨n,hn⟩ := covered x
    exact (criterion.mp hg n x hn).trans (criterion.mp hh n x hn).symm

end
end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials1.Compatible
