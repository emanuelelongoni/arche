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
  rw [b.choose_spec]
  exact pow_dvd_pow _ (by omega)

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
