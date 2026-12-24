import Arche.Lessons.Complexity.MachineTiles
import Arche.Lessons.Complexity.MachineOracle

/-!
# Computing the answers instead of asking

Let `V` be a machine without oracle that decides `A`. The computations of a machine `N` with the
oracle `A`, in which each question is answered by a computation of `V` on the word that is asked,
are described by local rules on words: a letter of the word contains what is written in a cell of
all tapes, and which heads are there.
-/

namespace Arche.Lessons.Complexity.Machine

open Relation

namespace Call

/-- One cell of all tapes of a machine: is the input head here, the symbols, which heads are
here. -/
abbrev Track (ι Γ : Type) := Bool × (ι → Γ) × (ι → Bool)

section track
variable {ι Γ Q : Type}

/-- What one can see of a configuration at the place `z`. -/
def view (c : Cfg ι Γ Q) (z : ℤ) : Track ι Γ :=
  (decide (z = c.p), fun i => c.tape i z, fun i => decide (z = c.head i))

/-- The local rule for one head; `a` and `b` are the marks (old and new) at two neighbours. -/
def Shifted : Dir → Option (Bool × Bool) → Option (Bool × Bool) → Prop
  | .S, _, b => (b.map Prod.snd).getD false = (b.map Prod.fst).getD false
  | .R, a, b => (b.map Prod.snd).getD false = (a.map Prod.fst).getD false
  | .L, a, b => (a.map Prod.snd).getD false = (b.map Prod.fst).getD false

variable {lo : ℤ} {m : ℕ}

lemma getD_fst (P : ℤ) (hP : lo ≤ P ∧ P < lo + m) (f : ℤ → Bool) (z : ℤ) :
    ((Tiles.pair lo m (fun z => decide (z = P)) f z).map Prod.fst).getD false = decide (z = P) := by
  unfold Tiles.pair
  by_cases h : lo ≤ z ∧ z < lo + m
  · rw [ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    exact (decide_eq_false (by rintro rfl; exact h hP)).symm

lemma getD_snd (f g : ℤ → Bool) (z : ℤ) : ((Tiles.pair lo m f g z).map Prod.snd).getD false =
    if lo ≤ z ∧ z < lo + m then g z else false := by
  unfold Tiles.pair
  split <;> rfl

/-- The local rules for a head mean that it moves and stays in the word. -/
lemma shifted_iff (μ : Dir) (P : ℤ) (hP : lo ≤ P ∧ P < lo + m) (f : ℤ → Bool) :
    (∀ z, lo ≤ z → z ≤ lo + m → Shifted μ (Tiles.pair lo m (fun z => decide (z = P)) f (z - 1))
      (Tiles.pair lo m (fun z => decide (z = P)) f z)) ↔
      (lo ≤ P + μ.int ∧ P + μ.int < lo + m) ∧
        ∀ z, lo ≤ z → z < lo + m → f z = decide (z = P + μ.int) := by
  cases μ with
  | S =>
    simp only [Shifted, getD_fst P hP, getD_snd, Dir.int, add_zero]
    refine ⟨fun h => ⟨hP, fun z h₁ h₂ => ?_⟩, fun ⟨_, h⟩ z h₁ h₂ => ?_⟩
    · have := h z h₁ h₂.le
      rwa [ite_eq_left ⟨h₁, h₂⟩] at this
    · split
      · next k => exact h z k.1 k.2
      · next k => exact (decide_eq_false (by rintro rfl; exact k hP)).symm
  | R =>
    simp only [Shifted, getD_fst P hP, getD_snd, Dir.int]
    constructor
    · intro h
      refine ⟨⟨by omega, ?_⟩, fun z h₁ h₂ => ?_⟩
      · by_contra! k
        have := h (lo + m) (by omega) le_rfl
        rw [ite_eq_right (by omega)] at this
        exact absurd this (by simp; omega)
      · have := h z h₁ h₂.le
        rw [ite_eq_left ⟨h₁, h₂⟩] at this
        rw [this]
        exact decide_eq_decide.mpr (by omega)
    · rintro ⟨h, k⟩ z h₁ h₂
      split
      · next l =>
        rw [k z l.1 l.2]
        exact decide_eq_decide.mpr (by omega)
      · exact (decide_eq_false (by omega)).symm
  | L =>
    simp only [Shifted, getD_fst P hP, getD_snd, Dir.int]
    constructor
    · intro h
      refine ⟨⟨?_, by omega⟩, fun z h₁ h₂ => ?_⟩
      · by_contra! k
        have := h lo le_rfl (by omega)
        rw [ite_eq_right (by omega)] at this
        exact absurd this (by simp; omega)
      · have := h (z + 1) (by omega) (by omega)
        rw [add_sub_cancel_right, ite_eq_left ⟨h₁, h₂⟩] at this
        rw [this]
        exact decide_eq_decide.mpr (by omega)
    · rintro ⟨h, k⟩ z h₁ h₂
      split
      · next l =>
        rw [k _ l.1 l.2]
        exact decide_eq_decide.mpr (by omega)
      · exact (decide_eq_false (by omega)).symm

/-- What is read on the input tape, and how the input head really moves. -/
def eff' (a : Sign) (d : Dir) : Dir :=
  if (a = .left ∧ d = .L) ∨ (a = .right ∧ d = .R) then .S else d

lemma eff'_shift {x : List Bool} {p : ℕ} (hp : p ≤ x.length + 1) (d : Dir) :
    (shift x p d : ℤ) = p + (eff' (sign x p) d).int := by
  cases p with
  | zero => cases d <;> simp [shift, eff', sign, Dir.int]
  | succ p =>
    by_cases h : p < x.length
    · cases d <;> simp [shift, eff', sign, Dir.int, h]
    · obtain rfl : p = x.length := by omega
      cases d <;> simp [shift, eff', sign, Dir.int]

/-- The local rule for a transition: `a`, `g` are read, then the heads move by `d`, `μ` and `g'` is
written. The first component of a letter is the input sign at this place. -/
def Rule1 (a : Sign) (g : ι → Γ) (d : Dir) (g' : ι → Γ) (μ : ι → Dir)
    (u v : Option ((Option Sign × Track ι Γ) × Track ι Γ)) : Prop :=
  (∀ s t t', v = some ((s, t), t') → (t.1 = true → s = some a) ∧
    (∀ i, t.2.2 i = true → t.2.1 i = g i) ∧ t'.2.1 = fun i => if t.2.2 i then g' i else t.2.1 i) ∧
  Shifted (eff' a d) (u.map fun k => (k.1.2.1, k.2.1)) (v.map fun k => (k.1.2.1, k.2.1)) ∧
  ∀ i, Shifted (μ i) (u.map fun k => (k.1.2.2.2 i, k.2.2.2 i)) (v.map fun k => (k.1.2.2.2 i, k.2.2.2 i))

/-- All heads are in the word, and all other cells are empty. -/
def Within (lo : ℤ) (m : ℕ) (blank : Γ) (c : Cfg ι Γ Q) : Prop :=
  (lo ≤ c.p ∧ c.p < lo + m) ∧ (∀ i, lo ≤ c.head i ∧ c.head i < lo + m) ∧
    ∀ i z, ¬ (lo ≤ z ∧ z < lo + m) → c.tape i z = blank

/-- The configuration after a transition. -/
def follow (w : List Bool) (c : Cfg ι Γ Q) (q' : Q) (d : Dir) (g' : ι → Γ) (μ : ι → Dir) :
    Cfg ι Γ Q :=
  ⟨q', shift w c.p d, fun i => Function.update (c.tape i) (c.head i) (g' i),
    fun i => c.head i + (μ i).int⟩

lemma pair_map {D E : Type} (f : D → E) (c c' : ℤ → D) (z : ℤ) :
    (Tiles.pair lo m c c' z).map (fun k => (f k.1, f k.2)) =
      Tiles.pair lo m (fun z => f (c z)) (fun z => f (c' z)) z := by
  unfold Tiles.pair; split <;> rfl

/-- The local rules mean that the transition is carried out inside of the word. -/
lemma rule1_iff {blank : Γ} {w : List Bool} {c : Cfg ι Γ Q} (hc : Within lo m blank c)
    (hp : c.p ≤ w.length + 1) {s : ℤ → Option Sign} (hs : s c.p = some (sign w c.p))
    {a g d g' μ} (q' : Q) (t : ℤ → Track ι Γ) :
    (∀ z, lo ≤ z → z ≤ lo + m → Rule1 a g d g' μ
      ((Tiles.pair lo m (fun z => (s z, view c z)) (fun z => (s z, t z)) (z - 1)).map
        fun k => (k.1, k.2.2))
      ((Tiles.pair lo m (fun z => (s z, view c z)) (fun z => (s z, t z)) z).map
        fun k => (k.1, k.2.2))) ↔
      sign w c.p = a ∧ (∀ i, c.tape i (c.head i) = g i) ∧
        Within lo m blank (follow w c q' d g' μ) ∧
        ∀ z, lo ≤ z → z < lo + m → t z = view (follow w c q' d g' μ) z := by
  have marks : ∀ (f : Track ι Γ → Bool) (z : ℤ),
      ((Tiles.pair lo m (fun z => (s z, view c z)) (fun z => (s z, t z)) z).map
        fun k => (k.1, k.2.2)).map (fun k => (f k.1.2, f k.2)) =
      Tiles.pair lo m (fun z => f (view c z)) (fun z => f (t z)) z := by
    intro f z
    unfold Tiles.pair; split <;> rfl
  have m₁ := marks fun k => k.1
  have m₂ := fun i => marks fun k => k.2.2 i
  have inp := shifted_iff (eff' a d) c.p hc.1 fun z => (t z).1
  have hd := fun i => shifted_iff (μ i) (c.head i) (hc.2.1 i) fun z => (t z).2.2 i
  have cur : ∀ z, lo ≤ z → z < lo + m →
      (Tiles.pair lo m (fun z => (s z, view c z)) (fun z => (s z, t z)) z).map
        (fun k => (k.1, k.2.2)) = some ((s z, view c z), t z) := by
    intro z h₁ h₂
    unfold Tiles.pair; rw [ite_eq_left ⟨h₁, h₂⟩]; rfl
  have tapes : ∀ z, (fun i => if (view c z).2.2 i then g' i else (view c z).2.1 i) =
      (view (follow w c q' d g' μ) z).2.1 := by
    intro z; funext i
    simp only [view, follow, Function.update_apply, decide_eq_true_eq]
  constructor
  · intro h
    have h₁ := inp.mp fun z z₁ z₂ => by
      have := (h z z₁ z₂).2.1
      rw [m₁, m₁] at this
      exact this
    have h₂ := fun i => (hd i).mp fun z z₁ z₂ => by
      have := (h z z₁ z₂).2.2 i
      rw [m₂, m₂] at this
      exact this
    have h₃ := fun z z₁ z₂ => (h z z₁ (le_of_lt z₂)).1 _ _ _ (cur z z₁ z₂)
    have ha : sign w c.p = a := by
      have := (h₃ c.p hc.1.1 hc.1.2).1 (by simp [view])
      rw [hs] at this
      exact Option.some_injective _ this
    subst ha
    rw [← eff'_shift hp] at h₁
    refine ⟨rfl, fun i => ?_, ⟨h₁.1, fun i => (h₂ i).1, fun i z hz => ?_⟩, fun z z₁ z₂ => ?_⟩
    · exact (h₃ (c.head i) (hc.2.1 i).1 (hc.2.1 i).2).2.1 i (by simp [view])
    · have : z ≠ c.head i := by rintro rfl; exact hz (hc.2.1 i)
      simp only [follow]
      rw [Function.update_of_ne this]
      exact hc.2.2 i z hz
    · refine Prod.ext (h₁.2 z z₁ z₂) (Prod.ext ?_ (funext fun i => (h₂ i).2 z z₁ z₂))
      exact (h₃ z z₁ z₂).2.2.trans (tapes z)
  · rintro ⟨rfl, hg, ⟨i₁, i₂, -⟩, ht⟩ z z₁ z₂
    refine ⟨?_, ?_, fun i => ?_⟩
    · intro s₀ t₀ t₁ e
      have hz : z < lo + m := by
        by_contra k
        rw [Tiles.pair_out _ _ (.inr (by omega))] at e
        cases e
      rw [cur z z₁ hz] at e
      cases e
      refine ⟨fun k => ?_, fun i k => ?_, ?_⟩
      · obtain rfl : z = c.p := by simpa [view] using k
        exact hs
      · obtain rfl : z = c.head i := by simpa [view] using k
        exact hg i
      · rw [ht z z₁ hz, tapes]
    · rw [m₁, m₁]
      refine inp.mpr ?_ z z₁ z₂
      rw [← eff'_shift hp]
      exact ⟨i₁, fun z z₁ z₂ => by rw [ht z z₁ z₂]; rfl⟩
    · rw [m₂, m₂]
      exact (hd i).mpr ⟨i₂ i, fun z z₁ z₂ => by rw [ht z z₁ z₂]; rfl⟩ z z₁ z₂

end track

section tiles
variable (N : OTM) (V : TM)

/-- A letter: the input sign, the cell of the tapes of `N`, and the cell of the tapes of `V`. -/
abbrev Letter1 := Option Sign × Track N.ι N.Γ × Track V.ι V.Γ

/-- The tapes of `V` at the beginning. -/
def fresh (s : Option Sign) : Track V.ι V.Γ :=
  (decide (s = some .left), fun _ => V.blank, fun _ => decide (s = some .left))

open Classical in
/-- What `V` reads as its input: the word on the oracle tape of `N` between end marks. -/
noncomputable def asInput (k : Letter1 N V) : Sign :=
  if k.1 = some .left then .left else
    if h : ∃ b, k.2.1.2.1 N.o = N.bit b then .bit h.choose else .right

/-- The rules: a step of `N`, the beginning of a computation of `V`, a step of `V`, and the two
answers. -/
inductive Rules
  | main (q : N.Q) (a : Sign) (g : N.ι → N.Γ) (q' : N.Q) (d : Dir) (g' : N.ι → N.Γ) (μ : N.ι → Dir)
  | call (q : N.Q)
  | sub (q : N.Q) (v : V.Q) (a : Sign) (g : V.ι → V.Γ) (v' : V.Q) (d : Dir) (g' : V.ι → V.Γ)
      (μ : V.ι → Dir)
  | yes (q : N.Q) (v : V.Q)
  | no (q : N.Q) (v : V.Q)

instance : Finite (Rules N V) := by
  have := N.finQ; have := N.finΓ; have := N.finι; have := V.finQ; have := V.finΓ; have := V.finι
  let f : Rules N V →
      (N.Q × Sign × (N.ι → N.Γ) × N.Q × Dir × (N.ι → N.Γ) × (N.ι → Dir)) ⊕ N.Q ⊕
        ((N.Q × V.Q) × Sign × (V.ι → V.Γ) × V.Q × Dir × (V.ι → V.Γ) × (V.ι → Dir)) ⊕
          (N.Q × V.Q) ⊕ (N.Q × V.Q) := fun
    | .main q a g q' d g' μ => .inl (q, a, g, q', d, g', μ)
    | .call q => .inr (.inl q)
    | .sub q v a g v' d g' μ => .inr (.inr (.inl ((q, v), a, g, v', d, g', μ)))
    | .yes q v => .inr (.inr (.inr (.inl (q, v))))
    | .no q v => .inr (.inr (.inr (.inr (q, v))))
  refine Finite.of_injective f ?_
  rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all [f]

/-- The system of local rules. -/
noncomputable def tiles : Tiles where
  D := Letter1 N V
  Θ := Rules N V
  G := N.Q ⊕ N.Q × V.Q
  finD := by
    have := N.finΓ; have := N.finι; have := V.finΓ; have := V.finι
    infer_instance
  finΘ := inferInstance
  finG := by have := N.finQ; have := V.finQ; infer_instance
  src := fun
    | .main q _ _ _ _ _ _ => .inl q
    | .call q => .inl q
    | .sub q v _ _ _ _ _ _ => .inr (q, v)
    | .yes q v => .inr (q, v)
    | .no q v => .inr (q, v)
  tgt := fun
    | .main _ _ _ q' _ _ _ => .inl q'
    | .call q => .inr (q, V.start)
    | .sub q _ _ _ v' _ _ _ => .inr (q, v')
    | .yes q _ => .inl (N.yes q)
    | .no q _ => .inl (N.no q)
  start := .inl N.start
  acc := {g | ∃ q ∈ N.acc, g = .inl q}
  T := fun
    | .main q a g q' d g' μ, u, v => (q ∉ N.acc ∪ N.rej ∧ q ∉ N.ask ∧ N.tr q a g q' d g' μ) ∧
        Rule1 a g d g' μ (u.map fun k => ((k.1.1, k.1.2.1), k.2.2.1))
          (v.map fun k => ((k.1.1, k.1.2.1), k.2.2.1)) ∧
        ∀ k ∈ v, k.2.1 = k.1.1 ∧ k.2.2.2 = k.1.2.2
    | .call q, _, v => (q ∉ N.acc ∪ N.rej ∧ q ∈ N.ask) ∧ ∀ k ∈ v, k.2 = k.1
    | .sub _ v₀ a g v' d g' μ, u, v => (v₀ ∉ V.acc ∪ V.rej ∧ V.tr v₀ a g v' d g' μ) ∧
        Rule1 a g d g' μ (u.map fun k => ((some (asInput N V k.1), k.1.2.2), k.2.2.2))
          (v.map fun k => ((some (asInput N V k.1), k.1.2.2), k.2.2.2)) ∧
        ∀ k ∈ v, k.2.1 = k.1.1 ∧ k.2.2.1 = k.1.2.1
    | .yes _ v₀, _, v => v₀ ∈ V.acc ∧ ∀ k ∈ v, k.2 = (k.1.1, k.1.2.1, fresh V k.1.1)
    | .no _ v₀, _, v => v₀ ∈ V.rej ∧ ∀ k ∈ v, k.2 = (k.1.1, k.1.2.1, fresh V k.1.1)
  inp s := (s, (decide (s = some .left), fun _ => N.blank, fun _ => decide (s = some .left)),
    fresh V s)

variable {N V} {x : List Bool} {lo : ℤ} {m : ℕ}

def signs (x : List Bool) (z : ℤ) : Option Sign :=
  if 0 ≤ z ∧ z ≤ x.length + 1 then some (sign x z.toNat) else none

lemma signs_nat {p : ℕ} (h : p ≤ x.length + 1) : signs x p = some (sign x p) := by
  rw [signs, ite_eq_left (by omega)]; simp

lemma signs_left (z : ℤ) : signs x z = some .left ↔ z = 0 := by
  unfold signs
  constructor
  · intro h
    split at h
    · next k =>
      lift z to ℕ using k.1
      cases z with
      | zero => rfl
      | succ z =>
        by_cases l : z < x.length <;> simp [sign, l] at h
    · cases h
  · rintro rfl; rw [ite_eq_left (by omega)]; rfl

/-- The word that belongs to a configuration of `N` and one of `V`. -/
def shows (x : List Bool) (c : N.Conf) (e : V.Conf) (z : ℤ) : Letter1 N V :=
  (signs x z, view c z, view e z)

lemma left_mark (z : ℤ) : decide (signs x z = some .left) = decide (z = 0) :=
  decide_eq_decide.mpr (signs_left z)

lemma fresh_signs (z : ℤ) : fresh V (signs x z) = view V.init z :=
  Prod.ext (left_mark z) (Prod.ext rfl (funext fun _ => left_mark z))

lemma word_eq : (tiles N V).word x = shows x N.init V.init := by
  funext z
  change (signs x z, _, fresh V (signs x z)) = _
  rw [fresh_signs]
  exact Prod.ext rfl (Prod.ext (Prod.ext (left_mark z) (Prod.ext rfl (funext fun _ => left_mark z)))
    rfl)

/-- `V` reads the word that is asked. -/
lemma asInput_eq {c : N.Conf} {e : V.Conf} {y : List Bool} (hy : N.Written (c.tape N.o) y)
    {p : ℕ} (hp : p ≤ y.length + 1) : asInput N V (shows x c e p) = sign y p := by
  unfold asInput
  simp only [shows, signs_left, view]
  cases p with
  | zero => simp [sign]
  | succ p =>
    rw [ite_eq_right (by push_cast; omega)]
    by_cases l : p < y.length
    · have := hy.1 p l
      have ex : ∃ b, c.tape N.o ((p + 1 : ℕ) : ℤ) = N.bit b := ⟨_, by push_cast; exact this⟩
      refine (dite_eq_left ex).trans ?_
      have := ex.choose_spec.symm.trans (by push_cast; exact this)
      simp [sign, l, N.bit_inj this]
    · obtain rfl : p = y.length := by omega
      have no : ¬ ∃ b, c.tape N.o ((y.length + 1 : ℕ) : ℤ) = N.bit b := by
        rintro ⟨b, hb⟩; push_cast at hb; exact hy.2 b hb
      refine (dite_eq_right no).trans ?_; simp [sign]

/-- Two words agree on the places `lo, …, lo + m - 1`. -/
def Agree {D : Type} (lo : ℤ) (m : ℕ) (w w' : ℤ → D) : Prop :=
  ∀ z, lo ≤ z → z < lo + m → w z = w' z

lemma pair_agree {D : Type} {w₁ w₂ w₁' w₂' : ℤ → D} (h : Agree lo m w₁ w₂)
    (h' : Agree lo m w₁' w₂') (z : ℤ) : Tiles.pair lo m w₁ w₁' z = Tiles.pair lo m w₂ w₂' z := by
  unfold Tiles.pair
  split
  · next k => rw [h z k.1 k.2, h' z k.1 k.2]
  · rfl

lemma T_agree {W : Tiles} {θ : W.Θ} {w₁ w₂ w' : ℤ → W.D} (h : Agree lo m w₁ w₂)
    (ok : ∀ z, lo ≤ z → z ≤ lo + m →
      W.T θ (Tiles.pair lo m w₁ w' (z - 1)) (Tiles.pair lo m w₁ w' z)) :
    ∀ z, lo ≤ z → z ≤ lo + m →
      W.T θ (Tiles.pair lo m w₂ w' (z - 1)) (Tiles.pair lo m w₂ w' z) := by
  intro z a b
  have := ok z a b
  rwa [pair_agree h fun _ _ _ => rfl, pair_agree h fun _ _ _ => rfl] at this

lemma forall_mem_pair {D : Type} {w w' : ℤ → D} {P : D × D → Prop} :
    (∀ z, lo ≤ z → z ≤ lo + m → ∀ k ∈ Tiles.pair lo m w w' z, P k) ↔
      ∀ z, lo ≤ z → z < lo + m → P (w z, w' z) := by
  constructor
  · intro h z h₁ h₂
    exact h z h₁ h₂.le _ (ite_eq_left ⟨h₁, h₂⟩)
  · intro h z h₁ h₂ k hk
    unfold Tiles.pair at hk
    split at hk
    · next l =>
      obtain rfl := (Option.some_injective _ hk)
      exact h z l.1 l.2
    · cases hk

/-- The rule for a step of `N`. -/
lemma main_iff {c : N.Conf} {e : V.Conf} (hc : Within lo m N.blank c) (hp : c.p ≤ x.length + 1)
    {q a g q' d g' μ} (_ : c.q = q) (w' : ℤ → Letter1 N V) :
    (∀ z, lo ≤ z → z ≤ lo + m → (tiles N V).T (.main q a g q' d g' μ)
      (Tiles.pair lo m (shows x c e) w' (z - 1)) (Tiles.pair lo m (shows x c e) w' z)) ↔
      (q ∉ N.acc ∪ N.rej ∧ q ∉ N.ask ∧ N.tr q a g q' d g' μ) ∧
        sign x c.p = a ∧ (∀ i, c.tape i (c.head i) = g i) ∧
        Within lo m N.blank (follow x c q' d g' μ) ∧
        Agree lo m w' (shows x (follow x c q' d g' μ) e) := by
  have key := rule1_iff hc hp (signs_nat hp) (a := a) (g := g) (d := d) (g' := g') (μ := μ) q'
    fun z => (w' z).2.1
  have conv : ∀ z, (Tiles.pair lo m (shows x c e) w' z).map
      (fun k => ((k.1.1, k.1.2.1), k.2.2.1)) =
      (Tiles.pair lo m (fun z => (signs x z, view c z)) (fun z => (signs x z, (w' z).2.1)) z).map
        fun k => (k.1, k.2.2) := by
    intro z; unfold Tiles.pair; split <;> rfl
  have split : (∀ z, lo ≤ z → z ≤ lo + m → (tiles N V).T (.main q a g q' d g' μ)
      (Tiles.pair lo m (shows x c e) w' (z - 1)) (Tiles.pair lo m (shows x c e) w' z)) ↔
      (q ∉ N.acc ∪ N.rej ∧ q ∉ N.ask ∧ N.tr q a g q' d g' μ) ∧
      (∀ z, lo ≤ z → z ≤ lo + m → Rule1 a g d g' μ
        ((Tiles.pair lo m (shows x c e) w' (z - 1)).map fun k => ((k.1.1, k.1.2.1), k.2.2.1))
        ((Tiles.pair lo m (shows x c e) w' z).map fun k => ((k.1.1, k.1.2.1), k.2.2.1))) ∧
      ∀ z, lo ≤ z → z ≤ lo + m → ∀ k ∈ Tiles.pair lo m (shows x c e) w' z,
        k.2.1 = k.1.1 ∧ k.2.2.2 = k.1.2.2 :=
    ⟨fun h => ⟨(h lo le_rfl (by omega)).1, fun z a b => (h z a b).2.1, fun z a b => (h z a b).2.2⟩,
      fun h z a b => ⟨h.1, h.2.1 z a b, h.2.2 z a b⟩⟩
  rw [split]
  simp only [conv]
  rw [key, forall_mem_pair]
  constructor
  · rintro ⟨v, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩
    exact ⟨v, h₁, h₂, h₃, fun z a b => Prod.ext (h₅ z a b).1 (Prod.ext (h₄ z a b) (h₅ z a b).2)⟩
  · rintro ⟨v, h₁, h₂, h₃, h₄⟩
    exact ⟨v, ⟨h₁, h₂, h₃, fun z a b => by rw [h₄ z a b]; rfl⟩,
      fun z a b => by rw [h₄ z a b]; exact ⟨rfl, rfl⟩⟩

/-- The rule for a step of `V`. -/
lemma sub_iff {c : N.Conf} {e : V.Conf} {y : List Bool} (hy : N.Written (c.tape N.o) y)
    (he : Within lo m V.blank e) (hp : e.p ≤ y.length + 1)
    {q v a g v' d g' μ} (w' : ℤ → Letter1 N V) :
    (∀ z, lo ≤ z → z ≤ lo + m → (tiles N V).T (.sub q v a g v' d g' μ)
      (Tiles.pair lo m (shows x c e) w' (z - 1)) (Tiles.pair lo m (shows x c e) w' z)) ↔
      (v ∉ V.acc ∪ V.rej ∧ V.tr v a g v' d g' μ) ∧
        sign y e.p = a ∧ (∀ i, e.tape i (e.head i) = g i) ∧
        Within lo m V.blank (follow y e v' d g' μ) ∧
        Agree lo m w' (shows x c (follow y e v' d g' μ)) := by
  have key := rule1_iff he hp (s := fun z => some (asInput N V (shows x c e z)))
    (congrArg some (asInput_eq hy hp)) (a := a) (g := g) (d := d) (g' := g') (μ := μ) v'
    fun z => (w' z).2.2
  have conv : ∀ z, (Tiles.pair lo m (shows x c e) w' z).map
      (fun k => ((some (asInput N V k.1), k.1.2.2), k.2.2.2)) =
      (Tiles.pair lo m (fun z => (some (asInput N V (shows x c e z)), view e z))
        (fun z => (some (asInput N V (shows x c e z)), (w' z).2.2)) z).map
        fun k => (k.1, k.2.2) := by
    intro z; unfold Tiles.pair; split <;> rfl
  have split : (∀ z, lo ≤ z → z ≤ lo + m → (tiles N V).T (.sub q v a g v' d g' μ)
      (Tiles.pair lo m (shows x c e) w' (z - 1)) (Tiles.pair lo m (shows x c e) w' z)) ↔
      (v ∉ V.acc ∪ V.rej ∧ V.tr v a g v' d g' μ) ∧
      (∀ z, lo ≤ z → z ≤ lo + m → Rule1 a g d g' μ
        ((Tiles.pair lo m (shows x c e) w' (z - 1)).map
          fun k => ((some (asInput N V k.1), k.1.2.2), k.2.2.2))
        ((Tiles.pair lo m (shows x c e) w' z).map
          fun k => ((some (asInput N V k.1), k.1.2.2), k.2.2.2))) ∧
      ∀ z, lo ≤ z → z ≤ lo + m → ∀ k ∈ Tiles.pair lo m (shows x c e) w' z,
        k.2.1 = k.1.1 ∧ k.2.2.1 = k.1.2.1 :=
    ⟨fun h => ⟨(h lo le_rfl (by omega)).1, fun z a b => (h z a b).2.1, fun z a b => (h z a b).2.2⟩,
      fun h z a b => ⟨h.1, h.2.1 z a b, h.2.2 z a b⟩⟩
  rw [split]
  simp only [conv]
  rw [key, forall_mem_pair]
  constructor
  · rintro ⟨v, ⟨h₁, h₂, h₃, h₄⟩, h₅⟩
    exact ⟨v, h₁, h₂, h₃, fun z a b => Prod.ext (h₅ z a b).1 (Prod.ext (h₅ z a b).2 (h₄ z a b))⟩
  · rintro ⟨v, h₁, h₂, h₃, h₄⟩
    exact ⟨v, ⟨h₁, h₂, h₃, fun z a b => by rw [h₄ z a b]; rfl⟩,
      fun z a b => by rw [h₄ z a b]; exact ⟨rfl, rfl⟩⟩

lemma shift_le' (x : List Bool) {p : ℕ} (hp : p ≤ x.length + 1) (d : Dir) :
    shift x p d ≤ x.length + 1 := by
  cases d <;> simp [shift] <;> omega

/-- On each tape with only finitely many symbols there is a word. -/
lemma exists_written {T : ℤ → N.Γ} (b : ℕ) (h : ∀ z : ℤ, b ≤ z → T z = N.blank) :
    ∃ y, N.Written T y := by
  classical
  have ex : ∃ k : ℕ, ∀ v, T (k + 1) ≠ N.bit v :=
    ⟨b, fun v e => N.bit_blank v (by rw [← e]; exact h _ (by omega))⟩
  have small : ∀ k : ℕ, k < Nat.find ex → ∃ v, T (k + 1) = N.bit v := by
    intro k hk
    have := Nat.find_min ex hk
    push Not at this
    exact this
  choose! f hf using small
  refine ⟨List.ofFn fun k : Fin (Nat.find ex) => f k, fun i hi => ?_, fun v => ?_⟩
  · rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn]; exact hf i hi
  · rw [List.length_ofFn]; exact Nat.find_spec ex v

variable {A : Set (List Bool)}

/-- What is true for each pair of a global state and a word that can be reached. -/
def Good (A : Set (List Bool)) (x : List Bool) (lo : ℤ) (m : ℕ)
    (s : (N.Q ⊕ N.Q × V.Q) × (ℤ → Letter1 N V)) : Prop :=
  ∃ c : N.Conf, N.Reach A x c ∧ Within lo m N.blank c ∧ c.p ≤ x.length + 1 ∧
    match s.1 with
    | .inl q => c.q = q ∧ Agree lo m s.2 (shows x c V.init)
    | .inr (q, v) => c.q = q ∧ q ∉ N.acc ∪ N.rej ∧ q ∈ N.ask ∧
        ∃ y, N.Written (c.tape N.o) y ∧ ∃ e : V.Conf, V.Reach y e ∧ e.q = v ∧
          Within lo m V.blank e ∧ e.p ≤ y.length + 1 ∧ Agree lo m s.2 (shows x c e)

lemma answered {c : N.Conf} {y : List Bool} (hy : N.Written (c.tape N.o) y) :
    N.Yes A c ↔ y ∈ A :=
  ⟨fun ⟨_, hw, k⟩ => OTM.written_unique k hy ▸ hw, fun h => ⟨y, h, hy⟩⟩

lemma ask_reach {c : N.Conf} (hc : N.Reach A x c) (hq : c.q ∉ N.acc ∪ N.rej) (ha : c.q ∈ N.ask) :
    N.Reach A x { c with q := N.answer A c } := hc.tail ⟨hq, .inr ⟨ha, rfl⟩⟩

lemma good_step (hV : V.Decides A) (h₀ : lo ≤ 0) (h₁ : 0 < lo + m)
    {s s' : (N.Q ⊕ N.Q × V.Q) × (ℤ → Letter1 N V)} (h : Good A x lo m s)
    (st : (tiles N V).Step lo m s s') : Good A x lo m s' := by
  obtain ⟨g, w⟩ := s
  obtain ⟨g', w'⟩ := s'
  obtain ⟨θ, src, tgt, ok⟩ := st
  obtain ⟨c, hc, hin, hp, h⟩ := h
  simp only at src tgt ok h
  cases θ with
  | main q a r q' d r' μ =>
    subst src tgt
    obtain ⟨hq, ag⟩ := h
    obtain ⟨⟨v₁, v₂, v₃⟩, a₁, a₂, a₃, a₄⟩ := (main_iff hin hp hq w').mp (T_agree (W := tiles N V) ag ok)
    refine ⟨follow x c q' d r' μ, hc.tail ⟨hq ▸ v₁, .inl ⟨hq ▸ v₂, d, r', μ, ?_, rfl, rfl, rfl⟩⟩,
      a₃, shift_le' x hp d, rfl, a₄⟩
    rw [hq, a₁, show (fun i => c.tape i (c.head i)) = r from funext a₂]
    exact v₃
  | call q =>
    subst src tgt
    obtain ⟨hq, ag⟩ := h
    have v := (ok lo le_rfl (by omega)).1
    have eq := forall_mem_pair.mp fun z a b => (ok z a b).2
    obtain ⟨y, hy⟩ := exists_written (N := N) (T := c.tape N.o) (lo + m).toNat
      fun z hz => hin.2.2 _ _ (by omega)
    refine ⟨c, hc, hin, hp, hq, v.1, v.2, y, hy, V.init, .refl, rfl, ?_, by simp [TM.init], ?_⟩
    · exact ⟨by simp only [TM.init, Nat.cast_zero]; omega, fun _ => ⟨h₀, h₁⟩, fun _ _ _ => rfl⟩
    · intro z a b
      exact (eq z a b).trans (ag z a b)
  | sub q v a r v' d r' μ =>
    subst src tgt
    obtain ⟨hq, k₁, k₂, y, hy, e, he, hv, ein, ep, ag⟩ := h
    obtain ⟨⟨v₁, v₂⟩, a₁, a₂, a₃, a₄⟩ := (sub_iff hy ein ep w').mp (T_agree (W := tiles N V) ag ok)
    refine ⟨c, hc, hin, hp, hq, k₁, k₂, y, hy, follow y e v' d r' μ,
      he.tail ⟨hv ▸ v₁, d, r', μ, ?_, rfl, rfl, rfl⟩, rfl, a₃, shift_le' y ep d, a₄⟩
    rw [hv, a₁, show (fun i => e.tape i (e.head i)) = r from funext a₂]
    exact v₂
  | yes q v =>
    subst src tgt
    obtain ⟨hq, k₁, k₂, y, hy, e, he, hv, ein, ep, ag⟩ := h
    have acc := (ok lo le_rfl (by omega)).1
    have eq := forall_mem_pair.mp fun z a b => (ok z a b).2
    have yes : N.Yes A c := (answered hy).mpr ((hV.2.2 y).mp ⟨e, he, hv ▸ acc⟩)
    refine ⟨_, ask_reach hc (hq ▸ k₁) (hq ▸ k₂), hin, hp, ?_, fun z a b => ?_⟩
    · exact (ite_eq_left yes).trans (by rw [hq])
    · refine (eq z a b).trans ?_
      simp only [ag z a b]
      exact Prod.ext rfl (Prod.ext rfl (fresh_signs z))
  | no q v =>
    subst src tgt
    obtain ⟨hq, k₁, k₂, y, hy, e, he, hv, ein, ep, ag⟩ := h
    have rej := (ok lo le_rfl (by omega)).1
    have eq := forall_mem_pair.mp fun z a b => (ok z a b).2
    have no : ¬ N.Yes A c := by
      intro yes
      obtain ⟨e', he', acc⟩ := (hV.2.2 y).mpr ((answered hy).mp yes)
      have : e = e' := by
        rcases ReflTransGen.cases_head (hV.1.path he he' (.inl acc)) with k | ⟨b, s, -⟩
        · exact k
        · exact absurd (.inr (hv ▸ rej)) s.1
      subst this
      exact Set.disjoint_left.mp V.disj acc (hv ▸ rej)
    refine ⟨_, ask_reach hc (hq ▸ k₁) (hq ▸ k₂), hin, hp, ?_, fun z a b => ?_⟩
    · exact (ite_eq_right no).trans (by rw [hq])
    · refine (eq z a b).trans ?_
      simp only [ag z a b]
      exact Prod.ext rfl (Prod.ext rfl (fresh_signs z))

/-- If the system accepts, then the machine `N` accepts with the oracle `A`. -/
theorem tiles_sound (hV : V.Decides A) {u v : ℕ} (h : (tiles N V).Accepts x u v) :
    N.Accepts A x := by
  obtain ⟨s, r, hs⟩ := h
  have : Good A x (-u) (u + (x.length + 2) + v) s := by
    clear hs
    induction r with
    | refl =>
      refine ⟨N.init, .refl, ⟨by simp only [TM.init, Nat.cast_zero]; omega,
        fun _ => by simp only [TM.init]; omega, fun _ _ _ => rfl⟩, by simp [TM.init], rfl, ?_⟩
      intro z _ _
      exact congrFun word_eq z
    | tail _ s ih => exact good_step hV (by omega) (by push_cast; omega) ih s
  obtain ⟨q, hq, e⟩ := hs
  obtain ⟨g, w⟩ := s
  simp only at e
  subst e
  obtain ⟨c, hc, -, -, h, -⟩ := this
  exact ⟨c, hc, by rw [h]; exact hq⟩

lemma follow_eq {w : List Bool} {ι Γ Q : Type} {c c' : Cfg ι Γ Q} {d g μ} (h₁ : c'.p = shift w c.p d)
    (h₂ : c'.tape = fun i => Function.update (c.tape i) (c.head i) (g i))
    (h₃ : c'.head = fun i => c.head i + (μ i).int) : c' = follow w c c'.q d g μ :=
  Cfg.ext rfl h₁ h₂ h₃

lemma within_step {w : List Bool} {ι Γ Q : Type} {b : Γ} {c c' : Cfg ι Γ Q} {tr : Table ι Γ Q Q}
    (hc : Within lo m b c) (s : tr.Step w c c') (hp : lo ≤ c'.p ∧ c'.p < lo + m)
    (hh : ∀ i, lo ≤ c'.head i ∧ c'.head i < lo + m) : Within lo m b c' := by
  obtain ⟨d, g, μ, -, -, h, -⟩ := s
  refine ⟨hp, hh, fun i z hz => ?_⟩
  rw [h]
  have : z ≠ c.head i := by rintro rfl; exact hz (hc.2.1 i)
  change Function.update (c.tape i) (c.head i) (g i) z = b
  rw [Function.update_of_ne this]
  exact hc.2.2 i z hz

/-- If `M` bounds the positions of all heads, then the system carries out each computation. -/
theorem tiles_complete (hV : V.Decides A) (M : ℕ)
    (hN : ∀ c, N.Reach A x c → ∀ i, |c.head i| ≤ M)
    (hM : ∀ c, N.Reach A x c → c.q ∈ N.ask → ∀ y, N.Written (c.tape N.o) y → ∀ e, V.Reach y e →
      e.p ≤ M ∧ ∀ i, |e.head i| ≤ M) (h : N.Accepts A x) : (tiles N V).Accepts x M M := by
  obtain ⟨c, r, acc⟩ := h
  generalize hm : M + (x.length + 2) + M = m
  have hm' : (m : ℤ) = M + (x.length + 2) + M := by rw [← hm]; push_cast; ring
  have near : ∀ z : ℤ, |z| ≤ M → -(M : ℤ) ≤ z ∧ z < -(M : ℤ) + m := by
    intro z hz; rw [abs_le] at hz; omega
  have inV : Within (-M) m V.blank V.init :=
    ⟨by simp only [TM.init, Nat.cast_zero]; omega, fun _ => by simp only [TM.init]; omega,
      fun _ _ _ => rfl⟩
  suffices key : c.p ≤ x.length + 1 ∧ Within (-M) m N.blank c ∧
      ReflTransGen ((tiles N V).Step (-M) m) (.inl N.start, shows x N.init V.init)
        (.inl c.q, shows x c V.init) by
    refine ⟨(.inl c.q, shows x c V.init), ?_, c.q, acc, rfl⟩
    rw [hm, word_eq]; exact key.2.2
  clear acc
  induction r with
  | refl =>
    exact ⟨by simp [TM.init], ⟨by simp only [TM.init, Nat.cast_zero]; omega,
      fun _ => by simp only [TM.init]; omega, fun _ _ _ => rfl⟩, .refl⟩
  | @tail c c' hc s ih =>
    obtain ⟨hp, hin, way⟩ := ih
    have next := hN c' (hc.tail s)
    obtain ⟨run, ⟨na, s⟩ | ⟨a, rfl⟩⟩ := s
    · have hp' : c'.p ≤ x.length + 1 := by
        obtain ⟨d, _, _, _, h, -⟩ := s
        rw [h]; exact shift_le' x hp d
      have hin' := within_step hin s (by omega) fun i => near _ (next i)
      refine ⟨hp', hin', way.tail ?_⟩
      obtain ⟨d, g, μ, t, h₁, h₂, h₃⟩ := s
      refine ⟨.main c.q (sign x c.p) (fun i => c.tape i (c.head i)) c'.q d g μ, rfl, rfl,
        (main_iff hin hp rfl _).mpr ⟨⟨run, na, t⟩, rfl, fun _ => rfl, ?_, ?_⟩⟩
      · rw [← follow_eq h₁ h₂ h₃]; exact hin'
      · rw [← follow_eq h₁ h₂ h₃]; exact fun _ _ _ => rfl
    · refine ⟨hp, hin, ?_⟩
      obtain ⟨y, hy⟩ := exists_written (N := N) (T := c.tape N.o) (-(M : ℤ) + m).toNat
        fun z hz => hin.2.2 _ _ (by omega)
      have bound := hM c hc a y hy
      have call : (tiles N V).Step (-M) m (.inl c.q, shows x c V.init)
          (.inr (c.q, V.start), shows x c V.init) :=
        ⟨.call c.q, rfl, rfl, fun z h₁ h₂ => ⟨⟨run, a⟩, (forall_mem_pair
          (P := fun k => k.2 = k.1)).mpr (fun _ _ _ => rfl) z h₁ h₂⟩⟩
      have sim : ∀ e, V.Reach y e → e.p ≤ y.length + 1 ∧ Within (-M) m V.blank e ∧
          ReflTransGen ((tiles N V).Step (-M) m) (.inr (c.q, V.start), shows x c V.init)
            (.inr (c.q, e.q), shows x c e) := by
        intro e he
        induction he with
        | refl => exact ⟨by simp [TM.init], inV, .refl⟩
        | @tail e e' he s ih =>
          obtain ⟨ep, ein, way⟩ := ih
          have next := bound e' (he.tail s)
          have ep' : e'.p ≤ y.length + 1 := by
            obtain ⟨-, d, _, _, _, h, -⟩ := s
            rw [h]; exact shift_le' y ep d
          have ein' := within_step ein s.2 (by have := next.1; omega) fun i => near _ (next.2 i)
          refine ⟨ep', ein', way.tail ?_⟩
          obtain ⟨run, d, g, μ, t, h₁, h₂, h₃⟩ := s
          refine ⟨.sub c.q e.q (sign y e.p) (fun i => e.tape i (e.head i)) e'.q d g μ, rfl, rfl,
            (sub_iff hy ein ep _).mpr ⟨⟨run, t⟩, rfl, fun _ => rfl, ?_, ?_⟩⟩
          · rw [← follow_eq h₁ h₂ h₃]; exact ein'
          · rw [← follow_eq h₁ h₂ h₃]; exact fun _ _ _ => rfl
      obtain ⟨e, he, stop⟩ := hV.2.1 y
      refine (way.tail call).trans ((sim e he).2.2.tail ?_)
      have done : ∀ z, -(M : ℤ) ≤ z → z ≤ -(M : ℤ) + m → ∀ k ∈ Tiles.pair (-M) m (shows x c e)
          (shows x { c with q := N.answer A c } V.init) z,
          k.2 = (k.1.1, k.1.2.1, fresh V k.1.1) := by
        refine forall_mem_pair.mpr fun z _ _ => ?_
        exact Prod.ext rfl (Prod.ext rfl (fresh_signs z).symm)
      by_cases yes : N.Yes A c
      · have acc : e.q ∈ V.acc := by
          obtain ⟨e', he', acc⟩ := (hV.2.2 y).mpr ((answered hy).mp yes)
          rcases ReflTransGen.cases_head (hV.1.path he' he stop) with k | ⟨b, s, -⟩
          · exact k ▸ acc
          · exact absurd (.inl acc) s.1
        exact ⟨.yes c.q e.q, rfl, congrArg Sum.inl (ite_eq_left yes).symm,
          fun z h₁ h₂ => ⟨acc, done z h₁ h₂⟩⟩
      · have rej : e.q ∈ V.rej := stop.resolve_left fun acc =>
          yes ((answered hy).mpr ((hV.2.2 y).mp ⟨e, he, acc⟩))
        exact ⟨.no c.q e.q, rfl, congrArg Sum.inl (ite_eq_right yes).symm,
          fun z h₁ h₂ => ⟨rej, done z h₁ h₂⟩⟩

end tiles

end Call
end Arche.Lessons.Complexity.Machine
