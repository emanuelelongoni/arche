import Mathlib
namespace Arche.Lessons.TruthInStructures.Games

-- A relational language, with equality built in. Bound variables go at the front.
inductive Form (R : ℕ → Type*) : ℕ → Type _ where
  | eq {k} : Fin k → Fin k → Form R k
  | rel {k l} : R l → (Fin l → Fin k) → Form R k
  | neg {k} : Form R k → Form R k
  | conj {k} : Form R k → Form R k → Form R k
  | ex {k} : Form R (k+1) → Form R k

variable {R : ℕ → Type*} {A B : Type*} {k : ℕ}
abbrev Interp (R : ℕ → Type*) (A : Type*) := ∀ l, R l → (Fin l → A) → Prop

def depth : {k : ℕ} → Form R k → ℕ
  | _, .eq .. | _, .rel .. => 0
  | _, .neg p => depth p
  | _, .conj p q => max (depth p) (depth q)
  | _, .ex p => depth p + 1

def holds (I : Interp R A) : {k : ℕ} → Form R k → (Fin k → A) → Prop
  | _, .eq i j, a => a i = a j
  | _, .rel s t, a => I _ s (a ∘ t)
  | _, .neg p, a => ¬ holds I p a
  | _, .conj p q, a => holds I p a ∧ holds I q a
  | _, .ex p, a => ∃ x, holds I p (Fin.cons x a)

variable (I : Interp R A) (J : Interp R B)
def PartialIso (a : Fin k → A) (b : Fin k → B) :=
  (∀ i j, a i = a j ↔ b i = b j) ∧
  ∀ l (s : R l) (t : Fin l → Fin k), I l s (a ∘ t) ↔ J l s (b ∘ t)

def Win : ℕ → {k : ℕ} → (Fin k → A) → (Fin k → B) → Prop
  | 0, _, a, b => PartialIso I J a b
  | r+1, _, a, b =>
    (∀ x, ∃ y, Win r (Fin.cons x a) (Fin.cons y b)) ∧
    (∀ y, ∃ x, Win r (Fin.cons x a) (Fin.cons y b))

variable {I J}
lemma current [Nonempty A] {r} {a : Fin k → A} {b : Fin k → B}
    (h : Win I J r a b) : PartialIso I J a b := by
  induction r generalizing k with
  | zero => exact h
  | succ r ih =>
    rw [Win] at h
    obtain ⟨y, hy⟩ := h.1 (Classical.arbitrary A)
    obtain ⟨eq, rel⟩ := ih hy
    constructor
    · intro i j
      simpa using eq i.succ j.succ
    · intro l s t
      simpa [Function.comp_def] using rel l s (Fin.succ ∘ t)

/-- logic.models.games.proof (a), from any position. -/
theorem agreement [Nonempty A] (p : Form R k) {r} {a : Fin k → A} {b : Fin k → B}
    (h : Win I J r a b) (d : depth p ≤ r) : holds I p a ↔ holds J p b := by
  induction p generalizing r with
  | eq i j => exact (current h).1 i j
  | rel s t => exact (current h).2 _ s t
  | neg p ih => exact not_congr (ih h d)
  | conj p q ip iq =>
    rw [depth, max_le_iff] at d
    exact and_congr (ip h d.1) (iq h d.2)
  | ex p ih =>
    rw [depth] at d
    cases r with
    | zero => omega
    | succ r =>
      rw [Win] at h
      rw [holds, holds]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, w⟩ := h.1 x
        exact ⟨y, (ih w (by omega)).mp hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, w⟩ := h.2 y
        exact ⟨x, (ih w (by omega)).mpr hy⟩

-- Use all ordered pairs of marked points, including the two sentinels.
def Gap (t a b c d : ℕ) := (c ≤ a ↔ d ≤ b) ∧
  (c - a = d - b ∨ (t ≤ c - a ∧ t ≤ d - b))

structure Board (t m n : ℕ) (P : ℕ → ℕ → Prop) : Prop where
  lo : P 0 0
  hi : P (m+1) (n+1)
  gap : ∀ {a b c d}, P a b → P c d → Gap t a b c d

variable {t m n : ℕ} {P : ℕ → ℕ → Prop}
lemma flip (h : Board t m n P) : Board t n m (fun x y => P y x) := by
  refine ⟨h.lo, h.hi, ?_⟩
  intro a b c d ab cd
  have g := h.gap ab cd
  unfold Gap at *
  omega

lemma divide {a b c d x : ℕ} (ht : 0 < t) (hx : a ≤ x) (xc : x ≤ c)
    (g : Gap (2*t) a b c d) (rev : Gap (2*t) c d a b) :
    ∃ y, b ≤ y ∧ y ≤ d ∧ Gap t a b x y ∧ Gap t x y c d := by
  unfold Gap at *
  by_cases eq : c - a = d - b
  · exact ⟨b + (x-a), by omega⟩
  by_cases small : x - a < t
  · exact ⟨b + (x-a), by omega⟩
  by_cases far : c - x < t
  · exact ⟨d - (c-x), by omega⟩
  exact ⟨b + t, by omega⟩

lemma joinGap {a b c d x y : ℕ} (ac : a ≤ c) (bd : b ≤ d) (cx : c ≤ x) (dy : d ≤ y)
    (g : Gap (2*t) a b c d) (f : Gap t c d x y) : Gap t a b x y := by
  unfold Gap at *
  omega

lemma move (h : Board (2*t) m n P) (ht : 0 < t) (x : ℕ) (hx : 0 < x) (hm : x ≤ m) :
    ∃ y, 0 < y ∧ y ≤ n ∧ Board t m n (fun i j => P i j ∨ i = x ∧ j = y) := by
  classical
  have low : ∃ u, ∃ a b, P a b ∧ a ≤ x ∧ x - a = u := ⟨x, 0, 0, h.lo, by omega⟩
  have high : ∃ u, ∃ c d, P c d ∧ x ≤ c ∧ c - x = u :=
    ⟨m+1-x, m+1, n+1, h.hi, by omega⟩
  obtain ⟨a,b,ab,ax,ea⟩ := Nat.find_spec low
  obtain ⟨c,d,cd,xc,ec⟩ := Nat.find_spec high
  obtain ⟨y,by',yd,g,f⟩ := divide ht ax xc (h.gap ab cd) (h.gap cd ab)
  have both {i j} (ij : P i j) : Gap t i j x y ∧ Gap t x y i j := by
    by_cases ix : i ≤ x
    · have le := Nat.find_min' low (m := x-i) ⟨i,j,ij,ix,rfl⟩
      have u := h.gap ij ab
      have v := h.gap ab ij
      have one := joinGap (by omega : i ≤ a) (by exact v.1.mp (by omega)) ax by' u g
      unfold Gap at *
      exact ⟨one, by omega⟩
    · have le := Nat.find_min' high (m := i-x) ⟨i,j,ij,by omega,rfl⟩
      have u := h.gap cd ij
      have v := h.gap ij cd
      have two : Gap t x y i j := by
        unfold Gap at *
        omega
      unfold Gap at *
      exact ⟨by omega, two⟩
  have bot := both h.lo
  have top := both h.hi
  refine ⟨y, by unfold Gap at bot; omega, by unfold Gap at top; omega,
    Or.inl h.lo, Or.inl h.hi, ?_⟩
  rintro i j l q (ij | ⟨rfl,rfl⟩) (lq | ⟨rfl,rfl⟩)
  · have u := h.gap ij lq
    unfold Gap at *
    omega
  · exact (both ij).1
  · exact (both lq).2
  · simp [Gap]

inductive OrderSym : ℕ → Type where
  | lt : OrderSym 2

def orderRel (A : Type*) [LinearOrder A] : Interp OrderSym A
  | _, .lt, v => v 0 < v 1

variable [LinearOrder A] [LinearOrder B]
def pos (e : A ≃o Fin m) (x : A) := (e x).val + 1
lemma pos_le (e : A ≃o Fin m) (x y : A) : pos e x ≤ pos e y ↔ x ≤ y := by
  simp [pos]

lemma answer (e : A ≃o Fin m) (f : B ≃o Fin n) (h : Board (2*t) m n P)
    (ht : 0 < t) (x : A) :
    ∃ y : B, Board t m n (fun i j => P i j ∨ i = pos e x ∧ j = pos f y) := by
  obtain ⟨y,hy,yn,w⟩ := move h ht (pos e x) (Nat.succ_pos _) (e x).isLt
  refine ⟨f.symm ⟨y-1, by omega⟩, ?_⟩
  have eq : pos f (f.symm ⟨y-1, by omega⟩) = y := by simp [pos, Nat.sub_add_cancel hy]
  rwa [eq]

lemma strategy (e : A ≃o Fin m) (f : B ≃o Fin n) (r : ℕ) (h : Board (2^r) m n P)
    (a : Fin k → A) (b : Fin k → B) (marked : ∀ i, P (pos e (a i)) (pos f (b i))) :
    Win (orderRel A) (orderRel B) r a b := by
  induction r generalizing P k with
  | zero =>
    have le (i j : Fin k) : a i ≤ a j ↔ b i ≤ b j := by
      rw [← pos_le e, ← pos_le f]
      exact (h.gap (marked j) (marked i)).1
    rw [Win]
    constructor
    · intro i j
      rw [le_antisymm_iff, le_antisymm_iff, le, le]
    · rintro _ ⟨⟩ v
      exact lt_iff_not_ge.trans ((not_congr (le (v 1) (v 0))).trans lt_iff_not_ge.symm)
  | succ r ih =>
    rw [pow_succ'] at h
    rw [Win]
    constructor
    · intro x
      obtain ⟨y,w⟩ := answer e f h (by positivity) x
      refine ⟨y, ih w _ _ ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact Or.inr ⟨rfl,rfl⟩
      | succ j => exact Or.inl (marked j)
    · intro y
      obtain ⟨x,w⟩ := answer f e (flip h) (by positivity) y
      refine ⟨x, ih (flip w) _ _ ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact Or.inr ⟨rfl,rfl⟩
      | succ j => exact Or.inl (marked j)

/-- logic.models.games.proof (b). Initial distances count the sentinel gap. -/
theorem longOrders (A B : Type*) [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]
    (r : ℕ) (ha : 2^r - 1 ≤ Fintype.card A) (hb : 2^r - 1 ≤ Fintype.card B) :
    Win (orderRel A) (orderRel B) r Fin.elim0 Fin.elim0 := by
  let m := Fintype.card A
  let n := Fintype.card B
  let P := fun i j => (i = 0 ∧ j = 0) ∨ (i = m+1 ∧ j = n+1)
  have init : Board (2^r) m n P := by
    refine ⟨Or.inl ⟨rfl,rfl⟩, Or.inr ⟨rfl,rfl⟩, ?_⟩
    intro i j l q u v
    unfold P at u v
    unfold Gap
    omega
  exact strategy (Fintype.orderIsoFinOfCardEq A rfl).symm
    (Fintype.orderIsoFinOfCardEq B rfl).symm r init _ _ (fun i => Fin.elim0 i)

/-- logic.models.games.proof (c). Even the standard finite chains preclude a definition. -/
theorem noParity : ¬ ∃ p : Form OrderSym 0, ∀ m : ℕ, 0 < m →
    (holds (orderRel (Fin m)) p Fin.elim0 ↔ Even m) := by
  rintro ⟨p,h⟩
  let m := 2 ^ depth p
  have hm : 0 < m := by unfold m; positivity
  have : NeZero m := ⟨hm.ne'⟩
  have w := longOrders (Fin m) (Fin (m+1)) (depth p)
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
  have eq := agreement p w le_rfl
  rw [h m hm, h (m+1) (by omega), Nat.even_add_one] at eq
  exact iff_not_self eq

/-- logic.models.games.proof, sentence agreement, the long-chain strategy and parity. -/
theorem certificate :
    (∀ {R : ℕ → Type*} {A B : Type*} [Nonempty A] [Nonempty B]
      (I : Interp R A) (J : Interp R B) (r : ℕ), Win I J r Fin.elim0 Fin.elim0 →
      ∀ p : Form R 0, depth p ≤ r → (holds I p Fin.elim0 ↔ holds J p Fin.elim0)) ∧
    (∀ (A B : Type*) [LinearOrder A] [LinearOrder B] [Fintype A] [Fintype B]
      (r : ℕ), 2^r - 1 ≤ Fintype.card A → 2^r - 1 ≤ Fintype.card B →
      Win (orderRel A) (orderRel B) r Fin.elim0 Fin.elim0) ∧
    (¬ ∃ p : Form OrderSym 0, ∀ m : ℕ, 0 < m →
      (holds (orderRel (Fin m)) p Fin.elim0 ↔ Even m)) :=
  ⟨fun _ _ _ h p d => agreement p h d, longOrders, noParity⟩

end Arche.Lessons.TruthInStructures.Games
