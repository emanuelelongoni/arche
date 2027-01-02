import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsWalks1.Cut

abbrev Walk := List Bool
def height : Walk → ℤ
  | [] => 0
  | s :: w => (if s then 1 else -1) + height w

@[simp] lemma height_nil : height [] = 0 := rfl

@[simp] lemma height_append (a b : Walk) : height (a ++ b) = height a + height b := by
  induction a with
  | nil => simp
  | cons s w ih => simp [height,ih,add_assoc]

lemma height_count (w : Walk) : height w = 2 * (w.count true : ℤ) - w.length := by
  induction w with
  | nil => simp
  | cons s w ih => cases s <;> simp [height,ih] <;> omega

/-- Reading a walk backwards changes each up-step to a down-step and vice versa. -/
def turn (w : Walk) := w.reverse.map Bool.not

@[simp] lemma turn_append (a b : Walk) : turn (a ++ b) = turn b ++ turn a := by
  simp [turn]

@[simp] lemma turn_len (a : Walk) : (turn a).length = a.length := by simp [turn]

@[simp] lemma turn_turn (a : Walk) : turn (turn a) = a := by
  simp [turn,List.map_reverse,Function.comp_def]

@[simp] lemma turn_height (w : Walk) : height (turn w) = -height w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [show turn (s::w) = turn w ++ [!s] by simp [turn],height_append,ih]
    cases s <;> simp [height]

lemma turn_ne {a : Walk} (h : a ≠ []) : turn a ≠ [] := by
  intro k
  have := congrArg turn k
  rw [turn_turn] at this
  exact h this

def Up (w : Walk) := ∀ x y, w = x ++ y → 0 ≤ height x
def Strict (w : Walk) := ∀ x y, w = x ++ y → x ≠ [] → 0 < height x
def Away (w : Walk) := ∀ x y, w = x ++ y → x ≠ [] → height x ≠ 0

/-- At the split a | b, all earlier positions are strictly higher,
and the remaining part never drops below the joint. -/
def First (a b : Walk) :=
  (∀ x y, a = x ++ y → y ≠ [] → height a < height x) ∧ Up b

lemma up_nil : Up [] := by simp [Up]
lemma strict_nil : Strict [] := by simp [Strict]

lemma up_append {a b : Walk} (ha : Up a) (hb : Up b) : Up (a ++ b) := by
  intro x y eq
  rcases List.append_eq_append_iff.mp eq with ⟨r,rfl,h⟩|⟨r,h,_⟩
  · rw [height_append]
    exact add_nonneg (ha a [] (by simp)) (hb r y h)
  · exact ha x r h

lemma strict_up {a : Walk} (h : Strict a) : Up a := by
  intro x y eq
  by_cases e : x = []
  · simp [e]
  exact (h x y eq e).le

lemma first_iff (a b : Walk) : First a b ↔ Strict (turn a) ∧ Up b := by
  apply and_congr_left'
  constructor
  · intro h x y eq hx
    have k := congrArg turn eq
    rw [turn_turn,turn_append] at k
    have t := h _ _ k (turn_ne hx)
    rw [k,height_append,turn_height,turn_height] at t
    omega
  · intro h x y eq hy
    have t := h (turn y) (turn x) (by rw [eq,turn_append]) (turn_ne hy)
    rw [turn_height] at t
    rw [eq,height_append]
    omega

/-- Existence of the first minimum, obtained by comparing the start with the
first minimum after the initial step. A tie is awarded to the start. -/
lemma first_exists (w : Walk) : ∃ a b, w = a ++ b ∧ First a b := by
  induction w with
  | nil => exact ⟨[],[],rfl, (first_iff _ _).mpr ⟨strict_nil,up_nil⟩⟩
  | cons s w ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := ih
    by_cases h : height (s::a) < 0
    · refine ⟨s::a,b,rfl,?_,hb⟩
      rintro (_|⟨t,x⟩) y eq hy
      · exact h
      · obtain ⟨rfl,e⟩ := List.cons.inj eq
        simp only [height,add_lt_add_iff_left]
        exact ha x y e hy
    · refine ⟨[],s::(a++b),rfl,(first_iff _ _).mpr ⟨strict_nil,?_⟩⟩
      apply up_append (a := s::a) (b := b) _ hb
      rintro (_|⟨t,x⟩) y eq
      · simp
      · obtain ⟨rfl,e⟩ := List.cons.inj eq
        by_cases hy : y = []
        · subst y
          change a = x ++ [] at e
          rw [List.append_nil] at e
          exact e ▸ le_of_not_gt h
        have hk := ha x y e hy
        simp only [height] at h ⊢
        omega

/-- Find the last occurrence of a level between zero and the final height.
A single step cannot jump over the level. -/
lemma last_exists (w : Walk) (m : ℤ) (hm : 0 ≤ m) (hw : m ≤ height w) :
    ∃ b r, w = b ++ r ∧ height b = m ∧ Strict r := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],[],rfl,le_antisymm hm hw,strict_nil⟩
  | append_singleton w s ih =>
    rcases hw.eq_or_lt with h|h
    · exact ⟨w ++ [s],[],(List.append_nil _).symm,h.symm,strict_nil⟩
    have h' : m ≤ height w := by
      cases s <;> simp [height] at h <;> omega
    obtain ⟨b,r,rfl,hb,hr⟩ := ih h'
    refine ⟨b,r ++ [s],List.append_assoc _ _ _,hb,?_⟩
    intro x y e hx
    rcases List.append_eq_append_iff.mp e with ⟨t,rfl,k⟩|⟨t,k,_⟩
    · by_cases hy : y = []
      · subst y
        simp only [List.append_nil] at k
        rw [← k]
        rw [List.append_assoc,height_append] at h
        omega
      · have : t = [] := by
          have := congrArg List.length k
          have := List.length_pos_iff.mpr hy
          simp only [List.length_cons,List.length_nil,List.length_append] at *
          exact List.length_eq_zero_iff.mp (by omega)
        subst t
        rw [List.append_nil] at hx ⊢
        exact hr _ [] (by simp) hx
    · exact hr x t k hx

lemma first_unique {a b c d : Walk} (e : a ++ b = c ++ d) (h : First a b)
    (k : First c d) : a = c ∧ b = d := by
  apply List.append_inj e
  rcases List.append_eq_append_iff.mp e with ⟨r,rfl,t⟩|⟨r,rfl,t⟩
  · by_cases hr : r = []
    · simp [hr]
    have x := h.2 _ _ t
    have y := k.1 _ _ rfl hr
    rw [height_append] at y
    omega
  · by_cases hr : r = []
    · simp [hr]
    have x := k.2 _ _ t
    have y := h.1 _ _ rfl hr
    rw [height_append] at y
    omega

lemma last_unique {b r d s : Walk} (e : b ++ r = d ++ s)
    (h : height b = height r) (k : height d = height s)
    (hr : Strict r) (hs : Strict s) : b = d ∧ r = s := by
  have t := congrArg height e
  rw [height_append,height_append] at t
  apply List.append_inj e
  rcases List.append_eq_append_iff.mp e with ⟨x,rfl,u⟩|⟨x,rfl,u⟩
  · by_cases hx : x = []
    · simp [hx]
    have := hr x s u hx
    rw [height_append] at k
    rw [height_append] at t
    omega
  · by_cases hx : x = []
    · simp [hx]
    have := hs x r u hx
    rw [height_append] at h
    rw [height_append] at t
    omega

abbrev Home (n : ℕ) := {w : Walk // w.length = 2*n ∧ height w = 0}
abbrev High (n : ℕ) := {w : Walk // w.length = 2*n ∧ Up w}
abbrev Never (n : ℕ) := {w : Walk // w.length = 2*n ∧ Away w}

def Move (w z : Walk) : Prop := ∃ a b, w = a ++ b ∧ First a b ∧ z = b ++ turn a

lemma move_exists {n : ℕ} (w : Home n) : ∃ z : High n, Move w.val z.val := by
  obtain ⟨a,b,e,h⟩ := first_exists w.val
  have len := w.property.1
  rw [e,List.length_append] at len
  refine ⟨⟨b ++ turn a,?_,up_append h.2 (strict_up ((first_iff _ _).mp h).1)⟩,a,b,e,h,rfl⟩
  rw [List.length_append,turn_len,add_comm,len]

lemma move_back {n : ℕ} (z : High n) : ∃ w : Home n, Move w.val z.val := by
  obtain ⟨len,up⟩ := z.property
  have ht := height_count z.val
  have hz := up z.val [] (by simp)
  let m := height z.val / 2
  have hm : 0 ≤ m ∧ m ≤ height z.val ∧ height z.val = 2*m := by unfold m; omega
  obtain ⟨b,r,e,k,t⟩ := last_exists z.val m hm.1 hm.2.1
  have hb : Up b := by
    intro x y f
    exact up x (y ++ r) (by rw [e,f,List.append_assoc])
  have hr := hm.2.2
  rw [e,height_append] at hr
  rw [e,List.length_append] at len
  refine ⟨⟨turn r ++ b,?_,?_⟩,turn r,b,rfl,(first_iff _ _).mpr ?_,?_⟩
  · rw [List.length_append,turn_len,add_comm,len]
  · rw [height_append,turn_height]
    omega
  · rw [turn_turn]
    exact ⟨t,hb⟩
  · rw [turn_turn,e]

theorem correspondence (n : ℕ) : ∃ f : Home n ≃ High n, ∀ w, Move w.val (f w).val := by
  choose f hf using (move_exists (n := n))
  have bij : Function.Bijective f := by
    constructor
    · intro w v e
      obtain ⟨a,b,h,ha,k⟩ := hf w
      obtain ⟨c,d,j,hc,l⟩ := hf v
      have eh := w.property.2
      have ej := v.property.2
      rw [h,height_append] at eh
      rw [j,height_append] at ej
      rw [e] at k
      obtain ⟨r,s⟩ := last_unique (k.symm.trans l) (by rw [turn_height]; omega)
        (by rw [turn_height]; omega) ((first_iff _ _).mp ha).1 ((first_iff _ _).mp hc).1
      have S := congrArg turn s
      rw [turn_turn,turn_turn] at S
      exact Subtype.ext (by rw [h,j,r,S])
    · intro z
      obtain ⟨w,a,b,h,ha,k⟩ := move_back z
      obtain ⟨c,d,j,hc,l⟩ := hf w
      obtain ⟨r,s⟩ := first_unique (h.symm.trans j) ha hc
      exact ⟨w,Subtype.ext (by rw [l,k,r,s])⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

def flip (w : Walk) := w.map Bool.not

@[simp] lemma flip_flip (w : Walk) : flip (flip w) = w := by
  simp [flip,Function.comp_def]

@[simp] lemma flip_len (w : Walk) : (flip w).length = w.length := by simp [flip]

@[simp] lemma flip_height (w : Walk) : height (flip w) = -height w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [show flip (s::w) = (!s)::flip w by rfl]
    cases s <;> simp [height,ih] <;> omega

lemma away_flip {w : Walk} (h : Away w) : Away (flip w) := by
  intro x y e hx
  have eq := congrArg flip e
  rw [flip_flip,show flip (x ++ y) = flip x ++ flip y by simp [flip]] at eq
  have ht := h _ _ eq (by simpa [flip] using hx)
  rw [flip_height] at ht
  omega

lemma away_true (w : Walk) : Away (true :: w) ↔ Up w := by
  constructor
  · intro h x y e
    by_contra! hneg
    obtain ⟨b,r,hb,he,_⟩ := last_exists (flip x) 1 (by decide) (by rw [flip_height]; omega)
    have g := congrArg flip hb
    rw [flip_flip,show flip (b ++ r) = flip b ++ flip r by simp [flip]] at g
    have := h (true :: flip b) (flip r ++ y) (by rw [e,g]; simp) (by simp)
    simp [height,he] at this
  · intro h
    rintro (_|⟨s,x⟩) y e hx
    · contradiction
    obtain ⟨rfl,k⟩ := List.cons.inj e
    have := h x y k
    simp only [height,ite_true]
    omega

lemma up_last {w : Walk} (b : Bool) (h : Up w) (hp : 0 < height w) : Up (w ++ [b]) := by
  intro x y e
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,k⟩|⟨t,k,_⟩
  · rw [height_append]
    cases t with
    | nil => simp; omega
    | cons u v =>
      have hv := congrArg List.length k
      simp only [List.length_cons,List.length_nil,List.length_append] at hv
      have : v = [] := List.length_eq_zero_iff.mp (by omega)
      subst v
      cases u <;> simp [height] <;> omega
  · exact h x t k

abbrev OddHigh (n : ℕ) := {w : Walk // w.length = 2*n+1 ∧ Up w}

def finish (n : ℕ) (p : OddHigh n × Bool) : High (n+1) :=
  ⟨p.1.val ++ [p.2],by simp [p.1.property.1]; omega,up_last _ p.1.property.2 (by
    have he := height_count p.1.val
    have h := p.1.property.2 p.1.val [] (by simp)
    have := p.1.property.1
    omega)⟩

lemma finish_bij (n : ℕ) : Function.Bijective (finish n) := by
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ e
    have h : x.val ++ [a] = y.val ++ [b] := congrArg Subtype.val e
    obtain ⟨hx,hab⟩ := List.append_inj h (x.property.1.trans y.property.1.symm)
    exact Prod.ext (Subtype.ext hx) (List.cons.inj hab).1
  · rintro ⟨w,len,hw⟩
    cases w using List.reverseRecOn with
    | nil => simp at len
    | append_singleton w b =>
      refine ⟨(⟨w,?_,?_⟩,b),rfl⟩
      · simp at len; omega
      · intro x y h
        exact hw x (y ++ [b]) (by rw [h,List.append_assoc])

def start (n : ℕ) : OddHigh n × Bool → Never (n+1)
  | (w,true) => ⟨true :: w.val,by simp [w.property.1]; omega,(away_true _).mpr w.property.2⟩
  | (w,false) => ⟨false :: flip w.val,by simp [w.property.1]; omega,
      away_flip ((away_true _).mpr w.property.2)⟩

lemma start_bij (n : ℕ) : Function.Bijective (start n) := by
  constructor
  · rintro ⟨x,(_|_)⟩ ⟨y,(_|_)⟩ h <;> simp [start] at h
    · have k := congrArg flip h
      rw [flip_flip,flip_flip] at k
      exact Prod.ext (Subtype.ext k) rfl
    · exact Prod.ext (Subtype.ext h) rfl
  · rintro ⟨(_|⟨b,w⟩),len,hw⟩
    · simp at len
    simp at len
    cases b with
    | true => exact ⟨(⟨w,by omega,(away_true _).mp hw⟩,true),rfl⟩
    | false =>
      have hu : Up (flip w) := (away_true _).mp (away_flip hw)
      exact ⟨(⟨flip w,by rw [flip_len]; omega,hu⟩,false),Subtype.ext (by simp [start])⟩

lemma away_count (n : ℕ) : Nat.card (Never n) = Nat.card (High n) := by
  cases n with
  | zero =>
    have hu : ∀ w, w.length = 2*0 → (Away w ↔ Up w) := by
      intro w h
      have hw : w = [] := List.length_eq_zero_iff.mp h
      simp [hw,Away,Up]
    have e : (fun w : Walk => w.length = 2*0 ∧ Away w) =
        (fun w : Walk => w.length = 2*0 ∧ Up w) :=
      funext fun w => propext (and_congr_right (hu w))
    unfold Never High
    rw [e]
  | succ n =>
    exact Nat.card_congr ((Equiv.ofBijective _ (start_bij n)).symm.trans
      (Equiv.ofBijective _ (finish_bij n)))

open Finset

abbrev Choices (n : ℕ) := {s : Finset (Fin (2*n)) // s.card = n}

def encodeSteps (n : ℕ) (s : Choices n) : Home n :=
  ⟨List.ofFn (fun i => decide (i ∈ s.val)),by simp,by
    rw [height_count,List.length_ofFn,List.count_ofFn]
    have e : (univ.filter (fun i => decide (i ∈ s.val) = true)) = s.val := by ext; simp
    rw [e,s.property]
    omega⟩

lemma encode_bij (n : ℕ) : Function.Bijective (encodeSteps n) := by
  constructor
  · intro s t h
    have k : (fun i => decide (i ∈ s.val)) = (fun i => decide (i ∈ t.val)) :=
      List.ofFn_injective (congrArg Subtype.val h)
    apply Subtype.ext
    ext i
    simpa using congrFun k i
  · rintro ⟨w,len,h⟩
    have rep : ∃ f : Fin (2*n) → Bool, List.ofFn f = w := by
      rw [← len]
      exact ⟨w.get,List.ofFn_get _⟩
    obtain ⟨f,rfl⟩ := rep
    rw [height_count,List.count_ofFn,List.length_ofFn] at h
    refine ⟨⟨univ.filter fun i => f i = true,by omega⟩,Subtype.ext ?_⟩
    change List.ofFn (fun i => decide (i ∈ univ.filter fun i => f i = true)) = List.ofFn f
    congr 1
    ext i
    simp

lemma home_count (n : ℕ) : Nat.card (Home n) = (2*n).choose n := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (encode_bij n))]
  have e : univ.filter (fun s : Finset (Fin (2*n)) => s.card = n) =
      powersetCard n univ := by ext; simp
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,e,card_powersetCard,card_univ,Fintype.card_fin]

theorem certificate (n : ℕ) :
    (∃ f : Home n ≃ High n, ∀ w, Move w.val (f w).val) ∧
    Nat.card (Home n) = (2*n).choose n ∧ Nat.card (Never n) = (2*n).choose n := by
  obtain ⟨f,hf⟩ := correspondence n
  exact ⟨⟨f,hf⟩,home_count n,by rw [away_count,← Nat.card_congr f,home_count]⟩

end Arche.Lessons.Astra.ClaimsWalks1.Cut
