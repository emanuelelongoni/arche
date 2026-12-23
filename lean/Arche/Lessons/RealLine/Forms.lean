import Mathlib

namespace Arche.Lessons.RealLine.Forms
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Lim (x : ℕ → K) (s : K) :=
  ∀ ε : K, 0 < ε → ∃ N, ∀ n ≥ N, |x n - s| < ε

def CauchySeqK (x : ℕ → K) :=
  ∀ ε : K, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, |x m - x n| < ε

variable (K) in
def A := ∀ S : Set K, S.Nonempty → BddAbove S → ∃ s, IsLUB S s
variable (K) in
def B := ∀ x : ℕ → K, Monotone x → BddAbove (Set.range x) → ∃ s, Lim x s
variable (K) in
def C := (∀ x : K, ∃ n : ℕ, x < n) ∧
  ∀ a b : ℕ → K, Monotone a → Antitone b → (∀ n, a n ≤ b n) →
    ∃ s, ∀ n, a n ≤ s ∧ s ≤ b n
variable (K) in
def D := (∀ x : K, ∃ n : ℕ, x < n) ∧
  ∀ x : ℕ → K, CauchySeqK x → ∃ s, Lim x s

private theorem step1 (h : A K) : B K := by
  intro x inc bd
  obtain ⟨s, hs⟩ := h _ (Set.range_nonempty x) bd
  refine ⟨s, fun e he => ?_⟩
  obtain ⟨_, ⟨N, rfl⟩, hn, _⟩ := hs.exists_between (sub_lt_self s he)
  exact ⟨N, fun n hn' => abs_lt.mpr (by
    constructor <;> linarith [inc hn', show x n ≤ s from hs.1 ⟨n,rfl⟩])⟩

private theorem unique {x : ℕ → K} {s t : K} (a : Lim x s) (b : Lim x t) : s = t := by
  by_contra ne
  have hp := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨i, hi⟩ := a _ (half_pos hp)
  obtain ⟨j, hj⟩ := b _ (half_pos hp)
  have p := abs_lt.mp (hi _ (le_max_left i j))
  have q := abs_lt.mp (hj _ (le_max_right i j))
  rcases abs_cases (s-t) with r | r <;> linarith

private theorem step2 (h : B K) : C K := by
  constructor
  · intro y
    by_contra! bd
    obtain ⟨s, hs⟩ := h (fun n => (n : K)) (fun _ _ h => Nat.cast_le.mpr h)
      ⟨y, by rintro _ ⟨n,rfl⟩; exact bd n⟩
    have shift : Lim (fun n : ℕ => (↑(n+1) : K)) s := by
      intro e he
      obtain ⟨N, hn⟩ := hs e he
      exact ⟨N, fun n hN => hn (n+1) (by omega)⟩
    have plus : Lim (fun n : ℕ => (↑(n+1) : K)) (s+1) := by
      intro e he
      obtain ⟨N, hn⟩ := hs e he
      exact ⟨N, fun n hN => by simpa using hn n hN⟩
    linarith [unique shift plus]
  · intro a b ha hb hab
    have cross (m n) : a m ≤ b n :=
      (ha (le_max_left m n)).trans ((hab _).trans (hb (le_max_right m n)))
    obtain ⟨s, hs⟩ := h a ha ⟨b 0, by rintro _ ⟨m,rfl⟩; exact cross m 0⟩
    refine ⟨s, fun n => ⟨?_, ?_⟩⟩
    · by_contra! lt
      obtain ⟨N, hn⟩ := hs _ (sub_pos.mpr lt)
      linarith [(abs_lt.mp (hn _ (le_max_left N n))).2, ha (le_max_right N n)]
    · by_contra! lt
      obtain ⟨N, hn⟩ := hs _ (sub_pos.mpr lt)
      linarith [(abs_lt.mp (hn N le_rfl)).1, cross N n]

private def r (K : Type*) [Field K] (k : ℕ) : K := (2^k)⁻¹
private theorem rp (k : ℕ) : 0 < r K k := by unfold r; positivity
omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem halfR (k : ℕ) : r K (k+1) = r K k / 2 := by
  simp [r, pow_succ, div_eq_mul_inv, mul_comm]

private theorem small (arch : ∀ x : K, ∃ n : ℕ, x < n) {d e : K}
    (_hd : 0 < d) (he : 0 < e) : ∃ k, d * r K k < e := by
  obtain ⟨k,hk⟩ := arch (d/e)
  have bound (n : ℕ) : (n : K) + 1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Nat.cast_succ]; linarith [Nat.cast_nonneg (α := K) n]
  refine ⟨k, ?_⟩
  rw [r, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ he] at hk
  nlinarith [bound k]

private theorem step3 (h : C K) : D K := by
  refine ⟨h.1, ?_⟩
  intro x hx
  choose N hN using fun k => hx _ (rp (K := K) k)
  let n : ℕ → ℕ := Nat.rec (N 0) (fun k i => max (i+1) (N (k+1)))
  have inc : StrictMono n := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have bn (k) : N k ≤ n k := by cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have near (k m) (hm : n k ≤ m) := abs_lt.mp (hN k m ((bn k).trans hm) _ (bn k))
  let a := fun k => x (n k) - 2*r K k
  let b := fun k => x (n k) + 2*r K k
  have next (k) := near k _ (inc (Nat.lt_succ_self k)).le
  have ha : Monotone a := monotone_nat_of_le_succ fun k => by
    dsimp [a]; linarith [next k, halfR (K := K) k]
  have hb : Antitone b := antitone_nat_of_succ_le fun k => by
    dsimp [b]; linarith [next k, halfR (K := K) k]
  obtain ⟨s,hs⟩ := h.2 a b ha hb (fun k => by dsimp [a,b]; linarith [rp (K := K) k])
  refine ⟨s, fun e he => ?_⟩
  obtain ⟨k,hk⟩ := small h.1 (show (0:K) < 3 by norm_num) he
  refine ⟨n k, fun m hm => abs_lt.mpr ?_⟩
  have p := hs k
  dsimp [a,b] at p
  constructor <;> linarith [near k m hm]

private theorem step4 (h : D K) : A K := by
  classical
  rintro S ⟨x,hx⟩ ⟨u,hu⟩
  let split := fun p : K × K =>
    let c := (p.1+p.2)/2
    if c ∈ upperBounds S then (p.1,c) else (c,p.2)
  let p : ℕ → K × K := Nat.rec (x-1,u) (fun _ q => split q)
  let a := fun k => (p k).1
  let b := fun k => (p k).2
  have branch (k) :
      (a (k+1) = a k ∧ b (k+1) = (a k+b k)/2 ∧ b (k+1) ∈ upperBounds S) ∨
      (a (k+1) = (a k+b k)/2 ∧ b (k+1) = b k ∧ a (k+1) ∉ upperBounds S) := by
    change ((split (p k)).1 = _ ∧ (split (p k)).2 = _ ∧ (split (p k)).2 ∈ _) ∨
      ((split (p k)).1 = _ ∧ (split (p k)).2 = _ ∧ (split (p k)).1 ∉ _)
    unfold split
    dsimp only
    split
    · exact Or.inl ⟨rfl,rfl,by assumption⟩
    · exact Or.inr ⟨rfl,rfl,by assumption⟩
  have inv (k) : a k ∉ upperBounds S ∧ b k ∈ upperBounds S ∧
      a k < b k ∧ b k - a k = (u-(x-1))*r K k := by
    induction k with
    | zero =>
      change x-1 ∉ upperBounds S ∧ u ∈ upperBounds S ∧ x-1 < u ∧ u-(x-1) = _
      exact ⟨fun f => by linarith [f hx], hu, by linarith [hu hx], by simp [r]⟩
    | succ k ih =>
      rw [halfR, ← mul_div_assoc, ← ih.2.2.2]
      rcases branch k with ⟨l,m,t⟩ | ⟨l,m,t⟩
      · exact ⟨l.symm ▸ ih.1,t,by linarith [ih.2.2.1],by linarith⟩
      · exact ⟨t,m.symm ▸ ih.2.1,by linarith [ih.2.2.1],by linarith⟩
  have nest (k) : a k ≤ a (k+1) ∧ b (k+1) ≤ b k := by
    rcases branch k with ⟨l,m,_⟩ | ⟨l,m,_⟩ <;> constructor <;> linarith [(inv k).2.2.1]
  have ha := monotone_nat_of_le_succ (f := a) fun k => (nest k).1
  have hb := antitone_nat_of_succ_le (f := b) fun k => (nest k).2
  have narrow (e : K) (he : 0 < e) : ∃ k, b k - a k < e := by
    obtain ⟨k,hk⟩ := small h.1 (show 0 < u-(x-1) by linarith [hu hx]) he
    exact ⟨k, (inv k).2.2.2.trans_lt hk⟩
  have cauchy (z : ℕ → K) (hz : ∀ i, a i ≤ z i ∧ z i ≤ b i) : CauchySeqK z := by
    intro e he
    obtain ⟨k,hk⟩ := narrow e he
    refine ⟨k, fun m hm n hn => abs_lt.mpr ?_⟩
    constructor <;> linarith [ha hm, ha hn, hb hm, hb hn, hz m, hz n]
  obtain ⟨s,hs⟩ := h.2 a (cauchy a fun i => ⟨le_rfl,(inv i).2.2.1.le⟩)
  obtain ⟨t,ht⟩ := h.2 b (cauchy b fun i => ⟨(inv i).2.2.1.le,le_rfl⟩)
  have same : Lim b s := by
    intro e he
    obtain ⟨k,hk⟩ := narrow _ (half_pos he)
    obtain ⟨N,hN⟩ := hs _ (half_pos he)
    refine ⟨max k N, fun n hn => abs_lt.mpr ?_⟩
    obtain ⟨l,m⟩ := max_le_iff.mp hn
    constructor <;> linarith [abs_lt.mp (hN n m), ha l, hb l, (inv n).2.2.1]
  obtain rfl := unique same ht
  refine ⟨s, ?_, ?_⟩
  · intro y hy
    by_contra! lt
    obtain ⟨N,hn⟩ := ht _ (sub_pos.mpr lt)
    linarith [(abs_lt.mp (hn N le_rfl)).2, (inv N).2.1 hy]
  · intro y hy
    by_contra! lt
    obtain ⟨N,hn⟩ := hs _ (sub_pos.mpr lt)
    exact (inv N).1 (fun z hz => (hy hz).trans (by linarith [(abs_lt.mp (hn N le_rfl)).1]))

/-- ana.line.equivalent-forms.proof, the four implications in cyclic order. -/
theorem forms (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (A K → B K) ∧ (B K → C K) ∧ (C K → D K) ∧ (D K → A K) :=
  ⟨step1, step2, step3, step4⟩

end Arche.Lessons.RealLine.Forms
