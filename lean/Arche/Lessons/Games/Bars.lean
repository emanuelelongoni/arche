import Mathlib
namespace Arche.Lessons.Games.Bars
open Finset
structure Bar where
  x : ℕ
  y : ℕ
  vert : Bool

def tile {A : Type} [AddCommMonoid A] (k : ℕ) (f : ℕ → ℕ → A) (b : Bar) :=
  ∑ t ∈ range k, if b.vert then f (b.x+t) b.y else f b.x (b.y+t)

def rect {A : Type} [AddCommMonoid A] (m n : ℕ) (f : ℕ → ℕ → A) :=
  ∑ i ∈ range m, ∑ j ∈ range n, f i j

-- Testing single-cell indicators says exactly that every multiplicity is correct.
def Cover (k m n : ℕ) := ∃ bs : List Bar, ∀ (A : Type) [AddCommMonoid A]
    (f : ℕ → ℕ → A), rect m n f = (bs.map (tile k f)).sum

lemma turn {k m n} (h : Cover k m n) : Cover k n m := by
  obtain ⟨bs,e⟩ := h
  refine ⟨bs.map fun b => ⟨b.y,b.x,!b.vert⟩, ?_⟩
  intro A inst f
  unfold rect
  rw [sum_comm]
  change rect m n (fun i j => f j i) = _
  rw [e, List.map_map]
  congr 2
  funext b
  cases b with
  | mk x y v => cases v <;> simp [Function.comp,tile]

lemma parallel (k m n : ℕ) : Cover k m (k*n) := by
  induction n with
  | zero => exact ⟨[], by intros; simp [rect]⟩
  | succ n ih =>
    obtain ⟨bs,e⟩ := ih
    refine ⟨bs ++ (List.range m).map fun i => ⟨i,k*n,false⟩, ?_⟩
    intro A inst f
    rw [List.map_append, List.sum_append, ← e, List.map_map]
    simp only [rect, Nat.mul_succ, sum_range_add, sum_add_distrib, Function.comp_def,
      tile, Bool.false_eq_true, ↓reduceIte, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]

lemma sufficient {k m n} (h : k ∣ m ∨ k ∣ n) : Cover k m n := by
  rcases h with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact turn (parallel k n a)
  · exact parallel k m a

def hit (k c i j : ℕ) : ℕ := if (i+j)%k=c then 1 else 0
lemma once {k c : ℕ} (hc : c < k) (a : ℕ) :
    ∑ t ∈ range k, hit k c a t = 1 := by
  let t := (c+k-a%k)%k
  have hk : 0 < k := by omega
  have ha := Nat.mod_lt a hk
  have ht : t < k := Nat.mod_lt _ hk
  have unique (j : ℕ) (hj : j < k) :
      (a+j)%k = c ↔ j=t := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
    unfold t
    have reduce (u : ℕ) (hu : u < k+k) : u%k = if u<k then u else u-k := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [reduce _ (by omega), reduce (c+k-a%k) (by omega)]
    split_ifs <;> omega
  calc
    _ = ∑ j ∈ range k, if j=t then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      simp only [hit, unique j (mem_range.mp hj)]
    _ = 1 := by simp [ht]

lemma uniform {k m n} (h : Cover k m n) {c : ℕ} (hc : c < k) :
    k * rect m n (hit k c) = m*n := by
  obtain ⟨bs,e⟩ := h
  have one (b : Bar) : tile k (hit k c) b = 1 := by
    convert once hc (b.x+b.y) using 1
    apply sum_congr rfl
    intro t _
    unfold hit
    split <;> simp [add_comm,add_left_comm]
  have total := e ℕ (fun _ _ => 1)
  have ct : tile k (fun _ _ => (1:ℕ)) = fun _ => k := by funext b; simp [tile]
  simp [rect,ct] at total
  rw [e]
  rw [show tile k (hit k c) = fun _ => 1 from funext one]
  simp
  simpa [mul_comm] using total.symm

def Evenly (k m n : ℕ) := ∀ c < k, k * rect m n (hit k c) = m*n
lemma swap {k m n} (h : Evenly k m n) : Evenly k n m := by
  intro c hc
  unfold rect
  rw [sum_comm, mul_comm n]
  simpa [rect,hit,add_comm] using h c hc

lemma strip {k m n} (hk : 0 < k) (h : Evenly k m n) : Evenly k (m%k) n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases small : m < k
    · rwa [Nat.mod_eq_of_lt small]
    rw [Nat.mod_eq_sub_mod (by omega)]
    apply ih (m-k) (by omega)
    intro c hc
    have all := h c hc
    have chunk := uniform (sufficient (m:=k) (n:=n) (Or.inl (dvd_refl k))) hc
    have splitEq : rect m n (hit k c) = rect k n (hit k c) + rect (m-k) n (hit k c) := by
      conv => lhs; rw [show m=k+(m-k) by omega]
      unfold rect
      rw [sum_range_add]
      simp only [hit, add_assoc, Nat.add_mod_left]
    rw [splitEq, mul_add, chunk] at all
    rw [Nat.sub_mul]
    omega

lemma tooMany {k r s} (h : Evenly k r s) (hr : 0 < r) (le : r ≤ s) (hs : s < k) : False := by
  have low : r ≤ rect r s (hit k (r-1)) := by
    unfold rect
    conv => lhs; rw [show r = ∑ _ ∈ range r, 1 by simp]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    have a := single_le_sum (f:=hit k (r-1) i) (fun _ _ => Nat.zero_le _)
      (show r-1-i ∈ range s by simp; omega)
    simpa [hit, show i+(r-1-i)=r-1 by omega, Nat.mod_eq_of_lt (show r-1<k by omega)] using a
  have bad := Nat.mul_le_mul_left k low
  rw [h _ (by omega), mul_comm k] at bad
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hs hr)) bad

/-- comb.games.bars.proof-by-colours. Strip complete blocks and count the short diagonal. -/
theorem colours (k m n : ℕ) (hk : 0 < k) : Cover k m n ↔ k ∣ m ∨ k ∣ n := by
  refine ⟨fun h => ?_, sufficient⟩
  have full : Evenly k m n := fun _ hc => uniform h hc
  have rest := swap (strip hk (swap (strip hk full)))
  by_contra! e
  have a := show 0 < m%k from Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero e.1)
  have b := show 0 < n%k from Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero e.2)
  rcases le_total (m%k) (n%k) with l|l
  · exact tooMany rest a l (Nat.mod_lt _ hk)
  · exact tooMany (swap rest) b l (Nat.mod_lt _ hk)

/-- comb.games.bars.proof-by-roots-of-unity. Evaluate the two geometric sums. -/
theorem roots (k m n : ℕ) (hk : 0 < k) : Cover k m n ↔ k ∣ m ∨ k ∣ n := by
  refine ⟨fun h => ?_, sufficient⟩
  by_cases u : k=1
  · simp [u]
  obtain ⟨bs,e⟩ := h
  let z := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk.ne'
  have nz := hz.ne_one (by omega)
  let f := fun i j : ℕ => z^(i+j)
  have zero (b : Bar) : tile k f b = 0 := by
    calc
      _ = z^(b.x+b.y) * ∑ t ∈ range k, z^t := by
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        rw [← pow_add]
        unfold f
        split <;> ring_nf
      _ = 0 := by rw [geom_sum_eq nz, hz.pow_eq_one]; simp
  have total : rect m n f = 0 := by rw [e]; rw [show tile k f = fun _ => 0 from funext zero]; simp
  simp only [rect,f,pow_add,← mul_sum,← sum_mul] at total
  rw [geom_sum_eq nz,geom_sum_eq nz,mul_eq_zero] at total
  simpa [div_eq_zero_iff, sub_eq_zero, nz, hz.pow_eq_one_iff_dvd] using total
end Arche.Lessons.Games.Bars
