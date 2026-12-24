import Arche.Lessons.Rings.Euclid

namespace Arche.Rings.EuclideanSteps
open Arche.Lessons.Rings.Euclid
variable {R : Type*} [CommRing R] [IsDomain R]
variable {δ : Nonzero R → ℕ}

theorem divides (hp : IsPair δ) (a b : Nonzero R) (h : a.val ∣ b.val) : δ a ≤ δ b := by
  obtain ⟨x,hx⟩ := h
  have hn : x ≠ 0 := by intro e; exact b.property (by rw [hx,e,mul_zero])
  have e : b = ⟨a.val*x,mul_ne_zero a.property hn⟩ := Subtype.ext hx
  rw [e]
  exact hp.1 a ⟨x,hn⟩

theorem associates (hp : IsPair δ) (a b : Nonzero R)
    (h : a.val ∣ b.val ∧ b.val ∣ a.val) : δ a = δ b :=
  le_antisymm (divides hp a b h.1) (divides hp b a h.2)

theorem proper (hp : IsPair δ) (a b : Nonzero R)
    (h : a.val ∣ b.val) (hn : ¬b.val ∣ a.val) : δ a < δ b := by
  obtain ⟨q,r,e,er⟩ := hp.2 b a.val
  have hd : a.val ∣ r := by
    have eq : r = a.val-q*b.val := by rw [e,add_sub_cancel_left]
    rw [eq]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right h q)
  rcases er with h0|⟨hr,lt⟩
  · exact False.elim (hn ⟨q,by rw [e,h0,add_zero,mul_comm]⟩)
  · exact (divides hp a ⟨r,hr⟩ hd).trans_lt lt

theorem units (hp : IsPair δ) (a : Nonzero R) :
    (∀ b : Nonzero R, δ a ≤ δ b) ↔ IsUnit a.val := by
  let one : Nonzero R := ⟨1,one_ne_zero⟩
  have u : IsUnit one.val := isUnit_one
  constructor
  · intro l
    by_contra hn
    have no : ¬a.val ∣ one.val := fun d => hn (isUnit_of_dvd_one d)
    exact (proper hp one a u.dvd no).not_ge (l one)
  · intro h b
    by_cases v : IsUnit b.val
    · exact (associates hp a b ⟨h.dvd,v.dvd⟩).le
    · exact (proper hp a b h.dvd (fun k => v (isUnit_of_dvd_unit k h))).le

def Run (δ : Nonzero R → ℕ) (f q : ℕ → R) : Prop :=
  ∀ k (h : f (k+1) ≠ 0), f k = q (k+1)*f (k+1)+f (k+2) ∧
    (f (k+2) = 0 ∨ ∃ h' : f (k+2) ≠ 0, δ ⟨_,h'⟩ < δ ⟨_,h⟩)

def Stop (f : ℕ → R) (s : ℕ) := (∀ k < s, f (k+1) ≠ 0) ∧ f (s+1) = 0
def Greatest (a b d : R) := d ∣ a ∧ d ∣ b ∧ ∀ x, x ∣ a → x ∣ b → x ∣ d

omit [IsDomain R] in
theorem termination {f q : ℕ → R} (h : Run δ f q) (hb : f 1 ≠ 0) :
    ∃ s, 0 < s ∧ Stop f s := by
  classical
  have ex : ∃ n, f (n+1)=0 := by
    by_contra! no
    let d (n : ℕ) := δ ⟨_,no n⟩
    have dec (n : ℕ) : d (n+1) < d n := by
      rcases (h n (no n)).2 with e|⟨_,lt⟩
      · exact False.elim (no (n+1) e)
      · exact lt
    have bound (n : ℕ) : n+d n ≤ d 0 := by
      induction n with
      | zero => simp
      | succ n ih => have := dec n; omega
    have := bound (d 0+1)
    omega
  have e := Nat.find_spec ex
  have hp : Nat.find ex ≠ 0 := fun k => hb (by rw [k] at e; exact e)
  exact ⟨_,Nat.pos_of_ne_zero hp,fun _ lt => Nat.find_min ex lt,e⟩

omit [IsDomain R] in
theorem last {f q : ℕ → R} (h : Run δ f q) {s : ℕ} (stop : Stop f s) :
    Greatest (f 0) (f 1) (f s) := by
  have down (i : ℕ) (hi : i ≤ s) : f s ∣ f i ∧ f s ∣ f (i+1) := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨dvd_refl _,by rw [stop.2];exact dvd_zero _⟩
    | of_succ i hi ih =>
      rw [(h i (stop.1 i hi)).1]
      exact ⟨dvd_add (dvd_mul_of_dvd_right ih.1 _) ih.2,ih.1⟩
  refine ⟨(down 0 s.zero_le).1,(down 0 s.zero_le).2,?_⟩
  intro x hx hy
  have up (i : ℕ) (hi : i ≤ s) : x ∣ f i ∧ x ∣ f (i+1) := by
    induction i with
    | zero => exact ⟨hx,hy⟩
    | succ i ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      have e : f (i+2) = f i - q (i+1)*f (i+1) := by
        rw [(h i (stop.1 i hi)).1,add_sub_cancel_left]
      exact ⟨v,e.symm ▸ dvd_sub u (dvd_mul_of_dvd_right v _)⟩
  exact (up s le_rfl).1

def sequence (r : R → R → R) (a b : R) : ℕ → R
  | 0 => a
  | 1 => b
  | n+2 => r (sequence r a b n) (sequence r a b (n+1))

theorem algorithm (hp : IsPair δ) (a b : R) (hb : b ≠ 0) :
    (∃ f q : ℕ → R, f 0=a ∧ f 1=b ∧ Run δ f q) ∧
    ∀ f q : ℕ → R, f 0=a → f 1=b → Run δ f q →
      ∃ s, 0<s ∧ Stop f s ∧ Greatest a b (f s) := by
  constructor
  · classical
    have choices (x y : R) : ∃ q r : R, ∀ h : y ≠ 0, x = q*y+r ∧
        (r=0 ∨ ∃ e : r≠0, δ ⟨r,e⟩ < δ ⟨y,h⟩) := by
      by_cases hy : y=0
      · exact ⟨0,0,fun h => False.elim (h hy)⟩
      obtain ⟨q,r,e,hr⟩ := hp.2 ⟨y,hy⟩ x
      exact ⟨q,r,fun _ => ⟨e,hr⟩⟩
    choose q r H using choices
    let f := sequence r a b
    refine ⟨f,fun k => q (f (k-1)) (f k),rfl,rfl,?_⟩
    exact fun k h => H (f k) (f (k+1)) h
  · rintro f q rfl rfl h
    obtain ⟨s,hs,t⟩ := termination h hb
    exact ⟨s,hs,t,last h t⟩

def row (q : ℕ → R) : ℕ → R × R
  | 0 => (1,0)
  | 1 => (0,1)
  | n+2 => ((row q n).1-q (n+1)*(row q (n+1)).1,
            (row q n).2-q (n+1)*(row q (n+1)).2)

omit [IsDomain R] in
theorem coefficients {f q : ℕ → R} (h : Run δ f q) {s : ℕ} (t : Stop f s) :
    (∀ k ≤ s+1, f k=(row q k).1*f 0+(row q k).2*f 1) ∧
    Greatest (f 0) (f 1) (f s) ∧ f s=(row q s).1*f 0+(row q s).2*f 1 := by
  have e (k) (hk : k ≤ s+1) : f k=(row q k).1*f 0+(row q k).2*f 1 := by
    induction k using Nat.twoStepInduction with
    | zero => simp [row]
    | one => simp [row]
    | more n h0 h1 =>
      have step := (h n (t.1 n (by omega))).1
      rw [row]
      simp only
      linear_combination h0 (by omega) - q (n+1)*h1 (by omega) - step
  exact ⟨e,last h t,e s (by omega)⟩

end Arche.Rings.EuclideanSteps
