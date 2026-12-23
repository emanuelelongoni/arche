import Mathlib

namespace Arche.Lessons.SumsOfSquares.Triples

variable {u v w x y z m n : ℕ}

lemma root (hu : 0 < u) (hw : 0 < w) (c : u.Coprime v) (e : u*v = w^2) :
    u = (u.gcd w)^2 := by
  have g : (u.gcd w)^2 = (u^2).gcd (w^2) := by
    apply Nat.eq_of_factorization_eq
    · exact pow_ne_zero _ (Nat.gcd_pos_of_pos_left w hu).ne'
    · exact (Nat.gcd_pos_of_pos_left _ (by positivity)).ne'
    intro p
    rw [Nat.factorization_pow, Nat.factorization_gcd hu.ne' hw.ne',
      Nat.factorization_gcd (by positivity) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.inf_apply, Finsupp.smul_apply, smul_eq_mul]
    omega
  rw [g, ← e, sq, Nat.gcd_mul_left, c.gcd_eq_one, mul_one]

/-- nt.squares.coprime-factors.proof, computing both roots by symmetry. -/
theorem factors (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (c : u.Coprime v)
    (e : u*v = w^2) : u = (u.gcd w)^2 ∧ v = (v.gcd w)^2 :=
  ⟨root hu hw c e, root hv hw c.symm (by rwa [mul_comm])⟩

structure Triple (x y z : ℕ) : Prop where
  xp : 0 < x
  yp : 0 < y
  zp : 0 < z
  eq : x^2+y^2 = z^2
  prim : ∀ p : ℕ, p.Prime → p ∣ x → p ∣ y → p ∣ z → False

def Good (m n : ℕ) := n < m ∧ 0 < n ∧ m.Coprime n ∧ ¬(Odd m ∧ Odd n)

def Gives (x y z m n : ℕ) :=
  Good m n ∧ x = m^2-n^2 ∧ y = 2*m*n ∧ z = m^2+n^2

def UniquePair (x y z : ℕ) := ∃! a : ℕ × ℕ, Gives x y z a.1 a.2

lemma swap (t : Triple x y z) : Triple y x z :=
  ⟨t.yp,t.xp,t.zp,by rw [add_comm,t.eq],fun p hp b a => t.prim p hp a b⟩

lemma forbid {p : ℕ} (c : x.Coprime y) (hp : p.Prime) (a : p ∣ x) (b : p ∣ y) :
    False := Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,a,b⟩ c

lemma pairs (t : Triple x y z) : x.Coprime y ∧ x.Coprime z ∧ y.Coprime z := by
  refine ⟨Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_⟩
  · intro p hp a b
    exact t.prim p hp a b (hp.dvd_of_dvd_pow (t.eq ▸ (dvd_add
      (dvd_pow a (by decide : 2 ≠ 0)) (dvd_pow b (by decide : 2 ≠ 0))) : p ∣ z^2))
  · intro p hp a b
    apply t.prim p hp a _ b
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [Nat.dvd_add_iff_right (dvd_pow a (by decide : 2 ≠ 0)), t.eq]
    exact dvd_pow b (by decide)
  · intro p hp a b
    apply t.prim p hp _ a b
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [Nat.dvd_add_iff_left (dvd_pow a (by decide : 2 ≠ 0)), t.eq]
    exact dvd_pow b (by decide)

lemma residue (a : ℕ) : a^2 % 4 = a % 2 := by
  rw [sq, Nat.mul_mod]
  have h := Nat.mod_lt a (by decide : 0 < 4)
  have k : a % 2 = (a % 4) % 2 := by omega
  rw [k]
  interval_cases a % 4 <;> decide

lemma parity (t : Triple x y z) : Odd z ∧ (Even x ↔ ¬Even y) := by
  have h := t.eq
  have ne : ¬(2 ∣ x ∧ 2 ∣ y) := fun a => forbid (pairs t).1 Nat.prime_two a.1 a.2
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero] at ne
  rw [Nat.odd_iff,Nat.even_iff,Nat.even_iff]
  have := residue x
  have := residue y
  have := residue z
  omega

lemma halfCoprime (h : x+y = z) (k : x = y+w) (c : z.Coprime w) : x.Coprime y := by
  apply Nat.coprime_of_dvd
  intro p hp a b
  apply forbid c hp
  · rw [← h]; exact dvd_add a b
  · rw [Nat.dvd_add_iff_right b, ← k]; exact a

lemma produce (g : Good m n) : Triple (m^2-n^2) (2*m*n) (m^2+n^2) ∧ Even (2*m*n) := by
  obtain ⟨lt,pos,c,o⟩ := g
  have mp : 0 < m := by omega
  have l : n^2 < m^2 := by nlinarith
  have d := Nat.sub_add_cancel l.le
  have ne : ¬(2 ∣ m ∧ 2 ∣ n) := fun a => forbid c Nat.prime_two a.1 a.2
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero] at ne
  simp only [Nat.odd_iff] at o
  have odd : ¬2 ∣ m^2+n^2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have := residue m
    have := residue n
    omega
  refine ⟨⟨by omega,by positivity,by positivity,?_,?_⟩, by exact ⟨m*n,by ring⟩⟩
  · nlinarith [congrArg (fun a : ℕ => a^2) d, congrArg (fun a => a*n^2) d]
  intro p hp a _ b
  have no : ¬p ∣ 2 := fun h => odd ((Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one ▸ b)
  have f : p ∣ 2*m^2 := by
    rw [show 2*m^2 = (m^2+n^2)+(m^2-n^2) by omega]
    exact dvd_add b a
  have j : p ∣ 2*n^2 := by
    rw [Nat.dvd_add_iff_right a, show m^2-n^2+2*n^2 = m^2+n^2 by omega]
    exact b
  exact forbid c hp (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp f).resolve_left no))
    (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp j).resolve_left no))

lemma recover (h : Gives x y z m n) (k : Gives x y z u v) : m = u ∧ n = v := by
  have a : n^2 < m^2 := by nlinarith [h.1.1]
  have b : v^2 < u^2 := by nlinarith [k.1.1]
  obtain ⟨_,r,_,s⟩ := h
  obtain ⟨_,p,_,q⟩ := k
  exact ⟨(Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega),
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega)⟩

/-- nt.squares.triples.proof, parts (a), (b), (c). -/
theorem triples :
    (∀ x y z, Triple x y z → (x.Coprime y ∧ x.Coprime z ∧ y.Coprime z) ∧
      Odd z ∧ (Even x ↔ ¬Even y)) ∧
    (∀ m n, Good m n → Triple (m^2-n^2) (2*m*n) (m^2+n^2) ∧ Even (2*m*n)) ∧
    (∀ x y z m n u v, Gives x y z m n → Gives x y z u v → m = u ∧ n = v) :=
  ⟨fun _ _ _ t => ⟨pairs t, parity t⟩, fun _ _ => produce, fun _ _ _ _ _ _ _ => recover⟩

lemma unique (h : Gives x y z m n) : UniquePair x y z := by
  exact ⟨(m,n),h,fun a k => Prod.ext (recover k h).1 (recover k h).2⟩

lemma notBoth (h : Odd (m^2+n^2)) : ¬(Odd m ∧ Odd n) := by
  rintro ⟨a,b⟩
  exact (Nat.not_even_iff_odd.mpr h) (a.pow.add_odd b.pow)

/-- nt.squares.pythagorean.proof-factorise-the-even-side. -/
theorem factorise (t : Triple x y z) (e : Even y) : UniquePair x y z := by
  have oz := (parity t).1
  have ox := Nat.not_even_iff_odd.mp (fun h => (parity t).2.mp h e)
  have eq := t.eq
  have xp := t.xp
  have yp := t.yp
  have l : x < z := by nlinarith
  let a := (z+x)/2
  let b := (z-x)/2
  rw [Nat.odd_iff] at ox oz
  have sum : a+b = z := by unfold a b; omega
  have diff : a = b+x := by unfold a b; omega
  have bp : 0 < b := by unfold b; omega
  have ap : 0 < a := by omega
  have c := halfCoprime sum diff (pairs t).2.1.symm
  obtain ⟨w,hw⟩ := e
  have wp : 0 < w := by omega
  have prod : a*b = w^2 := by
    rw [← sum, hw] at eq
    rw [diff] at eq ⊢
    nlinarith
  obtain ⟨ha,hb⟩ := factors ap bp wp c prod
  generalize a.gcd w = m at ha
  generalize b.gcd w = n at hb
  rw [ha,hb] at sum diff prod c
  have we : w = m*n := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by rw [← prod,mul_pow])
  have mn : n < m := by nlinarith
  have np : 0 < n := by nlinarith
  have co : m.Coprime n := Nat.coprime_of_dvd fun p hp r s =>
    forbid c hp (dvd_pow r (by decide)) (dvd_pow s (by decide))
  exact unique (m := m) (n := n) ⟨⟨mn,np,co,notBoth (sum.symm ▸ (parity t).1)⟩,
    by omega, by rw [hw,we]; ring, sum.symm⟩

end Arche.Lessons.SumsOfSquares.Triples
