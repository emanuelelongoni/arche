import Mathlib

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Normal

variable {G : Type*} [Group G]

private lemma reduce {x : G} {n : ℕ} (hn : 0 < n) (hx : x^n = 1) (k : ℕ) :
    ∃ i : Fin n, x^k = x^i.val := by
  refine ⟨⟨k % n, Nat.mod_lt _ hn⟩, ?_⟩
  change x^k = x^(k%n)
  conv => rhs; rw [← pow_mod_orderOf, Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one hx),
    pow_mod_orderOf]

private lemma posWords {s : Set G} (P : G → Prop) (one : P 1)
    (step : ∀ x y, y ∈ s → P x → P (x*y))
    (finite : ∀ y ∈ s, ∃ k : ℕ, y^(k+1) = 1) :
    ∀ x ∈ Subgroup.closure s, P x := by
  intro x hx
  induction hx using Subgroup.closure_induction_right with
  | one => exact one
  | mul_right x _ y hy h => exact step x y hy h
  | mul_inv_cancel x _ y hy h =>
    obtain ⟨k, hk⟩ := finite y hy
    rw [← eq_inv_of_mul_eq_one_left (show y^k*y = 1 by rwa [← pow_succ])]
    clear hk
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ, ← mul_assoc]; exact step _ y hy ih

private lemma move {m t : G} {a : ℕ} (p : SemiconjBy m t (t^a)) (j k : ℕ) :
    m^j * t^k = t^(a^j*k) * m^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, (p.pow_right _).eq, ← pow_mul,
      pow_succ' a, mul_assoc a, mul_assoc]

theorem cover (t m w : G) (ht : t^7=1) (hm : m^3=1) (hmt : m*t*m⁻¹=t^2)
    (hw : w^2=1) (hwm : (w*m)^2=1) (htw : (t*w)^3=1)
    (gen : Subgroup.closure {t,m,w} = ⊤) :
    ∀ x : G, ∃ (i : Fin 7) (j : Fin 3) (k : Option (Fin 7)),
      x = t^i.val * m^j.val * (match k with | none => 1 | some l => w * t^l.val) := by
  have mt : SemiconjBy m t (t^2) := mul_inv_eq_iff_eq_mul.mp hmt
  have wi : w⁻¹ = w := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have wm : SemiconjBy w m m⁻¹ := by
    rw [sq] at hwm
    have H := eq_inv_of_mul_eq_one_left hwm
    rw [mul_inv_rev, wi] at H
    exact H
  let B := Subgroup.closure ({t,m} : Set G)
  have bt : t ∈ B := Subgroup.subset_closure (by simp)
  have bm : m ∈ B := Subgroup.subset_closure (by simp)
  have bf : ∀ x ∈ B, ∃ i j : ℕ, x = t^i*m^j := by
    apply posWords
    · exact ⟨0, 0, by simp⟩
    · rintro _ y hy ⟨i,j,rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl|rfl
      · exact ⟨i + 2^j*1, j, by rw [pow_add, mul_assoc, mul_assoc, ← move mt, pow_one]⟩
      · exact ⟨i, j+1, by rw [pow_succ, mul_assoc]⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro _ (rfl|rfl)
      · exact ⟨6, ht⟩
      · exact ⟨2, hm⟩
  let S := fun x : G => x ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, x = a*w*b
  have left {a x} (ha : a ∈ B) (hx : S x) : S (a*x) := by
    rcases hx with h|⟨u,hu,v,hv,rfl⟩
    · exact .inl (B.mul_mem ha h)
    · exact .inr ⟨a*u, B.mul_mem ha hu, v, hv, by simp [mul_assoc]⟩
  have right {x b} (hx : S x) (hb : b ∈ B) : S (x*b) := by
    rcases hx with h|⟨u,hu,v,hv,rfl⟩
    · exact .inl (B.mul_mem h hb)
    · exact .inr ⟨u,hu,v*b,B.mul_mem hv hb, by simp [mul_assoc]⟩
  have ww : w*w = 1 := by rwa [← sq]
  have base : w*t*w = t⁻¹*w*t⁻¹ := by
    have h : t*(w*t*w)*(t*w) = 1 := by convert htw using 1; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have q := eq_inv_of_mul_eq_one_left h
    rw [mul_inv_rev, wi] at q
    rw [mul_assoc t⁻¹, eq_inv_mul_iff_mul_eq, q]
  have double (k : ℕ) (hk : S (w*t^k*w)) : S (w*t^(2*k)*w) := by
    have h := right (left (B.inv_mem bm) hk) bm
    have eq : w*t^(2*k)*w = m⁻¹*(w*t^k*w)*m := by
      rw [pow_mul, ← hmt, conj_pow, ← mul_assoc, ← mul_assoc, wm.eq]
      simp only [mul_assoc, wm.eq]
    rwa [eq]
  have allk (k : ℕ) : S (w*t^k*w) := by
    have one : S (w*t^1*w) := by
      rw [pow_one, base]
      exact .inr ⟨_, B.inv_mem bt, _, B.inv_mem bt, rfl⟩
    have two := double 1 one
    have four := double 2 two
    have neg (i j : ℕ) (ij : i+j = 7) (h : S (w*t^i*w)) : S (w*t^j*w) := by
      have e : w*t^j*w = (w*t^i*w)⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, wi,
          show t^j = (t^i)⁻¹ from eq_inv_of_mul_eq_one_right (by rw [← pow_add, ij, ht]),
          mul_assoc]
      rw [e]
      rcases h with h|⟨u,hu,v,hv,e'⟩
      · exact .inl (B.inv_mem h)
      · exact .inr ⟨_, B.inv_mem hv, _, B.inv_mem hu,
          by rw [e', mul_inv_rev, mul_inv_rev, wi, mul_assoc]⟩
    obtain ⟨i, e⟩ := reduce (by decide) ht k
    rw [e]
    fin_cases i
    · exact .inl (by change w*t^0*w ∈ B; simp [ww])
    · exact one
    · exact two
    · exact neg 4 3 rfl four
    · exact four
    · exact neg 2 5 rfl two
    · exact neg 1 6 rfl one
  have allS : ∀ x ∈ Subgroup.closure ({t,m,w} : Set G), S x := by
    refine posWords S (.inl B.one_mem) ?_ ?_
    · intro x y hy hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl|rfl|hy
      · exact right hx bt
      · exact right hx bm
      subst y
      rcases hx with h|⟨u,hu,v,hv,rfl⟩
      · exact .inr ⟨_, h, _, B.one_mem, by simp⟩
      obtain ⟨k,j,rfl⟩ := bf v hv
      have mw : m^j*w = w*(m⁻¹)^j := by
        have e := (wm.pow_right j).eq
        calc
          _ = w*(w*m^j)*w := by rw [← mul_assoc, ww, one_mul]
          _ = _ := by rw [e, mul_assoc, mul_assoc, ww, mul_one]
      rw [mul_assoc _ _ w, mul_assoc (t^k), mw,
        show u*w*(t^k*(w*(m⁻¹)^j)) = u*(w*t^k*w)*(m⁻¹)^j by group]
      exact right (left hu (allk k)) (B.pow_mem (B.inv_mem bm) _)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro _ (rfl|rfl|rfl)
      · exact ⟨6, ht⟩
      · exact ⟨2, hm⟩
      · exact ⟨1, hw⟩
  have normal (x : G) (hx : x ∈ B) : ∃ i : Fin 7, ∃ j : Fin 3, x = t^i.val*m^j.val := by
    obtain ⟨i,j,rfl⟩ := bf x hx
    obtain ⟨i',hi⟩ := reduce (by decide) ht i
    obtain ⟨j',hj⟩ := reduce (by decide) hm j
    exact ⟨i',j',by rw [hi,hj]⟩
  intro x
  rcases allS x (by rw [gen]; trivial) with hx|⟨u,hu,v,hv,rfl⟩
  · obtain ⟨i,j,e⟩ := normal x hx
    exact ⟨i,j,none,by simpa using e⟩
  obtain ⟨k,j,rfl⟩ := bf v hv
  have mt' : SemiconjBy m⁻¹ t (t^4) := by
    have e := (mt.pow_right 4).eq
    rw [← pow_mul, show 2*4 = 7+1 by decide, pow_succ t 7, ht, one_mul] at e
    change m⁻¹*t = t^4*m⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
  have shift : t^k*m^j = m^j*t^(4^j*k) := by
    have e := move mt' j k
    rw [inv_pow] at e
    rw [eq_mul_inv_iff_mul_eq] at e
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at e
    exact e
  obtain ⟨i',j',e⟩ := normal _ (B.mul_mem hu (B.pow_mem (B.inv_mem bm) j))
  obtain ⟨k',e'⟩ := reduce (by decide) ht (4^j*k)
  refine ⟨i',j',some k',?_⟩
  change u*w*(t^k*m^j) = t^i'.val*m^j'.val*(w*t^k'.val)
  rw [shift, ← mul_assoc, mul_assoc u w, (wm.pow_right j).eq, ← e, e']
  group

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Normal
