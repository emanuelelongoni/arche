import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Leapers

abbrev Board := ℤ × ℤ
def moves (a b : ℤ) : Set Board :=
  {(a,b), (a,-b), (-a,b), (-a,-b), (b,a), (b,-a), (-b,a), (-b,-a)}
def reach (a b : ℤ) := AddSubgroup.closure (moves a b)

lemma all_of_units (H : AddSubgroup Board) (east : (1,0) ∈ H) (north : (0,1) ∈ H) : H = ⊤ := by
  apply top_le_iff.mp
  rintro ⟨x,y⟩ _
  simpa [Prod.smul_mk,zsmul_eq_mul] using H.add_mem (H.zsmul_mem east x) (H.zsmul_mem north y)

theorem knight :
    ((2,1) : Board) + (1,-2) + (-2,1) = (1,0) ∧ reach 1 2 = ⊤ := by
  have move (v : Board) (h : v ∈ moves 1 2) : v ∈ reach 1 2 := AddSubgroup.subset_closure h
  refine ⟨by decide, all_of_units _ ?_ ?_⟩
  · exact add_mem (add_mem (move (2,1) (by simp [moves])) (move (1,-2) (by simp [moves])))
      (move (-2,1) (by simp [moves]))
  · exact add_mem (add_mem (move (1,2) (by simp [moves])) (move (-2,1) (by simp [moves])))
      (move (1,-2) (by simp [moves]))

def colour : AddSubgroup Board where
  carrier := {p | 2 ∣ p.1 + p.2}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h k
    change 2 ∣ x+y at h
    change 2 ∣ u+v at k
    change 2 ∣ x+u+(y+v)
    omega
  neg_mem' := by
    rintro ⟨x,y⟩ h
    change 2 ∣ x+y at h
    change 2 ∣ -x + -y
    omega

lemma stays {a b : ℤ} (e : 2 ∣ a+b) : reach a b ≤ colour := by
  apply (AddSubgroup.closure_le _).mpr
  rintro ⟨x,y⟩ h
  change 2 ∣ x+y
  simp only [moves,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at h
  omega

lemma same_colour {a b : ℤ} (e : 2 ∣ a+b) (diag : (1,1) ∈ reach a b)
    (east : (2,0) ∈ reach a b) : reach a b = colour := by
  refine le_antisymm (stays e) ?_
  rintro ⟨x,y⟩ h
  change 2 ∣ x+y at h
  obtain ⟨n,hn⟩ : (2:ℤ) ∣ x-y := by omega
  have q : y • ((1,1) : Board) + n • ((2,0) : Board) = (x,y) := by
    ext <;> simp; omega
  rw [← q]
  exact add_mem (zsmul_mem diag y) (zsmul_mem east n)

lemma camel_min (l : List Board) (hl : ∀ v ∈ l, v ∈ moves 1 3) (hs : l.sum = (1,1)) :
    3 ≤ l.length := by
  have first (v : Board) (hv : v ∈ l) : v.1 % 2 = 1 := by
    have := hl v hv
    rcases v with ⟨x,y⟩
    simp only [moves,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at this
    change x % 2 = 1
    omega
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
  · exact absurd hs (by decide)
  · simp at hs
    subst a
    have := hl (1,1) (by simp)
    norm_num [moves] at this
  · have ha := first a (by simp)
    have hb := first b (by simp)
    have := congrArg Prod.fst hs
    simp at this
    omega
  · simp

theorem camel :
    ((3,1) : Board) + (-1,-3) + (-1,3) = (1,1) ∧ ((1,3) : Board) + (1,-3) = (2,0) ∧
    reach 1 3 = colour ∧ (1,0) ∉ reach 1 3 ∧
    IsLeast {k : ℕ | ∃ l : List Board, (∀ v ∈ l, v ∈ moves 1 3) ∧ l.sum = (1,1) ∧ l.length = k} 3 := by
  have move (v : Board) (h : v ∈ moves 1 3) : v ∈ reach 1 3 := AddSubgroup.subset_closure h
  have diag : (1,1) ∈ reach 1 3 := by
    exact add_mem (add_mem (move (3,1) (by simp [moves])) (move (-1,-3) (by simp [moves])))
        (move (-1,3) (by simp [moves]))
  have east : (2,0) ∈ reach 1 3 := by exact add_mem (move (1,3) (by simp [moves])) (move (1,-3) (by simp [moves]))
  have eq := same_colour (by decide : (2:ℤ) ∣ 1+3) diag east
  refine ⟨by decide,by decide,eq,?_,⟨⟨[(3,1),(-1,-3),(-1,3)],?_,by decide,rfl⟩,?_⟩⟩
  · rw [eq]
    exact (by decide : ¬ (2:ℤ) ∣ 1+0)
  · simp [moves]
  · rintro _ ⟨l,hl,hs,rfl⟩
    exact camel_min l hl hs

lemma doubles (a b : ℤ) (cop : Int.gcd a b = 1) :
    (2,0) ∈ reach a b ∧ (0,2) ∈ reach a b := by
  have move (v : Board) (h : v ∈ moves a b) : v ∈ reach a b := AddSubgroup.subset_closure h
  have ab := move (a,b) (by simp [moves])
  have ba := move (b,a) (by simp [moves])
  have bez := Int.gcd_eq_gcd_ab a b
  rw [cop,Int.natCast_one] at bez
  let u := Int.gcdA a b
  let v := Int.gcdB a b
  change 1 = a*u+b*v at bez
  constructor
  · have e : u • ((a,b) + (a,-b) : Board) + v • ((b,a) + (b,-a) : Board) = (2,0) := by
      ext <;> simp; linarith
    rw [← e]
    exact add_mem (zsmul_mem (add_mem ab (move (a,-b) (by simp [moves]))) u)
      (zsmul_mem (add_mem ba (move (b,-a) (by simp [moves]))) v)
  · have e : u • ((b,a) + (-b,a) : Board) + v • ((a,b) + (-a,b) : Board) = (0,2) := by
      ext <;> simp; linarith
    rw [← e]
    exact add_mem (zsmul_mem (add_mem ba (move (-b,a) (by simp [moves]))) u)
      (zsmul_mem (add_mem ab (move (-a,b) (by simp [moves]))) v)

theorem leapers (a b : ℤ) (_ha : 0 < a) (_hb : 0 < b) (cop : Int.gcd a b = 1) :
    (Odd (a+b) → reach a b = ⊤) ∧
    (Even (a+b) → ∀ x y, (x,y) ∈ reach a b ↔ Even (x+y)) := by
  obtain ⟨e,n⟩ := doubles a b cop
  have shift {x y u v : ℤ} (h : (u,v) ∈ reach a b) (hx : 2 ∣ x-u) (hy : 2 ∣ y-v) :
      (x,y) ∈ reach a b := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    have eq : (u,v) + i • ((2,0) : Board) + j • ((0,2) : Board) = (x,y) := by
      ext <;> simp <;> omega
    rw [← eq]
    exact add_mem (add_mem h (zsmul_mem e i)) (zsmul_mem n j)
  have ab : (a,b) ∈ reach a b := AddSubgroup.subset_closure (by simp [moves])
  have ba : (b,a) ∈ reach a b := AddSubgroup.subset_closure (by simp [moves])
  constructor
  · rintro ⟨k,hk⟩
    by_cases h : 2 ∣ a
    · exact all_of_units _ (shift ba (by omega) (by omega)) (shift ab (by omega) (by omega))
    · exact all_of_units _ (shift ab (by omega) (by omega)) (shift ba (by omega) (by omega))
  · intro h x y
    have h' := even_iff_two_dvd.mp h
    have notboth : ¬ (2 ∣ a ∧ 2 ∣ b) := by
      rintro ⟨p,q⟩
      have := Int.dvd_gcd p q
      rw [cop] at this
      contradiction
    rw [same_colour h' (shift ab (by omega) (by omega)) e]
    exact even_iff_two_dvd.symm

end Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Leapers
