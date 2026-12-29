import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes1.Tubes
set_option maxHeartbeats 2000000
abbrev V := Fin 7 → ℤ
abbrev C := Fin 14 → ℤ
-- Integral chains in the ordered bases below. H₀ and H₁ are given
-- by existence and uniqueness of an integral multiple modulo boundaries.
def homology (d : C → V) (b : V → C) (r q : C) : Prop :=
  (∀ t, d (b t) = 0) ∧
  (∀ x : V, ∃! k : ℤ, ∃ z, d z = x - k • ![1,0,0,0,0,0,0]) ∧
  (∀ t, b t = 0 → t = 0) ∧
  d r = 0 ∧ d q = 0 ∧ (∃ t, b t = r - q) ∧
  ∀ z, d z = 0 → ∃! k : ℤ, ∃ t, b t = z - k • r

namespace A
def triangles : Finset (ℕ × ℕ × ℕ) := {(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (0, 2, 3), (1, 3, 4), (2, 4, 5)}
def edges : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)}
-- In the displayed orders, (u,v) contributes v-u, and each
-- (u,v,w) contributes uv + vw + wu, reversing descending edges.
def d (z : C) : V := ![- z 0 - z 1 - z 2, z 0 - z 3 - z 4 - z 5, z 1 + z 3 - z 6 - z 7 - z 8, z 2 + z 4 + z 6 - z 9 - z 10 - z 11, z 5 + z 7 + z 9 - z 12 - z 13, z 8 + z 10 + z 12, z 11 + z 13]
def b (t : V) : C := ![t 0, t 4, - t 0 - t 4, t 1, t 0 + t 5, - t 1 - t 5, t 2 + t 4, t 1 + t 6, - t 2 - t 6, t 3 + t 5, t 2, - t 3, t 6, t 3]
-- Directed circuits 0120 and 36453
def r : C := ![1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def q : C := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1]

theorem result : homology d b r q := by
  refine ⟨?_,?_,?_,by decide,by decide,⟨![1, 1, 1, 1, -1, -1, -1],by decide⟩,?_⟩
  · intro t
    funext i
    fin_cases i <;> simp [d,b] <;> ring
  · intro x
    refine ⟨x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6,⟨![x 1 + x 4, x 2 + x 5, x 3 + x 6, 0, 0, x 4, 0, 0, x 5, 0, 0, x 6, 0, 0],?_⟩,?_⟩
    · funext i
      fin_cases i <;> simp [d]; ring
    rintro k ⟨z,h⟩
    have h0 : - z 0 - z 1 - z 2 = x 0 - k * 1 := congrFun h 0
    have h1 : z 0 - z 3 - z 4 - z 5 = x 1 - k * 0 := congrFun h 1
    have h2 : z 1 + z 3 - z 6 - z 7 - z 8 = x 2 - k * 0 := congrFun h 2
    have h3 : z 2 + z 4 + z 6 - z 9 - z 10 - z 11 = x 3 - k * 0 := congrFun h 3
    have h4 : z 5 + z 7 + z 9 - z 12 - z 13 = x 4 - k * 0 := congrFun h 4
    have h5 : z 8 + z 10 + z 12 = x 5 - k * 0 := congrFun h 5
    have h6 : z 11 + z 13 = x 6 - k * 0 := congrFun h 6
    omega
  · intro t h
    have h0 : t 0 = 0 := congrFun h 0
    have h1 : t 4 = 0 := congrFun h 1
    have h2 : - t 0 - t 4 = 0 := congrFun h 2
    have h3 : t 1 = 0 := congrFun h 3
    have h4 : t 0 + t 5 = 0 := congrFun h 4
    have h5 : - t 1 - t 5 = 0 := congrFun h 5
    have h6 : t 2 + t 4 = 0 := congrFun h 6
    have h7 : t 1 + t 6 = 0 := congrFun h 7
    have h8 : - t 2 - t 6 = 0 := congrFun h 8
    have h9 : t 3 + t 5 = 0 := congrFun h 9
    have h10 : t 2 = 0 := congrFun h 10
    have h11 : - t 3 = 0 := congrFun h 11
    have h12 : t 6 = 0 := congrFun h 12
    have h13 : t 3 = 0 := congrFun h 13
    funext i
    fin_cases i <;> simp <;> omega
  · intro z h
    have h0 : - z 0 - z 1 - z 2 = 0 := congrFun h 0
    have h1 : z 0 - z 3 - z 4 - z 5 = 0 := congrFun h 1
    have h2 : z 1 + z 3 - z 6 - z 7 - z 8 = 0 := congrFun h 2
    have h3 : z 2 + z 4 + z 6 - z 9 - z 10 - z 11 = 0 := congrFun h 3
    have h4 : z 5 + z 7 + z 9 - z 12 - z 13 = 0 := congrFun h 4
    have h5 : z 8 + z 10 + z 12 = 0 := congrFun h 5
    have h6 : z 11 + z 13 = 0 := congrFun h 6
    refine ⟨- z 1 + z 6 - z 10,⟨![z 0 + z 1 - z 6 + z 10, z 1 + z 3 - z 6 + z 10, z 10, z 0 + z 1 - z 4 - z 6 + z 9 + z 10, z 6 - z 10, - z 0 - z 1 + z 4 + z 6 - z 10, - z 1 - z 3 + z 6 + z 7 - z 10],?_⟩,?_⟩
    · funext i
      fin_cases i <;> simp [b,r] <;> omega
    rintro k ⟨t,g⟩
    have u1 : t 4 = z 1 - k * (-1) := congrFun g 1
    have u6 : t 2 + t 4 = z 6 - k * (0) := congrFun g 6
    have u10 : t 2 = z 10 - k * (0) := congrFun g 10
    omega
end A

namespace B
def triangles : Finset (ℕ × ℕ × ℕ) := {(4, 5, 0), (5, 6, 1), (6, 0, 2), (3, 5, 6), (4, 6, 0), (5, 0, 1), (6, 1, 2)}
def edges : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (1, 2), (1, 5), (1, 6), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)}
-- In the displayed orders, (u,v) contributes v-u, and each
-- (u,v,w) contributes uv + vw + wu, reversing descending edges.
def d (z : C) : V := ![- z 0 - z 1 - z 2 - z 3 - z 4, z 0 - z 5 - z 6 - z 7, z 1 + z 5 - z 8, - z 9 - z 10, z 2 - z 11 - z 12, z 3 + z 6 + z 9 + z 11 - z 13, z 4 + z 7 + z 8 + z 10 + z 12 + z 13]
def b (t : V) : C := ![t 5, t 2, t 0 + t 4, - t 0 - t 5, - t 2 - t 4, t 6, t 1 + t 5, - t 1 - t 6, t 2 + t 6, t 3, - t 3, t 0, t 4, t 1 + t 3]
-- Directed circuits 0120 and 36453
def r : C := ![1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
def q : C := ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0]

theorem result : homology d b r q := by
  refine ⟨?_,?_,?_,by decide,by decide,⟨![-1, -1, -1, 1, 1, 1, 1],by decide⟩,?_⟩
  · intro t
    funext i
    fin_cases i <;> simp [d,b] <;> ring
  · intro x
    refine ⟨x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6,⟨![x 1, x 2, x 4, x 3 + x 5, x 6, 0, 0, 0, 0, - x 3, 0, 0, 0, 0],?_⟩,?_⟩
    · funext i
      fin_cases i <;> simp [d]; ring
    rintro k ⟨z,h⟩
    have h0 : - z 0 - z 1 - z 2 - z 3 - z 4 = x 0 - k * 1 := congrFun h 0
    have h1 : z 0 - z 5 - z 6 - z 7 = x 1 - k * 0 := congrFun h 1
    have h2 : z 1 + z 5 - z 8 = x 2 - k * 0 := congrFun h 2
    have h3 : - z 9 - z 10 = x 3 - k * 0 := congrFun h 3
    have h4 : z 2 - z 11 - z 12 = x 4 - k * 0 := congrFun h 4
    have h5 : z 3 + z 6 + z 9 + z 11 - z 13 = x 5 - k * 0 := congrFun h 5
    have h6 : z 4 + z 7 + z 8 + z 10 + z 12 + z 13 = x 6 - k * 0 := congrFun h 6
    omega
  · intro t h
    have h0 : t 5 = 0 := congrFun h 0
    have h1 : t 2 = 0 := congrFun h 1
    have h2 : t 0 + t 4 = 0 := congrFun h 2
    have h3 : - t 0 - t 5 = 0 := congrFun h 3
    have h4 : - t 2 - t 4 = 0 := congrFun h 4
    have h5 : t 6 = 0 := congrFun h 5
    have h6 : t 1 + t 5 = 0 := congrFun h 6
    have h7 : - t 1 - t 6 = 0 := congrFun h 7
    have h8 : t 2 + t 6 = 0 := congrFun h 8
    have h9 : t 3 = 0 := congrFun h 9
    have h10 : - t 3 = 0 := congrFun h 10
    have h11 : t 0 = 0 := congrFun h 11
    have h12 : t 4 = 0 := congrFun h 12
    have h13 : t 1 + t 3 = 0 := congrFun h 13
    funext i
    fin_cases i <;> simp <;> omega
  · intro z h
    have h0 : - z 0 - z 1 - z 2 - z 3 - z 4 = 0 := congrFun h 0
    have h1 : z 0 - z 5 - z 6 - z 7 = 0 := congrFun h 1
    have h2 : z 1 + z 5 - z 8 = 0 := congrFun h 2
    have h3 : - z 9 - z 10 = 0 := congrFun h 3
    have h4 : z 2 - z 11 - z 12 = 0 := congrFun h 4
    have h5 : z 3 + z 6 + z 9 + z 11 - z 13 = 0 := congrFun h 5
    have h6 : z 4 + z 7 + z 8 + z 10 + z 12 + z 13 = 0 := congrFun h 6
    refine ⟨z 0 + z 3 + z 11,⟨![z 11, z 3 + z 6 + z 11, z 0 + z 1 + z 3 + z 11, z 9, z 2 - z 11, - z 3 - z 11, - z 0 - z 3 + z 5 - z 11],?_⟩,?_⟩
    · funext i
      fin_cases i <;> simp [b,r] <;> omega
    rintro k ⟨t,g⟩
    have u0 : t 5 = z 0 - k * (1) := congrFun g 0
    have u3 : - t 0 - t 5 = z 3 - k * (0) := congrFun g 3
    have u11 : t 0 = z 11 - k * (0) := congrFun g 11
    omega
end B

def edge (i j : ℕ) := (min i j, max i j)
def sides (T : Finset (ℕ × ℕ × ℕ)) := T.biUnion fun ⟨i,j,k⟩ =>
  ({edge i j,edge j k,edge k i} : Finset (ℕ × ℕ))

theorem certificate :
    sides A.triangles = A.edges ∧ sides B.triangles = B.edges ∧
    A.triangles ∩ B.triangles = ∅ ∧
    A.edges ∩ B.edges = {(0,1),(1,2),(0,2),(3,6),(4,6),(4,5),(3,5)} ∧
    homology A.d A.b A.r A.q ∧ homology B.d B.b B.r B.q :=
  ⟨by decide, by decide, by decide, by decide, A.result, B.result⟩
end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes1.Tubes
