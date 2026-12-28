import Mathlib
namespace Arche.Lessons.Astra.ClaimsFourierSeries1.CanonPeriod
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- For each beat, the chosen stroke determines the start by subtraction. -/
def Tiles {G : Type} [AddGroup G] {ι : Type} (a : ι → G) (B : Set G) :=
  ∀ x : G, ∃! i : ι, x - a i ∈ B

variable {A : Finset ℤ} {B : Set ℤ}

lemma forced (H : Tiles (fun i : A => i.val) B) (x d : ℤ) (i : A)
    (known : ∀ j : A, j ≠ i → (x - j.val ∈ B ↔ x+d-j.val ∈ B)) :
    x - i.val ∈ B ↔ x+d-i.val ∈ B := by
  obtain ⟨u,hu,un⟩ := H x
  obtain ⟨v,hv,vn⟩ := H (x+d)
  have eq : u = v := by
    by_cases he : u = i
    · by_contra h
      exact h ((un v ((known v (by grind)).mpr hv)).symm)
    · exact vn u ((known u he).mp hu)
  subst v
  constructor
  · intro h
    rw [un i h]
    exact hv
  · intro h
    rw [vn i h]
    exact hu

lemma extend (H : Tiles (fun i : A => i.val) B) (z : 0 ∈ A) (L : ℤ)
    (e : L ∈ A) (b : ∀ a ∈ A, 0 ≤ a ∧ a ≤ L) (x d : ℤ)
    (agree : ∀ y : ℤ, x ≤ y → y ≤ x + L → (y ∈ B ↔ y+d ∈ B)) :
    Function.Periodic (fun y => y ∈ B) d := by
  have all (n : ℕ) (y : ℤ) (lo : x-n ≤ y) (hi : y ≤ x+L+n) : y ∈ B ↔ y+d ∈ B := by
    induction n generalizing y with
    | zero => exact agree y (by omega) (by omega)
    | succ n ih =>
      by_cases a : x - n ≤ y
      · by_cases c : y ≤ x+L+n
        · exact ih y a c
        have r := forced H y d ⟨0,z⟩ (by
          intro j hj
          have hj0 : j.val ≠ 0 := fun h => hj (Subtype.ext h)
          have := b j j.property
          rw [show y+d-j.val = y-j.val+d by ring]
          exact ih _ (by omega) (by omega))
        simpa using r
      · have r := forced H (y+L) d ⟨L,e⟩ (by
          intro j hj
          have hj0 : j.val ≠ L := fun h => hj (Subtype.ext h)
          have := b j j.property
          rw [show y+L+d-j.val = y+L-j.val+d by ring]
          exact ih _ (by omega) (by omega))
        simpa [show y+L+d-L = y+d by ring] using r
  intro y
  exact propext (all ((x-y).natAbs) y (by omega) (by have := b 0 z; omega)).symm

theorem certificate (A : Finset ℤ) (B : Set ℤ) (z : 0 ∈ A) (nonneg : ∀ a ∈ A, 0 ≤ a)
    (H : Tiles (fun i : A => i.val) B) :
    ∃ N : ℕ, 0 < N ∧ (∀ a ∈ A, a < (N:ℤ)) ∧
      Function.Periodic (fun y => y ∈ B) (N:ℤ) ∧
      Function.Injective (fun i : A => (i.val : ZMod N)) ∧
      Tiles (fun i : A => (i.val : ZMod N)) ((fun b : ℤ => (b : ZMod N)) '' B) := by
  classical
  let L := A.max' ⟨0,z⟩
  have e : L ∈ A := Finset.max'_mem _ _
  have b (a) (h : a ∈ A) : 0 ≤ a ∧ a ≤ L := ⟨nonneg a h, Finset.le_max' _ _ h⟩
  have hL := nonneg L e
  let state (x : ℤ) := fun i : Fin (L.toNat+1) => decide (x + i.val ∈ B)
  obtain ⟨x,y,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite state
  have per := extend H z L e b x (y-x) (by
    intro u lo hi
    have r := congrFun eq (⟨(u-x).toNat,by omega⟩ : Fin (L.toNat+1))
    simp only [state,decide_eq_decide] at r
    rwa [show x + ((u-x).toNat:ℤ) = u by omega,
      show y + ((u-x).toNat:ℤ) = u+(y-x) by omega] at r)
  let N := (L.toNat+1)*(y-x).natAbs
  have hN : L < (N:ℤ) := by
    have h := Nat.mul_le_mul_left (L.toNat+1) (show 1 ≤ (y-x).natAbs by omega)
    unfold N
    omega
  have P : Function.Periodic (fun y => y ∈ B) (N:ℤ) := by
    have u : Function.Periodic (fun y => y ∈ B) ((y-x).natAbs:ℤ) := by
      rcases le_total x y with h|h
      · rwa [show ((y-x).natAbs:ℤ) = y-x by omega]
      · rw [show ((y-x).natAbs:ℤ) = -(y-x) by omega]
        exact per.neg
    rw [show (N:ℤ) = (L.toNat+1) • ((y-x).natAbs:ℤ) by simp [N]]
    exact u.nsmul _
  refine ⟨N,by omega,fun a h => (b a h).2.trans_lt hN,P,?_,?_⟩
  · intro i j hij
    have hi := b _ i.property
    have hj := b _ j.property
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hij
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with a|a|a
    · have := Int.le_of_dvd (by omega) h; omega
    · exact a
    · have := Int.le_of_dvd (by omega) (dvd_neg.mpr h); omega
  · intro r
    obtain ⟨v,rfl⟩ := ZMod.intCast_surjective r
    have lift (i : A) : (v : ZMod N) - (i.val : ZMod N) ∈
        (fun b : ℤ => (b : ZMod N)) '' B ↔ v-i.val ∈ B := by
      rw [← Int.cast_sub]
      constructor
      · rintro ⟨a,ha,eq⟩
        obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
        have h := P.zsmul t a
        rw [show a + t • (N:ℤ) = v-i.val by rw [zsmul_eq_mul, Int.cast_id, mul_comm t]; omega] at h
        exact h.symm ▸ ha
      · exact fun h => ⟨_,h,rfl⟩
    simp_rw [lift]
    exact H v

end
end Arche.Lessons.Astra.ClaimsFourierSeries1.CanonPeriod
