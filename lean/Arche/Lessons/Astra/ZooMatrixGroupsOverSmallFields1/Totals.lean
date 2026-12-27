import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Lines
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Census

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Totals

open Lines Arche.Lessons.Astra.ZooSymmetricGroupS41

def multiplicity : Fin 11 → ℕ := ![1,2,0,1,0,0,0,2,0,0,0]

lemma contains (H : Subgroup L) (h : (-1 : L) ∈ H) : π.ker ≤ H := by
  intro g hg
  rcases (kernel g).mp hg with rfl|rfl
  · exact H.one_mem
  exact h

lemma one_lift (K : Subgroup S) :
    Nat.card {H : Subgroup L // (-1:L) ∈ H ∧ H.map π = K} = 1 := by
  have hm : (K.comap π).map π = K := Subgroup.map_comap_eq_self_of_surjective onto K
  have hin : (-1 : L) ∈ K.comap π := by
    change π (-1) ∈ K
    rw [MonoidHom.mem_ker.mp ((kernel _).mpr (Or.inr rfl))]
    exact K.one_mem
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨K.comap π,hin,hm⟩,?_⟩
  rintro ⟨H,h,e⟩
  apply Subtype.ext
  change H = K.comap π
  rw [← e,Subgroup.comap_map_eq_self (contains H h)]

lemma double_order (H : Subgroup L) (h : (-1 : L) ∈ H) :
    Nat.card H = 2 * Nat.card (H.map π) := by
  rw [← Quotient.image_card π H (contains H h),kcard]

lemma same_order (H : Subgroup L) (h : (-1 : L) ∉ H) :
    Nat.card H = Nat.card (H.map π) := by
  have inf : π.ker ⊓ H = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
    exact ((kernel g).mp hg.1).resolve_right (fun e => h (e ▸ hg.2))
  have eq := Subgroup.relIndex_mul_card π.ker H
  rw [Subgroup.relIndex_ker,inf,Subgroup.card_bot,mul_one] at eq
  exact eq.symm

-- First sum over image subgroups, then over their eleven conjugacy classes.
lemma count_if (P : Subgroup L → Prop) (f : Fin 11 → ℕ)
    (fib : ∀ i K, K ∈ Census.O (Census.rep i) →
      Nat.card {H : Subgroup L // P H ∧ H.map π = K} = f i) :
    Nat.card {H : Subgroup L // P H} = ∑ i, Census.sizes i * f i := by
  classical
  let := Fintype.ofFinite (Subgroup L)
  let := Fintype.ofFinite (Subgroup S)
  let F (K : Subgroup S) := Nat.card {H : Subgroup L // P H ∧ H.map π = K}
  calc
    _ = ∑ K, F K := by
      simp only [F,Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.filter_filter]
      rw [Finset.sum_card_fiberwise_eq_card_filter _ _ (fun H : Subgroup L => H.map π)]
      simp
    _ = ∑ K : Subgroup S, ∑ i : Fin 11, if K ∈ Census.O (Census.rep i) then f i else 0 := by
      apply Finset.sum_congr rfl
      intro K _
      obtain ⟨i,hi⟩ := Census.cover K
      rw [Finset.sum_eq_single i,ite_eq_left hi]
      · exact fib i K hi
      · exact fun j _ ne => ite_eq_right fun hj => ne (Census.disj hj hi)
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,← Fintype.card_subtype,
        ← Nat.card_eq_fintype_card]
      exact congrArg (· * f i) (Census.table i).2

lemma split (p : Subgroup L → Prop) :
    Nat.card {H : Subgroup L // p H} =
    Nat.card {H : Subgroup L // p H ∧ (-1:L) ∈ H} +
    Nat.card {H : Subgroup L // p H ∧ (-1:L) ∉ H} := by
  classical
  let := Fintype.ofFinite (Subgroup L)
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.filter_filter]
  exact ((Finset.univ.filter p).card_filter_add_card_filter_not (fun H => (-1:L) ∈ H)).symm

lemma filtered (P : Subgroup L → Prop) (d : ℕ → ℕ) (f : Fin 11 → ℕ)
    (fib : ∀ i K, K ∈ Census.O (Census.rep i) →
      Nat.card {H : Subgroup L // P H ∧ H.map π = K} = f i)
    (ord : ∀ H, P H → Nat.card H = d (Nat.card (H.map π))) (k : ℕ) :
    Nat.card {H : Subgroup L // Nat.card H = k ∧ P H} =
    ∑ i, Census.sizes i * (if d (Census.orders i) = k then f i else 0) := by
  apply count_if
  intro i K hi
  have eq (H : Subgroup L) (hp : P H) (he : H.map π = K) : Nat.card H = d (Census.orders i) := by
    rw [ord H hp,he,Census.orbit_card hi,(Census.table i).1]
  split_ifs with h
  · rw [← fib i K hi]
    apply Nat.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl (Subgroup L))
    intro H
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨(eq H a.1 a.2).trans h,a.1⟩,a.2⟩⟩
  apply Nat.card_eq_zero.mpr
  left
  exact ⟨fun ⟨H,⟨hk,hp⟩,he⟩ => h ((eq H hp he).symm.trans hk)⟩

noncomputable def number (k : ℕ) := Nat.card {H : Subgroup L // Nat.card H = k}

def Claim : Prop :=
  Nat.card (Subgroup L) = 55 ∧
  Nat.card {H : Subgroup L // (-1:L) ∈ H} = 30 ∧
  Nat.card {H : Subgroup L // (-1:L) ∉ H} = 25 ∧
  [1,2,3,4,6,8,12,16,24,48].map number = [1,13,4,9,12,7,4,3,1,1]

theorem totals (fib : ∀ (i : Fin 11) (K : Subgroup S), K ∈ Census.O (Census.rep i) →
    Nat.card {H : Subgroup L // (-1:L) ∉ H ∧ H.map π = K} =
    (![1,2,0,1,0,0,0,2,0,0,0] : Fin 11 → ℕ) i) : Claim := by
  have plus : Nat.card {H : Subgroup L // (-1:L) ∈ H} = 30 :=
    (count_if _ (fun _ => 1) (fun _ K _ => one_lift K)).trans (by decide)
  have minus : Nat.card {H : Subgroup L // (-1:L) ∉ H} = 25 :=
    (count_if _ multiplicity fib).trans (by decide)
  refine ⟨?_,plus,minus,?_⟩
  · have total := split (fun _ => True)
    simpa only [Nat.card_subtype_true,true_and,plus,minus] using total
  have h (k : ℕ) : number k =
      (∑ i, Census.sizes i * (if 2 * Census.orders i = k then 1 else 0)) +
      (∑ i, Census.sizes i * (if Census.orders i = k then multiplicity i else 0)) := by
    exact (split (fun H => Nat.card H = k)).trans (congrArg₂ Nat.add
      (filtered _ (2 * ·) (fun _ => 1) (fun _ K _ => one_lift K) double_order k)
      (filtered _ id multiplicity fib same_order k))
  simp only [List.map_cons,List.map_nil,h]
  decide

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Totals
