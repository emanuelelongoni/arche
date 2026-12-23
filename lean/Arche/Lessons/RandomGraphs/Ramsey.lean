import Mathlib
import Arche.Lessons.RandomGraphs.Pairs
import Arche.Lessons.Ramsey.Graphs

/-! Lower bounds for Ramsey numbers by alteration: one vertex of each unwanted set is deleted. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Arche.Lessons.RandomGraphs.Ramsey
open Arche.Lessons.RandomGraphs.Pairs
open Arche.Lessons.RandomGraphs.Shared

/-- Each graph with `N` vertices contains `s` vertices that are all joined or `t` vertices no two
of which are joined. -/
def Forces (s t N : ℕ) : Prop := ∀ G : SimpleGraph (Fin N),
  (∃ S, G.IsNClique s S) ∨ ∃ T, G.IsNIndepSet t T

/-- The least such `N`. -/
def R (s t : ℕ) : ℕ := sInf {N | Forces s t N}

/-- By Ramsey's theorem the least number is attained. -/
lemma forces {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) : Forces s t (R s t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  refine Nat.sInf_mem (s := {N | Forces (s + 1) (t + 1) N}) ⟨(s + t).choose s, fun G => ?_⟩
  rcases Arche.Lessons.Ramsey.Graphs.graphs (fun i j => decide (G.Adj i j))
    (fun i j => by simp [G.adj_comm]) s t univ (by simp) with ⟨T, _, c, h⟩ | ⟨T, _, c, h⟩
  · exact .inl ⟨T, ⟨fun u hu v hv n => by simpa using h hu hv n, c⟩⟩
  · exact .inr ⟨T, ⟨fun u hu v hv n => by simpa using h hu hv n, c⟩⟩

/-- A set of vertices without unwanted sets is smaller than the Ramsey number. -/
lemma card_lt {s t n : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (h1 : ∀ S ⊆ W, ¬ G.IsNClique s S) (h2 : ∀ T ⊆ W, ¬ G.IsNIndepSet t T) : #W < R s t := by
  by_contra! h
  obtain ⟨g⟩ : Nonempty (Fin (R s t) ↪ W) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let f : Fin (R s t) ↪ Fin n := g.trans (Function.Embedding.subtype _)
  have sub : ∀ S : Finset (Fin (R s t)), S.map f ⊆ W := fun S x hx => by
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact (g y).2
  rcases forces hs ht (G.comap f) with ⟨S, hS⟩ | ⟨T, hT⟩
  · refine h1 _ (sub S) ⟨?_, by rw [card_map, hS.2]⟩
    intro u hu v hv n
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    exact hS.1 hx hy fun e => n (congrArg f e)
  · refine h2 _ (sub T) ⟨?_, by rw [card_map, hT.2]⟩
    intro u hu v hv n
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    exact hT.1 hx hy fun e => n (congrArg f e)

/-- Step 1, part (a). -/
lemma alteration {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (n : ℝ) - n.choose s * p ^ s.choose 2 - n.choose t * (1 - p) ^ t.choose 2 < R s t := by
  -- the unwanted sets and their expected number
  let K (G : SimpleGraph (Fin n)) := (univ.powersetCard s).filter fun S : Finset (Fin n) => G.IsClique S
  let I (G : SimpleGraph (Fin n)) := (univ.powersetCard t).filter fun S : Finset (Fin n) => G.IsIndepSet S
  have E : mean p (fun G => (#(K G) : ℝ) + #(I G)) =
      n.choose s * p ^ s.choose 2 + n.choose t * (1 - p) ^ t.choose 2 := by
    have a : mean p (fun G => (#(K G) : ℝ)) = n.choose s * p ^ s.choose 2 := by
      have e := mean_card p ((univ : Finset (Fin n)).powersetCard s)
        fun S G => G.IsClique (S : Set (Fin n))
      refine e.trans ?_
      rw [sum_congr rfl fun S hS => by rw [prob_isClique, (mem_powersetCard.mp hS).2]]
      simp
    have b : mean p (fun G => (#(I G) : ℝ)) = n.choose t * (1 - p) ^ t.choose 2 := by
      have e := mean_card p ((univ : Finset (Fin n)).powersetCard t)
        fun S G => G.IsIndepSet (S : Set (Fin n))
      refine e.trans ?_
      rw [sum_congr rfl fun S hS => by rw [prob_isIndepSet, (mem_powersetCard.mp hS).2]]
      simp
    rw [mean_add, a, b]
  -- a graph with few of them
  obtain ⟨G, hG⟩ := exists_le_mean h0 h1 fun G => (#(K G) : ℝ) + #(I G)
  rw [E] at hG
  -- delete one vertex of each
  have ne : ∀ S ∈ K G ∪ I G, ∃ x, x ∈ S := by
    intro S hS
    change S.Nonempty
    rw [← card_pos]
    rcases mem_union.mp hS with h | h <;>
      rw [(mem_powersetCard.mp (mem_filter.mp h).1).2] <;> assumption
  choose v hv using ne
  let D := (K G ∪ I G).attach.image fun S => v S.1 S.2
  have small : (#D : ℝ) ≤ #(K G) + #(I G) := by
    have : #D ≤ #(K G) + #(I G) :=
      card_image_le.trans ((card_attach (s := K G ∪ I G)).trans_le (card_union_le _ _))
    exact_mod_cast this
  have hit : ∀ S ∈ K G ∪ I G, ¬ S ⊆ Dᶜ := by
    intro S hS sub
    have a : v S hS ∉ D := by simpa using sub (hv S hS)
    exact a (mem_image_of_mem (fun S : ↥(K G ∪ I G) => v S.1 S.2) (mem_attach _ ⟨S, hS⟩))
  have rest := card_lt hs ht G Dᶜ
    (fun S sub h => hit S (mem_union_left _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, h.2⟩, h.1⟩)) sub)
    (fun S sub h => hit S (mem_union_right _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, h.2⟩, h.1⟩)) sub)
  have size : (n : ℝ) = #D + #Dᶜ := by
    have := card_add_card_compl D
    rw [Fintype.card_fin] at this
    exact_mod_cast this.symm
  have : (#Dᶜ : ℝ) < R s t := by exact_mod_cast rest
  linarith

/-- Step 2, the case of a suitable `n`: with `p = n ^ (-2/3)` there are few triangles and few
independent sets. -/
lemma triangles {n t : ℕ} (hn : 3 ≤ n) (h : 4 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ≤ t - 1) :
    (n : ℝ) / 2 - 1 < R 3 t := by
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0:ℝ) < n := by linarith
  have l0 : 0 < Real.log n := Real.log_pos (by linarith)
  have q0 : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos n0 _
  have t1 : (1:ℝ) < t := by have : 0 < 4 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n := by positivity
                            linarith
  obtain ⟨p, hp⟩ : ∃ p, p = (n : ℝ) ^ (-(2 / 3) : ℝ) := ⟨_, rfl⟩
  have p0 : 0 < p := hp ▸ Real.rpow_pos_of_pos n0 _
  have p1 : p ≤ 1 := hp ▸ Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have pq : p * (n : ℝ) ^ (2 / 3 : ℝ) = 1 := by
    rw [hp, ← Real.rpow_add n0]; norm_num
  have a := alteration (s := 3) (t := t) (by norm_num) (by exact_mod_cast t1.le) n p0.le p1
  have first : (n.choose 3 : ℝ) * p ^ Nat.choose 3 2 ≤ n / 6 := by
    have c := Nat.choose_le_pow_div (α := ℝ) 3 n
    have e : p ^ Nat.choose 3 2 = ((n : ℝ) ^ 2)⁻¹ := by
      rw [show Nat.choose 3 2 = 3 by decide, hp, ← Real.rpow_natCast, ← Real.rpow_mul n0.le,
        ← Real.rpow_natCast, ← Real.rpow_neg n0.le]
      norm_num
    rw [e]
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq ?_)
    rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]]
    field_simp
  have second : (n.choose t : ℝ) * (1 - p) ^ t.choose 2 ≤ 1 := by
    have c : (n.choose t : ℝ) ≤ Real.exp (t * Real.log n) := by
      rw [Real.exp_natCast_mul, Real.exp_log n0]
      exact_mod_cast Nat.choose_le_pow n t
    have d : (1 - p) ^ t.choose 2 ≤ Real.exp (-(p * (t * (t - 1) / 2))) := by
      rw [← Nat.cast_choose_two, show -(p * ((t.choose 2 : ℕ) : ℝ)) = (t.choose 2 : ℕ) * -p by ring,
        Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) _
    have big : 4 * Real.log n ≤ p * (t - 1) := by
      have := mul_le_mul_of_nonneg_left h p0.le
      calc 4 * Real.log n = p * (n : ℝ) ^ (2 / 3 : ℝ) * (4 * Real.log n) := by rw [pq, one_mul]
        _ ≤ _ := by linarith
    refine (mul_le_mul c d (pow_nonneg (by linarith) _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_le_mul_of_nonneg_left big (by linarith : (0:ℝ) ≤ t), mul_pos (by linarith : (0:ℝ) < t) l0]
  linarith

/-- Step 2, part (b): the largest suitable `n` is large enough. -/
lemma lower (t : ℕ) (ht : 2 ≤ t) :
    1 / 512 * ((t : ℝ) / Real.log t) ^ (3 / 2 : ℝ) ≤ R 3 t := by
  have t2 : (2:ℝ) ≤ t := by exact_mod_cast ht
  have lt : 0 < Real.log t := Real.log_pos (by linarith)
  have cube : ∀ x : ℝ, 0 ≤ x → (x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = x := fun x hx => by
    rw [← Real.rpow_mul hx]; norm_num
  have eight : ∀ x : ℝ, 0 ≤ x → (4 * x) ^ (3 / 2 : ℝ) = 8 * x ^ (3 / 2 : ℝ) := fun x hx => by
    rw [Real.mul_rpow (by norm_num) hx, show (4:ℝ) = 2 ^ (2:ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  let f (m : ℕ) : ℝ := 4 * (m : ℝ) ^ (2 / 3 : ℝ) * Real.log m
  have log1 : ∀ m : ℕ, 3 ≤ m → 1 ≤ Real.log m := fun m hm => by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (3:ℝ) ≤ m := by exact_mod_cast hm
    linarith [Real.exp_one_lt_d9]
  by_cases small : f 3 ≤ t - 1
  · -- `m` is the least number above 3 that is not suitable, so `m - 1` is suitable
    have ex : ∃ m, 3 ≤ m ∧ (t : ℝ) - 1 < f m := by
      refine ⟨max 3 (t ^ 2), le_max_left _ _, ?_⟩
      have a := log1 _ (le_max_left 3 (t ^ 2))
      have b : (t : ℝ) ≤ ((max 3 (t ^ 2) : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
        calc (t : ℝ) ≤ (t : ℝ) ^ (4 / 3 : ℝ) := Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
          _ = ((t ^ 2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_max_right _ _)
            (by norm_num)
      show (t : ℝ) - 1 < 4 * _ * _
      nlinarith
    obtain ⟨h3, hm⟩ := Nat.find_spec ex
    set m := Nat.find ex with em
    have m4 : 4 ≤ m := by
      by_contra! h
      have : m = 3 := by omega
      rw [this] at hm; linarith
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have good : f n ≤ t - 1 := by
      have := Nat.find_min ex (m := n) (by omega)
      by_contra! h
      exact this ⟨by omega, h⟩
    have key := triangles (by omega) good
    have n3 : (3:ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    -- `n ≤ t ^ (3/2)`, so `log m ≤ 2 log t`
    have up : (n : ℝ) ≤ (t : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← cube n (by linarith)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have a := log1 n (by omega)
      have b : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
      have : 4 * (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n ≤ t - 1 := good
      nlinarith
    have t4 : (4:ℝ) ≤ t := by
      have a := log1 3 le_rfl
      have b : (1:ℝ) ≤ ((3:ℕ):ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      have : 4 * ((3:ℕ) : ℝ) ^ (2 / 3 : ℝ) * Real.log (3:ℕ) ≤ t - 1 := small
      linarith [one_le_mul_of_one_le_of_one_le b a]
    have mt : (m : ℝ) ≤ (t : ℝ) ^ 2 := by
      have a : ((t : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (t : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num
      have b : (m : ℝ) = n + 1 := by rw [hn]; push_cast; ring
      have c : (n : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := a ▸ pow_le_pow_left₀ (by linarith) up 2
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [b]
      nlinarith [pow_pos (by linarith : (0:ℝ) < t) 3]
    have logm : Real.log m ≤ 2 * Real.log t := by
      have := Real.log_le_log (by rw [hn]; positivity) mt
      rwa [Real.log_pow] at this
    -- `m` is too large, so it is at least a multiple of `(t / log t) ^ (3/2)`
    have q0 : 0 ≤ (m : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have low : (t : ℝ) / Real.log t ≤ 4 * (4 * (m : ℝ) ^ (2 / 3 : ℝ)) := by
      rw [div_le_iff₀ lt]
      have a : (t : ℝ) - 1 < 4 * (m : ℝ) ^ (2 / 3 : ℝ) * Real.log m := hm
      nlinarith [mul_le_mul_of_nonneg_left logm q0]
    have := Real.rpow_le_rpow (by positivity) low (by norm_num : (0:ℝ) ≤ 3 / 2)
    rw [eight _ (by positivity), eight _ q0, cube m (by positivity), hn] at this
    push_cast at this
    linarith
  · -- the finitely many small `t`
    have pos : (1:ℝ) ≤ R 3 t := by
      have := card_lt (s := 3) (t := t) (by norm_num) (by omega) (⊥ : SimpleGraph (Fin 0)) ∅
        (fun S _ h => by have := h.2; simp [Subsingleton.elim S ∅] at this)
        (fun S _ h => by have := h.2; simp [Subsingleton.elim S ∅] at this; omega)
      exact_mod_cast this
    have b : (t : ℝ) < 25 := by
      have a : ((3:ℕ):ℝ) ^ (2 / 3 : ℝ) ≤ 3 := by
        have := Real.rpow_le_rpow_of_exponent_le (x := ((3:ℕ):ℝ)) (by norm_num)
          (by norm_num : (2 / 3 : ℝ) ≤ 1)
        simpa using this
      have c : Real.log (3:ℕ) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (3:ℕ) by norm_num)
        norm_num at this ⊢; linarith
      have d : (t : ℝ) - 1 < 4 * ((3:ℕ) : ℝ) ^ (2 / 3 : ℝ) * Real.log (3:ℕ) := not_le.mp small
      have e := log1 3 le_rfl
      nlinarith [mul_le_mul a c (by linarith) (by norm_num)]
    have c : (t : ℝ) / Real.log t ≤ 4 * (4 * 4) := by
      rw [div_le_iff₀ lt]
      have := Real.log_le_log (by norm_num) t2
      linarith [Real.log_two_gt_d9]
    have := Real.rpow_le_rpow (by positivity) c (by norm_num : (0:ℝ) ≤ 3 / 2)
    have four : (4:ℝ) ^ (3 / 2 : ℝ) = 8 := by simpa using eight 1 zero_le_one
    rw [eight _ (by norm_num), eight _ (by norm_num), four] at this
    linarith

/-- prob.graphs.ramsey.proof, parts (a) and (b), with the constant 1/512. -/
theorem ramsey :
    (∀ s t n : ℕ, 1 ≤ s → 1 ≤ t → 1 ≤ n → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (n : ℝ) - n.choose s * p ^ s.choose 2 - n.choose t * (1 - p) ^ t.choose 2 < R s t) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 2 ≤ t → C * ((t : ℝ) / Real.log t) ^ (3 / 2 : ℝ) ≤ R 3 t :=
  ⟨fun _ _ n hs ht _ _ h0 h1 => alteration hs ht n h0 h1, 1 / 512, by norm_num, lower⟩

end Arche.Lessons.RandomGraphs.Ramsey
