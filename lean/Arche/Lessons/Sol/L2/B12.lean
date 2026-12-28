import Mathlib
import TauCeti.Order.Dilworth
import Arche.Lessons.Sol.L2.B2
import Arche.Lessons.GroupProofs.Order.ChainsOfSubgroups

/-!
Solutions of exercises 10 to 17 on chains and antichains.
-/

namespace Arche.Lessons.Sol.L2.B12

open ArithmeticFunction Arche.Lessons.GroupProofs.Order.ChainsOfSubgroups

universe u

/-! ## Exercise 10 -/

theorem fg_of_acc (G : Type u) [Group G] [WellFoundedGT (Subgroup G)] (H : Subgroup G) : H.FG := by
  have wf : WellFounded (fun a b : Subgroup G => a > b) := wellFounded_gt
  obtain ⟨K, ⟨hKfg, hKH⟩, hmax⟩ :=
    wf.has_min {K : Subgroup G | K.FG ∧ K ≤ H} ⟨⊥, Subgroup.fg_iff _ |>.mpr ⟨∅, by simp, by simp⟩, bot_le⟩
  by_cases h : H ≤ K
  · rwa [le_antisymm h hKH]
  obtain ⟨x, hxH, hxK⟩ := not_le_iff_exists_mem_notMem.mp h
  obtain ⟨s, hs, hsf⟩ := (Subgroup.fg_iff K).mp hKfg
  have fg' : (Subgroup.closure (insert x s)).FG :=
    (Subgroup.fg_iff _).mpr ⟨_, rfl, hsf.insert x⟩
  have le' : K ≤ Subgroup.closure (insert x s) :=
    hs ▸ Subgroup.closure_mono (Set.subset_insert _ _)
  have leH : Subgroup.closure (insert x s) ≤ H := by
    rw [Subgroup.closure_le]
    rintro y (rfl | hy)
    · exact hxH
    · exact hKH (hs ▸ Subgroup.subset_closure hy)
  refine absurd (lt_of_le_of_ne le' fun e => hxK ?_) (hmax _ ⟨fg', leH⟩)
  rw [e]
  exact Subgroup.subset_closure (Set.mem_insert _ _)

theorem acc_of_fg (G : Type u) [Group G] (h : ∀ H : Subgroup G, H.FG) :
    WellFoundedGT (Subgroup G) := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro a
  obtain ⟨s, hs, sf⟩ := (Subgroup.fg_iff _).mp (h (⨆ i, a i))
  have mem : ∀ x ∈ sf.toFinset, ∃ i, x ∈ a i := by
    intro x hx
    have : x ∈ ⨆ i, a i := hs ▸ Subgroup.subset_closure (sf.mem_toFinset.mp hx)
    exact (Subgroup.mem_iSup_of_directed a.monotone.directed_le).mp this
  choose! f hf using mem
  refine ⟨sf.toFinset.sup f, fun m hm => le_antisymm (a.monotone hm) ?_⟩
  refine (le_iSup a m).trans ?_
  rw [← hs, Subgroup.closure_le]
  intro x hx
  have hx' := sf.mem_toFinset.mpr hx
  exact a.monotone (Finset.le_sup (f := f) hx') (hf x hx')

theorem rat_not_fg : ¬ AddGroup.FG ℚ := by
  intro h
  obtain ⟨t, ht, tf⟩ := AddGroup.fg_iff.mp h
  obtain ⟨s, rfl⟩ := tf.exists_finset_coe
  set b : ℕ := ∏ q ∈ s, q.den with hb
  have b0 : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => q.den_nz
  have bq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b0
  have le : AddSubgroup.closure (s : Set ℚ) ≤ AddSubgroup.zmultiples (1 / (b : ℚ)) := by
    rw [AddSubgroup.closure_le]
    intro q hq
    obtain ⟨c, hc⟩ : q.den ∣ b := Finset.dvd_prod_of_mem _ hq
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨q.num * c, ?_⟩
    have cq : (c : ℚ) ≠ 0 := by
      intro e
      apply b0
      rw [hc, Nat.cast_eq_zero.mp e, mul_zero]
    conv_rhs => rw [← Rat.num_div_den q]
    have dq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    rw [hc, zsmul_eq_mul]
    push_cast
    field_simp
  have : (1 / (2 * (b : ℚ))) ∈ AddSubgroup.zmultiples (1 / (b : ℚ)) :=
    le (ht ▸ AddSubgroup.mem_top _)
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp this
  rw [zsmul_eq_mul] at hz
  field_simp at hz
  have : z * 2 = 1 := by exact_mod_cast hz
  omega

theorem factorial_chain :
    StrictMono fun n : ℕ => AddSubgroup.zmultiples (1 / ((n + 1).factorial : ℚ)) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have f0 : ∀ m : ℕ, (m.factorial : ℚ) ≠ 0 := fun m => Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have e : ((n + 1 + 1).factorial : ℚ) = (n + 2 : ℕ) * ((n + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ (n + 1)]; push_cast; ring
  refine lt_of_le_not_ge ?_ fun h => ?_
  · rw [AddSubgroup.zmultiples_le]
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(n + 2 : ℕ), ?_⟩
    have := f0 (n + 1)
    have n2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [zsmul_eq_mul, Int.cast_natCast, e]
    field_simp
  · rw [AddSubgroup.zmultiples_le] at h
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    have := f0 (n + 1)
    have n2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [zsmul_eq_mul, e] at hz
    field_simp at hz
    have h1 : z * ((n + 2 : ℕ) : ℤ) = 1 := by exact_mod_cast hz
    have h2 := Int.eq_one_of_mul_eq_one_left (by positivity) h1
    omega

/-- x.grp.order.chains-and-antichains.10.solution -/
theorem ex10 :
    (∀ (G : Type u) [Group G] [WellFoundedGT (Subgroup G)] (H : Subgroup G), H.FG) ∧
    (∀ (G : Type u) [Group G], WellFoundedGT (Subgroup G) ↔ ∀ H : Subgroup G, H.FG) ∧
    ¬ AddGroup.FG ℚ ∧
    (StrictMono fun n : ℕ => AddSubgroup.zmultiples (1 / ((n + 1).factorial : ℚ))) ∧
    ∃ H : AddSubgroup ℚ, ¬ H.FG := by
  refine ⟨fun G _ _ H => fg_of_acc G H,
    fun G _ => ⟨fun _ H => fg_of_acc G H, acc_of_fg G⟩, rat_not_fg, factorial_chain, ⊤, fun h => ?_⟩
  exact rat_not_fg (AddGroup.fg_def.mpr h)

/-! ## Exercise 15 -/

theorem finOrder_of_dcc (G : Type u) [Group G] [WellFoundedLT (Subgroup G)] (g : G) :
    IsOfFinOrder g := by
  by_contra hg
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr hg
  have wf : WellFounded (fun a b : Subgroup G => a < b) := wellFounded_lt
  obtain ⟨K, ⟨k, rfl⟩, hmin⟩ :=
    wf.has_min (Set.range fun k : ℕ => Subgroup.zpowers (g ^ ((2 : ℤ) ^ k))) ⟨_, 0, rfl⟩
  refine hmin _ ⟨k + 1, rfl⟩ (lt_of_le_not_ge ?_ fun h => ?_)
  · rw [Subgroup.zpowers_le, pow_succ, zpow_mul]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  · rw [Subgroup.zpowers_le] at h
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← zpow_mul] at hm
    have e := inj hm
    have p0 : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    have : (2 : ℤ) * m = 1 := mul_left_cancel₀ p0 (by rw [pow_succ] at e; linear_combination e)
    omega

theorem card_le_prod_orders (G : Type u) [CommGroup G] (r : ℕ) (g : Fin r → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (fin : ∀ i, IsOfFinOrder (g i)) :
    Finite G ∧ Nat.card G ≤ ∏ i, orderOf (g i) := by
  let f : (∀ i, Fin (orderOf (g i))) → G := fun a => ∏ i, g i ^ (a i).val
  have surj : Function.Surjective f := by
    intro x
    have : ∃ a : Fin r → ℤ, x = ∏ i, g i ^ a i := by
      have hx : x ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top x
      obtain ⟨a, ha⟩ := Subgroup.exists_of_mem_closure_range g x hx
      exact ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := this
    have pos : ∀ i, 0 < (orderOf (g i) : ℤ) := fun i => by exact_mod_cast (fin i).orderOf_pos
    refine ⟨fun i => ⟨(a i % orderOf (g i)).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_lt_of_pos (a i) (pos i)
      have h2 := Int.emod_nonneg (a i) (pos i).ne'
      exact (Int.toNat_lt h2).mpr h1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have := Int.emod_nonneg (a i) (pos i).ne'
      change g i ^ (a i % orderOf (g i)).toNat = g i ^ a i
      rw [← zpow_natCast, Int.toNat_of_nonneg this, zpow_mod_orderOf]
  refine ⟨Finite.of_surjective f surj, ?_⟩
  refine (Nat.card_le_card_of_surjective f surj).trans (le_of_eq ?_)
  rw [Nat.card_pi]
  simp

/-- A group whose proper non-trivial subgroups all have order `p` has height at most two. -/
theorem all_prime_order (G : Type u) [Group G] (p : ℕ) (hp : p.Prime)
    (h : ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p) :
    WellFoundedLT (Subgroup G) ∧ WellFoundedGT (Subgroup G) ∧
      ∀ s : LTSeries (Subgroup G), s.length ≤ 2 := by
  classical
  let rk : Subgroup G → ℕ := fun H => if H = ⊥ then 0 else if H = ⊤ then 2 else 1
  have mono : StrictMono rk := by
    intro H K hlt
    have K0 : K ≠ ⊥ := hlt.ne_bot
    have H1 : H ≠ ⊤ := hlt.ne_top
    by_cases H0 : H = ⊥
    · simp only [rk, if_pos H0, if_neg K0]; split <;> omega
    by_cases K1 : K = ⊤
    · simp only [rk, if_neg H0, if_neg H1, if_neg K0, if_pos K1]; omega
    exfalso
    have cH := h H H0 H1
    have cK := h K K0 K1
    have : Finite K := Nat.finite_of_card_ne_zero (cK ▸ hp.ne_zero)
    exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (by rw [cH, cK]))
  refine ⟨mono.wellFoundedLT, ?_, fun s => ?_⟩
  · have : StrictAnti fun H => 2 - rk H := fun H K hlt => by
      have := mono hlt
      have : rk K ≤ 2 := by simp only [rk]; split_ifs <;> omega
      change 2 - rk K < 2 - rk H
      omega
    exact this.wellFoundedGT
  · have key : ∀ i (hi : i < s.length + 1), i ≤ rk (s ⟨i, hi⟩) := by
      intro i
      induction i with
      | zero => intro _; omega
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := mono (s.strictMono (show (⟨i, by omega⟩ : Fin (s.length + 1)) < ⟨i + 1, hi⟩ from
          Nat.lt_succ_self i))
        omega
    have := key s.length (by omega)
    have : rk (s ⟨s.length, by omega⟩) ≤ 2 := by simp only [rk]; split_ifs <;> omega
    omega

def ser3 {α : Type*} [Preorder α] (a b c : α) (h1 : a < b) (h2 : b < c) : LTSeries α :=
  ((RelSeries.singleton {(x, y) : α × α | x < y} c).cons b h2).cons a
    (show a < b from h1)

/-- x.grp.order.chains-and-antichains.15.solution -/
theorem ex15 :
    (∀ (G : Type u) [Group G] [WellFoundedLT (Subgroup G)] (g : G), IsOfFinOrder g) ∧
    (∀ (G : Type u) [CommGroup G] [WellFoundedLT (Subgroup G)] [WellFoundedGT (Subgroup G)],
      Finite G) ∧
    (∀ (G : Type u) [CommGroup G] (r : ℕ) (g : Fin r → G),
      Subgroup.closure (Set.range g) = ⊤ → (∀ i, IsOfFinOrder (g i)) →
      Nat.card G ≤ ∏ i, orderOf (g i)) ∧
    (∀ (G : Type u) [Group G] [WellFoundedLT (Subgroup G)] [WellFoundedGT (Subgroup G)],
      Group.FG G ∧ ∀ g : G, IsOfFinOrder g) ∧
    (∀ (G : Type u) [Group G] (p : ℕ), p.Prime →
      (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p) →
      WellFoundedLT (Subgroup G) ∧ WellFoundedGT (Subgroup G) ∧
        ∀ s : LTSeries (Subgroup G), s.length ≤ 2) ∧
    (∀ (G : Type u) [Group G] [Infinite G] (p : ℕ), p.Prime →
      (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p) →
      IsGreatest {m | ∃ s : LTSeries (Subgroup G), s.length = m} 2) := by
  have height : ∀ (G : Type u) [Group G] [Infinite G] (p : ℕ), p.Prime →
      (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p) →
      IsGreatest {m | ∃ s : LTSeries (Subgroup G), s.length = m} 2 := by
    intro G _ _ p hp h
    obtain ⟨dcc, -, le⟩ := all_prime_order G p hp h
    obtain ⟨g, g1⟩ := exists_ne (1 : G)
    have fin : Finite (Subgroup.zpowers g) := (finOrder_of_dcc G g).finite_zpowers
    have bot : (⊥ : Subgroup G) < Subgroup.zpowers g :=
      bot_lt_iff_ne_bot.mpr fun e => g1 (Subgroup.zpowers_eq_bot.mp e)
    have top : Subgroup.zpowers g < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun e => ?_
      rw [e] at fin
      have : Finite G := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
      exact not_finite G
    exact ⟨⟨ser3 _ _ _ bot top, rfl⟩, fun m ⟨s, hs⟩ => hs ▸ le s⟩
  have fg : ∀ (G : Type u) [Group G] [WellFoundedGT (Subgroup G)], Group.FG G :=
    fun G _ _ => Group.fg_def.mpr (fg_of_acc G ⊤)
  refine ⟨fun G _ _ g => finOrder_of_dcc G g, ?_,
    fun G _ r g h h' => (card_le_prod_orders G r g h h').2,
    fun G _ _ _ => ⟨fg G, finOrder_of_dcc G⟩, fun G _ p hp h => all_prime_order G p hp h,
    height⟩
  intro G _ _ _
  obtain ⟨t, hs, tf⟩ := Group.fg_iff.mp (fg G)
  obtain ⟨s, rfl⟩ := tf.exists_finset_coe
  let g : Fin s.card → G := fun i => (s.equivFin.symm i).1
  have hr : Set.range g = (s : Set G) := by
    ext x
    refine ⟨?_, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp [g]⟩⟩
    rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).2
  exact (card_le_prod_orders G _ g (hr ▸ hs) fun i => finOrder_of_dcc G _).1

/-! ## Exercise 16 -/

/-- x.grp.order.chains-and-antichains.16.solution -/
theorem ex16 (H : AddSubgroup ℤ) (d : ℤ) (hd : IsLeast {x : ℤ | x ∈ H ∧ 0 < x} d) :
    (∀ n ∈ H, ∀ q r : ℤ, n = q * d + r → 0 ≤ r → r < d → r ∈ H ∧ r = 0) ∧
    H = AddSubgroup.zmultiples d := by
  have step : ∀ n ∈ H, ∀ q r : ℤ, n = q * d + r → 0 ≤ r → r < d → r ∈ H ∧ r = 0 := by
    intro n hn q r e h0 h1
    have hr : r ∈ H := by
      have hq : q * d ∈ H := by simpa using H.zsmul_mem hd.1.1 q
      have : r = n - q * d := by omega
      exact this ▸ H.sub_mem hn hq
    refine ⟨hr, ?_⟩
    by_contra h
    have := hd.2 ⟨hr, by omega⟩
    omega
  refine ⟨step, le_antisymm (fun n hn => ?_) (AddSubgroup.zmultiples_le.mpr hd.1.1)⟩
  have dpos := hd.1.2
  have e : n = n / d * d + n % d := by rw [mul_comm]; exact (Int.mul_ediv_add_emod n d).symm
  have := (step n hn _ _ e (Int.emod_nonneg _ dpos.ne') (Int.emod_lt_of_pos _ dpos)).2
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n / d, by rw [this, add_zero] at e; simpa using e.symm⟩

/-! ## Exercise 14 -/

theorem chain_of_cyclic (G : Type u) [Group G] [Finite G] [IsCyclic G] (p k : ℕ) (hp : p.Prime)
    (hc : Nat.card G = p ^ k) (H K : Subgroup G) : H ≤ K ∨ K ≤ H := by
  classical
  have := Fintype.ofFinite G
  letI := IsCyclic.commGroup (α := G)
  have key : ∀ H K : Subgroup G, Nat.card H ∣ Nat.card K → H ≤ K := by
    intro H K hdvd x hx
    let S : Finset G := Finset.univ.filter fun a => a ^ Nat.card K = 1
    let T : Finset G := Finset.univ.filter fun a => a ∈ K
    have TS : T ⊆ S := by
      intro a ha
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact orderOf_dvd_iff_pow_eq_one.mp (K.orderOf_dvd_natCard ha)
    have Tc : T.card = Nat.card K := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have Sc : S.card ≤ Nat.card K := IsCyclic.card_pow_eq_one_le Nat.card_pos
    have e : T = S := Finset.eq_of_subset_of_card_le TS (Tc ▸ Sc)
    have : x ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨m, hm⟩ := hdvd
      have h2 : x ^ Nat.card H = 1 := orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hx)
      rw [hm, pow_mul, h2, one_pow]
    rw [← e] at this
    simpa [T] using this
  have hH : Nat.card H ∣ p ^ k := hc ▸ H.card_subgroup_dvd_card
  have hK : Nat.card K ∣ p ^ k := hc ▸ K.card_subgroup_dvd_card
  obtain ⟨i, _, ei⟩ := (Nat.dvd_prime_pow hp).mp hH
  obtain ⟨j, _, ej⟩ := (Nat.dvd_prime_pow hp).mp hK
  rcases le_total i j with h | h
  · exact Or.inl (key H K (by rw [ei, ej]; exact pow_dvd_pow _ h))
  · exact Or.inr (key K H (by rw [ei, ej]; exact pow_dvd_pow _ h))

theorem cyclic_of_chain (G : Type u) [Group G] [Finite G]
    (h : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) :
    IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k := by
  obtain ⟨g, hg⟩ := Finite.exists_max (fun x : G => orderOf x)
  have top : ∀ x : G, x ∈ Subgroup.zpowers g := by
    intro x
    rcases h (Subgroup.zpowers x) (Subgroup.zpowers g) with hle | hle
    · exact hle (Subgroup.mem_zpowers x)
    · have e : Subgroup.zpowers g = Subgroup.zpowers x :=
        Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers]; exact hg x)
      exact e ▸ Subgroup.mem_zpowers x
  have cyc : IsCyclic G := ⟨g, top⟩
  refine ⟨cyc, ?_⟩
  rcases eq_or_ne (Nat.card G) 1 with h1 | h1
  · exact ⟨2, 0, Nat.prime_two, by simpa using h1⟩
  have hp := Nat.minFac_prime h1
  set p := (Nat.card G).minFac with hpdef
  refine ⟨p, _, hp, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq hqd => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (Nat.minFac_dvd _)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqd
  rcases h (Subgroup.zpowers x) (Subgroup.zpowers y) with hle | hle
  · have := Subgroup.card_dvd_of_le hle
    rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy] at this
    exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp this).symm
  · have := Subgroup.card_dvd_of_le hle
    rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy] at this
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp this

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The Prüfer `2`-group, written multiplicatively. -/
abbrev Pr : Type := Multiplicative (prufer two)

/-- Its subgroup of order `2 ^ m`. -/
def PP (m : ℕ) : Subgroup Pr := (P two m).toSubgroup

theorem PP_strictMono : StrictMono PP := fun _ _ h =>
  AddSubgroup.toSubgroup.strictMono (P_strictMono h)

theorem PP_proper (H : Subgroup Pr) (hH : H ≠ ⊤) : ∃ m, H = PP m := by
  have : H.toAddSubgroup' ≠ ⊤ := fun e => hH (by
    have := congrArg AddSubgroup.toSubgroup e
    simpa using this)
  obtain ⟨m, hm⟩ := proper_eq_P _ this
  exact ⟨m, by rw [PP, ← hm]; rfl⟩

theorem PP_ne_top (m : ℕ) : PP m ≠ ⊤ := fun e =>
  absurd (PP_strictMono (Nat.lt_succ_self m)) (e ▸ not_top_lt)

theorem Pr_chain (H K : Subgroup Pr) : H ≤ K ∨ K ≤ H := by
  by_cases hH : H = ⊤
  · exact Or.inr (hH ▸ le_top)
  by_cases hK : K = ⊤
  · exact Or.inl (hK ▸ le_top)
  obtain ⟨m, rfl⟩ := PP_proper H hH
  obtain ⟨n, rfl⟩ := PP_proper K hK
  exact (le_total m n).imp (fun h => PP_strictMono.monotone h) fun h => PP_strictMono.monotone h

theorem Pr_infinite : Infinite Pr := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  exact not_injective_infinite_finite PP PP_strictMono.injective

theorem Pr_not_cyclic : ¬ IsCyclic Pr := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_generator
  obtain ⟨m, hm⟩ := exists_mem_P (p := two) (Multiplicative.toAdd g)
  refine PP_ne_top m (top_le_iff.mp fun x _ => ?_)
  have : g ∈ PP m := hm
  exact (Subgroup.zpowers_le.mpr this) (hg x)

/-- x.grp.order.chains-and-antichains.14.solution -/
theorem ex14 :
    (∀ (G : Type u) [Group G] [Finite G], (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ↔
      IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k) ∧
    (Infinite Pr ∧ ¬ IsCyclic Pr ∧ ∀ H K : Subgroup Pr, H ≤ K ∨ K ≤ H) ∧
    (¬ AddSubgroup.zmultiples (2 : ℤ) ≤ AddSubgroup.zmultiples 3 ∧
      ¬ AddSubgroup.zmultiples (3 : ℤ) ≤ AddSubgroup.zmultiples 2) := by
  refine ⟨fun G _ _ => ⟨cyclic_of_chain G, ?_⟩, ⟨Pr_infinite, Pr_not_cyclic, Pr_chain⟩, ?_, ?_⟩
  · rintro ⟨_, p, k, hp, hc⟩ H K
    exact chain_of_cyclic G p k hp hc H K
  · rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]; omega
  · rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]; omega

/-! ## Exercise 11 -/

theorem Pr_dcc : WellFoundedLT (Subgroup Pr) := by
  classical
  refine WellFounded.wellFounded_iff_has_min.mpr fun S hS => ?_
  by_cases h : ∃ m, PP m ∈ S
  · refine ⟨_, Nat.find_spec h, fun K hK hlt => ?_⟩
    obtain ⟨j, rfl⟩ := PP_proper K (hlt.trans_le le_top).ne
    exact Nat.find_min h (PP_strictMono.lt_iff_lt.mp hlt) hK
  · obtain ⟨H, hH⟩ := hS
    refine ⟨H, hH, fun K hK hlt => ?_⟩
    obtain ⟨j, rfl⟩ := PP_proper K (hlt.trans_le le_top).ne
    exact h ⟨j, hK⟩

theorem Pr_not_acc : ¬ WellFoundedGT (Subgroup Pr) := by
  intro h
  have wf : WellFounded (fun a b : Subgroup Pr => a > b) := wellFounded_gt
  obtain ⟨K, ⟨m, rfl⟩, hmax⟩ := wf.has_min (Set.range PP) ⟨_, 0, rfl⟩
  exact hmax _ ⟨m + 1, rfl⟩ (PP_strictMono (Nat.lt_succ_self m))

/-- An infinite set in which only `x ≤ x` holds. -/
structure Disc where
  n : ℕ

instance : PartialOrder Disc where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

theorem disc_not_lt (x y : Disc) : ¬ x < y := fun h => h.ne h.le

instance : Infinite Disc :=
  Infinite.of_injective Disc.mk fun _ _ h => congrArg Disc.n h

theorem disc_props : WellFoundedLT Disc ∧ WellFoundedGT Disc ∧ Infinite Disc ∧
    IsAntichain (· ≤ ·) (Set.univ : Set Disc) ∧ (Set.univ : Set Disc).Infinite ∧
    ∀ C : Set Disc, IsChain (· ≤ ·) C → C.Subsingleton := by
  refine ⟨⟨fun x => Acc.intro x fun y h => absurd h (disc_not_lt _ _)⟩,
    ⟨fun x => Acc.intro x fun y h => absurd h (disc_not_lt _ _)⟩, inferInstance,
    fun x _ y _ ne h => ne h, Set.infinite_univ, fun C hC x hx y hy => ?_⟩
  by_contra ne
  rcases hC hx hy ne with h | h
  · exact ne h
  · exact ne h.symm

abbrev S4 := Equiv.Perm (Fin 4)

def t4 : Fin 3 → S4 :=
  ![Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2]

/-- The three subgroups of order `8`. -/
def Dg (i : Fin 3) : Subgroup S4 := Subgroup.centralizer {t4 i}

abbrev Stab (x : Fin 4) : Subgroup S4 := MulAction.stabilizer S4 x

abbrev A4 : Subgroup S4 := alternatingGroup (Fin 4)

theorem card_S4 : Nat.card S4 = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

theorem card_Dg (i : Fin 3) : Nat.card (Dg i) = 8 := by
  have e : ∀ g : S4, g ∈ Dg i ↔ g * t4 i = t4 i * g := fun g =>
    Subgroup.mem_centralizer_singleton_iff
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
  clear e
  revert i
  decide

theorem card_Stab (x : Fin 4) : Nat.card (Stab x) = 6 := by
  have e : ∀ g : S4, g ∈ Stab x ↔ g x = x := fun _ => Iff.rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
  clear e
  revert x
  decide

theorem index_A4 : A4.index = 2 := alternatingGroup.index_eq_two

theorem card_A4 : Nat.card A4 = 12 := by
  have := A4.index_mul_card
  rw [index_A4, card_S4] at this
  omega

theorem eq_A4_of_card (H : Subgroup S4) (h : Nat.card H = 12) : H = A4 := by
  have hi : H.index = 2 := by
    have := H.index_mul_card
    rw [h, card_S4] at this
    omega
  have sq : ∀ c : S4, c ∈ A4 → orderOf c = 3 → c ∈ H := by
    intro c _ hc
    have : (c * c) * (c * c) = c := by
      have h3 : c ^ 3 = 1 := hc ▸ pow_orderOf_eq_one c
      calc (c * c) * (c * c) = c ^ 3 * c := by simp [pow_succ, mul_assoc]
        _ = c := by rw [h3, one_mul]
    exact this ▸ Subgroup.mul_self_mem_of_index_two hi _
  have le : A4 ≤ H := by
    rw [A4, ← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro c hc
    exact sq c hc.mem_alternatingGroup hc.orderOf
  exact (Subgroup.eq_of_le_of_card_ge le (by rw [h, card_A4])).symm

theorem normalizer_three : ∀ c g : S4, c ≠ 1 → c * c * c = 1 →
    (g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c * c) → ∀ x, c x = x → g x = x := by
  decide +kernel

theorem classify (H : Subgroup S4) (hH : H ≠ ⊤) :
    H ≤ A4 ∨ (∃ x, H ≤ Stab x) ∨ ∃ i, H ≤ Dg i := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have dvd : Nat.card H ∣ 24 := card_S4 ▸ H.card_subgroup_dvd_card
  have n24 : Nat.card H ≠ 24 := fun e => hH (Subgroup.eq_top_of_card_eq H (e.trans card_S4.symm))
  have le : Nat.card H ≤ 24 := Nat.le_of_dvd (by norm_num) dvd
  by_cases h3 : 3 ∣ Nat.card H
  swap
  · right; right
    have pg : IsPGroup 2 H := by
      have : Nat.card H ∣ 2 ^ 3 := by
        have cop : Nat.Coprime (Nat.card H) 3 :=
          (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3))
        exact cop.dvd_of_dvd_mul_right (show Nat.card H ∣ 2 ^ 3 * 3 from dvd)
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp this
      exact IsPGroup.of_card hk
    obtain ⟨Q, hQ⟩ := pg.exists_le_sylow
    have f24 : (Nat.card S4).factorization 2 = 3 := by
      rw [card_S4, show (24 : ℕ) = 2 ^ 3 * 3 from rfl,
        Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    have sy : ∀ i, ∃ P : Sylow 2 S4, (P : Subgroup S4) = Dg i := fun i =>
      ⟨Sylow.ofCard (Dg i) (by rw [card_Dg, f24]; rfl), rfl⟩
    choose P hP using sy
    have inj : Function.Injective P := by
      intro i j e
      have e' : Dg i = Dg j := by rw [← hP, ← hP, e]
      have m : ∀ i j : Fin 3, (∀ g : S4, g * t4 i = t4 i * g → g * t4 j = t4 j * g) → i = j := by
        decide +kernel
      refine m i j fun g hg => ?_
      have : g ∈ Dg i := Subgroup.mem_centralizer_singleton_iff.mpr hg
      rw [e'] at this
      exact Subgroup.mem_centralizer_singleton_iff.mp this
    have three : Nat.card (Sylow 2 S4) ≤ 3 := by
      have h1 := Sylow.card_dvd_index Q
      have hQc : Nat.card (Q : Subgroup S4) = 8 := by
        rw [Sylow.card_eq_multiplicity, f24]; rfl
      have h2 := (Q : Subgroup S4).index_mul_card
      rw [hQc, card_S4] at h2
      have : (Q : Subgroup S4).index = 3 := by omega
      exact Nat.le_of_dvd (by norm_num) (this ▸ h1)
    have surj : Function.Surjective P :=
      (inj.bijective_of_nat_card_le (by rw [Nat.card_eq_fintype_card (α := Fin 3)]; simpa using three)).2
    obtain ⟨i, hi⟩ := surj Q
    exact ⟨i, by rw [← hP, hi]; exact hQ⟩
  · have c : Nat.card H = 3 ∨ Nat.card H = 6 ∨ Nat.card H = 12 := by
      obtain ⟨k, hk⟩ := h3
      have : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 0 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · have := Nat.card_pos (α := H); omega
      · rw [hk] at dvd; omega
      · rw [hk] at dvd; omega
      · rw [hk] at dvd; omega
      · rw [hk] at dvd; omega
      · omega
    rcases c with c | c | c
    rotate_left 2
    · exact Or.inl (eq_A4_of_card H c).le
    all_goals
      right; left
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by omega)
      have oc : orderOf (y : S4) = 3 := by rw [Subgroup.orderOf_coe, hy]
      have c1 : (y : S4) ≠ 1 := fun e => absurd oc (by rw [e, orderOf_one]; decide)
      have c3 : (y : S4) * y * y = 1 := by
        have := pow_orderOf_eq_one (y : S4)
        rwa [oc, pow_succ, pow_two] at this
      have fx : ∀ c : S4, c ≠ 1 → c * c * c = 1 → ∃ x, c x = x := by decide +kernel
      obtain ⟨x, hx⟩ := fx _ c1 c3
      refine ⟨x, fun g hg => normalizer_three _ g c1 c3 ?_ x hx⟩
      have nz : (Subgroup.zpowers y).Normal := by
        have m := (Subgroup.zpowers y).index_mul_card
        rw [Nat.card_zpowers, hy, c] at m
        first
          | have : Subgroup.zpowers y = ⊤ := Subgroup.index_eq_one.mp (by omega)
            rw [this]; infer_instance
          | exact Subgroup.normal_of_index_eq_two (by omega)
      have mem := nz.conj_mem y (Subgroup.mem_zpowers y) ⟨g, hg⟩
      have fin : IsOfFinOrder y := orderOf_pos_iff.mp (by omega)
      rw [fin.mem_zpowers_iff_mem_range_orderOf, hy] at mem
      simp only [Finset.mem_image, Finset.mem_range] at mem
      obtain ⟨n, hn, e⟩ := mem
      have e' : (y : S4) ^ n = g * y * g⁻¹ := by simpa using congrArg Subtype.val e
      have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl
      · rw [pow_zero] at e'
        exact absurd (conj_eq_one_iff.mp e'.symm) c1
      · exact Or.inl (by rw [← e', pow_one])
      · exact Or.inr (by rw [← e', pow_two])

theorem coatom_of_card (M : Subgroup S4) (n : ℕ) (hM : Nat.card M = n) (hn : n < 24)
    (h : ∀ K : Subgroup S4, M < K → n ∣ Nat.card K → n < Nat.card K → Nat.card K = 24) :
    IsCoatom M := by
  refine ⟨fun e => ?_, fun K hK => Subgroup.eq_top_of_card_eq K ?_⟩
  · rw [e, Subgroup.card_top, card_S4] at hM
    omega
  rw [card_S4]
  refine h K hK (hM ▸ Subgroup.card_dvd_of_le hK.le) ?_
  have : Nat.card M < Nat.card K := by
    refine lt_of_not_ge fun c => hK.ne (Subgroup.eq_of_le_of_card_ge hK.le c)
  omega

theorem coatom_A4 : IsCoatom A4 := by
  refine coatom_of_card A4 12 card_A4 (by norm_num) fun K _ h1 h2 => ?_
  have h3 : Nat.card K ∣ 24 := card_S4 ▸ K.card_subgroup_dvd_card
  have := Nat.le_of_dvd (by norm_num) h3
  obtain ⟨k, hk⟩ := h1
  omega

theorem coatom_Dg (i : Fin 3) : IsCoatom (Dg i) := by
  refine coatom_of_card _ 8 (card_Dg i) (by norm_num) fun K _ h1 h2 => ?_
  have h3 : Nat.card K ∣ 24 := card_S4 ▸ K.card_subgroup_dvd_card
  have := Nat.le_of_dvd (by norm_num) h3
  obtain ⟨k, hk⟩ := h1
  have : k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl
  · rw [hk] at h3; omega
  · omega

theorem coatom_Stab (x : Fin 4) : IsCoatom (Stab x) := by
  refine coatom_of_card _ 6 (card_Stab x) (by norm_num) fun K hK h1 h2 => ?_
  have h3 : Nat.card K ∣ 24 := card_S4 ▸ K.card_subgroup_dvd_card
  have := Nat.le_of_dvd (by norm_num) h3
  obtain ⟨k, hk⟩ := h1
  have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl
  · have e := eq_A4_of_card K hk
    have w : ∀ x : Fin 4, ∃ g : S4, g x = x ∧ Equiv.Perm.sign g ≠ 1 := by decide +kernel
    obtain ⟨g, gx, gs⟩ := w x
    have : g ∈ K := hK.le gx
    rw [e] at this
    exact absurd (Equiv.Perm.mem_alternatingGroup.mp this) gs
  · rw [hk] at h3; omega
  · omega

/-- The list of the eight maximal subgroups of `S4`. -/
def maxS4 : Fin 1 ⊕ Fin 4 ⊕ Fin 3 → Subgroup S4
  | .inl _ => A4
  | .inr (.inl x) => Stab x
  | .inr (.inr i) => Dg i

theorem maxS4_coatom : ∀ a, IsCoatom (maxS4 a)
  | .inl _ => coatom_A4
  | .inr (.inl x) => coatom_Stab x
  | .inr (.inr i) => coatom_Dg i

theorem maxS4_injective : Function.Injective maxS4 := by
  have c1 : ∀ a b, maxS4 a = maxS4 b → Nat.card (maxS4 a) = Nat.card (maxS4 b) :=
    fun a b h => by rw [h]
  have st : Function.Injective Stab := by
    intro x y h
    have w : ∀ x y : Fin 4, x ≠ y → ∃ g : S4, g x = x ∧ g y ≠ y := by decide +kernel
    by_contra ne
    obtain ⟨g, gx, gy⟩ := w x y ne
    have : g ∈ Stab x := gx
    rw [h] at this
    exact gy this
  have dg : Function.Injective Dg := by
    intro i j e
    have m : ∀ i j : Fin 3, (∀ g : S4, g * t4 i = t4 i * g → g * t4 j = t4 j * g) → i = j := by
      decide +kernel
    refine m i j fun g hg => ?_
    have : g ∈ Dg i := Subgroup.mem_centralizer_singleton_iff.mpr hg
    rw [e] at this
    exact Subgroup.mem_centralizer_singleton_iff.mp this
  rintro (a | a | a) (b | b | b) h
  all_goals have := c1 _ _ h
  all_goals simp only [maxS4, card_A4, card_Stab, card_Dg] at this h
  all_goals first
    | omega
    | rw [Subsingleton.elim a b]
    | rw [st h]
    | rw [dg h]

theorem coatoms_S4 : {M : Subgroup S4 | IsCoatom M} = Set.range maxS4 := by
  ext M
  refine ⟨fun hM => ?_, fun ⟨a, ha⟩ => ha ▸ maxS4_coatom a⟩
  have up : ∀ a, M ≤ maxS4 a → M ∈ Set.range maxS4 := fun a h =>
    ⟨a, (hM.le_iff.mp h).resolve_left (maxS4_coatom a).1⟩
  rcases classify M hM.1 with h | ⟨x, h⟩ | ⟨i, h⟩
  · exact up (.inl 0) h
  · exact up (.inr (.inl x)) h
  · exact up (.inr (.inr i)) h

/-- x.grp.order.chains-and-antichains.11.solution -/
theorem ex11 :
    (WellFoundedLT (Subgroup Pr) ∧ ¬ WellFoundedGT (Subgroup Pr) ∧ StrictMono PP ∧
      ∀ H : Subgroup Pr, H ≠ ⊤ → ∃ m, H = PP m) ∧
    (WellFoundedLT Disc ∧ WellFoundedGT Disc ∧ Infinite Disc ∧
      IsAntichain (· ≤ ·) (Set.univ : Set Disc) ∧ (Set.univ : Set Disc).Infinite ∧
      ∀ C : Set Disc, IsChain (· ≤ ·) C → C.Subsingleton) ∧
    ({M : Subgroup S4 | IsCoatom M} = Set.range maxS4 ∧ Function.Injective maxS4 ∧
      {M : Subgroup S4 | IsCoatom M}.ncard = 8 ∧ Nat.card A4 = 12 ∧
      (∀ x, Nat.card (Stab x) = 6) ∧ (∀ i, Nat.card (Dg i) = 8) ∧
      (∀ H : Subgroup S4, Nat.card H = 12 → H = A4)) ∧
    ¬ ∃ (α : Type u) (_ : PartialOrder α) (_ : WellFoundedLT α) (_ : WellFoundedGT α)
      (C : Set α), IsChain (· ≤ ·) C ∧ C.Infinite := by
  refine ⟨⟨Pr_dcc, Pr_not_acc, PP_strictMono, PP_proper⟩, disc_props,
    ⟨coatoms_S4, maxS4_injective, ?_, card_A4, card_Stab, card_Dg, eq_A4_of_card⟩, ?_⟩
  · rw [coatoms_S4, Set.ncard_range_of_injective maxS4_injective, Nat.card_eq_fintype_card]
    rfl
  · rintro ⟨α, _, _, _, C, hC, hI⟩
    have hC' : IsChain (· < ·) C := fun x hx y hy ne =>
      (hC hx hy ne).imp (fun h => lt_of_le_of_ne h ne) (fun h => lt_of_le_of_ne h ne.symm)
    exact hI hC'.finite_of_wellFoundedLT_of_wellFoundedGT

/-! ## Exercise 12 -/

theorem omega_lt {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) (hne : a ≠ b) : cardFactors a < cardFactors b := by
  obtain ⟨c, rfl⟩ := hab
  have a0 : a ≠ 0 := left_ne_zero_of_mul hb
  have c0 : c ≠ 0 := right_ne_zero_of_mul hb
  have c1 : c ≠ 1 := fun h => hne (by rw [h, mul_one])
  have : 0 < cardFactors c := cardFactors_pos_iff_one_lt.mpr (by omega)
  rw [cardFactors_mul a0 c0]
  omega

theorem length_le_omega (G : Type u) [Group G] [Finite G] (s : LTSeries (Subgroup G)) :
    s.length ≤ cardFactors (Nat.card G) := by
  have mono : StrictMono fun H : Subgroup G => cardFactors (Nat.card H) := by
    intro H K h
    exact omega_lt Nat.card_pos.ne' (Subgroup.card_dvd_of_le h.le)
      fun e => h.ne (Subgroup.eq_of_le_of_card_ge h.le e.ge)
  have key : ∀ i (hi : i < s.length + 1), i ≤ cardFactors (Nat.card (s ⟨i, hi⟩)) := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := mono (s.strictMono (show (⟨i, by omega⟩ : Fin (s.length + 1)) < ⟨i + 1, hi⟩ from
        Nat.lt_succ_self i))
      simp only at h2
      omega
  refine (key s.length (by omega)).trans ?_
  have h := mono.monotone (le_top : s ⟨s.length, by omega⟩ ≤ ⊤)
  simpa only [Subgroup.card_top] using h

theorem greatest_of (G : Type u) [Group G] [Finite G] (k : ℕ)
    (hk : cardFactors (Nat.card G) = k) (s : LTSeries (Subgroup G)) (hs : s.length = k) :
    IsGreatest {m | ∃ s : LTSeries (Subgroup G), s.length = m} k :=
  ⟨⟨s, hs⟩, fun _ ⟨t, ht⟩ => ht ▸ hk ▸ length_le_omega G t⟩

theorem comm_chain : ∀ (n : ℕ) (G : Type u) [CommGroup G] [Finite G], Nat.card G = n →
    ∃ s : LTSeries (Subgroup G), s.length = cardFactors n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hn
    rcases eq_or_ne n 1 with h1 | h1
    · exact ⟨RelSeries.singleton _ ⊥, by simp [h1]⟩
    have hp := Nat.minFac_prime h1
    have : Fact n.minFac.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) n.minFac (hn ▸ Nat.minFac_dvd _)
    set N := Subgroup.zpowers x with hN
    have cN : Nat.card N = n.minFac := by rw [hN, Nat.card_zpowers, hx]
    have cq : Nat.card (G ⧸ N) * n.minFac = n := by
      rw [← cN, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, hn]
    have n0 : n ≠ 0 := hn ▸ Nat.card_pos.ne'
    have q0 : Nat.card (G ⧸ N) ≠ 0 := Nat.card_pos.ne'
    have lt : Nat.card (G ⧸ N) < n := by
      calc Nat.card (G ⧸ N) < Nat.card (G ⧸ N) * n.minFac :=
            lt_mul_of_one_lt_right (Nat.pos_of_ne_zero q0) hp.one_lt
        _ = n := cq
    obtain ⟨s, hs⟩ := ih _ lt (G ⧸ N) rfl
    have mono : StrictMono (Subgroup.comap (QuotientGroup.mk' N)) := fun H K h =>
      (Subgroup.comap_lt_comap_of_surjective (QuotientGroup.mk'_surjective N)).mpr h
    let t := s.map _ mono
    have bot : ⊥ < t.head := by
      have le : N ≤ t.head := by
        intro y hy
        change QuotientGroup.mk' N y ∈ s.head
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy]
        exact one_mem _
      refine lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr fun e => ?_) le
      rw [e, Subgroup.card_bot] at cN
      exact hp.ne_one cN.symm
    refine ⟨t.cons ⊥ bot, ?_⟩
    have len : (t.cons ⊥ bot).length = s.length + 1 := by
      simp [t, RelSeries.cons, RelSeries.append, RelSeries.map, Nat.add_comm]
    rw [len]
    conv_rhs => rw [← cq]
    rw [cardFactors_mul q0 hp.ne_zero, cardFactors_apply_prime hp, hs]

theorem omega6 : cardFactors 6 = 2 := by
  rw [show 6 = 2 * 3 from rfl, cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]

theorem omega8 : cardFactors 8 = 3 := by
  rw [show 8 = 2 ^ 3 from rfl, cardFactors_apply_prime_pow Nat.prime_two]

theorem omega12 : cardFactors 12 = 3 := by
  rw [show 12 = 6 * 2 from rfl, cardFactors_mul (by norm_num) (by norm_num), omega6,
    cardFactors_apply_prime Nat.prime_two]

theorem omega24 : cardFactors 24 = 4 := by
  rw [show 24 = 12 * 2 from rfl, cardFactors_mul (by norm_num) (by norm_num), omega12,
    cardFactors_apply_prime Nat.prime_two]

theorem omega60 : cardFactors 60 = 4 := by
  rw [show 60 = 12 * 5 from rfl, cardFactors_mul (by norm_num) (by norm_num), omega12,
    cardFactors_apply_prime Nat.prime_five]

theorem lt_of_elem {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) (x : G) (hK : x ∈ K)
    (hH : x ∉ H) : H < K :=
  lt_of_le_not_ge h fun c => hH (c hK)

theorem mem_zpowers_two {G : Type*} [Group G] (t x : G) (ht : t * t = 1)
    (hx : x ∈ Subgroup.zpowers t) : x = 1 ∨ x = t := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have t2 : t ^ (2 : ℤ) = 1 := by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, ht]
  have e : t ^ k = t ^ (k % 2) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 2]
    rw [zpow_add, zpow_mul, t2, one_zpow, one_mul]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · exact Or.inl (by rw [e, h, zpow_zero])
  · exact Or.inr (by rw [e, h, zpow_one])

theorem longest_S3 : IsGreatest {m | ∃ s : LTSeries (Subgroup (Equiv.Perm (Fin 3))), s.length = m} 2 := by
  let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have h1 : (⊥ : Subgroup (Equiv.Perm (Fin 3))) < Subgroup.zpowers t :=
    lt_of_elem bot_le t (Subgroup.mem_zpowers _) (by rw [Subgroup.mem_bot]; decide)
  have h2 : Subgroup.zpowers t < ⊤ := by
    refine lt_of_elem le_top (Equiv.swap 1 2) (Subgroup.mem_top _) fun h => ?_
    exact absurd (mem_zpowers_two t _ (by decide) h) (by decide)
  refine greatest_of _ 2 ?_ (ser3 _ _ _ h1 h2) rfl
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  exact omega6

theorem longest_D4 : IsGreatest {m | ∃ s : LTSeries (Subgroup (DihedralGroup 4)), s.length = m} 3 := by
  let a : DihedralGroup 4 := .r 2
  let b : DihedralGroup 4 := .r 1
  have h1 : (⊥ : Subgroup (DihedralGroup 4)) < Subgroup.zpowers a :=
    lt_of_elem bot_le a (Subgroup.mem_zpowers _) (by rw [Subgroup.mem_bot]; decide)
  have h2 : Subgroup.zpowers a < Subgroup.zpowers b := by
    have ab : a = b * b := by decide
    refine lt_of_elem (Subgroup.zpowers_le.mpr (ab ▸ mul_mem (Subgroup.mem_zpowers _)
      (Subgroup.mem_zpowers _))) b (Subgroup.mem_zpowers _) fun h => ?_
    exact absurd (mem_zpowers_two a _ (by decide) h) (by decide)
  have h3 : Subgroup.zpowers b < ⊤ := by
    refine lt_of_elem le_top (.sr 0) (Subgroup.mem_top _) fun h => ?_
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [DihedralGroup.r_one_zpow] at hk
    cases hk
  refine greatest_of _ 3 ?_ ((ser3 _ _ _ h2 h3).cons ⊥ h1) rfl
  rw [DihedralGroup.nat_card]
  exact omega8

theorem longest_A4 : IsGreatest {m | ∃ s : LTSeries (Subgroup A4), s.length = m} 3 := by
  let t : A4 := ⟨t4 0, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let u : A4 := ⟨t4 1, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let c : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have h1 : (⊥ : Subgroup A4) < Subgroup.zpowers t :=
    lt_of_elem bot_le t (Subgroup.mem_zpowers _) (by rw [Subgroup.mem_bot]; decide)
  have h2 : Subgroup.zpowers t < Subgroup.centralizer {t} := by
    refine lt_of_elem (Subgroup.zpowers_le.mpr
      (Subgroup.mem_centralizer_singleton_iff.mpr rfl)) u
      (Subgroup.mem_centralizer_singleton_iff.mpr (show _ * _ = _ * _ by decide)) fun h => ?_
    exact absurd (mem_zpowers_two t _ (by decide) h) (by decide)
  have h3 : Subgroup.centralizer {t} < ⊤ := by
    refine lt_of_elem le_top c (Subgroup.mem_top _) fun h => ?_
    exact absurd (show _ * _ = _ * _ from Subgroup.mem_centralizer_singleton_iff.mp h) (by decide)
  refine greatest_of _ 3 ?_ ((ser3 _ _ _ h2 h3).cons ⊥ h1) rfl
  rw [card_A4]
  exact omega12

theorem longest_S4 : IsGreatest {m | ∃ s : LTSeries (Subgroup S4), s.length = m} 4 := by
  let t : S4 := t4 0
  have h1 : (⊥ : Subgroup S4) < Subgroup.zpowers t :=
    lt_of_elem bot_le t (Subgroup.mem_zpowers _) (by rw [Subgroup.mem_bot]; decide)
  have h2 : Subgroup.zpowers t < A4 ⊓ Subgroup.centralizer {t} := by
    refine lt_of_elem (Subgroup.zpowers_le.mpr ⟨Equiv.Perm.mem_alternatingGroup.mpr
      (show Equiv.Perm.sign (t4 0) = 1 by decide),
      Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩) (t4 1)
      ⟨Equiv.Perm.mem_alternatingGroup.mpr (show Equiv.Perm.sign (t4 1) = 1 by decide),
        Subgroup.mem_centralizer_singleton_iff.mpr (show _ * _ = _ * _ by decide)⟩ fun h => ?_
    exact absurd (mem_zpowers_two t _ (by decide) h) (by decide)
  have h3 : A4 ⊓ Subgroup.centralizer {t} < A4 := by
    refine lt_of_elem inf_le_left (Equiv.swap 0 1 * Equiv.swap 1 2)
      (Equiv.Perm.mem_alternatingGroup.mpr (by decide)) fun h => ?_
    exact absurd (show _ * _ = _ * _ from Subgroup.mem_centralizer_singleton_iff.mp h.2) (by decide)
  have h4 : A4 < ⊤ := lt_top_iff_ne_top.mpr coatom_A4.1
  refine greatest_of _ 4 ?_ (((ser3 _ _ _ h3 h4).cons _ h2).cons ⊥ h1) rfl
  rw [card_S4]
  exact omega24

abbrev S5 := Equiv.Perm (Fin 5)

theorem longest_A5 : IsGreatest
    {m | ∃ s : LTSeries (Subgroup (alternatingGroup (Fin 5))), s.length = m} 4 := by
  let t : alternatingGroup (Fin 5) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let u : alternatingGroup (Fin 5) := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let c : alternatingGroup (Fin 5) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let d : alternatingGroup (Fin 5) := ⟨Equiv.swap 0 1 * Equiv.swap 3 4, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let A : Subgroup (alternatingGroup (Fin 5)) :=
    MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)
  have h1 : (⊥ : Subgroup (alternatingGroup (Fin 5))) < Subgroup.zpowers t :=
    lt_of_elem bot_le t (Subgroup.mem_zpowers _) (by rw [Subgroup.mem_bot]; decide)
  have h2 : Subgroup.zpowers t < A ⊓ Subgroup.centralizer {t} := by
    refine lt_of_elem (Subgroup.zpowers_le.mpr ⟨show t.1 4 = 4 by decide,
      Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩) u
      ⟨show u.1 4 = 4 by decide, Subgroup.mem_centralizer_singleton_iff.mpr (show _ * _ = _ * _ by decide)⟩ fun h => ?_
    exact absurd (mem_zpowers_two t _ (by decide) h) (by decide)
  have h3 : A ⊓ Subgroup.centralizer {t} < A := by
    refine lt_of_elem inf_le_left c (show c.1 4 = 4 by decide) fun h => ?_
    exact absurd (show _ * _ = _ * _ from Subgroup.mem_centralizer_singleton_iff.mp h.2) (by decide)
  have h4 : A < ⊤ := by
    refine lt_of_elem le_top d (Subgroup.mem_top _) fun h => ?_
    exact absurd (show d.1 4 = 4 from h) (by decide)
  refine greatest_of _ 4 ?_ (((ser3 _ _ _ h3 h4).cons _ h2).cons ⊥ h1) rfl
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin,
    show Nat.factorial 5 / 2 = 60 from rfl]
  exact omega60

theorem A5_indices : ∃ t : alternatingGroup (Fin 5), ∃ V A : Subgroup (alternatingGroup (Fin 5)),
    t.1 = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
    A = MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5) ∧
    Subgroup.zpowers t ≤ V ∧ V ≤ A ∧ Nat.card (Subgroup.zpowers t) = 2 ∧ Nat.card V = 4 ∧
    Nat.card A = 12 ∧ Nat.card (alternatingGroup (Fin 5)) = 60 := by
  let t : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let A : Subgroup (alternatingGroup (Fin 5)) :=
    MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5)
  have ot : orderOf t = 2 := orderOf_eq_prime (Subtype.ext (by decide)) fun h =>
    absurd (congrArg Subtype.val h) (by decide)
  refine ⟨t, A ⊓ Subgroup.centralizer {t}, A, rfl, rfl,
    Subgroup.zpowers_le.mpr ⟨show t.1 4 = 4 by decide,
      Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩, inf_le_left,
    by rw [Nat.card_zpowers, ot], ?_, ?_, ?_⟩
  · have e : ∀ g : alternatingGroup (Fin 5),
        g ∈ A ⊓ Subgroup.centralizer {t} ↔
          g.1 4 = 4 ∧ g.1 * t.1 = t.1 * g.1 := fun g => by
      rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
      exact and_congr Iff.rfl Subtype.ext_iff
    have f : ∀ g : Equiv.Perm (Fin 5), g ∈ alternatingGroup (Fin 5) ↔ Equiv.Perm.sign g = 1 :=
      fun g => Equiv.Perm.mem_alternatingGroup
    rw [Nat.card_congr ((Equiv.subtypeEquivRight e).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ (fun g : Equiv.Perm (Fin 5) =>
          g 4 = 4 ∧ g * t.1 = t.1 * g)).trans (Equiv.subtypeEquivRight
        fun g => and_congr_left' (f g)))), Nat.card_eq_fintype_card]
    decide +kernel
  · have e : ∀ g : alternatingGroup (Fin 5), g ∈ A ↔ g.1 4 = 4 := fun _ => Iff.rfl
    have f : ∀ g : Equiv.Perm (Fin 5), g ∈ alternatingGroup (Fin 5) ↔ Equiv.Perm.sign g = 1 :=
      fun g => Equiv.Perm.mem_alternatingGroup
    rw [Nat.card_congr ((Equiv.subtypeEquivRight e).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ (fun g : Equiv.Perm (Fin 5) => g 4 = 4)).trans
        (Equiv.subtypeEquivRight fun g => and_congr_left' (f g)))), Nat.card_eq_fintype_card]
    decide +kernel
  · rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl

/-- x.grp.order.chains-and-antichains.12.solution -/
theorem ex12 :
    (∀ (G : Type u) [Group G] [Finite G] [IsCyclic G],
      IsGreatest {m | ∃ s : LTSeries (Subgroup G), s.length = m} (cardFactors (Nat.card G))) ∧
    IsGreatest {m | ∃ s : LTSeries (Subgroup (Equiv.Perm (Fin 3))), s.length = m} 2 ∧
    IsGreatest {m | ∃ s : LTSeries (Subgroup (DihedralGroup 4)), s.length = m} 3 ∧
    IsGreatest {m | ∃ s : LTSeries (Subgroup A4), s.length = m} 3 ∧
    IsGreatest {m | ∃ s : LTSeries (Subgroup S4), s.length = m} 4 ∧
    IsGreatest {m | ∃ s : LTSeries (Subgroup (alternatingGroup (Fin 5))), s.length = m} 4 ∧
    (cardFactors 6 = 2 ∧ cardFactors 8 = 3 ∧ cardFactors 12 = 3 ∧ cardFactors 24 = 4 ∧
      cardFactors 60 = 4) ∧
    (∃ t : alternatingGroup (Fin 5), ∃ V A : Subgroup (alternatingGroup (Fin 5)),
      t.1 = Equiv.swap 0 1 * Equiv.swap 2 3 ∧
      A = MulAction.stabilizer (alternatingGroup (Fin 5)) (4 : Fin 5) ∧
      Subgroup.zpowers t ≤ V ∧ V ≤ A ∧ Nat.card (Subgroup.zpowers t) = 2 ∧ Nat.card V = 4 ∧
      Nat.card A = 12 ∧ Nat.card (alternatingGroup (Fin 5)) = 60) := by
  refine ⟨fun G _ _ _ => ?_, longest_S3, longest_D4, longest_A4, longest_S4, longest_A5,
    ⟨omega6, omega8, omega12, omega24, omega60⟩, A5_indices⟩
  letI := IsCyclic.commGroup (α := G)
  obtain ⟨s, hs⟩ := comm_chain _ G rfl
  exact greatest_of G _ rfl s hs

/-! ## Exercise 13 -/

/-- Parts that meet a set of pairwise `R`-related elements at most once number at least its size. -/
theorem card_le_parts {α : Type*} {m : ℕ} (K : Finset α) (B : Fin m → Set α)
    (one : ∀ i, ∀ a ∈ B i, ∀ b ∈ B i, a ∈ K → b ∈ K → a = b)
    (cov : ∀ a ∈ K, ∃ i, a ∈ B i) : K.card ≤ m := by
  classical
  choose f hf using cov
  have : Function.Injective fun a : K => f a.1 a.2 := by
    intro a b h
    have h' : f a.1 a.2 = f b.1 b.2 := h
    exact Subtype.ext (one _ _ (hf a.1 a.2) _ (h' ▸ hf b.1 b.2) a.2 b.2)
  simpa using Fintype.card_le_of_injective _ this

theorem antichains_ge_chain {α : Type*} {r : α → α → Prop} {m : ℕ} (K : Finset α)
    (hK : IsChain r (K : Set α)) (B : Fin m → Set α) (hB : ∀ i, IsAntichain r (B i))
    (cov : ∀ a ∈ K, ∃ i, a ∈ B i) : K.card ≤ m := by
  refine card_le_parts K B (fun i a ha b hb aK bK => ?_) cov
  by_contra ne
  rcases hK aK bK ne with h | h
  · exact hB i ha hb ne h
  · exact hB i hb ha (Ne.symm ne) h

theorem chains_ge_antichain {α : Type*} {r : α → α → Prop} {m : ℕ} (K : Finset α)
    (hK : IsAntichain r (K : Set α)) (B : Fin m → Set α) (hB : ∀ i, IsChain r (B i))
    (cov : ∀ a ∈ K, ∃ i, a ∈ B i) : K.card ≤ m := by
  refine card_le_parts K B (fun i a ha b hb aK bK => ?_) cov
  by_contra ne
  rcases hB i ha hb ne with h | h
  · exact hK aK bK ne h
  · exact hK bK aK (Ne.symm ne) h

/-- The width of `U` is `w`, and `w` is the fewest number of chains covering `U`. -/
def FewestIsWidth {α : Type*} (r : α → α → Prop) (U : Set α) (w : ℕ) : Prop :=
  (∃ A : Finset α, ↑A ⊆ U ∧ IsAntichain r (A : Set α) ∧ A.card = w) ∧
  (∀ A : Finset α, ↑A ⊆ U → IsAntichain r (A : Set α) → A.card ≤ w) ∧
  (∃ C : Fin w → Set α, (∀ i, IsChain r (C i)) ∧ U ⊆ ⋃ i, C i) ∧
  ∀ (m : ℕ) (C : Fin m → Set α), (∀ i, IsChain r (C i)) → U ⊆ ⋃ i, C i → w ≤ m

theorem fewest_of {α : Type*} {r : α → α → Prop} {U : Set α} {w : ℕ} (A : Finset α)
    (hAU : ↑A ⊆ U) (hA : IsAntichain r (A : Set α)) (hw : A.card = w)
    (C : Fin w → Set α) (hC : ∀ i, IsChain r (C i)) (cov : U ⊆ ⋃ i, C i) :
    FewestIsWidth r U w := by
  refine ⟨⟨A, hAU, hA, hw⟩, fun B hBU hB => ?_, ⟨C, hC, cov⟩, fun m D hD covD => ?_⟩
  · exact chains_ge_antichain B hB C hC fun a ha => Set.mem_iUnion.mp (cov (hBU ha))
  · exact hw ▸ chains_ge_antichain A hA D hD fun a ha => Set.mem_iUnion.mp (covD (hAU ha))

def Closed {G : Type*} [Group G] (S : Finset G) : Prop :=
  1 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S

instance {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : Decidable (Closed S) := by
  unfold Closed; infer_instance

/-- Widths and chain covers of a subgroup poset, read off from the closed finite sets. -/
theorem fewest_subgroups {G : Type*} [Group G] [Finite G] {w : ℕ}
    (A : Finset (Finset G)) (K : Fin w → Finset (Finset G))
    (hw : A.card = w) (cl : ∀ S ∈ A, Closed S)
    (anti : ∀ S ∈ A, ∀ T ∈ A, S ⊆ T → S = T)
    (chain : ∀ i, ∀ S ∈ K i, ∀ T ∈ K i, S ⊆ T ∨ T ⊆ S)
    (cov : ∀ S : Finset G, Closed S → ∃ i, S ∈ K i) :
    FewestIsWidth (· ≤ ·) (Set.univ : Set (Subgroup G)) w := by
  classical
  have := Fintype.ofFinite G
  have : Finite (Subgroup G) := Finite.of_injective (fun H => (H : Set G)) SetLike.coe_injective
  have := Fintype.ofFinite (Subgroup G)
  let φ : Subgroup G → Finset G := fun H => Finset.univ.filter (· ∈ H)
  have mem : ∀ H x, x ∈ φ H ↔ x ∈ H := fun H x => by simp [φ]
  have le : ∀ H L, φ H ⊆ φ L ↔ H ≤ L := fun H L =>
    ⟨fun h x hx => (mem L x).mp (h ((mem H x).mpr hx)),
      fun h x hx => (mem L x).mpr (h ((mem H x).mp hx))⟩
  have inj : Function.Injective φ := fun H L e =>
    le_antisymm ((le H L).mp e.le) ((le L H).mp e.ge)
  have closed : ∀ H, Closed (φ H) := fun H =>
    ⟨(mem H 1).mpr H.one_mem, fun a ha b hb =>
      (mem H _).mpr (H.mul_mem ((mem H a).mp ha) ((mem H b).mp hb))⟩
  have onto : ∀ S, Closed S → ∃ H, φ H = S := by
    intro S hS
    have pw : ∀ a ∈ S, ∀ n : ℕ, a ^ n ∈ S := by
      intro a ha n
      induction n with
      | zero => simpa using hS.1
      | succ n ih => rw [pow_succ]; exact hS.2 _ ih _ ha
    let H : Subgroup G :=
      { carrier := S
        one_mem' := hS.1
        mul_mem' := fun ha hb => hS.2 _ ha _ hb
        inv_mem' := fun {a} ha => by
          have p := (isOfFinOrder_of_finite a).orderOf_pos
          have : a⁻¹ = a ^ (orderOf a - 1) := by
            refine inv_eq_of_mul_eq_one_right ?_
            rw [← pow_succ', Nat.sub_add_cancel p, pow_orderOf_eq_one]
          exact this ▸ pw a ha _ }
    refine ⟨H, Finset.ext fun x => ?_⟩
    rw [mem]; rfl
  let B : Finset (Subgroup G) := Finset.univ.filter fun H => φ H ∈ A
  have img : B.image φ = A := by
    ext S
    simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨H, h, e⟩ => e ▸ h, fun hS => ?_⟩
    obtain ⟨H, e⟩ := onto S (cl S hS)
    exact ⟨H, e ▸ hS, e⟩
  refine fewest_of B (Set.subset_univ _) ?_ ?_ (fun i => {H | φ H ∈ K i}) ?_ ?_
  · intro H hH L hL ne h
    simp only [B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hH hL
    exact ne (inj (anti _ hH _ hL ((le H L).mpr h)))
  · rw [← hw, ← img, Finset.card_image_of_injective _ inj]
  · intro i H hH L hL _
    exact (chain i _ hH _ hL).imp (le H L).mp (le L H).mp
  · intro H _
    exact Set.mem_iUnion.mpr (cov _ (closed H))

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def v (a b : ZMod 2) : V4 := Multiplicative.ofAdd (a, b)

theorem fewest_V4 : FewestIsWidth (· ≤ ·) (Set.univ : Set (Subgroup V4)) 3 := by
  refine fewest_subgroups {{1, v 1 0}, {1, v 0 1}, {1, v 1 1}}
    ![{{1}, {1, v 1 0}, Finset.univ}, {{1, v 0 1}}, {{1, v 1 1}}]
    (by decide) (by decide) (by decide) (by decide) ?_
  have key : ∀ S ∈ (Finset.univ : Finset V4).powerset, Closed S → ∃ i : Fin 3, S ∈
      (![{{1}, {1, v 1 0}, Finset.univ}, {{1, v 0 1}}, {{1, v 1 1}}] :
        Fin 3 → Finset (Finset V4)) i := by decide +kernel
  exact fun S hS => key S (Finset.mem_powerset.mpr (Finset.subset_univ _)) hS

abbrev D4 := DihedralGroup 4

def d4A : Finset (Finset D4) :=
  {{1, .r 2}, {1, .sr 0}, {1, .sr 3}, {1, .sr 2}, {1, .sr 1}}

def d4K : Fin 5 → Finset (Finset D4) :=
  ![{{1}, {1, .r 2}, {1, .r 1, .r 2, .r 3}, Finset.univ},
    {{1, .sr 0}, {1, .r 2, .sr 0, .sr 2}},
    {{1, .sr 3}, {1, .r 2, .sr 3, .sr 1}},
    {{1, .sr 2}}, {{1, .sr 1}}]

set_option maxRecDepth 20000 in
theorem d4_cov : ∀ S ∈ (Finset.univ : Finset D4).powerset, Closed S → ∃ i, S ∈ d4K i := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem fewest_D4 : FewestIsWidth (· ≤ ·) (Set.univ : Set (Subgroup D4)) 5 :=
  fewest_subgroups d4A d4K (by decide) (by decide) (by decide) (by decide)
    fun S hS => d4_cov S (Finset.mem_powerset.mpr (Finset.subset_univ _)) hS

abbrev E8 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-- The vector with binary number `4a + 2b + c`. -/
def e (a b c : ZMod 2) : E8 := Multiplicative.ofAdd (a, b, c)

def n1 : E8 := e 0 0 1
def n2 : E8 := e 0 1 0
def n3 : E8 := e 0 1 1
def n4 : E8 := e 1 0 0
def n5 : E8 := e 1 0 1
def n6 : E8 := e 1 1 0
def n7 : E8 := e 1 1 1

def e8A : Finset (Finset E8) :=
  {{1, n1}, {1, n2}, {1, n3}, {1, n4}, {1, n5}, {1, n6}, {1, n7}}

def e8K : Fin 7 → Finset (Finset E8) :=
  ![{{1}, {1, n1}, {1, n1, n2, n3}, Finset.univ},
    {{1, n2}, {1, n2, n4, n6}}, {{1, n3}, {1, n3, n4, n7}},
    {{1, n4}, {1, n1, n4, n5}}, {{1, n5}, {1, n2, n5, n7}},
    {{1, n6}, {1, n3, n5, n6}}, {{1, n7}, {1, n1, n6, n7}}]

set_option maxRecDepth 20000 in
theorem e8_cov : ∀ S ∈ (Finset.univ : Finset E8).powerset, Closed S → ∃ i, S ∈ e8K i := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem fewest_E8 : FewestIsWidth (· ≤ ·) (Set.univ : Set (Subgroup E8)) 7 :=
  fewest_subgroups e8A e8K (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
    fun S hS => e8_cov S (Finset.mem_powerset.mpr (Finset.subset_univ _)) hS

theorem fewest_30 : FewestIsWidth (· ∣ ·) (↑(Nat.divisors 30) : Set ℕ) 3 := by
  have anti : IsAntichain (· ∣ ·) (({2, 3, 5} : Finset ℕ) : Set ℕ) := by
    intro a ha b hb ne h
    have key : ∀ a ∈ ({2, 3, 5} : Finset ℕ), ∀ b ∈ ({2, 3, 5} : Finset ℕ), a ∣ b → a = b := by
      decide
    exact ne (key a ha b hb h)
  refine fewest_of {2, 3, 5} (Finset.coe_subset.mpr (by decide)) anti (by decide)
    (fun i => ↑((![{1, 2, 6, 30}, {3, 15}, {5, 10}] : Fin 3 → Finset ℕ) i)) (fun i => ?_) ?_
  · have key : ∀ i : Fin 3, ∀ a ∈ (![{1, 2, 6, 30}, {3, 15}, {5, 10}] : Fin 3 → Finset ℕ) i,
        ∀ b ∈ (![{1, 2, 6, 30}, {3, 15}, {5, 10}] : Fin 3 → Finset ℕ) i, a ∣ b ∨ b ∣ a := by
      decide
    exact fun a ha b hb _ => key i a ha b hb
  · intro a ha
    have key : ∀ a ∈ Nat.divisors 30,
        ∃ i : Fin 3, a ∈ (![{1, 2, 6, 30}, {3, 15}, {5, 10}] : Fin 3 → Finset ℕ) i := by decide
    exact Set.mem_iUnion.mpr (key a ha)

/-- In a finite poset with chains of at most `r` elements, `r` antichains cover everything. -/
theorem mirsky (P : Type u) [PartialOrder P] [Finite P] (r : ℕ)
    (hr : ∀ C : Finset P, IsChain (· ≤ ·) (C : Set P) → C.card ≤ r) :
    ∃ B : Fin r → Set P, (∀ i, IsAntichain (· ≤ ·) (B i)) ∧ ⋃ i, B i = Set.univ := by
  classical
  have := Fintype.ofFinite P
  let F : P → Finset (Finset P) := fun x => Finset.univ.filter fun C =>
    IsChain (· ≤ ·) (C : Set P) ∧ ∀ y ∈ C, y ≤ x
  let h : P → ℕ := fun x => (F x).sup Finset.card
  have single : ∀ x, ({x} : Finset P) ∈ F x := fun x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [Finset.coe_singleton]; exact Set.subsingleton_singleton.isChain, by simp⟩
  have pos : ∀ x, 0 < h x := fun x =>
    lt_of_lt_of_le (by simp : 0 < ({x} : Finset P).card)
      (Finset.le_sup (f := Finset.card) (single x))
  have bound : ∀ x, h x ≤ r := fun x => Finset.sup_le fun C hC => by
    simp only [F, Finset.mem_filter] at hC
    exact hr C hC.2.1
  have mono : ∀ x y, x < y → h x < h y := by
    intro x y xy
    obtain ⟨C, hC, e⟩ := Finset.exists_mem_eq_sup (F x) ⟨_, single x⟩ Finset.card
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    have ny : y ∉ C := fun hy => (lt_irrefl x) (xy.trans_le (hC.2 y hy))
    have mem : insert y C ∈ F y := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_insert]
      refine ⟨hC.1.insert fun b hb _ => Or.inr ((hC.2 b hb).trans xy.le), fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact le_rfl
      · exact (hC.2 z hz).trans xy.le
    have := Finset.le_sup (f := Finset.card) mem
    rw [Finset.card_insert_of_notMem ny] at this
    change (F x).sup Finset.card < (F y).sup Finset.card
    omega
  refine ⟨fun i => {x | h x = i.val + 1}, fun i x hx y hy ne hle => ?_, ?_⟩
  · have := mono x y (lt_of_le_of_ne hle ne)
    rw [hx, hy] at this
    omega
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    have := pos x
    have := bound x
    exact ⟨⟨h x - 1, by omega⟩, show h x = h x - 1 + 1 by omega⟩

theorem product_bound (P : Type u) [PartialOrder P] [Finite P] (r s : ℕ)
    (hr : ∀ C : Finset P, IsChain (· ≤ ·) (C : Set P) → C.card ≤ r)
    (hs : ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ s) : Nat.card P ≤ r * s := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨B, hB, cov⟩ := mirsky P r hr
  have : (Finset.univ : Finset P) ⊆ Finset.univ.biUnion fun i => (B i).toFinset := by
    intro x _
    have : x ∈ ⋃ i, B i := cov ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Set.mem_toFinset.mpr hi⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => s) fun i _ => hs _ (by simpa using hB i)).trans ?_
  simp

/-- `s` disjoint chains of `r` elements each. -/
structure Rows (r s : ℕ) where
  row : Fin s
  pos : Fin r

instance (r s : ℕ) : PartialOrder (Rows r s) where
  le x y := x.row = y.row ∧ x.pos ≤ y.pos
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm a b h k := by
    cases a; cases b
    obtain ⟨rfl, h2⟩ := h
    exact congrArg _ (le_antisymm h2 k.2)

theorem rows_sharp (r s : ℕ) : ∃ (Q : Type) (_ : PartialOrder Q) (_ : Finite Q),
    Nat.card Q = r * s ∧ (∀ C : Finset Q, IsChain (· ≤ ·) (C : Set Q) → C.card ≤ r) ∧
    ∀ A : Finset Q, IsAntichain (· ≤ ·) (A : Set Q) → A.card ≤ s := by
  let eq : Rows r s ≃ Fin s × Fin r :=
    ⟨fun x => (x.row, x.pos), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨Rows r s, inferInstance, Finite.of_equiv _ eq.symm, ?_, fun C hC => ?_, fun A hA => ?_⟩
  · rw [Nat.card_congr eq, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]
  · have : Set.InjOn Rows.pos (C : Set (Rows r s)) := by
      intro a ha b hb h
      by_contra ne
      have row : a.row = b.row := by
        rcases hC ha hb ne with k | k
        · exact k.1
        · exact k.1.symm
      cases a; cases b
      simp only at row h
      exact ne (by rw [row, h])
    have := Finset.card_le_card_of_injOn Rows.pos (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      this
    simpa using this
  · have : Set.InjOn Rows.row (A : Set (Rows r s)) := by
      intro a ha b hb h
      by_contra ne
      rcases le_total a.pos b.pos with k | k
      · exact hA ha hb ne ⟨h, k⟩
      · exact hA hb ha (Ne.symm ne) ⟨h.symm, k⟩
    have := Finset.card_le_card_of_injOn Rows.row (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      this
    simpa using this

theorem omega_antichain (A : Set ℕ) (k : ℕ) (h0 : ∀ a ∈ A, a ≠ 0)
    (h : ∀ a ∈ A, cardFactors a = k) : IsAntichain (· ∣ ·) A := by
  intro a ha b hb ne hab
  have := omega_lt (h0 b hb) hab ne
  rw [h a ha, h b hb] at this
  omega

/-- A chain of `Ω d + 1` divisors of `d`, and none longer. -/
theorem divisor_height : ∀ d : ℕ, d ≠ 0 →
    IsGreatest {m | ∃ C : Finset ℕ, IsChain (· ∣ ·) (C : Set ℕ) ∧ (∀ c ∈ C, c ∣ d) ∧ C.card = m}
      (cardFactors d + 1) := by
  intro d d0
  constructor
  swap
  · rintro m ⟨C, hC, hd, rfl⟩
    have : Set.InjOn (fun a => cardFactors a) (C : Set ℕ) := by
      intro a ha b hb e
      by_contra ne
      have nz : ∀ c ∈ C, c ≠ 0 := fun c hc => ne_zero_of_dvd_ne_zero d0 (hd c hc)
      rcases hC ha hb ne with h | h
      · exact absurd (omega_lt (nz b hb) h ne) (by simp only at e; omega)
      · exact absurd (omega_lt (nz a ha) h (Ne.symm ne)) (by simp only at e; omega)
    have := Finset.card_le_card_of_injOn (fun a => cardFactors a)
      (t := Finset.range (cardFactors d + 1)) (fun a ha => by
        rw [Finset.coe_range, Set.mem_Iio]
        rcases eq_or_ne a d with rfl | ne
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (omega_lt d0 (hd a ha) ne)) this
    simpa using this
  · induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases eq_or_ne d 1 with rfl | d1
      · exact ⟨{1}, by simp [IsChain], by simp, by simp⟩
      have hp := Nat.minFac_prime d1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd d
      have m0 : m ≠ 0 := fun h => d0 (by rw [hm, h, mul_zero])
      have md : m ∣ d := ⟨d.minFac, by rw [mul_comm]; exact hm⟩
      have lt : m < d := by
        have := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero m0) hp.one_lt
        omega
      obtain ⟨C, hC, hd, hc⟩ := ih m lt m0
      have nd : d ∉ C := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) (hd d h)) (by omega)
      refine ⟨insert d C, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact hC.insert fun b hb _ => Or.inr ((hd b hb).trans md)
      · intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact dvd_rfl
        · exact (hd c hc).trans md
      · have : cardFactors d = cardFactors m + 1 := by
          conv_lhs => rw [hm]
          rw [cardFactors_mul hp.ne_zero m0, cardFactors_apply_prime hp, add_comm]
        rw [Finset.card_insert_of_notMem nd, hc, this]

/-- Every maximal chain of divisors of `n` has `Ω n + 1` elements. -/
theorem maximal_divisor_chain : ∀ n : ℕ, n ≠ 0 → ∀ C : Finset ℕ,
    IsChain (· ∣ ·) (C : Set ℕ) → (∀ c ∈ C, c ∣ n) →
    (∀ d, d ∣ n → (∀ c ∈ C, d ∣ c ∨ c ∣ d) → d ∈ C) → C.card = cardFactors n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro n0 C hC hd mx
    have one : 1 ∈ C := mx 1 (one_dvd _) fun c _ => Or.inl (one_dvd _)
    have top : n ∈ C := mx n dvd_rfl fun c hc => Or.inr (hd c hc)
    rcases eq_or_ne n 1 with rfl | n1
    · have : C = {1} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨one, fun c hc => Nat.dvd_one.mp (hd c hc)⟩
      simp [this]
    have ne : (C.erase n).Nonempty := ⟨1, Finset.mem_erase.mpr ⟨Ne.symm n1, one⟩⟩
    set m := (C.erase n).max' ne with hm
    have mm : m ∈ C.erase n := Finset.max'_mem _ _
    obtain ⟨mn, mC⟩ := Finset.mem_erase.mp mm
    have md : m ∣ n := hd m mC
    have m0 : m ≠ 0 := ne_zero_of_dvd_ne_zero n0 md
    have mpos := Nat.pos_of_ne_zero m0
    have under : ∀ c ∈ C.erase n, c ∣ m := by
      intro c hc
      rcases eq_or_ne c m with e | e
      · rw [e]
      rcases hC (Finset.mem_erase.mp hc).2 mC e with h | h
      · exact h
      have c0 : c ≠ 0 := ne_zero_of_dvd_ne_zero n0 (hd c (Finset.mem_erase.mp hc).2)
      have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero c0) h
      have h2 : c ≤ m := Finset.le_max' _ _ hc
      exact absurd (le_antisymm h2 h1) e
    obtain ⟨k, hk⟩ := md
    have k1 : k ≠ 1 := fun h => mn (by rw [hk, h, mul_one])
    have hp := Nat.minFac_prime k1
    have pd : k.minFac * m ∣ n := by
      rw [hk, mul_comm m]
      exact mul_dvd_mul_right (Nat.minFac_dvd k) m
    have pC : k.minFac * m ∈ C := by
      refine mx _ pd fun c hc => ?_
      rcases eq_or_ne c n with e | cn
      · exact Or.inl (e.symm ▸ pd)
      · exact Or.inr ((under c (Finset.mem_erase.mpr ⟨cn, hc⟩)).trans (dvd_mul_left _ _))
    have eqn : k.minFac * m = n := by
      by_contra h
      have h1 : k.minFac * m ≤ m := Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨h, pC⟩)
      have h2 := lt_mul_of_one_lt_left mpos hp.one_lt
      omega
    have lt : m < n := by
      have := lt_mul_of_one_lt_left mpos hp.one_lt
      omega
    have rc := ih m lt m0 (C.erase n)
      (hC.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))) under fun d dm comp => by
        have dn : d ∣ n := dm.trans ⟨k, hk⟩
        have dC : d ∈ C := by
          refine mx d dn fun c hc => ?_
          rcases eq_or_ne c n with e | cn
          · exact Or.inl (e.symm ▸ dn)
          · exact comp c (Finset.mem_erase.mpr ⟨cn, hc⟩)
        have := Nat.le_of_dvd mpos dm
        exact Finset.mem_erase.mpr ⟨by omega, dC⟩
    rw [Finset.card_erase_of_mem top] at rc
    have om : cardFactors n = cardFactors m + 1 := by
      conv_lhs => rw [← eqn]
      rw [cardFactors_mul hp.ne_zero m0, cardFactors_apply_prime hp, add_comm]
    have := Finset.card_pos.mpr ⟨n, top⟩
    omega

theorem width_two_primes (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q) :
    (∀ A : Finset ℕ, A ⊆ Nat.divisors (p ^ a * q ^ b) → IsAntichain (· ∣ ·) (A : Set ℕ) →
      A.card ≤ min a b + 1) ∧
    IsAntichain (· ∣ ·)
      (((Nat.divisors (p ^ a * q ^ b)).filter fun d => cardFactors d = (a + b) / 2 : Finset ℕ)
        : Set ℕ) ∧
    ((Nat.divisors (p ^ a * q ^ b)).filter fun d => cardFactors d = (a + b) / 2).card
      = min a b + 1 := by
  have n0 : p ^ a * q ^ b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)
  have form : ∀ d, d ∣ p ^ a * q ^ b → ∃ x : ℕ × ℕ, x.1 ≤ a ∧ x.2 ≤ b ∧ d = p ^ x.1 * q ^ x.2 := by
    intro d hd
    obtain ⟨u, w, hu, hw, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hw
    exact ⟨(i, j), hi, hj, rfl⟩
  have upper : ∀ A : Finset ℕ, A ⊆ Nat.divisors (p ^ a * q ^ b) →
      IsAntichain (· ∣ ·) (A : Set ℕ) → A.card ≤ min a b + 1 := by
    intro A hA anti
    choose! f hf using fun d (hd : d ∈ A) => form d (Nat.dvd_of_mem_divisors (hA hd))
    have eq : ∀ d ∈ A, ∀ e ∈ A, d ∣ e → d = e := fun d hd e he h => by
      by_contra ne
      exact anti hd he ne h
    have i1 : Set.InjOn (fun d => (f d).1) (A : Set ℕ) := by
      intro d hd e he h
      simp only at h
      have ed := (hf d hd).2.2
      have ee := (hf e he).2.2
      rcases le_total (f d).2 (f e).2 with k | k
      · refine eq d hd e he ?_
        rw [ed, ee, h]; exact mul_dvd_mul_left _ (pow_dvd_pow _ k)
      · refine (eq e he d hd ?_).symm
        rw [ed, ee, h]; exact mul_dvd_mul_left _ (pow_dvd_pow _ k)
    have i2 : Set.InjOn (fun d => (f d).2) (A : Set ℕ) := by
      intro d hd e he h
      simp only at h
      have ed := (hf d hd).2.2
      have ee := (hf e he).2.2
      rcases le_total (f d).1 (f e).1 with k | k
      · refine eq d hd e he ?_
        rw [ed, ee, h]; exact mul_dvd_mul_right (pow_dvd_pow _ k) _
      · refine (eq e he d hd ?_).symm
        rw [ed, ee, h]; exact mul_dvd_mul_right (pow_dvd_pow _ k) _
    have c1 := Finset.card_le_card_of_injOn (fun d => (f d).1) (t := Finset.range (a + 1))
      (fun d hd => by
        rw [Finset.coe_range, Set.mem_Iio]; exact Nat.lt_succ_of_le (hf d hd).1) i1
    have c2 := Finset.card_le_card_of_injOn (fun d => (f d).2) (t := Finset.range (b + 1))
      (fun d hd => by
        rw [Finset.coe_range, Set.mem_Iio]; exact Nat.lt_succ_of_le (hf d hd).2.1) i2
    rw [Finset.card_range] at c1 c2
    omega
  set L := (Nat.divisors (p ^ a * q ^ b)).filter fun d => cardFactors d = (a + b) / 2 with hL
  have anti : IsAntichain (· ∣ ·) (L : Set ℕ) := by
    refine omega_antichain _ ((a + b) / 2) (fun x hx => ?_) fun x hx => ?_
    · have := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx).1
      exact ne_zero_of_dvd_ne_zero n0 this
    · exact (Finset.mem_filter.mp hx).2
  refine ⟨upper, anti, le_antisymm (upper L (Finset.filter_subset _ _) anti) ?_⟩
  set k := (a + b) / 2 with hk
  let g : ℕ → ℕ := fun t => p ^ (t + (k - b)) * q ^ (k - (t + (k - b)))
  have inj : Set.InjOn g (Finset.range (min a b + 1) : Set ℕ) := by
    intro t _ u _ h
    have := congrArg (fun n => n.factorization p) h
    have qp : q.factorization p = 0 := by
      rw [hq.factorization, Finsupp.single_eq_of_ne pq]
    have val : ∀ i j : ℕ, (p ^ i * q ^ j).factorization p = i := by
      intro i j
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_pow, Finsupp.smul_apply, qp, smul_zero, add_zero]
    simp only [g, val] at this
    omega
  have sub : (Finset.range (min a b + 1)).image g ⊆ L := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at ht
    have h1 : t + (k - b) ≤ a := by omega
    have h2 : k - (t + (k - b)) ≤ b := by omega
    have h3 : t + (k - b) ≤ k := by omega
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (pow_dvd_pow _ h1) (pow_dvd_pow _ h2), n0⟩, ?_⟩
    simp only [g]
    rw [cardFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      cardFactors_apply_prime_pow hp, cardFactors_apply_prime_pow hq]
    omega
  have := Finset.card_le_card sub
  rwa [Finset.card_image_of_injOn inj, Finset.card_range] at this

def layer36 : Fin 5 → Finset ℕ := ![{1}, {2, 3}, {4, 6, 9}, {12, 18}, {36}]

def maxima (S : Finset ℕ) : Finset ℕ := S.filter fun a => ∀ b ∈ S, a ∣ b → a = b

theorem layer36_omega : ∀ i : Fin 5, ∀ d ∈ layer36 i, cardFactors d = i.val := by
  have p2 : cardFactors 2 = 1 := cardFactors_apply_prime Nat.prime_two
  have p3 : cardFactors 3 = 1 := cardFactors_apply_prime Nat.prime_three
  have m : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → cardFactors (a * b) = cardFactors a + cardFactors b :=
    fun a b => cardFactors_mul
  have h4 : cardFactors 4 = 2 := by
    rw [show 4 = 2 * 2 from rfl, m _ _ (by norm_num) (by norm_num), p2]
  have h6 : cardFactors 6 = 2 := omega6
  have h9 : cardFactors 9 = 2 := by
    rw [show 9 = 3 * 3 from rfl, m _ _ (by norm_num) (by norm_num), p3]
  have h12 : cardFactors 12 = 3 := omega12
  have h18 : cardFactors 18 = 3 := by
    rw [show 18 = 6 * 3 from rfl, m _ _ (by norm_num) (by norm_num), h6, p3]
  have h36 : cardFactors 36 = 4 := by
    rw [show 36 = 18 * 2 from rfl, m _ _ (by norm_num) (by norm_num), h18, p2]
  intro i d hd
  fin_cases i <;> simp [layer36] at hd
  · simp [hd]
  · rcases hd with rfl | rfl
    exacts [p2, p3]
  · rcases hd with rfl | rfl | rfl
    exacts [h4, h6, h9]
  · rcases hd with rfl | rfl
    exacts [h12, h18]
  · subst hd
    exact h36

/-- The order on `x, y, z` with only `x < y`, as a relation on `0, 1, 2`. -/
def le3 (a b : Fin 3) : Prop := a = b ∨ (a = 0 ∧ b = 1)

instance : DecidableRel le3 := fun a b => by unfold le3; infer_instance

theorem dilworth (P : Type u) [PartialOrder P] [Finite P] :
    ∃ w, FewestIsWidth (· ≤ ·) (Set.univ : Set P) w := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨A, -, hA, Q, hQ, hc⟩ :=
    Finset.exists_isAntichain_card_eq_card_parts (Finset.univ : Finset P)
  let c : Fin A.card → Finset P := fun i => (Q.parts.equivFin.symm (finCongr hc i)).1
  refine ⟨A.card, fewest_of A (Set.subset_univ _) hA rfl (fun i => (c i : Set P))
    (fun i => hQ _ (Q.parts.equivFin.symm (finCongr hc i)).2) fun x _ => ?_⟩
  obtain ⟨t, ht, hx⟩ := Q.exists_mem (Finset.mem_univ x)
  refine Set.mem_iUnion.mpr ⟨(finCongr hc).symm (Q.parts.equivFin ⟨t, ht⟩), ?_⟩
  simpa [c] using hx

/-- x.grp.order.chains-and-antichains.13.solution -/
theorem ex13 :
    -- (a)
    (Finset.univ.biUnion layer36 = Nat.divisors 36 ∧
      (∀ i j, i ≠ j → Disjoint (layer36 i) (layer36 j)) ∧
      (∀ i, IsAntichain (· ∣ ·) (layer36 i : Set ℕ)) ∧
      (∀ i : Fin 5, ∀ d ∈ layer36 i, cardFactors d = i.val) ∧
      IsChain (· ∣ ·) (({1, 2, 4, 12, 36} : Finset ℕ) : Set ℕ) ∧
      ({1, 2, 4, 12, 36} : Finset ℕ).card = 5 ∧
      (∀ (m : ℕ) (B : Fin m → Set ℕ), (∀ i, IsAntichain (· ∣ ·) (B i)) →
        ↑(Nat.divisors 36) ⊆ ⋃ i, B i → 5 ≤ m)) ∧
    (∀ d : ℕ, d ≠ 0 → IsGreatest
      {m | ∃ C : Finset ℕ, IsChain (· ∣ ·) (C : Set ℕ) ∧ (∀ c ∈ C, c ∣ d) ∧ C.card = m}
      (cardFactors d + 1)) ∧
    -- (b)
    (∀ (P : Type u) [PartialOrder P] [Finite P] (r s : ℕ), 1 ≤ r → 1 ≤ s → r * s < Nat.card P →
      (∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ r < C.card) ∨
      ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ s < A.card) ∧
    (∀ r s : ℕ, ∃ (Q : Type) (_ : PartialOrder Q) (_ : Finite Q),
      Nat.card Q = r * s ∧ (∀ C : Finset Q, IsChain (· ≤ ·) (C : Set Q) → C.card ≤ r) ∧
      ∀ A : Finset Q, IsAntichain (· ≤ ·) (A : Set Q) → A.card ≤ s) ∧
    -- (c)
    (∀ (P : Type u) [PartialOrder P] (m : ℕ) (A : Finset P) (C : Fin m → Set P),
      IsAntichain (· ≤ ·) (A : Set P) → (∀ i, IsChain (· ≤ ·) (C i)) →
      (∀ a ∈ A, ∃ i, a ∈ C i) → A.card ≤ m) ∧
    (∀ (P : Type u) [PartialOrder P] [Finite P],
      ∃ w, FewestIsWidth (· ≤ ·) (Set.univ : Set P) w) ∧
    FewestIsWidth (· ∣ ·) (↑(Nat.divisors 30) : Set ℕ) 3 ∧
    FewestIsWidth (· ≤ ·) (Set.univ : Set (Subgroup V4)) 3 ∧
    FewestIsWidth (· ≤ ·) (Set.univ : Set (Subgroup D4)) 5 ∧
    FewestIsWidth (· ≤ ·) (Set.univ : Set (Subgroup E8)) 7 ∧
    (∀ (P : Type u) [PartialOrder P] [Finite P] (r : ℕ),
      (∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = r) →
      (∀ C : Finset P, IsChain (· ≤ ·) (C : Set P) → C.card ≤ r) →
      IsLeast {m | ∃ B : Fin m → Set P, (∀ i, IsAntichain (· ≤ ·) (B i)) ∧
        ⋃ i, B i = Set.univ} r) ∧
    -- further remarks
    (∀ i : Fin 5, layer36 i.rev =
      maxima (Nat.divisors 36 \ (Finset.univ.filter (· < i)).biUnion fun j => layer36 j.rev)) ∧
    (∀ n : ℕ, n ≠ 0 → ∀ C : Finset ℕ, IsChain (· ∣ ·) (C : Set ℕ) → (∀ c ∈ C, c ∣ n) →
      (∀ d, d ∣ n → (∀ c ∈ C, d ∣ c ∨ c ∣ d) → d ∈ C) → C.card = cardFactors n + 1) ∧
    (IsPartialOrder (Fin 3) le3 ∧
      IsAntichain le3 {0, 2} ∧ IsAntichain le3 {1} ∧ IsAntichain le3 {0} ∧
      IsAntichain le3 {1, 2} ∧ (∀ a, le3 1 a → a = 1) ∧ (∀ a, le3 2 a → a = 2) ∧
      ({{0, 2}, {1}} : Finset (Finset (Fin 3))) ≠ {{0}, {1, 2}} ∧
      ∀ (B : Fin 1 → Set (Fin 3)), (∀ i, IsAntichain le3 (B i)) → ⋃ i, B i ≠ Set.univ) ∧
    (∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
      (∀ A : Finset ℕ, A ⊆ Nat.divisors (p ^ a * q ^ b) → IsAntichain (· ∣ ·) (A : Set ℕ) →
        A.card ≤ min a b + 1) ∧
      IsAntichain (· ∣ ·)
        (((Nat.divisors (p ^ a * q ^ b)).filter fun d => cardFactors d = (a + b) / 2 : Finset ℕ)
          : Set ℕ) ∧
      ((Nat.divisors (p ^ a * q ^ b)).filter fun d => cardFactors d = (a + b) / 2).card
        = min a b + 1) := by
  have chain36 : IsChain (· ∣ ·) (({1, 2, 4, 12, 36} : Finset ℕ) : Set ℕ) := by
    have key : ∀ a ∈ ({1, 2, 4, 12, 36} : Finset ℕ), ∀ b ∈ ({1, 2, 4, 12, 36} : Finset ℕ),
        a ∣ b ∨ b ∣ a := by decide
    exact fun a ha b hb _ => key a ha b hb
  have anti36 : ∀ i, IsAntichain (· ∣ ·) (layer36 i : Set ℕ) := by
    intro i a ha b hb ne h
    have key : ∀ i, ∀ a ∈ layer36 i, ∀ b ∈ layer36 i, a ∣ b → a = b := by decide
    exact ne (key i a ha b hb h)
  refine ⟨⟨by decide, by decide, anti36, layer36_omega, chain36, by decide, fun m B hB cov => ?_⟩,
    divisor_height, ?_, rows_sharp, ?_,
    fun P _ _ => dilworth P, fewest_30, fewest_V4, fewest_D4, fewest_E8, ?_, by decide,
    maximal_divisor_chain, ?_, width_two_primes⟩
  · refine antichains_ge_chain _ chain36 B hB fun a ha => Set.mem_iUnion.mp (cov ?_)
    have key : ({1, 2, 4, 12, 36} : Finset ℕ) ⊆ Nat.divisors 36 := by decide
    exact key ha
  · intro P _ _ r s _ _ lt
    by_contra h
    rw [not_or] at h
    exact absurd lt (not_lt.mpr (product_bound P r s
      (fun C hC => not_lt.mp fun c => h.1 ⟨C, hC, c⟩)
      (fun A hA => not_lt.mp fun c => h.2 ⟨A, hA, c⟩)))
  · exact fun P _ m A C hA hC cov => chains_ge_antichain A hA C hC cov
  · rintro P _ _ r ⟨K, hK, hc⟩ hr
    refine ⟨mirsky P r hr, fun m ⟨B, hB, cov⟩ => hc ▸ antichains_ge_chain K hK B hB fun a _ => ?_⟩
    exact Set.mem_iUnion.mp (cov ▸ Set.mem_univ a)
  · have anti : ∀ S : Finset (Fin 3), (∀ a ∈ S, ∀ b ∈ S, le3 a b → a = b) →
        IsAntichain le3 (S : Set (Fin 3)) := fun S h a ha b hb ne k => ne (h a ha b hb k)
    refine ⟨{ refl := fun _ => Or.inl rfl, trans := ?_, antisymm := ?_ }, ?_, ?_, ?_, ?_,
      by unfold le3; decide, by unfold le3; decide, by decide, fun B hB cov => ?_⟩
    · unfold le3; decide
    · unfold le3; decide
    · simpa using anti {0, 2} (by decide)
    · simpa using anti {1} (by decide)
    · simpa using anti {0} (by decide)
    · simpa using anti {1, 2} (by decide)
    · have mem : ∀ a, a ∈ B 0 := fun a => by
        have : a ∈ ⋃ i, B i := cov ▸ Set.mem_univ a
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
        rwa [Subsingleton.elim i 0] at hi
      exact hB 0 (mem 0) (mem 1) (by decide) (Or.inr ⟨rfl, rfl⟩)

/-! ## Exercise 17 -/

inductive P3 | x | y | z
  deriving DecidableEq, Fintype

instance : PartialOrder P3 where
  le a b := a = b ∨ (a = .x ∧ b = .y)
  le_refl _ := Or.inl rfl
  le_trans a b c h k := by
    rcases h with rfl | ⟨rfl, rfl⟩
    · exact k
    · rcases k with rfl | ⟨k, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases k
  le_antisymm a b h k := by
    rcases h with h | ⟨rfl, rfl⟩
    · exact h
    · rcases k with k | ⟨k, _⟩
      · exact k.symm
      · cases k

theorem P3_chains : IsMaxChain (· ≤ ·) ({.x, .y} : Set P3) ∧ IsMaxChain (· ≤ ·) ({.z} : Set P3) := by
  have z : ∀ a : P3, a ≤ .z ∨ .z ≤ a → a = .z := by
    rintro a (h | h)
    · rcases h with h | ⟨_, h⟩
      · exact h
      · cases h
    · rcases h with h | ⟨h, _⟩
      · exact h.symm
      · cases h
  refine ⟨⟨?_, fun t ht sub => ?_⟩, ⟨Set.subsingleton_singleton.isChain, fun t ht sub => ?_⟩⟩
  · rintro a (rfl | rfl) b (rfl | rfl) ne
    · exact absurd rfl ne
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact absurd rfl ne
  · refine Set.Subset.antisymm sub fun a ha => ?_
    cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have hx : P3.x ∈ t := sub (Or.inl rfl)
      have := z .x (ht hx ha (by decide))
      cases this
  · refine Set.Subset.antisymm sub fun a ha => ?_
    rcases eq_or_ne a .z with e | ne
    · exact e
    exact z a (ht ha (sub rfl) ne)

theorem P3_only (C : Set P3) (hC : IsMaxChain (· ≤ ·) C) : C = {.x, .y} ∨ C = {.z} := by
  by_cases hz : P3.z ∈ C
  · refine Or.inr (P3_chains.2.2 hC.1 fun a ha => ?_).symm
    rcases ha with rfl
    exact hz
  · refine Or.inl (hC.2 P3_chains.1.1 fun a ha => ?_)
    cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd ha hz

theorem max_chain_contains_max (P : Type u) [PartialOrder P] [Finite P] (C : Set P)
    (hC : IsMaxChain (· ≤ ·) C) (ne : C.Nonempty) : ∃ m ∈ C, IsMax m := by
  obtain ⟨m, hm⟩ := C.toFinite.exists_maximal ne
  refine ⟨m, hm.1, fun y hy => ?_⟩
  have chain : IsChain (· ≤ ·) (insert y C) := by
    refine hC.1.insert fun b hb _ => Or.inr ?_
    rcases eq_or_ne b m with rfl | bm
    · exact hy
    rcases hC.1 hb hm.1 bm with h | h
    · exact h.trans hy
    · exact (hm.2 hb h).trans hy
  have : y ∈ C := by
    rw [hC.2 chain (Set.subset_insert _ _)]
    exact Set.mem_insert _ _
  exact hm.2 this hy

theorem in_max_chain (P : Type u) [PartialOrder P] [Finite P] (C : Set P)
    (hC : IsChain (· ≤ ·) C) : ∃ D, C ⊆ D ∧ IsMaxChain (· ≤ ·) D := by
  obtain ⟨D, hCD, hD⟩ := (Set.toFinite {D : Set P | IsChain (· ≤ ·) D}).exists_le_maximal
    (a := C) hC
  exact ⟨D, hCD, hD.1, fun t ht sub => Set.Subset.antisymm sub (hD.2 ht sub)⟩

theorem in_max_antichain (P : Type u) [PartialOrder P] [Finite P] (A : Set P)
    (hA : IsAntichain (· ≤ ·) A) : ∃ B, A ⊆ B ∧ IsMaxAntichain (· ≤ ·) B := by
  obtain ⟨B, hAB, hB⟩ := (Set.toFinite {B : Set P | IsAntichain (· ≤ ·) B}).exists_le_maximal
    (a := A) hA
  exact ⟨B, hAB, hB.1, fun t ht sub => Set.Subset.antisymm sub (hB.2 ht sub)⟩

/-- x.grp.order.chains-and-antichains.17.solution -/
theorem ex17 :
    (∀ (P : Type u) [PartialOrder P] (C S : Set P), IsChain (· ≤ ·) C → S ⊆ C → S.Nonempty →
      IsChain (· ≤ ·) S) ∧
    (∀ (P : Type u) [PartialOrder P] [Finite P] (C : Set P), IsChain (· ≤ ·) C → C.Nonempty →
      ∃ D, C ⊆ D ∧ IsMaxChain (· ≤ ·) D) ∧
    (IsMaxChain (· ≤ ·) (Set.univ : Set ℤ) ∧ (∀ m : ℤ, ¬ IsMax m) ∧
      ∀ (P : Type u) [PartialOrder P] [Finite P] (C : Set P), IsMaxChain (· ≤ ·) C → C.Nonempty →
        ∃ m ∈ C, IsMax m) ∧
    (((∀ a b : P3, a < b ↔ a = .x ∧ b = .y) ∧
      IsMaxChain (· ≤ ·) ({.x, .y} : Set P3) ∧ IsMaxChain (· ≤ ·) ({.z} : Set P3) ∧
      (∀ C : Set P3, IsMaxChain (· ≤ ·) C → C = {.x, .y} ∨ C = {.z}) ∧
      ({.x, .y} : Set P3).ncard = 2 ∧ ({.z} : Set P3).ncard = 1) ∧
      (∃ C D : Set (Subgroup (alternatingGroup (Fin 4))),
        IsMaxChain (· ≤ ·) C ∧ IsMaxChain (· ≤ ·) D ∧ C.ncard = 3 ∧ D.ncard = 4) ∧
      ¬ (∀ (G : Type) [Group G] [Finite G], ∀ C D : Set (Subgroup G),
        IsMaxChain (· ≤ ·) C → IsMaxChain (· ≤ ·) D → C.ncard = D.ncard)) ∧
    (∀ (P : Type u) [PartialOrder P] [Finite P] (A : Set P), IsAntichain (· ≤ ·) A →
      ∃ B, A ⊆ B ∧ IsMaxAntichain (· ≤ ·) B) := by
  refine ⟨fun P _ C S hC sub _ => hC.mono sub, fun P _ _ C hC _ => in_max_chain P C hC,
    ⟨⟨fun a _ b _ _ => le_total a b, fun t _ sub => Set.Subset.antisymm sub (Set.subset_univ _)⟩,
      fun m h => ?_, fun P _ _ C hC ne => max_chain_contains_max P C hC ne⟩,
    ⟨⟨fun a b => ?_, P3_chains.1, P3_chains.2, P3_only, Set.ncard_pair (by decide),
      Set.ncard_singleton _⟩,
      ⟨_, _, Arche.Lessons.Sol.L2.B2.maximalChainsOfDifferentLengths.{0}.1.2.1,
        Arche.Lessons.Sol.L2.B2.maximalChainsOfDifferentLengths.{0}.2.1.1,
        Arche.Lessons.Sol.L2.B2.maximalChainsOfDifferentLengths.{0}.1.2.2.1,
        Arche.Lessons.Sol.L2.B2.maximalChainsOfDifferentLengths.{0}.2.1.2.1⟩,
      Arche.Lessons.Sol.L2.B2.maximalChainsOfDifferentLengths.{0}.2.2.2⟩,
    fun P _ _ A hA => in_max_antichain P A hA⟩
  · have := h (show m ≤ m + 1 by omega)
    omega
  · have le : ∀ a b : P3, a ≤ b ↔ a = b ∨ (a = .x ∧ b = .y) := fun _ _ => Iff.rfl
    rw [lt_iff_le_not_ge, le, le]
    revert a b
    decide

end Arche.Lessons.Sol.L2.B12
