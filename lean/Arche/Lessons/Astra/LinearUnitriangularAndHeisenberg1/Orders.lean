import Arche.Lessons.Astra.LinearGlAndSl1.Shared
namespace Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Orders
open Matrix Arche.Lessons.Astra.LinearGlAndSl1.Shared
variable {n p : ℕ} {F : Type*} [Field F]


lemma bounded (N : M n F) (h : IsNilpotent N) : N^n = 0 := by
  obtain ⟨k,hk⟩ := h
  let e := toLinAlgEquiv' (R := F) (n := Fin n)
  have t := Module.End.ker_pow_le_ker_pow_finrank (e N) k
  rw [← map_pow,hk,map_zero,LinearMap.ker_zero,Module.finrank_fin_fun,top_le_iff,
    LinearMap.ker_eq_top] at t
  exact e.injective (by rw [map_pow,map_zero,t])

lemma nil (N : M n F) (h : Uni (1+N)) : N^n = 0 := by
  have step (k : ℕ) (v : Fin n → F) (hv : v ∈ V n F (k+1)) : N *ᵥ v ∈ V n F k := by
    simpa [add_mulVec] using (uni _).mp h k v hv
  have zero (m : ℕ) (v : Fin n → F) (hv : v ∈ V n F m) : N^m *ᵥ v = 0 := by
    induction m generalizing v with
    | zero =>
      rw [pow_zero,one_mulVec]
      exact funext fun i => hv i (Nat.zero_le _)
    | succ m ih =>
      rw [pow_succ,← mulVec_mulVec]
      exact ih _ (step _ _ hv)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec,zero n _ (by intro j hj; omega)]

lemma expansion (N : M n F) (k : ℕ) :
    (1+N)^k = ∑ i ∈ Finset.range (k+1), (↑(k.choose i) : F) • N^i := by
  rw [add_comm,(Commute.one_right N).add_pow]
  simp only [one_pow,mul_one,← nsmul_eq_mul',Nat.cast_smul_eq_nsmul]

lemma cancel (N : M n F) (h : IsNilpotent N) (k : ℕ) (hk : (k : F) ≠ 0)
    (he : (1+N)^k = 1) : N = 0 := by
  classical
  by_contra ne
  have hn : ∃ j : ℕ, N^(j+2) = 0 :=
    ⟨n,pow_eq_zero_of_le (by omega) (bounded N h)⟩
  let j := Nat.find hn
  have hj : N^(j+2) = 0 := Nat.find_spec hn
  have hp : N^(j+1) ≠ 0 := by
    by_cases hz : j = 0
    · simpa [hz] using ne
    intro hh
    apply Nat.find_min hn (show j-1 < j by omega)
    rwa [show j-1+2 = j+1 by omega]
  cases k with
  | zero => simp at hk
  | succ l =>
    rw [expansion,Finset.sum_range_succ',Finset.sum_range_succ',Nat.choose_zero_right,
      Nat.choose_one_right,Nat.cast_one,pow_zero,one_smul,pow_one,add_eq_right] at he
    have m := congrArg (fun A : M n F => A * N^j) he
    rw [Matrix.add_mul,Finset.sum_mul,zero_mul,smul_mul_assoc,← pow_succ'] at m
    have tail (i : ℕ) : N^(i+1+1) * N^j = 0 := by
      rw [← pow_add]; exact pow_eq_zero_of_le (by omega) hj
    simp only [smul_mul_assoc,tail,smul_zero,Finset.sum_const_zero,zero_add] at m
    exact (smul_ne_zero hk hp) m

lemma characteristicZero [CharZero F] (g : GLn n F) (h : IsNilpotent (g.val-1)) (hg : g ≠ 1) :
    orderOf g = 0 := by
  by_contra hn
  have e : (1 + (g.val-1))^orderOf g = 1 := by
    rw [add_comm,sub_add_cancel,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; rfl
  exact hg (Units.ext (sub_eq_zero.mp (cancel _ h _ (by exact_mod_cast hn) e)))

section prime
variable (p) [Fact p.Prime] [CharP F p]

lemma first (N : M n F) : (1+N)^p = 1+N^p := by
  have hp := Fact.out (p := p.Prime)
  rw [expansion,Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_smul]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    rw [(CharP.cast_eq_zero_iff F p _).mpr (hp.dvd_choose_self hi0
      (Finset.mem_range.mp hi)),zero_smul]
  · exact fun h => (h (Finset.mem_range.mpr hp.pos)).elim

lemma powers (g : GLn n F) (k : ℕ) : (g^(p^k)).val = 1+(g.val-1)^(p^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_mul,Units.val_pow_eq_pow_val,ih,first,← pow_mul]

lemma iff_zero (g : GLn n F) (k : ℕ) :
    g^(p^k) = 1 ↔ (g.val-1)^(p^k) = 0 := by
  rw [← Units.val_inj,powers,Units.val_one,add_eq_left]

lemma least (g : GLn n F) (h : IsNilpotent (g.val-1)) :
    orderOf g ∣ p^Nat.clog p n ∧
    ∃ m ≤ Nat.clog p n, orderOf g = p^m ∧ IsLeast {j : ℕ | (g.val-1)^(p^j) = 0} m := by
  have hp := Fact.out (p := p.Prime)
  have hd := orderOf_dvd_of_pow_eq_one ((iff_zero p g (Nat.clog p n)).mpr
    (pow_eq_zero_of_le (Nat.le_pow_clog hp.one_lt _) (bounded _ h)))
  obtain ⟨m,hm,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨hd,m,hm,he,(iff_zero p g m).mp (by rw [← he,pow_orderOf_eq_one]),?_⟩
  intro j hj
  have hdiv := orderOf_dvd_of_pow_eq_one ((iff_zero p g j).mpr hj)
  rw [he] at hdiv
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_dvd (pow_pos hp.pos _) hdiv)
end prime


noncomputable def shift (n : ℕ) (F : Type*) [Field F] : M n F :=
  of fun i j => if i.val + 1 = j.val then 1 else 0

lemma triangular : Uni (1+shift n F) := by
  constructor
  · intro i j h
    simp [shift,ne_of_gt h, show i.val+1 ≠ j.val by omega]
  · intro i; simp [shift]

noncomputable def jordan (n : ℕ) (F : Type*) [Field F] : U n F :=
  ⟨(IsNilpotent.isUnit_one_add (show IsNilpotent (shift n F) from ⟨n,nil _ triangular⟩)).unit,
    triangular⟩

lemma acts (i : ℕ) (h : i < n) :
    (shift n F)^i *ᵥ Pi.single ⟨i,h⟩ 1 = Pi.single ⟨0,by omega⟩ 1 := by
  induction i with
  | zero => rw [pow_zero,one_mulVec]
  | succ i ih =>
    rw [pow_succ,← mulVec_mulVec,mulVec_single_one]
    have e : (shift n F).col ⟨i+1,h⟩ = Pi.single ⟨i,by omega⟩ 1 := by
      ext j
      simp [shift,Pi.single_apply,Fin.ext_iff]
    rw [e]; exact ih _

lemma exact_nil (i : ℕ) : (shift n F)^i = 0 ↔ n ≤ i := by
  constructor
  · intro h
    by_contra! hi
    have hv := acts (F := F) i hi
    rw [h,zero_mulVec] at hv
    simpa using congrFun hv ⟨0,by omega⟩
  · intro h
    exact pow_eq_zero_of_le h (nil _ triangular)

section prime
variable (p) [Fact p.Prime] [CharP F p]

lemma order_jordan : orderOf (jordan n F) = p^Nat.clog p n := by
  have hp := Fact.out (p := p.Prime)
  have eq : (jordan n F).val.val - 1 = shift n F := by
    change 1+shift n F-1 = _; abel
  have h : IsNilpotent ((jordan n F).val.val - 1) := by
    rw [eq]; exact ⟨n,nil _ triangular⟩
  obtain ⟨_,m,hm,ho,hz,_⟩ := least p (jordan n F).val h
  change ((jordan n F).val.val - 1)^(p^m) = 0 at hz
  rw [eq,exact_nil] at hz
  rw [← orderOf_injective (U n F).subtype (U n F).subtype_injective (jordan n F)]
  change orderOf (jordan n F).val = _
  rw [ho,le_antisymm hm ((Nat.clog_le_iff_le_pow hp.one_lt).mpr hz)]

lemma exponent : Monoid.exponent (U n F) = p^Nat.clog p n := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
    intro g
    apply (U n F).subtype_injective
    rw [map_pow,map_one]
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply (least p g.val _).1
    exact ⟨n,nil _ (by rw [add_comm,sub_add_cancel]; exact g.property)⟩
  · rw [← order_jordan (F := F) p]
    exact Monoid.order_dvd_exponent _

lemma precisely (hn : 2 ≤ n) : Monoid.exponent (U n F) = p ↔ n ≤ p := by
  have hp := Fact.out (p := p.Prime)
  have h0 : 1 ≤ Nat.clog p n := by
    by_contra! h
    have h' := Nat.le_pow_clog hp.one_lt n
    rw [show Nat.clog p n = 0 by omega,pow_zero] at h'
    omega
  rw [exponent p]
  constructor
  · intro h
    exact (Nat.le_pow_clog hp.one_lt n).trans_eq h
  · intro h
    have h1 : Nat.clog p n ≤ 1 := (Nat.clog_le_iff_le_pow hp.one_lt).mpr (by simpa)
    rw [le_antisymm h1 h0,pow_one]
end prime

theorem certificate (n : ℕ) (F : Type*) [Field F] :
    (∀ p : ℕ, ∀ [Fact p.Prime] [CharP F p],
      (∀ g : GLn n F, IsNilpotent (g.val-1) →
        (∀ k : ℕ, (g^(p^k)).val = 1+(g.val-1)^(p^k)) ∧
        orderOf g ∣ p^Nat.clog p n ∧
        ∃ m ≤ Nat.clog p n, orderOf g = p^m ∧ IsLeast {j : ℕ | (g.val-1)^(p^j) = 0} m) ∧
      IsLeast {j : ℕ | n ≤ p^j} (Nat.clog p n) ∧
      (jordan n F).val.val = 1+shift n F ∧
      (∀ i : ℕ, (shift n F)^i = 0 ↔ n ≤ i) ∧
      orderOf (jordan n F) = p^Nat.clog p n ∧ Monoid.exponent (U n F) = p^Nat.clog p n ∧
      (2 ≤ n → (Monoid.exponent (U n F) = p ↔ n ≤ p))) ∧
    (∀ g : GLn n F, IsNilpotent (g.val-1) → ∀ k : ℕ, (k : F) ≠ 0 → g^k = 1 → g = 1) ∧
    (∀ [CharZero F], ∀ g : GLn n F, IsNilpotent (g.val-1) → g ≠ 1 → orderOf g = 0) := by
  refine ⟨?_,?_,fun g => characteristicZero g⟩
  · intro p hp hc
    exact ⟨fun g h => ⟨powers p g,least p g h⟩,
      ⟨Nat.le_pow_clog hp.out.one_lt n,fun _ h => (Nat.clog_le_iff_le_pow hp.out.one_lt).mpr h⟩,
      rfl,exact_nil,order_jordan p,exponent p,precisely p⟩
  · intro g h k hk he
    apply Units.ext
    apply sub_eq_zero.mp
    apply cancel _ h k hk
    rw [add_comm,sub_add_cancel,← Units.val_pow_eq_pow_val,he]; rfl

end Arche.Lessons.Astra.LinearUnitriangularAndHeisenberg1.Orders

