import Arche.Lessons.PGroups.CyclicIndexModels
import Arche.Lessons.Nilpotent.DihedralLowerSeries
import Arche.Lessons.Nilpotent.SharpClassBound

namespace Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Families
open Subgroup PGroups.CyclicIndexNormalForm PGroups.CyclicIndexModels
open Nilpotent.DihedralLowerSeries Nilpotent.CommutatorsOfSeriesTerms
variable {n : ℕ} {G : Type*} [Group G] {x y : G} {r s : ℤ}

lemma outside (hn : 3 ≤ n) (card : Nat.card G = 2 ^ n) (h : IsPair 2 n x y r s) :
    ∀ g : G, g ∉ zpowers x ↔ ∃ c : ℕ, c < 2 ^ (n - 1) ∧ g = x ^ c * y := by
  intro g
  constructor
  · intro hg
    obtain ⟨⟨a,b⟩,⟨ha,hb,e⟩,_⟩ := existsUnique_form (by omega) card h g
    dsimp only at ha hb e
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · simp only [pow_zero,mul_one] at e
      exact (hg (e ▸ pow_mem (mem_zpowers x) _)).elim
    · exact ⟨a,ha,by simpa using e⟩
  · rintro ⟨c,_,rfl⟩
    simpa using (shift h c).out

lemma noOne (h : IsPair 2 n x y r s) (c : ℕ) : x ^ c * y ≠ 1 := by
  have hn : x ^ c * y ∉ zpowers x := by simpa using (shift h c).out
  exact fun e => hn (e ▸ one_mem _)

lemma square (h : IsPair 2 n x y r s) (c : ℕ) :
    (x ^ c * y)^2 = x ^ ((c:ℤ)*(1+r)+s) := by
  simpa [Finset.sum_range_succ] using (shift h c).pow

lemma half (hn : 3 ≤ n) (h : IsPair 2 n x y r s) : orderOf (x ^ 2 ^ (n-2)) = 2 := by
  rw [orderOf_pow' _ (by positivity),h.order,Nat.gcd_eq_right (pow_dvd_pow 2 (by omega)),
    Nat.pow_div (by omega) two_pos, show n-1-(n-2) = 1 by omega,pow_one]

lemma twoSet {z : G} (h : orderOf z = 2) : ∀ g : G, g ∈ zpowers z ↔ g = 1 ∨ g = z := by
  classical
  intro g
  have hz : IsOfFinOrder z := orderOf_pos_iff.mp (by omega)
  rw [hz.mem_zpowers_iff_mem_range_orderOf,h]
  rw [show Finset.range 2 = {0,1} by decide]
  simp [eq_comm]

lemma twice (card : Nat.card G = 2 ^ n) {a : G} (ha : a ≠ 1) :
    orderOf a = 2 * orderOf (a ^ 2) := by
  have hd : orderOf a ∣ 2 ^ n := card ▸ (_root_.orderOf_dvd_natCard a)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have : k ≠ 0 := by
    intro e
    simp [e] at hk
    exact ha hk
  have hd2 : 2 ∣ orderOf a := hk.symm ▸ dvd_pow_self 2 this
  rw [orderOf_pow_of_dvd two_ne_zero hd2,Nat.mul_div_cancel' hd2]

lemma centerByOrder (hn : 3 ≤ n) (card : Nat.card G = 2 ^ n) (h : IsPair 2 n x y r s)
    {k : ℕ} (hk : Nat.card (commutator G) = k) (big : 1 < k) :
    center G = zpowers (x ^ k) := by
  have ord := hk
  rw [commutator_eq_zpowers (by omega) card h,Nat.card_zpowers] at ord
  have hr : ¬ r ≡ 1 [ZMOD ((2:ℕ):ℤ) ^ (n-1)] := by
    intro he
    have e : x ^ (r-1) = 1 := by
      rw [zpow_sub, (zpow_eq_iff h.order).mpr he,mul_inv_cancel]
    rw [e,orderOf_one] at ord
    omega
  ext g
  rw [mem_center_iff' (by omega) card h hr,mem_zpowers_iff]
  have key (a : ℤ) : a * (r-1) ≡ 0 [ZMOD ((2:ℕ):ℤ) ^ (n-1)] ↔ (k:ℤ) ∣ a := by
    rw [← ord,orderOf_dvd_iff_zpow_eq_one,← zpow_mul,mul_comm (r-1),← zpow_zero x,
      zpow_eq_iff h.order]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,rfl⟩ := (key a).mp ha
    exact ⟨b,by rw [zpow_mul,zpow_natCast]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨k*b,(key _).mpr (dvd_mul_right ..),by rw [zpow_mul,zpow_natCast]⟩

lemma indexFour (hn : 3 ≤ n) (card : Nat.card G = 2 ^ n)
    {H : Subgroup G} (size : Nat.card H = 2 ^ (n-2)) : H.index = 4 := by
  have e := H.card_mul_index
  rw [size,card,show n = n-2+2 by omega] at e
  simp only [Nat.add_sub_cancel,pow_add] at e
  exact Nat.eq_of_mul_eq_mul_left (by positivity) e

def MaxData (n : ℕ) (x : G) : Prop :=
  SeriesOfMaximalClass n x ∧
  (∀ i : ℕ, ⁅zpowers (x ^ 2 ^ i), (⊤ : Subgroup G)⁆ = zpowers (x ^ 2 ^ (i+1))) ∧
  commutator G = zpowers (x^2) ∧
  Nat.card (commutator G) = 2 ^ (n-2) ∧ Nat.card (G ⧸ commutator G) = 4 ∧
  Nat.card (center G) = 2 ∧ (∀ g : G, g ∈ center G ↔ g = 1 ∨ g = x ^ 2 ^ (n-2))

lemma maxData (hn : 3 ≤ n) (card : Nat.card G = 2 ^ n) (h : IsPair 2 n x y r s)
    (hu : r ≡ 3 [ZMOD 4]) : MaxData n x := by
  have ser := maximal_class (s := y⁻¹) hn card (index_eq_two (by omega) card h.order)
    (by simpa using h.out) (by simpa using h.act : (y⁻¹)⁻¹ * x * y⁻¹ = x ^ r) hu
  have eq : gamma G 2 = commutator G := by rw [gamma_succ (by decide : 1 ≤ 1),gamma_one]; rfl
  have cnt := ser.2.2.1 2 le_rfl (by omega)
  have gen := ser.2.1 2 le_rfl
  rw [eq] at cnt gen
  have cen := centerByOrder hn card h cnt (one_lt_pow₀ (by decide) (by omega))
  have idx := index_eq_two (by omega) card h.order
  have out : y⁻¹ ∉ zpowers x := by simpa using h.out
  have act : (y⁻¹)⁻¹ * x * y⁻¹ = x ^ r := by simpa using h.act
  have term (i : ℕ) : B x r (i+1) = zpowers (x ^ 2 ^ i) := by
    by_cases h0 : i = 0
    · simp [B,h0]
    rw [← gamma_eq idx out act (by omega),ser.2.1 _ (by omega),Nat.add_sub_cancel]
  refine ⟨ser,fun i => ?_,by simpa using gen,cnt,by rw [← index_eq_card,indexFour hn card cnt],?_,?_⟩
  · rw [← term i,commutator_B idx out act (by omega),term]
  · rw [cen,Nat.card_zpowers,half hn h]
  · rw [cen]
    exact twoSet (half hn h)

lemma counts (hn : 3 ≤ n) (card : Nat.card G = 2 ^ n) (h : IsPair 2 n x y r s)
    {H : Type*} [Group H] {a b : H} (cardH : Nat.card H = 2 ^ n) (hH : IsPair 2 n a b r s) :
    Nat.card {g : G // orderOf g = 2} = Nat.card {g : H // orderOf g = 2} := by
  rw [card_involutions (by omega) card h,card_involutions (by omega) cardH hH]

def DihedralData (n : ℕ) (x y : G) : Prop :=
  MaxData n x ∧ Nat.card {g : G // orderOf g = 2} = 2 ^ (n-1) + 1 ∧
  ∀ c : ℕ, (x^c*y)^2 = 1 ∧ orderOf (x^c*y) = 2

def QuaternionData (n : ℕ) (x y : G) : Prop :=
  MaxData n x ∧ Nat.card {g : G // orderOf g = 2} = 1 ∧
  ∀ c : ℕ, (x^c*y)^2 = x ^ 2 ^ (n-2) ∧ orderOf (x^c*y) = 4

def SemiData (n : ℕ) (x y : G) : Prop :=
  MaxData n x ∧ Nat.card {g : G // orderOf g = 2} = 2 ^ (n-2) + 1 ∧
  ∀ c : ℕ, (Even c → (x^c*y)^2 = 1 ∧ orderOf (x^c*y) = 2) ∧
    (Odd c → (x^c*y)^2 = x ^ 2 ^ (n-2) ∧ orderOf (x^c*y) = 4)

def ModData (n : ℕ) (x y : G) : Prop :=
  center G = zpowers (x^2) ∧ Nat.card (center G) = 2 ^ (n-2) ∧ (center G).index = 4 ∧
  Nat.card (commutator G) = 2 ∧ (∀ g : G, g ∈ commutator G ↔ g = 1 ∨ g = x ^ 2 ^ (n-2)) ∧
  Nat.card {g : G // orderOf g = 2} = 3 ∧
  ∀ c : ℕ, (x^c*y)^2 = x ^ (2*c*(1+2^(n-3))) ∧
    (x^c = 1 → orderOf (x^c*y) = 2) ∧ (x^c ≠ 1 → orderOf (x^c*y) = orderOf (x^c))

lemma dihedral (hn : 3 ≤ n) (card : Nat.card G = 2 ^ n) (h : IsPair 2 n x y (-1) 0) :
    DihedralData n x y := by
  refine ⟨maxData hn card h (by decide), (counts hn card h (card_dihedral (by omega))
    (isPair_dihedral n)).trans (involutions_dihedral (by omega)), fun c => ?_⟩
  have e : (x^c*y)^2 = 1 := by simp [square h]
  exact ⟨e,orderOf_eq_prime e (noOne h c)⟩

lemma quaternion (hn : 3 ≤ n) (card : Nat.card G = 2 ^ n) (h : IsPair 2 n x y (-1) (2^(n-2))) :
    QuaternionData n x y := by
  refine ⟨maxData hn card h (by decide), (counts hn card h (card_quaternion (by omega))
    (isPair_quaternion (by omega))).trans (involutions_quaternion (by omega)), fun c => ?_⟩
  have e : (x^c*y)^2 = x ^ 2 ^ (n-2) := by
    rw [square h,add_neg_cancel,mul_zero,zero_add,← zpow_natCast x]
    push_cast
    rfl
  exact ⟨e,by rw [twice card (noOne h c),e,half hn h]⟩

lemma semi (hn : 4 ≤ n) (card : Nat.card G = 2 ^ n) (h : IsPair 2 n x y (-1+2^(n-2)) 0) :
    SemiData n x y := by
  have hu : -1 + (2:ℤ)^(n-2) ≡ 3 [ZMOD 4] := by
    have e : (2:ℤ)^(n-2) = 4 * 2 ^ (n-4) := by
      rw [show n-2 = 2 + (n-4) by omega,pow_add]; norm_num
    exact Int.modEq_iff_dvd.mpr ⟨1-2^(n-4),by rw [e]; ring⟩
  have adm := semidihedral_admissible (by omega : 3 ≤ n)
  refine ⟨maxData (by omega) card h hu, (counts (by omega) card h (card_model (by omega) adm)
    (isPair_model adm)).trans (involutions_semidihedral (by omega)), fun c => ?_⟩
  have e : (x^c*y)^2 = (x ^ 2 ^ (n-2)) ^ c := by
    rw [square h,← pow_mul,← zpow_natCast x (2 ^ (n-2)*c)]
    push_cast
    congr 1
    ring
  have hz := half (by omega) h
  have h2 : (x ^ 2 ^ (n-2)) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hz.dvd
  rw [twice card (noOne h c),e]
  constructor
  · rintro ⟨k,rfl⟩
    simp [← two_mul,pow_mul,h2]
  · rintro ⟨k,rfl⟩
    simp [pow_succ,pow_mul,h2,hz]

lemma modular (hn : 4 ≤ n) (card : Nat.card G = 2 ^ n) (h : IsPair 2 n x y (1+2^(n-2)) 0) :
    ModData n x y := by
  have der : commutator G = zpowers (x ^ 2 ^ (n-2)) := by
    rw [commutator_eq_zpowers (by omega) card h,add_sub_cancel_left,← zpow_natCast x]
    push_cast
    rfl
  have cnt : Nat.card (commutator G) = 2 := by rw [der,Nat.card_zpowers,half (by omega) h]
  have cen := centerByOrder (by omega) card h cnt (by decide)
  have size : Nat.card (center G) = 2 ^ (n-2) := by
    rw [cen,Nat.card_zpowers,orderOf_pow' _ two_ne_zero,h.order,
      Nat.gcd_eq_right (dvd_pow_self 2 (by omega)),show n-1 = n-2+1 by omega,pow_succ]
    simp
  have adm := modular_admissible (p := 2) (by omega : 3 ≤ n)
  refine ⟨cen,size,indexFour (by omega) card size,cnt,by rw [der]; exact twoSet (half (by omega) h),
    (counts (by omega) card h (card_model (by omega) adm) (isPair_model adm)).trans
      (involutions_modular hn),fun c => ?_⟩
  have e : (x^c*y)^2 = x ^ (2*c*(1+2^(n-3))) := by
    rw [square h,← zpow_natCast x (2*c*(1+2^(n-3)))]
    push_cast
    congr 1
    rw [show n-2 = n-3+1 by omega,pow_succ]
    ring
  refine ⟨e,?_,?_⟩
  · intro hc
    rw [twice card (noOne h c),e,mul_comm 2 c,pow_mul,pow_mul,hc]
    simp
  · intro hc
    have cop : Nat.Coprime 2 (1+2^(n-3)) := by
      rw [Nat.coprime_add_iff_left (dvd_pow_self 2 (by omega : n-3 ≠ 0))]
      simp
    have cp : Nat.Coprime (orderOf ((x^c)^2)) (1+2^(n-3)) :=
      (cop.pow_left n).of_dvd_left (card ▸ _root_.orderOf_dvd_natCard _)
    rw [twice card (noOne h c),e,mul_comm 2 c,pow_mul,pow_mul,twice card hc,
      orderOf_pow' _ (by positivity : 1+2^(n-3) ≠ 0),cp.gcd_eq_one,Nat.div_one]

lemma limits (hn : 3 ≤ n) (card : Nat.card G = 2 ^ n) (nab : ¬ IsMulCommutative G) :
    Group.nilpotencyClass G ≤ n-1 ∧ 4 ≤ Nat.card (G ⧸ commutator G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  obtain ⟨hnil, bound⟩ := Nilpotent.SharpClassBound.abelianisation_is_not_cyclic card (by omega)
  have h2 : 2 ≤ Group.nilpotencyClass G := by
    have := mt Group.IsNilpotent.nilpotencyClass_le_one_iff.mp nab
    omega
  have hd := LieRings.MaximalClass.sq_dvd_index (IsPGroup.of_card card) hnil h2
  have eq : LieRings.MaximalClass.γ G 2 = commutator G := by
    change gamma G 2 = _
    rw [gamma_succ (by decide : 1 ≤ 1),gamma_one]; rfl
  rw [eq,index_eq_card] at hd
  exact ⟨bound,Nat.le_of_dvd Nat.card_pos hd⟩

theorem certificate (hn : 3 ≤ n) (card : Nat.card G = 2 ^ n) :
    (¬ IsMulCommutative G → Group.nilpotencyClass G ≤ n-1 ∧ 4 ≤ Nat.card (G ⧸ commutator G)) ∧
    ∀ x y : G,
      (∀ r s : ℤ, IsPair 2 n x y r s →
        ∀ g : G, g ∉ zpowers x ↔ ∃ c : ℕ, c < 2 ^ (n - 1) ∧ g = x ^ c * y) ∧
      (IsPair 2 n x y (-1) 0 → DihedralData n x y) ∧
      (IsPair 2 n x y (-1) (2^(n-2)) → QuaternionData n x y) ∧
      (4 ≤ n → IsPair 2 n x y (-1+2^(n-2)) 0 → SemiData n x y) ∧
      (4 ≤ n → IsPair 2 n x y (1+2^(n-2)) 0 → ModData n x y) :=
  ⟨limits hn card,fun _ _ => ⟨fun _ _ => outside hn card,dihedral hn card,quaternion hn card,
    fun hn4 => semi hn4 card, fun hn4 => modular hn4 card⟩⟩

end Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Families
