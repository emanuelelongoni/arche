import Mathlib

/-!
Certificates for worked solutions of exercises on subgroups of `ℂˣ` and `ℚ`, on the Prüfer groups and
on small non-abelian semidirect products.
-/

namespace Arche.Lessons.Sol.L8.B29

/-! ### Finite subgroups of `ℂˣ` -/

lemma finite_eq_roots (H : Subgroup ℂˣ) [Finite H] :
    have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
    H = rootsOfUnity (Nat.card H) ℂ := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  refine Subgroup.eq_of_le_of_card_ge ?_ ?_
  · intro w hw
    rw [mem_rootsOfUnity]
    exact congrArg Subtype.val (pow_card_eq_one' (G := H) (x := ⟨w, hw⟩))
  · exact le_of_eq (by simpa [Nat.card_eq_fintype_card] using Complex.card_rootsOfUnity (Nat.card H))

/-- x.grp.zoo.rationals-and-pruefer-groups.15.solution -/
theorem finite_subgroups_of_units :
    (∀ (n : ℕ) [NeZero n] (H : Subgroup ℂˣ), Nat.card H = n → H = rootsOfUnity n ℂ ∧ IsCyclic H) ∧
    (∀ K : Subgroup ℂˣ, ¬ Nonempty (K ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  have main : ∀ (n : ℕ) [NeZero n] (H : Subgroup ℂˣ), Nat.card H = n →
      H = rootsOfUnity n ℂ ∧ IsCyclic H := by
    intro n _ H hn
    have : Finite H := Nat.finite_of_card_ne_zero (by rw [hn]; exact NeZero.ne n)
    have e : H = rootsOfUnity n ℂ := by
      subst hn
      exact finite_eq_roots H
    exact ⟨e, by rw [e]; infer_instance⟩
  refine ⟨main, fun K ⟨e⟩ => ?_⟩
  have h4 : Nat.card K = 4 := by
    rw [Nat.card_congr e.toEquiv]; simp
  have hc := (main 4 K h4).2
  have hc' : IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    isCyclic_of_surjective e e.surjective
  have he : Monoid.exponent (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
  rw [IsCyclic.exponent_eq_card] at he
  have h4' : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by simp
  rw [h4'] at he
  exact absurd (Nat.le_of_dvd two_pos he) (by decide)

/-! ### Subgroups of `ℚ` -/

/-- x.grp.zoo.rationals-and-pruefer-groups.16.solution -/
theorem between_subgroup_and_rationals (H : AddSubgroup ℚ) (hH : H ≠ ⊤) :
    (H = ⊥ → H < AddSubgroup.zmultiples (1 : ℚ) ∧ AddSubgroup.zmultiples (1 : ℚ) < ⊤) ∧
    (H ≠ ⊥ → (∃ p : ℕ, p.Prime ∧ ¬ ∀ y ∈ H, ∃ h ∈ H, (p : ℚ) * h = y) ∧
      ∀ p : ℕ, p.Prime → (¬ ∀ y ∈ H, ∃ h ∈ H, (p : ℚ) * h = y) →
        ∃ K : AddSubgroup ℚ, (K : Set ℚ) = (fun h : ℚ => h / p) '' (H : Set ℚ) ∧ H < K ∧ K < ⊤) := by
  refine ⟨fun h0 => ?_, fun h0 => ⟨?_, fun p hp hpH => ?_⟩⟩
  · subst h0
    refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
    · rw [Ne, AddSubgroup.zmultiples_eq_bot]; exact one_ne_zero
    · intro h
      have : (1 / 2 : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) := h ▸ AddSubgroup.mem_top _
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp this
      rw [zsmul_eq_mul, mul_one] at hk
      have : (2 * k : ℤ) = 1 := by
        have : (2 * k : ℚ) = 1 := by rw [hk]; norm_num
        exact_mod_cast this
      omega
  · by_contra hc
    push Not at hc
    have hall : ∀ n : ℕ, n ≠ 0 → ∀ y ∈ H, ∃ h ∈ H, (n : ℚ) * h = y := by
      intro n
      induction n using Nat.recOnMul with
      | zero => intro h; exact absurd rfl h
      | one => intro _ y hy; exact ⟨y, hy, by simp⟩
      | prime p hp => intro _; exact hc p hp
      | mul a b iha ihb =>
        intro hab y hy
        obtain ⟨h1, m1, e1⟩ := iha (left_ne_zero_of_mul hab) y hy
        obtain ⟨h2, m2, e2⟩ := ihb (right_ne_zero_of_mul hab) h1 m1
        exact ⟨h2, m2, by push_cast; rw [mul_assoc, e2, e1]⟩
    obtain ⟨⟨u, hu⟩, hu0⟩ := H.ne_bot_iff_exists_ne_zero.mp h0
    have hu0' : u ≠ 0 := fun h => hu0 (Subtype.ext h)
    -- an integer in `H`
    have hz : (u.num : ℚ) ∈ H := by
      have := H.nsmul_mem hu u.den
      rwa [nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num] at this
    set z : ℤ := u.num with hzdef
    have z0 : z ≠ 0 := Rat.num_ne_zero.mpr hu0'
    apply hH
    rw [eq_top_iff]
    intro x _
    have hb : z.natAbs * x.den ≠ 0 := Nat.mul_ne_zero (by simpa using z0) x.den_ne_zero
    have nz : (z.natAbs : ℚ) ∈ H := by
      rcases Int.natAbs_eq z with s | s
      · have e : (z.natAbs : ℚ) = (z : ℚ) := by
          rw [← Int.cast_natCast (R := ℚ) z.natAbs, ← s]
        rw [e]; exact hz
      · have s' : (z.natAbs : ℤ) = -z := by omega
        have e : (z.natAbs : ℚ) = -(z : ℚ) := by
          rw [← Int.cast_natCast (R := ℚ) z.natAbs, s', Int.cast_neg]
        rw [e]; exact H.neg_mem hz
    obtain ⟨h, hh, e⟩ := hall _ hb _ nz
    have zq : (z.natAbs : ℚ) ≠ 0 := by exact_mod_cast (Int.natAbs_ne_zero.mpr z0)
    have dq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    -- `1 / den` lies in `H`
    have h1 : (1 / x.den : ℚ) ∈ H := by
      have : h = 1 / x.den := by
        rw [Nat.cast_mul] at e
        rw [eq_div_iff dq]
        exact mul_left_cancel₀ zq (by linear_combination e)
      exact this ▸ hh
    have := H.zsmul_mem h1 x.num
    rwa [zsmul_eq_mul, mul_one_div, Rat.num_div_den] at this
  · have pq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    let f : ℚ →+ ℚ := AddMonoidHom.mulRight (p : ℚ)⁻¹
    have memK : ∀ x, x ∈ H.map f ↔ ∃ h ∈ H, h / p = x := by
      intro x
      simp [f, AddSubgroup.mem_map, div_eq_mul_inv]
    have le : H ≤ H.map f := by
      intro h hh
      refine (memK h).mpr ⟨p * h, ?_, by field_simp⟩
      rw [← nsmul_eq_mul]; exact H.nsmul_mem hh p
    refine ⟨H.map f, ?_, lt_of_le_of_ne le ?_, lt_top_iff_ne_top.mpr ?_⟩
    · ext x
      rw [SetLike.mem_coe, memK]; simp
    · intro e
      apply hpH
      intro y hy
      have : y / p ∈ H := by
        rw [e]; exact (memK _).mpr ⟨y, hy, rfl⟩
      exact ⟨y / p, this, by field_simp⟩
    · intro e
      apply hH
      rw [eq_top_iff]
      intro x _
      have : x / p ∈ H.map f := e ▸ AddSubgroup.mem_top _
      obtain ⟨h, hh, eh⟩ := (memK _).mp this
      have : h = x := (div_left_inj' pq).mp eh
      exact this ▸ hh

/-! ### The classification of subgroups of `ℚ` up to isomorphism -/

/-- `d ∈ D_M`: a positive integer whose exponent at each prime `p` is at most `m_p`. -/
def InD (M : ℕ → ℕ∞) (d : ℕ) : Prop := d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (d.factorization p : ℕ∞) ≤ M p

lemma inD_dvd {M d e} (h : InD M d) (he : e ∣ d) : InD M e := by
  have e0 : e ≠ 0 := ne_zero_of_dvd_ne_zero h.1 he
  refine ⟨e0, fun p hp => le_trans ?_ (h.2 p hp)⟩
  exact_mod_cast (Nat.factorization_le_iff_dvd e0 h.1).mpr he p

lemma inD_one (M) : InD M 1 := ⟨one_ne_zero, fun p _ => by simp⟩

lemma inD_lcm {M d e} (h : InD M d) (h' : InD M e) : InD M (Nat.lcm d e) := by
  refine ⟨Nat.lcm_ne_zero h.1 h'.1, fun p hp => ?_⟩
  rw [Nat.factorization_lcm h.1 h'.1, Finsupp.sup_apply]
  rcases le_total (d.factorization p) (e.factorization p) with c | c
  · rw [sup_of_le_right c]; exact h'.2 p hp
  · rw [sup_of_le_left c]; exact h.2 p hp

/-- The set `S_{z,M} = {z a / d : a ∈ ℤ, d ∈ D_M}`. -/
def Sset (z : ℕ) (M : ℕ → ℕ∞) : Set ℚ := {x | ∃ a : ℤ, ∃ d : ℕ, InD M d ∧ x = (z : ℚ) * a / d}

lemma mem_Sset {z : ℕ} (hz : z ≠ 0) (M : ℕ → ℕ∞) (x : ℚ) : x ∈ Sset z M ↔ InD M (x / z).den := by
  have zq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  constructor
  · rintro ⟨a, d, hd, rfl⟩
    have e : (z : ℚ) * a / d / z = Rat.divInt a d := by
      rw [Rat.divInt_eq_div]; push_cast; field_simp
    rw [e]
    refine inD_dvd hd ?_
    exact_mod_cast Rat.den_dvd a d
  · intro h
    refine ⟨(x / z).num, (x / z).den, h, ?_⟩
    rw [mul_div_assoc, Rat.num_div_den]; field_simp

/-- The subgroup `S_{z,M}` of `ℚ`. -/
def S (z : ℕ) (hz : z ≠ 0) (M : ℕ → ℕ∞) : AddSubgroup ℚ where
  carrier := Sset z M
  zero_mem' := ⟨0, 1, inD_one M, by simp⟩
  add_mem' := by
    intro x y hx hy
    rw [mem_Sset hz] at hx hy ⊢
    rw [add_div]
    exact inD_dvd (inD_lcm hx hy) (Rat.add_den_dvd_lcm _ _)
  neg_mem' := by
    intro x hx
    rw [mem_Sset hz] at hx ⊢
    rwa [neg_div, Rat.den_neg_eq_den]

lemma factorization_den (y : ℚ) (p : ℕ) (hp : p.Prime) :
    (y.den.factorization p : ℤ) = max 0 (-padicValRat p y) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, padicValRat_def]
  by_cases h : p ∣ y.den
  · have : ¬ (p : ℤ) ∣ y.num := by
      intro hn
      have h1 : p ∣ y.num.natAbs := Int.natCast_dvd.mp hn
      exact hp.not_dvd_one (y.reduced ▸ Nat.dvd_gcd h1 h)
    rw [padicValInt.eq_zero_of_not_dvd this]; omega
  · rw [padicValNat.eq_zero_of_not_dvd h]; omega

lemma mem_S_iff {z : ℕ} (hz : z ≠ 0) (M : ℕ → ℕ∞) {x : ℚ} (hx : x ≠ 0) :
    x ∈ S z hz M ↔ ∀ p : ℕ, p.Prime → ∀ n : ℕ, M p = n →
      -(n : ℤ) ≤ padicValRat p x - padicValRat p z := by
  have zq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  change x ∈ Sset z M ↔ _
  rw [mem_Sset hz]
  have key : ∀ p : ℕ, p.Prime → (((x / z).den.factorization p : ℕ∞) ≤ M p ↔
      ∀ n : ℕ, M p = n → -(n : ℤ) ≤ padicValRat p x - padicValRat p z) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have h1 := factorization_den (x / z) p hp
    rw [padicValRat.div hx zq] at h1
    cases hM : M p with
    | top => simp
    | coe m =>
      simp only [Nat.cast_le, Nat.cast_inj]
      constructor
      · rintro h n rfl; omega
      · intro h
        have := h m rfl
        omega
  constructor
  · intro h p hp n hn
    exact (key p hp).mp (h.2 p hp) n hn
  · intro h
    exact ⟨Rat.den_ne_zero _, fun p hp => (key p hp).mpr (h p hp)⟩

/-- A homomorphism between subgroups of `ℚ` is multiplication by a rational. -/
lemma hom_is_mul (A B : AddSubgroup ℚ) (f : A →+ B) (u : A) (hu : (u : ℚ) ≠ 0) :
    ∀ x : A, (f x : ℚ) = (f u : ℚ) / u * x := by
  intro x
  set r : ℚ := (x : ℚ) / u with hr
  have e : (r.den : ℤ) • x = r.num • u := by
    apply Subtype.ext
    push_cast
    rw [zsmul_eq_mul, zsmul_eq_mul]
    have h1 := Rat.mul_den_eq_num r
    have h2 : (x : ℚ) = r * u := by rw [hr]; field_simp
    rw [h2, ← h1]; push_cast; ring
  have := congrArg (fun y : B => (y : ℚ)) (congrArg f e)
  simp only [map_zsmul, AddSubgroupClass.coe_zsmul, zsmul_eq_mul] at this
  have dq : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have : (f x : ℚ) = r * f u := by
    rw [← Rat.num_div_den r]
    push_cast at this
    field_simp
    linear_combination this
  rw [this, hr]; ring

lemma val_self_pow (p k : ℕ) (hp : p.Prime) : padicValRat p ((p : ℚ) ^ k) = k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.cast_pow, padicValRat.of_nat, padicValNat.prime_pow]

/-- One direction of the comparison of exponents after scaling by `c`. -/
lemma scaled_bound {z z' : ℕ} (hz : z ≠ 0) (hz' : z' ≠ 0) (M M' : ℕ → ℕ∞) (c : ℚ) (hc : c ≠ 0)
    (h : ∀ x ∈ S z hz M, c * x ∈ S z' hz' M') (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : (k : ℕ∞) ≤ M p)
    (n' : ℕ) (hn' : M' p = n') :
    -(n' : ℤ) ≤ padicValRat p c + padicValRat p z - k - padicValRat p z' := by
  have : Fact p.Prime := ⟨hp⟩
  have zq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have pq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have mem : (z : ℚ) / (p : ℚ) ^ k ∈ S z hz M := by
    change _ ∈ Sset z M
    refine ⟨1, p ^ k, ⟨pow_ne_zero _ hp.ne_zero, fun q hq => ?_⟩, by push_cast; ring⟩
    rw [hp.factorization_pow]
    by_cases e : q = p
    · subst e; simpa using hk
    · simp [Ne.symm e]
  have x0 : (z : ℚ) / (p : ℚ) ^ k ≠ 0 := div_ne_zero zq (pow_ne_zero _ pq)
  have := (mem_S_iff hz' M' (mul_ne_zero hc x0)).mp (h _ mem) p hp n' hn'
  rw [padicValRat.mul hc x0, padicValRat.div zq (pow_ne_zero _ pq), val_self_pow p k hp] at this
  omega

lemma val_prime_zpow (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (t : ℤ) :
    padicValRat p ((q : ℚ) ^ t) = if q = p then t else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.zpow]
  split_ifs with h
  · subst h; rw [padicValRat.self hp.one_lt, mul_one]
  · have : padicValRat p (q : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd, Nat.cast_zero]
      intro d
      exact h ((Nat.prime_dvd_prime_iff_eq hp hq).mp d).symm
    rw [this, mul_zero]

lemma val_prod (p : ℕ) (hp : p.Prime) (F : Finset ℕ) (hF : ∀ q ∈ F, q.Prime) (t : ℕ → ℤ) :
    (∏ q ∈ F, (q : ℚ) ^ t q) ≠ 0 ∧
    padicValRat p (∏ q ∈ F, (q : ℚ) ^ t q) = if p ∈ F then t p else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  induction F using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have haP := hF a (Finset.mem_insert_self _ _)
    obtain ⟨h0, hv⟩ := ih fun q hq => hF q (Finset.mem_insert_of_mem hq)
    have a0 : (a : ℚ) ^ t a ≠ 0 := zpow_ne_zero _ (by exact_mod_cast haP.ne_zero)
    rw [Finset.prod_insert ha]
    refine ⟨mul_ne_zero a0 h0, ?_⟩
    rw [padicValRat.mul a0 h0, hv, val_prime_zpow p a hp haP]
    by_cases e : a = p
    · subst e; simp [ha]
    · simp [e, Ne.symm e]

lemma finite_bad (z z' : ℕ) (hz : z ≠ 0) (hz' : z' ≠ 0) (c : ℚ) (hc : c ≠ 0) :
    {p : ℕ | p.Prime ∧ (padicValRat p z ≠ 0 ∨ padicValRat p z' ≠ 0 ∨ padicValRat p c ≠ 0)}.Finite := by
  have nat : ∀ n : ℕ, n ≠ 0 → {p : ℕ | p.Prime ∧ p ∣ n}.Finite := fun n hn =>
    (Set.finite_le_nat n).subset fun p hp => Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp.2
  have val : ∀ p n : ℕ, padicValRat p n ≠ 0 → p ∣ n := by
    intro p n h
    by_contra d
    exact h (by rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd d, Nat.cast_zero])
  refine ((((nat z hz).union (nat z' hz')).union
    (nat c.num.natAbs (by simpa using hc))).union (nat c.den c.den_ne_zero)).subset ?_
  rintro p ⟨hp, h | h | h⟩
  · exact Or.inl (Or.inl (Or.inl ⟨hp, val p z h⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hp, val p z' h⟩))
  · by_cases d : p ∣ c.den
    · exact Or.inr ⟨hp, d⟩
    by_cases n : p ∣ c.num.natAbs
    · exact Or.inl (Or.inr ⟨hp, n⟩)
    exfalso
    apply h
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd d,
      padicValInt.eq_zero_of_not_dvd (fun k => n (Int.natCast_dvd.mp k))]
    simp

/-- x.grp.zoo.rationals-and-pruefer-groups.17.solution -/
theorem rational_subgroups_iso_iff (z z' : ℕ) (hz : z ≠ 0) (hz' : z' ≠ 0) (M M' : ℕ → ℕ∞)
    (_adm : ∀ p : ℕ, p.Prime → p ∣ z → M p = 0) (_adm' : ∀ p : ℕ, p.Prime → p ∣ z' → M' p = 0) :
    Nonempty (S z hz M ≃+ S z' hz' M') ↔
      (∀ p : ℕ, p.Prime → (M p = ⊤ ↔ M' p = ⊤)) ∧ {p : ℕ | p.Prime ∧ M p ≠ M' p}.Finite := by
  have zq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  constructor
  · rintro ⟨f⟩
    have zmem : (z : ℚ) ∈ S z hz M := ⟨1, 1, inD_one M, by simp⟩
    set u : S z hz M := ⟨z, zmem⟩ with hu
    set c : ℚ := (f u : ℚ) / z with hcdef
    have fx : ∀ x : S z hz M, (f x : ℚ) = c * x :=
      hom_is_mul _ _ f.toAddMonoidHom u zq
    have c0 : c ≠ 0 := by
      intro h
      have : f u = 0 := Subtype.ext (by rw [fx, h, zero_mul]; rfl)
      rw [AddEquiv.map_eq_zero_iff] at this
      exact zq (congrArg Subtype.val this)
    have fwd : ∀ x ∈ S z hz M, c * x ∈ S z' hz' M' := by
      intro x hx
      have := (f ⟨x, hx⟩).2
      rwa [fx] at this
    have bwd : ∀ y ∈ S z' hz' M', c⁻¹ * y ∈ S z hz M := by
      intro y hy
      have e : c * (f.symm ⟨y, hy⟩ : ℚ) = y := by
        rw [← fx, AddEquiv.apply_symm_apply]
      have : c⁻¹ * y = (f.symm ⟨y, hy⟩ : ℚ) := (inv_mul_eq_iff_eq_mul₀ c0).mpr e.symm
      rw [this]; exact (f.symm ⟨y, hy⟩).2
    have top : ∀ (z z' : ℕ) (hz : z ≠ 0) (hz' : z' ≠ 0) (M M' : ℕ → ℕ∞) (c : ℚ), c ≠ 0 →
        (∀ x ∈ S z hz M, c * x ∈ S z' hz' M') → ∀ p : ℕ, p.Prime → M p = ⊤ → M' p = ⊤ := by
      intro z z' hz hz' M M' c c0 h p hp hM
      by_contra hn
      obtain ⟨n', hn'⟩ := WithTop.ne_top_iff_exists.mp hn
      have := scaled_bound hz hz' M M' c c0 h p hp
        ((n' : ℤ) + padicValRat p c + padicValRat p z - padicValRat p z' + 1).toNat
        (by rw [hM]; exact le_top) n' hn'.symm
      omega
    have h1 : ∀ p : ℕ, p.Prime → (M p = ⊤ ↔ M' p = ⊤) := fun p hp =>
      ⟨top z z' hz hz' M M' c c0 fwd p hp, top z' z hz' hz M' M c⁻¹ (inv_ne_zero c0) bwd p hp⟩
    refine ⟨h1, (finite_bad z z' hz hz' c c0).subset ?_⟩
    rintro p ⟨hp, ne⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨hp, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨v1, v2, v3⟩ := hcon
    apply ne
    by_cases t : M p = ⊤
    · rw [t, (h1 p hp).mp t]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp t
    obtain ⟨n', hn'⟩ := WithTop.ne_top_iff_exists.mp (mt (h1 p hp).mpr t)
    have a := scaled_bound hz hz' M M' c c0 fwd p hp n hn.le n' hn'.symm
    have b := scaled_bound hz' hz M' M c⁻¹ (inv_ne_zero c0) bwd p hp n' hn'.le n hn.symm
    rw [padicValRat.inv] at b
    have : n = n' := by omega
    rw [← hn, ← hn', this]
  · rintro ⟨h1, h2⟩
    classical
    let t : ℕ → ℤ := fun p =>
      (padicValRat p z' - ((M' p).toNat : ℤ)) - (padicValRat p z - ((M p).toNat : ℤ))
    have fin : {p : ℕ | p.Prime ∧ M p ≠ ⊤ ∧ t p ≠ 0}.Finite := by
      refine (h2.union (finite_bad z z' hz hz' 1 one_ne_zero)).subset ?_
      rintro p ⟨hp, -, ht⟩
      by_cases e : M p = M' p
      · refine Or.inr ⟨hp, ?_⟩
        by_contra hcon
        push Not at hcon
        apply ht
        simp only [t, e, hcon.1, hcon.2.1]; ring
      · exact Or.inl ⟨hp, e⟩
    set F := fin.toFinset with hF
    have FP : ∀ q ∈ F, q.Prime := fun q hq => (fin.mem_toFinset.mp hq).1
    set c : ℚ := ∏ q ∈ F, (q : ℚ) ^ t q with hc
    have c0 : c ≠ 0 := (val_prod 2 Nat.prime_two F FP t).1
    have vc : ∀ p : ℕ, p.Prime → M p ≠ ⊤ → padicValRat p c = t p := by
      intro p hp hM
      rw [(val_prod p hp F FP t).2]
      split_ifs with h
      · rfl
      · by_contra hne
        exact h (fin.mem_toFinset.mpr ⟨hp, hM, Ne.symm hne⟩)
    have iff : ∀ x : ℚ, x ∈ S z hz M ↔ c * x ∈ S z' hz' M' := by
      intro x
      by_cases x0 : x = 0
      · subst x0; simp [zero_mem]
      rw [mem_S_iff hz M x0, mem_S_iff hz' M' (mul_ne_zero c0 x0)]
      refine forall_congr' fun p => forall_congr' fun hp => ?_
      have : Fact p.Prime := ⟨hp⟩
      by_cases hM : M p = ⊤
      · have hM' := (h1 p hp).mp hM
        simp [hM, hM']
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hM
      obtain ⟨n', hn'⟩ := WithTop.ne_top_iff_exists.mp (mt (h1 p hp).mpr hM)
      have v := vc p hp hM
      have tp : t p = (padicValRat p z' - (n' : ℤ)) - (padicValRat p z - (n : ℤ)) := by
        simp only [t, ← hn, ← hn']; rfl
      rw [← hn, ← hn', padicValRat.mul c0 x0, v, tp]
      constructor
      · intro h m hm
        have e : n' = m := WithTop.coe_inj.mp hm
        have := h n rfl
        omega
      · intro h m hm
        have e : n = m := WithTop.coe_inj.mp hm
        have := h n' rfl
        omega
    refine ⟨{ toFun := fun x => ⟨c * x, (iff x).mp x.2⟩
              invFun := fun y => ⟨c⁻¹ * y, (iff _).mpr (by rw [mul_inv_cancel_left₀ c0]; exact y.2)⟩
              left_inv := fun x => Subtype.ext (inv_mul_cancel_left₀ c0 _)
              right_inv := fun y => Subtype.ext (mul_inv_cancel_left₀ c0 _)
              map_add' := fun x y => Subtype.ext (by
                change c * ((x : ℚ) + y) = c * x + c * y
                ring) }⟩

/-! ### Prüfer groups -/

/-- `ℤ(p^∞)`: the `p`-primary part of `ℚ/ℤ`, written multiplicatively. -/
abbrev P (p : ℕ) [Fact p.Prime] := CommGroup.primaryComponent (Multiplicative (AddCircle (1 : ℚ))) p

/-- `μ_{p^∞}`: the `p`-primary part of `ℂˣ`. -/
abbrev mu (p : ℕ) [Fact p.Prime] := CommGroup.primaryComponent ℂˣ p

def cl (r : ℚ) : Multiplicative (AddCircle (1 : ℚ)) := Multiplicative.ofAdd (r : AddCircle (1 : ℚ))

lemma cl_pow (r : ℚ) (n : ℕ) : cl r ^ n = cl (n * r) := by
  unfold cl
  rw [← ofAdd_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul]

lemma cl_surj (x : Multiplicative (AddCircle (1 : ℚ))) : ∃ r, cl r = x := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
  exact ⟨r, Multiplicative.toAdd.injective hr⟩

lemma orderOf_half : orderOf (cl (1 / 2)) = 2 := by
  have : addOrderOf (((1 : ℚ) / ((2 : ℕ) : ℚ) : ℚ) : AddCircle (1 : ℚ)) = 2 :=
    AddCircle.addOrderOf_period_div two_pos
  unfold cl
  rw [orderOf_ofAdd_eq_addOrderOf]
  simpa using this

lemma P_order (p : ℕ) [Fact p.Prime] (x : P p) : ∃ n, orderOf x = p ^ n := by
  obtain ⟨n, hn⟩ := (CommGroup.mem_primaryComponent_iff_orderOf).mp x.2
  exact ⟨n, by rw [← Subgroup.orderOf_coe]; exact hn⟩

lemma P_divisible (p : ℕ) [Fact p.Prime] (q : ℕ) (hq : q.Prime) (x : P p) :
    ∃ y : P p, y ^ q = x := by
  obtain ⟨n, hn⟩ := P_order p x
  by_cases h : q = p
  · subst h
    obtain ⟨r, hr⟩ := cl_surj x.1
    have e : cl (r / q) ^ q = x.1 := by
      rw [cl_pow, ← hr]
      congr 1
      have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      field_simp
    have m : cl (r / q) ∈ P q := by
      refine CommGroup.mem_primaryComponent.mpr ⟨n + 1, ?_⟩
      rw [pow_succ', pow_mul, e, ← hn, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]
    exact ⟨⟨_, m⟩, Subtype.ext e⟩
  · have c : q.Coprime (orderOf x) := by
      rw [hn]
      exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Fact.out).mpr h)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime c
    exact ⟨x ^ m, by rw [← pow_mul, mul_comm, pow_mul]; exact hm⟩

lemma P_divisible_all (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) (x : P p) :
    ∃ y : P p, y ^ n = x := by
  induction n using Nat.recOnMul generalizing x with
  | zero => exact absurd rfl hn
  | one => exact ⟨x, pow_one x⟩
  | prime q hq => exact P_divisible p q hq x
  | mul a b iha ihb =>
    obtain ⟨y, hy⟩ := iha (left_ne_zero_of_mul hn) x
    obtain ⟨w, hw⟩ := ihb (right_ne_zero_of_mul hn) y
    exact ⟨w, by rw [mul_comm, pow_mul, hw, hy]⟩

lemma mu_cyclic_compare (p : ℕ) [Fact p.Prime] (x y : mu p) :
    x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x := by
  have hp : p.Prime := Fact.out
  have key : ∀ x y : mu p, ∀ m n : ℕ, orderOf (x : ℂˣ) = p ^ m → orderOf (y : ℂˣ) = p ^ n → m ≤ n →
      x ∈ Subgroup.zpowers y := by
    intro x y m n hx hy hmn
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have prim : IsPrimitiveRoot (y : ℂˣ) (p ^ n) := hy ▸ IsPrimitiveRoot.orderOf _
    have prim' : IsPrimitiveRoot ((y : ℂˣ) : ℂ) (p ^ n) := IsPrimitiveRoot.coe_units_iff.mpr prim
    have hx1 : ((x : ℂˣ) : ℂ) ^ (p ^ n) = 1 := by
      have : ((x : ℂˣ)) ^ (p ^ n) = (1 : ℂˣ) :=
        orderOf_dvd_iff_pow_eq_one.mp (by rw [hx]; exact pow_dvd_pow p hmn)
      simpa using congrArg Units.val this
    obtain ⟨i, -, hi⟩ := prim'.eq_pow_of_pow_eq_one hx1
    have e : (y : ℂˣ) ^ i = x := Units.ext (by simpa using hi)
    exact ⟨(i : ℤ), Subtype.ext (by simpa using e)⟩
  obtain ⟨m, hm⟩ := (CommGroup.mem_primaryComponent_iff_orderOf).mp x.2
  obtain ⟨n, hn⟩ := (CommGroup.mem_primaryComponent_iff_orderOf).mp y.2
  rcases le_total m n with h | h
  · exact Or.inl (key x y m n hm hn h)
  · exact Or.inr (key y x n m hn hm h)

/-- x.grp.zoo.rationals-and-pruefer-groups.18.solution -/
theorem pruefer_true_false :
    (¬ Nonempty (P 2 ≃* P 3)) ∧
    ((∀ A B : Subgroup (mu 2), A ≤ B ∨ B ≤ A) ∧
      ∃ m : mu 2, (m : ℂˣ) = -1 ∧ orderOf ((m, 1) : mu 2 × mu 2) = 2 ∧
        orderOf ((1, m) : mu 2 × mu 2) = 2 ∧
        (Subgroup.zpowers ((m, 1) : mu 2 × mu 2) : Set (mu 2 × mu 2)) = {(1, 1), (m, 1)} ∧
        (Subgroup.zpowers ((1, m) : mu 2 × mu 2) : Set (mu 2 × mu 2)) = {(1, 1), (1, m)} ∧
        ¬ Subgroup.zpowers ((m, 1) : mu 2 × mu 2) ≤ Subgroup.zpowers ((1, m) : mu 2 × mu 2) ∧
        ¬ Subgroup.zpowers ((1, m) : mu 2 × mu 2) ≤ Subgroup.zpowers ((m, 1) : mu 2 × mu 2)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (P p)), H ≠ ⊤ → Infinite (P p ⧸ H)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (K : Subgroup (P p)), ¬ Nonempty (K ≃* Multiplicative ℤ)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨e⟩
    have m : cl (1 / 2) ∈ P 2 :=
      (CommGroup.mem_primaryComponent_iff_orderOf).mpr ⟨1, by rw [orderOf_half, pow_one]⟩
    have o : orderOf (e ⟨_, m⟩) = 2 := by
      rw [e.orderOf_eq, ← Subgroup.orderOf_coe]; exact orderOf_half
    obtain ⟨n, hn⟩ := P_order 3 (e ⟨_, m⟩)
    rw [o] at hn
    have : Odd (3 ^ n) := Odd.pow (by decide)
    rw [← hn] at this
    exact absurd this (by decide)
  · intro A B
    by_cases h : A ≤ B
    · exact Or.inl h
    obtain ⟨x, hxA, hxB⟩ := SetLike.not_le_iff_exists.mp h
    refine Or.inr fun y hy => ?_
    rcases mu_cyclic_compare 2 x y with c | c
    · exact absurd (Subgroup.zpowers_le.mpr hy c) hxB
    · exact Subgroup.zpowers_le.mpr hxA c
  · have o : orderOf (-1 : ℂˣ) = 2 := by
      refine orderOf_eq_prime (by simp) ?_
      intro h
      have := congrArg Units.val h
      norm_num at this
    have mm : (-1 : ℂˣ) ∈ mu 2 :=
      (CommGroup.mem_primaryComponent_iff_orderOf).mpr ⟨1, by rw [o, pow_one]⟩
    set m : mu 2 := ⟨-1, mm⟩ with hm
    have om : orderOf m = 2 := by rw [← Subgroup.orderOf_coe]; exact o
    have m1 : m ≠ 1 := by
      intro h; rw [h, orderOf_one] at om; exact absurd om (by decide)
    have o1 : orderOf ((m, 1) : mu 2 × mu 2) = 2 := by
      rw [Prod.orderOf_mk, om, orderOf_one]; rfl
    have o2 : orderOf ((1, m) : mu 2 × mu 2) = 2 := by
      rw [Prod.orderOf_mk, om, orderOf_one]; rfl
    have two : ∀ g : mu 2 × mu 2, orderOf g = 2 → (Subgroup.zpowers g : Set (mu 2 × mu 2)) = {1, g} := by
      intro g hg
      have g2 : g ^ (2 : ℤ) = 1 := by
        have := pow_orderOf_eq_one g
        rw [hg] at this
        exact_mod_cast this
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
        · left; change g ^ (2 * j) = 1; rw [zpow_mul, g2, one_zpow]
        · right; change g ^ (2 * j + 1) = g; rw [zpow_add, zpow_mul, g2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    refine ⟨m, rfl, o1, o2, two _ o1, two _ o2, ?_, ?_⟩
    · intro h
      have := h (Subgroup.mem_zpowers ((m, 1) : mu 2 × mu 2))
      rw [← SetLike.mem_coe, two _ o2] at this
      rcases this with c | c
      · exact m1 (congrArg Prod.fst c)
      · exact m1 (congrArg Prod.fst c)
    · intro h
      have := h (Subgroup.mem_zpowers ((1, m) : mu 2 × mu 2))
      rw [← SetLike.mem_coe, two _ o1] at this
      rcases this with c | c
      · exact m1 (congrArg Prod.snd c)
      · exact m1 (congrArg Prod.snd c)
  · intro p _ H hH
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    apply hH
    rw [eq_top_iff]
    intro x _
    have n0 : Nat.card (P p ⧸ H) ≠ 0 := Nat.card_pos.ne'
    obtain ⟨y, rfl⟩ := P_divisible_all p _ n0 x
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  · intro p _ K ⟨e⟩
    set g := e.symm (Multiplicative.ofAdd 1) with hg
    obtain ⟨n, hn⟩ := P_order p (g : P p)
    have o : orderOf (Multiplicative.ofAdd (1 : ℤ)) = p ^ n := by
      rw [← hn, Subgroup.orderOf_coe, hg, e.symm.orderOf_eq]
    have h1 := pow_orderOf_eq_one (Multiplicative.ofAdd (1 : ℤ))
    rw [o, ← ofAdd_nsmul, ofAdd_eq_one] at h1
    simp at h1
    exact (Fact.out : p.Prime).ne_zero h1.1

/-! ### The map `x ↦ 2x + 3` of `F_5` -/

def f5 : Equiv.Perm (ZMod 5) where
  toFun x := 2 * x + 3
  invFun y := 3 * (y - 3)
  left_inv := by decide
  right_inv := by decide

/-- x.grp.zoo.small-nonabelian-semidirect-products.02.solution -/
theorem affine_map_of_F5 :
    (∀ x : ZMod 5, f5 x = x ↔ x = 2) ∧
    (∀ x, (f5 ^ 2) x = 4 * x + 4) ∧ (∀ x, (f5 ^ 3) x = 3 * x + 1) ∧ f5 ^ 4 = 1 ∧
    orderOf f5 = 4 ∧ orderOf (2 : ZMod 5) = 4 ∧
    (∀ s : ZMod 5, (∀ x, f5 x = 2 * (x - s) + s) ↔ s = 2) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, by decide⟩
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide

/-! ### The Heisenberg group over `F_3` -/

def U (a b c : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, a, c; 0, 1, b; 0, 0, 1]

/-- x.grp.zoo.small-nonabelian-semidirect-products.03.solution -/
theorem heisenberg_computation :
    (∀ a b c a' b' c' : ZMod 3, U a b c * U a' b' c' = U (a + a') (b + b') (c + c' + a * b')) ∧
    U 1 0 2 * U 2 1 0 = U 0 1 0 ∧ U 2 1 0 * U 1 0 2 = U 0 1 2 ∧
    (U 1 0 2)⁻¹ = U 2 0 1 ∧ (U 2 1 0)⁻¹ = U 1 2 2 ∧
    U 1 0 2 * U 2 1 0 * (U 1 0 2)⁻¹ = U 2 1 1 ∧
    U 1 0 2 * U 2 1 0 * (U 1 0 2)⁻¹ * (U 2 1 0)⁻¹ = U 0 0 1 ∧
    U 0 0 (1 * 1 - 2 * 0) = U 0 0 1 ∧
    U 0 0 1 * (U 2 1 0 * U 1 0 2) = U 1 0 2 * U 2 1 0 := by
  have H1 : ∀ a b c a' b' c' : ZMod 3,
      U a b c * U a' b' c' = U (a + a') (b + b') (c + c' + a * b') := by
    intro a b c a' b' c'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have one : U 0 0 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U]
  have i1 : (U 1 0 2)⁻¹ = U 2 0 1 := Matrix.inv_eq_right_inv (by
    rw [H1, ← one]; congr 1)
  have i2 : (U 2 1 0)⁻¹ = U 1 2 2 := Matrix.inv_eq_right_inv (by
    rw [H1, ← one]; congr 1)
  refine ⟨H1, ?_, ?_, i1, i2, ?_, ?_, ?_, ?_⟩
  all_goals (try simp only [i1, i2])
  all_goals decide

/-! ### The group `C_7 ⋊ C_3` -/

def a : Equiv.Perm (ZMod 7) := Equiv.addRight 1

def b : Equiv.Perm (ZMod 7) where
  toFun x := 2 * x
  invFun y := 4 * y
  left_inv := by decide
  right_inv := by decide

def G : Subgroup (Equiv.Perm (ZMod 7)) := Subgroup.closure {a, b}

def A : G := ⟨a, Subgroup.subset_closure (by simp)⟩
def B : G := ⟨b, Subgroup.subset_closure (by simp)⟩

lemma affine (g : Equiv.Perm (ZMod 7)) (hg : g ∈ G) :
    ∃ c k : ZMod 7, c ^ 3 = 1 ∧ ∀ x, g x = c * x + k := by
  unfold G at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, 1, by decide, by decide⟩
    · exact ⟨2, 0, by decide, by decide⟩
  | one => exact ⟨1, 0, by decide, by decide⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨c, k, hc, hx⟩ := ihx
    obtain ⟨d, l, hd, hy⟩ := ihy
    refine ⟨c * d, c * l + k, by rw [mul_pow, hc, hd, one_mul], fun z => ?_⟩
    rw [Equiv.Perm.mul_apply, hx, hy]; ring
  | inv x _ ih =>
    obtain ⟨c, k, hc, hx⟩ := ih
    refine ⟨c ^ 2, -(c ^ 2 * k), ?_, fun z => ?_⟩
    · rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hc, one_pow]
    · rw [Equiv.Perm.inv_eq_iff_eq, hx]
      linear_combination (k - z) * hc

lemma cube_cases : ∀ c : ZMod 7, c ^ 3 = 1 → c = 1 ∨ c = 2 ∨ c = 4 := by decide

lemma conj_a (g : G) (c k : ZMod 7) (hg : ∀ x, (g : Equiv.Perm (ZMod 7)) x = c * x + k) (h : G)
    (e : g * A * g⁻¹ = h) : ∀ x, (h : Equiv.Perm (ZMod 7)) x = x + c := by
  intro x
  have e' : g * A = h * g := by rw [← e]; group
  have := congrArg (fun u : G => (u : Equiv.Perm (ZMod 7)) ((g : Equiv.Perm (ZMod 7)).symm x)) e'
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at this
  rw [← this, hg]
  have y := (g : Equiv.Perm (ZMod 7)).apply_symm_apply x
  rw [hg] at y
  change c * ((g : Equiv.Perm (ZMod 7)).symm x + 1) + k = x + c
  linear_combination y

/-- x.grp.zoo.small-nonabelian-semidirect-products.04.solution -/
theorem conjugacy_in_order21 :
    (B * A * B⁻¹ = A ^ 2 ∧ IsConj A (A ^ 2)) ∧
    (¬ IsConj A A⁻¹ ∧ A⁻¹ = A ^ 6 ∧ ∀ h : G, IsConj A h ↔ h = A ∨ h = A ^ 2 ∨ h = A ^ 4) ∧
    ((∀ g ∈ G, ∀ h ∈ G, ∀ c : ZMod 7, (∀ y z, h y - h z = c * (y - z)) →
        ∀ y z, (g * h * g⁻¹) y - (g * h * g⁻¹) z = c * (y - z)) ∧
      (∀ x, b x = 2 * x) ∧ (∀ x, (b ^ 2) x = 4 * x) ∧ ¬ IsConj B (B ^ 2)) := by
  have bab : B * A * B⁻¹ = A ^ 2 := by
    rw [mul_inv_eq_iff_eq_mul]
    exact Subtype.ext (show b * a = a ^ 2 * b by decide)
  have cls : ∀ h : G, IsConj A h ↔ h = A ∨ h = A ^ 2 ∨ h = A ^ 4 := by
    intro h
    constructor
    · intro hc
      obtain ⟨g, hg⟩ := isConj_iff.mp hc
      obtain ⟨c, k, c3, hgx⟩ := affine g g.2
      have := conj_a g c k hgx h hg
      have key : ∀ (u : G) (d : ZMod 7), (∀ x, (u : Equiv.Perm (ZMod 7)) x = x + d) → c = d → h = u := by
        intro u d hu e
        exact Subtype.ext (Equiv.ext fun x => by rw [this, hu, e])
      rcases cube_cases c c3 with e | e | e
      · exact Or.inl (key A 1 (fun _ => rfl) e)
      · exact Or.inr (Or.inl (key (A ^ 2) 2 (show ∀ x, (a ^ 2) x = x + 2 by decide) e))
      · exact Or.inr (Or.inr (key (A ^ 4) 4 (show ∀ x, (a ^ 4) x = x + 4 by decide) e))
    · rintro (rfl | rfl | rfl)
      · exact IsConj.refl _
      · exact isConj_iff.mpr ⟨B, bab⟩
      · refine isConj_iff.mpr ⟨B * B, ?_⟩
        calc B * B * A * (B * B)⁻¹ = B * (B * A * B⁻¹) * B⁻¹ := by group
          _ = (B * A * B⁻¹) ^ 2 := by rw [conj_pow, bab]
          _ = A ^ 4 := by rw [bab, ← pow_mul]
  refine ⟨⟨bab, isConj_iff.mpr ⟨B, bab⟩⟩, ⟨?_, ?_, cls⟩, ?_, fun _ => rfl,
    show ∀ x, (b ^ 2) x = 4 * x by decide, ?_⟩
  · intro hc
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    obtain ⟨c, k, c3, hgx⟩ := affine g g.2
    have := conj_a g c k hgx _ hg 0
    have e : (a⁻¹ : Equiv.Perm (ZMod 7)) 0 = 6 := by decide
    change (a⁻¹ : Equiv.Perm (ZMod 7)) 0 = 0 + c at this
    rw [e, zero_add] at this
    rw [← this] at c3
    exact absurd c3 (by decide)
  · exact Subtype.ext (show a⁻¹ = a ^ 6 by decide)
  · intro g hg h _ c hc y z
    obtain ⟨d, k, d3, hgx⟩ := affine g hg
    simp only [Equiv.Perm.mul_apply]
    rw [hgx, hgx]
    have e : ∀ w, d * (g⁻¹ : Equiv.Perm (ZMod 7)) w + k = w := by
      intro w
      rw [← hgx]; exact g.apply_symm_apply w
    have := hc ((g⁻¹ : Equiv.Perm (ZMod 7)) y) ((g⁻¹ : Equiv.Perm (ZMod 7)) z)
    linear_combination d * this + c * e y - c * e z
  · intro hc
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    obtain ⟨c, k, c3, hgx⟩ := affine g g.2
    have e' : g * B = B ^ 2 * g := by rw [← hg]; group
    have h := fun x => congrArg (fun u : G => (u : Equiv.Perm (ZMod 7)) x) e'
    have l : ∀ x, c * (2 * x) + k = 4 * (c * x + k) := by
      intro x
      have := h x
      simp only [Subgroup.coe_mul, SubmonoidClass.coe_pow, Equiv.Perm.mul_apply] at this
      rw [hgx, show ∀ y, ((B : Equiv.Perm (ZMod 7)) ^ 2) y = 4 * y from
        (show ∀ y, (b ^ 2) y = 4 * y by decide), hgx] at this
      exact this
    have key : ∀ c k : ZMod 7, c ^ 3 = 1 → c * (2 * 0) + k = 4 * (c * 0 + k) →
        c * (2 * 1) + k = 4 * (c * 1 + k) → False := by decide
    exact key c k c3 (l 0) (l 1)

lemma card_G : Nat.card G = 21 := by
  let f : Fin 7 × Fin 3 → G := fun p => A ^ (p.1 : ℕ) * B ^ (p.2 : ℕ)
  have val : ∀ p : Fin 7 × Fin 3, ∀ x, (f p : Equiv.Perm (ZMod 7)) x =
      2 ^ (p.2 : ℕ) * x + ((p.1 : ℕ) : ZMod 7) := by
    change ∀ p : Fin 7 × Fin 3, ∀ x, (a ^ (p.1 : ℕ) * b ^ (p.2 : ℕ)) x =
      2 ^ (p.2 : ℕ) * x + ((p.1 : ℕ) : ZMod 7)
    decide
  have bij : Function.Bijective f := by
    constructor
    · intro p q h
      have h0 : ∀ x : ZMod 7, 2 ^ (p.2 : ℕ) * x + ((p.1 : ℕ) : ZMod 7) =
          2 ^ (q.2 : ℕ) * x + ((q.1 : ℕ) : ZMod 7) := fun x => by
        rw [← val, ← val, h]
      have key : ∀ p q : Fin 7 × Fin 3, (∀ x : ZMod 7, 2 ^ (p.2 : ℕ) * x + ((p.1 : ℕ) : ZMod 7) =
          2 ^ (q.2 : ℕ) * x + ((q.1 : ℕ) : ZMod 7)) → p = q := by decide
      exact key p q h0
    · intro g
      obtain ⟨c, k, c3, hg⟩ := affine g g.2
      have : ∀ c k : ZMod 7, c ^ 3 = 1 → ∃ p : Fin 7 × Fin 3,
          (2 : ZMod 7) ^ (p.2 : ℕ) = c ∧ ((p.1 : ℕ) : ZMod 7) = k := by decide
      obtain ⟨p, h1, h2⟩ := this c k c3
      exact ⟨p, Subtype.ext (Equiv.ext fun x => by rw [val, hg, h1, h2])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  simp

/-- x.grp.zoo.small-nonabelian-semidirect-products.05.solution -/
theorem smallest_nonabelian_odd :
    (Nat.card G = 21 ∧ Odd (Nat.card G) ∧ (∃ x y : G, x * y ≠ y * x) ∧ orderOf (2 : ZMod 7) = 3) ∧
    (∀ (H : Type*) [Group H], Odd (Nat.card H) → Nat.card H < 21 → ∀ x y : H, x * y = y * x) := by
  refine ⟨⟨card_G, by rw [card_G]; decide, ⟨B, A, fun h => ?_⟩, ?_⟩, ?_⟩
  · have := congrArg (fun u : G => (u : Equiv.Perm (ZMod 7)) 0) h
    exact absurd this (show (b * a) 0 ≠ (a * b) 0 by decide)
  · exact orderOf_eq_prime (by decide) (by decide)
  · intro H _ hodd hlt x y
    have : Finite H := Nat.finite_of_card_ne_zero (fun h => by simp [h] at hodd)
    have prime : ∀ p : ℕ, p.Prime → Nat.card H = p → x * y = y * x := by
      intro p hp h
      have : Fact p.Prime := ⟨hp⟩
      have := isCyclic_of_prime_card h
      letI := IsCyclic.commGroup (α := H)
      exact mul_comm x y
    obtain ⟨m, hm⟩ := hodd
    have : m < 10 := by omega
    interval_cases m
    · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hm).1
      exact Subsingleton.elim _ _
    · exact prime 3 (by norm_num) hm
    · exact prime 5 (by norm_num) hm
    · exact prime 7 (by norm_num) hm
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (G := H) (by rw [hm]; norm_num)
      exact this.is_comm.comm x y
    · exact prime 11 (by norm_num) hm
    · exact prime 13 (by norm_num) hm
    · have h15 : Nat.card H = 15 := hm
      have : IsZGroup H := IsZGroup.of_squarefree (by
        rw [h15, show (15 : ℕ) = 3 * 5 from rfl, Nat.squarefree_mul (by norm_num)]
        exact ⟨Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩)
      have normal : ∀ p : ℕ, p.Prime → ∀ Q : Sylow p H, (Q : Subgroup H).Normal := by
        intro p hp Q
        have : Fact p.Prime := ⟨hp⟩
        by_cases e : p ∣ 15
        · have hmod := card_sylow_modEq_one p H
          have h1 : Nat.card (Sylow p H) ∣ 15 :=
            h15 ▸ Q.card_dvd_index.trans (Q : Subgroup H).index_dvd_card
          have one : Nat.card (Sylow p H) = 1 := by
            have le := Nat.le_of_dvd (by norm_num) h1
            have pos : 0 < Nat.card (Sylow p H) := Nat.card_pos
            have : p = 3 ∨ p = 5 := by
              rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 3 * 5 from e) with d | d
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d)
              · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp d)
            rcases this with rfl | rfl <;>
              (unfold Nat.ModEq at hmod
               generalize Nat.card (Sylow _ H) = k at *
               interval_cases k <;> omega)
          have : Subsingleton (Sylow p H) := (Nat.card_eq_one_iff_unique.mp one).1
          exact Sylow.normal_of_subsingleton Q
        · have : (Q : Subgroup H) = ⊥ := by
            rw [← Subgroup.card_eq_one]
            obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup'
            cases k with
            | zero => simpa using hk
            | succ k =>
              exfalso
              apply e
              rw [← h15]
              exact (dvd_pow_self p k.succ_ne_zero).trans
                (hk ▸ (Q : Subgroup H).card_subgroup_dvd_card)
          rw [this]; infer_instance
      have nil : Group.IsNilpotent H :=
        ((Group.isNilpotent_of_finite_tfae (G := H)).out 1 4).mpr
          (fun p (hp : Fact p.Prime) Q => normal p hp.out Q)
      have := nil
      have : IsCyclic H := inferInstance
      letI := IsCyclic.commGroup (α := H)
      exact mul_comm x y
    · exact prime 17 (by norm_num) hm
    · exact prime 19 (by norm_num) hm

end Arche.Lessons.Sol.L8.B29
