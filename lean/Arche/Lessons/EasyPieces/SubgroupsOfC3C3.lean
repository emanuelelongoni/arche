import Mathlib

/-! Certificate of `x.grp.products.goursat.01.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.SubgroupsOfC3C3

abbrev V := ZMod 3 × ZMod 3

def fstProj (L : AddSubgroup V) : AddSubgroup (ZMod 3) :=
  L.map (AddMonoidHom.fst (ZMod 3) (ZMod 3))

def sndProj (L : AddSubgroup V) : AddSubgroup (ZMod 3) :=
  L.map (AddMonoidHom.snd (ZMod 3) (ZMod 3))

def fstAxis (L : AddSubgroup V) : AddSubgroup (ZMod 3) := L.goursatFst
def sndAxis (L : AddSubgroup V) : AddSubgroup (ZMod 3) := L.goursatSnd

def L1 : AddSubgroup V := ⊥
def L2 : AddSubgroup V := (⊤ : AddSubgroup (ZMod 3)).prod ⊥
def L3 : AddSubgroup V := (⊥ : AddSubgroup (ZMod 3)).prod ⊤
def L4 : AddSubgroup V := (AddMonoidHom.id (ZMod 3)).graph
def L5 : AddSubgroup V := (AddEquiv.neg (ZMod 3)).toAddMonoidHom.graph
def L6 : AddSubgroup V := ⊤

def Li : Fin 6 → AddSubgroup V
  | 0 => L1
  | 1 => L2
  | 2 => L3
  | 3 => L4
  | 4 => L5
  | 5 => L6

abbrev quoA (L : AddSubgroup V) : Type :=
  fstProj L ⧸ (fstAxis L).addSubgroupOf (fstProj L)

abbrev quoB (L : AddSubgroup V) : Type :=
  sndProj L ⧸ (sndAxis L).addSubgroupOf (sndProj L)

def IsGoursatMap (L : AddSubgroup V) (e : quoA L ≃+ quoB L) : Prop :=
  ∀ p : L,
    e (QuotientAddGroup.mk' _ ⟨p.1.1, AddSubgroup.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩) =
      QuotientAddGroup.mk' _ ⟨p.1.2, AddSubgroup.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩

def MapIs (L : AddSubgroup V) (φ : ZMod 3 → ZMod 3) : Prop :=
  ∃ e : quoA L ≃+ quoB L, IsGoursatMap L e ∧
    ∀ (a : ZMod 3) (ha : a ∈ fstProj L) (hb : φ a ∈ sndProj L),
      e (QuotientAddGroup.mk' _ ⟨a, ha⟩) = QuotientAddGroup.mk' _ ⟨φ a, hb⟩

/-! Basic membership lemmas for the six listed subgroups. -/

@[simp] lemma mem_L1 (a b : ZMod 3) : (a, b) ∈ L1 ↔ a = 0 ∧ b = 0 := by
  rw [L1, AddSubgroup.mem_bot]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp] lemma mem_L2 (a b : ZMod 3) : (a, b) ∈ L2 ↔ b = 0 := by
  rw [L2, AddSubgroup.mem_prod]
  simp

@[simp] lemma mem_L3 (a b : ZMod 3) : (a, b) ∈ L3 ↔ a = 0 := by
  rw [L3, AddSubgroup.mem_prod]
  simp

@[simp] lemma mem_L4 (a b : ZMod 3) : (a, b) ∈ L4 ↔ a = b := by
  rw [L4, AddMonoidHom.mem_graph]
  simp

@[simp] lemma mem_L5 (a b : ZMod 3) : (a, b) ∈ L5 ↔ a + b = 0 := by
  rw [L5, AddMonoidHom.mem_graph]
  change -a = b ↔ a + b = 0
  exact neg_eq_iff_add_eq_zero

@[simp] lemma mem_L6 (a b : ZMod 3) : (a, b) ∈ L6 ↔ True := by
  simp [L6]

/-! Projections and axis parts. -/

lemma mem_fstProj {L : AddSubgroup V} {a : ZMod 3} :
    a ∈ fstProj L ↔ ∃ b : ZMod 3, (a, b) ∈ L := by
  constructor
  · intro h
    rw [fstProj, AddSubgroup.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x.2, hx⟩
  · rintro ⟨b, hb⟩
    rw [fstProj, AddSubgroup.mem_map]
    exact ⟨(a, b), hb, rfl⟩

lemma mem_sndProj {L : AddSubgroup V} {b : ZMod 3} :
    b ∈ sndProj L ↔ ∃ a : ZMod 3, (a, b) ∈ L := by
  constructor
  · intro h
    rw [sndProj, AddSubgroup.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x.1, hx⟩
  · rintro ⟨a, ha⟩
    rw [sndProj, AddSubgroup.mem_map]
    exact ⟨(a, b), ha, rfl⟩

@[simp] lemma mem_fstAxis {L : AddSubgroup V} {a : ZMod 3} :
    a ∈ fstAxis L ↔ (a, 0) ∈ L := by
  simp [fstAxis]

@[simp] lemma mem_sndAxis {L : AddSubgroup V} {b : ZMod 3} :
    b ∈ sndAxis L ↔ (0, b) ∈ L := by
  simp [sndAxis]

lemma fstProj_L1 : fstProj L1 = ⊥ := by
  ext a
  rw [mem_fstProj]
  simp

lemma sndProj_L1 : sndProj L1 = ⊥ := by
  ext b
  rw [mem_sndProj]
  simp

lemma fstAxis_L1 : fstAxis L1 = ⊥ := by
  ext a
  simp

lemma sndAxis_L1 : sndAxis L1 = ⊥ := by
  ext b
  simp

lemma fstProj_L2 : fstProj L2 = ⊤ := by
  ext a
  rw [mem_fstProj]
  simp

lemma sndProj_L2 : sndProj L2 = ⊥ := by
  ext b
  rw [mem_sndProj]
  simp

lemma fstAxis_L2 : fstAxis L2 = ⊤ := by
  ext a
  simp

lemma sndAxis_L2 : sndAxis L2 = ⊥ := by
  ext b
  simp

lemma fstProj_L3 : fstProj L3 = ⊥ := by
  ext a
  rw [mem_fstProj]
  simp

lemma sndProj_L3 : sndProj L3 = ⊤ := by
  ext b
  rw [mem_sndProj]
  simp

lemma fstAxis_L3 : fstAxis L3 = ⊥ := by
  ext a
  simp

lemma sndAxis_L3 : sndAxis L3 = ⊤ := by
  ext b
  simp

lemma fstProj_L4 : fstProj L4 = ⊤ := by
  ext a
  rw [mem_fstProj]
  simp

lemma sndProj_L4 : sndProj L4 = ⊤ := by
  ext b
  rw [mem_sndProj]
  simp

lemma fstAxis_L4 : fstAxis L4 = ⊥ := by
  ext a
  simp

lemma sndAxis_L4 : sndAxis L4 = ⊥ := by
  ext b
  simpa using (show (0 : ZMod 3) = b ↔ b = 0 from eq_comm)

lemma fstProj_L5 : fstProj L5 = ⊤ := by
  ext a
  rw [mem_fstProj]
  constructor
  · intro _; trivial
  · intro _
    exact ⟨-a, by simp⟩

lemma sndProj_L5 : sndProj L5 = ⊤ := by
  ext b
  rw [mem_sndProj]
  constructor
  · intro _; trivial
  · intro _
    exact ⟨-b, by simp⟩

lemma fstAxis_L5 : fstAxis L5 = ⊥ := by
  ext a
  simp

lemma sndAxis_L5 : sndAxis L5 = ⊥ := by
  ext b
  simp

lemma fstProj_L6 : fstProj L6 = ⊤ := by
  ext a
  rw [mem_fstProj]
  simp

lemma sndProj_L6 : sndProj L6 = ⊤ := by
  ext b
  rw [mem_sndProj]
  simp

lemma fstAxis_L6 : fstAxis L6 = ⊤ := by
  ext a
  simp

lemma sndAxis_L6 : sndAxis L6 = ⊤ := by
  ext b
  simp

/-! Subgroups, sections and quotient orders for `ZMod 3`. -/

lemma subgroups_zmod3 (H : AddSubgroup (ZMod 3)) : H = ⊥ ∨ H = ⊤ := by
  have : Fact (Nat.card (ZMod 3)).Prime := ⟨by rw [Nat.card_zmod]; norm_num⟩
  exact AddSubgroup.eq_bot_or_eq_top_of_prime_card H

lemma sections_zmod3 (A A₀ : AddSubgroup (ZMod 3)) (h : A₀ ≤ A) :
    (A = ⊥ ∧ A₀ = ⊥) ∨ (A = ⊤ ∧ A₀ = ⊥) ∨ (A = ⊤ ∧ A₀ = ⊤) := by
  rcases subgroups_zmod3 A with rfl | rfl
  · exact Or.inl ⟨rfl, le_bot_iff.mp h⟩
  · rcases subgroups_zmod3 A₀ with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

lemma subsingleton_bot_zmod3 : Subsingleton ↥(⊥ : AddSubgroup (ZMod 3)) :=
  ⟨fun x y => Subtype.ext (by
    rw [AddSubgroup.mem_bot.mp x.2, AddSubgroup.mem_bot.mp y.2])⟩

lemma subsingleton_quotient_of_subsingleton_ambient {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) [Subsingleton G] : Subsingleton (G ⧸ H) := by
  rw [QuotientAddGroup.subsingleton_iff]
  exact top_unique fun x _ => by
    rw [show x = 0 from Subsingleton.elim x 0]
    exact H.zero_mem

lemma card_quotient_bot_bot :
    Nat.card ((⊥ : AddSubgroup (ZMod 3)) ⧸ (⊥ : AddSubgroup (ZMod 3)).addSubgroupOf ⊥) = 1 := by
  have hH : (⊥ : AddSubgroup (ZMod 3)).addSubgroupOf (⊥ : AddSubgroup (ZMod 3)) =
      (⊥ : AddSubgroup ↥(⊥ : AddSubgroup (ZMod 3))) := AddSubgroup.bot_addSubgroupOf _
  rw [hH]
  haveI : Subsingleton ↥(⊥ : AddSubgroup (ZMod 3)) := subsingleton_bot_zmod3
  haveI : Subsingleton (↥(⊥ : AddSubgroup (ZMod 3)) ⧸
      (⊥ : AddSubgroup ↥(⊥ : AddSubgroup (ZMod 3)))) :=
    subsingleton_quotient_of_subsingleton_ambient _
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩

lemma card_top_quotient_bot :
    Nat.card ((⊤ : AddSubgroup (ZMod 3)) ⧸ (⊥ : AddSubgroup (ZMod 3)).addSubgroupOf ⊤) = 3 := by
  have hH : (⊥ : AddSubgroup (ZMod 3)).addSubgroupOf (⊤ : AddSubgroup (ZMod 3)) =
      (⊥ : AddSubgroup ↥(⊤ : AddSubgroup (ZMod 3))) := AddSubgroup.bot_addSubgroupOf _
  rw [hH]
  rw [Nat.card_congr (QuotientAddGroup.quotientBot (G := ↥(⊤ : AddSubgroup (ZMod 3)))).toEquiv]
  rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  exact Nat.card_zmod 3

lemma card_top_quotient_top :
    Nat.card ((⊤ : AddSubgroup (ZMod 3)) ⧸ (⊤ : AddSubgroup (ZMod 3)).addSubgroupOf ⊤) = 1 := by
  have hH : (⊤ : AddSubgroup (ZMod 3)).addSubgroupOf (⊤ : AddSubgroup (ZMod 3)) =
      (⊤ : AddSubgroup ↥(⊤ : AddSubgroup (ZMod 3))) := AddSubgroup.top_addSubgroupOf _
  rw [hH]
  haveI : Subsingleton (↥(⊤ : AddSubgroup (ZMod 3)) ⧸
      (⊤ : AddSubgroup ↥(⊤ : AddSubgroup (ZMod 3)))) :=
    QuotientAddGroup.subsingleton_iff.mpr rfl
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩

lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = -1 := by
  have hlt := ZMod.val_lt x
  have hx : ((ZMod.val x : ℕ) : ZMod 3) = x := ZMod.natCast_zmod_val x
  have h0 : ((0 : ℕ) : ZMod 3) = 0 := by norm_num
  have h1 : ((1 : ℕ) : ZMod 3) = 1 := by norm_num
  have h2 : ((2 : ℕ) : ZMod 3) = -1 := by decide
  rcases (show ZMod.val x = 0 ∨ ZMod.val x = 1 ∨ ZMod.val x = 2 by omega) with h | h | h
  · left; rw [← hx, h, h0]
  · right; left; rw [← hx, h, h1]
  · right; right; rw [← hx, h]; exact h2

lemma two_mul_eq_neg_zmod3 (x : ZMod 3) : (2 : ZMod 3) * x = -x := by
  rw [eq_neg_iff_add_eq_zero]
  have h : (2 : ZMod 3) * x + x = (3 : ZMod 3) * x := by ring
  rw [h]
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul]

lemma aut_zmod3 (e : ZMod 3 ≃+ ZMod 3) :
    (∀ x, e x = x) ∨ (∀ x, e x = -x) := by
  have hone : (1 : ZMod 3) ≠ 0 := by decide
  have h1ne : e 1 ≠ 0 := by
    intro h
    apply hone
    exact e.injective (by rw [h, map_zero])
  have h1 : e 1 = 1 ∨ e 1 = -1 := by
    rcases zmod3_cases (e 1) with h | h | h
    · exact absurd h h1ne
    · exact Or.inl h
    · exact Or.inr h
  rcases h1 with h1 | h1
  · left
    intro x
    rcases zmod3_cases x with rfl | rfl | rfl
    · simp
    · exact h1
    · rw [map_neg, h1]
  · right
    intro x
    rcases zmod3_cases x with rfl | rfl | rfl
    · simp
    · exact h1
    · rw [map_neg, h1, neg_neg]

lemma refl_apply_zmod3 (x : ZMod 3) : (AddEquiv.refl (ZMod 3)) x = x := rfl

lemma neg_apply_zmod3 (x : ZMod 3) : (AddEquiv.neg (ZMod 3)) x = -x := rfl

lemma refl_ne_neg_zmod3 :
    (AddEquiv.refl (ZMod 3) : ZMod 3 ≃+ ZMod 3) ≠ AddEquiv.neg (ZMod 3) := by
  intro h
  have h1 : (1 : ZMod 3) = -1 := by
    have := congrArg (fun f : ZMod 3 ≃+ ZMod 3 => f 1) h
    simpa [refl_apply_zmod3, neg_apply_zmod3] using this
  exact (by decide : (1 : ZMod 3) ≠ -1) h1

def addEquivOfSubsingleton {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Subsingleton A] [Subsingleton B] : A ≃+ B where
  toFun := fun _ => 0
  invFun := fun _ => 0
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _
  map_add' := fun _ _ => Subsingleton.elim _ _

lemma subsingleton_quoA_L1 : Subsingleton (quoA L1) := by
  show Subsingleton (fstProj L1 ⧸ (fstAxis L1).addSubgroupOf (fstProj L1))
  rw [fstProj_L1, fstAxis_L1, AddSubgroup.bot_addSubgroupOf]
  haveI : Subsingleton ↥(⊥ : AddSubgroup (ZMod 3)) := subsingleton_bot_zmod3
  exact subsingleton_quotient_of_subsingleton_ambient _

lemma subsingleton_quoB_L1 : Subsingleton (quoB L1) := by
  show Subsingleton (sndProj L1 ⧸ (sndAxis L1).addSubgroupOf (sndProj L1))
  rw [sndProj_L1, sndAxis_L1, AddSubgroup.bot_addSubgroupOf]
  haveI : Subsingleton ↥(⊥ : AddSubgroup (ZMod 3)) := subsingleton_bot_zmod3
  exact subsingleton_quotient_of_subsingleton_ambient _

lemma subsingleton_quoA_L2 : Subsingleton (quoA L2) := by
  show Subsingleton (fstProj L2 ⧸ (fstAxis L2).addSubgroupOf (fstProj L2))
  rw [fstProj_L2, fstAxis_L2, AddSubgroup.top_addSubgroupOf]
  exact QuotientAddGroup.subsingleton_iff.mpr rfl

lemma subsingleton_quoB_L2 : Subsingleton (quoB L2) := by
  show Subsingleton (sndProj L2 ⧸ (sndAxis L2).addSubgroupOf (sndProj L2))
  rw [sndProj_L2, sndAxis_L2, AddSubgroup.bot_addSubgroupOf]
  haveI : Subsingleton ↥(⊥ : AddSubgroup (ZMod 3)) := subsingleton_bot_zmod3
  exact subsingleton_quotient_of_subsingleton_ambient _

lemma subsingleton_quoA_L3 : Subsingleton (quoA L3) := by
  show Subsingleton (fstProj L3 ⧸ (fstAxis L3).addSubgroupOf (fstProj L3))
  rw [fstProj_L3, fstAxis_L3, AddSubgroup.bot_addSubgroupOf]
  haveI : Subsingleton ↥(⊥ : AddSubgroup (ZMod 3)) := subsingleton_bot_zmod3
  exact subsingleton_quotient_of_subsingleton_ambient _

lemma subsingleton_quoB_L3 : Subsingleton (quoB L3) := by
  show Subsingleton (sndProj L3 ⧸ (sndAxis L3).addSubgroupOf (sndProj L3))
  rw [sndProj_L3, sndAxis_L3, AddSubgroup.top_addSubgroupOf]
  exact QuotientAddGroup.subsingleton_iff.mpr rfl

lemma subsingleton_quoA_L6 : Subsingleton (quoA L6) := by
  show Subsingleton (fstProj L6 ⧸ (fstAxis L6).addSubgroupOf (fstProj L6))
  rw [fstProj_L6, fstAxis_L6, AddSubgroup.top_addSubgroupOf]
  exact QuotientAddGroup.subsingleton_iff.mpr rfl

lemma subsingleton_quoB_L6 : Subsingleton (quoB L6) := by
  show Subsingleton (sndProj L6 ⧸ (sndAxis L6).addSubgroupOf (sndProj L6))
  rw [sndProj_L6, sndAxis_L6, AddSubgroup.top_addSubgroupOf]
  exact QuotientAddGroup.subsingleton_iff.mpr rfl

lemma mapIs_of_subsingleton (L : AddSubgroup V) [Subsingleton (quoA L)]
    [Subsingleton (quoB L)] : MapIs L (fun _ => 0) := by
  unfold MapIs IsGoursatMap
  refine ⟨addEquivOfSubsingleton, ?_, ?_⟩
  · intro p
    exact Subsingleton.elim _ _
  · intro a ha hb
    exact Subsingleton.elim _ _

lemma mapIs_L1 : MapIs L1 (fun _ => 0) := by
  haveI := subsingleton_quoA_L1
  haveI := subsingleton_quoB_L1
  exact mapIs_of_subsingleton L1

lemma mapIs_L2 : MapIs L2 (fun _ => 0) := by
  haveI := subsingleton_quoA_L2
  haveI := subsingleton_quoB_L2
  exact mapIs_of_subsingleton L2

lemma mapIs_L3 : MapIs L3 (fun _ => 0) := by
  haveI := subsingleton_quoA_L3
  haveI := subsingleton_quoB_L3
  exact mapIs_of_subsingleton L3

lemma mapIs_L6 : MapIs L6 (fun _ => 0) := by
  haveI := subsingleton_quoA_L6
  haveI := subsingleton_quoB_L6
  exact mapIs_of_subsingleton L6

def quoEquivL4 : quoA L4 ≃+ quoB L4 :=
  QuotientAddGroup.congr
    ((fstAxis L4).addSubgroupOf (fstProj L4))
    ((sndAxis L4).addSubgroupOf (sndProj L4))
    { toFun := fun x => ⟨x.1, by rw [sndProj_L4]; trivial⟩
      invFun := fun y => ⟨y.1, by rw [fstProj_L4]; trivial⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext rfl
      map_add' := fun x y => Subtype.ext rfl }
    (by
      rw [fstAxis_L4, sndAxis_L4, AddSubgroup.bot_addSubgroupOf, AddSubgroup.bot_addSubgroupOf,
        AddSubgroup.map_bot])

lemma mapIs_L4 : MapIs L4 (fun a => a) := by
  refine ⟨quoEquivL4, ?_, ?_⟩
  · intro p
    have hp : p.1.1 = p.1.2 := (mem_L4 p.1.1 p.1.2).mp p.2
    show QuotientAddGroup.mk' _ (⟨p.1.1, by rw [sndProj_L4]; trivial⟩ : ↥(sndProj L4)) =
      QuotientAddGroup.mk' _ ⟨p.1.2, AddSubgroup.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext hp)
  · intro a ha hb
    show QuotientAddGroup.mk' _ (⟨a, by rw [sndProj_L4]; trivial⟩ : ↥(sndProj L4)) =
      QuotientAddGroup.mk' _ ⟨a, hb⟩
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext rfl)

def quoEquivL5 : quoA L5 ≃+ quoB L5 :=
  QuotientAddGroup.congr
    ((fstAxis L5).addSubgroupOf (fstProj L5))
    ((sndAxis L5).addSubgroupOf (sndProj L5))
    { toFun := fun x => ⟨-x.1, by rw [sndProj_L5]; trivial⟩
      invFun := fun y => ⟨-y.1, by rw [fstProj_L5]; trivial⟩
      left_inv := fun x => Subtype.ext (by change -(-x.1) = x.1; abel)
      right_inv := fun y => Subtype.ext (by change -(-y.1) = y.1; abel)
      map_add' := fun x y => Subtype.ext (by change -(x.1 + y.1) = -x.1 + -y.1; abel) }
    (by
      rw [fstAxis_L5, sndAxis_L5, AddSubgroup.bot_addSubgroupOf, AddSubgroup.bot_addSubgroupOf,
        AddSubgroup.map_bot])

lemma mapIs_L5 : MapIs L5 (fun a => -a) := by
  refine ⟨quoEquivL5, ?_, ?_⟩
  · intro p
    have hp : p.1.1 + p.1.2 = 0 := (mem_L5 p.1.1 p.1.2).mp p.2
    have hp' : p.1.2 + p.1.1 = 0 := by rw [add_comm]; exact hp
    have hneg : p.1.2 = -p.1.1 := (eq_neg_iff_add_eq_zero).mpr hp'
    show QuotientAddGroup.mk' _ (⟨-p.1.1, by rw [sndProj_L5]; trivial⟩ : ↥(sndProj L5)) =
      QuotientAddGroup.mk' _ ⟨p.1.2, AddSubgroup.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext hneg.symm)
  · intro a ha hb
    show QuotientAddGroup.mk' _ (⟨-a, by rw [sndProj_L5]; trivial⟩ : ↥(sndProj L5)) =
      QuotientAddGroup.mk' _ ⟨-a, hb⟩
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext rfl)

/-! Classification of the subgroups of `ZMod 3 × ZMod 3` and counting. -/

lemma prod_bot_bot :
    (⊥ : AddSubgroup (ZMod 3)).prod (⊥ : AddSubgroup (ZMod 3)) = ⊥ := by
  ext x
  rcases x with ⟨a, b⟩
  rw [AddSubgroup.mem_prod]
  constructor
  · rintro ⟨h1, h2⟩
    rw [AddSubgroup.mem_bot] at h1 h2 ⊢
    exact Prod.ext h1 h2
  · intro h
    rw [AddSubgroup.mem_bot] at h
    have ha : a = 0 := by simpa using congrArg Prod.fst h
    have hb : b = 0 := by simpa using congrArg Prod.snd h
    exact ⟨AddSubgroup.mem_bot.mpr ha, AddSubgroup.mem_bot.mpr hb⟩

lemma prod_top_top :
    (⊤ : AddSubgroup (ZMod 3)).prod (⊤ : AddSubgroup (ZMod 3)) = ⊤ := by
  ext x
  rw [AddSubgroup.mem_prod]
  simp

lemma eq_prod_snd_of_fstProj_eq_bot (L : AddSubgroup V) (h : fstProj L = ⊥) :
    L = (⊥ : AddSubgroup (ZMod 3)).prod (sndProj L) := by
  ext x
  rcases x with ⟨a, b⟩
  rw [AddSubgroup.mem_prod]
  constructor
  · intro hx
    refine ⟨?_, mem_sndProj.mpr ⟨a, hx⟩⟩
    have ha : a ∈ fstProj L := AddSubgroup.mem_map.mpr ⟨(a, b), hx, rfl⟩
    rw [h] at ha
    exact ha
  · rintro ⟨ha, hb⟩
    have ha0 : a = 0 := AddSubgroup.mem_bot.mp ha
    obtain ⟨a', ha'⟩ := mem_sndProj.mp hb
    have ha'0 : a' = 0 := by
      have hmem : a' ∈ fstProj L := AddSubgroup.mem_map.mpr ⟨(a', b), ha', rfl⟩
      rw [h] at hmem
      exact AddSubgroup.mem_bot.mp hmem
    simpa [ha0, ha'0] using ha'

lemma eq_prod_axes_of_fstAxis_eq_top (L : AddSubgroup V) (h : fstAxis L = ⊤) :
    L = (fstProj L).prod (sndAxis L) := by
  ext x
  rw [AddSubgroup.mem_prod]
  constructor
  · intro hx
    refine ⟨AddSubgroup.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [mem_sndAxis]
    have ha : x.1 ∈ fstAxis L := by rw [h]; trivial
    have h2 : (x.1, 0) ∈ L := (mem_fstAxis).mp ha
    have hsub : x - (x.1, 0) ∈ L := L.sub_mem hx h2
    have hpair : x - (x.1, 0) = (0, x.2) := by
      rcases x with ⟨a, b⟩
      apply Prod.ext <;> simp
    rwa [hpair] at hsub
  · rintro ⟨ha, hb⟩
    have h1 : (x.1, 0) ∈ L := by
      have : x.1 ∈ fstAxis L := by rw [h]; trivial
      exact (mem_fstAxis).mp this
    have h2 : (0, x.2) ∈ L := (mem_sndAxis).mp hb
    have hsum : (x.1, 0) + (0, x.2) = x := by
      rcases x with ⟨a, b⟩
      apply Prod.ext <;> simp
    have hmem := L.add_mem h1 h2
    rwa [hsum] at hmem

lemma subgroup_classification (L : AddSubgroup V) :
    L = L1 ∨ L = L2 ∨ L = L3 ∨ L = L4 ∨ L = L5 ∨ L = L6 := by
  rcases subgroups_zmod3 (fstProj L) with hf | hf
  · have hL := eq_prod_snd_of_fstProj_eq_bot L hf
    rcases subgroups_zmod3 (sndProj L) with hs | hs
    · left
      rw [hL, hs]
      exact prod_bot_bot
    · right; right; left
      rw [hL, hs]
      rfl
  · rcases subgroups_zmod3 (fstAxis L) with hax | hax
    · have hsndProj : sndProj L = ⊤ := by
        rcases subgroups_zmod3 (sndProj L) with h | h
        · exfalso
          have h1 : (1 : ZMod 3) ∈ fstProj L := by rw [hf]; trivial
          obtain ⟨b, hb⟩ := mem_fstProj.mp h1
          have hb0 : b = 0 := by
            have hmem : b ∈ sndProj L := mem_sndProj.mpr ⟨1, hb⟩
            rw [h] at hmem
            exact AddSubgroup.mem_bot.mp hmem
          have h10 : (1, 0) ∈ L := by
            have h' := hb
            rw [hb0] at h'
            exact h'
          have h1ax : (1 : ZMod 3) ∈ fstAxis L := (mem_fstAxis).mpr h10
          rw [hax] at h1ax
          exact (by decide : (1 : ZMod 3) ≠ 0) (AddSubgroup.mem_bot.mp h1ax)
        · exact h
      have hsndAxis : sndAxis L = ⊥ := by
        rcases subgroups_zmod3 (sndAxis L) with h | h
        · exact h
        · exfalso
          have h1 : (1 : ZMod 3) ∈ fstProj L := by rw [hf]; trivial
          obtain ⟨b, hb⟩ := mem_fstProj.mp h1
          have h0b : (0, b) ∈ L := by
            rw [← mem_sndAxis, h]
            trivial
          have h10 : (1, 0) ∈ L := by
            have hsub := L.sub_mem hb h0b
            simpa using hsub
          have h1ax : (1 : ZMod 3) ∈ fstAxis L := (mem_fstAxis).mpr h10
          rw [hax] at h1ax
          exact (by decide : (1 : ZMod 3) ≠ 0) (AddSubgroup.mem_bot.mp h1ax)
      have hfst_surj : Function.Surjective (Prod.fst ∘ L.subtype) := by
        intro a
        have ha : a ∈ fstProj L := by rw [hf]; trivial
        obtain ⟨b, hb⟩ := mem_fstProj.mp ha
        exact ⟨⟨(a, b), hb⟩, rfl⟩
      have hfst_inj : Function.Injective (Prod.fst ∘ L.subtype) := by
        intro p q hpq
        rcases p with ⟨⟨a, b⟩, hp⟩
        rcases q with ⟨⟨c, d⟩, hq⟩
        have hac : a = c := by simpa using hpq
        have hbc : (a, b) - (c, d) ∈ L := L.sub_mem hp hq
        have hpair : (a, b) - (c, d) = (0, b - d) := by
          apply Prod.ext <;> simp [hac]
        have h0bd : (0, b - d) ∈ L := by rwa [hpair] at hbc
        have hbd : b - d ∈ sndAxis L := (mem_sndAxis).mpr h0bd
        rw [hsndAxis] at hbd
        have hbd0 : b - d = 0 := AddSubgroup.mem_bot.mp hbd
        have hbeq : b = d := sub_eq_zero.mp hbd0
        apply Subtype.ext
        apply Prod.ext
        · exact hac
        · exact hbeq
      have hsnd_surj : Function.Surjective (Prod.snd ∘ L.subtype) := by
        intro b
        have hb : b ∈ sndProj L := by rw [hsndProj]; trivial
        obtain ⟨a, ha⟩ := mem_sndProj.mp hb
        exact ⟨⟨(a, b), ha⟩, rfl⟩
      have hsnd_inj : Function.Injective (Prod.snd ∘ L.subtype) := by
        intro p q hpq
        rcases p with ⟨⟨a, b⟩, hp⟩
        rcases q with ⟨⟨c, d⟩, hq⟩
        have hbd : b = d := by simpa using hpq
        have hbc : (a, b) - (c, d) ∈ L := L.sub_mem hp hq
        have hpair : (a, b) - (c, d) = (a - c, 0) := by
          apply Prod.ext <;> simp [hbd]
        have hac0 : (a - c, 0) ∈ L := by rwa [hpair] at hbc
        have hac : a - c ∈ fstAxis L := (mem_fstAxis).mpr hac0
        rw [hax] at hac
        have hac0' : a - c = 0 := AddSubgroup.mem_bot.mp hac
        have hceq : a = c := sub_eq_zero.mp hac0'
        apply Subtype.ext
        apply Prod.ext
        · exact hceq
        · exact hbd
      have hfstB : Function.Bijective (Prod.fst ∘ L.subtype) := ⟨hfst_inj, hfst_surj⟩
      have hsndB : Function.Bijective (Prod.snd ∘ L.subtype) := ⟨hsnd_inj, hsnd_surj⟩
      obtain ⟨e, hL⟩ := AddSubgroup.exists_addEquiv_eq_graph (G := L) hfstB hsndB
      rcases aut_zmod3 e with he | he
      · right; right; right; left
        rw [hL]
        have hhom : e.toAddMonoidHom = AddMonoidHom.id (ZMod 3) := by
          ext x
          exact he x
        rw [hhom]
        rfl
      · right; right; right; right; left
        rw [hL]
        have hhom : e.toAddMonoidHom = (AddEquiv.neg (ZMod 3)).toAddMonoidHom := by
          ext x
          change e x = (AddEquiv.neg (ZMod 3)) x
          rw [neg_apply_zmod3]
          exact he x
        rw [hhom]
        rfl
    · have hL := eq_prod_axes_of_fstAxis_eq_top L hax
      rw [hf] at hL
      rcases subgroups_zmod3 (sndAxis L) with hs | hs
      · right; left
        rw [hL, hs]
        rfl
      · right; right; right; right; right
        rw [hL, hs]
        exact prod_top_top

lemma bot_subgroup_V_subsingleton : Subsingleton ↥(⊥ : AddSubgroup V) :=
  ⟨fun x y => Subtype.ext (by
    have hx : x.1 = 0 := AddSubgroup.mem_bot.mp x.2
    have hy : y.1 = 0 := AddSubgroup.mem_bot.mp y.2
    rw [hx, hy])⟩

lemma card_L1 : Nat.card L1 = 1 := by
  have hsub : Subsingleton ↥L1 := bot_subgroup_V_subsingleton
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨0⟩⟩

def equivL2 : ↥L2 ≃ ZMod 3 where
  toFun := fun p => p.1.1
  invFun := fun a => ⟨(a, 0), by simp⟩
  left_inv := fun p => Subtype.ext (Prod.ext rfl (by
    have h : p.1.2 = 0 := (mem_L2 p.1.1 p.1.2).mp p.2
    exact h.symm))
  right_inv := fun a => rfl

lemma card_L2 : Nat.card L2 = 3 := by
  rw [Nat.card_congr equivL2]
  exact Nat.card_zmod 3

def equivL3 : ↥L3 ≃ ZMod 3 where
  toFun := fun p => p.1.2
  invFun := fun b => ⟨(0, b), by simp⟩
  left_inv := fun p => Subtype.ext (Prod.ext (by
    have h : p.1.1 = 0 := (mem_L3 p.1.1 p.1.2).mp p.2
    exact h.symm) rfl)
  right_inv := fun b => rfl

lemma card_L3 : Nat.card L3 = 3 := by
  rw [Nat.card_congr equivL3]
  exact Nat.card_zmod 3

def equivL4 : ↥L4 ≃ ZMod 3 where
  toFun := fun p => p.1.1
  invFun := fun a => ⟨(a, a), by simp⟩
  left_inv := fun p => Subtype.ext (Prod.ext rfl (by
    have h : p.1.1 = p.1.2 := (mem_L4 p.1.1 p.1.2).mp p.2
    exact h))
  right_inv := fun a => rfl

lemma card_L4 : Nat.card L4 = 3 := by
  rw [Nat.card_congr equivL4]
  exact Nat.card_zmod 3

def equivL5 : ↥L5 ≃ ZMod 3 where
  toFun := fun p => p.1.1
  invFun := fun a => ⟨(a, -a), by
    rw [mem_L5]
    abel⟩
  left_inv := fun p => Subtype.ext (Prod.ext rfl (by
    have h : p.1.1 + p.1.2 = 0 := (mem_L5 p.1.1 p.1.2).mp p.2
    have h' : p.1.2 + p.1.1 = 0 := by rw [add_comm]; exact h
    exact (eq_neg_iff_add_eq_zero.mpr h').symm))
  right_inv := fun a => rfl

lemma card_L5 : Nat.card L5 = 3 := by
  rw [Nat.card_congr equivL5]
  exact Nat.card_zmod 3

lemma card_L6 : Nat.card L6 = 9 := by
  have h1 : Nat.card L6 = Nat.card V :=
    Nat.card_congr (AddSubgroup.topEquiv : ↥(⊤ : AddSubgroup V) ≃+ V).toEquiv
  rw [h1]
  change Nat.card (ZMod 3 × ZMod 3) = 9
  rw [Nat.card_prod, Nat.card_zmod]

lemma ne_of_mem_not_mem {L M : AddSubgroup V} {a b : ZMod 3}
    (hL : (a, b) ∈ L) (hM : (a, b) ∉ M) : L ≠ M := fun h => hM (h ▸ hL)

@[simp] lemma L1_ne_L2 : L1 ≠ L2 :=
  (ne_of_mem_not_mem (show (1, 0) ∈ L2 by rw [mem_L2] <;> decide)
    (show (1, 0) ∉ L1 by rw [mem_L1] <;> decide)).symm
@[simp] lemma L2_ne_L1 : L2 ≠ L1 := L1_ne_L2.symm
@[simp] lemma L1_ne_L3 : L1 ≠ L3 :=
  (ne_of_mem_not_mem (show (0, 1) ∈ L3 by rw [mem_L3] <;> decide)
    (show (0, 1) ∉ L1 by rw [mem_L1] <;> decide)).symm
@[simp] lemma L3_ne_L1 : L3 ≠ L1 := L1_ne_L3.symm
@[simp] lemma L1_ne_L4 : L1 ≠ L4 :=
  (ne_of_mem_not_mem (show (1, 1) ∈ L4 by rw [mem_L4] <;> decide)
    (show (1, 1) ∉ L1 by rw [mem_L1] <;> decide)).symm
@[simp] lemma L4_ne_L1 : L4 ≠ L1 := L1_ne_L4.symm
@[simp] lemma L1_ne_L5 : L1 ≠ L5 :=
  (ne_of_mem_not_mem (show (1, 2) ∈ L5 by rw [mem_L5] <;> decide)
    (show (1, 2) ∉ L1 by rw [mem_L1] <;> decide)).symm
@[simp] lemma L5_ne_L1 : L5 ≠ L1 := L1_ne_L5.symm
@[simp] lemma L1_ne_L6 : L1 ≠ L6 :=
  (ne_of_mem_not_mem (show (1, 0) ∈ L6 by rw [mem_L6] <;> trivial)
    (show (1, 0) ∉ L1 by rw [mem_L1] <;> decide)).symm
@[simp] lemma L6_ne_L1 : L6 ≠ L1 := L1_ne_L6.symm
@[simp] lemma L2_ne_L3 : L2 ≠ L3 :=
  ne_of_mem_not_mem (show (1, 0) ∈ L2 by rw [mem_L2] <;> decide)
    (show (1, 0) ∉ L3 by rw [mem_L3] <;> decide)
@[simp] lemma L3_ne_L2 : L3 ≠ L2 := L2_ne_L3.symm
@[simp] lemma L2_ne_L4 : L2 ≠ L4 :=
  (ne_of_mem_not_mem (show (1, 1) ∈ L4 by rw [mem_L4] <;> decide)
    (show (1, 1) ∉ L2 by rw [mem_L2] <;> decide)).symm
@[simp] lemma L4_ne_L2 : L4 ≠ L2 := L2_ne_L4.symm
@[simp] lemma L2_ne_L5 : L2 ≠ L5 :=
  (ne_of_mem_not_mem (show (1, 2) ∈ L5 by rw [mem_L5] <;> decide)
    (show (1, 2) ∉ L2 by rw [mem_L2] <;> decide)).symm
@[simp] lemma L5_ne_L2 : L5 ≠ L2 := L2_ne_L5.symm
@[simp] lemma L2_ne_L6 : L2 ≠ L6 :=
  (ne_of_mem_not_mem (show (0, 1) ∈ L6 by rw [mem_L6] <;> trivial)
    (show (0, 1) ∉ L2 by rw [mem_L2] <;> decide)).symm
@[simp] lemma L6_ne_L2 : L6 ≠ L2 := L2_ne_L6.symm
@[simp] lemma L3_ne_L4 : L3 ≠ L4 :=
  (ne_of_mem_not_mem (show (1, 1) ∈ L4 by rw [mem_L4] <;> decide)
    (show (1, 1) ∉ L3 by rw [mem_L3] <;> decide)).symm
@[simp] lemma L4_ne_L3 : L4 ≠ L3 := L3_ne_L4.symm
@[simp] lemma L3_ne_L5 : L3 ≠ L5 :=
  (ne_of_mem_not_mem (show (1, 2) ∈ L5 by rw [mem_L5] <;> decide)
    (show (1, 2) ∉ L3 by rw [mem_L3] <;> decide)).symm
@[simp] lemma L5_ne_L3 : L5 ≠ L3 := L3_ne_L5.symm
@[simp] lemma L3_ne_L6 : L3 ≠ L6 :=
  (ne_of_mem_not_mem (show (1, 0) ∈ L6 by rw [mem_L6] <;> trivial)
    (show (1, 0) ∉ L3 by rw [mem_L3] <;> decide)).symm
@[simp] lemma L6_ne_L3 : L6 ≠ L3 := L3_ne_L6.symm
@[simp] lemma L4_ne_L5 : L4 ≠ L5 :=
  ne_of_mem_not_mem (show (1, 1) ∈ L4 by rw [mem_L4] <;> decide)
    (show (1, 1) ∉ L5 by rw [mem_L5] <;> decide)
@[simp] lemma L5_ne_L4 : L5 ≠ L4 := L4_ne_L5.symm
@[simp] lemma L4_ne_L6 : L4 ≠ L6 :=
  (ne_of_mem_not_mem (show (1, 0) ∈ L6 by rw [mem_L6] <;> trivial)
    (show (1, 0) ∉ L4 by rw [mem_L4] <;> decide)).symm
@[simp] lemma L6_ne_L4 : L6 ≠ L4 := L4_ne_L6.symm
@[simp] lemma L5_ne_L6 : L5 ≠ L6 :=
  (ne_of_mem_not_mem (show (1, 0) ∈ L6 by rw [mem_L6] <;> trivial)
    (show (1, 0) ∉ L5 by rw [mem_L5] <;> decide)).symm
@[simp] lemma L6_ne_L5 : L6 ≠ L5 := L5_ne_L6.symm

lemma Li_injective : Function.Injective Li := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Li]

lemma Li_surjective : Function.Surjective Li := by
  intro L
  rcases subgroup_classification L with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [Li]⟩
  · exact ⟨1, by simp [Li]⟩
  · exact ⟨2, by simp [Li]⟩
  · exact ⟨3, by simp [Li]⟩
  · exact ⟨4, by simp [Li]⟩
  · exact ⟨5, by simp [Li]⟩

lemma Li_bijective : Function.Bijective Li :=
  ⟨Li_injective, Li_surjective⟩

lemma card_subgroups_V : Nat.card (AddSubgroup V) = 6 := by
  have e : Fin 6 ≃ AddSubgroup V := Equiv.ofBijective Li Li_bijective
  rw [← Nat.card_congr e]
  exact Nat.card_fin 6

def order3Subgroup (i : Fin 4) : {L : AddSubgroup V // Nat.card L = 3} :=
  ⟨Li ⟨i.1 + 1, by omega⟩, by
    fin_cases i <;> simp [Li, card_L2, card_L3, card_L4, card_L5]⟩

lemma order3Subgroup_injective : Function.Injective order3Subgroup := by
  intro i j hij
  have h1 : Li ⟨i.1 + 1, by omega⟩ = Li ⟨j.1 + 1, by omega⟩ :=
    congrArg Subtype.val hij
  have h2 := Li_injective h1
  apply Fin.ext
  have h3 := congrArg Fin.val h2
  simp only at h3
  omega

lemma order3Subgroup_surjective : Function.Surjective order3Subgroup := by
  rintro ⟨L, hL⟩
  rcases subgroup_classification L with rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso
    rw [card_L1] at hL
    norm_num at hL
  · exact ⟨0, by
      apply Subtype.ext
      simp [order3Subgroup, Li]⟩
  · exact ⟨1, by
      apply Subtype.ext
      simp [order3Subgroup, Li]⟩
  · exact ⟨2, by
      apply Subtype.ext
      simp [order3Subgroup, Li]⟩
  · exact ⟨3, by
      apply Subtype.ext
      simp [order3Subgroup, Li]⟩
  · exfalso
    rw [card_L6] at hL
    norm_num at hL

lemma card_order3_subgroups :
    Nat.card {L : AddSubgroup V // Nat.card L = 3} = 4 := by
  have hbij : Function.Bijective order3Subgroup :=
    ⟨order3Subgroup_injective, order3Subgroup_surjective⟩
  have e : Fin 4 ≃ {L : AddSubgroup V // Nat.card L = 3} :=
    Equiv.ofBijective order3Subgroup hbij
  rw [← Nat.card_congr e]
  exact Nat.card_fin 4

theorem main :
    (∀ H : AddSubgroup (ZMod 3), H = ⊥ ∨ H = ⊤) ∧
    (∀ A A₀ : AddSubgroup (ZMod 3), A₀ ≤ A →
      (A = ⊥ ∧ A₀ = ⊥) ∨ (A = ⊤ ∧ A₀ = ⊥) ∨ (A = ⊤ ∧ A₀ = ⊤)) ∧
    Nat.card ((⊥ : AddSubgroup (ZMod 3)) ⧸ (⊥ : AddSubgroup (ZMod 3)).addSubgroupOf ⊥) = 1 ∧
    Nat.card ((⊤ : AddSubgroup (ZMod 3)) ⧸ (⊥ : AddSubgroup (ZMod 3)).addSubgroupOf ⊤) = 3 ∧
    Nat.card ((⊤ : AddSubgroup (ZMod 3)) ⧸ (⊤ : AddSubgroup (ZMod 3)).addSubgroupOf ⊤) = 1 ∧
    (∀ a b : ZMod 3, (a, b) ∈ L1 ↔ a = 0 ∧ b = 0) ∧
    (∀ a b : ZMod 3, (a, b) ∈ L2 ↔ b = 0) ∧
    (∀ a b : ZMod 3, (a, b) ∈ L3 ↔ a = 0) ∧
    (∀ a b : ZMod 3, (a, b) ∈ L4 ↔ a = b) ∧
    (∀ a b : ZMod 3, (a, b) ∈ L5 ↔ a + b = 0) ∧
    (∀ a b : ZMod 3, (a, b) ∈ L6 ↔ True) ∧
    (fstProj L1 = ⊥ ∧ fstAxis L1 = ⊥ ∧ sndProj L1 = ⊥ ∧ sndAxis L1 = ⊥ ∧
      MapIs L1 (fun _ => 0)) ∧
    (fstProj L2 = ⊤ ∧ fstAxis L2 = ⊤ ∧ sndProj L2 = ⊥ ∧ sndAxis L2 = ⊥ ∧
      MapIs L2 (fun _ => 0)) ∧
    (fstProj L3 = ⊥ ∧ fstAxis L3 = ⊥ ∧ sndProj L3 = ⊤ ∧ sndAxis L3 = ⊤ ∧
      MapIs L3 (fun _ => 0)) ∧
    (fstProj L4 = ⊤ ∧ fstAxis L4 = ⊥ ∧ sndProj L4 = ⊤ ∧ sndAxis L4 = ⊥ ∧
      MapIs L4 (fun a => a)) ∧
    (fstProj L5 = ⊤ ∧ fstAxis L5 = ⊥ ∧ sndProj L5 = ⊤ ∧ sndAxis L5 = ⊥ ∧
      MapIs L5 (fun a => -a)) ∧
    (fstProj L6 = ⊤ ∧ fstAxis L6 = ⊤ ∧ sndProj L6 = ⊤ ∧ sndAxis L6 = ⊤ ∧
      MapIs L6 (fun _ => 0)) ∧
    L4 = (AddMonoidHom.id (ZMod 3)).graph ∧
    L5 = (AddEquiv.neg (ZMod 3)).toAddMonoidHom.graph ∧
    (∀ e : ZMod 3 ≃+ ZMod 3, (∀ x, e x = x) ∨ (∀ x, e x = -x)) ∧
    (∀ x : ZMod 3, (2 : ZMod 3) * x = -x) ∧
    (∀ x : ZMod 3, (AddEquiv.refl (ZMod 3)) x = x) ∧
    (∀ x : ZMod 3, (AddEquiv.neg (ZMod 3)) x = -x) ∧
    ((AddEquiv.refl (ZMod 3) : ZMod 3 ≃+ ZMod 3) ≠ AddEquiv.neg (ZMod 3)) ∧
    Function.Bijective Li ∧
    Nat.card (AddSubgroup V) = 6 ∧
    Nat.card {L : AddSubgroup V // Nat.card L = 3} = 4 := by
  refine ⟨subgroups_zmod3, sections_zmod3, card_quotient_bot_bot, card_top_quotient_bot,
    card_top_quotient_top, fun a b => mem_L1 a b, fun a b => mem_L2 a b,
    fun a b => mem_L3 a b, fun a b => mem_L4 a b, fun a b => mem_L5 a b,
    fun a b => mem_L6 a b,
    ⟨fstProj_L1, fstAxis_L1, sndProj_L1, sndAxis_L1, mapIs_L1⟩,
    ⟨fstProj_L2, fstAxis_L2, sndProj_L2, sndAxis_L2, mapIs_L2⟩,
    ⟨fstProj_L3, fstAxis_L3, sndProj_L3, sndAxis_L3, mapIs_L3⟩,
    ⟨fstProj_L4, fstAxis_L4, sndProj_L4, sndAxis_L4, mapIs_L4⟩,
    ⟨fstProj_L5, fstAxis_L5, sndProj_L5, sndAxis_L5, mapIs_L5⟩,
    ⟨fstProj_L6, fstAxis_L6, sndProj_L6, sndAxis_L6, mapIs_L6⟩,
    rfl, rfl, aut_zmod3, two_mul_eq_neg_zmod3, refl_apply_zmod3, neg_apply_zmod3,
    refl_ne_neg_zmod3, Li_bijective, card_subgroups_V, card_order3_subgroups⟩

end Arche.Lessons.EasyPieces.SubgroupsOfC3C3
