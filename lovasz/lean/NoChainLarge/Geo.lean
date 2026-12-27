import NoChainLarge.Iso
import OddOrders.Points

/-! The shortest cycle with a large sum of turns, as a function on `ZMod L`, satisfies the conditions
`Ring` of `OddOrders` (`NO_CHAIN_LARGE.md`). -/

namespace NoChainLarge

open HardCase PathTheorem OddOrders

set_option linter.unusedSectionVars false

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {L : ℕ}

/-- `q` can be reached from `p` by at most `n` hexagons. -/
def Rch (a b : G) (D : Subgroup G) : ℕ → G ⧸ D → G ⧸ D → Prop
  | 0, p, q => p = q
  | n + 1, p, q => ∃ r, Rch a b D n p r ∧ (r = q ∨ ∃ h, Inc (a := a) (b := b) r h ∧ Inc q h)

/-- The node of a step: its hexagon (`true`) or its point. -/
def nod (a b : G) (D : Subgroup G) (y : ZMod L → G) (k : ZMod L) (e : Bool) : Nd a b D :=
  if e then Sum.inr (hx a b (y k)) else Sum.inl (y k : G ⧸ D)

/-- A cycle that is a local geodesic. -/
structure Geo (a b : G) (D : Subgroup G) (y : ZMod L → G) : Prop where
  adj : ∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1)
  pinj : ∀ k l, (y k : G ⧸ D) = y l → k = l
  hinj : ∀ k l, hx a b (y k) = hx a b (y l) → k = l
  iso : ∀ k l e e' (X : List (Nd a b D)), X.length + 1 ≤ 8 → Seg Ed (nod a b D y k e) X (nod a b D y l e') →
    ∃ t : ℤ, l = k + t ∧ (2 * t + (if e' then 1 else 0) - (if e then 1 else 0)).natAbs ≤ X.length + 1

lemma getElem_nds {l : List G} : ∀ {i : ℕ} (hi : i < l.length),
    (nds a b D l)[2 * i]'(by rw [length_nds]; omega) = Sum.inl (l[i] : G ⧸ D) ∧
    (nds a b D l)[2 * i + 1]'(by rw [length_nds]; omega) = Sum.inr (hx a b l[i]) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x l ih =>
    intro i hi
    rcases i with _ | i
    · exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := ih (i := i) (by simpa using hi)
      simp only [nds, Nat.mul_add, List.getElem_cons_succ] at h1 h2 ⊢
      exact ⟨h1, h2⟩

omit [Group G] in
lemma int_zmod {t : ℤ} (h : ((t : ℤ) : ZMod L) = 0) (ht : t.natAbs < L) : t = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact Int.eq_zero_of_abs_lt_dvd h (by rw [Int.abs_eq_natAbs]; omega)

lemma Shortest.rot [Finite G] {τ M : ℕ} {C C' : List (Nd a b D)} (S : Shortest c τ M C)
    (h : C ~r C') : Shortest c τ M C' := by
  have hl := h.perm.length_eq
  refine ⟨S.nc.rot h, ?_, ?_, S.small, S.hM, S.hτ, ?_⟩
  · unfold Big; rw [← hl, ← cs_rot h]; exact S.big
  · rw [← hl]; exact S.min
  · rw [← hl]; exact S.long'

/-- **The shortest cycle is a local geodesic with a wide turn.** -/
theorem geo_of_shortest [Finite G] (H : Pts a b c D) {τ M : ℕ} {C : List (Nd a b D)}
    (S : Shortest c τ M C) : ∃ (L : ℕ) (y : ZMod L → G), 2 * L = C.length ∧ Geo a b D y ∧
      ∃ k, ¬ Near b c 2 ((y k * a)⁻¹ * y (k + 1)) := by
  obtain ⟨l, hw, hr⟩ := S.nc.cyc H
  replace S := S.rot hr
  have hC := hr.perm.length_eq
  rw [length_nds] at hC
  have hlen := S.long'
  rw [length_nds] at hlen
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by omega⟩
  let f : ℕ → G := fun i => l.getD i 1
  have hf : ∀ (i : ℕ) (h : i < l.length), f i = l[i] := fun i h => by simp [f, h]
  have hl : lst f l.length = l := by
    refine List.ext_getElem (by simp [lst]) fun i h1 h2 => ?_
    simp [lst, f, h2]
  have : NeZero l.length := ⟨by omega⟩
  have hv : ∀ k : ZMod l.length, k.val < l.length := ZMod.val_lt
  have hm : ∀ k : ZMod l.length, f k.val ∈ l := fun k => by
    rw [hf _ (hv k)]; exact List.getElem_mem _
  have hs : ∀ (S : G → G → Prop), Cycle.Chain S (l : Cycle G) ↔
      ∀ k : ZMod l.length, S (f k.val) (f (k + 1).val) := by
    intro S
    have h1 := chain_lst (S := S) (y := f) (L := l.length) (by omega)
    rw [hl] at h1
    have h2 : ∀ k : ZMod l.length, (k + 1).val = if k.val + 1 = l.length then 0 else k.val + 1 := by
      intro k
      have h3 : (1 : ZMod l.length).val = 1 := by
        have := ZMod.val_natCast_of_lt (n := l.length) (a := 1) (by omega)
        simpa using this
      have := hv k
      split_ifs with h
      · rw [ZMod.val_add, h3, h, Nat.mod_self]
      · rw [ZMod.val_add_of_lt (by rw [h3]; omega), h3]
    rw [h1]
    constructor
    · rintro ⟨h3, h4⟩ k
      have := hv k
      rw [h2]
      split_ifs with h
      · rwa [show k.val = l.length - 1 by omega]
      · exact h4 _ (by omega)
    · intro h
      constructor
      · have := h ((l.length - 1 : ℕ) : ZMod l.length)
        rwa [h2, ZMod.val_natCast_of_lt (by omega), ite_eq_left (by omega)] at this
      · intro i hi
        have := h (i : ZMod l.length)
        rwa [h2, ZMod.val_natCast_of_lt (by omega), ite_eq_right (by omega)] at this
  have hinj : ∀ {α : Type u} (F : G → α), (l.map F).Nodup → ∀ k k' : ZMod l.length,
      F (f k.val) = F (f k'.val) → k = k' := by
    intro α F h k k' h1
    rw [hf _ (hv k), hf _ (hv k')] at h1
    apply ZMod.val_injective
    have := (List.Nodup.getElem_inj_iff h (i := k.val) (j := k'.val) (hi := by simpa using hv k)
      (hj := by simpa using hv k')).1 (by simpa using h1)
    exact this
  have hC0 : 0 < (nds a b D l).length := by rw [length_nds]; omega
  have hnu : ∀ (i : ℤ) (e : Bool), nu (nds a b D l) hC0 (2 * i + if e then 1 else 0) =
      nod a b D (fun k : ZMod l.length => f k.val) i e := by
    intro i e
    have h1 : ((i : ZMod l.length).val : ℤ) = i % l.length := ZMod.val_intCast i
    have h2 := hv (i : ZMod l.length)
    have h3 : nu (nds a b D l) hC0 (2 * i + if e then 1 else 0) = nu (nds a b D l) hC0
        ((2 * (i : ZMod l.length).val + if e then 1 else 0 : ℕ) : ℤ) := by
      refine nu_dvd hC0 ⟨i / l.length, ?_⟩
      have h4 := Int.emod_add_mul_ediv i l.length
      rw [length_nds]
      push_cast
      rw [h1]
      have : ((2 : ℤ) * l.length) * (i / l.length) = 2 * (l.length * (i / l.length)) := by ring
      rw [this]
      split_ifs <;> push_cast <;> linarith
    obtain ⟨g1, g2⟩ := getElem_nds (a := a) (b := b) (D := D) h2
    rw [h3, nu_nat hC0 (by rw [length_nds]; split_ifs <;> omega)]
    simp only [nod, hf _ h2]
    cases e
    · exact g1
    · exact g2
  refine ⟨l.length, fun k => f k.val, hC.symm, ⟨(hs _).1 hw.chain, hinj (pt D) hw.pts,
    hinj _ hw.hex, ?_⟩, ?_⟩
  · intro k k' e e' X h8 hX
    have hk : ∀ k : ZMod l.length, (((k.val : ℕ) : ℤ) : ZMod l.length) = k := fun k => by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hk k, ← hk k', ← hnu, ← hnu] at hX
    obtain ⟨s, hs1, hs2⟩ := iso H S hC0 h8 hX
    obtain ⟨d, hd⟩ := nu_inj hC0 S.nc.nd hs2
    rw [length_nds] at hd
    push_cast at hd
    rw [mul_assoc] at hd
    refine ⟨(k'.val : ℤ) - k.val - l.length * d, ?_, ?_⟩
    · simp
    · generalize (l.length : ℤ) * d = x at *
      omega
  · by_contra h
    push Not at h
    have h1 := cs_le H hw ((hs (Nar a b c 2)).2 h)
    have h2 := S.big.2
    rw [length_nds] at h2
    have h3 := S.hτ
    have h4 := S.hM
    obtain ⟨d, hd⟩ : ∃ d, l.length = d + 20 := ⟨l.length - 20, by omega⟩
    rw [hd] at h1 h2
    nlinarith

section
variable (H : Pts a b c D)
include H

/-- An edge between two points of a hexagon. -/
lemma stp {p p' : G ⧸ D} {h : G ⧸ Subgroup.closure {a, b}} (h1 : Inc p h) (h2 : Inc p' h)
    (hne : p ≠ p') : ∃ x : G, (x : G ⧸ D) = p ∧ hx a b x = h ∧ ((x * a : G) : G ⧸ D) = p' := by
  obtain ⟨x, rfl, rfl⟩ := h1
  obtain ⟨y, rfl, hy⟩ := h2
  obtain ⟨q, e1, e2, e3⟩ := flag H hy.symm hne
  exact ⟨q, e2, e1, e3⟩

variable (hG : NoShort a b D)
include hG

lemma inc2 {p q : G ⧸ D} {h h' : G ⧸ Subgroup.closure {a, b}} (hne : p ≠ q) (h1 : Inc p h)
    (h2 : Inc q h) (h3 : Inc p h') (h4 : Inc q h') : h = h' := by
  obtain ⟨x, e1, rfl, e2⟩ := stp H h1 h2 hne
  obtain ⟨y, e3, rfl, e4⟩ := stp H h3 h4 hne
  exact two_hex H hG (e1.trans e3.symm) (e2.trans e4.symm)

lemma inc3 {p q r : G ⧸ D} {h k l : G ⧸ Subgroup.closure {a, b}} (n1 : p ≠ q) (n2 : q ≠ r)
    (n3 : r ≠ p) (h1 : Inc p h) (h2 : Inc q h) (h3 : Inc q k) (h4 : Inc r k) (h5 : Inc r l)
    (h6 : Inc p l) (m1 : h ≠ k) (m2 : k ≠ l) (m3 : l ≠ h) : False := by
  obtain ⟨x, e1, rfl, f1⟩ := stp H h1 h2 n1
  obtain ⟨y, e2, rfl, f2⟩ := stp H h3 h4 n2
  obtain ⟨z, e3, rfl, f3⟩ := stp H h5 h6 n3
  exact no3 H hG (f1.trans e2.symm) (f2.trans e3.symm) (f3.trans e1.symm) m1 m2 m3

lemma inc4 {p q r s : G ⧸ D} {h k l m : G ⧸ Subgroup.closure {a, b}} (n1 : p ≠ q) (n2 : q ≠ r)
    (n3 : r ≠ s) (n4 : s ≠ p) (h1 : Inc p h) (h2 : Inc q h) (h3 : Inc q k) (h4 : Inc r k)
    (h5 : Inc r l) (h6 : Inc s l) (h7 : Inc s m) (h8 : Inc p m) (m1 : h ≠ k) (m2 : k ≠ l)
    (m3 : l ≠ m) (m4 : m ≠ h) : False := by
  obtain ⟨x, e1, rfl, f1⟩ := stp H h1 h2 n1
  obtain ⟨y, e2, rfl, f2⟩ := stp H h3 h4 n2
  obtain ⟨z, e3, rfl, f3⟩ := stp H h5 h6 n3
  obtain ⟨w, e4, rfl, f4⟩ := stp H h7 h8 n4
  exact no4 H hG (f1.trans e2.symm) (f2.trans e3.symm) (f3.trans e4.symm) (f4.trans e1.symm) m1 m2 m3 m4

omit hG in
lemma inc_a (x : G) : Inc (a := a) (b := b) ((x * a : G) : G ⧸ D) (hx a b x) := ⟨_, rfl, hx_a H x⟩

omit hG in
lemma inc_u (x : G) : Inc (a := a) (b := b) ((x * b * a : G) : G ⧸ D) (hx a b x) :=
  ⟨_, rfl, by rw [hx_a H, hx_b H]⟩

/-- **The conditions of `Ring`.** -/
theorem Geo.ring {y : ZMod L → G} (g : Geo a b D y) (hL : 5 ≤ L) {T : ℕ}
    (hT : ∃ k, ¬ Near b c T ((y k * a)⁻¹ * y (k + 1))) : Ring a b c D T y := by
  have z : ∀ (k : ZMod L) (t : ℤ), t.natAbs < L → t ≠ 0 → k ≠ k + t := fun k t h1 h2 h =>
    h2 (int_zmod (by simpa using h.symm) h1)
  have z1 : ∀ k : ZMod L, k ≠ k + 1 := fun k => by simpa using z k 1 (by simp; omega) (by simp)
  have z2 : ∀ k : ZMod L, k ≠ k + 2 := fun k => by simpa using z k 2 (by simp; omega) (by simp)
  have i0 : ∀ k, Inc (a := a) (b := b) (y k : G ⧸ D) (hx a b (y k)) := fun k => ⟨_, rfl, rfl⟩
  have i1 : ∀ k, Inc (a := a) (b := b) (y (k + 1) : G ⧸ D) (hx a b (y k)) := fun k => by
    rw [← g.adj]; exact inc_a H _
  have iu : ∀ k, Inc (a := a) (b := b) ((y k * b * a : G) : G ⧸ D) (hx a b (y k)) := fun k => inc_u H _
  have nU : ∀ k, ((y k * b * a : G) : G ⧸ D) ≠ y k := fun k h => H.ne2 _ h.symm
  have nU' : ∀ k, ((y k * b * a : G) : G ⧸ D) ≠ y (k + 1) := fun k h => by
    rw [← g.adj] at h; exact H.ne3 _ h.symm
  have np : ∀ k, (y k : G ⧸ D) ≠ y (k + 1) := fun k h => z1 k (g.pinj _ _ h)
  have nh : ∀ k, hx a b (y k) ≠ hx a b (y (k + 1)) := fun k h => z1 k (g.hinj _ _ h)
  have nh2 : ∀ k, hx a b (y k) ≠ hx a b (y (k + 1 + 1)) := fun k h => by
    have := g.hinj _ _ h
    rw [add_assoc, one_add_one_eq_two] at this; exact z2 k this
  have e2 : ∀ k : ZMod L, k + 2 = k + 1 + 1 := fun k => by ring
  have pu0 : ∀ k l, ((y k * b * a : G) : G ⧸ D) ≠ y l := by
    intro k l h
    obtain ⟨t, h1, h2⟩ := g.iso k l true false [] (by simp) (by
      rw [seg_nil]; exact ((h ▸ iu k : Inc (y l : G ⧸ D) (hx a b (y k)))))
    simp only [ite_true, Bool.false_eq_true, ite_false, List.length_nil] at h2
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · simp only [Int.cast_zero, add_zero] at h1; subst h1; exact nU _ h
    · simp only [Int.cast_one] at h1; subst h1; exact nU' _ h
  -- the case of the larger number
  have uu1' : ∀ (k l : ZMod L) (t : ℤ), l = k + t → 0 < t → t ≤ 2 → ∀ q : G,
      (∀ n, hx a b q ≠ hx a b (y n)) → (q : G ⧸ D) = (y k * b * a : G) →
      ((q * a : G) : G ⧸ D) ≠ (y l * b * a : G) := by
    intro k l t h1 h2 h3 q hq h4 h5
    have j1 : Inc (a := a) (b := b) ((y k * b * a : G) : G ⧸ D) (hx a b q) := ⟨q, h4, rfl⟩
    have j2 : Inc (a := a) (b := b) ((y l * b * a : G) : G ⧸ D) (hx a b q) := h5 ▸ inc_a H q
    have j3 : ((y k * b * a : G) : G ⧸ D) ≠ (y l * b * a : G) := by
      rw [← h4, ← h5]; exact H.ne1 q
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · simp only [Int.cast_one] at h1; subst h1
      exact inc3 H hG j3 (nU _) (nU' _).symm j1 j2 (iu _) (i0 _) (i1 _) (iu _) (hq _) (nh _).symm
        (hq _).symm
    · simp only [Int.cast_ofNat] at h1; rw [e2] at h1; subst h1
      exact inc4 H hG j3 (nU _) (np _).symm (nU' _).symm j1 j2 (iu _) (i0 _) (i1 _) (i0 _) (i1 _)
        (iu _) (hq _) (nh _).symm (nh _).symm (hq _).symm
  have pp2' : ∀ (k l : ZMod L) (t : ℤ), l = k + t → 0 < t → t ≤ 2 → ∀ q r : G,
      (∀ n, hx a b q ≠ hx a b (y n)) → (∀ n, hx a b r ≠ hx a b (y n)) → hx a b q ≠ hx a b r →
      (q : G ⧸ D) = y k → ((q * a : G) : G ⧸ D) = r → ((r * a : G) : G ⧸ D) ≠ y l := by
    intro k l t h1 h2 h3 q r hq hr hqr h4 h5 h6
    have j1 : Inc (a := a) (b := b) (y k : G ⧸ D) (hx a b q) := ⟨q, h4, rfl⟩
    have j2 : Inc (a := a) (b := b) (r : G ⧸ D) (hx a b q) := h5 ▸ inc_a H q
    have j3 : Inc (a := a) (b := b) (r : G ⧸ D) (hx a b r) := ⟨r, rfl, rfl⟩
    have j4 : Inc (a := a) (b := b) (y l : G ⧸ D) (hx a b r) := h6 ▸ inc_a H r
    have n1 : (y k : G ⧸ D) ≠ r := by rw [← h4, ← h5]; exact H.ne1 q
    have n2 : (r : G ⧸ D) ≠ y l := by rw [← h6]; exact H.ne1 r
    rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · simp only [Int.cast_one] at h1; subst h1
      exact inc3 H hG n1 n2 (np _).symm j1 j2 j3 j4 (i1 _) (i0 _) hqr (hr _) (hq _).symm
    · simp only [Int.cast_ofNat] at h1; rw [e2] at h1; subst h1
      exact inc4 H hG n1 n2 (np _).symm (np _).symm j1 j2 j3 j4 (i1 _) (i0 _) (i1 _) (i0 _) hqr
        (hr _) (nh _).symm (hq _).symm
  refine ⟨g.adj, g.pinj, g.hinj, pu0, ?_, ?_, ?_, ?_, ?_, hT⟩
  · -- uu0
    have key : ∀ k, ((y k * b * a : G) : G ⧸ D) ≠ (y (k + 1) * b * a : G) := fun k h =>
      nh k (inc2 H hG (nU' k) (iu k) (i1 k) (h ▸ iu (k + 1)) (i0 _))
    intro k l h
    obtain ⟨t, h1, h2⟩ := g.iso k l true true [Sum.inl ((y k * b * a : G) : G ⧸ D)] (by simp) (by
      rw [seg_cons, seg_nil]; exact ⟨iu k, (h ▸ iu l : Inc _ (hx a b (y l)))⟩)
    simp only [ite_true, List.length_cons, List.length_nil] at h2
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = -1) with rfl | rfl | rfl
    · simpa using h1.symm
    · simp only [Int.cast_one] at h1; subst h1; exact absurd h (key _)
    · obtain rfl : k = l + 1 := by rw [h1]; push_cast; ring
      exact absurd h.symm (key _)
  · -- pp1
    intro k l hkl q hq h1 h2
    have j1 : Inc (a := a) (b := b) (y k : G ⧸ D) (hx a b q) := ⟨q, h1, rfl⟩
    have j2 : Inc (a := a) (b := b) (y l : G ⧸ D) (hx a b q) := h2 ▸ inc_a H q
    obtain ⟨t, h3, h4⟩ := g.iso k l false false [Sum.inr (hx a b q)] (by simp) (by
      rw [seg_cons, seg_nil]; exact ⟨j1, j2⟩)
    simp only [Bool.false_eq_true, ite_false, List.length_cons, List.length_nil] at h4
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = -1) with rfl | rfl | rfl
    · exact hkl (by simpa using h3.symm)
    · simp only [Int.cast_one] at h3; subst h3
      exact hq _ (inc2 H hG (np _) j1 j2 (i0 _) (i1 _))
    · obtain rfl : k = l + 1 := by rw [h3]; push_cast; ring
      exact hq _ (inc2 H hG (np _) j2 j1 (i0 _) (i1 _))
  · -- pu1
    intro k l q hq h1 h2
    have j1 : Inc (a := a) (b := b) (y k : G ⧸ D) (hx a b q) := ⟨q, h1, rfl⟩
    have j2 : Inc (a := a) (b := b) ((y l * b * a : G) : G ⧸ D) (hx a b q) := h2 ▸ inc_a H q
    have j3 : (y k : G ⧸ D) ≠ (y l * b * a : G) := by rw [← h1, ← h2]; exact H.ne1 q
    obtain ⟨t, h3, h4⟩ := g.iso k l false true [Sum.inr (hx a b q),
      Sum.inl ((y l * b * a : G) : G ⧸ D)] (by simp) (by
      rw [seg_cons, seg_cons, seg_nil]; exact ⟨j1, j2, iu l⟩)
    simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons, List.length_nil] at h4
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = -1 ∨ t = -2) with rfl | rfl | rfl | rfl
    · simp only [Int.cast_zero, add_zero] at h3; subst h3
      exact hq _ (inc2 H hG j3 j1 j2 (i0 _) (iu _))
    · simp only [Int.cast_one] at h3; subst h3
      exact inc3 H hG (np _) (nU _).symm j3.symm (i0 _) (i1 _) (i0 _) (iu _) j2 j1 (nh _)
        (hq _).symm (hq _)
    · obtain rfl : k = l + 1 := by rw [h3]; push_cast; ring
      exact hq _ (inc2 H hG j3 j1 j2 (i1 _) (iu _))
    · obtain rfl : k = l + 1 + 1 := by rw [h3]; push_cast; ring
      exact inc3 H hG (np _).symm (nU' _).symm j3.symm (i1 _) (i0 _) (i1 _) (iu _) j2 j1
        (nh _).symm (hq _).symm (hq _)
  · -- uu1
    intro k l hkl q hq h1 h2
    have j1 : Inc (a := a) (b := b) ((y k * b * a : G) : G ⧸ D) (hx a b q) := ⟨q, h1, rfl⟩
    have j2 : Inc (a := a) (b := b) ((y l * b * a : G) : G ⧸ D) (hx a b q) := h2 ▸ inc_a H q
    obtain ⟨t, h3, h4⟩ := g.iso k l true true [Sum.inl ((y k * b * a : G) : G ⧸ D),
      Sum.inr (hx a b q), Sum.inl ((y l * b * a : G) : G ⧸ D)] (by simp) (by
      rw [seg_cons, seg_cons, seg_cons, seg_nil]; exact ⟨iu k, j1, j2, iu l⟩)
    simp only [ite_true, List.length_cons, List.length_nil] at h4
    rcases lt_trichotomy t 0 with h5 | rfl | h5
    · exact uu1' l k (-t) (by rw [h3]; push_cast; ring) (by omega) (by omega) (q * a)
        (by simpa only [hx_a H] using hq) h2 (by rw [H.aa]; exact h1)
    · exact hkl (by simpa using h3.symm)
    · exact uu1' k l t h3 h5 (by omega) q hq h1 h2
  · -- pp2
    intro k l hkl q r hq hr hqr h1 h2 h3
    have j1 : Inc (a := a) (b := b) (y k : G ⧸ D) (hx a b q) := ⟨q, h1, rfl⟩
    have j2 : Inc (a := a) (b := b) (r : G ⧸ D) (hx a b q) := h2 ▸ inc_a H q
    have j3 : Inc (a := a) (b := b) (r : G ⧸ D) (hx a b r) := ⟨r, rfl, rfl⟩
    have j4 : Inc (a := a) (b := b) (y l : G ⧸ D) (hx a b r) := h3 ▸ inc_a H r
    obtain ⟨t, h4, h5⟩ := g.iso k l false false [Sum.inr (hx a b q), Sum.inl (r : G ⧸ D),
      Sum.inr (hx a b r)] (by simp) (by
      rw [seg_cons, seg_cons, seg_cons, seg_nil]; exact ⟨j1, j2, j3, j4⟩)
    simp only [Bool.false_eq_true, ite_false, List.length_cons, List.length_nil] at h5
    rcases lt_trichotomy t 0 with h6 | rfl | h6
    · exact pp2' l k (-t) (by rw [h4]; push_cast; ring) (by omega) (by omega) (r * a) (q * a)
        (by simpa only [hx_a H] using hr) (by simpa only [hx_a H] using hq)
        (by simpa only [hx_a H] using hqr.symm) h3 (by rw [H.aa]; exact h2.symm)
        (by rw [H.aa]; exact h1)
    · exact hkl (by simpa using h4.symm)
    · exact pp2' k l t h4 h6 (by omega) q r hq hr hqr h1 h2 h3

end

/-- Points of the cycle that are joined by `n ≤ 4` hexagons are at most `n` steps apart. -/
def Near4 (a b : G) (D : Subgroup G) (y : ZMod L → G) : Prop :=
  ∀ k l, Rch a b D 4 (y k : G ⧸ D) (y l) → ∃ t : ℤ, l = k + t ∧ t.natAbs ≤ 4

lemma rch_seg {n : ℕ} {p q : G ⧸ D} (h : Rch a b D n p q) : p = q ∨
    ∃ X : List (Nd a b D), Seg Ed (Sum.inl p) X (Sum.inl q) ∧ X.length + 1 ≤ 2 * n := by
  induction n generalizing q with
  | zero => exact Or.inl h
  | succ n ih =>
    obtain ⟨r, h1, rfl | ⟨e, h2, h3⟩⟩ := h
    · rcases ih h1 with h | ⟨X, h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨X, h, by omega⟩
    · rcases ih h1 with rfl | ⟨X, h, h'⟩
      · exact Or.inr ⟨[Sum.inr e], by rw [seg_cons, seg_nil]; exact ⟨h2, h3⟩, by simp⟩
      · exact Or.inr ⟨X ++ Sum.inl r :: [Sum.inr e], by
          rw [seg_app, seg_cons, seg_nil]; exact ⟨h, h2, h3⟩, by simp; omega⟩

lemma Geo.near4 {y : ZMod L → G} (g : Geo a b D y) : Near4 a b D y := by
  intro k l h
  rcases rch_seg h with h | ⟨X, h1, h2⟩
  · exact ⟨0, by simpa using (g.pinj _ _ h).symm, by simp⟩
  · obtain ⟨t, h3, h4⟩ := g.iso k l false false X (by omega) h1
    simp only [Bool.false_eq_true, ite_false] at h4
    exact ⟨t, h3, by omega⟩

/-- The same for the cycle run through in the other sense. -/
lemma Geo.near4_rev {y : ZMod L → G} (g : Geo a b D y) : Near4 a b D fun k => y (-k) * a := by
  intro k l h
  beta_reduce at h
  rw [g.adj, g.adj] at h
  obtain ⟨t, h1, h2⟩ := g.near4 _ _ h
  exact ⟨-t, by push_cast; linear_combination -h1, by omega⟩

end NoChainLarge
