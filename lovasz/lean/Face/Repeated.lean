import PathTheorem.CyclesA
import HardCase.ShortWords

/-! A face that visits its points several times: Corollary 4 of `lovasz/FACE_ANY.md`.

`K = ⟨ac⟩ ∩ ⟨bc⟩` has `k` elements, `(bc)^(m/k) = (ac)^u`, and no power of `ac` is of the form
`(bc)^j c`. If `gcd(k, u - 1) = 1`, switching the face leaves one cycle on its `|ac|/k` points. -/

namespace Face

universe u

open HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected
open Classical

variable {G : Type u} [Group G] {a b c : G}

/-- The rotations that the face and the point have in common. -/
abbrev KK (a b c : G) : Subgroup G := Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c)

/-- A face that may visit its points several times. -/
structure Rep0 (a b c : G) (u : ℤ) : Prop where
  I : Invs a b c
  /-- `(bc)^(m/k) = (ac)^u` -/
  hu : (b * c) ^ (orderOf (b * c) / Nat.card (KK a b c)) = (a * c) ^ u
  /-- no power of `ac` is of the form `(bc)^j c` -/
  refl : ∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c

/-- The data of Corollary 4. -/
structure Rep (a b c : G) (u : ℤ) : Prop extends Rep0 a b c u where
  /-- `gcd(k, u - 1) = 1` -/
  cop : IsCoprime (Nat.card (KK a b c) : ℤ) (u - 1)

namespace Rep0
variable {u : ℤ} [Finite G] (R : Rep0 a b c u)
include R

omit [Finite G] R in
lemma card_dvd : Nat.card (KK a b c) ∣ orderOf (a * c) ∧ Nat.card (KK a b c) ∣ orderOf (b * c) := by
  rw [← Nat.card_zpowers, ← Nat.card_zpowers]
  exact ⟨Subgroup.card_dvd_of_le inf_le_left, Subgroup.card_dvd_of_le inf_le_right⟩

omit R in
lemma kpos : 0 < Nat.card (KK a b c) := Nat.card_pos

/-- `u` is a multiple of `l/k`. -/
lemma dvd_u : ((orderOf (a * c) / Nat.card (KK a b c) : ℕ) : ℤ) ∣ u := by
  obtain ⟨h1, h2⟩ := card_dvd (a := a) (b := b) (c := c)
  have h3 : (a * c) ^ (u * Nat.card (KK a b c)) = 1 := by
    rw [zpow_mul, ← R.hu, zpow_natCast, ← pow_mul, Nat.div_mul_cancel h2, pow_orderOf_eq_one]
  have h4 := orderOf_dvd_iff_zpow_eq_one.2 h3
  rw [← Nat.div_mul_cancel h1, Nat.cast_mul] at h4
  exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast (kpos (a := a) (b := b) (c := c)).ne') h4

/-- The face meets `⟨b, c⟩` only in `K` and `Kc`. -/
lemma not_mem (i : ℕ) (hi : i + 1 < orderOf (b * c) / Nat.card (KK a b c)) :
    (b * c) ^ i * b ∉ Subgroup.closure ({a, c} : Set G) := by
  intro h
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left R.I.c2
  have e : (b * c) ^ i * b = (b * c) ^ (i + 1) * c := by
    rw [pow_succ]; simp only [mul_assoc, R.I.c2, mul_one]
  rw [e] at h
  rcases (mem_dihedral R.I.a2 R.I.c2).1 h with ⟨n, h | h⟩
  · exact R.refl n (i + 1 : ℕ) (by rw [zpow_natCast]; exact h.symm)
  · have h1 : (b * c) ^ (i + 1) = (a * c) ^ n := mul_right_cancel h
    have h2 : (b * c) ^ (i + 1) ∈ KK a b c :=
      ⟨⟨n, h1.symm⟩, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩
    have h3 : (b * c) ^ ((i + 1) * Nat.card (KK a b c)) = 1 := by
      rw [pow_mul]
      have := pow_card_eq_one' (x := (⟨_, h2⟩ : KK a b c))
      simpa using congrArg Subtype.val this
    have h4 := Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) kpos) (orderOf_dvd_of_pow_eq_one h3)
    have h5 := Nat.mul_le_mul_right (Nat.card (KK a b c)) (Nat.succ_le_of_lt hi)
    rw [Nat.div_mul_cancel (card_dvd (a := a) (b := b) (c := c)).2] at h5
    have h6 := kpos (a := a) (b := b) (c := c)
    nlinarith

/-- From `g` on the face, along the point. -/
lemma arc {g : G} (hg : g ∈ Subgroup.closure ({a, c} : Set G)) (i : ℕ)
    (hi : i + 1 ≤ orderOf (b * c) / Nat.card (KK a b c)) :
    (fac a b c (gadget a c)).Reachable g (g * (b * c) ^ i) := by
  obtain ⟨-, hrb, hcout⟩ := gadget_edges R.I
  induction i with
  | zero => rw [pow_zero, mul_one]
  | succ i ih =>
    have h1 := (ih (by omega)).trans (hrb _)
    have h2 : g * (b * c) ^ i * b ∉ Subgroup.closure ({a, c} : Set G) := by
      rw [mul_assoc, Subgroup.mul_mem_cancel_left _ hg]
      exact R.not_mem i (by omega)
    have h3 := h1.trans (hcout _ h2)
    rwa [mul_assoc, mul_assoc, ← pow_succ] at h3

/-- From `g` on the face, around the point to the next vertex of the face. -/
lemma around {g : G} (hg : g ∈ Subgroup.closure ({a, c} : Set G)) :
    (fac a b c (gadget a c)).Reachable g (g * ((a * c) ^ u * c)) := by
  obtain ⟨-, hrb, hcout⟩ := gadget_edges R.I
  set q := orderOf (b * c) / Nat.card (KK a b c) with hq
  have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd (orderOf_pos _)
    (card_dvd (a := a) (b := b) (c := c)).2) kpos
  have h1 := (R.arc hg (q - 1) (by omega)).trans (hrb _)
  have h2 : (b * c) ^ (q - 1) * b = (a * c) ^ u * c := by
    rw [← R.hu, ← hq]
    conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
    simp only [mul_assoc, R.I.c2, mul_one]
  rwa [mul_assoc, h2] at h1

omit [Finite G] in
/-- The face visits `|ac|/k` points. -/
theorem card_pts [Fintype G] {Z : Finset (G ⧸ Subgroup.closure {b, c})}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
      ((e : G) : G ⧸ Subgroup.closure {b, c}) = p) :
    Z.card * Nat.card (KK a b c) = orderOf (a * c) := by
  have hcD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hbD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  let o : G ⧸ Subgroup.closure {b, c} := ((1 : G) : G ⧸ Subgroup.closure {b, c})
  have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Subgroup.zpowers (a * c)) o
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_zpowers] at h1
  have h2 : (Z : Set (G ⧸ Subgroup.closure {b, c})) =
      MulAction.orbit (Subgroup.zpowers (a * c)) o := by
    ext p
    rw [Finset.mem_coe, hZ, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨n, h | h⟩ := (mem_dihedral R.I.a2 R.I.c2).1 he
      · refine ⟨⟨(a * c) ^ n, n, rfl⟩, ?_⟩
        change (((a * c) ^ n * 1 : G) : G ⧸ Subgroup.closure {b, c}) = _
        rw [mul_one, h]
      · refine ⟨⟨(a * c) ^ n, n, rfl⟩, ?_⟩
        change (((a * c) ^ n * 1 : G) : G ⧸ Subgroup.closure {b, c}) = _
        rw [mul_one, h, QuotientGroup.mk_mul_of_mem _ hcD]
    · rintro ⟨⟨_, n, rfl⟩, rfl⟩
      refine ⟨(a * c) ^ n, (mem_dihedral R.I.a2 R.I.c2).2 ⟨n, Or.inl rfl⟩, ?_⟩
      change _ = (((a * c) ^ n * 1 : G) : G ⧸ Subgroup.closure {b, c})
      rw [mul_one]
  have h3 : Nat.card (MulAction.stabilizer (Subgroup.zpowers (a * c)) o) =
      Nat.card (KK a b c) := by
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, ?_⟩, fun x => ⟨⟨x.1, x.2.1⟩, ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨⟨x, n, rfl⟩, hx⟩ := x
      have h4 : (((a * c) ^ n * 1 : G) : G ⧸ Subgroup.closure {b, c}) = ((1 : G) : G ⧸ _) := hx
      have h5 := QuotientGroup.eq.1 h4.symm
      rw [mul_one, inv_one, one_mul] at h5
      obtain ⟨j, h | h⟩ := (mem_dihedral R.I.b2 R.I.c2).1 h5
      · exact ⟨j, h.symm⟩
      · exact absurd h (R.refl n j)
    · obtain ⟨x, -, j, rfl⟩ := x
      change (((b * c) ^ j * 1 : G) : G ⧸ Subgroup.closure {b, c}) = ((1 : G) : G ⧸ _)
      refine (QuotientGroup.eq.2 ?_).symm
      rw [mul_one, inv_one, one_mul]
      exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ hbD hcD) _
  rw [h3, ← h2] at h1
  rw [← h1]
  congr 1
  simp

end Rep0

namespace Rep
variable {u : ℤ} [Finite G] (R : Rep a b c u)
include R

/-- `gcd(l, u - 1) = 1`. -/
lemma cop' : IsCoprime (orderOf (a * c) : ℤ) (u - 1) := by
  obtain ⟨h1, -⟩ := Rep0.card_dvd (a := a) (b := b) (c := c)
  rw [← Nat.div_mul_cancel h1, Nat.cast_mul]
  refine IsCoprime.mul_left ?_ R.cop
  obtain ⟨t, ht⟩ := R.dvd_u
  exact ⟨t, -1, by rw [mul_comm t, ← ht]; ring⟩

/-- One turn: `g` and `g(ac)^(u-1)` are on one cycle. -/
lemma turn_step {g : G} (hg : g ∈ Subgroup.closure ({a, c} : Set G)) (n : ℤ) :
    (fac a b c (gadget a c)).Reachable g (g * (a * c) ^ n) := by
  obtain ⟨hv, -, -⟩ := gadget_edges R.I
  set E := Subgroup.closure ({a, c} : Set G) with hE
  have haE : a ∈ E := Subgroup.subset_closure (by simp)
  have hcE : c ∈ E := Subgroup.subset_closure (by simp)
  have hrE : a * c ∈ E := E.mul_mem haE hcE
  have hca : c * a = (a * c)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left R.I.a2, inv_eq_of_mul_eq_one_left R.I.c2]
  have one : ∀ g ∈ E, (fac a b c (gadget a c)).Reachable g (g * (a * c) ^ (u - 1)) := by
    intro g hg
    have h1 : g * ((a * c) ^ u * c) ∈ E := E.mul_mem hg (E.mul_mem (E.zpow_mem hrE _) hcE)
    have h2 := (R.around hg).trans (R.I.adj hv (s := a) (by simp) _ (by
      rw [gadget, ite_eq_left h1]; exact R.I.ac)).reachable
    rwa [mul_assoc, mul_assoc, hca, ← zpow_sub_one] at h2
  have many : ∀ t : ℕ, (fac a b c (gadget a c)).Reachable g (g * (a * c) ^ ((u - 1) * t)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := ih.trans (one _ (E.mul_mem hg (E.zpow_mem hrE _)))
      rwa [mul_assoc, ← zpow_add, show (u - 1) * (t : ℤ) + (u - 1) = (u - 1) * ((t + 1 : ℕ) : ℤ) by
        push_cast; ring] at this
  -- `n = (u - 1) t` modulo `l`, with `t` a natural number
  obtain ⟨x, y, hxy⟩ := R.cop'
  have hl : (0 : ℤ) < orderOf (a * c) := by exact_mod_cast orderOf_pos (a * c)
  have h1 := many ((n * y) % orderOf (a * c)).toNat
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hl.ne')] at h1
  have h2 : (a * c) ^ ((u - 1) * (n * y % orderOf (a * c))) = (a * c) ^ n := by
    rw [zpow_eq_zpow_iff_modEq]
    refine ((Int.mod_modEq _ _).mul_left _).trans ?_
    refine (Int.modEq_iff_dvd.2 ⟨n * x, ?_⟩)
    linear_combination (-n) * hxy
  rwa [h2] at h1

/-- **The number of cycles is one** if `gcd(k, u - 1) = 1`: switching the face gives one cycle
through all its points, and nothing changes elsewhere. -/
theorem good {Z : Set (G ⧸ Subgroup.closure {b, c})}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
      ((e : G) : G ⧸ Subgroup.closure {b, c}) = p) :
    HardCase.Good a b c Z ∅ (gadget a c) := by
  refine gadget_good_of R.I rfl hZ fun g hg => ?_
  have haE : a ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have hcE : c ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have h1 := (R.turn_step hg (-u)).trans
    (R.around (Subgroup.mul_mem _ hg (Subgroup.zpow_mem _ (Subgroup.mul_mem _ haE hcE) _)))
  rwa [mul_assoc, ← mul_assoc (_ ^ _), ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at h1

end Rep

/-- **Corollary 4** of `lovasz/FACE_ANY.md`, for any bound under which the forest exists. A finite
group is generated by three distinct involutions `a, b, c` with `(ab)³ = 1`. Let
`K = ⟨ac⟩ ∩ ⟨bc⟩` have `k` elements, `(bc)^(m/k) = (ac)^u` with `m = |bc|`, and let no power of `ac`
be of the form `(bc)^j c`. Let `gcd(k, u - 1) = 1`. If for even `v` the points of the face `⟨a, c⟩`
can be joined to all others by a forest of triples, there is a Hamilton cycle. -/
theorem hamilton_of_repeated {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (u : ℤ)
    (hu : (b * c) ^ (orderOf (b * c) / Nat.card (KK a b c)) = (a * c) ^ u)
    (hrefl : ∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c)
    (hcop : IsCoprime (Nat.card (KK a b c) : ℤ) (u - 1))
    (forest : Pts a b c (Subgroup.closure {b, c}) →
      Even (Nat.card (G ⧸ Subgroup.closure {b, c})) →
      ∀ Z : Finset (G ⧸ Subgroup.closure {b, c}),
        (∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
          ((e : G) : G ⧸ Subgroup.closure {b, c}) = p) →
        Z.card = orderOf (a * c) / Nat.card (KK a b c) →
        ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ Subgroup.closure {b, c})) S ∧
          2 * S.card + Z.card = Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  have R : Rep a b c u := ⟨⟨I, hu, hrefl⟩, hcop⟩
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hodd
  swap
  · exact HardCase.cycle_of_odd I ha hb hc hgen h3 (Nat.not_even_iff_odd.2 hodd)
  have HX : Hex a b (Subgroup.closure {b, c}) :=
    ⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) := Finset.univ.filter fun p =>
    ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure {b, c}) = p
  have hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
    ((e : G) : G ⧸ Subgroup.closure {b, c}) = p := fun p => by simp [Z]
  obtain ⟨S, hS, hSc⟩ := forest ⟨HX, I.c2, rfl, hgen, haD⟩ hv Z hZ (by
    rw [← R.card_pts hZ, Nat.mul_div_cancel _ Rep0.kpos])
  exact HX.hamiltonian I rfl ⟨_, (hZ _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩
    (R.good fun p => by rw [Finset.mem_coe]; exact hZ p) hS hSc

end Face

#print axioms Face.hamilton_of_repeated
