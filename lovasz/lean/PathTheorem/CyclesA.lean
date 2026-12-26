import PathTheorem.ContractSys
import PathTheorem.Main

/-! Theorem A of `lovasz/CYCLES.md`. -/

namespace PathTheorem

universe u

open HardCase
open TheoremD hiding Good Good.const Good.connected
open Classical

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {m : ℕ}

/-- The gadget of Theorem A: use the `a`-edges of `⟨a, c⟩` instead of its `c`-edges. -/
noncomputable def gadget (a c : G) (g : G) : G := if g ∈ Subgroup.closure {a, c} then c else a

/-- Under (H) the groups `⟨b, c⟩` and `⟨a, c⟩` meet in `⟨c⟩`. -/
lemma inter_two (I : Invs a b c) (hc : c ∈ D) (hfree : ∀ x ∈ D, a * x * a ∈ D → x = 1) :
    (∀ r ∈ Subgroup.zpowers (a * c), r ∈ D → r = 1) ∧
      ∀ x ∈ Subgroup.closure {a, c}, x ∈ D → x = 1 ∨ x = c := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have hinv : ∀ r ∈ Subgroup.zpowers (a * c), a * r * a = r⁻¹ := by
    rintro _ ⟨i, rfl⟩
    have h1 : a * (a * c) * a⁻¹ = (a * c)⁻¹ := by
      rw [ia, mul_inv_rev, ia, ic, ← mul_assoc a a, I.a2, one_mul]
    have h2 : a * (a * c) ^ i * a⁻¹ = (a * (a * c) * a⁻¹) ^ i := (conj_zpow).symm
    rw [ia] at h2
    change a * (a * c) ^ i * a = _
    rw [h2, ← ia, ia]
    rw [ia] at h1
    rw [h1, inv_zpow]
  have key : ∀ r ∈ Subgroup.zpowers (a * c), r ∈ D → r = 1 := fun r hr hrD =>
    hfree r hrD (by rw [hinv r hr]; exact D.inv_mem hrD)
  refine ⟨key, fun x hx hxD => ?_⟩
  have I' : Invs b a c := ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩
  rcases ((dihedral I').2.2 x).1 hx with h | h
  · exact Or.inl (key x h hxD)
  · right
    -- `x * c = a (a x) a * (a c)`
    have h1 : x * c = (a * (a * x) * a) * (a * c) := by
      simp only [mul_assoc]
      rw [← mul_assoc a a, I.a2, one_mul, ← mul_assoc a a, I.a2, one_mul]
    have h2 : x * c ∈ Subgroup.zpowers (a * c) := by
      rw [h1, hinv _ h]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h) (Subgroup.mem_zpowers _)
    have h3 := key _ h2 (D.mul_mem hxD hc)
    rw [← ic]; exact eq_inv_of_mul_eq_one_left h3

/-- What the gadget keeps: it is a 2-factor with all `b`-edges, and the `c`-edges outside `⟨a, c⟩`. -/
lemma gadget_edges (I : Invs a b c) : Valid a b c (gadget a c) ∧
    (∀ g, (fac a b c (gadget a c)).Reachable g (g * b)) ∧
    ∀ g ∉ Subgroup.closure ({a, c} : Set G), (fac a b c (gadget a c)).Reachable g (g * c) := by
  set E := Subgroup.closure ({a, c} : Set G) with hE
  have haE : a ∈ E := Subgroup.subset_closure (by simp)
  have hcE : c ∈ E := Subgroup.subset_closure (by simp)
  have hin : ∀ g ∈ E, gadget a c g = c := fun g hg => ite_eq_left hg
  have hout : ∀ g ∉ E, gadget a c g = a := fun g hg => ite_eq_right hg
  have hv : Valid a b c (gadget a c) := by
    intro g
    by_cases hg : g ∈ E
    · rw [hin g hg]; exact ⟨by simp, hin _ (E.mul_mem hg hcE)⟩
    · rw [hout g hg]
      exact ⟨by simp, hout _ fun h => hg ((Subgroup.mul_mem_cancel_right _ haE).1 h)⟩
  refine ⟨hv, fun g => (I.adj hv (s := b) (by simp) g ?_).reachable, fun g hg =>
    (I.adj hv (s := c) (by simp) g (by rw [hout g hg]; exact I.ac.symm)).reachable⟩
  by_cases hg : g ∈ E
  · rw [hin g hg]; exact I.bc
  · rw [hout g hg]; exact I.ab.symm

/-- The gadget is good if each `c`-edge that it removes is bypassed. -/
lemma gadget_good_of (I : Invs a b c) (hD : D = Subgroup.closure {b, c}) {Z : Set (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p)
    (hrcE : ∀ g ∈ Subgroup.closure ({a, c} : Set G),
      (fac a b c (gadget a c)).Reachable g (g * c)) :
    HardCase.Good a b c Z ∅ (gadget a c) := by
  obtain ⟨hv, hrb, hcout⟩ := gadget_edges I
  set E := Subgroup.closure ({a, c} : Set G) with hE
  have haE : a ∈ E := Subgroup.subset_closure (by simp)
  have hcE : c ∈ E := Subgroup.subset_closure (by simp)
  have hin : ∀ g ∈ E, gadget a c g = c := fun g hg => ite_eq_left hg
  have hout : ∀ g ∉ E, gadget a c g = a := fun g hg => ite_eq_right hg
  have hrc : ∀ g, (fac a b c (gadget a c)).Reachable g (g * c) := fun g =>
    if hg : g ∈ E then hrcE g hg else hcout g hg
  -- everything in `gD` is reachable
  have closed : ∀ (S : Set G), (∀ y ∈ S, y⁻¹ = y) → ∀ P : Set G,
      (∀ y ∈ S, ∀ g ∈ P, g * y ∈ P ∧ (fac a b c (gadget a c)).Reachable g (g * y)) →
      ∀ d ∈ Subgroup.closure S, ∀ g ∈ P, g * d ∈ P ∧
        (fac a b c (gadget a c)).Reachable g (g * d) := by
    intro S hS P hP d hd
    induction hd using Subgroup.closure_induction_right with
    | one => intro g hg; rw [mul_one]; exact ⟨hg, .refl _⟩
    | mul_right x _ y hy h =>
      intro g hg
      rw [← mul_assoc]
      obtain ⟨h1, h2⟩ := h g hg
      obtain ⟨h3, h4⟩ := hP y hy _ h1
      exact ⟨h3, h2.trans h4⟩
    | mul_inv_cancel x _ y hy h =>
      intro g hg
      rw [hS y hy, ← mul_assoc]
      obtain ⟨h1, h2⟩ := h g hg
      obtain ⟨h3, h4⟩ := hP y hy _ h1
      exact ⟨h3, h2.trans h4⟩
  have hDr : ∀ g g' : G, (g : G ⧸ D) = g' → (fac a b c (gadget a c)).Reachable g g' := by
    intro g g' h
    have h1 := (closed {b, c} (by
      rintro y (rfl | rfl)
      exacts [inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]) Set.univ (by
      rintro y (rfl | rfl) g -
      exacts [⟨trivial, hrb g⟩, ⟨trivial, hrc g⟩]) _ (hD ▸ QuotientGroup.eq.1 h) g trivial).2
    simpa using h1
  have hEr : ∀ e ∈ E, (fac a b c (gadget a c)).Reachable 1 e := by
    intro e he
    have h1 := (closed {a, c} (by
      rintro y (rfl | rfl)
      exacts [inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.c2]) (E : Set G) (by
      rintro y (rfl | rfl) g hg
      · exact ⟨E.mul_mem hg haE, (I.adj hv (s := y) (by simp) g (by
          rw [hin g hg]; exact I.ac)).reachable⟩
      · exact ⟨E.mul_mem hg hcE, hrc g⟩) e he 1 E.one_mem).2
    rwa [one_mul] at h1
  refine ⟨hv, hrb, hrc, fun g g' hg hg' => ?_, by simp, fun g => ?_⟩
  · obtain ⟨e, he, h1⟩ := (hZ _).1 hg
    obtain ⟨e', he', h2⟩ := (hZ _).1 hg'
    exact (hDr _ _ h1.symm).trans ((hEr e he).symm.trans ((hEr e' he').trans (hDr _ _ h2)))
  · by_cases hg : g ∈ E
    · exact Or.inr fun R hR => hR.1 _ ((hZ _).2 ⟨g, hg, rfl⟩) _
        ((hZ _).2 ⟨g * a, E.mul_mem hg haE, rfl⟩)
    · exact Or.inl (hout g hg)

/-- The gadget joins the cycles of the points of `⟨a, c⟩` into one and changes nothing else. -/
lemma gadget_good [Finite G] (I : Invs a b c) (hD : D = Subgroup.closure {b, c})
    (hfree : ∀ x ∈ D, a * x * a ∈ D → x = 1) {Z : Set (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) :
    HardCase.Good a b c Z ∅ (gadget a c) := by
  have hb : b ∈ D := hD ▸ Subgroup.subset_closure (by simp)
  have hc : c ∈ D := hD ▸ Subgroup.subset_closure (by simp)
  obtain ⟨-, hrb, hcout⟩ := gadget_edges I
  refine gadget_good_of I hD hZ fun g hg => ?_
  set E := Subgroup.closure ({a, c} : Set G) with hE
  -- go around the cycle of `gD` the other way
  have hpos := orderOf_pos (b * c)
  have step : ∀ i : ℕ, i + 1 ≤ orderOf (b * c) →
      (fac a b c (gadget a c)).Reachable g (g * (b * c) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [pow_zero, mul_one]
    | succ i ih =>
      intro hi
      have h1 := (ih (by omega)).trans (hrb _)
      have h2 : g * (b * c) ^ i * b ∉ E := by
        intro h
        rw [mul_assoc, Subgroup.mul_mem_cancel_left _ hg] at h
        have hbc : (b * c) ^ i * b ∈ D := D.mul_mem (D.pow_mem (D.mul_mem hb hc) i) hb
        rcases (inter_two I hc hfree).2 _ h hbc with h | h
        · -- `(bc)^i = b` is impossible
          have h3 : (b * c) ^ i = b := by
            rw [eq_inv_of_mul_eq_one_left h, inv_eq_of_mul_eq_one_left I.b2]
          have h4 := Subgroup.pow_mem (Subgroup.zpowers (b * c)) (Subgroup.mem_zpowers _) i
          rw [h3] at h4
          exact (dihedral I).1 h4
        · have h3 : (b * c) ^ (i + 1) = 1 := by
            rw [pow_succ, ← mul_assoc, h, I.c2]
          have := Nat.le_of_dvd (Nat.succ_pos _) (orderOf_dvd_of_pow_eq_one h3)
          omega
      have h3 := h1.trans (hcout _ h2)
      rwa [mul_assoc, mul_assoc, ← pow_succ] at h3
  have h1 := (step (orderOf (b * c) - 1) (by omega)).trans (hrb _)
  have h2 : (b * c) ^ (orderOf (b * c) - 1) * b = c := by
    have h3 : (b * c) ^ (orderOf (b * c) - 1) * (b * c) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [← mul_assoc] at h3
    rw [eq_inv_of_mul_eq_one_left h3, inv_eq_of_mul_eq_one_left I.c2]
  rwa [mul_assoc, h2] at h1

/-- `⟨a, c⟩` visits `|ac|` points. -/
lemma card_visited [Fintype G] (I : Invs a b c) (hc : c ∈ D)
    (hfree : ∀ x ∈ D, a * x * a ∈ D → x = 1) {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) :
    Z.card = orderOf (a * c) := by
  have I' : Invs b a c := ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩
  rw [← Nat.card_zpowers, Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (r : Subgroup.zpowers (a * c)) _ => ((r.1 : G) : G ⧸ D))
    (fun r _ => (hZ _).2 ⟨r.1, ((dihedral I').2.2 _).2 (Or.inl r.2), rfl⟩) (fun r _ r' _ h => ?_)
    (fun p hp => ?_)
  · have h1 := (inter_two I hc hfree).1 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ r.2) r'.2)
      (QuotientGroup.eq.1 h)
    exact Subtype.ext (inv_mul_eq_one.1 h1)
  · obtain ⟨e, he, rfl⟩ := (hZ p).1 hp
    rcases ((dihedral I').2.2 e).1 he with h | h
    · exact ⟨⟨e, h⟩, Finset.mem_univ _, rfl⟩
    · have h1 : e * c = (a * (a * e) * a) * (a * c) := by
        simp only [mul_assoc]
        rw [← mul_assoc a a, I.a2, one_mul, ← mul_assoc a a, I.a2, one_mul]
      refine ⟨⟨e * c, ?_⟩, Finset.mem_univ _, QuotientGroup.mk_mul_of_mem e hc⟩
      rw [h1]
      exact Subgroup.mul_mem _ ((dihedral I').2.1 _ h) (Subgroup.mem_zpowers _)

/-- **Theorem A** of `lovasz/CYCLES.md`. A finite group is generated by three distinct involutions
`a, b, c` with `(ab)³ = 1`, `D = ⟨b, c⟩` meets `aDa` only in 1, `|bc| ≥ 18`, and `|ac|` is even and
at most `|bc|/2`. Then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_cycle_of_even [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : 18 ≤ orderOf (b * c)) (hl : Even (orderOf (a * c)))
    (hlm : 2 * orderOf (a * c) ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  rcases Nat.even_or_odd (Nat.card (G ⧸ Subgroup.closure {b, c})) with hv | hodd
  swap
  · refine hamilton_cycle_of_odd a b c ha hb hc hab hac hbc hgen h3 ?_
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {b, c})
    rw [card_dihedral I] at h1
    rwa [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))]
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have HX : Hex a b (Subgroup.closure {b, c}) := ⟨I.a2, I.b2, braid_of_pow I h3, hbD⟩
  have H : Free2 a b c (Subgroup.closure {b, c}) (orderOf (b * c)) :=
    ⟨⟨HX, I.c2, rfl, hgen, haD⟩, hfree, card_dihedral I⟩
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) := Finset.univ.filter fun p =>
    ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure {b, c}) = p
  have hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
    ((e : G) : G ⧸ Subgroup.closure {b, c}) = p := fun p => by simp [Z]
  have hcard := card_visited I hcD hfree hZ
  have hpos := orderOf_pos (a * c)
  have hl2 : 2 ≤ orderOf (a * c) := by obtain ⟨k, hk⟩ := hl; omega
  obtain ⟨S, hS, hSc⟩ := H.contraction (Z := Z) hm hv (hcard ▸ hl)
    (hcard ▸ hl2) (hcard ▸ hlm)
  exact HX.hamiltonian I rfl (Finset.card_pos.1 (by omega)) (gadget_good I rfl hfree
    fun p => by rw [Finset.mem_coe]; exact hZ p) hS hSc

/-- Theorem A with the roles of `a` and `b` exchanged. -/
theorem hamilton_cycle_of_even' [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {a, c}, b * x * b ∈ Subgroup.closure {a, c} → x = 1)
    (hm : 18 ≤ orderOf (a * c)) (hl : Even (orderOf (b * c)))
    (hlm : 2 * orderOf (b * c) ≤ orderOf (a * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hs : ({a, b, c} : Set G) = {b, a, c} := Set.insert_comm a b {c}
  have I := invs_of_order ha hb hc hab hac hbc
  rw [hs] at hgen ⊢
  refine hamilton_cycle_of_even b a c hb ha hc hab.symm hbc hac hgen ?_ hfree hm hl hlm
  have : (b * a) ^ 3 = ((a * b) ^ 3)⁻¹ := by
    rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
  rw [this, h3, inv_one]

end PathTheorem

#print axioms PathTheorem.hamilton_cycle_of_even
#print axioms PathTheorem.hamilton_cycle_of_even'
#print axioms PathTheorem.Free2.contraction
