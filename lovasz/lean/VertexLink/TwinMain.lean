import VertexLink.Twin
import VertexLink.Theorems

/-! Theorem D of `lovasz/VERTEX_LINK.md`: the Hamilton cycle when each point has exactly one twin. -/

namespace VertexLink

open Finset HardCase Rim
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G]

namespace Cls
variable {a b c s : G} {D : Subgroup G} {m j n : ℕ} (C : Cls a b c s D m j) (hm : m = 2 * n) (hn : 8 ≤ n)
  (hT : ∃ u : G ⧸ D, u ≠ ((1 : G) : G ⧸ D) ∧ ∀ y, Twin a D ((1 : G) : G ⧸ D) y ↔ y = ((1 : G) : G ⧸ D) ∨ y = u)
include C hm hn hT

/-- The two crossing hexagons: the point of the first one off the face is `w = csbaD`, that of the second one is the
twin of `w`. -/
lemma cross (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (irr : ∀ p, ¬ FaceAny.Arc a D p p)
    (hw : ∀ p, FaceAny.Arc a D ((c * s * b * a : G) : G ⧸ D) p ↔ ∃ i : ℕ, p = ((c * a) ^ i : G)) :
    ∃ s₁ s₂ s₃ s₄, Cross a b c D m j m s₁ s₂ s₃ s₄ ∧
      ((row a b c m s₁ * b * a : G) : G ⧸ D) = ((c * s * b * a : G) : G ⧸ D) ∧
      ((row a b c m s₃ * b * a : G) : G ⧸ D) = (b * c) ^ n • ((c * s * b * a : G) : G ⧸ D) := by
  have hj := C.j2; have hjm := C.jm; have hj3 := C.j3
  obtain ⟨i, hi2, him, key⟩ := C.second hm hn hT χ xa xb xc fun p hp => (hw p).1 hp
  set z := (b * c) ^ n with hz
  set w : G ⧸ D := ((c * s * b * a : G) : G ⧸ D) with hwd
  have wq : w = ((b * c) ^ (j - 1) * a : G) := C.w_eq
  have zw : z • w = (((b * c) ^ (j - 1 + n) * a : G) : G ⧸ D) := by
    rw [wq]
    change ((z * ((b * c) ^ (j - 1) * a) : G) : G ⧸ D) = _
    rw [hz, ← mul_assoc, ← pow_add, add_comm]
  have Tw : Twin a D w (z • w) := by rw [zw, wq]; exact C.twin_ρ hm hn hT _
  have wne : w ≠ z • w := fun h => by
    rw [zw] at h
    have h1 := h.symm.trans wq
    have h2 := C.twin_ne' hm hn hT ((b * c) ^ (j - 1) * a)
    refine h2 (Eq.trans ?_ h1)
    congr 1
    calc (b * c) ^ (j - 1) * a * (a * (b * c) ^ n * a) = (b * c) ^ (j - 1) * (a * (a * ((b * c) ^ n * a))) := by
          simp only [mul_assoc]
      _ = _ := by rw [C.aa, pow_add, mul_assoc]
  -- the first hexagon at `D`
  have E1 : (b * c) ^ (m - j) * a = c * a * ((b * c) ^ (j - 1) * b) := by
    rw [← C.r_eq, ← C.cr_eq, mul_assoc c, C.comm]; simp only [mul_assoc]
  have W1 : ((b * c) ^ (m - j) * b * a : G) = c * s * b * a := by rw [← C.cr_eq, ← C.hs]
  have caw : ∀ k : ℕ, (((c * a) ^ k * (c * s * b * a) : G) : G ⧸ D) = w := fun k => by
    rw [C.conj_pow]; exact QuotientGroup.mk_mul_of_mem _ (C.bsD k)
  have offw : ∀ x : G, ((x : G) : G ⧸ D) = w ∨ ((x : G) : G ⧸ D) = z • w → ∀ i : ℕ, ((c * a) ^ i)⁻¹ * x ∉ D := by
    intro x hx i h
    have h1 : ((x : G) : G ⧸ D) = ((c * a) ^ i : G) := (QuotientGroup.eq.2 h).symm
    have h2 : FaceAny.Arc a D w (x : G ⧸ D) := (hw _).2 ⟨i, h1⟩
    rcases hx with hx | hx
    · rw [hx] at h2; exact irr _ h2
    · rw [hx] at h2; exact irr _ ((Tw _).1 h2)
  -- the statement for any numbers with the right flags
  have build : ∀ s₁ s₂ s₃ s₄ i₀ : ℕ, s₁ < s₃ → s₃ < s₂ → s₂ < s₄ → s₄ < s₁ + m * m →
      row a b c m s₁ = (c * a) ^ i₀ * (b * c) ^ (m - j) → row a b c m s₂ = (c * a) ^ (i₀ + 1) * (b * c) ^ (j - 1) →
      row a b c m s₃ = z * (b * c) ^ (m - j) → row a b c m s₄ = (c * a) ^ i * (z * (b * c) ^ (j - 1)) →
      (∀ s, s = s₁ ∨ s = s₂ ∨ s = s₃ ∨ s = s₄ → 0 < s % m ∧ s % m + 1 < m) →
      ∃ s₁ s₂ s₃ s₄, Cross a b c D m j m s₁ s₂ s₃ s₄ ∧
        ((row a b c m s₁ * b * a : G) : G ⧸ D) = w ∧ ((row a b c m s₃ * b * a : G) : G ⧸ D) = z • w := by
    intro s₁ s₂ s₃ s₄ i₀ h1 h2 h3 h4 r1 r2 r3 r4 hmid
    have p1 : ((row a b c m s₁ * b * a : G) : G ⧸ D) = w := by
      rw [r1, show (c * a) ^ i₀ * (b * c) ^ (m - j) * b * a = (c * a) ^ i₀ * ((b * c) ^ (m - j) * b * a) by
        simp only [mul_assoc], W1]
      exact caw _
    have p3 : ((row a b c m s₃ * b * a : G) : G ⧸ D) = z • w := by
      rw [r3, show z * (b * c) ^ (m - j) * b * a = z * ((b * c) ^ (m - j) * b * a) by simp only [mul_assoc], W1]
      rfl
    refine ⟨s₁, s₂, s₃, s₄, { C.toBase with
      l3 := by omega
      pow := C.ca_m
      dist := fun i h1 h2 h => by
        have h3 : (((c * a) ^ i : G) : G ⧸ D) = ((c * a) ^ 0 : G) := by
          rw [pow_zero]; exact (QuotientGroup.eq.2 (by simpa using h)).symm
        rw [C.face_point, C.face_point] at h3
        have := (C.rot (c * s * b * a)).inj i h2 0 (by omega) h3
        omega
      h13 := h1
      h32 := h2
      h24 := h3
      h41 := h4
      e₁ := by rw [r1, r2, mul_assoc, E1, pow_succ]; simp only [mul_assoc]
      e₂ := by
        rw [r3, r4, mul_assoc, E1, ← mul_assoc z, key]; simp only [mul_assoc]
      mid := hmid
      off₁ := offw _ (Or.inl p1)
      off₂ := offw _ (Or.inr p3)
      ne := fun h => wne (p1.symm.trans ((QuotientGroup.eq.2 h).trans p3)) }, p1, p3⟩
  have hm0 : 0 < m := by omega
  have hi1 : m * 2 ≤ m * i := Nat.mul_le_mul_left m hi2
  have hi3 : m * i + m * 2 ≤ m * m := by rw [← mul_add]; exact Nat.mul_le_mul_left m him
  have md : ∀ i k, k < m → (m * i + k) % m = k := fun i k hk => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have ρρ : ∀ k k', k ≡ k' [MOD m] → (b * c) ^ k = (b * c) ^ k' := fun k k' h => by
    rw [← C.ord] at h; exact pow_eq_pow_iff_modEq.2 h
  rcases hj3 with h | h
  · -- `3j = m + 2`
    have hmm : m * (m - 1) + m = m * m := by
      conv_rhs => rw [show m = m - 1 + 1 by omega]
      rw [show m - 1 + 1 = m by omega, ← Nat.mul_succ]; congr 1; omega
    refine build (m * (m - 1) + (m - j)) (m * m + (j - 1)) (m * m + (n - j)) (m * (m + i) + (j - 1 + n)) (m - 1)
      (by omega) (by omega) (by rw [mul_add]; omega) (by rw [mul_add]; omega) (row_eq (by omega)) ?_ ?_ ?_ ?_
    · rw [row_eq (by omega), Nat.sub_add_cancel (by omega)]
    · rw [row_eq (by omega), C.ca_m, one_mul, hz, ← pow_add]
      refine ρρ _ _ ?_
      rw [show n + (m - j) = n - j + m by omega]; exact (Nat.add_mod_right _ _).symm
    · rw [row_eq (by omega), pow_add, C.ca_m, one_mul, hz, ← pow_add, add_comm n]
    · rintro s (rfl | rfl | rfl | rfl) <;> rw [md _ _ (by omega)] <;> omega
  · -- `3j = 2m + 2`
    refine build (m * 0 + (m - j)) (m * 1 + (j - 1)) (m * 0 + (m - j + n)) (m * i + (j - 1 + n - m)) 0
      (by omega) (by omega) (by omega) (by omega) (row_eq (by omega)) (row_eq (by omega)) ?_ ?_ ?_
    · rw [row_eq (by omega), pow_zero, one_mul, hz, ← pow_add, add_comm]
    · rw [row_eq (by omega), hz, ← pow_add]
      congr 1
      refine ρρ _ _ ?_
      rw [show n + (j - 1) = j - 1 + n - m + m by omega]; exact (Nat.add_mod_right _ _).symm
    · rintro s (rfl | rfl | rfl | rfl) <;> rw [md _ _ (by omega)] <;> omega

/-- **Theorem D**, in the setting of `Cls`. -/
theorem hamilton_twin [Fintype G] [DecidableEq G] {J₀ J J₁ : ℕ} (H : Surf G (FaceAny.Arc a D) m J₀ J₁)
    (hJ : ∀ x y, ¬ Twin a D x y → ¬ FaceAny.Arc a D x y →
      (nb (FaceAny.Arc a D) x ∩ nb (FaceAny.Arc a D) y).card ≤ J)
    (h1 : 4 * J ≤ m + 16) (h2 : 4 * J₁ ≤ m + 16) (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hv : Even (Nat.card (G ⧸ D))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hj := C.j2; have hjm := C.jm; have hj3 := C.j3
  have Q := C.pairs hm hn hT
  have H' : Surf G (FaceAny.Arc a (pairGroup a D)) n (J / 2) (J₁ / 2) :=
    Q.surf (by omega) (hm ▸ H) fun x y hne => hJ x y fun h => hne (toPair_eq.2 h)
  obtain ⟨s₁, s₂, s₃, s₄, L, p1, p3⟩ := C.cross hm hn hT χ xa xb xc H.arc.irr (C.nb_w H)
  set E := FaceAny.Arc a D with hE
  set w : G ⧸ D := ((c * s * b * a : G) : G ⧸ D) with hw
  have Tw : Twin a D w ((b * c) ^ n • w) := by
    have e : (b * c) ^ n • w = (((b * c) ^ (j - 1 + n) * a : G) : G ⧸ D) := by
      rw [hw, C.w_eq]
      change (((b * c) ^ n * ((b * c) ^ (j - 1) * a) : G) : G ⧸ D) = _
      rw [← mul_assoc, ← pow_add, add_comm]
    rw [e, hw, C.w_eq]; exact C.twin_ρ hm hn hT _
  set w' : G ⧸ D := (b * c) ^ n • w with hw'
  have wne : w ≠ w' := fun h => L.ne (QuotientGroup.eq.1 (by rw [p1, p3]; exact h))
  let Z : Finset (G ⧸ D) := univ.filter fun x => Cross.OnZ a b c D m s₁ s₃ x
  have hZ' : ∀ x, x ∈ Z ↔ Cross.OnZ a b c D m s₁ s₃ x := fun x => by simp [Z]
  have hZ : ∀ x, x ∈ Z ↔ E w x ∨ x = w ∨ x = w' := fun x => by
    rw [hZ', Cross.OnZ, p1, p3, ← C.nb_w H]
  have wZ : w ∈ Z := (hZ _).2 (Or.inr (Or.inl rfl))
  have NZ : nb E w ⊆ Z := fun x hx => (hZ x).2 (Or.inl (mem_nb.1 hx))
  have hcard : Z.card = 2 * n + 2 := by
    have : Z = insert w (insert w' (nb E w)) := by
      ext x; rw [hZ, mem_insert, mem_insert, mem_nb]; tauto
    rw [this, card_insert_of_notMem, card_insert_of_notMem, H.deg, hm]
    · exact fun h => H.arc.irr _ ((Tw _).1 (mem_nb.1 h))
    · rw [mem_insert, not_or]
      exact ⟨wne, fun h => H.arc.irr _ (mem_nb.1 h)⟩
  have hD2 : Nat.card D = 2 * m := by rw [C.hD, PathTheorem.card_dihedral C.I, C.ord]
  have T : Tight a b D Z := by
    refine ⟨⟨w, wZ⟩, fun x hx => ?_, fun K P hZK h1' h2' h3' h4' h5' => ?_⟩
    · have : ∃ z ∈ Z, E x z := by
        obtain ⟨f, R⟩ := H.rot w
        have h0 := R.at' 0
        rcases (hZ x).1 hx with h | rfl | rfl
        · exact ⟨w, wZ, H.symm _ _ h⟩
        · exact ⟨_, (hZ _).2 (Or.inl h0), h0⟩
        · exact ⟨_, (hZ _).2 (Or.inl h0), (Tw _).1 h0⟩
      obtain ⟨z, hz, g, h1, rfl⟩ := this
      exact ⟨g, h1, hz⟩
    · have hP : Parts E K P := ⟨h1', h2', h3', fun C hC x hx y hxy => by
        obtain ⟨g, rfl, rfl⟩ := hxy
        exact h4' C hC g hx⟩
      have h6 := C.inner_ge (hZK wZ) fun x hx => hZK ((hZ x).2 (Or.inl hx))
      rw [hcard]
      refine Q.parts_le hn (by omega) (by omega) (by omega) H' (w := w) (fun x hx => ?_) (NZ.trans hZK) hP ?_
      · have hx := (toPair_eq.1 hx).symm
        refine hZK ((hZ x).2 (Or.inr ?_))
        by_contra hcon
        push Not at hcon
        exact hcon.1 ((Q.pair wne (toPair_eq.2 Tw) (toPair_eq.2 hx.symm)).resolve_right hcon.2)
      · rw [hD2] at h5' h6
        have h7 : 2 * m * (2 * P.card + 3) ≤ 2 * m * K.card := by nlinarith
        exact Nat.le_of_mul_le_mul_left h7 (by omega)
  obtain ⟨F, hF1, hF2⟩ := ShortRel.diamond_forest C.setting Z (Or.inr T) (by
    rw [hcard, ← Nat.card_eq_fintype_card]
    have h1 : Even (2 * n + 2) := ⟨n + 1, by ring⟩
    rw [add_right_comm]; exact (hv.add h1).add_one)
  exact C.hex.hamiltonian C.I C.hD ⟨w, wZ⟩ (L.good fun x => by rw [Finset.mem_coe]; exact hZ' x) hF1 hF2

end Cls

/-- **Theorem D** of `lovasz/VERTEX_LINK.md`, with better numbers. Let `m = |bc| ≥ 16`. Each point has exactly one twin
(another point with the same neighbours), and two points that are not twins have at most `m/4 + 4` common neighbours.
Then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem theoremD {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {j : ℕ} (S : Setup a b c j)
    (hm : 16 ≤ orderOf (b * c))
    (hT : ∃! y : G ⧸ Subgroup.closure {b, c}, y ≠ (1 : G) ∧ Twin a (Subgroup.closure {b, c}) (1 : G) y)
    (h : ∀ x y : G ⧸ Subgroup.closure {b, c}, ¬ Twin a (Subgroup.closure {b, c}) x y →
      4 * common a (Subgroup.closure {b, c}) x y ≤ orderOf (b * c) + 16) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases S.cls (by omega) with h' | ⟨hv, s, i, C⟩
  · exact h'
  have I := PathTheorem.invs_of_order S.ha S.hb S.hc S.hab S.hac S.hbc
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c S.ha S.hb S.hc S.hab S.hac S.hbc S.gen S.h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I S.gen hbip
  obtain ⟨n, hn⟩ := S.even
  set D := Subgroup.closure {b, c} with hD
  have H := C.surf' (J := orderOf (b * c)) fun x y _ _ => by
    rw [← common_eq]
    refine (card_le_card inter_subset_left).trans (le_of_eq ?_)
    have := (FaceAny.arcTr C.pts).out x
    rw [C.deg] at this; exact this
  have hne : ¬ Twin a D ((1 : G) : G ⧸ D) (a : G) := fun ht =>
    H.arc.irr _ ((ht _).1 ⟨1, rfl, by rw [one_mul]⟩)
  obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ := hT
  refine C.hamilton_twin (n := n) (J := (orderOf (b * c) + 16) / 4) (by omega) (by omega) ⟨u, hu, fun y => ⟨fun hy => ?_, ?_⟩⟩ H
    (fun x y h1 _ => ?_) (by omega) (h _ _ hne) χ xa xb xc hv
  · by_cases hy1 : y = ((1 : G) : G ⧸ D)
    · exact Or.inl hy1
    · exact Or.inr (huniq y ⟨hy1, hy⟩)
  · rintro (rfl | rfl)
    · exact fun _ => Iff.rfl
    · exact hu'
  · rw [common_eq]; have := h x y h1; omega

end VertexLink

#print axioms VertexLink.theoremD
