import OverlapOrder3.Far

/-! The way from an edge that enters a set `R` of hexagons to the nearest edge from `R` to the closed
walk. Each hexagon on a shortest way has a third edge. It leaves `R`, or it leads to a hexagon of `R` off
the way, and different hexagons of the way have different ones. So the way is short. -/

set_option linter.unusedSectionVars false

namespace ChainsMod

open HexMap Order3 Order3.Trio

universe u

section
variable {G : Type u} [Fintype G] [DecidableEq G] (H : Zig G) (R : Finset G) (x : G)

/-- The hexagons that are at most `n` steps in `R` away from the hexagon of `x`. -/
def lay : ℕ → Finset G
  | 0 => H.hex3 x
  | n + 1 => lay n ∪ ((lay n).filter fun g => H.α g ∈ R).biUnion fun g => H.hex3 (H.α g)

/-- The number of steps in `R` from the hexagon of `x`. -/
noncomputable def dis (g : G) : ℕ := sInf {n | g ∈ lay H R x n}

variable {H R x}

lemma lay_succ {n : ℕ} {g : G} : g ∈ lay H R x (n + 1) ↔
    g ∈ lay H R x n ∨ ∃ y ∈ lay H R x n, H.α y ∈ R ∧ H.hx g = H.hx (H.α y) := by
  simp only [lay, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, H.mem_hex3, and_assoc]

lemma lay_TC (n : ℕ) : TC H (lay H R x n) := by
  induction n with
  | zero => exact H.hex3_TC x
  | succ n ih =>
    intro g hg
    rw [lay_succ] at hg ⊢
    exact hg.imp (ih g) fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2, by rw [H.hex_t, h3]⟩

lemma lay_mono {n k : ℕ} (h : n ≤ k) : lay H R x n ⊆ lay H R x k := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact fun g hg => lay_succ.2 (Or.inl (ih hg))

lemma lay_ball (n : ℕ) : lay H R x n ⊆ ball H x n := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    intro g hg
    rcases lay_succ.1 hg with h | ⟨y, h1, -, h3⟩
    · exact Finset.mem_union_left _ (ih h)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, ih h1, H.mem_hex3.2 h3⟩)

variable (hR : TC H R) (hc : Con H x R)
include hR hc

lemma lay_all {g : G} (hg : g ∈ R) : g ∈ lay H R x (dis H R x g) := by
  classical
  have h1 : R ⊆ Finset.univ.filter fun g => ∃ n, g ∈ lay H R x n := by
    refine hc.2 _ (fun g hg => ?_) (by simpa using ⟨0, H.mem_hex3.2 rfl⟩) fun g hg _ h3 => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact hg.imp fun n h => lay_TC n g h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      obtain ⟨n, hn⟩ := hg
      exact ⟨n + 1, lay_succ.2 (Or.inr ⟨g, hn, h3, rfl⟩)⟩
  have h2 : ∃ n, g ∈ lay H R x n := by simpa using h1 hg
  exact Nat.sInf_mem (s := {n | g ∈ lay H R x n}) h2

omit hR hc in
lemma dis_le {g : G} {n : ℕ} (h : g ∈ lay H R x n) : dis H R x g ≤ n := Nat.sInf_le h

lemma dis_hx {g k : G} (hg : g ∈ R) (e : H.hx g = H.hx k) : dis H R x g = dis H R x k := by
  have key : ∀ {g k : G}, g ∈ R → H.hx g = H.hx k → dis H R x k ≤ dis H R x g := fun {g k} h1 h2 =>
    dis_le (H.hex3_sub (lay_TC _) (lay_all hR hc h1) (H.mem_hex3.2 h2.symm))
  exact le_antisymm (key (H.hex3_sub hR hg (H.mem_hex3.2 e.symm)) e.symm) (key hg e)

lemma dis_step {g : G} (hg : g ∈ R) (ha : H.α g ∈ R) : dis H R x (H.α g) ≤ dis H R x g + 1 :=
  dis_le (lay_succ.2 (Or.inr ⟨g, lay_all hR hc hg, ha, rfl⟩))

/-- A shortest way. -/
lemma way (n : ℕ) : ∀ g ∈ R, dis H R x g = n → ∃ p : ℕ → G, p n = g ∧ ∀ i < n,
    p i ∈ R ∧ H.α (p i) ∈ R ∧ dis H R x (p i) = i ∧ H.hx (H.α (p i)) = H.hx (p (i + 1)) := by
  induction n with
  | zero => exact fun g _ _ => ⟨fun _ => g, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro g hg hn
    have h1 := lay_all hR hc hg
    rw [hn] at h1
    rcases lay_succ.1 h1 with h2 | ⟨y, h2, h3, h4⟩
    · have := dis_le h2; omega
    have hy : y ∈ R := by
      have h5 : ∀ k, lay H R x k ⊆ R := fun k => by
        induction k with
        | zero => exact H.hex3_sub hR hc.1
        | succ k ih =>
          intro z hz
          rcases lay_succ.1 hz with h | ⟨w, -, h6, h7⟩
          · exact ih h
          · exact H.hex3_sub hR h6 (H.mem_hex3.2 h7)
      exact h5 n h2
    have hyn : dis H R x y = n := by
      have h5 := dis_le h2
      have h6 := dis_step hR hc hy h3
      rw [← dis_hx hR hc hg h4, hn] at h6
      omega
    obtain ⟨p, p1, p2⟩ := ih y hy hyn
    refine ⟨Function.update p (n + 1) g, by simp, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact p2 i h
    · rw [Function.update_of_ne (by omega), Function.update_self, p1]
      exact ⟨hy, h3, hyn, h4.symm⟩

end

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {T : Trio G} {m : ℕ}

/-- **The nearest site.** -/
theorem near_site (B : Big T m) (hm : 3 ≤ m) (ht : 2 < orderOf T.t) {R : Finset G}
    (hR : TC T.zig R) (hRV : R ⊆ T.zig.V) {x : G} (hc : Con T.zig x R)
    (hx : x ∈ cut T.zig T.zig.V R) (hs : (T.zig.sites R).Nonempty) :
    ∃ s ∈ T.zig.sites R, ∃ n, s ∈ ball T.zig x n ∧
      6 * (n + 1) ≤ R.card + 3 * (cut T.zig T.zig.V R).card := by
  classical
  obtain ⟨s, hs1, hmin⟩ := Finset.exists_min_image (T.zig.sites R) (dis T.zig R x) hs
  obtain ⟨hsR, hsV⟩ := Finset.mem_filter.1 hs1
  set δ := dis T.zig R x with hδ
  obtain ⟨d, hd⟩ : ∃ d, δ s = d := ⟨_, rfl⟩
  refine ⟨s, hs1, d, ?_, ?_⟩
  · rw [← hd]; exact lay_ball _ (lay_all hR hc hsR)
  obtain ⟨p, p1, p2⟩ := way hR hc d s hsR hd
  have pR : ∀ i ≤ d, p i ∈ R := fun i hi => by
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    exacts [(p2 i h).1, p1 ▸ hsR]
  have pδ : ∀ i ≤ d, δ (p i) = i := fun i hi => by
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    exacts [(p2 i h).2.2.1, by rw [p1, hd]]
  -- the edge by which the way comes
  let b : ℕ → G := fun i => if i = 0 then x else T.zig.α (p (i - 1))
  have b1 : ∀ i, b (i + 1) = T.zig.α (p i) := fun i => by simp [b]
  have bh : ∀ i < d, T.zig.hx (b i) = T.zig.hx (p i) := by
    intro i hi
    rcases i with _ | i
    · have h1 := lay_all hR hc (pR 0 (by omega))
      change p 0 ∈ lay T.zig R x (δ (p 0)) at h1
      rw [pδ 0 (by omega)] at h1
      exact (T.zig.mem_hex3.1 h1).symm
    · rw [b1]; exact (p2 i (by omega)).2.2.2
  have bne : ∀ i < d, b i ≠ p i := by
    intro i hi h
    rcases i with _ | i
    · have h : x = p 0 := h
      exact (mem_cut.1 hx).2.2 (h ▸ (p2 0 hi).2.1)
    · rw [b1] at h
      have h1 := pδ i (by omega)
      have h2 := dis_step hR hc (pR (i + 1) (by omega)) (p2 (i + 1) hi).2.1
      have h3 := pδ (i + 2) (by omega)
      rw [← h, T.zig.aa] at h2
      have h4 : δ (T.zig.α (p (i + 1))) = δ (p (i + 2)) :=
        dis_hx hR hc (p2 (i + 1) hi).2.1 (p2 (i + 1) hi).2.2.2
      rw [← h, T.zig.aa] at h4
      omega
  -- the third edge
  have ex : ∀ i, ∃ t, i < d → T.zig.hx t = T.zig.hx (p i) ∧ t ≠ p i ∧ t ≠ b i := by
    intro i
    by_cases hi : i < d
    · have h1 : (T.zig.hex3 (p i) \ {p i, b i}).Nonempty := by
        rw [← Finset.card_pos]
        have h2 := Finset.le_card_sdiff {p i, b i} (T.zig.hex3 (p i))
        have h3 := Finset.card_le_two (a := p i) (b := b i)
        rw [T.zig.hex3_card] at h2; omega
      obtain ⟨t, h2⟩ := h1
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      exact ⟨t, fun _ => ⟨T.zig.mem_hex3.1 h2.1, h2.2.1, h2.2.2⟩⟩
    · exact ⟨x, fun h => absurd h hi⟩
  choose t ht1 using ex
  have tR : ∀ i < d, t i ∈ R := fun i hi =>
    T.zig.hex3_sub hR (pR i hi.le) (T.zig.mem_hex3.2 (ht1 i hi).1)
  have tδ : ∀ i < d, δ (t i) = i := fun i hi =>
    (dis_hx hR hc (tR i hi) (ht1 i hi).1).trans (pδ i hi.le)
  have par : ∀ i < d, T.χ (p (i + 1)) = - T.χ (p i) := fun i hi => by
    rw [← x_hx (p2 i hi).2.2.2, x_α]
  -- the hexagons behind the third edges are not on the way
  have off : ∀ i < d, T.zig.α (t i) ∈ R → ∀ j ≤ d, T.zig.hx (T.zig.α (t i)) ≠ T.zig.hx (p j) := by
    intro i hi hw j hj e
    obtain ⟨e1, e2, e3⟩ := ht1 i hi
    have h1 : δ (T.zig.α (t i)) = j := by rw [← pδ j hj]; exact dis_hx hR hc hw e
    have h2 := dis_step hR hc (tR i hi) hw
    have h3 := dis_step hR hc hw (by rw [T.zig.aa]; exact tR i hi)
    rw [T.zig.aa] at h3
    change δ (T.zig.α (t i)) ≤ δ (t i) + 1 at h2
    change δ (t i) ≤ δ (T.zig.α (t i)) + 1 at h3
    rw [h1, tδ i hi] at h2 h3
    obtain rfl | rfl | h4 : j = i ∨ j = i + 1 ∨ i = j + 1 := by omega
    · have h5 := x_hx e
      rw [x_α, x_hx e1] at h5
      rcases T.x1 (p j) with h | h <;> rw [h] at h5 <;> exact absurd h5 (by decide)
    · exact e2 (nb_inj B hm e1 (e.trans (p2 i hi).2.2.2.symm))
    · subst h4
      refine e3 (nb_inj B hm (e1.trans (bh _ hi).symm) ?_)
      rw [b1, T.zig.aa]; exact e
  have dif : ∀ i < d, ∀ j < d, T.zig.α (t i) ∈ R → T.zig.α (t j) ∈ R → i < j →
      T.zig.hx (T.zig.α (t i)) ≠ T.zig.hx (T.zig.α (t j)) := by
    intro i hi j hj hwi hwj hij e
    have h1 : δ (T.zig.α (t i)) = δ (T.zig.α (t j)) := dis_hx hR hc hwi e
    have h2 := dis_step hR hc (tR i hi) hwi
    have h3 := dis_step hR hc hwj (by rw [T.zig.aa]; exact tR j hj)
    rw [T.zig.aa] at h3
    change δ (T.zig.α (t i)) ≤ δ (t i) + 1 at h2
    change δ (t j) ≤ δ (T.zig.α (t j)) + 1 at h3
    rw [tδ i hi] at h2
    rw [tδ j hj] at h3
    obtain ⟨e1, e2, e3⟩ := ht1 i hi
    obtain ⟨f1, f2, f3⟩ := ht1 j hj
    obtain rfl | rfl : j = i + 1 ∨ j = i + 2 := by omega
    · have h5 := x_hx e
      rw [x_α, x_α, x_hx e1, x_hx f1, par i hi] at h5
      rcases T.x1 (p i) with h | h <;> rw [h] at h5 <;> exact absurd h5 (by decide)
    · refine common B hm ht (z := p i) (z' := t i) (w := b (i + 2)) (w' := t (i + 2)) e1.symm
        ((bh _ hj).trans f1.symm) e2.symm (fun h => ?_) ?_ e
      · rw [bh _ hj] at h
        have h6 : δ (p i) = δ (p (i + 2)) := dis_hx hR hc (pR i hi.le) h
        rw [pδ i hi.le, pδ _ hj.le] at h6; omega
      · rw [b1, T.zig.aa]; exact (p2 i hi).2.2.2
  -- the count
  let I₁ := (Finset.range d).filter fun i => T.zig.α (t i) ∈ R
  let I₂ := (Finset.range d).filter fun i => T.zig.α (t i) ∉ R
  have c0 : I₁.card + I₂.card = d := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have c2 : I₂.card ≤ ((cut T.zig T.zig.V R).erase x).card := by
    refine Finset.card_le_card_of_injOn t (fun i hi => ?_) fun i hi j hj e => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      have h1 := Finset.mem_range.1 h1
      refine Finset.mem_erase.2 ⟨fun h => ?_, mem_cut.2 ⟨tR i h1, ?_, h2⟩⟩
      · have h3 : δ x = 0 := Nat.le_zero.1 (dis_le (T.zig.mem_hex3.2 rfl))
        have h4 := tδ i h1
        rw [h, h3] at h4
        subst h4
        exact (ht1 0 h1).2.2 h
      · by_contra h3
        have h4 := hmin (t i) (Finset.mem_filter.2 ⟨tR i h1, h3⟩)
        have h5 := tδ i h1
        change δ s ≤ δ (t i) at h4
        omega
    · have h1 := tδ i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
      have h2 := tδ j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
      rw [← h1, ← h2, e]
  rw [Finset.card_erase_of_mem hx] at c2
  have c3 : 0 < (cut T.zig T.zig.V R).card := Finset.card_pos.2 ⟨x, hx⟩
  let P := (Finset.range (d + 1)).biUnion fun i => T.zig.hex3 (p i)
  let Q := I₁.biUnion fun i => T.zig.hex3 (T.zig.α (t i))
  have cP : P.card = (d + 1) * 3 := by
    rw [Finset.card_biUnion, Finset.sum_congr rfl fun i _ => T.zig.hex3_card _, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    have h3 := dis_hx hR hc (pR i (by omega)) ((T.zig.mem_hex3.1 h1).symm.trans (T.zig.mem_hex3.1 h2))
    change δ (p i) = δ (p j) at h3
    rw [pδ i (by omega), pδ j (by omega)] at h3
    exact hij h3
  have cQ : Q.card = I₁.card * 3 := by
    rw [Finset.card_biUnion, Finset.sum_congr rfl fun i _ => T.zig.hex3_card _, Finset.sum_const,
      smul_eq_mul]
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have h3 := (T.zig.mem_hex3.1 h1).symm.trans (T.zig.mem_hex3.1 h2)
    rcases lt_or_gt_of_ne hij with h | h
    · exact dif i hi j hj hi' hj' h h3
    · exact dif j hj i hi hj' hi' h h3.symm
  have cPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    obtain ⟨j, hj, h1⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨i, hi, h2⟩ := Finset.mem_biUnion.1 h2
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
    exact off i (Finset.mem_range.1 hi) hi' j (by have := Finset.mem_range.1 hj; omega)
      ((T.zig.mem_hex3.1 h2).symm.trans (T.zig.mem_hex3.1 h1))
  have cR : (P ∪ Q).card ≤ R.card := by
    refine Finset.card_le_card (Finset.union_subset (fun g hg => ?_) fun g hg => ?_)
    · obtain ⟨j, hj, h1⟩ := Finset.mem_biUnion.1 hg
      exact T.zig.hex3_sub hR (pR j (by have := Finset.mem_range.1 hj; omega)) h1
    · obtain ⟨i, hi, h2⟩ := Finset.mem_biUnion.1 hg
      exact T.zig.hex3_sub hR (Finset.mem_filter.1 hi).2 h2
  rw [Finset.card_union_of_disjoint cPQ, cP, cQ] at cR
  omega

end

end ChainsMod
