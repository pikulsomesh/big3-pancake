import Order3.Main
import Order3.PureD

/-! `(ab)^3 = (bc)^3 = 1` gives a Hamilton cycle for every order of `ac`. The components with sites
of one kind, together with the hexagons of that kind on the closed walk, have the closed walk as
their boundary, so `hamilton_of_sep` applies. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- A set of hexagons off the closed walk that contains all sites of the first kind, none of the
second, and is closed under adjacency off the walk. -/
structure Side (T : Trio G) (U : G → Prop) : Prop where
  V : ∀ x, U x → x ∈ T.zig.V
  tc : ∀ x, U (T.tau x) ↔ U x
  cl : ∀ x, x ∈ T.zig.V → x * T.b ∈ T.zig.V → (U (x * T.b) ↔ U x)
  one : ∀ i : ℤ, U (T.t ^ i * T.zig.ψ 1)
  two : ∀ i : ℤ, ¬ U (T.t ^ i * T.zig.ψ T.b)

namespace Trio
variable (T : Trio G)

/-- Even darts at the closed walk. -/
lemma even_C {x : G} (hx : x ∈ T.zig.C) (h : T.χ x = 1) :
    ∃ i : ℤ, x = T.t ^ i ∨ x = T.t ^ i * T.b * T.a ∨ x * T.b = T.t ^ i * T.zig.ψ 1 := by
  obtain ⟨d, hd, h'⟩ := hx
  obtain ⟨i, rfl | rfl⟩ := T.mem_D.1 hd
  · have e : T.zig.φ (T.t ^ i) = T.t ^ i * T.c := T.tau_b_e (T.xti i)
    have xe : T.χ (T.t ^ i * T.c) = -1 := by rw [T.x_c, T.xti]
    rcases h' with h' | h' | h'
    · exact ⟨i, Or.inl h'⟩
    · rw [h', e, xe] at h; exact absurd h (by decide)
    · refine ⟨i - 1, Or.inr (Or.inr ?_)⟩
      rw [h', e, show T.zig.φ (T.t ^ i * T.c) = T.t ^ i * T.c * T.a from T.tau_b_o xe,
        T.ψ_e (map_one _), zpow_sub_one, T.ti]
      word T
  · have e : T.zig.φ (T.t ^ i * T.b) = T.t ^ i * T.b * T.a := T.tau_b_o (T.x_tb i)
    have xe : T.χ (T.t ^ i * T.b * T.a) = 1 := by rw [T.x_ba, T.xti]
    rcases h' with h' | h' | h'
    · rw [h', T.x_tb] at h; exact absurd h (by decide)
    · exact ⟨i, Or.inr (Or.inl (h'.trans e))⟩
    · rw [h', e, show T.zig.φ (T.t ^ i * T.b * T.a) = _ from T.tau_b_e xe, T.x_c, xe] at h
      exact absurd h (by decide)

lemma tri : Tri (T.b * T.a * T.b) T.b T.c T.χ where
  p2 := by word T
  b2 := T.b2
  c2 := T.c2
  pbp := by word T
  bcb := by word T
  gen := by
    rw [eq_top_iff, ← T.gen, Subgroup.closure_le]
    have hb : T.b ∈ Subgroup.closure {T.b * T.a * T.b, T.b, T.c} := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl | rfl)
    · have h : T.b * T.a * T.b ∈ Subgroup.closure {T.b * T.a * T.b, T.b, T.c} :=
        Subgroup.subset_closure (by simp)
      have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hb h) hb
      rwa [show T.b * (T.b * T.a * T.b) * T.b = T.a by word T] at this
    · exact hb
    · exact Subgroup.subset_closure (by simp)
  xp := by simp [T.xa, T.xb]
  xb := T.xb
  xc := T.xc

lemma on_ring {x : G} (h : T.χ x = 1) :
    (x ∈ Dh (T.b * T.a * T.b) T.c ∨ x * T.b ∈ Dh (T.b * T.a * T.b) T.c) ↔
      ∃ i : ℤ, x = T.t ^ i ∨ x = T.t ^ i * T.b * T.a := by
  constructor
  · rintro (h' | h')
    · obtain ⟨i, hi⟩ := T.tri.even_D h' h
      exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := T.tri.odd_D h' (by rw [T.x_b, h])
      refine ⟨i - 1, Or.inr ?_⟩
      rw [← mul_left_inj T.b, hi]
      change T.t ^ i * T.c = _
      rw [zpow_sub_one, T.ti]; word T
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inl (r_mem i)
    · right
      have : T.t ^ i * T.b * T.a * T.b = (T.b * T.a * T.b * T.c) ^ i * (T.b * T.a * T.b) := by
        rw [← t]; word T
      rw [this]; exact Subgroup.mul_mem _ (r_mem i) p_mem

end Trio

namespace Side
variable {T : Trio G} {U : G → Prop} (S : Side T U)
include S

/-- The darts of the hexagons of `U` and of the hexagons of the first kind on the walk. -/
theorem hamilton : ∃ g, ∃ w : (SimpleGraph.mulCayley ({T.a, T.b, T.c} : Set G)).Walk g g,
    w.IsHamiltonianCycle := by
  let Z : G → Prop := fun x => U x ∨ (x ∈ T.zig.C ∧ T.χ x = 1)
  have Zt : ∀ x, Z (T.tau x) ↔ Z x := fun x =>
    or_congr (S.tc x) (and_congr T.zig.C_t_iff (by rw [T.x_tau]))
  have Ztt : ∀ x, Z (T.tau (T.tau x)) ↔ Z x := fun x => (Zt _).trans (Zt _)
  let A : G → Prop := fun x => if T.χ x = 1 then Z x else Z (x * T.b)
  let C : G → Prop := fun x => if T.χ x = 1 then Z (x * T.b) else Z x
  have ne : ¬ (-1 : ℤˣ) = 1 := by decide
  have Ae : ∀ {x}, T.χ x = 1 → (A x ↔ Z x) := fun h => by simp only [A, h, ite_true]
  have Ao : ∀ {x}, T.χ x = -1 → (A x ↔ Z (x * T.b)) := fun h => by simp only [A, h, ne, ite_false]
  have Ce : ∀ {x}, T.χ x = 1 → (C x ↔ Z (x * T.b)) := fun h => by simp only [C, h, ite_true]
  have Co : ∀ {x}, T.χ x = -1 → (C x ↔ Z x) := fun h => by simp only [C, h, ne, ite_false]
  have Ab : ∀ x, A (x * T.b) ↔ A x := fun x => by
    rcases T.x1 x with h | h
    · rw [Ao (by rw [T.x_b, h]), Ae h, mul_assoc, T.b2, mul_one]
    · rw [Ae (by rw [T.x_b, h, neg_neg]), Ao h]
  have Cb : ∀ x, C (x * T.b) ↔ C x := fun x => by
    rcases T.x1 x with h | h
    · rw [Co (by rw [T.x_b, h]), Ce h]
    · rw [Ce (by rw [T.x_b, h, neg_neg]), Co h, mul_assoc, T.b2, mul_one]
  -- even elements
  have key : ∀ x, T.χ x = 1 →
      ((x ∈ Dh (T.b * T.a * T.b) T.c ∨ x * T.b ∈ Dh (T.b * T.a * T.b) T.c) → A x ∧ ¬ C x) ∧
      (¬ (x ∈ Dh (T.b * T.a * T.b) T.c ∨ x * T.b ∈ Dh (T.b * T.a * T.b) T.c) → (A x ↔ C x)) := by
    intro x h
    have hb : T.χ (x * T.b) = -1 := by rw [T.x_b, h]
    have Zo : Z (x * T.b) ↔ U (x * T.b) := by simp only [Z, hb, ne, and_false, or_false]
    rw [T.on_ring h, Ae h, Ce h, Zo]
    constructor
    · rintro ⟨i, hi⟩
      have hx : x ∈ T.zig.C ∧ x * T.b ∈ T.zig.C := by
        have h1 : T.t ^ i ∈ T.zig.D := T.mem_D.2 ⟨i, Or.inl rfl⟩
        have h2 : T.t ^ i * T.b ∈ T.zig.D := T.mem_D.2 ⟨i, Or.inr rfl⟩
        rcases hi with rfl | rfl
        · exact ⟨T.zig.D_mem_C h1, T.zig.D_mem_C h2⟩
        · refine ⟨⟨_, h2, Or.inr (Or.inl (T.tau_b_o (T.x_tb i)).symm)⟩, ?_⟩
          refine ⟨T.t ^ (i + 1), T.mem_D.2 ⟨_, Or.inl rfl⟩, Or.inr (Or.inl ?_)⟩
          rw [show T.zig.φ (T.t ^ (i + 1)) = _ from T.tau_b_e (T.xti _), zpow_add_one, Trio.t]
          word T
      exact ⟨Or.inr ⟨hx.1, h⟩, fun hU => T.zig.mem_V.1 (S.V _ hU) hx.2⟩
    · intro hn
      by_cases hx : x ∈ T.zig.C
      · obtain ⟨i, h1 | h1 | h1⟩ := T.even_C hx h
        · exact absurd ⟨i, Or.inl h1⟩ hn
        · exact absurd ⟨i, Or.inr h1⟩ hn
        · rw [h1]; exact iff_of_true (Or.inr ⟨hx, h⟩) (S.one i)
      · have hZ : Z x ↔ U x := by simp only [Z, hx, false_and, or_false]
        rw [hZ]
        by_cases hy : x * T.b ∈ T.zig.C
        · refine iff_of_false ?_ fun hU => T.zig.mem_V.1 (S.V _ hU) hy
          obtain ⟨i, ⟨-, h2⟩ | ⟨h1, -⟩⟩ := T.site_kind hx hy
          · rw [h] at h2; exact absurd h2.symm ne
          · rw [h1]; exact S.two i
        · exact (S.cl x (T.zig.mem_V.2 hx) (T.zig.mem_V.2 hy)).symm
  have hbb : ∀ x : G, x * T.b * T.b = x := fun x => by rw [mul_assoc, T.b2, mul_one]
  have key' : ∀ x,
      ((x ∈ Dh (T.b * T.a * T.b) T.c ∨ x * T.b ∈ Dh (T.b * T.a * T.b) T.c) → A x ∧ ¬ C x) ∧
      (¬ (x ∈ Dh (T.b * T.a * T.b) T.c ∨ x * T.b ∈ Dh (T.b * T.a * T.b) T.c) → (A x ↔ C x)) := by
    intro x
    rcases T.x1 x with h | h
    · exact key x h
    · have := key (x * T.b) (by rw [T.x_b, h, neg_neg])
      rwa [Ab, Cb, hbb, or_comm] at this
  have hS : Sep (T.b * T.a * T.b) T.b T.c A C := by
    refine ⟨fun x => ?_, Ab, Cb, fun x => ?_, fun x => (key' x).1, fun x => (key' x).2⟩
    · rcases T.x1 x with h | h
      · rw [Ae h, Ao (by simp only [map_mul, h, T.xa, T.xb]; decide), ← Zt x, Trio.tau_e h]
        rw [show x * (T.b * T.a * T.b) * T.b = x * T.b * T.a by word T]
      · have h' : T.χ (x * T.b) = 1 := by rw [T.x_b, h, neg_neg]
        rw [Ae (by simp only [map_mul, h, T.xa, T.xb]; decide), Ao h, ← Ztt (x * T.b),
          Trio.tau_e (by rw [T.x_tau, h']), Trio.tau_e h']
        rw [show x * T.b * T.b * T.a * T.b * T.a = x * (T.b * T.a * T.b) by word T]
    · rcases T.x1 x with h | h
      · have h' : T.χ (x * T.b) = -1 := by rw [T.x_b, h]
        rw [Co (by rw [T.x_c, h]), Ce h, ← Zt (x * T.b), Trio.tau_o h', hbb]
      · rw [Ce (by rw [T.x_c, h, neg_neg]), Co h, ← Ztt x, Trio.tau_o (by rw [T.x_tau, h]), Trio.tau_o h]
        rw [show x * T.b * T.c * T.b * T.c = x * T.c * T.b by word T]
  have hbD : T.b ∉ Dh (T.b * T.a * T.b) T.c := by
    intro h
    obtain ⟨i, hi⟩ := T.tri.odd_D h T.xb
    refine T.ne_bc i ?_
    change T.b = T.t ^ i * T.c at hi
    have := congrArg (· * T.c) hi
    simpa only [mul_assoc, T.c2, mul_one] using this.symm
  have := hamilton_of_sep T.tri hbD hS
  rwa [show T.b * (T.b * T.a * T.b) * T.b = T.a by word T] at this

end Side

/-- The even case of the setting. -/
theorem Trio.hamilton_all (T : Trio G) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({T.a, T.b, T.c} : Set G)).Walk g g,
      w.IsHamiltonianCycle := by
  rcases T.hamilton_or_pure with h | ⟨K, d, C, hd, h1, h2, -⟩
  · exact h
  have hU : ∀ i : ℤ, ∀ x, (∃ j : ℤ, T.t ^ j * (T.t ^ i * x) ∈ K) ↔ ∃ j : ℤ, T.t ^ j * x ∈ K := by
    intro i x
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j + i, by rwa [T.ttL] at hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j - i, by rwa [T.ttL, sub_add_cancel]⟩
  have hV : ∀ x, (∃ j : ℤ, T.t ^ j * x ∈ K) → x ∈ T.zig.V := by
    rintro x ⟨j, hj⟩; exact T.V_t.1 (C.sub hj)
  have ht : ∀ x, (∃ j : ℤ, T.t ^ j * T.tau x ∈ K) ↔ ∃ j : ℤ, T.t ^ j * x ∈ K := by
    intro x
    refine exists_congr fun j => ?_
    rw [← T.tau_t]; exact T.zig.TC_iff C.tc
  have hc : ∀ x, x ∈ T.zig.V → x * T.b ∈ T.zig.V →
      ((∃ j : ℤ, T.t ^ j * (x * T.b) ∈ K) ↔ ∃ j : ℤ, T.t ^ j * x ∈ K) := by
    intro x hx hy
    refine exists_congr fun j => ?_
    have := Comp'.cl_iff C (g := T.t ^ j * x) (T.V_t.2 hx) (by
      rw [T.zα, mul_assoc]; exact T.V_t.2 hy)
    rwa [T.zα, mul_assoc] at this
  rcases hd with rfl | rfl
  · refine Side.hamilton (T := T) (U := fun x => ∃ j : ℤ, T.t ^ j * x ∈ K)
      ⟨hV, ht, hc, fun i => (hU i _).2 ⟨0, by simpa using h1⟩, fun i h => ?_⟩
    obtain ⟨j, hj⟩ := (hU i _).1 h
    exact h2 j (by simpa using hj)
  · refine Side.hamilton (T := T) (U := fun x => x ∈ T.zig.V ∧ ¬ ∃ j : ℤ, T.t ^ j * x ∈ K)
      ⟨fun x h => h.1, fun x => and_congr (T.zig.TC_iff T.zig.TC_V) (not_congr (ht x)),
        fun x hx hy => and_congr (iff_of_true hy hx) (not_congr (hc x hx hy)), fun i => ⟨?_, fun h => ?_⟩,
        fun i h => h.2 ((hU i _).2 ⟨0, by simpa using h1⟩)⟩
    · refine T.V_t.2 (T.zig.mem_V.2 (T.zig.ψ_notMem T.zig.base_mem))
    · obtain ⟨j, hj⟩ := (hU i _).1 h
      exact h2 j (by rwa [T.b2])

/-- **Theorems U and V** (`lovasz/ORDER3.md`, `lovasz/ORDER3_EVEN.md`). If a finite group is
generated by three distinct involutions `a, b, c` with `(ab)³ = (bc)³ = 1`, then its Cayley graph
for `a, b, c` has a Hamilton cycle. There is no condition on the order of `ac`. -/
theorem hamilton_cycle_of_two_order3 (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (h3' : (b * c) ^ 3 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases h4 : 4 ∣ Nat.card G
  swap
  · apply PathTheorem.hamilton_cycle_of_odd' a b c ha hb hc hab hac hbc hgen h3
    by_contra hev
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hev
    apply h4
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure {a, c})
    rw [PathTheorem.card_dihedral (PathTheorem.invs_of_order hb ha hc hab.symm hbc hac)] at h1
    rw [h1, Nat.mul_div_cancel _ (Nat.mul_pos two_pos (orderOf_pos _))] at hev
    rw [h1, ← mul_assoc]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul hev dvd_rfl) _
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 ∧ x ≠ 1 := fun x hx =>
    ⟨by rw [← pow_two, ← hx, pow_orderOf_eq_one], fun h => by simp [h] at hx⟩
  obtain ⟨χ, xa, xb, xc⟩ := HardCase.exists_parity ⟨(sq a ha).1, (sq b hb).1, (sq c hc).1,
    (sq a ha).2, (sq b hb).2, (sq c hc).2, hab, hac, hbc⟩ hgen hbip
  let P : Pre G := ⟨a, b, c, χ, (sq a ha).1, (sq b hb).1, (sq c hc).1, h3, h3', hgen, xa, xb, xc,
    hab, hbc, hac, h4⟩
  -- if `ab` and `ac` commute then `(ac)^3 = 1`
  have hcomm : ¬ Commute (a * b) (a * c) := by
    intro h
    refine P.not_comm (?_ : Odd (orderOf (a * c))) h
    have e : b * c = (a * b)⁻¹ * (a * c) := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, inv_eq_of_mul_eq_one_left (sq b hb).1]
    have h5 : (a * c) ^ 3 = 1 := by
      rw [e, h.inv_left.mul_pow, inv_pow, h3, inv_one, one_mul] at h3'
      exact h3'
    exact Odd.of_dvd_nat (by decide) (orderOf_dvd_of_pow_eq_one h5)
  exact Trio.hamilton_all ⟨P, hcomm⟩

#print axioms hamilton_cycle_of_two_order3
end Order3
