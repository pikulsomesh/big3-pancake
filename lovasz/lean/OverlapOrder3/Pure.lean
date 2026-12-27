import Order3.All

/-! If the closed walk is the boundary of a set of hexagons, then `t⁶ = 1`. This is the first half of
`Side.hamilton`, with the conclusion on `t`. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Side
variable {T : Trio G} {U : G → Prop} (S : Side T U)
include S

lemma t6 : T.t ^ (6 : ℤ) = 1 := by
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
  have hper : ∃ s, Per (T.b * T.a * T.b) T.b T.c s 3 := by
    classical
    have H := T.tri
    by_cases hle : (Finset.univ.filter A).card + (Finset.univ.filter C).card ≤ Fintype.card G
    · obtain ⟨s, m, P⟩ := H.exists_per hS hbD fun x hx => H.support hS hle hx
      obtain rfl := P.m3 H
      exact ⟨s, P⟩
    · have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) A
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) C
      rw [Finset.card_univ] at h1 h2
      have hb' : T.b ∉ Dh T.c (T.b * T.a * T.b) := by rwa [Dh_comm]
      obtain ⟨s, m, P⟩ := H.swap.exists_per hS.swap hb' fun x hx =>
        H.swap.support hS.swap (by omega) hx
      obtain rfl := P.m3 H.swap
      exact ⟨1, P.swap H.swap⟩
  obtain ⟨s, P⟩ := hper
  exact P.tau6 T.tri

end Side
end Order3
