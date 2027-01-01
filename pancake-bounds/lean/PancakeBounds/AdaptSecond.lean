import PancakeBounds.AdaptTarget

/-!
# The second half of the plan for a layout

`Lay.contract`: the line of triples of `Lay.target` is a contraction of the target line, cut at walls. So the published target plan gives a plan for
the target line that keeps the blocks and makes the contacts of the kept singles (`Lay.second`).
-/

namespace Pancake.FT.Adapt
open Pancake.Rows Long
variable {n K N : ℕ} {d : Line (Fin n) n K}
namespace Lay
variable {L : Lay d N}

/-- the links cut in the target -/
theorem target_diff (hL : L.Fit) {l} : l ∈ (L.target hL).G \ (L.target hL).E ↔ ∃ c ∈ L.cutC, l = cutL c := by
  constructor
  · rintro ⟨⟨c, hc | hc, rfl⟩ | h, hE⟩
    · exact ⟨c, hc, rfl⟩
    · exact absurd (.inl ⟨c, hc, rfl⟩) hE
    · exact absurd (.inr h) hE
  · rintro ⟨c, hc, rfl⟩
    refine ⟨(L.target hL).cut_mem_G hc, ?_⟩
    rintro (⟨c', hc', e⟩ | ⟨i, -, e⟩)
    · exact (L.target hL).apart c hc (cutL_inj e ▸ hc')
    · rcases Sym2.eq_iff.1 e with ⟨-, e⟩ | ⟨-, e⟩ <;> simp [sx] at e

/-- the letter for which a triple pancake stands, at a cut -/
def psi (τ : Fin n → Bool) (e : End (Lt n)) : End (Fin n) :=
  if e.1.2 = 1 then (nextT e.1.1, xor e.2 (τ (nextT e.1.1))) else (e.1.1, xor e.2 (τ e.1.1))
variable (L) in
open Classical in
noncomputable def proj (a : Fin n) : Lt n := if L.Bl a then (a, 1) else (a, 0)
variable (L) in
def UU : Set (End (Lt n)) := {e | ∃ c ∈ L.cutC, e ∈ cutL c}
variable (L) in
/-- the links between the blocks that are not walls -/
def GQ (τ : Fin n → Bool) : Links (Fin n) := con L.gl τ ∪ Sym2.map (psi τ) '' {l | ∃ c ∈ L.cutC, l = cutL c}

theorem nextT_eq {a b : Fin n} (h : (b : ℕ) = a + 1) : nextT a = b := by
  apply Fin.ext; simp only [nextT]; have := b.2; omega

theorem psi_sx (τ : Fin n → Bool) (c : Ct n) : psi τ (sx c) = (c.1, xor c.2 (τ c.1)) := by simp [psi, sx]
theorem psi_sw_true (τ : Fin n → Bool) {a b : Fin n} (h : (b : ℕ) = a + 1) : psi τ (sw (a, true)) = (b, τ b) := by
  simp [psi, sw, nextT_eq h]
theorem psi_sw_false (τ : Fin n → Bool) {a b : Fin n} (h : (b : ℕ) = a + 1) : psi τ (sw (b, false)) = (a, !τ a) := by
  have h2 : (⟨(b : ℕ) - 1, by omega⟩ : Fin n) = a := Fin.ext (by simp only; omega)
  simp [psi, sw, h2]

/-- the cut beside `a`, in the target line -/
theorem psi_cut_true (τ : Fin n → Bool) {a b : Fin n} (h : (b : ℕ) = a + 1) :
    Sym2.map (psi τ) (cutL (a, true)) = s((a, !τ a), (b, τ b)) := by
  rw [cutL, Sym2.map_mk, psi_sw_true τ h, psi_sx, Sym2.eq_swap]; simp
theorem psi_cut_false (τ : Fin n → Bool) {a b : Fin n} (h : (b : ℕ) = a + 1) :
    Sym2.map (psi τ) (cutL (b, false)) = s((a, !τ a), (b, τ b)) := by
  rw [cutL, Sym2.map_mk, psi_sw_false τ h, psi_sx]; simp

/-- a cut lies between a letter and the next one -/
theorem cut_cases {c : Ct n} (hc : c ∈ L.cutC) : ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ a ∉ L.gl ∧
    ((c = (a, true) ∧ ¬ L.Bl a) ∨ (c = (b, false) ∧ L.Bl a)) := by
  rcases c with ⟨c, _ | _⟩
  · obtain ⟨-, x, h1, h2, h3⟩ := cutC_false.1 hc
    exact ⟨x, c, h1, h3, .inr ⟨rfl, h2⟩⟩
  · obtain ⟨-, h1, y, h2, -⟩ := cutC_true.1 hc
    exact ⟨c, y, h2, fun h => h1 (.inl h), .inl ⟨rfl, h1⟩⟩

/-- the links of the target line -/
theorem mem_GQ {τ : Fin n → Bool} {l} (h : l ∈ L.GQ τ) : ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ l = s((a, !τ a), (b, τ b)) := by
  rcases h with ⟨x, -, y, hy, rfl⟩ | ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  · exact ⟨x, y, hy, rfl⟩
  · obtain ⟨a, b, h1, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := cut_cases hc
    · exact ⟨a, b, h1, psi_cut_true τ h1⟩
    · exact ⟨a, b, h1, psi_cut_false τ h1⟩

theorem GQ_links (τ : Fin n → Bool) : L.GQ τ ⊆ links (lineStack (Equiv.refl (Fin n)) τ) := fun _ hl =>
  (mem_links_lineStack _ _ _).2 (mem_GQ hl)

/-- which links of the target line are there -/
theorem GQ_of {τ : Fin n → Bool} {a b : Fin n} (h : (b : ℕ) = a + 1) (h1 : (a : ℕ) % K ≠ 0) (h2 : (b : ℕ) % K ≠ 0)
    (h0 : L.Bl a ∨ L.Bl b) : s((a, !τ a), (b, τ b)) ∈ L.GQ τ := by
  by_cases h3 : a ∈ L.gl
  · exact .inl ⟨a, h3, b, h, rfl⟩
  by_cases h4 : L.Bl a
  · exact .inr ⟨_, ⟨(b, false), cutC_false.2 ⟨h2, a, h, h4, h3⟩, rfl⟩, psi_cut_false τ h⟩
  · exact .inr ⟨_, ⟨(a, true), cutC_true.2 ⟨h1, h4, b, h, h2, h0.resolve_left h4⟩, rfl⟩, psi_cut_true τ h⟩

theorem same_block (hL : L.Fit) (a : Fin n) : SamePiece (L.target hL).E (a, 1) (a, 2) :=
  .rel _ _ ⟨true, false, .inr ⟨a, trivial, rfl⟩⟩
theorem same_true (hL : L.Fit) {a : Fin n} (h1 : (a : ℕ) % K ≠ 0) (h2 : L.Bl a) : SamePiece (L.target hL).E (a, 1) (a, 0) :=
  .rel _ _ ⟨false, true, .inl ⟨(a, true), glueC_true.2 ⟨h1, h2⟩, rfl⟩⟩
theorem same_false (hL : L.Fit) {a b : Fin n} (h : (b : ℕ) = a + 1) (h1 : (b : ℕ) % K ≠ 0) (h2 : a ∈ L.gl ∨ ¬ L.Bl a) :
    SamePiece (L.target hL).E (a, 2) (b, 0) := by
  refine .rel _ _ ⟨true, false, .inl ⟨(b, false), glueC_false.2 ⟨h1, a, h, h2⟩, ?_⟩⟩
  have h2 : (⟨(b : ℕ) - 1, by omega⟩ : Fin n) = a := Fin.ext (by simp only; omega)
  simp [cutL, sw, sx, h2]
/-- a letter and the next one are glued together -/
theorem same_next (hL : L.Fit) {a b : Fin n} (h : (b : ℕ) = a + 1) (h1 : (b : ℕ) % K ≠ 0) (h2 : a ∈ L.gl ∨ ¬ L.Bl a) (h3 : L.Bl b) :
    SamePiece (L.target hL).E (a, 1) (b, 1) :=
  ((same_block hL a).trans _ _ _ (same_false hL h h1 h2)).trans _ _ _ (same_true hL h1 h3).symm

/-- **The line of triples is a contraction of the target line.** -/
theorem contract (hL : L.Fit) (τ : Fin n → Bool) :
    Contract (L.target hL).G (L.target hL).E (L.GQ τ) (con L.gl τ) L.UU (psi τ) L.proj where
  real := ⟨_, lineStack_full _ _, GQ_links τ⟩
  sub := by
    rintro l (⟨c, hc, rfl⟩ | h)
    exacts [.inl ⟨c, .inr hc, rfl⟩, .inr h]
  inj := by
    classical
    -- every end at a cut is the left or the right end of a letter, and its name tells which
    have key : ∀ e ∈ L.UU, ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ a ∉ L.gl ∧
        ((psi τ e = (a, !τ a) ∧ e = if L.Bl a then ((a, 2), true) else ((a, 0), true)) ∨
          (psi τ e = (b, τ b) ∧ e = if L.Bl a then ((b, 0), false) else ((a, 1), false))) := by
      rintro e ⟨c, hc, he⟩
      obtain ⟨a, b, h1, h2, ⟨rfl, h3⟩ | ⟨rfl, h3⟩⟩ := cut_cases hc
      · refine ⟨a, b, h1, h2, ?_⟩
        rcases Sym2.mem_iff.1 he with rfl | rfl
        · exact .inr ⟨psi_sw_true τ h1, by rw [ite_eq_right h3]; simp [sw]⟩
        · exact .inl ⟨by rw [psi_sx]; simp, by rw [ite_eq_right h3]; simp [sx]⟩
      · refine ⟨a, b, h1, h2, ?_⟩
        rcases Sym2.mem_iff.1 he with rfl | rfl
        · refine .inl ⟨psi_sw_false τ h1, ?_⟩
          have h4 : (⟨(b : ℕ) - 1, by omega⟩ : Fin n) = a := Fin.ext (by simp only; omega)
          rw [ite_eq_left h3]; simp [sw, h4]
        · exact .inr ⟨by rw [psi_sx]; simp, by rw [ite_eq_left h3]; simp [sx]⟩
    intro e he f hf hef
    obtain ⟨a, b, h1, h2, h3⟩ := key e he
    obtain ⟨a', b', g1, g2, g3⟩ := key f hf
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases g3 with ⟨g3, g4⟩ | ⟨g3, g4⟩ <;> rw [h3, g3] at hef
    · obtain rfl := (Prod.mk.inj hef).1; rw [h4, g4]
    · obtain ⟨h5, h6⟩ := Prod.mk.inj hef; rw [h5] at h6; simp at h6
    · obtain ⟨h5, h6⟩ := Prod.mk.inj hef; rw [h5] at h6; simp at h6
    · obtain rfl := (Prod.mk.inj hef).1
      obtain rfl : a = a' := Fin.ext (by omega)
      rw [h4, g4]
  used l hl e he := by
    obtain ⟨c, hc, rfl⟩ := (target_diff hL).1 hl
    exact ⟨c, hc, he⟩
  eq := by
    have : (L.target hL).G \ (L.target hL).E = {l | ∃ c ∈ L.cutC, l = cutL c} := by ext l; exact target_diff hL
    rw [this]; rfl
  free := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ e ⟨c, hc, he⟩ h
    have key : ∃ a b : Fin n, (b : ℕ) = a + 1 ∧ a ∉ L.gl ∧ (psi τ e = (a, !τ a) ∨ psi τ e = (b, τ b)) := by
      obtain ⟨a, b, h1, h2, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := cut_cases hc
      · refine ⟨a, b, h1, h2, ?_⟩
        rcases Sym2.mem_iff.1 he with rfl | rfl
        · exact .inr (psi_sw_true τ h1)
        · exact .inl (by rw [psi_sx]; simp)
      · refine ⟨a, b, h1, h2, ?_⟩
        rcases Sym2.mem_iff.1 he with rfl | rfl
        · exact .inl (psi_sw_false τ h1)
        · exact .inr (by rw [psi_sx]; simp)
    obtain ⟨a, b, h1, h2, h3⟩ := key
    rcases h3 with h3 | h3 <;> rw [h3] at h <;> rcases Sym2.mem_iff.1 h with h | h
    · obtain rfl := (Prod.mk.inj h).1; exact h2 hx
    · obtain ⟨rfl, h4⟩ := Prod.mk.inj h; simp at h4
    · obtain ⟨rfl, h4⟩ := Prod.mk.inj h; simp at h4
    · obtain rfl := (Prod.mk.inj h).1
      obtain rfl : a = x := Fin.ext (by omega)
      exact h2 hx
  piJ := by
    rintro e f ⟨x, hx, y, hy, h⟩
    have h1 : L.Bl x := .inl hx
    have h2 : L.Bl y := .inr ⟨x, hx, hy⟩
    have h3 : SamePiece (L.target hL).E (L.proj x) (L.proj y) := by
      rw [proj, proj, ite_eq_left h1, ite_eq_left h2]
      exact same_next hL hy (by rw [hy]; exact hL.wall x hx) (.inl hx) h2
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h3
    · exact h3.symm
  piU := by
    rintro e ⟨c, hc, he⟩
    have hc0 := hc
    obtain ⟨a, b, h1, h2, ⟨rfl, h3⟩ | ⟨rfl, h3⟩⟩ := cut_cases hc
    · obtain ⟨-, -, y, h6, h7, h8⟩ := cutC_true.1 hc0
      obtain rfl : y = b := Fin.ext (by omega)
      rcases Sym2.mem_iff.1 he with rfl | rfl
      · rw [psi_sw_true τ h1]
        rw [proj, ite_eq_left h8]
        exact (same_next hL h1 h7 (.inr h3) h8).symm
      · rw [psi_sx, proj, ite_eq_right h3]; exact .refl _
    · obtain ⟨h4, -⟩ := cutC_false.1 hc0
      rcases Sym2.mem_iff.1 he with rfl | rfl
      · rw [psi_sw_false τ h1, proj, ite_eq_left h3]
        have h5 : (⟨(b : ℕ) - 1, by omega⟩ : Fin n) = a := Fin.ext (by simp only; omega)
        have : (sw ((b, false) : Ct n)).1 = (a, 2) := by simp [sw, h5]
        rw [this]; exact same_block hL a
      · rw [psi_sx, proj]
        split_ifs with h5
        · exact same_true hL h4 h5
        · exact .refl _

end Lay
end Pancake.FT.Adapt
