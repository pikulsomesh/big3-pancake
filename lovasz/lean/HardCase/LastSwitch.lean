import HardCase.Gadget
import PathTheorem.LastSwitch

/-! The last switch for a 2-factor with directed cycles. `ν g` is the letter of the edge that
leaves `g` in the direction of its cycle. If the edges `g, gb` and `ga, gab` of one hexagon lie on
one cycle and both are used from `g` and from `ga`, then switching the hexagon joins this cycle and
the cycle through `gba` into one. In `PathTheorem/LastSwitch.lean` this is shown when the 2-factor
contains all `c`-edges. -/

namespace HardCase

open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- `ν` directs the cycles of the 2-factor `fac a b c col`. -/
structure Directed (a b c : G) (col ν : G → G) : Prop where
  valid : Valid a b c col
  letter : ∀ g, ν g = a ∨ ν g = b ∨ ν g = c
  used : ∀ g, ν g ≠ col g
  next : ∀ g, ν (g * ν g) ≠ ν g

namespace Directed
variable {col ν : G → G} (C : Directed a b c col ν) (I : Invs a b c)
include C I

lemma sq (g : G) : ν g * ν g = 1 := (I.sq (C.letter g)).1

lemma adj (g : G) : (fac a b c col).Adj g (g * ν g) := I.adj C.valid (C.letter g) g (C.used g)

lemma used' (g : G) : ν g ≠ col (g * ν g) := by
  intro h
  have h1 := (C.valid (g * ν g)).2
  rw [← h, mul_assoc, C.sq I, mul_one] at h1
  exact C.used g h1.symm

/-- The step along the cycle does not merge vertices. -/
lemma injective : Function.Injective fun g => g * ν g := by
  intro x y h
  have h' : x * ν x = y * ν y := h
  have key : ν x = ν y := by
    have h1 := C.next x
    have h2 := C.next y
    have h3 := C.used' I x
    have h4 := C.used' I y
    have h5 := C.used (x * ν x)
    rw [← h'] at h2 h4
    have h6 := C.letter x
    have h7 := C.letter y
    have h8 := C.letter (x * ν x)
    have h9 := (C.valid (x * ν x)).1
    generalize ν (x * ν x) = p at *
    generalize col (x * ν x) = q at *
    generalize ν x = r at *
    generalize ν y = s at *
    by_contra hne
    rcases h6 with rfl | rfl | rfl <;> rcases h7 with rfl | rfl | rfl <;>
      rcases h8 with rfl | rfl | rfl <;> rcases h9 with rfl | rfl | rfl <;> simp_all
  rw [key] at h'
  exact mul_right_cancel h'

/-- An edge of the 2-factor is a step forwards or backwards. -/
lemma step_of_adj [Finite G] {x y : G} (h : (fac a b c col).Adj x y) : y = x * ν x ∨ x = y * ν y := by
  obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
  by_cases h3 : s = ν x
  · exact Or.inl (by rw [h3])
  · right
    -- `x` is entered by the edge that is neither `ν x` nor left out
    obtain ⟨z, hz⟩ := Finite.surjective_of_injective (C.injective I) x
    have hz' : z * ν z = x := hz
    have h4 := C.next z
    have h5 := C.used' I z
    rw [hz'] at h4 h5
    have h6 : ν z = s := by
      have h7 := C.letter z
      have h8 := C.letter x
      have h9 := (C.valid x).1
      have h10 := C.used x
      generalize ν x = p at *
      generalize col x = q at *
      generalize ν z = r at *
      by_contra hne
      rcases h7 with rfl | rfl | rfl <;> rcases h8 with rfl | rfl | rfl <;>
        rcases h9 with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> simp_all
    have h7 : z = x * s := by rw [← hz', h6, mul_assoc, (I.sq hs).1, mul_one]
    rw [← h7, hz']

variable [Finite G]

/-- Along the cycle from `gb`, the vertex `ga` comes before `gab`. -/
lemma reach_opposite (H : Hex a b D) {g : G} (h0 : ν g = b) (h0' : ν (g * a) = b)
    (h1 : (fac a b c col).Reachable g (g * a)) (h2 : ¬ (fac a b c col).Reachable g (g * b * a))
    {col' : G → G} (hv' : Valid a b c col')
    (hcol : ∀ x, x ∉ PathTheorem.hexagon a b g → col' x = col x)
    (hcol' : ∀ x ∈ PathTheorem.hexagon a b g, col' x = b) :
    (fac a b c col').Reachable (g * b) (g * a) := by
  classical
  let N : Equiv.Perm G := Equiv.ofBijective _
    ⟨C.injective I, Finite.surjective_of_injective (C.injective I)⟩
  have hNdef : ∀ x, N x = x * ν x := fun _ => rfl
  let u : ℕ → G := fun i => (N ^ i) (g * b)
  have hu0 : u 0 = g * b := rfl
  have hus : ∀ i, u (i + 1) = u i * ν (u i) := fun i => by
    show (N ^ (i + 1)) (g * b) = _
    rw [pow_succ', Equiv.Perm.mul_apply]; rfl
  have hNg : g * ν g = g * b := by rw [h0]
  have hgu : ∀ i, (fac a b c col).Reachable g (u i) := by
    intro i
    induction i with
    | zero => rw [hu0, ← hNg]; exact (C.adj I g).reachable
    | succ i ih => rw [hus]; exact ih.trans (C.adj I _).reachable
  have hpre : ∀ i, ∃ j, u (j + 1) = u i := by
    intro i
    obtain ⟨n, hn, hn'⟩ : ∃ n, 0 < n ∧ N ^ n = 1 := ⟨orderOf N, orderOf_pos N, pow_orderOf_eq_one N⟩
    refine ⟨i + (n - 1), ?_⟩
    show (N ^ (i + (n - 1) + 1)) (g * b) = (N ^ i) (g * b)
    rw [add_assoc, Nat.sub_add_cancel hn, pow_add, hn', mul_one]
  have hall : ∀ x, (fac a b c col).Reachable (g * b) x → ∃ i, x = u i := by
    intro x hx
    obtain ⟨w⟩ := hx.symm
    have key : ∀ y z, (fac a b c col).Walk y z → (∃ i, z = u i) → ∃ i, y = u i := by
      intro y z w
      induction w with
      | nil => exact id
      | @cons y y' z hadj _ ih =>
        intro hz
        obtain ⟨i, rfl⟩ := ih hz
        rcases C.step_of_adj I hadj with h | h
        · obtain ⟨j, hj⟩ := hpre i
          refine ⟨j, C.injective I ?_⟩
          show y * ν y = u j * ν (u j)
          rw [← h, ← hus, hj]
        · exact ⟨i + 1, by rw [hus]; exact h⟩
    exact key x _ w ⟨0, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, g * a = u m := hall (g * a) ((hgu 0).symm.trans h1)
  have hex : ∃ n, u n = g ∨ u n = g * a := ⟨m, Or.inr hm.symm⟩
  let n := Nat.find hex
  have hn : u n = g ∨ u n = g * a := Nat.find_spec hex
  have hmin : ∀ i, i < n → ¬ (u i = g ∨ u i = g * a) := fun i hi => Nat.find_min hex hi
  have hna : u n = g * a := by
    refine hn.resolve_left fun h => ?_
    -- otherwise the sequence closes up before it meets `ga`
    have hper : u (n + 1) = u 0 := by rw [hus, h, hNg, hu0]
    have hp : ∀ i, u (i + (n + 1)) = u i := by
      intro i
      show (N ^ (i + (n + 1))) (g * b) = (N ^ i) (g * b)
      rw [pow_add, Equiv.Perm.mul_apply]
      exact congrArg _ hper
    have hq : ∀ k i, u (i + (n + 1) * k) = u i := by
      intro k i
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, ← add_assoc, hp, ih]
    have h3 : u (m % (n + 1)) = g * a := by
      rw [← hq (m / (n + 1)), Nat.mod_add_div, hm]
    have h4 : m % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h5 | h5
    · exact hmin _ h5 (Or.inr h3)
    · rw [h5, h] at h3
      exact I.a1 (by simpa using h3.symm)
  -- the edges used are kept
  have hkeep : ∀ i, i < n → ν (u i) ≠ col' (u i) := by
    intro i hi
    by_cases h : u i ∈ PathTheorem.hexagon a b g
    swap
    · rw [hcol _ h]; exact C.used _
    rw [hcol' _ h]
    have h4 := hgu i
    have hb1 : ν (g * b) ≠ b := by have := C.next g; rwa [h0] at this
    have hb2 : ν (g * a * b) ≠ b := by have := C.next (g * a); rwa [h0'] at this
    rcases PathTheorem.mem_hexagon.1 h with h | h | h | h | h | h
    · exact absurd (Or.inl h) (hmin i hi)
    · rw [h]; exact hb1
    · exact absurd (Or.inr h) (hmin i hi)
    · rw [h]; exact hb2
    · rw [h] at h4; exact absurd h4 h2
    · intro h5
      have h6 := C.adj I (u i)
      rw [h5, h, H.bb] at h6
      rw [h] at h4
      exact h2 (h4.trans h6.reachable)
  have hreach : ∀ i, i ≤ n → (fac a b c col').Reachable (g * b) (u i) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl _
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ?_
      rw [hus]
      exact (I.adj hv' (C.letter _) (u i) (hkeep i (by omega))).reachable
  rw [← hna]
  exact hreach n le_rfl

open Classical in
/-- The last switch. -/
theorem last_switch (H : Hex a b D) {g : G} (hO : ∀ x ∈ PathTheorem.hexagon a b g, col x = a)
    (h0 : ν g = b) (h0' : ν (g * a) = b)
    (h1 : (fac a b c col).Reachable g (g * a)) (h2 : ¬ (fac a b c col).Reachable g (g * b * a))
    (hall : ∀ x, (fac a b c col).Reachable g x ∨ (fac a b c col).Reachable (g * b * a) x) :
    ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
  let O := PathTheorem.hexagon a b g
  have hOm : ∀ x, x ∈ O ↔ _ := fun x => PathTheorem.mem_hexagon (a := a) (b := b) (g := g)
  have hOb : ∀ x, x ∈ O → x * b ∈ O := by
    intro x hx
    rw [hOm] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  have hOa : ∀ x, x ∈ O → x * a ∈ O := by
    intro x hx
    rw [hOm] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [H.aa, H.aba, H.bb, true_or, or_true]
  let col' : G → G := fun x => if x ∈ O then b else col x
  have hin : ∀ x ∈ O, col' x = b := fun x hx => by simp [col', hx]
  have hout : ∀ x, x ∉ O → col' x = col x := fun x hx => by simp [col', hx]
  have hv : Valid a b c col' := by
    intro x
    by_cases hx : x ∈ O
    · rw [hin x hx]
      exact ⟨by simp, hin _ (hOb x hx)⟩
    · rw [hout x hx]
      refine ⟨(C.valid x).1, ?_⟩
      by_cases hx' : x * col x ∈ O
      · exfalso
        have h3 := (C.valid x).2
        rw [hO _ hx'] at h3
        apply hx
        have := hOa _ hx'
        rwa [← h3, H.aa] at this
      · rw [hout _ hx', (C.valid x).2]
  have ra : ∀ x ∈ O, (fac a b c col').Reachable x (x * a) := fun x hx =>
    (I.adj hv (by simp) x (by rw [hin x hx]; exact I.ab)).reachable
  have e1 : (fac a b c col').Reachable (g * b) (g * a) :=
    C.reach_opposite I H h0 h0' h1 h2 hv hout hin
  -- the same for `ga` in place of `g`
  have hsub : ∀ x, x ∈ PathTheorem.hexagon a b (g * a) ↔ x ∈ O := by
    intro x
    rw [hOm, PathTheorem.mem_hexagon]
    simp only [H.aa, H.aba, H.bb]
    tauto
  have hgab : (fac a b c col).Reachable (g * b * a) (g * a * b * a) := by
    rw [H.aba]
    exact (I.adj C.valid (by simp) _ (by
      rw [hO _ ((hOm _).2 (by simp))]; exact I.ab.symm)).reachable
  have e2 : (fac a b c col').Reachable (g * a * b) g := by
    have := C.reach_opposite I H (g := g * a) h0' (by rw [H.aa, h0])
      (by rw [H.aa]; exact h1.symm)
      (fun h => h2 ((h1.trans h).trans hgab.symm)) hv
      (fun x hx => hout x fun h => hx ((hsub x).2 h))
      (fun x hx => hin x ((hsub x).1 hx))
    rwa [H.aa] at this
  have e3 := ra g ((hOm _).2 (by simp))
  have e4 := ra (g * b) ((hOm _).2 (by simp))
  have e5 := ra (g * a * b) ((hOm _).2 (by simp))
  rw [H.aba] at e5
  have hOr : ∀ x ∈ O, (fac a b c col').Reachable g x := by
    intro x hx
    rcases (hOm x).1 hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl _
    · exact e3.trans e1.symm
    · exact e3
    · exact e2.symm
    · exact (e3.trans e1.symm).trans e4
    · exact e2.symm.trans e5
  have hstep : ∀ x y, (fac a b c col).Reachable x y → (fac a b c col').Reachable x y := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact .refl _
    | @cons x z y hadj _ ih =>
      refine .trans ?_ ih
      obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff hadj
      by_cases h4 : s = col' x
      · by_cases hx : x ∈ O
        · rw [hin x hx] at h4
          rw [h4]
          exact (hOr x hx).symm.trans (hOr _ (hOb x hx))
        · rw [hout x hx] at h4; exact absurd h4 h3
      · exact (I.adj hv hs x h4).reachable
  have hg : ∀ x, (fac a b c col').Reachable g x := by
    intro x
    rcases hall x with h | h
    · exact hstep _ _ h
    · exact (hOr _ ((hOm _).2 (by simp))).trans (hstep _ _ h)
  exact ⟨col', hv, fun x => (hg 1).symm.trans (hg x)⟩

end Directed

end HardCase
