import PancakeBounds.ThreePiece
import PancakeBounds.ThreeFair

/-!
# The last assembly, part 3: all places together

Finitely many places that do not disturb each other (`Sep`) give a layout `D` with `D.Fine`. `tele` counts the letters `x` with `rr ψ x = 1`: `[rr ψ x = 1]` is the step at
`x` of `(x - ψ x - 1) / 3`, except at the borders of the intervals. A place of three groups raises `ψ` by `3` and saves one such letter.
-/

namespace Pancake.Three
open Pancake.FT Finset

theorem border_card {H : ℤ} (hH : 0 < H) (N : ℕ) (X : Set ℤ) (h : ∀ x ∈ X, -1 ≤ x ∧ x < N ∧ (x + 1) / H ≠ x / H) : (X.ncard : ℤ) ≤ N / H + 1 := by
  have h1 : X.ncard ≤ (Finset.Icc (0 : ℤ) (N / H) : Set ℤ).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun x => (x + 1) / H) (fun x hx => ?_) (fun x hx y hy hxy => ?_) (Set.toFinite _)
    · obtain ⟨h1, h2, -⟩ := h x hx
      exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Int.ediv_nonneg (by omega) hH.le, Int.ediv_le_ediv hH (by omega)⟩)
    · have key : ∀ x ∈ X, x + 1 = H * ((x + 1) / H) := fun x hx => by
        have h3 := (h x hx).2.2
        have e1 := Int.mul_ediv_add_emod (x + 1) H
        have e2 := Int.emod_nonneg (x + 1) hH.ne'
        have e3 := Int.emod_lt_of_pos (x + 1) hH
        by_contra hne
        refine h3 (le_antisymm ?_ (Int.ediv_le_ediv hH (by omega)))
        rw [Int.le_ediv_iff_mul_le hH, mul_comm]; omega
      have e1 := key x hx; have e2 := key y hy
      simp only at hxy
      rw [hxy] at e1; omega
  rw [Set.ncard_coe_finset, Int.card_Icc] at h1
  have : 0 ≤ (N : ℤ) / H := Int.ediv_nonneg (by omega) hH.le
  omega

/-- **The count.** -/
theorem tele {H : ℤ} (hH : 0 < H) (ψ : ℤ → ℤ) (N : ℕ) (h1 : ∀ z, z / H = (z - 1) / H → ψ z = ψ (z - 1) ∨ (rr ψ (z - 1) = 2 ∧ (ψ z = ψ (z - 1) + 1 ∨ ψ z = ψ (z - 1) - 1)))
    (h2 : ∀ z, z / H ≠ (z - 1) / H → ψ z ≤ ψ (z - 1) + 2) :
    3 * ({x : ℤ | 0 ≤ x ∧ x < N ∧ rr ψ x = 1}.ncard : ℤ) ≤ N - ψ (N - 1) + ψ (-1) + 2 + 6 * (N / H + 1) := by
  classical
  have step : ∀ M : ℕ, ({x : ℤ | 0 ≤ x ∧ x < M ∧ rr ψ x = 1}.ncard : ℤ) ≤ ((M - 1 : ℤ) - ψ (M - 1) - 1) / 3 - ((-1 : ℤ) - ψ (-1) - 1) / 3 +
      2 * ({x : ℤ | -1 ≤ x ∧ x + 1 < (M : ℤ) ∧ (x + 1) / H ≠ x / H}.ncard : ℤ) := by
    intro M
    induction M with
    | zero =>
      have : {x : ℤ | 0 ≤ x ∧ x < (0 : ℕ) ∧ rr ψ x = 1} = ∅ := by ext x; simp; omega
      rw [this]; simp
    | succ M ih =>
      have f1 : ∀ K : ℤ, {x : ℤ | 0 ≤ x ∧ x < K ∧ rr ψ x = 1}.Finite := fun K => (Set.finite_Ico 0 K).subset fun x hx => ⟨hx.1, hx.2.1⟩
      have f2 : ∀ K : ℤ, {x : ℤ | -1 ≤ x ∧ x + 1 < K ∧ (x + 1) / H ≠ x / H}.Finite := fun K => (Set.finite_Ico (-1) K).subset fun x hx => ⟨hx.1, by have := hx.2.1; omega⟩
      have g1 : ({x : ℤ | 0 ≤ x ∧ x < (M + 1 : ℕ) ∧ rr ψ x = 1}.ncard : ℤ) ≤ {x : ℤ | 0 ≤ x ∧ x < M ∧ rr ψ x = 1}.ncard + (if rr ψ M = 1 then 1 else 0) := by
        split_ifs with h
        · refine mod_cast (Set.ncard_le_ncard (t := insert (M : ℤ) {x : ℤ | 0 ≤ x ∧ x < M ∧ rr ψ x = 1}) (fun x hx => ?_) ((f1 _).insert _)).trans (Set.ncard_insert_le _ _)
          obtain ⟨a1, a2, a3⟩ := hx
          by_cases hx : x = M
          · exact .inl hx
          · exact .inr ⟨a1, by push_cast at a2; omega, a3⟩
        · rw [add_zero]
          refine mod_cast Set.ncard_le_ncard (fun x hx => ?_) (f1 _)
          obtain ⟨a1, a2, a3⟩ := hx
          refine ⟨a1, ?_, a3⟩
          have : x ≠ M := fun e => h (e ▸ a3)
          push_cast at a2; omega
      have g2 : ({x : ℤ | -1 ≤ x ∧ x + 1 < (M : ℤ) ∧ (x + 1) / H ≠ x / H}.ncard : ℤ) + (if (M : ℤ) / H = ((M : ℤ) - 1) / H then 0 else 1) ≤
          {x : ℤ | -1 ≤ x ∧ x + 1 < ((M + 1 : ℕ) : ℤ) ∧ (x + 1) / H ≠ x / H}.ncard := by
        split_ifs with h
        · rw [add_zero]
          exact mod_cast Set.ncard_le_ncard (fun x hx => ⟨hx.1, by have := hx.2.1; push_cast; omega, hx.2.2⟩) (f2 _)
        · have : (M : ℤ) - 1 ∉ {x : ℤ | -1 ≤ x ∧ x + 1 < (M : ℤ) ∧ (x + 1) / H ≠ x / H} := fun h => by have := h.2.1; omega
          have e := Set.ncard_insert_of_notMem this (f2 _)
          have e' := Set.ncard_le_ncard (s := insert ((M : ℤ) - 1) {x : ℤ | -1 ≤ x ∧ x + 1 < (M : ℤ) ∧ (x + 1) / H ≠ x / H})
            (t := {x : ℤ | -1 ≤ x ∧ x + 1 < ((M + 1 : ℕ) : ℤ) ∧ (x + 1) / H ≠ x / H}) (fun x hx => by
              rcases hx with rfl | hx
              · exact ⟨by omega, by push_cast; omega, by rw [sub_add_cancel]; exact h⟩
              · exact ⟨hx.1, by have := hx.2.1; push_cast; omega, hx.2.2⟩) (f2 _)
          omega
      have g3 := h1 M; have g4 := h2 M
      have e0 : ((M + 1 : ℕ) : ℤ) - 1 = M := by push_cast; ring
      rw [e0]
      unfold rr at g1 g3 ih ⊢
      by_cases hb : (M : ℤ) / H = ((M : ℤ) - 1) / H
      · rw [ite_eq_left hb] at g2
        have g3 := g3 hb
        split_ifs at g1 <;> omega
      · rw [ite_eq_right hb] at g2
        have g4 := g4 hb
        split_ifs at g1 <;> omega
  have s1 := step N
  have s2 := border_card hH N {x : ℤ | -1 ≤ x ∧ x + 1 < (N : ℤ) ∧ (x + 1) / H ≠ x / H} fun x hx => ⟨hx.1, by have := hx.2.1; omega, hx.2.2⟩
  omega

/-- a place as a piece -/
structure PP (n H : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (φ : ℤ → ZMod 3) (R a : ℤ) where
  k : ℤ
  σ : ℤ
  τ : ℤ
  C : Set ℤ
  c : ℤ → ℤ
  S : ℤ → Shape
  g : ℤ → ℕ → ℤ
  dir : ℤ → ℕ → Bool
  pc : Pc n H p top φ (a / H) a (a + R) σ τ ((φ (a / H)).val : ℤ) (3 * k) C c S g dir
  lo : a < σ
  le : σ ≤ τ
  hi : τ < a + R
  en : τ + 9 < n
  blk : a / H = (a + R) / H
  two : k = 1 ∨ k = 0 ∧ ∃ m ∈ C, Two (loc H φ (a / H) ((φ (a / H)).val : ℤ) c) (S m) (g m) (dir m)

theorem pp_of {n H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {φ : ℤ → ZMod 3} {R a : ℤ} (hH : 0 < H) (h : Place H p (Gd n H p top) (Gd₂ n H p top) (Dp n H p top) φ R a) :
    Nonempty (PP n H p top φ R a) := by
  obtain ⟨k, σ, τ, C, c, S, g, dir, h1, h2, h3, h4, h5, h6⟩ := place_piece hH h
  exact ⟨⟨k, σ, τ, C, c, S, g, dir, h1, h2, h3, h4, h5, h.1, h6⟩⟩

section
variable {n : ℕ} {H : ℤ} {p : Equiv.Perm ℤ} {top : ℤ} {φ : ℤ → ZMod 3} {R : ℤ} {ι : Type} [Fintype ι] {a : ι → ℤ} (L : ∀ i, PP n H p top φ R (a i))

/-- the phase with all places -/
def Ps (z : ℤ) : ℤ := ((φ (z / H)).val : ℤ) + ∑ i, (L i).c z

open Classical in
/-- the layout of all places -/
noncomputable def dat : Dat where
  ψ := Ps L
  Cen := {m | ∃ i, m ∈ (L i).C}
  S m := if h : ∃ i, m ∈ (L i).C then (L h.choose).S m else Shape.s0
  g m := if h : ∃ i, m ∈ (L i).C then (L h.choose).g m else fun _ => 0
  dir m := if h : ∃ i, m ∈ (L i).C then (L h.choose).dir m else fun _ => true

variable (hH : 0 < H) (sep : ∀ i j, i ≠ j → ∀ u u', |u - a i| ≤ R + 20 → |u' - a j| ≤ R + 20 → ¬ Ball p 50 u u')

include hH in
theorem PP.inb {R a : ℤ} (P : PP n H p top φ R a) {z : ℤ} (h1 : a ≤ z) (h2 : z ≤ a + R) : z / H = a / H :=
  le_antisymm (P.blk ▸ Int.ediv_le_ediv hH h2) (Int.ediv_le_ediv hH h1)

theorem PP.out {R a : ℤ} (P : PP n H p top φ R a) {z : ℤ} (h : ¬ (a < z ∧ z < a + R)) : (3 : ℤ) ∣ P.c z := by
  have h1 := P.lo; have h2 := P.hi
  by_cases h3 : z ≤ P.σ
  · rw [P.pc.left z h3]; exact dvd_zero _
  · rw [P.pc.right z (by have := P.le; omega)]; exact dvd_mul_right _ _

theorem PP.same {R a : ℤ} (P : PP n H p top φ R a) {z : ℤ} (h : ¬ (a < z ∧ z ≤ a + R)) : P.c z = P.c (z - 1) := by
  have h1 := P.lo; have h2 := P.hi
  by_cases h3 : z ≤ P.σ
  · rw [P.pc.left z h3, P.pc.left _ (by omega)]
  · rw [P.pc.right z (by have := P.le; omega), P.pc.right _ (by have := P.le; omega)]

include sep in
theorem far (hR : 0 ≤ R) {i j : ι} (hij : i ≠ j) {u u' : ℤ} (h : Ball p 50 u u') (h1 : a i ≤ u + 20) (h2 : u ≤ a i + R + 20) (h3 : a j ≤ u' + 20) (h4 : u' ≤ a j + R + 20) : False :=
  sep i j hij u u' (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) h

include sep in
theorem cen_uniq {i j : ι} {m : ℤ} (h : m ∈ (L i).C) (h' : m ∈ (L j).C) : i = j := by
  by_contra hij
  have h1 := (L i).pc.win m h; have h2 := (L j).pc.win m h'
  have := (L i).lo; have := (L i).hi; have := (L j).lo; have := (L j).hi
  exact far sep (by omega) hij ((Ball.zero m).mono (Nat.zero_le _)) (by omega) (by omega) (by omega) (by omega)

include sep in
theorem dat_eq {i : ι} {m : ℤ} (h : m ∈ (L i).C) : (dat L).S m = (L i).S m ∧ (dat L).g m = (L i).g m ∧ (dat L).dir m = (L i).dir m := by
  have h1 : ∃ i, m ∈ (L i).C := ⟨i, h⟩
  have h2 : h1.choose = i := cen_uniq L sep h1.choose_spec h
  simp only [dat, dite_eq_left h1]
  rw [h2]; exact ⟨rfl, rfl, rfl⟩

/-- only the piece `i` counts at `z` -/
theorem ps_one (i : ι) (z : ℤ) (h : ∀ j, j ≠ i → (3 : ℤ) ∣ (L j).c z) : ∃ q, Ps L z = ((φ (z / H)).val : ℤ) + (L i).c z + 3 * q := by
  classical
  obtain ⟨q, hq⟩ := Finset.dvd_sum (s := univ.erase i) (f := fun j => (L j).c z) fun j hj => h j (Finset.ne_of_mem_erase hj)
  refine ⟨q, ?_⟩
  rw [← hq, Ps, ← Finset.add_sum_erase univ (fun j => (L j).c z) (Finset.mem_univ i)]
  ring

include hH sep in
theorem ps_loc {i : ι} {m x : ℤ} (hm : m ∈ (L i).C) (hx : Ball p 50 m x) : rr (Ps L) x = rr (loc H φ (a i / H) ((φ (a i / H)).val : ℤ) (L i).c) x := by
  have w := (L i).pc.win m hm
  have := (L i).lo; have := (L i).hi
  obtain ⟨q, hq⟩ := ps_one L i x fun j hj => (L j).out fun h => far sep (by omega) hj.symm hx (by omega) (by omega) (by omega) (by omega)
  unfold rr loc
  split_ifs with h
  · rw [hq, h]; omega
  · obtain ⟨q', hq'⟩ := (L i).out (z := x) fun h' => h ((L i).inb hH h'.1.le h'.2.le)
    rw [hq, hq']; omega

include hH sep in
/-- the steps of the phase inside the intervals -/
theorem ps_jmp (z : ℤ) (hz : z / H = (z - 1) / H) :
    Ps L z = Ps L (z - 1) ∨ (rr (Ps L) (z - 1) = 2 ∧ ((Ps L z = Ps L (z - 1) + 1 ∧ z - 1 ∈ (dat L).Cen) ∨ Ps L z = Ps L (z - 1) - 1)) := by
  classical
  by_cases h : ∃ i, a i < z ∧ z ≤ a i + R
  · obtain ⟨i, h1, h2⟩ := h
    have o : ∀ j, j ≠ i → ¬ (a j ≤ z ∧ z ≤ a j + R + 1) := fun j hj h3 =>
      far sep (by omega) hj.symm ((Ball.zero z).mono (Nat.zero_le _)) (by omega) (by omega) (by omega) (by omega)
    have e1 : Ps L z - Ps L (z - 1) = (L i).c z - (L i).c (z - 1) := by
      unfold Ps
      rw [← Finset.add_sum_erase univ (fun j => (L j).c z) (Finset.mem_univ i), ← Finset.add_sum_erase univ (fun j => (L j).c (z - 1)) (Finset.mem_univ i), hz,
        Finset.sum_congr rfl fun j hj => (L j).same fun h => o j (Finset.ne_of_mem_erase hj) (by omega)]
      ring
    obtain ⟨q, hq⟩ := ps_one L i (z - 1) fun j hj => (L j).out fun h => o j hj (by omega)
    rw [(L i).inb hH (z := z - 1) (by omega) (by omega)] at hq
    rcases (L i).pc.jmp z with h3 | ⟨h3, ⟨h4, h5⟩ | h4⟩
    · left; omega
    · right; exact ⟨by unfold rr; rw [hq]; omega, .inl ⟨by omega, i, h5⟩⟩
    · right; exact ⟨by unfold rr; rw [hq]; omega, .inr (by omega)⟩
  · left
    push Not at h
    unfold Ps
    rw [hz, Finset.sum_congr rfl fun j _ => (L j).same fun h' => by have := h j h'.1; omega]

include hH in
theorem ps_border (z : ℤ) (hz : z / H ≠ (z - 1) / H) : Ps L z ≤ Ps L (z - 1) + 2 := by
  unfold Ps
  have h1 := ZMod.val_lt (φ (z / H))
  rw [Finset.sum_congr rfl fun j _ => (L j).same fun h' => hz (((L j).inb hH h'.1.le h'.2).trans ((L j).inb hH (z := z - 1) (by omega) (by omega)).symm)]
  omega

include hH sep in
/-- **The layout is fine.** -/
theorem dat_fine : (dat L).Fine n p := by
  have cl : ∀ m ∈ (dat L).Cen, ∀ x, Ball p 20 m x → 9 ≤ x ∧ x + 9 < n ∧ x / H = (x - 1) / H ∧ (x + 1) / H = x / H := by
    rintro m ⟨i, hm⟩ x hx
    obtain ⟨h1, h2, h3, -⟩ := ((L i).pc.win m hm).1 x (hx.mono (by omega))
    have e1 := Int.ediv_le_ediv hH (show x - 9 ≤ x - 1 by omega)
    have e2 := Int.ediv_le_ediv hH (show x - 1 ≤ x by omega)
    have e3 := Int.ediv_le_ediv hH (show x ≤ x + 1 by omega)
    have e4 := Int.ediv_le_ediv hH (show x + 1 ≤ x + 9 by omega)
    exact ⟨h1, h2, by omega, by omega⟩
  have cross : ∀ {i j : ι} {m m' x : ℤ}, m ∈ (L i).C → m' ∈ (L j).C → Ball p 20 m x → Ball p 20 m' x → i = j := fun {i j m m' x} hm hm' h h' => by
    by_contra hij
    have h1 := (L i).pc.win m hm; have h2 := (L j).pc.win m' hm'
    have := (L i).lo; have := (L i).hi; have := (L j).lo; have := (L j).hi
    exact far sep (by omega) hij ((h.trans h'.symm).mono (by omega)) (by omega) (by omega) (by omega) (by omega)
  have insd : ∀ {i : ι} {m : ℤ}, m ∈ (L i).C → Ins p (Ps L) m ((L i).S m) ((L i).g m) ((L i).dir m) := fun {i m} hm =>
    ((L i).pc.ins m hm).congr fun x hx => ps_loc L hH sep hm (hx.mono (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m ⟨i, hm⟩
    obtain ⟨e1, e2, e3⟩ := dat_eq L sep hm
    rw [e1, e2, e3]; exact insd hm
  · rintro m ⟨i, hm⟩ m' ⟨j, hm'⟩ u hu v hv h
    obtain ⟨e1, e2, -⟩ := dat_eq L sep hm; obtain ⟨e1', e2', -⟩ := dat_eq L sep hm'
    rw [e1] at hu; rw [e1'] at hv; rw [e2, e2'] at h
    have b1 := (insd hm).ball u hu; have b2 := (insd hm').ball v hv
    rw [h] at b1
    obtain rfl := cross hm hm' (b1.mono (by omega)) (b2.mono (by omega))
    exact (L i).pc.disj m hm m' hm' u hu v hv h
  · rintro m ⟨i, hm⟩ hs m' ⟨j, hm'⟩ x hx hx'
    obtain rfl := cross hm hm' hx hx'
    rw [(dat_eq L sep hm).1] at hs
    exact (L i).pc.apart m hm hs m' hm' x hx hx'
  · intro m hm x hx
    have := cl m hm x hx; omega
  · intro m hm x hx h
    have h1 := ps_jmp L hH sep x (cl m hm x hx).2.2.1
    change rr (Ps L) x = 0 at h; show rr (Ps L) (x - 1) = 2
    unfold rr at *; omega
  · intro m hm x hx h
    have h1 := ps_jmp L hH sep (x + 1) (by rw [add_sub_cancel_right]; exact (cl m hm x hx).2.2.2)
    rw [add_sub_cancel_right] at h1
    change rr (Ps L) x = 1 at h; show rr (Ps L) (x + 1) = 2
    unfold rr at *; omega
  · intro m hm x hx h
    have h1 := ps_jmp L hH sep x (cl m hm x hx).2.2.1
    change rr (Ps L) x = 2 at h; show rr (Ps L) (x - 1) = 1 ∨ _
    rcases h1 with h1 | ⟨h1, ⟨h2, h3⟩ | h2⟩
    · left; unfold rr at *; omega
    · right; exact h3
    · unfold rr at *; omega

include hH sep in
theorem dat_rg : ({x : ℤ | 0 ≤ x ∧ x < n ∧ ¬ (dat L).Rg x}.ncard : ℤ) ≤ n / H + 1 := by
  refine border_card hH n _ fun x ⟨h0, h1, h2⟩ => ⟨by omega, h1, fun h => h2 ?_⟩
  have h3 := ps_jmp L hH sep (x + 1) (by rw [add_sub_cancel_right]; exact h)
  rw [add_sub_cancel_right] at h3
  show (rr (Ps L) x = 0 → rr (Ps L) (x + 1) = 1) ∧ (rr (Ps L) x = 1 → rr (Ps L) (x + 1) = 2) ∧ (rr (Ps L) x = 2 → rr (Ps L) (x + 1) = 2 → _)
  rcases h3 with h3 | ⟨h3, ⟨h4, h5⟩ | h4⟩
  · unfold rr at *; refine ⟨?_, ?_, ?_⟩ <;> omega
  · unfold rr at *; exact ⟨by omega, by omega, fun _ _ => h5⟩
  · unfold rr at *; refine ⟨?_, ?_, ?_⟩ <;> omega

include hH sep in
theorem dat_count (ha : ∀ i, 0 ≤ a i) : 3 * ({x : ℤ | 0 ≤ x ∧ x < n ∧ rr (Ps L) x = 1}.ncard : ℤ) ≤ n - 3 * ∑ i, (L i).k + 4 + 6 * (n / H + 1) := by
  have h1 := tele hH (Ps L) n (fun z hz => (ps_jmp L hH sep z hz).imp id fun h => ⟨h.1, h.2.imp And.left id⟩) (ps_border L hH)
  have h2 : Ps L (-1) ≤ 2 := by
    unfold Ps
    rw [Finset.sum_eq_zero fun i _ => (L i).pc.left (-1) (by have := (L i).lo; have := ha i; omega)]
    have := ZMod.val_lt (φ (-1 / H)); omega
  have h3 : 3 * ∑ i, (L i).k ≤ Ps L (n - 1) := by
    unfold Ps
    rw [Finset.sum_congr rfl fun i _ => (L i).pc.right (n - 1) (by have := (L i).en; omega), ← Finset.mul_sum]
    omega
  omega

include hH sep in
/-- the blocks with two base pairs -/
theorem dat_two : ∃ C₂ : Finset ℤ, (C₂.card : ℤ) + ∑ i, (L i).k = Fintype.card ι ∧
    ∀ m ∈ C₂, m ∈ (dat L).Cen ∧ ∃ B ∈ ((dat L).S m).blk, ∃ e e', e ≠ e' ∧ (dat L).IsB m B e ∧ (dat L).IsB m B e' := by
  classical
  have h1 : ∀ i, ∃ m, (L i).k = 0 → m ∈ (L i).C ∧ Two (loc H φ (a i / H) ((φ (a i / H)).val : ℤ) (L i).c) ((L i).S m) ((L i).g m) ((L i).dir m) := fun i => by
    rcases (L i).two with h | ⟨-, m, h⟩
    · exact ⟨0, fun h' => by omega⟩
    · exact ⟨m, fun _ => h⟩
  choose f hf using h1
  refine ⟨(univ.filter fun i => (L i).k = 0).image f, ?_, fun m hm => ?_⟩
  · have inj : Set.InjOn f (univ.filter fun i => (L i).k = 0 : Finset ι) := fun i hi j hj h => by
      have a1 := (hf i (Finset.mem_filter.1 hi).2).1; have a2 := (hf j (Finset.mem_filter.1 hj).2).1
      rw [← h] at a2; exact cen_uniq L sep a1 a2
    rw [Finset.card_image_of_injOn inj, Finset.card_filter, ← Finset.card_univ,
      Finset.card_eq_sum_ones]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (L i).two with h | ⟨h, -⟩ <;> rw [h] <;> simp
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨h1, h2⟩ := hf i (Finset.mem_filter.1 hi).2
    refine ⟨⟨i, h1⟩, ?_⟩
    obtain ⟨e1, e2, e3⟩ := dat_eq L sep h1
    unfold Dat.IsB
    rw [e1, e2, e3]
    exact h2.congr ((L i).pc.ins _ h1) fun x hx => ps_loc L hH sep h1 (hx.mono (by omega))
end
end Pancake.Three
