import ReflDense.Choice

/-! The hexagons for the special cycles, if only points on a common hexagon have few common
neighbours. For the long cycle a common neighbour of `P_0` and `P_1` is used. -/

namespace ReflDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H

lemma nb_sym {p q : G ⧸ D} (h : Nb a D p q) : Nb a D q p := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z * a, h2, by rw [H.aa]; exact h1⟩

include xb xc E R

section
variable [Finite G]

/-- A common neighbour of `P_0` and `P_1` has a hexagon with two free points. -/
lemma exists_col {L : ℕ} (hL : ColCommon a D L) {v : G}
    (hv : ∀ k, Nb a D (g k : G ⧸ D) (v : G ⧸ D)) (nP : ∀ k, (g k : G ⧸ D) ≠ v)
    (Y : Set (G ⧸ D)) (hm : 2 * (4 + 2 * L + Y.ncard) < orderOf (c * b)) :
    ∃ e : G, (e : G ⧸ D) = v ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y :=
  exists_at H xb xc E R nP (fun k => hL _ _ (hv k)) Y hm

lemma cm_nb {p : G ⧸ D} (h : Cm a b c D g i p) (k : ZMod 2) :
    Nb a D (g k : G ⧸ D) p ∧ (g k : G ⧸ D) ≠ p := by
  obtain ⟨q, hq⟩ := h k
  exact ⟨hq.nbr H xb xc E R, fun h => hq.off H xb xc E R (Or.inl ⟨k, h.symm⟩)⟩

include I xa

/-- A hexagon for a special cycle that is not the long one. -/
lemma exists_he {L : ℕ} (hL : ColCommon a D L)
    {z : Cyl a b c g i neg} (hz : Spc a b c D g i neg z) (hz0 : z ≠ cyl a b c g i neg (g 0))
    (Y : Set (G ⧸ D)) (hm : 2 * (4 + 2 * L + Y.ncard) < orderOf (c * b)) :
    ∃ e, cyl a b c g i neg e = z ∧ (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      ∀ s, Fre a b c D g i neg (nb a b e s : G) ∧ ((nb a b e s : G) : G ⧸ D) ∉ Y := by
  obtain ⟨x, rfl, hx1⟩ := hz
  rcases dirty_cut H I xa xb xc E R hx1 with h | ⟨v, hv, hvd, hvo, hvx⟩
  · exact absurd (cyl_eq.2 h.symm) hz0
  have nP : ∀ {v : G}, ¬ OnC a b c D g i neg (v : G ⧸ D) → ∀ k, (g k : G ⧸ D) ≠ v :=
    fun hvo k h => hvo (Or.inl ⟨k, h.symm⟩)
  have hf : ∀ {v y : G}, ¬ OnC a b c D g i neg (v : G ⧸ D) → (y : G ⧸ D) = v →
      Re a b c g i neg v y := fun hvo hy =>
    full_off2 H I xa xb xc E R (fun k => (nP hvo k).symm) hy
  have hxv : Re a b c g i neg x v := hvx.elim id fun h => h.trans (hf hvo (H.pb v)).symm
  -- a common neighbour of `P_0` and `P_1` on this cycle
  obtain ⟨w, hw, hvw⟩ : ∃ w : G, Cm a b c D g i (w : G ⧸ D) ∧ Re a b c g i neg v w := by
    rcases hvd with h | h | ⟨q, hq, h⟩
    · exact absurd h hvo
    · exact ⟨v, h, .refl _⟩
    · obtain ⟨k, j, s, h0, hj, e1, rfl⟩ := hq
      refine ⟨_, h, ?_⟩
      have o1 := exOff H xb xc E R h0 hj s
      refine (hf hvo e1.symm).trans ?_
      have b1 := (band_ends H I xa xb xc (cv H xb xc E R) h0 hj).2.1
      cases s
      exacts [b1, b1.symm]
  have hwo : ¬ OnC a b c D g i neg (w : G ⧸ D) := (hw 0).choose_spec.off H xb xc E R
  obtain ⟨e, h1, h2, h3⟩ := exists_col H xb xc E R hL (fun k => (cm_nb H xb xc E R hw k).1)
    (nP hwo) Y hm
  exact ⟨e, cyl_eq.2 (hxv.trans (hvw.trans (hf hwo h1))).symm, h2, h3⟩

end

/-! ### The long cycle -/

omit xb xc E in
lemma ngk {k l : ZMod 2} : neg k ↔ neg l := by
  rcases t2 k l with rfl | rfl
  exacts [Iff.rfl, (R.sn k).symm]

/-- The third points of the two hexagons of the curve are free, if they are not on the curve. -/
lemma third_free (hn : ¬ neg 0) (k : ZMod 2) :
    Fre a b c D g i neg (nb a b (g k * (c * b) ^ 0) true : G) ∧
      Nb a D (g k : G ⧸ D) (nb a b (g k * (c * b) ^ 0) true : G) ∧
      Nb a D (g (k + 1) : G ⧸ D) (nb a b (g k * (c * b) ^ 0) true : G) ∧
      ((nb a b (g k * (c * b) ^ 0) true : G) : G ⧸ D) =
        (nb a b (g (k + 1) * (c * b) ^ (i (k + 1) + 1)) false : G) := by
  have hnk : ∀ l, ¬ neg l := fun l h => hn ((ngk H R).1 h)
  have p1 := prev_p H R (hnk k)
  have hne : ((nb a b (g k * (c * b) ^ 0) true : G) : G ⧸ D) ≠ g (k + 1) := by
    rw [← p1]; exact (nb_ne' H _ false).symm
  have e4 : ((nb a b (g k * (c * b) ^ 0) true : G) : G ⧸ D) =
      (nb a b (g (k + 1) * (c * b) ^ (i (k + 1) + 1)) false : G) := by
    have h1 := R.next (k + 1) (hnk _)
    rw [(u1 k).2] at h1
    rw [pow_zero, mul_one]
    change ((g k * b * a : G) : G ⧸ D) = (g (k + 1) * (c * b) ^ (i (k + 1) + 1) * a : G)
    rw [h1, nxt]
    have : ∀ y : G, y * b * a * b * a = y * a * b := fun y => by
      rw [← H.aba, H.aa]
    rw [this, H.pb]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, e4⟩
  · rintro (⟨l, h⟩ | ⟨l, h, -⟩)
    · rcases t2 k l with rfl | rfl
      exacts [nb_neP H _ _ _ h, hne h]
    · exact hnk l h
  · rintro q ⟨l, j, s, h0, hj, h1, -⟩
    rcases t2 k l with rfl | rfl
    · exact mid H xb xc E R h0 hj (Or.inl rfl) s true h1.symm
    · rw [e4] at h1
      exact mid H xb xc E R h0 hj (Or.inr rfl) s false h1.symm
  · exact nb_of_on H (nb_neP H _ _ _).symm (onP2 H k 0) (On.nb H _ _)
  · refine nb_of_on H hne.symm (h := hx a b (g k * (c * b) ^ 0)) ?_ (On.nb H _ _)
    rw [← p1]; exact On.nb H _ _

omit xb xc in
/-- The other form of the elements at a neighbour. -/
lemma flip_eq (u : G) (z : ℤ) : ((u * (c * b) ^ z * b * a : G) : G ⧸ D) =
    (u * (c * b) ^ (z - n) * a : G) := by
  have hb : b = (c * b) ^ (-(n : ℤ)) * r := by
    rw [E.eq, ← zpow_natCast, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have h3 : u * (c * b) ^ z * b * a = u * (c * b) ^ (z - n) * a * r := by
    calc u * (c * b) ^ z * b * a = u * (c * b) ^ z * ((c * b) ^ (-(n : ℤ)) * r) * a := by rw [← hb]
      _ = u * ((c * b) ^ z * (c * b) ^ (-(n : ℤ))) * (r * a) := by simp only [mul_assoc]
      _ = _ := by rw [← zpow_add, ← E.com, sub_eq_add_neg]; simp only [mul_assoc]
  rw [h3]; exact QuotientGroup.mk_mul_of_mem _ E.mem

variable [Finite G]
include I xa

/-- **A hexagon for the long cycle**, and a common neighbour of `P_0` and `P_1` on its cycle or on
the cycle of one of its points. -/
theorem exists_long {L : ℕ} (hL : ColCommon a D L) (hm : 2 * (4 + 2 * L) < orderOf (c * b))
    (n3 : ¬ Sol (c * b) (a * r) (-(3 * n : ℤ))) :
    ∃ e₀ w : G, cyl a b c g i neg e₀ = cyl a b c g i neg (g 0) ∧
      (∀ x ∈ hexagon a b e₀, col0 a b c g i neg x = a) ∧
      (∀ s, ¬ Dirty a b c D g i neg (nb a b e₀ s : G)) ∧
      (∀ s s', Sm a b c D g i (nb a b e₀ s : G) (nb a b e₀ s' : G) → s = s') ∧
      (∀ k, Nb a D (g k : G ⧸ D) (w : G ⧸ D)) ∧ (∀ k, (g k : G ⧸ D) ≠ w) ∧
      ((w : G ⧸ D) = (nb a b e₀ true : G) ∨
        ∀ x : G, (x : G ⧸ D) = w → cyl a b c g i neg x = cyl a b c g i neg (g 0)) := by
  have C := cv H xb xc E R
  by_cases hn : neg 0
  · -- the third point is on the curve
    have hU : OnC a b c D g i neg (nxt a b c g i 0 : G) := Or.inr ⟨0, hn, rfl⟩
    have nP : ∀ k, (g k : G ⧸ D) ≠ (nxt a b c g i 0 : G) := fun k h => C.third 0 k hn h.symm
    have hv : ∀ k, Nb a D (g k : G ⧸ D) (nxt a b c g i 0 : G) := by
      intro k
      rcases t2 0 k with rfl | rfl
      · exact nb_of_on H (nP 0) (onP2 H 0 (i 0 + 1)) (On.nb H _ true)
      · have h1 := (prev_n H R ((R.sn 0).2 hn)).2
        rw [show (0 + 1 + 1 : ZMod 2) = 0 from rfl] at h1
        have h2 := nP (0 + 1)
        rw [← h1] at h2 ⊢
        exact nb_of_on H h2 (onP2 H (0 + 1) 0) (On.nb H _ _)
    have hl : ∀ x : G, (x : G ⧸ D) = (nxt a b c g i 0 : G) →
        cyl a b c g i neg x = cyl a b c g i neg (g 0) := fun x h =>
      cyl_eq.2 (long_reach H I xa xb xc E R (by
        rw [rep_not (not_inner H xb xc E R fun k h' => nP k (h'.symm.trans h)), h]; exact hU) 0).symm
    obtain ⟨e, h1, h2, h3⟩ := exists_col H xb xc E R hL hv nP ∅ (by rw [Set.ncard_empty]; omega)
    refine ⟨e, _, hl e h1, h2, fun s => (h3 s).1.clean, fun s s' h => ?_, hv, nP, Or.inr hl⟩
    by_contra hs
    obtain rfl := bnot_of_ne hs
    exact nb_ne' H _ s ((h3 s).1.sm h).symm
  -- the third points are free
  have w0 := R.wide 0
  have hn2 := E.n2
  have nm := E.nm
  have n0 := E.n0
  have hi : i 0 + 1 = n := by
    have h1 := (prev_p H R hn).trans (next_p H R hn).symm
    rcases E.flip H xb xc (by omega) (by omega) h1 with h | h <;> omega
  obtain ⟨u1', u2, u3, -⟩ := third_free H xb xc E R hn 0
  obtain ⟨f1, -, -, f4⟩ := third_free H xb xc E R hn (0 + 1)
  rw [show (0 + 1 + 1 : ZMod 2) = 0 from rfl, hi] at f4
  set m := orderOf (c * b) with hmdef
  have sm : (c * b) ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact pow_orderOf_eq_one _
  -- the points as `S_z`
  let S : ℤ → G ⧸ D := fun z => ((g 0 * (c * b) ^ z * a : G) : G ⧸ D)
  have Sf : ∀ j : ℕ, ((nb a b (g 0 * (c * b) ^ j) false : G) : G ⧸ D) = S j := fun j => by
    simp only [S, zpow_natCast]; rfl
  have St : ∀ j : ℕ, ((nb a b (g 0 * (c * b) ^ j) true : G) : G ⧸ D) = S (j - n) := fun j => by
    simp only [S]; rw [← flip_eq H E R, zpow_natCast]; rfl
  have Sp : ∀ z, S (z + m) = S z := fun z => by
    simp only [S]; rw [zpow_add, sm, mul_one]
  have hP1 : S 0 = (g (0 + 1) : G ⧸ D) := by rw [← prev_p H R hn, Sf]; rfl
  have triS : ∀ z, Nb a D (g (0 + 1) : G ⧸ D) (S z) → Sol (c * b) (a * r) z := fun z h => by
    rw [← hP1] at h
    refine E.tri H xa xb xc (u := g 0) ?_
    simp only [S, zpow_zero, mul_one] at h
    exact h
  set j := m - n with hj
  have jm : j < m := by omega
  have cj : ((j : ℕ) : ℤ) = m - n := by rw [hj]; push_cast [nm.le]; ring
  let e₀ := g 0 * (c * b) ^ j * b
  have eP : (e₀ : G ⧸ D) = g 0 := by rw [H.pb, p_pow H]
  have he0 : hx a b e₀ = hx a b (g 0 * (c * b) ^ j) := hx_b H _
  have nt : ((nb a b e₀ true : G) : G ⧸ D) = nb a b (g 0 * (c * b) ^ 0) true := by
    change ((g 0 * (c * b) ^ j * b * b * a : G) : G ⧸ D) = _
    rw [H.bb, St, ← Sp]
    refine (Sf j).trans ?_
    rw [cj]; congr 1; push_cast; ring
  have nf : ((nb a b e₀ false : G) : G ⧸ D) = nb a b (g 0 * (c * b) ^ j) true := rfl
  set V := ((nb a b (g 0 * (c * b) ^ j) true : G) : G ⧸ D) with hV
  have V1 : V = S (-(2 * n)) := by
    rw [hV, St, ← Sp (-(2 * n)), cj]; congr 1; ring
  -- if `V` and `P_1` are neighbours, then `V` is a third point
  have hV1 : Nb a D (g (0 + 1) : G ⧸ D) V → Fre a b c D g i neg V := fun h => by
    have t1 := triS _ (V1 ▸ h)
    have t2 := triS (-(2 * n) + n) (by
      rw [show (-(2 * n) + n : ℤ) = ((0 : ℕ) : ℤ) - n by push_cast; ring, ← St]; exact u3)
    obtain ⟨r1, -⟩ := E.no_ring H xa xb xc t1 t2
    have r3 : (c * b) ^ (3 * n) = 1 := by
      rw [show (2 * -(2 * n) + n : ℤ) = -((3 * n : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        inv_eq_one, zpow_natCast] at r1
      exact r1
    obtain ⟨q, hq⟩ := orderOf_dvd_of_pow_eq_one r3
    rw [← hmdef] at hq
    have q1 : q = 1 := by
      have : q < 2 := by
        by_contra h3
        have := Nat.mul_le_mul_left m (not_lt.1 h3)
        omega
      interval_cases q <;> omega
    rw [q1, mul_one] at hq
    have : V = (nb a b (g (0 + 1) * (c * b) ^ 0) true : G) := by
      rw [f4, Sf, V1, ← Sp]; congr 1; rw [← hq]; push_cast; ring
    rw [this]; exact f1
  have nV0 : V ≠ g 0 := nb_neP H 0 j true
  have band0 : ∀ q, BK a b c D g i 0 V q → q = S (-(3 * n)) := by
    rintro q ⟨l, s, h0, hl, h1, h2⟩
    cases s
    · rcases E.flip H xb xc (by omega) jm h1.symm with h3 | h3
      · rw [h2]
        change ((nb a b (g 0 * (c * b) ^ l) true : G) : G ⧸ D) = _
        rw [St, ← Sp (-(3 * n))]
        have : (l : ℤ) = m - n - n := by omega
        rw [this]; congr 1; ring
      · omega
    · have := E.num H xb xc jm (by omega) _ h1
      omega
  have cV : ¬ Dirty a b c D g i neg V := by
    have bd : ∀ q, Bd a b c D g i V q → ¬ Nb a D (g (0 + 1) : G ⧸ D) V := fun q h h' =>
      (hV1 h').2 q h
    rintro ((⟨l, h⟩ | ⟨l, h, -⟩) | h | ⟨q, ⟨k, hq⟩, hc⟩)
    · rcases t2 0 l with rfl | rfl
      · exact nV0 h
      · have h1 := h.trans (prev_p H R hn).symm
        rcases E.flip H xb xc (by omega) jm h1.symm with h3 | h3 <;> omega
    · exact hn ((ngk H R).1 h)
    · obtain ⟨q, hq⟩ := h (0 + 1)
      exact bd q ⟨_, hq⟩ (hq.nbr H xb xc E R)
    · rcases t2 0 k with rfl | rfl
      · rw [band0 q hq] at hc
        exact n3 (triS _ (cm_nb H xb xc E R hc (0 + 1)).1)
      · exact bd q ⟨_, hq⟩ (hq.nbr H xb xc E R)
  -- the hexagon is none of the changed ones
  have key : ∀ k l, l ≤ i k + 1 → hx a b (g k * (c * b) ^ l) ≠ hx a b e₀ := by
    intro k l hl h
    rw [he0] at h
    have t := R.turn k
    rcases t2 0 k with rfl | rfl
    · have := hx_num H xb xc (by omega) jm h
      omega
    · have h1 := onP2 (a := a) (b := b) (c := c) (g := g) H (0 + 1) l
      rw [h] at h1
      rcases both H xb xc E R jm h1 with h2 | h2 <;> omega
  have hI : ¬ Inner b c g i e₀ := by
    rintro ⟨k, l, h0, hl, h⟩
    refine key k l (by omega) ?_
    rcases h with h | h <;> rw [h]
    rw [hx_b H]
  refine ⟨e₀, nb a b (g 0 * (c * b) ^ 0) true, cyl_eq.2 ?_, ?_, ?_, ?_, fun k => ?_, fun k h => ?_,
    Or.inl nt.symm⟩
  · refine (long_reach H I xa xb xc E R ?_ 0).symm
    rw [rep_not hI, eP]; exact Or.inl ⟨0, rfl⟩
  · intro x hx0
    rw [hx_iff H] at hx0
    refine ShortChains.col_a ?_ ?_
    · rintro ⟨k, l, hl, rfl | rfl⟩
      · exact key k l (by omega) hx0
      · rw [← pow_b H, hx_b H] at hx0
        exact key k (l + 1) (by omega) hx0
    · rintro ⟨u, hu, h⟩
      have h3 : hx a b u = hx a b e₀ := by
        rcases h with rfl | rfl
        · exact hx0
        · rwa [hx_b H] at hx0
      rcases cut_form H hu with ⟨k, -, rfl⟩ | ⟨k, l, -, h0, hl, -, h4, -⟩
      · rw [nxt, hx_a H, hx_b H] at h3
        exact key k _ le_rfl h3
      · exact key k l (by omega) (h4.symm.trans h3)
  · rintro (_ | _)
    · rw [nf]; exact cV
    · rw [nt]; exact u1'.clean
  · rintro (_ | _) (_ | _) h
    · rfl
    · refine absurd ?_ (nb_ne' H e₀ true)
      have h1 := h.symm
      rw [nt] at h1
      exact nt.trans (u1'.sm h1).symm
    · refine absurd ?_ (nb_ne' H e₀ true)
      rw [nt] at h
      exact nt.trans (u1'.sm h).symm
    · rfl
  · rcases t2 0 k with rfl | rfl
    exacts [u2, u3]
  · exact u1'.1 (Or.inl ⟨k, h.symm⟩)

end

end ReflDense
