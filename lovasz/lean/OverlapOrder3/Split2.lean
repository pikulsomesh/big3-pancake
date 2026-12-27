import OverlapOrder3.Split

/-! The main lemma on cuts off the closed walk, `V_cut`. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Trio
variable {T : Trio G} {m : ℕ} (B : Big T m) (hm : 2953 ≤ m) (hk : 40 ≤ orderOf T.t)
  {d : G} {ε : ℤ}
include B hm

/-- If a site of `A` moves out of `A` by a translation, a run in between meets the cut. -/
lemma change (D : T.Base d ε) {A : Finset G} (hA : TC T.zig A) (l : ℤ) (e : ℕ)
    (h0 : T.t ^ l * T.zig.ψ d ∈ A) (h1 : T.t ^ (l + e) * T.zig.ψ d ∉ A) :
    ∃ j < e + 1, T.pt (T.t ^ (l + (j : ℕ)) * d) ∈ bdc T A := by
  have h3 := le_ord B
  induction e with
  | zero => simp [h0] at h1
  | succ e ih =>
    by_cases h : T.t ^ (l + e) * T.zig.ψ d ∈ A
    · have key : ∀ i : ℤ, (T.t ^ i * T.zig.ψ d ∈ A ↔ T.t ^ (i - ε) * T.zig.ψ d ∈ A) ∨
          T.pt (T.t ^ i * d) ∈ bdc T A := by
        intro i
        by_contra hno
        rw [not_or] at hno
        apply hno.1
        rcases dich B D hA hno.2 with h4 | h4
        · have := arc_last D (by omega) hA h4
          exact iff_of_true this.1 this.2
        · have := arc_last D (by omega) (Zig.TC.sdiff T.zig T.zig.TC_V hA) h4
          exact iff_of_false (Finset.mem_sdiff.1 this.1).2 (Finset.mem_sdiff.1 this.2).2
      push_cast at h1
      rcases D with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases key (l + (e + 1 : ℕ)) with h5 | h5
        · rw [show l + ((e + 1 : ℕ) : ℤ) - 1 = l + e by push_cast; ring] at h5
          exact absurd (h5.2 h) (by push_cast; exact h1)
        · exact ⟨e + 1, by omega, h5⟩
      · rcases key (l + e) with h5 | h5
        · rw [show l + (e : ℤ) - -1 = l + (e + 1) by ring] at h5
          exact absurd (h5.1 h) h1
        · exact ⟨e, by omega, h5⟩
    · obtain ⟨j, hj, h'⟩ := ih h
      exact ⟨j, by omega, h'⟩

/-- Runs that are close to each other lie on the same side. -/
lemma jump (D : T.Base d ε) {A : Finset G} (hA : TC T.zig A) (hAV : A ⊆ T.zig.V)
    (hc : (cut T.zig T.zig.V A).card ≤ 9) {i : ℤ} {e : ℕ} (he : e ≤ 19) (h1 : Arc T d A i)
    (h2 : Arc T d (T.zig.V \ A) (i + e)) : False := by
  classical
  let X := A \ tr (T.tl (-(e : ℤ))) A
  have mX : ∀ g, g ∈ X ↔ g ∈ A ∧ T.t ^ (e : ℤ) * g ∉ A := by
    intro g
    simp only [X, Finset.mem_sdiff, T.mem_trt, neg_neg]
  have hX : TC T.zig X := Zig.TC.sdiff T.zig hA (tr_TC (T.aut _) hA)
  have hXV : X ⊆ T.zig.V := Finset.sdiff_subset.trans hAV
  have hb := card_bdc (T := T) A
  have c1 : (cut T.zig T.zig.V X).card ≤ 18 := by
    have h3 := T.zig.cut_diff_V hAV (B := tr (T.tl (-(e : ℤ))) A) (by
      intro g hg
      rw [T.mem_trt] at hg; exact T.V_t.1 (hAV hg))
    rw [cut_tr (T.aut _) _ A (T.tr_V _), card_tr] at h3
    change (cut T.zig T.zig.V (A \ tr (T.tl (-(e : ℤ))) A)).card ≤ 18
    omega
  have c2 := sites_count B hXV (bdc T A) (e + 1) (fun d ε D l hl => by
    rw [mX, T.ttL] at hl
    exact change B hm D hA l e hl.1 (by rw [add_comm]; exact hl.2))
  have c3 : (bdc T A).card * (e + 1) ≤ 18 * 20 := Nat.mul_le_mul (by omega) (by omega)
  have c4 : (cut T.zig Finset.univ X).card ≤ 738 := by omega
  refine no_big_cut B hX (by omega) (arc_whole B hX c4 hm (d := d) (i := i) fun j h3 h4 => ?_)
    (arc_whole B (compl_TC hX) (by rw [T.zig.cut_compl]; exact c4) hm (d := d) (i := i + e)
      fun j h3 h4 => ?_)
  · rw [mX]
    refine ⟨h1 j h3 h4, ?_⟩
    rw [← T.ψi_t, T.ttL, add_comm]
    exact (Finset.mem_sdiff.1 (h2 j h3 h4)).2
  · rw [Finset.mem_compl, mX]
    exact fun h => (Finset.mem_sdiff.1 (h2 j h3 h4)).2 h.1

include hk

/-- All runs of one kind that avoid the cut lie on one side, once one does. -/
lemma color (D : T.Base d ε) {A : Finset G} (hA : TC T.zig A) (hAV : A ⊆ T.zig.V)
    (hc : (cut T.zig T.zig.V A).card ≤ 9) {i₀ : ℤ} (h0 : Arc T d A i₀) (i : ℤ)
    (hi : T.pt (T.t ^ i * d) ∉ bdc T A) : Arc T d A i := by
  have hb := card_bdc (T := T) A
  have key : ∀ n : ℕ, T.pt (T.t ^ (i₀ + n) * d) ∉ bdc T A → Arc T d A (i₀ + n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases dich B D hA hn with h | h
      · exact h
      · exfalso
        by_cases h19 : n ≤ 19
        · exact jump B hm D hA hAV hc h19 h0 h
        · obtain ⟨j, hj, h1⟩ := window B D (bdc T A) (n := 19) (by omega) (by omega)
            (i₀ + (n - 19 : ℕ))
          have e : i₀ + ((n - 19 : ℕ) : ℤ) + j = i₀ + ((n - 19 + j : ℕ) : ℤ) := by push_cast; ring
          rw [e] at h1
          have h2 := ih _ (by omega) h1
          refine jump B hm D hA hAV hc (e := 19 - j) (by omega) h2 ?_
          rw [show i₀ + ((n - 19 + j : ℕ) : ℤ) + ((19 - j : ℕ) : ℤ) = i₀ + n by
            rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub hj.le]; push_cast; ring]
          exact h
  have hp := orderOf_pos T.t
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (i - i₀) % (orderOf T.t : ℤ) :=
    ⟨((i - i₀) % (orderOf T.t : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))⟩
  have he : T.t ^ (i₀ + n) = T.t ^ i := by
    rw [zpow_add, hn, zpow_mod_orderOf, ← zpow_add]; congr 1; ring
  have h1 := key n (by rwa [he])
  intro j h2 h3
  rw [← he]; exact h1 j h2 h3

/-- The two kinds of runs do not lie on different sides. -/
lemma no_pure {A : Finset G} (hA : TC T.zig A) (hAV : A ⊆ T.zig.V)
    (hc : (cut T.zig T.zig.V A).card ≤ 9) {i j : ℤ} (h1 : Arc T 1 A i)
    (h2 : Arc T T.b (T.zig.V \ A) j) : False := by
  classical
  have D1 : T.Base 1 1 := Or.inl ⟨rfl, rfl⟩
  have D2 : T.Base T.b (-1) := Or.inr ⟨rfl, rfl⟩
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun M : Finset G =>
      TC T.zig M ∧ M ⊆ T.zig.V ∧ (cut T.zig T.zig.V M).card ≤ 9 ∧ (∃ i, Arc T 1 M i) ∧
        ∃ i, Arc T T.b (T.zig.V \ M) i)
    (fun M => (cut T.zig T.zig.V M).card * (Fintype.card G + 1) + M.card)
    ⟨A, by simpa using ⟨hA, hAV, hc, ⟨i, h1⟩, j, h2⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM hmin
  clear h1 h2 hc hAV hA
  obtain ⟨hA, hAV, hc, ⟨i, h1⟩, j, h2⟩ := hM
  let A' := tr (T.tl 1) M
  have mA' : ∀ g, g ∈ A' ↔ T.t ^ (-1 : ℤ) * g ∈ M := fun g => T.mem_trt
  have tA' : TC T.zig A' := tr_TC (T.aut _) hA
  have vA' : A' ⊆ T.zig.V := fun g hg => T.V_t.1 (hAV ((mA' g).1 hg))
  have cA' : (cut T.zig T.zig.V A').card = (cut T.zig T.zig.V M).card := by
    rw [cut_tr (T.aut _) _ M (T.tr_V _), card_tr]
  have mv : ∀ (d : G) (X : Finset G) (i : ℤ), Arc T d X i → Arc T d (tr (T.tl 1) X) (i + 1) := by
    intro d X i h j h3 h4
    rw [T.mem_trt, ← T.ψi_t, T.ttL, show (-1 : ℤ) + (i + 1) = i by ring]
    exact h j h3 h4
  have h1' := mv _ _ _ h1
  have h2' : Arc T T.b (T.zig.V \ A') (j + 1) := by
    intro s h3 h4
    have := mv _ _ _ h2 s h3 h4
    rw [T.mem_trt, Finset.mem_sdiff, T.V_t] at this
    rwa [Finset.mem_sdiff, mA']
  have b1 := card_bdc (T := T) M
  have b2 := card_bdc (T := T) A'
  have b3 := card_bdc (T := T) (T.zig.V \ M)
  have b4 := card_bdc (T := T) (T.zig.V \ A')
  have c3 := T.zig.cut_compl_V hAV
  have c4 := T.zig.cut_compl_V vA'
  have u1 := Finset.card_union_le (bdc T M) (bdc T A')
  have u2 := Finset.card_union_le (bdc T (T.zig.V \ M)) (bdc T (T.zig.V \ A'))
  obtain ⟨s, -, hs⟩ := window B D1 (bdc T M ∪ bdc T A') (n := 40) (by omega) hk 0
  obtain ⟨r, -, hr⟩ := window B D2 (bdc T (T.zig.V \ M) ∪ bdc T (T.zig.V \ A')) (n := 40)
    (by omega) hk 0
  rw [Finset.mem_union, not_or] at hs hr
  have g1 := color B hm hk D1 hA hAV hc h1 _ hs.1
  have g2 := color B hm hk D1 tA' vA' (by omega) h1' _ hs.2
  have g3 := color B hm hk D2 (Zig.TC.sdiff T.zig T.zig.TC_V hA) Finset.sdiff_subset (by omega) h2 _ hr.1
  have g4 := color B hm hk D2 (Zig.TC.sdiff T.zig T.zig.TC_V tA') Finset.sdiff_subset (by omega) h2' _ hr.2
  have hsub := cut_inter_union (H := T.zig) T.zig.V M A'
  have hbound : ∀ X : Finset G, X.card ≤ Fintype.card G := fun X => Finset.card_le_univ X
  have eq : tr (T.tl 1) M = M := by
    by_cases hu : (cut T.zig T.zig.V (M ∪ A')).card < (cut T.zig T.zig.V M).card
    · exfalso
      have h3 := hmin (M ∪ A') ⟨hA.union tA', Finset.union_subset hAV vA', by omega,
        ⟨_, fun s h3 h4 => Finset.mem_union_left _ (g1 s h3 h4)⟩, _, fun s h3 h4 => by
          have a1 := Finset.mem_sdiff.1 (g3 s h3 h4)
          have a2 := Finset.mem_sdiff.1 (g4 s h3 h4)
          rw [Finset.mem_sdiff, Finset.mem_union, not_or]
          exact ⟨a1.1, a1.2, a2.2⟩⟩
      have h4 : ((cut T.zig T.zig.V (M ∪ A')).card + 1) * (Fintype.card G + 1)
          ≤ (cut T.zig T.zig.V M).card * (Fintype.card G + 1) := Nat.mul_le_mul_right _ hu
      have h5 := hbound (M ∪ A')
      rw [add_mul, one_mul] at h4
      omega
    · have h3 := hmin (M ∩ A') ⟨hA.inter tA', Finset.inter_subset_left.trans hAV, by omega,
        ⟨_, fun s h3 h4 => Finset.mem_inter.2 ⟨g1 s h3 h4, g2 s h3 h4⟩⟩, _, fun s h3 h4 => by
          have a1 := Finset.mem_sdiff.1 (g3 s h3 h4)
          rw [Finset.mem_sdiff, Finset.mem_inter]
          exact ⟨a1.1, fun h => a1.2 h.1⟩⟩
      have h4 : (cut T.zig T.zig.V (M ∩ A')).card * (Fintype.card G + 1)
          ≤ (cut T.zig T.zig.V M).card * (Fintype.card G + 1) := Nat.mul_le_mul_right _ (by omega)
      have h5 : M.card ≤ (M ∩ A').card := by omega
      have h6 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h5
      exact (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h6) (card_tr _ _).le).symm
  have inv : ∀ (n : ℤ) (X : Finset G), tr (T.tl 1) X = X → ∀ g, T.t ^ n * g ∈ X ↔ g ∈ X := by
    intro n X hX
    have h1 : ∀ g, T.t ^ (1 : ℤ) * g ∈ X ↔ g ∈ X := by
      intro g
      nth_rw 1 [← hX]
      rw [T.mem_trt, T.ttL]; simp
    induction n using Int.induction_on with
    | zero => intro g; simp
    | succ n ih => intro g; rw [← T.ttL, ih, h1]
    | pred n ih =>
      intro g
      rw [← h1, T.ttL, show (1 : ℤ) + (-(n : ℤ) - 1) = -n by ring]; exact ih g
  -- the cut is invariant, so it is empty
  have h0 : cut T.zig T.zig.V M = ∅ := by
    by_contra hne
    obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hinv := cut_tr (T.aut 1) T.zig.V M (T.tr_V _)
    rw [eq] at hinv
    have := Finset.card_le_card_of_injOn (s := Finset.range (orderOf T.t)) (t := cut T.zig T.zig.V M)
      (fun n : ℕ => T.t ^ (n : ℤ) * g) (fun n _ => (inv n _ hinv.symm g).2 hg) (by
        intro x hx y hy h
        rw [Finset.coe_range] at hx hy
        have h := mul_right_cancel h
        rw [zpow_natCast, zpow_natCast] at h
        exact pow_injOn_Iio_orderOf hx hy h)
    rw [Finset.card_range] at this
    omega
  have h3 := le_ord B
  have s1 := (arc_last D1 (by omega) hA h1).1
  have s2 := (arc_last D2 (by omega) (Zig.TC.sdiff T.zig T.zig.TC_V hA) h2).1
  have cl : ∀ x, x ∈ M → T.zig.α x ∈ T.zig.V → T.zig.α x ∈ M := by
    intro x hx hv
    by_contra h
    have : x ∈ cut T.zig T.zig.V M := mem_cut.2 ⟨hx, hv, h⟩
    rw [h0] at this; simp at this
  have S : Side T (· ∈ M) := by
    refine ⟨fun x hx => hAV hx, fun x => T.zig.TC_iff hA, fun x hx hy => ⟨fun h => ?_, fun h =>
      cl x h hy⟩, fun n => (inv n _ eq _).2 ((inv i _ eq _).1 s1), fun n h => ?_⟩
    · have := cl _ h (by change x * T.b * T.b ∈ _; rwa [mul_assoc, T.b2, mul_one])
      change x * T.b * T.b ∈ M at this
      rwa [mul_assoc, T.b2, mul_one] at this
    · exact (Finset.mem_sdiff.1 s2).2 ((inv j _ eq _).2 ((inv n _ eq _).1 h))
  have h6 := S.t6
  have : T.t ^ 6 = 1 := by exact_mod_cast h6
  have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one this)
  omega

/-- If the runs of both kinds lie in `A`, little is left off `A`. -/
lemma few_left {A : Finset G} (hA : TC T.zig A) (hAV : A ⊆ T.zig.V)
    (hc : (cut T.zig T.zig.V A).card ≤ 9) {i j : ℤ} (h1 : Arc T 1 A i) (h2 : Arc T T.b A j) :
    (T.zig.V \ A).card ≤ 4140 := by
  have hb := card_bdc (T := T) A
  have h3 := le_ord B
  have hX : TC T.zig (T.zig.V \ A) := Zig.TC.sdiff T.zig T.zig.TC_V hA
  have c1 := sites_count B (X := T.zig.V \ A) Finset.sdiff_subset (bdc T A) 1 (by
    intro d ε D l hl
    refine ⟨0, one_pos, ?_⟩
    rw [Nat.cast_zero, add_zero]
    by_contra h
    have h4 : Arc T d A l := by
      rcases D with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact color B hm hk (Or.inl ⟨rfl, rfl⟩) hA hAV hc h1 l h
      · exact color B hm hk (Or.inr ⟨rfl, rfl⟩) hA hAV hc h2 l h
    exact (Finset.mem_sdiff.1 hl).2 (arc_last D (by omega) hA h4).1)
  rw [T.zig.cut_compl_V hAV] at c1
  have c2 : (cut T.zig Finset.univ (T.zig.V \ A)).card ≤ 45 := by omega
  refine card_of_no_whole B hX c2 (by omega) fun hw => ?_
  refine no_big_cut B hX (by omega) hw (arc_whole B (compl_TC hX) (by
    rw [T.zig.cut_compl]; omega) hm (d := 1) (i := i) fun s h4 h5 => ?_)
  rw [Finset.mem_compl, Finset.mem_sdiff, not_and_not_right]
  exact fun _ => h1 s h4 h5

/-- **Small cuts off the walk have a small side.** -/
theorem V_cut {A : Finset G} (hA : TC T.zig A) (hAV : A ⊆ T.zig.V)
    (hc : (cut T.zig T.zig.V A).card ≤ 9) : A.card ≤ 4140 ∨ (T.zig.V \ A).card ≤ 4140 := by
  have hb := card_bdc (T := T) A
  have D1 : T.Base 1 1 := Or.inl ⟨rfl, rfl⟩
  have D2 : T.Base T.b (-1) := Or.inr ⟨rfl, rfl⟩
  have hX : TC T.zig (T.zig.V \ A) := Zig.TC.sdiff T.zig T.zig.TC_V hA
  have c1 := T.zig.cut_compl_V hAV
  have e : T.zig.V \ (T.zig.V \ A) = A := by
    ext g
    have := @hAV g
    simp only [Finset.mem_sdiff]; tauto
  obtain ⟨i, -, hi⟩ := window B D1 (bdc T A) (n := 40) (by omega) hk 0
  obtain ⟨j, -, hj⟩ := window B D2 (bdc T A) (n := 40) (by omega) hk 0
  rcases dich B D1 hA hi with h1 | h1 <;> rcases dich B D2 hA hj with h2 | h2
  · exact Or.inr (few_left B hm hk hA hAV hc h1 h2)
  · exact (no_pure B hm hk hA hAV hc h1 h2).elim
  · exact (no_pure B hm hk hX Finset.sdiff_subset (by omega) h1 (by rwa [e])).elim
  · have := few_left B hm hk hX Finset.sdiff_subset (by omega) h1 h2
    rw [e] at this; exact Or.inl this

/-- Off the walk the hexagon graph is connected. -/
theorem V_conn {A : Finset G} (hA : TC T.zig A) (hAV : A ⊆ T.zig.V)
    (hc : (cut T.zig T.zig.V A).card = 0) : A = ∅ ∨ A = T.zig.V := by
  have key : ∀ A : Finset G, TC T.zig A → A ⊆ T.zig.V → (cut T.zig T.zig.V A).card = 0 →
      ∀ g ∈ A, ∃ d ε, T.Base d ε ∧ ∀ i, Arc T d A i := by
    intro A hA hAV hc g hg
    have hb := card_bdc (T := T) A
    have hb0 : bdc T A = ∅ := Finset.card_eq_zero.1 (by omega)
    -- a site in `A`
    have hs : ∃ x ∈ A, T.zig.α x ∈ T.zig.C := by
      by_contra hno
      push Not at hno
      have := T.zig.univ (A := (A : Set G)) ⟨g, hg⟩ (fun x hx => by
        by_contra h
        have h1 : x ∈ cut T.zig T.zig.V A := mem_cut.2 ⟨hx, T.zig.mem_V.2 (hno x hx), h⟩
        rw [Finset.card_eq_zero.1 hc] at h1; simp at h1) (fun x hx => hA x hx) T.zig.base
      exact T.zig.base_notMem_V (hAV this)
    obtain ⟨x, hx, hx'⟩ := hs
    obtain ⟨l, h⟩ := T.site_kind (T.zig.mem_V.1 (hAV hx)) hx'
    have h3 := le_ord B
    have fin : ∀ d ε, T.Base d ε → x = T.t ^ l * T.zig.ψ d → ∃ d ε, T.Base d ε ∧ ∀ i, Arc T d A i := by
      intro d ε D hx1
      refine ⟨d, ε, D, fun i => ?_⟩
      have h4 : Arc T d A l := by
        rcases dich B D hA (i := l) (by rw [hb0]; simp) with h4 | h4
        · exact h4
        · exact absurd (hx1 ▸ hx) (Finset.mem_sdiff.1
            (arc_last D (by omega) (Zig.TC.sdiff T.zig T.zig.TC_V hA) h4).1).2
      exact color B hm hk D hA hAV (by omega) h4 i (by rw [hb0]; simp)
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [fin 1 1 (Or.inl ⟨rfl, rfl⟩) h, fin T.b (-1) (Or.inr ⟨rfl, rfl⟩) h]
  by_contra hno
  rw [not_or] at hno
  obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.2 hno.1
  have hX : TC T.zig (T.zig.V \ A) := Zig.TC.sdiff T.zig T.zig.TC_V hA
  have c1 := T.zig.cut_compl_V hAV
  have e : T.zig.V \ (T.zig.V \ A) = A := by
    ext g
    have := @hAV g
    simp only [Finset.mem_sdiff]; tauto
  obtain ⟨g', hg'⟩ : (T.zig.V \ A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hno.2 (Finset.Subset.antisymm hAV (Finset.sdiff_eq_empty_iff_subset.1 h))
  have h3 := le_ord B
  obtain ⟨d, ε, D, h1⟩ := key A hA hAV hc g hg
  obtain ⟨d', ε', D', h2⟩ := key _ hX Finset.sdiff_subset (by omega) g' hg'
  have hcon : ∀ d, Arc T d A 0 → Arc T d (T.zig.V \ A) 0 → False := fun d a1 a2 =>
    (Finset.mem_sdiff.1 (a2 1 le_rfl (by omega))).2 (a1 1 le_rfl (by omega))
  rcases D with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases D' with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hcon _ (h1 0) (h2 0)
  · exact no_pure B hm hk hA hAV (by omega) (h1 0) (h2 0)
  · exact no_pure B hm hk hX Finset.sdiff_subset (by omega) (h2 0) (by rw [e]; exact h1 0)
  · exact hcon _ (h1 0) (h2 0)

end Trio
end Order3
