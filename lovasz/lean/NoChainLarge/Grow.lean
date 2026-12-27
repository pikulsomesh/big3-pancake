import NoChainLarge.CurveOf

/-! Words with wide turns lead to many points (`NO_CHAIN_LARGE.md`). -/

namespace NoChainLarge

open HardCase PathTheorem OddOrders

set_option linter.unusedSectionVars false

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable [Finite G] (H : Pts a b c D)
include H

open Classical in
/-- **Growth inside a set.** From each point of `Gd`, entered at any element, at least `k` wide steps
lead to `Gd`. If there is no closed chain with wide turns and at most `2n + 2` hexagons, then `Gd`
has at least `k ^ n` points. -/
theorem grow {T : ℕ} (hT : 0 < T) {z₀ : G} {Gd : Set (G ⧸ D)} {k : ℕ} (hk0 : 0 < k)
    (h0 : (z₀ : G ⧸ D) ∈ Gd) (hk : ∀ z : G, (z : G ⧸ D) ∈ Gd →
      k ≤ {d : G | MedL b c D T d ∧ ((z * d * a : G) : G ⧸ D) ∈ Gd}.ncard) (n : ℕ)
    (hE : ∀ y L k, Ech a b c D T y L k → 2 * n + 2 < L) :
    ∃ S : Finset (G ⧸ D), k ^ n ≤ S.card ∧ ∀ p ∈ S, p ∈ Gd ∧ ∃ w : ℕ → G, (∀ i, w i ∈ D) ∧
      p = ((z₀ * a * ev a w n * a : G) : G ⧸ D) := by
  have := Fintype.ofFinite G
  obtain ⟨m₀, hm₀, -⟩ : {d : G | MedL b c D T d ∧ ((z₀ * d * a : G) : G ⧸ D) ∈ Gd}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by have := hk z₀ h0; omega)
  have key : ∀ n, ∃ W : Finset (ℕ → G), k ^ n ≤ W.card ∧ ∀ w ∈ W, (∀ i, MedL b c D T (w i)) ∧
      (∀ i, n ≤ i → w i = m₀) ∧ ((z₀ * a * ev a w n * a : G) : G ⧸ D) ∈ Gd := by
    intro n
    induction n with
    | zero =>
      refine ⟨{fun _ => m₀}, by simp, fun w hw => ?_⟩
      obtain rfl := Finset.mem_singleton.1 hw
      exact ⟨fun _ => hm₀, fun _ _ => rfl, by rw [OddOrders.ev, mul_one, H.aa]; exact h0⟩
    | succ n ih =>
      obtain ⟨W, hW, hW'⟩ := ih
      let ch : (ℕ → G) → Finset G := fun w =>
        Finset.univ.filter fun d => MedL b c D T d ∧ ((z₀ * a * ev a w n * a * d * a : G) : G ⧸ D) ∈ Gd
      have hch : ∀ w ∈ W, k ≤ (ch w).card := fun w hw => by
        refine (hk _ (hW' w hw).2.2).trans (le_of_eq ?_)
        rw [← Set.ncard_coe_finset]; congr 1; ext d; simp [ch]
      refine ⟨(W.sigma ch).image fun p => Function.update p.1 n p.2, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn, Finset.card_sigma, pow_succ]
        · calc _ ≤ W.card * k := Nat.mul_le_mul_right _ hW
            _ ≤ _ := by rw [← smul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ hch
        · rintro ⟨w, d⟩ hp ⟨w', d'⟩ hp' h
          have hw := (Finset.mem_sigma.1 (Finset.mem_coe.1 hp)).1
          have hw' := (Finset.mem_sigma.1 (Finset.mem_coe.1 hp')).1
          simp only at h hw hw'
          have h1 : d = d' := by simpa using congrFun h n
          have h2 : w = w' := by
            funext i
            by_cases hi : i = n
            · subst hi; rw [(hW' w hw).2.1 _ le_rfl, (hW' w' hw').2.1 _ le_rfl]
            · have := congrFun h i
              rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
          subst h1 h2; rfl
      · intro w hw
        obtain ⟨⟨w', d⟩, hp, rfl⟩ := Finset.mem_image.1 hw
        obtain ⟨hw', hd⟩ := Finset.mem_sigma.1 hp
        obtain ⟨-, hd1, hd2⟩ := Finset.mem_filter.1 hd
        obtain ⟨g1, g2, g3⟩ := hW' _ hw'
        refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
        · by_cases hi : i = n
          · subst hi; simpa using hd1
          · simp only [Function.update_of_ne hi]; exact g1 i
        · simp only [Function.update_of_ne (show i ≠ n by omega)]; exact g2 i (by omega)
        · have e : ev a (Function.update w' n d) n = ev a w' n :=
            ev_congr fun i hi => Function.update_of_ne (by omega) _ _
          simp only [OddOrders.ev, e, Function.update_self]
          simpa only [mul_assoc] using hd2
  obtain ⟨W, hW, hW'⟩ := key n
  refine ⟨W.image fun w => ((z₀ * a * ev a w n * a : G) : G ⧸ D), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hW
    · intro w hw w' hw' h
      by_contra hne
      obtain ⟨g1, g2, -⟩ := hW' w hw
      obtain ⟨g1', g2', -⟩ := hW' w' hw'
      have h1 : ((ev a w n * a : G) : G ⧸ D) = (ev a w' n * a : G) := by
        have h2 := QuotientGroup.eq.1 h
        refine QuotientGroup.eq.2 ?_
        convert h2 using 1
        group
      obtain ⟨y, L, j, hL, hy⟩ := ech_of_words H hT g1 g1' n (by
        by_contra hcon
        push Not at hcon
        refine hne (funext fun i => ?_)
        by_cases hi : i < n
        · exact hcon i hi
        · rw [g2 i (by omega), g2' i (by omega)]) h1
      have := hE y L j hy
      omega
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨g1, -, g3⟩ := hW' w hw
    exact ⟨g3, w, fun i => (g1 i).1, rfl⟩

/-- Many letters make a wide step. -/
lemma card_med (T : ℕ) : Nat.card D ≤ {d : G | MedL b c D T d}.ncard + 4 * T := by
  have h1 : (D : Set G) \ {x ∈ (D : Set G) | Near b c T x} = {x | MedL b c D T x} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, MedL, SetLike.mem_coe]; tauto
  have h2 := Set.le_ncard_sdiff {x ∈ (D : Set G) | Near b c T x} (D : Set G)
  rw [h1] at h2
  have h4 : Nat.card D = (D : Set G).ncard := rfl
  have := card_near H T
  omega

/-! ### The shortest cycle exists -/

variable (hG : NoShort a b D)
include hG

/-- A closed chain with wide turns gives a cycle with a large sum of turns. -/
lemma ech_big {τ M : ℕ} (hM : 34 * M ≤ τ) (hM0 : 0 < M)
    (hN : ∀ l : List (Nd a b D), NC l → l.length ≤ 2 * M → cs c l ≤ M * l.length)
    {y : ℕ → G} {L k : ℕ} (h : Ech a b c D τ y L k) :
    ∃ l : List (Nd a b D), NC l ∧ Big c τ M l ∧ l.length ≤ 2 * L := by
  classical
  have hex : ∃ L, ∃ y k, Ech a b c D τ y L k := ⟨L, y, k, h⟩
  obtain ⟨y', k', hE⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ L := Nat.find_min' hex ⟨y, k, h⟩
  have hC := hE.isCyc H (by omega) fun y'' L'' k'' h => Nat.find_min' hex ⟨y'', k'', h⟩
  generalize Nat.find hex = L' at *
  have h5 := hC.five H hG
  have hlen : (lst y' L').length = L' := by simp [lst]
  rw [hlen] at h5
  have hnc := Cyc.nc H hC (by omega)
  have hl : (nds a b D (lst y' L')).length = 2 * L' := by rw [length_nds, hlen]
  have hs : (L' - 2) * τ ≤ cs c (nds a b D (lst y' L')) := by
    rw [cs_lst _ hE.pos]
    have h1 : ∀ i ∈ Finset.range (L' - 1),
        τ ≤ tt a b c D (y' i) (y' (i + 1)) + if i + 1 = k' then τ else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      split_ifs with hk
      · omega
      · rw [add_zero]
        by_contra hc
        have hm := hE.med i (by omega) hk
        exact hm.2 (Nar.mono (by omega) _ _ ((tu_le H hm.1 (τ - 1)).1 (show
          tt a b c D (y' i) (y' (i + 1)) ≤ τ - 1 by omega)))
    have h2 := Finset.card_nsmul_le_sum _ _ _ h1
    rw [Finset.card_range, smul_eq_mul, Finset.sum_add_distrib] at h2
    have h3 : ∑ i ∈ Finset.range (L' - 1), (if i + 1 = k' then τ else 0) ≤ τ := by
      rcases k' with _ | k'
      · simp
      · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq']; split_ifs <;> omega
    obtain ⟨d, hd⟩ : ∃ d, L' = d + 2 := ⟨L' - 2, by omega⟩
    rw [hd, show d + 2 - 1 = d + 1 by omega] at h2 h3
    rw [Nat.add_mul] at h2
    rw [hd, Nat.add_sub_cancel, show d + 2 - 1 = d + 1 by omega]
    omega
  refine ⟨_, hnc, ⟨?_, ?_⟩, by rw [hl]; omega⟩
  · by_contra hcon
    have := hN _ hnc (by omega)
    rw [hl] at this
    obtain ⟨d, hd⟩ : ∃ d, L' = d + 5 := ⟨L' - 5, by omega⟩
    rw [hd] at this hs
    rw [show d + 5 - 2 = d + 3 by omega] at hs
    nlinarith
  · rw [hl]
    obtain ⟨d, hd⟩ : ∃ d, L' = d + 5 := ⟨L' - 5, by omega⟩
    rw [hd] at hs ⊢
    rw [show d + 5 - 2 = d + 3 by omega] at hs
    nlinarith

/-- **The shortest cycle with a large sum of turns.** All closed chains with wide turns are at least
as long. -/
theorem exists_shortest {τ M : ℕ} (hM : 34 * M ≤ τ) (hM0 : 20 ≤ M) (hD : 4 * τ + 2 ≤ Nat.card D)
    (hN : ∀ l, Cyc a b D l → l.length ≤ M → ¬ Wide a b c D 2 l) :
    ∃ C : List (Nd a b D), Shortest c τ M C ∧ ∀ y L k, Ech a b c D τ y L k → C.length ≤ 2 * L := by
  classical
  have hN' : ∀ l : List (Nd a b D), NC l → l.length ≤ 2 * M → cs c l ≤ M * l.length := by
    intro l h h'
    obtain ⟨l', h1, h2⟩ := h.cyc H
    have hl := h2.perm.length_eq
    rw [length_nds] at hl
    have h3 : Cycle.Chain (Nar a b c (2 * (l'.length - 4))) (l' : Cycle G) := by
      by_contra hc; exact hN l' h1 (by omega) ⟨h1, hc⟩
    rw [cs_rot h2, hl]
    refine (cs_le H h1 h3).trans ?_
    calc _ ≤ l'.length * (2 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hex0 : ∃ y L k, Ech a b c D τ y L k := by
    by_contra hcon
    push Not at hcon
    obtain ⟨S, hS, -⟩ := grow H (T := τ) (by omega) (z₀ := (1 : G)) (Gd := Set.univ) (k := 2)
      (by omega) (Set.mem_univ _) (fun z _ => by
        have := card_med H τ
        simp only [Set.mem_univ, and_true]; omega) (Nat.card (G ⧸ D))
      (fun y L k h => absurd h (hcon y L k))
    have h1 : S.card ≤ Nat.card (G ⧸ D) := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_card _
    have := Nat.lt_two_pow_self (n := Nat.card (G ⧸ D))
    omega
  obtain ⟨y, L, k, hE⟩ := hex0
  obtain ⟨l, h1, h2, -⟩ := ech_big H hG hM (by omega) hN' hE
  have hex : ∃ n, ∃ l : List (Nd a b D), NC l ∧ Big c τ M l ∧ l.length = n := ⟨_, l, h1, h2, rfl⟩
  obtain ⟨C, hC1, hC2, hC3⟩ := Nat.find_spec hex
  have hmin : ∀ l : List (Nd a b D), NC l → Big c τ M l → C.length ≤ l.length := fun l h h' => by
    rw [hC3]; exact Nat.find_min' hex ⟨l, h, h', rfl⟩
  refine ⟨C, ⟨hC1, hC2, hmin, hN', by omega, hM, by have := hC2.1; omega⟩, fun y L k h => ?_⟩
  obtain ⟨l, h1, h2, h3⟩ := ech_big H hG hM (by omega) hN' h
  exact (hmin l h1 h2).trans h3

end

end NoChainLarge
