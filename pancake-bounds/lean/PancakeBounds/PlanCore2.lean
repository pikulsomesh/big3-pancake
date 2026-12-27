import PancakeBounds.PlanCore1

/-! # The later rows of a cycle, the rows of three cuts, and lists of rows (towards `core_rows`) -/

namespace Pancake.FT
open Pancake.Rows
namespace TargetData
variable {t K : ℕ} {d : TargetData t K} {ch : Fin t → Bool} {T : Set (Fin t)} {R : Set (Ct t)} {N : Set (Fin t)}

/-- the contact of `o` does not close a ring through the cut `a`, since it passes another break -/
theorem ring_sep {o : Fin t} {c₀ : Ct t} (hN : ∀ k ∈ N, k ≠ o → ∀ b, (k, b) ∈ R) (ho : d.tg o = some (.w c₀))
    {R' : Set (Ct t)} (hR : R ⊆ R') {a : Ct t} (ha : a ∈ d.cutsIn) (haR : a ∉ R)
    (haR' : a ∈ R') (hC : d.SepBy R (3 * o) (pos (sw c₀).1)) :
    ¬ SamePiece (d.St ch R' N) (sw a).1 (sx a).1 := by
  obtain ⟨P, hP, hP'⟩ := hC
  have hPa : ps a ≠ P := hP.2 a (Or.inl ha) haR
  have hP1 := hP.mono hR
  have hQ1 : d.Brk R' (ps a) := brk_of_mem haR'
  have hpos : (pos (sw a).1 = ps a ∧ pos (sx a).1 + 1 = ps a) ∨ (pos (sw a).1 + 1 = ps a ∧ pos (sx a).1 = ps a) := by
    have := d.pos_of (Or.inl ha)
    obtain ⟨i, _ | _⟩ := a
    · exact Or.inr ⟨pos_sw_f this, pos_sx _⟩
    · exact Or.inl ⟨pos_sw_t _, by rw [pos_sx, ps_t]⟩
  have gen : ∀ f : ℕ → Prop, (∀ x, x + 1 ≠ P → x + 1 ≠ ps a → (f x ↔ f (x + 1))) →
      (f (3 * o) ↔ f (pos (sw c₀).1)) → SamePiece (d.St ch R' N) (sw a).1 (sx a).1 →
      (f (pos (sw a).1) ↔ f (pos (sx a).1)) := by
    intro f h1 h2 h
    refine iff_of_eq (d.sep ch (N \ {o}) f (fun c hc hcR hc' => ?_) (fun i => ?_) (fun k hk b => hR (hN k hk.1 hk.2 b))
      (fun k hk hk' τ hτ => ?_) (fun h => absurd h (sw_ne a)) (fun _ h => haR (hN _ h.1 h.2 a.2)) h)
    · have e1 := hP1.2 c hc' hcR
      have e2 := hQ1.2 c hc' hcR
      have e3 : ps c - 1 + 1 = ps c := by simp only [ps]; omega
      have := h1 (ps c - 1) (by omega) (by omega)
      rw [e3] at this
      exact propext this
    · exact propext (h1 _ (by have := hP1.1; omega) (by have := hQ1.1; omega))
    · obtain rfl : k = o := by by_contra h; exact hk' ⟨hk, h⟩
      rw [ho] at hτ
      exact ⟨c₀, (Option.some.inj hτ).symm, propext h2⟩
  intro h
  by_cases hs : (ps a ≤ 3 * o ↔ ps a ≤ pos (sw c₀).1)
  · have := gen (fun x => ps a ≤ x) (fun x _ _ => by omega) hs h
    omega
  · have := gen (fun x => (ps a ≤ x ↔ P ≤ x)) (fun x _ _ => by omega) (by omega) h
    omega

/-- a later row of a cycle: the pancake `x_w` is alone -/
theorem gd_tail {o w : Fin t} {c₀ : Ct t} {τ : Tg t} (hN : ∀ k ∈ N, k ≠ o → ∀ b, (k, b) ∈ R)
    (ho : d.tg o = some (.w c₀)) (hwN : w ∉ N) (how : o ≠ w) (ha' : inc ch τ ∈ d.cutsIn)
    (hb : (w, !ch w) ∈ R) (ha'R : inc ch τ ∉ R) (hne : (inc ch τ).1 ≠ w)
    (hC : d.SepBy R (3 * o) (pos (sw c₀).1) ∨
      (ch w = true ∧ (o : ℕ) < w ∧ (c₀.1 : ℕ) ≤ w ∧ c₀.2 = false ∧ ((inc ch τ).1 : ℕ) < w)) :
    Gd d ch T (R ∪ {(w, ch w), inc ch τ}) N (rowA ch w τ) := by
  have hsub : R ⊆ R ∪ {(w, ch w), inc ch τ} := Set.subset_union_left
  have hboth : ∀ b, (w, b) ∈ R ∪ {(w, ch w), inc ch τ} := by
    intro b
    by_cases h : b = ch w
    · rw [h]; simp
    · obtain rfl : b = !ch w := by cases b <;> cases h' : ch w <;> simp_all
      exact Or.inl hb
  have hat := at_inc ch τ
  have e1 : tslot ch τ = sw (inc ch τ) ∨ tslot ch τ = sx (inc ch τ) := hat.ends (Or.inl rfl)
  have key : ∀ {u : End (Lt t)}, (u = sw (inc ch τ) ∨ u = sx (inc ch τ)) → u.1.2 = 0 → u.1.1 ∉ N \ {o} := by
    rintro u (rfl | rfl) h
    · exact absurd h (sw_ne _)
    · exact fun h => ha'R (hN _ h.1 h.2 (inc ch τ).2)
  have hswp : ∀ c : Ct t, pos (sw c).1 % 3 ≠ 0 := by
    rintro ⟨i, _ | _⟩
    · simp [pos, sw]
    · simp [pos, sw]
  -- `x_w` is alone
  have alone : ∀ {R'}, R ∪ {(w, ch w), inc ch τ} ⊆ R' → ∀ p : Lt t, p ≠ (w, 0) → (p.2 = 0 → p.1 ∉ N \ {o}) →
      ¬ SamePiece (d.St ch R' N) (w, 0) p := by
    intro R' hR' p hp hpN h
    have := d.sep ch (R := R') (N \ {o}) (fun x => x = 3 * (w : ℕ)) (fun c hc hcR hc' => ?_) (fun i => ?_)
      (fun k hk b => hR' (hsub (hN k hk.1 hk.2 b))) (fun k hk hk' τ hτ => ?_) (fun _ h => hwN h.1) hpN h
    · have h1 : pos ((w, 0) : Lt t) = 3 * (w : ℕ) := by simp [pos]
      have h2 := this.mp h1
      apply hp
      obtain ⟨i, k⟩ := p
      simp only [pos] at h2
      have := k.2
      have h3 : i = w := Fin.ext (by omega)
      have h4 : k = 0 := Fin.ext (by simp; omega)
      rw [h3, h4]
    · have h1 : ps c ≠ ps (w, false) := (brk_of_mem (d := d) (hR' (hboth false))).2 c hc' hcR
      have h2 : ps c ≠ ps (w, true) := (brk_of_mem (d := d) (hR' (hboth true))).2 c hc' hcR
      rw [ps_f] at h1; rw [ps_t] at h2
      apply propext; omega
    · apply propext; omega
    · obtain rfl : k = o := by by_contra h; exact hk' ⟨hk, h⟩
      rw [ho] at hτ
      refine ⟨c₀, (Option.some.inj hτ).symm, propext ?_⟩
      have h1 := hswp c₀
      have h2 : (k : ℕ) ≠ w := fun h => how (Fin.ext h)
      omega
  have hswne : (sw (w, ch w) : End (Lt t)).1 ≠ (w, 0) := fun h => sw_ne (w, ch w) (by rw [h])
  have hne' : ∀ {u : End (Lt t)}, (u = sw (inc ch τ) ∨ u = sx (inc ch τ)) → u.1 ≠ (w, 0) := by
    rintro u (rfl | rfl) h
    · exact sw_ne (inc ch τ) (by rw [h])
    · exact hne (congrArg Prod.fst h)
  have hsw : (sw (w, ch w) : End (Lt t)).1.2 = 0 → (sw (w, ch w) : End (Lt t)).1.1 ∉ N \ {o} :=
    fun h => absurd h (sw_ne _)
  -- either no ring is closed, or the two cuts are not linked at all
  have hcase : ¬ SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) (sw (inc ch τ)).1 (sx (inc ch τ)).1 ∨
      ∀ z, (z = sw (inc ch τ) ∨ z = sx (inc ch τ)) →
        ¬ SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) (sw (w, ch w)).1 z.1 := by
      rcases hC with h | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl (ring_sep hN ho hsub ha' ha'R (by simp) h)
      · refine Or.inr fun z hz h => ?_
        have hP : d.Brk (R ∪ {(w, ch w), inc ch τ}) (ps (w, true)) := brk_of_mem (hboth true)
        have := d.sep ch (N \ {o}) (fun x => 3 * (w : ℕ) + 1 ≤ x) (fun c hc hcR hc' => ?_) (fun i => ?_)
          (fun k hk b => hsub (hN k hk.1 hk.2 b)) (fun k hk hk' τ hτ => ?_) (fun h => absurd h (sw_ne _)) (key hz) h
        · rw [h1, pos_sw_t] at this
          have h6 := this.mp le_rfl
          rcases ends_pos (d.pos_of (Or.inl ha')) hz with ⟨h7, -⟩ | ⟨h7, -⟩ <;>
          · simp only [ps] at h7
            split at h7 <;> omega
        · have := hP.2 c hc' hcR
          rw [ps_t] at this
          apply propext; omega
        · apply propext; omega
        · obtain rfl : k = o := by by_contra h; exact hk' ⟨hk, h⟩
          rw [ho] at hτ
          refine ⟨c₀, (Option.some.inj hτ).symm, propext ?_⟩
          obtain ⟨i, b⟩ := c₀
          dsimp only at h3 h4 ⊢
          subst h4
          have : pos (sw (i, false)).1 ≤ 3 * (i : ℕ) + 2 := by simp [pos, sw]
          have h0 := d.pos_of (Or.inl (d.tg_w _ _ ho))
          have := pos_sw_f (i := i) h0
          omega
  have con : ∀ a b, s(a, b) ∈ contacts (rowA ch w τ) →
      ¬ SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) a.1 b.1 ∨ ∃ v ∈ T, ∀ b',
        ¬ SamePiece (d.St ch (insert (v, b') (R ∪ {(w, ch w), inc ch τ})) N) a.1 b.1 := by
    intro a b hab
    have hab' : s(a, b) = s(sx (w, ch w), tslot ch τ) := by simpa [rowA, contacts] using hab
    have H := alone subset_rfl _ (hne' e1) (key e1)
    left
    rcases Sym2.eq_iff.1 hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H
    · exact fun h => H (.symm _ _ h)
  have two : ∀ g : End (Lt t), (∀ z, (z = sw (inc ch τ) ∨ z = sx (inc ch τ)) →
      SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) (sw (w, ch w)).1 z.1 → z = g) →
      OneLink (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) (rowA ch w τ) (sw (w, ch w)) g := by
    intro g hg
    refine oneLink_two (Or.inl rfl) hat fun u z hu hz hp => ?_
    rcases hu with rfl | rfl
    · rw [hg z hz hp]
    · exact absurd hp (alone subset_rfl _ (hne' hz) (key hz))
  have ring1 : ¬ SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) (sw (w, ch w)).1 (sx (w, ch w)).1 :=
    fun h => alone subset_rfl _ hswne hsw (.symm _ _ h)
  rcases hcase with h | h
  · obtain ⟨g, hg⟩ : ∃ g : End (Lt t), ∀ z, (z = sw (inc ch τ) ∨ z = sx (inc ch τ)) →
        SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) (sw (w, ch w)).1 z.1 → z = g := by
      by_cases h' : SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) (sw (w, ch w)).1 (sw (inc ch τ)).1
      · refine ⟨sw (inc ch τ), ?_⟩
        rintro z (rfl | rfl) hz
        · rfl
        · exact absurd ((Relation.EqvGen.symm _ _ h').trans _ _ _ hz) h
      · refine ⟨sx (inc ch τ), ?_⟩
        rintro z (rfl | rfl) hz
        · exact absurd hz h'
        · rfl
    refine ⟨⟨_, _, two g hg⟩, con, _, _, tight_of (two g hg) ?_⟩
    intro v hv
    simp only [rowA, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ring1
    · exact at_ring hat h
  · -- the ends at the second cut are the only ones that can be linked
    have h2 := two (sw (inc ch τ)) fun z hz hp => absurd hp (h z hz)
    refine ⟨⟨_, _, h2⟩, con, tslot ch τ, other ch τ, fun u z hu hz hne hp => ?_⟩
    obtain ⟨v, hv, h3⟩ := cutEnd_visit hu
    obtain ⟨v', hv', h4⟩ := cutEnd_visit hz
    simp only [rowA, List.mem_cons, List.not_mem_nil, or_false] at hv hv'
    have cross : ∀ u z, (u = sw (w, ch w) ∨ u = sx (w, ch w)) → (z = tslot ch τ ∨ z = other ch τ) →
        ¬ SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) u.1 z.1 := by
      rintro u z (rfl | rfl) hz
      · exact h z (hat.ends hz)
      · exact alone subset_rfl _ (hne' (hat.ends hz)) (key (hat.ends hz))
    rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
    · rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl
      · exact absurd rfl hne
      · exact absurd hp ring1
      · exact absurd (.symm _ _ hp) ring1
      · exact absurd rfl hne
    · exact absurd hp (cross u z h3 h4)
    · exact absurd (.symm _ _ hp) (cross z u h4 h3)
    · rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne

/-- a row of three cuts, checked by labels on the line -/
theorem gd_three (N₁ : Set (Fin t)) (f : ℕ → ℕ)
    (h1 : ∀ c : Ct t, 0 < (c.1 : ℕ) → c ∉ R → c ∈ d.cutsIn ∨ c ∈ d.glue → f (ps c - 1) = f (ps c))
    (h2 : ∀ i : ℕ, f (3 * i + 1) = f (3 * i + 2)) (h3 : ∀ k ∈ N₁, ∀ b, (k, b) ∈ R)
    (h4 : ∀ k ∈ N, k ∉ N₁ → ∀ τ, d.tg k = some τ → ∃ c, τ = .w c ∧ f (3 * k) = f (pos (sw c).1))
    {a b c : Ct t} (ha : a.1 ∉ N₁) (hb : b.1 ∉ N₁) (hc : c.1 ∉ N₁) (s₀ t₀ : End (Lt t))
    (l1 : ∀ u z, (u = sw a ∨ u = sx a) → (z = sw b ∨ z = sx b) → f (pos u.1) = f (pos z.1) → s(u, z) = s(s₀, t₀))
    (l2 : ∀ u z, (u = sw a ∨ u = sx a) → (z = sw c ∨ z = sx c) → f (pos u.1) = f (pos z.1) → s(u, z) = s(s₀, t₀))
    (l3 : ∀ u z, (u = sw b ∨ u = sx b) → (z = sw c ∨ z = sx c) → f (pos u.1) = f (pos z.1) → s(u, z) = s(s₀, t₀))
    (g1 : f (pos (sw a).1) ≠ f (pos (sx a).1)) (g2 : f (pos (sw b).1) ≠ f (pos (sx b).1))
    (g3 : f (pos (sw c).1) ≠ f (pos (sx c).1))
    (c1 : f (pos (sx a).1) ≠ f (pos (sw b).1)) (c2 : f (pos (sx b).1) ≠ f (pos (sw c).1)) :
    Gd d ch T R N [(sw a, sx a), (sw b, sx b), (sw c, sx c)] := by
  have key : ∀ {c : Ct t} {u : End (Lt t)}, c.1 ∉ N₁ → (u = sw c ∨ u = sx c) → u.1.2 = 0 → u.1.1 ∉ N₁ := by
    rintro c u hc (rfl | rfl) h
    · exact absurd h (sw_ne c)
    · exact hc
  have S : ∀ {u w : Lt t}, (u.2 = 0 → u.1 ∉ N₁) → (w.2 = 0 → w.1 ∉ N₁) → SamePiece (d.St ch R N) u w →
      f (pos u) = f (pos w) :=
    fun hu hw h => d.sep ch N₁ f (h1) h2 h3 h4 hu hw h
  suffices one : OneLink (d.St ch R N) [(sw a, sx a), (sw b, sx b), (sw c, sx c)] s₀ t₀ by
    refine ⟨⟨s₀, t₀, one⟩, ?_, s₀, t₀, tight_of one ?_⟩
    · intro x y hxy
      left
      simp only [contacts, List.mem_cons, List.not_mem_nil, or_false] at hxy
      rcases hxy with h | h <;> rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun h => c1 (S (key ha (Or.inr rfl)) (key hb (Or.inl rfl)) h)
      · exact fun h => c1 (S (key hb (Or.inl rfl)) (key ha (Or.inr rfl)) h).symm
      · exact fun h => c2 (S (key hb (Or.inr rfl)) (key hc (Or.inl rfl)) h)
      · exact fun h => c2 (S (key hc (Or.inl rfl)) (key hb (Or.inr rfl)) h).symm
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact fun h => g1 (S (key ha (Or.inl rfl)) (key ha (Or.inr rfl)) h)
      · exact fun h => g2 (S (key hb (Or.inl rfl)) (key hb (Or.inr rfl)) h)
      · exact fun h => g3 (S (key hc (Or.inl rfl)) (key hc (Or.inr rfl)) h)
  intro x hx y hy hne u w hu hw hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
    | exact absurd rfl hne
    | exact l1 u w hu hw (S (key ha hu) (key hb hw) hp)
    | exact l2 u w hu hw (S (key ha hu) (key hc hw) hp)
    | exact l3 u w hu hw (S (key hb hu) (key hc hw) hp)
    | (rw [Sym2.eq_swap]; exact l1 w u hw hu (S (key hb hu) (key ha hw) hp).symm)
    | (rw [Sym2.eq_swap]; exact l2 w u hw hu (S (key hc hu) (key ha hw) hp).symm)
    | (rw [Sym2.eq_swap]; exact l3 w u hw hu (S (key hc hu) (key hb hw) hp).symm)

set_option maxHeartbeats 800000 in
/-- the pieces at the row of three cuts in a cycle -/
theorem labels_turn {v u p q : ℕ} (h1 : v < u) (h2 : u < p) (h3 : u < q) (h4 : p ≠ q) :
    ∃ f : ℕ → ℕ, f (3 * p + 1) = 5 ∧ f (3 * p) = 3 ∧ f (3 * u) = 2 ∧ f (3 * q - 1) = (if p < q then 5 else 7) ∧
      f (3 * q) = (if p < q then 6 else 1) ∧ f (3 * u + 1) = (if p < q then 1 else 7) ∧
      (∀ x, 0 < x → x ≠ 3 * v ∧ x ≠ 3 * p ∧ x ≠ 3 * u ∧ x ≠ 3 * p + 1 ∧ x ≠ 3 * u + 1 ∧ x ≠ 3 * q →
        f (x - 1) = f x) ∧ (∀ i, f (3 * i + 1) = f (3 * i + 2)) ∧ f (3 * v) = f (3 * p - 1) := by
  rcases lt_or_gt_of_ne h4 with h | h
  · refine ⟨fun x => if x < 3 * v then 0 else if x < 3 * u then 1 else if x = 3 * u then 2 else
      if x < 3 * p then 1 else if x = 3 * p then 3 else if x < 3 * q then 5 else 6,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> intros <;> (repeat' first | omega | split)
  · refine ⟨fun x => if x < 3 * v then 0 else if x < 3 * u then 1 else if x = 3 * u then 2 else
      if x < 3 * q then 7 else if x < 3 * p then 1 else if x = 3 * p then 3 else 5,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> intros <;> (repeat' first | omega | split)

/-- the pieces at the row of three cuts of a facing pair -/
theorem labels_pair {i j P : ℕ} (h1 : 3 * i + 1 < P) (h2 : P < 3 * j) (h3 : P % 3 ≠ 2) :
    ∃ f : ℕ → ℕ, f (3 * i) = 1 ∧ f (3 * i + 1) = 2 ∧ f (3 * j - 1) = 3 ∧ f (3 * j) = 4 ∧ f (3 * j + 1) = 5 ∧
      (∀ x, 0 < x → x ≠ 3 * i ∧ x ≠ P ∧ x ≠ 3 * i + 1 ∧ x ≠ 3 * j + 1 ∧ x ≠ 3 * j → f (x - 1) = f x) ∧
      (∀ i, f (3 * i + 1) = f (3 * i + 2)) := by
  refine ⟨fun x => if x < 3 * i then 0 else if x = 3 * i then 1 else if x < P then 2 else
      if x < 3 * j then 3 else if x = 3 * j then 4 else 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only <;> intros <;> (repeat' first | omega | split)

/-- the row of three cuts in a cycle of blocked arrows `v → p → u → q` -/
theorem gd_turn {v p u q : Fin t} (hN : ∀ k ∈ N, k ≠ v → ∀ b, (k, b) ∈ R) (hv : d.tg v = some (.w (p, false)))
    (hvu : (v : ℕ) < u) (hup : (u : ℕ) < p) (huq : (u : ℕ) < q) (hpq : p ≠ q) (hu : u ∉ N) (hp : p ∉ N) (hq : q ∉ N)
    (r1 : (v, false) ∈ R) (r2 : (p, false) ∈ R) (r3 : (u, false) ∈ R) :
    Gd d ch T (R ∪ {(p, true), (u, true), (q, false)}) N
      [(sw (p, true), sx (p, true)), (sw (u, true), sx (u, true)), (sw (q, false), sx (q, false))] := by
  have hpq' : (p : ℕ) ≠ q := fun h => hpq (Fin.ext h)
  have B : ∀ c : Ct t, c ∉ R ∪ {(p, true), (u, true), (q, false)} → ps c ≠ 3 * v ∧ ps c ≠ 3 * p ∧ ps c ≠ 3 * u ∧
      ps c ≠ 3 * p + 1 ∧ ps c ≠ 3 * u + 1 ∧ ps c ≠ 3 * q := by
    intro c hc
    have : ∀ c' ∈ R ∪ {(p, true), (u, true), (q, false)}, ps c ≠ ps c' := fun c' h h' => hc (by rwa [ps_inj h'])
    have e1 := this _ (Or.inl r1)
    have e2 := this _ (Or.inl r2)
    have e3 := this _ (Or.inl r3)
    have e4 := this (p, true) (by simp)
    have e5 := this (u, true) (by simp)
    have e6 := this (q, false) (by simp)
    simp only [ps_f, ps_t] at e1 e2 e3 e4 e5 e6
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  have q1 := pos_sw_t p
  have q2 := pos_sw_t u
  have q3 := pos_sw_f (i := q) (by omega)
  have q4 : pos (sx (p, true)).1 = 3 * (p : ℕ) := pos_sx (p, true)
  have q5 : pos (sx (u, true)).1 = 3 * (u : ℕ) := pos_sx (u, true)
  have q6 : pos (sx (q, false)).1 = 3 * (q : ℕ) := pos_sx (q, false)
  have q7 := pos_sw_f (i := p) (by omega)
  -- the labels of the pieces
  obtain ⟨f, f1, f2, f4, f5, f6, f3, h1, h2, h3⟩ := labels_turn hvu hup huq hpq'
  rw [show 3 * (q : ℕ) - 1 = pos (sw (q, false)).1 by omega] at f5
  rw [show 3 * (p : ℕ) - 1 = pos (sw (p, false)).1 by omega] at h3
  rw [← q1] at f1; rw [← q4] at f2; rw [← q2] at f3; rw [← q5] at f4; rw [← q6] at f6
  refine gd_three (N \ {v}) f (fun c hc hcR _ => h1 _ (by simp only [ps]; omega) (B c hcR)) h2
      (fun k hk b => Or.inl (hN k hk.1 hk.2 b)) (fun k hk hk' τ hτ => ?_) (fun h => hp h.1) (fun h => hu h.1)
      (fun h => hq h.1) (if (p : ℕ) < q then sw (p, true) else sw (u, true)) (sw (q, false)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain rfl : k = v := by by_contra h; exact hk' ⟨hk, h⟩
    rw [hv] at hτ
    exact ⟨_, (Option.some.inj hτ).symm, h3⟩
  all_goals split_ifs at f3 f5 f6 ⊢
  all_goals first
    | (rintro x z (rfl | rfl) (rfl | rfl) hh <;> first | rfl | (exfalso; omega))
    | omega

/-- the row of three cuts of a facing pair, if there is a break between the two -/
theorem gd_pair {i j : Fin t} (hN : ∀ k ∈ N, ∀ b, (k, b) ∈ R) (hi : i ∉ N) (hj : j ∉ N) {P : ℕ}
    (hP : d.Brk R P) (h1 : 3 * (i : ℕ) + 1 < P) (h2 : P < 3 * j) (r1 : (i, false) ∈ R) :
    Gd d ch T (R ∪ {(j, true), (i, true), (j, false)}) N
      [(sw (j, true), sx (j, true)), (sw (i, true), sx (i, true)), (sw (j, false), sx (j, false))] := by
  have hP3 := hP.1
  have B : ∀ c : Ct t, c ∈ d.cutsIn ∨ c ∈ d.glue → c ∉ R ∪ {(j, true), (i, true), (j, false)} → ps c ≠ 3 * i ∧
      ps c ≠ P ∧ ps c ≠ 3 * i + 1 ∧ ps c ≠ 3 * j + 1 ∧ ps c ≠ 3 * j := by
    intro c hc' hc
    have : ∀ c' ∈ R ∪ {(j, true), (i, true), (j, false)}, ps c ≠ ps c' := fun c' h h' => hc (by rwa [ps_inj h'])
    have e1 := this _ (Or.inl r1)
    have e2 := hP.2 c hc' (fun h => hc (Or.inl h))
    have e4 := this (j, true) (by simp)
    have e5 := this (i, true) (by simp)
    have e6 := this (j, false) (by simp)
    simp only [ps_f, ps_t] at e1 e4 e5 e6
    exact ⟨e1, e2, e5, e4, e6⟩
  have q1 := pos_sw_t j
  have q2 := pos_sw_t i
  have q3 := pos_sw_f (i := j) (by omega)
  have q4 : pos (sx (j, true)).1 = 3 * (j : ℕ) := pos_sx (j, true)
  have q5 : pos (sx (i, true)).1 = 3 * (i : ℕ) := pos_sx (i, true)
  have q6 : pos (sx (j, false)).1 = 3 * (j : ℕ) := pos_sx (j, false)
  obtain ⟨f, f1, f2, f3, f4, f5, h1, h2⟩ := labels_pair h1 h2 hP3
  rw [show 3 * (j : ℕ) - 1 = pos (sw (j, false)).1 by omega] at f3
  have f6 := f4
  rw [← q5] at f1; rw [← q2] at f2; rw [← q4] at f4; rw [← q6] at f6; rw [← q1] at f5
  refine gd_three N f (fun c hc hcR hc' => h1 _ (by simp only [ps]; omega) (B c hc' hcR)) h2
      (fun k hk b => Or.inl (hN k hk b)) (fun k hk hk' => absurd hk hk') hj hi hj
      (sx (j, true)) (sx (j, false)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (rintro x z (rfl | rfl) (rfl | rfl) hh <;> first | rfl | (exfalso; omega))
    | omega

end TargetData
end Pancake.FT
