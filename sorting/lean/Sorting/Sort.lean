import Sorting.Walk

/-!
# Sorting the circle

`exchange` lets a block of large targets and a block of small targets change places, by sweeps of
alternating direction, at one extra flip per sweep. `partition` and `quicksort` use it with halving.
`sort_circle` sorts the whole circle with at most `N + 167 k² n` flips, where `n ≤ 2 ^ k`.
-/

namespace Big3Sort
open Finset

/-- The middle of an exchange: `[L, b)` is all large or all small, then `m` pairs (large, small), then
all small or all large. One sweep over the pairs gives the same picture with a smaller measure. -/
theorem exchange {n : ℤ} (hn : 2 ≤ n) (τ L R : ℤ) (hw : R - L ≤ n) (μ : ℕ) :
    ∀ {e : ℤ → ℤ} {a b : ℤ} {d : Bool} {m : ℕ} (X Y : Bool), Aff n e →
      L ≤ b → b + 2 * m + 2 ≤ R →
      (∀ x, L ≤ x → x < b → (τ ≤ e x ↔ X = true)) →
      (∀ x, b ≤ x → x < b + 2 * m + 2 → (τ ≤ e x ↔ 2 ∣ x - b)) →
      (∀ x, b + 2 * m + 2 ≤ x → x < R → (τ ≤ e x ↔ Y = true)) →
      (d = false → |a - (b + 1)| ≤ 1) → (d = true → |a - (b + 2 * m + 1)| ≤ 1) →
      ((if X then b - L else 0) + (if Y then 0 else R - (b + 2 * m + 2)) + m + 1 ≤ μ) →
      ∃ e' a' d' M, Op n L R (e, a, d) (e', a', d') μ ∧ L ≤ a' ∧ a' ≤ R ∧ L ≤ M ∧ M ≤ R ∧
        (∀ x, L ≤ x → x < M → e' x < τ) ∧ (∀ x, M ≤ x → x < R → τ ≤ e' x) := by
  induction μ with
  | zero => intro e a b d m X Y _ h1 h2 _ _ _ _ _ h; exfalso; split_ifs at h <;> push_cast at h <;> omega
  | succ μ ih =>
    intro e a b d m X Y h h1 h2 hX hm hY hd0 hd1 hμ
    -- one sweep
    have hdesc : ∀ x, b ≤ x → x < b + 2 * m + 2 → 2 ∣ x - b → e (x + 1) < e x := by
      intro x hx hx' hh
      have a1 := (hm x hx hx').2 hh
      have a2 := mt (hm (x + 1) (by omega) (by omega)).1 (by omega)
      omega
    obtain ⟨e', a', hop, ha0, ha1, hout, hpat⟩ : ∃ e' a', Op n L R (e, a, d) (e', a', !d) 1 ∧
        (d = false → a' = b + 2 * m + 1) ∧ (d = true → a' = b + 1) ∧
        (∀ x, L ≤ x → x < R → (x < b ∨ b + 2 * m + 2 ≤ x) → e' x = e x) ∧
        ∀ x, b ≤ x → x < b + 2 * m + 2 →
          (2 ∣ x - b → e' x = e (x + 1)) ∧ (¬ 2 ∣ x - b → e' x = e (x - 1)) := by
      cases d
      · obtain ⟨e', o, p⟩ := sweepR hn m b h (by omega) hdesc
        have t := op_travel (L := L) (R := R) h a (b + 1) false
        have := hd0 rfl
        rw [abs_sub_comm] at this
        exact ⟨e', _, (t.trans (o.mono h1 h2 hw)).le (by linarith), fun _ => rfl, by simp,
          fun x hx hx' hh => o.loc.same h1 h2 hw hx hx' hh, p⟩
      · obtain ⟨e', o, p⟩ := sweepL hn m b h (by omega) hdesc
        have t := op_travel (L := L) (R := R) h a (b + 2 * m + 1) true
        have := hd1 rfl
        rw [abs_sub_comm] at this
        exact ⟨e', _, (t.trans (o.mono h1 h2 hw)).le (by linarith), by simp, fun _ => rfl,
          fun x hx hx' hh => o.loc.same h1 h2 hw hx hx' hh, p⟩
    have hmid : ∀ x, b ≤ x → x < b + 2 * m + 2 → (τ ≤ e' x ↔ ¬ 2 ∣ x - b) := by
      intro x hx hx'
      obtain ⟨p1, p2⟩ := hpat x hx hx'
      by_cases hh : 2 ∣ x - b
      · rw [p1 hh, hm (x + 1) (by omega) (by omega)]; omega
      · rw [p2 hh, hm (x - 1) (by omega) (by omega)]; omega
    have hl : ∀ x, L ≤ x → x < b → (τ ≤ e' x ↔ X = true) := fun x hx hx' => by
      rw [hout x hx (by omega) (.inl hx')]; exact hX x hx hx'
    have hr : ∀ x, b + 2 * m + 2 ≤ x → x < R → (τ ≤ e' x ↔ Y = true) := fun x hx hx' => by
      rw [hout x (by omega) hx' (.inr hx)]; exact hY x hx hx'
    -- the picture after the sweep
    have fin : ∀ (b' : ℤ) (m' : ℕ) (X' Y' : Bool), L ≤ b' → b' + 2 * m' + 2 ≤ R →
        (∀ x, L ≤ x → x < b' → (τ ≤ e' x ↔ X' = true)) →
        (∀ x, b' ≤ x → x < b' + 2 * m' + 2 → (τ ≤ e' x ↔ 2 ∣ x - b')) →
        (∀ x, b' + 2 * m' + 2 ≤ x → x < R → (τ ≤ e' x ↔ Y' = true)) →
        |b - b'| ≤ 1 → |b + 2 * m - (b' + 2 * m')| ≤ 1 →
        ((if X' then b' - L else 0) + (if Y' then 0 else R - (b' + 2 * m' + 2)) + m' + 1 ≤ (μ : ℤ)) →
        ∃ e' a' d' M, Op n L R (e, a, d) (e', a', d') (μ + 1 : ℕ) ∧ L ≤ a' ∧ a' ≤ R ∧ L ≤ M ∧ M ≤ R ∧
          (∀ x, L ≤ x → x < M → e' x < τ) ∧ (∀ x, M ≤ x → x < R → τ ≤ e' x) := by
      intro b' m' X' Y' c1 c2 c3 c4 c5 c6 c7 c8
      obtain ⟨e'', a'', d'', M, o, r⟩ := ih (e := e') (a := a') (d := !d) X' Y' hop.aff c1 c2 c3 c4 c5
        (by
          intro hd
          rw [ha1 (by simpa using hd), show b + 1 - (b' + 1) = b - b' by ring]; exact c6)
        (by
          intro hd
          rw [ha0 (by simpa using hd), show b + 2 * m + 1 - (b' + 2 * m' + 1) = b + 2 * m - (b' + 2 * m') by ring]
          exact c7) c8
      exact ⟨e'', a'', d'', M, (hop.trans o).le (by push_cast; linarith), r⟩
    by_cases cX : X = true ∧ L < b
    · obtain ⟨rfl, cb⟩ := cX
      by_cases cY : Y = false ∧ b + 2 * m + 2 < R
      · obtain ⟨rfl, cR⟩ := cY
        refine fin (b - 1) (m + 1) true false (by omega) (by push_cast; omega) (fun x hx hx' => hl x hx (by omega))
          (fun x hx hx' => ?_) (fun x hx hx' => hr x (by push_cast at hx; omega) hx') (by simp)
          (by push_cast; ring_nf; simp) (by simp at hμ ⊢; omega)
        push_cast at hx'
        by_cases q1 : x < b
        · rw [hl x (by omega) q1]; simp; omega
        by_cases q2 : x < b + 2 * m + 2
        · rw [hmid x (by omega) q2]; omega
        · rw [hr x (by omega) (by omega)]; simp; omega
      · have cY' : ∀ x, b + 2 * m + 2 ≤ x → x < R → Y = true := by
          intro x _ _; by_contra q; exact cY ⟨by simpa using q, by omega⟩
        refine fin (b - 1) m true true (by omega) (by omega) (fun x hx hx' => hl x hx (by omega))
          (fun x hx hx' => ?_) (fun x hx hx' => ?_) (by simp) (by ring_nf; simp)
          (by cases Y <;> simp at hμ ⊢ <;> omega)
        · by_cases q1 : x < b
          · rw [hl x (by omega) q1]; simp; omega
          · rw [hmid x (by omega) (by omega)]; omega
        · by_cases q2 : x < b + 2 * m + 2
          · rw [hmid x (by omega) q2]; simp; omega
          · rw [hr x (by omega) (by omega), cY' x (by omega) hx']
    · have cX' : ∀ x, L ≤ x → x < b → X = false := by
        intro x _ _; by_contra q; exact cX ⟨by simpa using q, by omega⟩
      have hl' : ∀ x, L ≤ x → x < b + 1 → (τ ≤ e' x ↔ false = true) := by
        intro x hx hx'
        by_cases q1 : x < b
        · rw [hl x hx q1, cX' x hx q1]
        · rw [hmid x (by omega) (by omega)]; simp; omega
      by_cases cY : Y = false ∧ b + 2 * m + 2 < R
      · obtain ⟨rfl, cR⟩ := cY
        refine fin (b + 1) m false false (by omega) (by omega) hl' (fun x hx hx' => ?_)
          (fun x hx hx' => hr x (by omega) hx') (by simp) (by ring_nf; simp)
          (by cases X <;> simp at hμ ⊢ <;> omega)
        by_cases q2 : x < b + 2 * m + 2
        · rw [hmid x (by omega) q2]; omega
        · rw [hr x (by omega) (by omega)]; simp; omega
      · have cY' : ∀ x, b + 2 * m + 2 ≤ x → x < R → Y = true := by
          intro x _ _; by_contra q; exact cY ⟨by simpa using q, by omega⟩
        have hr' : ∀ x, b + 2 * m + 1 ≤ x → x < R → (τ ≤ e' x ↔ true = true) := by
          intro x hx hx'
          by_cases q2 : x < b + 2 * m + 2
          · rw [hmid x (by omega) q2]; simp; omega
          · rw [hr x (by omega) hx', cY' x (by omega) hx']
        cases m with
        | zero =>
          refine ⟨e', a', !d, b + 1, hop.le (by push_cast; omega), ?_, ?_, by omega, by push_cast at h2; omega,
            fun x hx hx' => ?_, fun x hx hx' => ?_⟩
          · cases d
            · rw [ha0 rfl]; push_cast; omega
            · rw [ha1 rfl]; omega
          · push_cast at h2
            cases d
            · rw [ha0 rfl]; push_cast; omega
            · rw [ha1 rfl]; omega
          · have := hl' x hx hx'; simp at this; exact this
          · exact (hr' x (by push_cast; omega) hx').2 rfl
        | succ m =>
          push_cast at h2 hr' hmid
          refine fin (b + 1) m false true (by omega) (by omega) hl' (fun x hx hx' => ?_)
            (fun x hx hx' => hr' x (by omega) hx') (by simp) (by push_cast; ring_nf; simp)
            (by cases X <;> cases Y <;> simp at hμ ⊢ <;> omega)
          rw [hmid x (by omega) (by omega)]; omega

/-- Put everything below the threshold `τ` in front of everything else. -/
theorem partition {n : ℤ} (hn : 2 ≤ n) (τ : ℤ) (k : ℕ) : ∀ {e : ℤ → ℤ} (L R : ℤ) (d : Bool), Aff n e →
    L ≤ R → R - L ≤ 2 ^ k → R - L ≤ n →
    ∃ e' d' M, Op n L R (e, L, d) (e', L, d') (7 * k * (R - L)) ∧ L ≤ M ∧ M ≤ R ∧
      (∀ x, L ≤ x → x < M → e' x < τ) ∧ (∀ x, M ≤ x → x < R → τ ≤ e' x) := by
  induction k with
  | zero =>
    intro e L R d h h0 h1 _
    have o := (Op.refl (L := L) (R := R) (s := (e, L, d)) h).le
      (y := 7 * ((0 : ℕ) : ℤ) * (R - L)) (by simp)
    by_cases q : e L < τ
    · exact ⟨e, d, R, o, h0, le_rfl, fun x hx hx' => by
        rwa [show x = L by simp at h1; omega], fun x hx hx' => by omega⟩
    · exact ⟨e, d, L, o, le_rfl, h0, fun x hx hx' => by omega, fun x hx hx' => by
        rw [show x = L by simp at h1; omega]; omega⟩
  | succ k ih =>
    intro e L R d h h0 h1 h2
    obtain ⟨m, hm⟩ : ∃ m, m = L + (R - L) / 2 := ⟨_, rfl⟩
    rw [pow_succ] at h1
    obtain ⟨e1, d1, M1, o1, a1, b1, l1, r1⟩ := ih (e := e) L m d h (by omega) (by omega) (by omega)
    obtain ⟨e2, d2, M2, o2, a2, b2, l2, r2⟩ := ih (e := e1) m R d1 o1.aff (by omega) (by omega) (by omega)
    have t1 := op_travel (L := L) (R := R) o1.aff L m d1
    have o12 := ((o1.mono le_rfl (by omega : m ≤ R) h2).trans t1).trans (o2.mono (by omega : L ≤ m) le_rfl h2)
    rw [abs_of_nonneg (by omega)] at o12
    have same : ∀ x, L ≤ x → x < m → e2 x = e1 x := fun x hx hx' =>
      o2.loc.same (L' := L) (R' := R) (by omega) le_rfl h2 hx (by omega) (.inl hx')
    -- cost of the two halves
    have cost : 7 * (k : ℤ) * (m - L) + 7 * k * (R - m) = 7 * k * (R - L) := by ring
    have back : ∀ {e' a' d'}, Aff n e' → L ≤ a' → a' ≤ R →
        Op n L R (e', a', d') (e', L, d') (2 * (R - L)) := by
      intro e' a' d' h' q1 q2
      refine (op_travel h' a' L d').le ?_
      rw [abs_of_nonpos (by omega)]; omega
    by_cases q1 : M1 = m
    · refine ⟨e2, d2, M2, (o12.trans (back o2.aff (by omega) (by omega))).le ?_, by omega, b2, ?_, r2⟩
      · push_cast; nlinarith
      · intro x hx hx'
        by_cases q : x < m
        · rw [same x hx q]; exact l1 x hx (by omega)
        · exact l2 x (by omega) hx'
    by_cases q2 : M2 = m
    · refine ⟨e2, d2, M1, (o12.trans (back o2.aff (by omega) (by omega))).le ?_, a1, by omega, ?_, ?_⟩
      · push_cast; nlinarith
      · intro x hx hx'; rw [same x hx (by omega)]; exact l1 x hx hx'
      · intro x hx hx'
        by_cases q : x < m
        · rw [same x (by omega) q]; exact r1 x hx q
        · exact r2 x (by omega) hx'
    obtain ⟨e3, a3, d3, M, o3, a3l, a3r, Ml, Mr, l3, r3⟩ := exchange hn τ M1 M2 (by omega) (M2 - M1).toNat
      (e := e2) (a := m) (b := m - 1) (d := d2) (m := 0) true false o2.aff (by omega) (by push_cast; omega)
      (fun x hx hx' => by simp; rw [same x (by omega) (by omega)]; exact r1 x hx (by omega))
      (fun x hx hx' => by
        push_cast at hx'
        by_cases q : x < m
        · have := r1 x (by omega) q
          rw [same x (by omega) q]; exact ⟨fun _ => by omega, fun _ => this⟩
        · have := l2 x (by omega) (by omega)
          exact ⟨fun _ => by omega, fun _ => by omega⟩)
      (fun x hx hx' => by
        push_cast at hx
        have := l2 x (by omega) hx'
        simpa using this)
      (by simp) (by simp) (by simp; omega)
    rw [Int.toNat_of_nonneg (by omega)] at o3
    have o3' := o3.mono (L' := L) (R' := R) (by omega) (by omega) h2
    have same3 : ∀ x, L ≤ x → x < R → x < M1 ∨ M2 ≤ x → e3 x = e2 x := fun x hx hx' hh =>
      o3.loc.same (L' := L) (R' := R) (by omega) (by omega) h2 hx hx' hh
    refine ⟨e3, d3, M, ((o12.trans o3').trans (back o3.aff (by omega) (by omega))).le ?_, by omega, by omega,
      fun x hx hx' => ?_, fun x hx hx' => ?_⟩
    · push_cast; nlinarith
    · by_cases q : x < M1
      · rw [same3 x hx (by omega) (.inl q), same x hx (by omega)]; exact l1 x hx q
      · exact l3 x (by omega) hx'
    · by_cases q : M2 ≤ x
      · rw [same3 x (by omega) hx' (.inr q)]; exact r2 x q hx'
      · exact r3 x hx (by omega)

/-- There is a threshold with exactly `h` elements below it. -/
theorem threshold (S : Finset ℤ) (h : ℕ) (hh : h ≤ S.card) : ∃ τ, (S.filter (· < τ)).card = h := by
  induction h with
  | zero =>
    obtain ⟨τ, hτ⟩ := S.bddBelow
    exact ⟨τ, by rw [card_eq_zero, filter_eq_empty_iff]; intro x hx; exact not_lt.2 (hτ hx)⟩
  | succ h ih =>
    obtain ⟨τ, hτ⟩ := ih (by omega)
    have hne : (S.filter (τ ≤ ·)).Nonempty := by
      rw [← card_pos]
      have := card_filter_add_card_filter_not (s := S) (· < τ)
      simp only [not_lt] at this; omega
    refine ⟨(S.filter (τ ≤ ·)).min' hne + 1, ?_⟩
    have hm := (S.filter (τ ≤ ·)).min'_mem hne
    set μ := (S.filter (τ ≤ ·)).min' hne with hμ
    rw [mem_filter] at hm
    have : S.filter (· < μ + 1) = insert μ (S.filter (· < τ)) := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨a, b⟩
        by_cases q : x < τ
        · exact .inr ⟨a, q⟩
        · have := (S.filter (τ ≤ ·)).min'_le x (mem_filter.2 ⟨a, by omega⟩)
          exact .inl (by omega)
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨hm.1, by omega⟩
        · exact ⟨a, by omega⟩
    rw [this, card_insert_of_notMem (by simp [hm.2]), hτ]

theorem Loc.image {n L R e e'} (h : Loc n L R e e') : (Ico L R).image e' = (Ico L R).image e := by
  ext v
  have := h.img v
  simp only [mem_image, mem_Ico, and_assoc] at this ⊢
  exact this

/-- Sort a window. -/
theorem quicksort {n : ℤ} (hn : 2 ≤ n) (k : ℕ) : ∀ {e : ℤ → ℤ} (L R : ℤ) (d : Bool), Aff n e →
    L ≤ R → R - L ≤ 2 ^ k → R - L ≤ n →
    ∃ e' d', Op n L R (e, L, d) (e', L, d') (11 * k ^ 2 * (R - L)) ∧
      (∀ x y, L ≤ x → x < y → y < R → e' x < e' y) := by
  induction k with
  | zero =>
    intro e L R d h h0 h1 _
    exact ⟨e, d, by simpa using Op.refl (L := L) (R := R) (s := (e, L, d)) h,
      fun x y _ _ _ => by simp at h1; omega⟩
  | succ k ih =>
    intro e L R d h h0 h1 h2
    have hinj : ∀ {f : ℤ → ℤ}, Aff n f → ((Ico L R).image f).card = (R - L).toNat := by
      intro f hf
      rw [card_image_of_injective _ (fun x y => hf.injective (by omega)), Int.card_Ico]
    obtain ⟨τ, hτ⟩ := threshold ((Ico L R).image e) ((R - L) / 2).toNat (by rw [hinj h]; omega)
    obtain ⟨e1, d1, M, o1, a1, b1, l1, r1⟩ := partition hn τ (k + 1) (e := e) L R d h h0 h1 h2
    have hM : M = L + (R - L) / 2 := by
      have e1' : ((Ico L R).image e1).filter (· < τ) = (Ico L M).image e1 := by
        ext v
        simp only [mem_filter, mem_image, mem_Ico]
        constructor
        · rintro ⟨⟨x, ⟨p, q⟩, rfl⟩, hv⟩
          refine ⟨x, ⟨p, ?_⟩, rfl⟩
          by_contra hh; have := r1 x (by omega) q; omega
        · rintro ⟨x, ⟨p, q⟩, rfl⟩
          exact ⟨⟨x, ⟨p, by omega⟩, rfl⟩, l1 x p q⟩
      rw [← o1.loc.image, e1', card_image_of_injective _ (fun x y => o1.aff.injective (by omega)),
        Int.card_Ico] at hτ
      omega
    rw [pow_succ] at h1
    obtain ⟨e2, d2, o2, s2⟩ := ih (e := e1) L M d1 o1.aff a1 (by omega) (by omega)
    obtain ⟨e3, d3, o3, s3⟩ := ih (e := e2) M R d2 o2.aff b1 (by omega) (by omega)
    have t1 := op_travel (L := L) (R := R) o2.aff L M d2
    have t2 := op_travel (L := L) (R := R) o3.aff M L d3
    rw [abs_of_nonneg (by omega)] at t1
    rw [abs_of_nonpos (by omega)] at t2
    have o := (((o1.trans (o2.mono le_rfl b1 h2)).trans t1).trans (o3.mono a1 le_rfl h2)).trans t2
    refine ⟨e3, d3, o.le ?_, fun x y hx hxy hy => ?_⟩
    · push_cast
      have : 11 * (k : ℤ) ^ 2 * (M - L) + 11 * k ^ 2 * (R - M) = 11 * k ^ 2 * (R - L) := by ring
      have hk : 0 ≤ (k : ℤ) * (R - L) := mul_nonneg (by positivity) (by omega)
      nlinarith
    · have low : ∀ z, L ≤ z → z < M → e3 z = e2 z := fun z p q =>
        o3.loc.same (L' := L) (R' := R) a1 le_rfl h2 p (by omega) (.inl q)
      have low' : ∀ z, L ≤ z → z < M → e2 z < τ := o2.loc.all (P := (· < τ)) l1
      have high' : ∀ z, M ≤ z → z < R → e2 z = e1 z := fun z p q =>
        o2.loc.same (L' := L) (R' := R) le_rfl b1 h2 (by omega) q (.inr p)
      have high : ∀ z, M ≤ z → z < R → τ ≤ e3 z :=
        o3.loc.all (P := (τ ≤ ·)) fun z p q => by
          change τ ≤ e2 z; rw [high' z p q]; exact r1 z p q
      by_cases q1 : y < M
      · rw [low x hx (by omega), low y (by omega) q1]; exact s2 x y hx hxy q1
      by_cases q2 : x < M
      · rw [low x hx q2]; have := low' x hx q2; have := high y (by omega) hy; omega
      · exact s3 x y (by omega) hxy hy

/-! ## Closing the circle -/

/-- Like `Op`, without the window. -/
structure Go (n : ℤ) (s t : St ℤ) (x : ℤ) : Prop where
  word : ∃ w, run n s w = t ∧ (w.length : ℤ) + N n t.1 ≤ N n s.1 + x ∧
    2 * (w.count Letter.C : ℤ) + N n t.1 = N n s.1
  aff : Aff n t.1

theorem Op.go {n L R s t x} (h : Op n L R s t x) : Go n s t x := ⟨h.word, h.aff⟩

theorem Go.trans {n s t u x y} (h : Go n s t x) (h' : Go n t u y) : Go n s u (x + y) := by
  obtain ⟨⟨w, a, b, c⟩, _⟩ := h
  obtain ⟨⟨w', a', b', c'⟩, f'⟩ := h'
  refine ⟨⟨w ++ w', by rw [run_append, a, a'], ?_, ?_⟩, f'⟩
  · rw [List.length_append]; push_cast; linarith
  · rw [List.count_append]; push_cast; linarith

theorem Go.le {n s t x y} (h : Go n s t x) (hxy : x ≤ y) : Go n s t y := by
  obtain ⟨⟨w, a, b, c⟩, f⟩ := h
  exact ⟨⟨w, a, by linarith, c⟩, f⟩

theorem grow {f : ℤ → ℤ} {L R : ℤ} (h : ∀ x y, L ≤ x → x < y → y < R → f x < f y) (x : ℤ) (hx : L ≤ x) (j : ℕ)
    (hj : x + j < R) : f x + j ≤ f (x + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast at hj ⊢
    have := ih (by omega)
    have := h (x + j) (x + (j + 1)) (by omega) (by omega) (by omega)
    omega

/-- Sort all windows `[c + t h, c + t h + n)`, `t = 0, 1, …, T`, one after the other. -/
theorem rounds {n : ℤ} (hn : 2 ≤ n) (k : ℕ) (hk : n ≤ 2 ^ k) {e : ℤ → ℤ} (h : Aff n e) (c : ℤ) (d : Bool)
    (s : ℤ) (hs : ∀ x y, c ≤ x → x < c + n → c ≤ y → y < c + n → e x - e y ≤ s) (T : ℕ) :
    ∃ e' d', Go n (e, c, d) (e', c + T * (n / 2), d') (11 * k ^ 2 * n * (T + 1) + n * T) ∧
      (∀ x y, c + T * (n / 2) ≤ x → x < y → y < c + T * (n / 2) + n → e' x < e' y) ∧
      e' (c + T * (n / 2) + n - 1) - e' (c + T * (n / 2)) ≤ max (s - T * (n / 2)) (n - 1) := by
  induction T with
  | zero =>
    obtain ⟨e1, d1, o, st⟩ := quicksort hn k c (c + n) d h (by omega) (by omega) (by omega)
    refine ⟨e1, d1, ?_, by simpa using st, ?_⟩
    · convert o.go using 2 <;> simp
    · obtain ⟨x, a, b, hx⟩ := (o.loc.img (e1 (c + n - 1))).1 ⟨_, by omega, by omega, rfl⟩
      obtain ⟨y, a', b', hy⟩ := (o.loc.img (e1 c)).1 ⟨_, by omega, by omega, rfl⟩
      have := hs x y a b a' b'
      simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero] at hx hy ⊢
      rw [← hx, ← hy]; exact this.trans (le_max_left _ _)
  | succ T ih =>
    obtain ⟨e1, d1, o1, st, sp⟩ := ih
    obtain ⟨c1, hc1⟩ : ∃ c1, c1 = c + T * (n / 2) := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
    have hc2 : c + ((T + 1 : ℕ) : ℤ) * (n / 2) = c1 + m := by rw [hc1, hm]; push_cast; ring
    rw [hc2]
    rw [← hc1] at o1 st sp
    rw [← hm] at sp
    have t := op_travel (L := c1) (R := c1) o1.aff c1 (c1 + m) d1
    rw [abs_of_nonneg (by omega)] at t
    obtain ⟨e2, d2, o2, st2⟩ := quicksort hn k (c1 + m) (c1 + m + n) d1 o1.aff (by omega) (by omega) (by omega)
    refine ⟨e2, d2, ((o1.trans t.go).trans o2.go).le ?_, st2, ?_⟩
    · push_cast
      have : 11 * (k : ℤ) ^ 2 * (c1 + m + n - (c1 + m)) = 11 * k ^ 2 * n := by ring
      have h2 : 2 * m ≤ n := by omega
      nlinarith
    · obtain ⟨x, a, b, hx⟩ := (o2.loc.img (e2 (c1 + m + n - 1))).1 ⟨_, by omega, by omega, rfl⟩
      obtain ⟨y, a', b', hy⟩ := (o2.loc.img (e2 (c1 + m))).1 ⟨_, by omega, by omega, rfl⟩
      change e1 x = _ at hx
      change e1 y = _ at hy
      rw [← hx, ← hy]
      have g : ∀ u v, c1 ≤ u → u ≤ v → v < c1 + n → e1 u + (v - u) ≤ e1 v := by
        intro u v p q r
        have := grow st u p (v - u).toNat (by omega)
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
      have w : ∀ z, e1 z = e1 (z - n) + n := fun z => by
        have := o1.aff.per (z - n); rwa [sub_add_cancel] at this
      have hs' : ((T + 1 : ℕ) : ℤ) * (n / 2) = T * m + m := by rw [hm]; push_cast; ring
      rw [hs']
      have gg := g c1 (c1 + n - 1) (by omega) (by omega) (by omega)
      by_cases qx : x < c1 + n <;> by_cases qy : y < c1 + n
      · have := g x (c1 + n - 1) (by omega) (by omega) (by omega)
        have := g c1 y (by omega) (by omega) (by omega)
        omega
      · have := g x (c1 + n - 1) (by omega) (by omega) (by omega)
        have := g c1 (y - n) (by omega) (by omega) (by omega)
        have := w y; omega
      · have := g (x - n) y (by omega) (by omega) (by omega)
        have := w x; omega
      · have := g (x - n) (c1 + n - 1) (by omega) (by omega) (by omega)
        have := g c1 (y - n) (by omega) (by omega) (by omega)
        have := w x; have := w y; omega

/-- **The circle can be sorted with two flips per crossing and `O(n log² n)` more.** -/
theorem sort_circle {n : ℤ} (hn : 2 ≤ n) (k : ℕ) (hk : n ≤ 2 ^ k) {e : ℤ → ℤ} (h : Aff n e) (c : ℤ) (d : Bool)
    (hs : ∀ x y, c ≤ x → x < c + n → c ≤ y → y < c + n → e x - e y ≤ 5 * n) :
    ∃ r c' d', Go n (e, c, d) (fun x => x + r, c', d') (167 * k ^ 2 * n) := by
  obtain ⟨e1, d1, o, st, sp⟩ := rounds hn k hk h c d (5 * n) hs 13
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = c + ((13 : ℕ) : ℤ) * (n / 2) := ⟨_, rfl⟩
  rw [← hc1] at o st sp
  have hsp : e1 (c1 + n - 1) - e1 c1 ≤ n - 1 := by push_cast at sp; omega
  have key : ∀ x, c1 ≤ x → x < c1 + n → e1 x = x + (e1 c1 - c1) := by
    intro x hx hx'
    have a := grow st c1 (by omega) (x - c1).toNat (by omega)
    have b := grow st x (by omega) (c1 + n - 1 - x).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at a b
    omega
  refine ⟨e1 c1 - c1, c1, d1, ?_⟩
  have : e1 = fun x => x + (e1 c1 - c1) := by
    funext x
    have a := o.aff.mul ((x - c1) / n) (c1 + (x - c1) % n)
    have b := key (c1 + (x - c1) % n) (by have := Int.emod_nonneg (x - c1) (by omega : n ≠ 0); omega)
      (by have := Int.emod_lt_of_pos (x - c1) (by omega : 0 < n); omega)
    have c := Int.mul_ediv_add_emod (x - c1) n
    rw [show c1 + (x - c1) % n + n * ((x - c1) / n) = x by linarith] at a
    simp only at a ⊢
    omega
  rw [← this]
  refine o.le ?_
  have : 1 ≤ (k : ℤ) := by
    rcases k with _ | k
    · simp at hk; omega
    · push_cast; omega
  push_cast
  nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ n) (by nlinarith : (0:ℤ) ≤ (k : ℤ) ^ 2 - 1)]

end Big3Sort
