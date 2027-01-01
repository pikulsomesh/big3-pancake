import ReflCubic.Light
import ReflCubic.Sys4

/-! A part with three points `x, y, z`, with `x` next to `y` and `z`, is in one block with all its neighbours, if `x, y, z`
are on a line or `y, z` are on no common line. -/

namespace ReflCubic

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap
open ReflFine (fb)
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C : Finset P} {m : ℕ}

variable {Q : Type u} [Fintype Q] {pt : P → Q} {𝓒 : Finset (Finset Q)}

section
variable (H : Map tr m) (K : Lin tr pt 𝓒)
include H K

/-- The lines at a point, if another point of the part is given (or the same point). -/
lemma around' {x x' : P} (hY : ∀ q t, x ∈ tr t → q ∈ tr t → pt q = pt x → q = x ∨ q = x') {B : Finset Q} (hB : B ∈ 𝓒) (hx : pt x ∈ B)
    (hx' : pt x' = pt x) {t : T} (ht : x ∈ tr t) {q : P} (hq : q ∈ tr t) (hq1 : pt q ≠ pt x) (hqB : pt q ∈ B) :
    ∀ t', x ∈ tr t' → ∀ q ∈ tr t', pt q ∈ B := by
  have key : ∀ t, x ∈ tr t → (∃ q ∈ tr t, pt q ≠ pt x ∧ pt q ∈ B) → ∀ q ∈ tr t, pt q ∈ B := by
    rintro t ht ⟨q, h1, h2, h3⟩ q' hq'
    by_cases h : pt q' = pt x
    · rw [h]; exact hx
    · exact K.line t x ht q h1 q' hq' h2.symm (fun h' => h h'.symm) B hB hx h3
  set S := (At tr x).filter fun t => ∃ q ∈ tr t, pt q ≠ pt x ∧ pt q ∈ B with hS
  suffices hs : S = At tr x by
    intro t' ht'
    exact key t' ht' (mem_filter.1 (hs ▸ mem_At.2 ht' : t' ∈ S)).2
  refine H.lk x S (filter_subset _ _) ⟨t, mem_filter.2 ⟨mem_At.2 ht, q, hq, hq1, hqB⟩⟩ ?_
  have other : ∀ t ∈ S, ∀ q ∈ tr t, pt q ≠ pt x → ∀ t', x ∈ tr t' → q ∈ tr t' → t' ∈ S := by
    intro t ht q hq hqx t' ht' hq'
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_At.2 ht', q, hq', hqx, key t (mem_At.1 h1) h2 q hq⟩
  intro t ht t' ht' q hqx hq hq'
  by_cases hqY : pt q = pt x
  swap
  · exact other t ht q hq hqY t' (mem_At.1 ht') hq'
  by_contra hn
  obtain rfl : q = x' := (hY q t (mem_At.1 (mem_filter.1 ht).1) hq hqY).resolve_left hqx
  have hxt := mem_At.1 (mem_filter.1 ht).1
  -- the other points of the lines of `S`
  have h6 := H.even_count x S (filter_subset _ _) (univ.filter fun p => pt p ≠ pt x) (by simp)
    fun t ht p hp hpW t' h h' => other t ht p hp (mem_filter.1 hpW).2 t' h h'
  have h7 : ∀ s ∈ S.erase t, (tr s ∩ univ.filter fun p => pt p ≠ pt x).card = 2 := by
    intro s hs
    obtain ⟨hne, hs⟩ := mem_erase.1 hs
    have hxs := mem_At.1 (mem_filter.1 hs).1
    have hqs : q ∉ tr s := by
      intro h
      have h8 : ({t, s, t'} : Finset T) ⊆ univ.filter fun t => x ∈ tr t ∧ q ∈ tr t := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [mem_filter.2 ⟨mem_univ _, hxt, hq⟩, mem_filter.2 ⟨mem_univ _, hxs, h⟩,
          mem_filter.2 ⟨mem_univ _, mem_At.1 ht', hq'⟩]
      have h9 := card_le_card h8
      rw [H.two x q t hqx.symm hxt hq, card_insert_of_notMem, card_pair] at h9
      · omega
      · rintro rfl; exact hn hs
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne.symm, by rintro rfl; exact hn ht⟩
    have : (tr s ∩ univ.filter fun p => pt p ≠ pt x) = (tr s).erase x := by
      ext y
      simp only [mem_inter, mem_filter, mem_univ, true_and, mem_erase]
      refine ⟨fun h => ⟨fun h' => h.2 (by rw [h']), h.1⟩, fun h => ⟨h.2, fun h' => ?_⟩⟩
      rcases hY y s hxs h.2 h' with h'' | h''
      exacts [h.1 h'', hqs (h'' ▸ h.2)]
    rw [this, card_erase_of_mem hxs, H.card3]
  have h8 : (tr t ∩ univ.filter fun p => pt p ≠ pt x).card = 1 := by
    obtain ⟨w, hw1, hw2, e⟩ := H.third t hxt hq hqx.symm
    rw [card_eq_one]
    refine ⟨w, ?_⟩
    ext y
    rw [e]
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      exacts [absurd rfl h, absurd hqY h, rfl]
    · rintro rfl
      refine ⟨Or.inr (Or.inr rfl), fun h => ?_⟩
      rcases hY y t hxt (by rw [e]; simp) h with h | h
      exacts [hw1 h, hw2 h]
  rw [← add_sum_erase _ _ ht, h8, sum_congr rfl h7, sum_const, smul_eq_mul] at h6
  rw [Nat.even_add, Nat.even_mul] at h6
  simp at h6

/-- **The two partners are on no common line.** -/
lemma triple_far {x y z : P} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hY : ∀ q, pt q = pt x ↔ q = x ∨ q = y ∨ q = z) {t₁ t₂ : T} (h1 : x ∈ tr t₁) (h1' : y ∈ tr t₁)
    (h2 : x ∈ tr t₂) (h2' : z ∈ tr t₂) (hno : ¬ ∃ t, y ∈ tr t ∧ z ∈ tr t) : ∃ B ∈ 𝓒, Att tr pt (pt x) B := by
  have ey : pt y = pt x := (hY y).2 (Or.inr (Or.inl rfl))
  have ez : pt z = pt x := (hY z).2 (Or.inr (Or.inr rfl))
  obtain ⟨w₁, a1, a2, e1⟩ := H.third t₁ h1 h1' hxy
  obtain ⟨w₂, b1, b2, e2⟩ := H.third t₂ h2 h2' hxz
  have hw1 : w₁ ∈ tr t₁ := by rw [e1]; simp
  have hw2 : w₂ ∈ tr t₂ := by rw [e2]; simp
  have n1 : pt w₁ ≠ pt x := fun h => by
    rcases (hY w₁).1 h with h | h | h
    exacts [a1 h, a2 h, hno ⟨t₁, h1', h ▸ hw1⟩]
  have n2 : pt w₂ ≠ pt x := fun h => by
    rcases (hY w₂).1 h with h | h | h
    exacts [b1 h, hno ⟨t₂, h ▸ hw2, h2'⟩, b2 h]
  obtain ⟨B, hB, c1, c2⟩ := K.pair (pt x) (pt w₁) n1.symm
  obtain ⟨B', hB', d1, d2⟩ := K.pair (pt x) (pt w₂) n2.symm
  have hy : ∀ t, y ∈ tr t → ∀ q ∈ tr t, pt q ∈ B :=
    around' H K (x := y) (x' := x) (fun q t h h' e => by
      rcases (hY q).1 (e.trans ey) with h3 | h3 | h3
      exacts [Or.inr h3, Or.inl h3, absurd ⟨t, h, h3 ▸ h'⟩ hno]) hB (ey ▸ c1) ey.symm h1' hw1
      (fun h => n1 (h.trans ey)) c2
  have hz : ∀ t, z ∈ tr t → ∀ q ∈ tr t, pt q ∈ B' :=
    around' H K (x := z) (x' := x) (fun q t h h' e => by
      rcases (hY q).1 (e.trans ez) with h3 | h3 | h3
      exacts [Or.inr h3, absurd ⟨t, h3 ▸ h', h⟩ hno, Or.inl h3]) hB' (ez ▸ d1) ez.symm h2' hw2
      (fun h => n2 (h.trans ez)) d2
  have same : ∀ t, z ∈ tr t → x ∈ tr t → (∀ q ∈ tr t, pt q ∈ B) → B' = B := by
    intro t h h' hq
    obtain ⟨w, k1, k2, e⟩ := H.third t h' h hxz
    have hw : w ∈ tr t := by rw [e]; simp
    have n : pt w ≠ pt x := fun h3 => by
      rcases (hY w).1 h3 with h3 | h3 | h3
      exacts [k1 h3, hno ⟨t, h3 ▸ hw, h⟩, k2 h3]
    exact K.inter B' hB' B hB _ _ n (hz t h w hw) d1 (hq w hw) c1
  have hx : ∀ t, x ∈ tr t → ∀ q ∈ tr t, pt q ∈ B := by
    set S := (At tr x).filter fun t => ∀ q ∈ tr t, pt q ∈ B with hS
    have hs : S = At tr x := by
      refine H.lk x S (filter_subset _ _) ⟨t₁, mem_filter.2 ⟨mem_At.2 h1, hy t₁ h1'⟩⟩ ?_
      intro t ht t' ht' q hqx hq hq'
      obtain ⟨h3, h4⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨ht', ?_⟩
      by_cases hqY : pt q = pt x
      · rcases (hY q).1 hqY with h | rfl | rfl
        · exact absurd h hqx
        · exact hy t' hq'
        · rw [← same t hq (mem_At.1 h3) h4]; exact hz t' hq'
      · intro q' hq1
        by_cases h : pt q' = pt x
        · rw [h]; exact c1
        · exact K.line t' x (mem_At.1 ht') q hq' q' hq1 (fun h => hqY h.symm) (fun h' => h h'.symm) B hB c1 (h4 q hq)
    intro t ht
    exact (mem_filter.1 (hs ▸ mem_At.2 ht : t ∈ S)).2
  have hBB := same t₂ h2' h2 (hx t₂ h2)
  refine ⟨B, hB, c1, fun t p hp q hq e => ?_⟩
  rcases (hY p).1 e with rfl | rfl | rfl
  exacts [hx t hp q hq, hy t hp q hq, hBB ▸ hz t hp q hq]

/-- The lines at a point of a part that is a line. -/
lemma line_around (hm : 3 ≤ m) {x y z : P} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hY : ∀ q, pt q = pt x ↔ q = x ∨ q = y ∨ q = z) {l : T} (hl : tr l = {x, y, z}) {B : Finset Q} (hB : B ∈ 𝓒)
    (hx : pt x ∈ B) {t : T} (ht : x ∈ tr t) {w : P} (hw : w ∈ tr t) (hwx : pt w ≠ pt x) (hwB : pt w ∈ B) :
    ∀ t', x ∈ tr t' → ∀ q ∈ tr t', pt q ∈ B := by
  have lx : x ∈ tr l := by rw [hl]; simp
  have ly : y ∈ tr l := by rw [hl]; simp
  have lz : z ∈ tr l := by rw [hl]; simp
  have part : ∀ q ∈ tr l, pt q = pt x := fun q hq => by
    rw [hl] at hq; simp only [mem_insert, mem_singleton] at hq; exact (hY q).2 hq
  have key : ∀ t, x ∈ tr t → (∃ q ∈ tr t, pt q ≠ pt x ∧ pt q ∈ B) → ∀ q ∈ tr t, pt q ∈ B := by
    rintro t ht ⟨q, h1, h2, h3⟩ q' hq'
    by_cases h : pt q' = pt x
    · rw [h]; exact hx
    · exact K.line t x ht q h1 q' hq' h2.symm (fun h' => h h'.symm) B hB hx h3
  -- two lines through `x` and another point of the part
  have two : ∀ q ∈ tr l, q ≠ x → ∀ s s', x ∈ tr s → q ∈ tr s → s ≠ l → x ∈ tr s' → q ∈ tr s' → s' ≠ l → s = s' := by
    intro q hq hqx s s' h1 h2 h3 h4 h5 h6
    by_contra h7
    have h8 : ({l, s, s'} : Finset T) ⊆ univ.filter fun t => x ∈ tr t ∧ q ∈ tr t := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [mem_filter.2 ⟨mem_univ _, lx, hq⟩, mem_filter.2 ⟨mem_univ _, h1, h2⟩, mem_filter.2 ⟨mem_univ _, h4, h5⟩]
    have h9 := card_le_card h8
    rw [H.two x q l hqx.symm lx hq, card_insert_of_notMem, card_pair h7] at h9
    · omega
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h3.symm, h6.symm⟩
  -- no second line with these points
  have dup : ∀ s, s ≠ l → x ∈ tr s → y ∈ tr s → z ∈ tr s → False := by
    intro s hs s1 s2 s3
    have es : tr s = {x, y, z} := by
      symm
      refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
      · simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      · rw [H.card3, ← hl, H.card3]
    have h : ({l, s} : Finset T) = At tr x := by
      refine H.lk x _ ?_ ⟨l, by simp⟩ ?_
      · intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [mem_At.2 lx, mem_At.2 s1]
      · intro u hu u' hu' q hqx hq hq'
        simp only [mem_insert, mem_singleton] at hu ⊢
        have hql : q ∈ tr l := by
          rcases hu with rfl | rfl
          · exact hq
          · rw [hl, ← es]; exact hq
        by_cases h : u' = l
        · exact Or.inl h
        · exact Or.inr (two q hql hqx u' s (mem_At.1 hu') hq' h s1 (by rw [es, ← hl]; exact hql) hs)
    have h2 := congrArg card h
    rw [H.deg] at h2
    have h3 := card_le_two (a := l) (b := s)
    omega
  have tl : t ≠ l := fun h => hwx (part w (h ▸ hw))
  set S := (At tr x).filter fun t => t ≠ l ∧ ∀ q ∈ tr t, pt q ∈ B with hS
  have tS : t ∈ S := mem_filter.2 ⟨mem_At.2 ht, tl, key t ht ⟨w, hw, hwx, hwB⟩⟩
  have mS : ∀ {s}, s ∈ S → x ∈ tr s ∧ s ≠ l ∧ ∀ q ∈ tr s, pt q ∈ B := fun {s} h => by
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 h; exact ⟨mem_At.1 h1, h2, h3⟩
  have other : ∀ s ∈ S, ∀ q ∈ tr s, pt q ≠ pt x → ∀ s', x ∈ tr s' → q ∈ tr s' → s' ∈ S := by
    intro s hs q hq hqx s' h1 h2
    exact mem_filter.2 ⟨mem_At.2 h1, fun h => hqx (part q (h ▸ h2)), key s' h1 ⟨q, h2, hqx, (mS hs).2.2 q hq⟩⟩
  have hqz : ∀ q, pt q = pt x → q ≠ x → q = y ∨ q = z := fun q h h' => ((hY q).1 h).resolve_left h'
  -- a line of `S` with a second point of the part, and not another one
  have alone : ∀ s ∈ S, ∀ q ∈ tr s, pt q = pt x → q ≠ x → (tr s ∩ univ.filter fun p => pt p ≠ pt x).card = 1 := by
    intro s hs q hq hqY hqx
    obtain ⟨v, v1, v2, e⟩ := H.third s (mS hs).1 hq hqx.symm
    have hv : v ∈ tr s := by rw [e]; simp
    rw [card_eq_one]
    refine ⟨v, ?_⟩
    ext u
    rw [e]
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      exacts [absurd rfl h, absurd hqY h, rfl]
    · rintro rfl
      refine ⟨Or.inr (Or.inr rfl), fun h => ?_⟩
      rcases hqz u h v1 with rfl | rfl <;> rcases hqz q hqY hqx with rfl | rfl
      exacts [v2 rfl, dup s (mS hs).2.1 (mS hs).1 hv hq, dup s (mS hs).2.1 (mS hs).1 hq hv, v2 rfl]
  have full : ∀ s ∈ S, y ∉ tr s → z ∉ tr s → (tr s ∩ univ.filter fun p => pt p ≠ pt x).card = 2 := by
    intro s hs h1 h2
    have : (tr s ∩ univ.filter fun p => pt p ≠ pt x) = (tr s).erase x := by
      ext u
      simp only [mem_inter, mem_filter, mem_univ, true_and, mem_erase]
      refine ⟨fun h => ⟨fun h' => h.2 (by rw [h']), h.1⟩, fun h => ⟨h.2, fun h' => ?_⟩⟩
      rcases hqz u h' h.1 with rfl | rfl
      exacts [h1 h.2, h2 h.2]
    rw [this, card_erase_of_mem (mS hs).1, H.card3]
  have h6 := H.even_count x S (filter_subset _ _) (univ.filter fun p => pt p ≠ pt x) (by simp)
    fun t ht p hp hpW t' h h' => other t ht p hp (mem_filter.1 hpW).2 t' h h'
  -- both lines with two points of the part are in `S`
  have both : ∀ q q', (q = y ∧ q' = z ∨ q = z ∧ q' = y) → (∃ s ∈ S, q ∈ tr s) → ∃ s ∈ S, q' ∈ tr s := by
    rintro q q' hqq ⟨s, hs, hq⟩
    by_contra hno
    push Not at hno
    have hqY : pt q = pt x := (hY q).2 (by rcases hqq with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h])
    have hqx : q ≠ x := by rcases hqq with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exacts [hxy.symm, hxz.symm]
    have h7 : ∀ s' ∈ S.erase s, (tr s' ∩ univ.filter fun p => pt p ≠ pt x).card = 2 := by
      intro s' hs'
      obtain ⟨h1, h2⟩ := mem_erase.1 hs'
      have hq' : q ∉ tr s' := fun h => h1 (two q (by
        rw [hl]; rcases hqq with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]) hqx s' s (mS h2).1 h (mS h2).2.1 (mS hs).1 hq (mS hs).2.1)
      rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [full s' h2 hq' (hno s' h2), full s' h2 (hno s' h2) hq']
    rw [← add_sum_erase _ _ hs, alone s hs q hq hqY hqx, sum_congr rfl h7, sum_const, smul_eq_mul] at h6
    rw [Nat.even_add, Nat.even_mul] at h6
    simp at h6
  have hlS : l ∉ S := fun h => (mS h).2.1 rfl
  have hyz' : (∃ s ∈ S, y ∈ tr s) ∧ ∃ s ∈ S, z ∈ tr s := by
    have h1 : ¬ ∀ t ∈ S, ∀ t' ∈ At tr x, ∀ q, q ≠ x → q ∈ tr t → q ∈ tr t' → t' ∈ S := fun h => by
      have := H.lk x S (filter_subset _ _) ⟨t, tS⟩ h
      exact hlS (this ▸ mem_At.2 lx)
    push Not at h1
    obtain ⟨s, hs, s', hs', q, hqx, hq, hq', hn⟩ := h1
    have hqY : pt q = pt x := by
      by_contra h
      exact hn (other s hs q hq h s' (mem_At.1 hs') hq')
    rcases hqz q hqY hqx with rfl | rfl
    · exact ⟨⟨s, hs, hq⟩, both q z (Or.inl ⟨rfl, rfl⟩) ⟨s, hs, hq⟩⟩
    · exact ⟨both q y (Or.inr ⟨rfl, rfl⟩) ⟨s, hs, hq⟩, ⟨s, hs, hq⟩⟩
  have hfin : insert l S = At tr x := by
    refine H.lk x _ (insert_subset (mem_At.2 lx) (filter_subset _ _)) ⟨l, by simp⟩ ?_
    intro s hs s' hs' q hqx hq hq'
    rw [mem_insert] at hs ⊢
    by_cases h : s' = l
    · exact Or.inl h
    right
    by_cases hqY : pt q = pt x
    · obtain ⟨u, hu, hqu⟩ : ∃ u ∈ S, q ∈ tr u := by
        rcases hqz q hqY hqx with rfl | rfl
        exacts [hyz'.1, hyz'.2]
      rw [two q (by rw [hl]; rcases hqz q hqY hqx with h | h <;> simp [h]) hqx s' u (mem_At.1 hs') hq' h (mS hu).1 hqu
        (mS hu).2.1]
      exact hu
    · rcases hs with rfl | hs
      · exact absurd (part q hq) hqY
      · exact other s hs q hq hqY s' (mem_At.1 hs') hq'
  intro t' ht' q hq
  have h1 : t' ∈ insert l S := hfin ▸ mem_At.2 ht'
  rcases mem_insert.1 h1 with rfl | h1
  · rw [part q hq]; exact hx
  · exact (mS h1).2.2 q hq

/-- **The part is a line.** -/
lemma triple_line (hm : 3 ≤ m) {x y z : P} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hY : ∀ q, pt q = pt x ↔ q = x ∨ q = y ∨ q = z) {l : T} (hl : tr l = {x, y, z}) :
    ∃ B ∈ 𝓒, Att tr pt (pt x) B := by
  have lx : x ∈ tr l := by rw [hl]; simp
  have ly : y ∈ tr l := by rw [hl]; simp
  have lz : z ∈ tr l := by rw [hl]; simp
  have ey : pt y = pt x := (hY y).2 (Or.inr (Or.inl rfl))
  have ez : pt z = pt x := (hY z).2 (Or.inr (Or.inr rfl))
  -- a line at `x` with a point outside the part
  obtain ⟨t, ht, w, hw, hwx⟩ : ∃ t, x ∈ tr t ∧ ∃ w ∈ tr t, pt w ≠ pt x := by
    by_contra hno
    push Not at hno
    have h1 : nbs tr x ⊆ {y, z} := fun q hq => by
      obtain ⟨h1, t, h2, h3⟩ := mem_nbs.1 hq
      have := ((hY q).1 (hno t h2 q h3)).resolve_left h1
      simpa using this
    have h2 := (card_le_card h1).trans card_le_two
    rw [H.card_nbs] at h2; omega
  obtain ⟨B, hB, c1, c2⟩ := K.pair (pt x) (pt w) hwx.symm
  have hx := line_around H K hm hxy hxz hyz hY hl hB c1 ht hw hwx c2
  have go : ∀ q q', q ≠ x → q' ≠ x → q ≠ q' → (∀ p, pt p = pt q ↔ p = q ∨ p = x ∨ p = q') → tr l = {q, x, q'} →
      ∀ t', q ∈ tr t' → ∀ p ∈ tr t', pt p ∈ B := by
    intro q q' h1 h2 h3 hq hl'
    have hql : q ∈ tr l := by rw [hl']; simp
    have eq : pt q = pt x := ((hq x).2 (Or.inr (Or.inl rfl))).symm
    have c := H.two x q l h1.symm lx hql
    obtain ⟨s, hs, hsl⟩ := exists_mem_ne (by rw [c]; norm_num : 1 < (univ.filter fun t => x ∈ tr t ∧ q ∈ tr t).card) l
    obtain ⟨-, s1, s2⟩ := mem_filter.1 hs
    obtain ⟨v, v1, v2, e⟩ := H.third s s1 s2 h1.symm
    have hv : v ∈ tr s := by rw [e]; simp
    by_cases hvq : pt v = pt q
    · -- `s` would be a second line with these points: all lines at `x` are in the part
      exfalso
      obtain rfl : v = q' := ((hq v).1 hvq).resolve_left v2 |>.resolve_left v1
      have h : ({l, s} : Finset T) = At tr x := by
        refine H.lk x _ ?_ ⟨l, by simp⟩ ?_
        · intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl
          exacts [mem_At.2 lx, mem_At.2 s1]
        · intro u hu u' hu' p hpx hp hp'
          have hpl : p ∈ tr l ∧ p ∈ tr s := by
            simp only [mem_insert, mem_singleton] at hu
            have e3 : tr s = tr l := by rw [e, hl']; exact insert_comm _ _ _
            rcases hu with rfl | rfl
            · exact ⟨hp, by rw [e3]; exact hp⟩
            · exact ⟨by rw [← e3]; exact hp, hp⟩
          have h8 : ({l, s} : Finset T) = univ.filter fun t => x ∈ tr t ∧ p ∈ tr t := by
            refine eq_of_subset_of_card_le (fun u hu => ?_) ?_
            · simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl
              exacts [mem_filter.2 ⟨mem_univ _, lx, hpl.1⟩, mem_filter.2 ⟨mem_univ _, s1, hpl.2⟩]
            · rw [H.two x p l hpx.symm lx hpl.1, card_pair hsl.symm]
          rw [h8]; exact mem_filter.2 ⟨mem_univ _, mem_At.1 hu', hp'⟩
      have h2 := congrArg card h
      rw [H.deg] at h2
      have h3 := card_le_two (a := l) (b := s)
      omega
    · exact line_around H K hm h1 h3 h2.symm hq hl' hB (eq ▸ c1) s2 hv hvq (hx s s1 v hv)
  have hy := go y z hxy.symm hxz.symm hyz (fun p => by rw [ey, hY]; tauto) (by rw [hl]; exact insert_comm _ _ _)
  have hz := go z y hxz.symm hxy.symm hyz.symm (fun p => by rw [ez, hY]; tauto) (by
    rw [hl]; ext p; simp only [mem_insert, mem_singleton]; tauto)
  refine ⟨B, hB, c1, fun t p hp q hq e => ?_⟩
  rcases (hY p).1 e with rfl | rfl | rfl
  exacts [hx t hp q hq, hy t hp q hq, hz t hp q hq]

end

end ReflCubic
