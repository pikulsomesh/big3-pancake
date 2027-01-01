import ReflReduce.Merge

/-! The merged bags satisfy the conditions of the two counts, with a larger `L`. -/

namespace ReflReduce

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open Classical
open ReflFine (fb mem_fb uln uln_mono uln_le uln_union TJ TW TS)

attribute [-instance] Subtype.instDecidableEq

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L L' : ℕ} {t₀ : T} {w₁ w₂ w₃ : P} {B : ℕ}

section
variable (H : ReflFine.Sy tr bag C M₀ M₁ P₀ P₁ m L) (K : Tri tr bag C M₀ M₁ t₀ w₁ w₂ w₃ B)
  (hL : L + 6 ≤ L') (hB : B + 4 ≤ 2 * L')
include H K

lemma c_ins {M : Finset P} {w : P} (hw : isW w₁ w₂ w₃ w) (hne : w₁ ≠ w) (hM : ∀ p ∈ M, ¬ isW w₁ w₂ w₃ p) :
    (M ∪ {w₁, w}).card = M.card + 2 := by
  rw [card_union_of_disjoint, card_pair hne]
  refine disjoint_left.2 fun p hp hq => hM p hp ?_
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl
  exacts [Or.inl rfl, hw]

lemma lnk_two (x y p : P) : lnk tr {x, y} p ≤ 4 := by
  have := H.lnk_le' {x, y} p
  have := card_le_two (a := x) (b := y); omega

lemma lnk_three (p : P) : lnk tr ({w₁, w₂} ∪ {w₁, w₃}) p ≤ 6 := by
  have h1 := H.lnk_le' ({w₁, w₂} ∪ {w₁, w₃}) p
  have h2 : ({w₁, w₂} ∪ {w₁, w₃} : Finset P) ⊆ {w₁, w₂, w₃} := by
    intro z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have h3 := (card_le_card h2).trans card_le_three
  omega

lemma uln_new {p : P} (hp : p = w₁) :
    uln tr (bgm K) ((M₀ ∪ {w₁, w₂}) ∪ (M₁ ∪ {w₁, w₃})) p ≤ 2 * B := by
  subst hp
  have h1 : uln tr (bgm K) ((M₀ ∪ {p, w₂}) ∪ (M₁ ∪ {p, w₃})) p ≤ uln tr (bgm K) (M₀ ∪ M₁) p := by
    refine uln_mono fun q hq hne => ?_
    have h : ¬ isW p w₂ w₃ q := fun h => hne ((bgm_iff K).2 (Or.inr ⟨h, Or.inl rfl⟩))
    simp only [mem_union, mem_insert, mem_singleton] at hq ⊢
    unfold isW at h; tauto
  have h2 := uln_le (tr := tr) (bag := bgm K) (M₀ ∪ M₁) p
  have h3 := lnk_union (tr := tr) M₀ M₁ p
  have h4 := (K.off p (Or.inl rfl)).2.2.2.2
  omega

include hL hB

lemma nr_new {M : Finset P} {w : P} (hw : isW w₁ w₂ w₃ w) (h : ∀ p ∈ M, lnk tr M p ≤ 2 * L)
    (h' : ∀ p, isW w₁ w₂ w₃ p → lnk tr M p ≤ B) : ∀ p ∈ M ∪ {w₁, w}, lnk tr (M ∪ {w₁, w}) p ≤ 2 * L' := by
  intro p hp
  have h1 := lnk_union (tr := tr) M {w₁, w} p
  have h2 := lnk_two H K w₁ w p
  rcases mem_union.1 hp with hp | hp
  · have := h p hp; omega
  · have := h' p (by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      exacts [Or.inl rfl, hw])
    omega

/-- **The conditions of the sharp count.** -/
theorem merged_fine (hp : M₀.card + M₁.card + 4 ≤ 2 * (un tr bag P₀ + un tr bag P₁)) (hc : M₀.card + M₁.card + 10 ≤ 2 * m)
    (h85 : 85 ≤ m) (h18 : 18 * L' + 21 ≤ m) (hQ : L' * L' + 8 * L' + 32 ≤ m) :
    ReflFine.Sy tr (bgm K) C (M₀ ∪ {w₁, w₂}) (M₁ ∪ {w₁, w₃}) P₀ P₁ m L' := by
  have c0 := c_ins H K (w := w₂) (Or.inr (Or.inl rfl)) K.n12 fun p => wM₀ K
  have c1 := c_ins H K (w := w₃) (Or.inr (Or.inr rfl)) K.n13 fun p => wM₁ K
  have e1 := ex_le K H.card3 H.two
  have mem0 : ∀ {p}, ¬ isW w₁ w₂ w₃ p → (p ∈ M₀ ∪ {w₁, w₂} ↔ p ∈ M₀) := fun {p} h => by
    simp only [mem_union, mem_insert, mem_singleton]; unfold isW at h; tauto
  have mem1 : ∀ {p}, ¬ isW w₁ w₂ w₃ p → (p ∈ M₁ ∪ {w₁, w₃} ↔ p ∈ M₁) := fun {p} h => by
    simp only [mem_union, mem_insert, mem_singleton]; unfold isW at h; tauto
  have jw : ∀ p, p ∈ (M₀ ∪ {w₁, w₂}) ∩ (M₁ ∪ {w₁, w₃}) → p = w₁ ∨ p ∈ M₀ ∩ M₁ := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hp
    by_cases h : isW w₁ w₂ w₃ p
    · left
      rcases h with h | rfl | rfl
      · exact h
      · simp only [mem_union, mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2 | h2
        exacts [absurd h2 (K.off _ (by simp)).2.2.1, h2, absurd h2 K.n23]
      · simp only [mem_union, mem_insert, mem_singleton] at h1
        rcases h1 with h1 | h1 | h1
        exacts [absurd h1 (K.off _ (by simp)).2.1, h1, absurd h1.symm K.n23]
    · exact Or.inr (mem_inter.2 ⟨(mem0 h).1 h1, (mem1 h).1 h2⟩)
  have p0 := wC K H.h0
  have p1 := wC K H.h1
  refine ⟨H.card3, H.deg, H.two, H.h0, H.h1, H.h01, H.C4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h85, h18, hQ⟩
  · rw [fb_old K p0]; exact H.fC
  · intro p hp
    have h := wC K hp
    rw [mem0 h, mem1 h]; exact H.dis p hp
  · intro v
    have hb : ∃ p, bgm K p = v := by
      obtain ⟨p, hp⟩ := H.surj v.1
      have : ¬ (p = w₂ ∨ p = w₃) := by
        rintro (h | h)
        exacts [v.2.1 (by rw [← hp, h]), v.2.2 (by rw [← hp, h])]
      exact ⟨p, Subtype.ext (by unfold bgm; rw [dif_neg this]; exact hp)⟩
    obtain ⟨p, rfl⟩ := hb
    by_cases hw : isW w₁ w₂ w₃ p
    · right; left
      have : bgm K p = bgm K w₁ := (bgm_iff K).2 (Or.inr ⟨hw, Or.inl rfl⟩)
      rw [this]
      have k2 : w₂ ∉ M₁ ∪ {w₁, w₃} := by
        simp only [mem_union, mem_insert, mem_singleton, not_or]
        exact ⟨(K.off w₂ (by simp)).2.2.1, K.n12.symm, K.n23⟩
      have k3 : w₃ ∉ M₀ ∪ {w₁, w₂} := by
        simp only [mem_union, mem_insert, mem_singleton, not_or]
        exact ⟨(K.off w₃ (by simp)).2.1, K.n13.symm, K.n23.symm⟩
      exact ⟨w₁, w₂, w₃, by simp, by simp, by simp, k2, by simp, k3, fb_new K⟩
    · have hf := fb_old K hw
      have al : ∀ x ∈ fb bag (bag p), ¬ isW w₁ w₂ w₃ x := fun x hx h => by
        have := (K.off x h).2.2.2.1 p (mem_fb.1 hx).symm
        exact hw (this ▸ h)
      rcases H.ty (bag p) with h | ⟨y, x, x', a1, a2, a3, a4, a5, a6, e⟩ | ⟨x, x', a1, a2, a3, a4, a5, e, a6⟩ |
        ⟨x, x', a1, a2, a3, a4, a5, e, a6⟩ | ⟨x, a1, a2, e⟩
      · exact Or.inl ((bgm_iff K).2 (Or.inl h))
      · have h1 := al y (by rw [e]; simp); have h2 := al x (by rw [e]; simp); have h3 := al x' (by rw [e]; simp)
        refine Or.inr (Or.inl ⟨y, x, x', (mem0 h1).2 a1, (mem1 h1).2 a2, (mem0 h2).2 a3, fun h => a4 ((mem1 h2).1 h), (mem1 h3).2 a5,
          fun h => a6 ((mem0 h3).1 h), by rw [hf, e]⟩)
      · have h2 := al x (by rw [e]; simp); have h3 := al x' (by rw [e]; simp)
        refine Or.inr (Or.inr (Or.inl ⟨x, x', a1, (mem0 h2).2 a2, fun h => a3 ((mem1 h2).1 h), (mem0 h3).2 a4,
          fun h => a5 ((mem1 h3).1 h), by rw [hf, e], fun X => ?_⟩))
        have := a6 X; omega
      · have h2 := al x (by rw [e]; simp); have h3 := al x' (by rw [e]; simp)
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x', a1, (mem1 h2).2 a2, fun h => a3 ((mem0 h2).1 h), (mem1 h3).2 a4,
          fun h => a5 ((mem0 h3).1 h), by rw [hf, e], fun X => ?_⟩)))
        have := a6 X; omega
      · have h2 := al x (by rw [e]; simp)
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, fun h => a1 ((mem0 h2).1 h), fun h => a2 ((mem1 h2).1 h), by rw [hf, e]⟩)))
  · have h1 : (M₀ ∪ {w₁, w₂}) ∩ (M₁ ∪ {w₁, w₃}) ⊆ insert w₁ (M₀ ∩ M₁) := fun p hp => mem_insert.2 (jw p hp)
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    have := H.cJ
    omega
  · exact nr_new H K hL hB (Or.inr (Or.inl rfl)) H.nr₀ fun p h => (K.off p h).2.2.2.2.1
  · exact nr_new H K hL hB (Or.inr (Or.inr rfl)) H.nr₁ fun p h => (K.off p h).2.2.2.2.2
  · intro p hp
    rcases jw p hp with h | h
    · have := uln_new H K h; omega
    · have h1 := uln_le_old K ((M₀ ∪ {w₁, w₂}) ∪ (M₁ ∪ {w₁, w₃})) p
      rw [union_union_union_comm] at h1 ⊢
      have h2 := uln_union (tr := tr) (bag := bag) (M₀ ∪ M₁) ({w₁, w₂} ∪ {w₁, w₃}) p
      have h3 := uln_le (tr := tr) (bag := bag) ({w₁, w₂} ∪ {w₁, w₃}) p
      have h4 := lnk_three H K p
      have h5 := H.uJ p h
      omega
  · intro p hp hp'
    by_cases h : isW w₁ w₂ w₃ p
    · have key : ∀ w, w ≠ w₁ → isW w₁ w₂ w₃ w → 2 ≤ (univ.filter fun t => w ∈ tr t ∧ w₁ ∈ tr t).card → 2 ≤ mates tr (bgm K) w :=
        fun w hne hw h2 => h2.trans (card_le_card fun t ht => by
          obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
          exact mem_filter.2 ⟨mem_At.2 h1, w₁, h2, hne.symm, (bgm_iff K).2 (Or.inr ⟨Or.inl rfl, hw⟩)⟩)
      rcases h with rfl | rfl | rfl
      · exact absurd (by simp) hp'
      · exact key _ K.n12.symm (Or.inr (Or.inl rfl)) K.two₂
      · exact key _ K.n13.symm (Or.inr (Or.inr rfl)) K.two₃
    · have h1 : p ∈ M₀ ∪ M₁ := by
        rcases mem_union.1 hp with hp | hp
        exacts [mem_union_left _ ((mem0 h).1 hp), mem_union_right _ ((mem1 h).1 hp)]
      refine (H.mt p h1 fun h' => hp' ?_).trans (mates_ge K p)
      obtain ⟨h2, h3⟩ := mem_inter.1 h'
      exact mem_inter.2 ⟨(mem0 h).2 h2, (mem1 h).2 h3⟩
  · intro p
    have := ovr_le' K p
    have := e1 p
    have := H.ov p
    omega
  · have h1 : ∑ p ∈ Cᶜ, ovr tr (bgm K) p ≤ ∑ p ∈ Cᶜ, ovr tr bag p + ∑ p ∈ Cᶜ, (ex tr w₁ w₂ w₃ p).card := by
      rw [← sum_add_distrib]; exact sum_le_sum fun p _ => ovr_le' K p
    have h2 := ex_sum K H.card3 H.two Cᶜ
    have h3 := H.tot
    omega
  · have := un_le'' K p0
    have := e1 P₀
    have := H.pole₀
    omega
  · have := un_le'' K p1
    have := e1 P₁
    have := H.pole₁
    omega
  · have := un_ge' K P₀
    have := un_ge' K P₁
    omega
  · intro p hp h0 h1
    have h2 := lnk_union (tr := tr) (M₀ ∪ M₁) ({w₁, w₂} ∪ {w₁, w₃}) p
    have h4 := lnk_three H K p
    have h5 := H.low p hp h0 h1
    rw [union_union_union_comm]
    omega
  · omega
  · intro k A h1 h2 h3 h4
    exact (H.cut k A h1 (by omega) h3 h4).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

set_option maxHeartbeats 800000 in
/-- **The conditions of the count for small `m`.** -/
theorem merged_tiny {W : ℕ} (hp : M₀.card + M₁.card + 4 ≤ 2 * (un tr bag P₀ + un tr bag P₁)) (hc : M₀.card + M₁.card + 10 ≤ 2 * m)
    (eM : M₀.card = M₁.card)
    (pr₂ : ∀ p q t, p ∈ tr t → q ∈ tr t → p ≠ q → ∀ X, lnk tr X p + lnk tr X q ≤ 2 * X.card + 2 * L)
    (ho₀ : 2 * un tr bag P₀ + 12 ≤ M₀.card + 4 * C.card + 4 * L) (ho₁ : 2 * un tr bag P₁ + 12 ≤ M₁.card + 4 * C.card + 4 * L)
    (co : ∀ p q t, p ∈ tr t → q ∈ tr t → p ≠ q → ∀ X : Finset P, (X.filter fun x => (∃ t, p ∈ tr t ∧ x ∈ tr t ∧ x ≠ p) ∧
      ∃ t, q ∈ tr t ∧ x ∈ tr t ∧ x ≠ q).card ≤ L)
    (adj : ∃ t, P₀ ∈ tr t ∧ P₁ ∈ tr t) (hok : ReflTiny.Ok m L' W) :
    ReflTiny.Sy tr (bgm K) C (M₀ ∪ {w₁, w₂}) (M₁ ∪ {w₁, w₃}) P₀ P₁ m L' W := by
  have c0 := c_ins H K (w := w₂) (Or.inr (Or.inl rfl)) K.n12 fun p => wM₀ K
  have c1 := c_ins H K (w := w₃) (Or.inr (Or.inr rfl)) K.n13 fun p => wM₁ K
  have e1 := ex_le K H.card3 H.two
  have mem0 : ∀ {p}, ¬ isW w₁ w₂ w₃ p → (p ∈ M₀ ∪ {w₁, w₂} ↔ p ∈ M₀) := fun {p} h => by
    simp only [mem_union, mem_insert, mem_singleton]; unfold isW at h; tauto
  have mem1 : ∀ {p}, ¬ isW w₁ w₂ w₃ p → (p ∈ M₁ ∪ {w₁, w₃} ↔ p ∈ M₁) := fun {p} h => by
    simp only [mem_union, mem_insert, mem_singleton]; unfold isW at h; tauto
  have jw : ∀ p, p ∈ (M₀ ∪ {w₁, w₂}) ∩ (M₁ ∪ {w₁, w₃}) → p = w₁ ∨ p ∈ M₀ ∩ M₁ := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hp
    by_cases h : isW w₁ w₂ w₃ p
    · left
      rcases h with h | rfl | rfl
      · exact h
      · simp only [mem_union, mem_insert, mem_singleton] at h2
        rcases h2 with h2 | h2 | h2
        exacts [absurd h2 (K.off _ (by simp)).2.2.1, h2, absurd h2 K.n23]
      · simp only [mem_union, mem_insert, mem_singleton] at h1
        rcases h1 with h1 | h1 | h1
        exacts [absurd h1 (K.off _ (by simp)).2.1, h1, absurd h1.symm K.n23]
    · exact Or.inr (mem_inter.2 ⟨(mem0 h).1 h1, (mem1 h).1 h2⟩)
  have p0 := wC K H.h0
  have p1 := wC K H.h1
  have pairs : ∀ p q, p ∉ C → ¬ (p ∈ M₀ ∧ p ∈ M₁) → ¬ (q ∈ M₀ ∧ q ∈ M₁) → (p ∈ M₀ ↔ q ∈ M₀) → p ≠ q → bag p = bag q →
      ∀ X, lnk tr X p + lnk tr X q ≤ 2 * X.card + 2 * L := by
    intro p q hpC hp hq hpq hne e X
    have mp : p ∈ fb bag (bag p) := mem_fb.2 rfl
    have mq : q ∈ fb bag (bag p) := mem_fb.2 e.symm
    have two : ∀ x x', fb bag (bag p) = {x, x'} → (∀ X, lnk tr X x + lnk tr X x' ≤ 2 * X.card + 2 * L) →
        lnk tr X p + lnk tr X q ≤ 2 * X.card + 2 * L := by
      intro x x' e h
      rw [e] at mp mq
      simp only [mem_insert, mem_singleton] at mp mq
      have h1 := h X
      rcases mp with rfl | rfl <;> rcases mq with rfl | rfl
      exacts [absurd rfl hne, h1, by omega, absurd rfl hne]
    rcases H.ty (bag p) with h | ⟨y, x, x', a1, a2, a3, a4, a5, a6, e⟩ | ⟨x, x', a1, a2, a3, a4, a5, e, a6⟩ |
        ⟨x, x', a1, a2, a3, a4, a5, e, a6⟩ | ⟨x, a1, a2, e⟩
    · have := mem_fb.2 h
      rw [H.fC] at this; exact absurd this hpC
    · rw [e] at mp mq
      simp only [mem_insert, mem_singleton] at mp mq
      rcases mp with rfl | rfl | rfl <;> rcases mq with rfl | rfl | rfl <;> tauto
    · exact two _ _ e a6
    · exact two _ _ e a6
    · rw [e] at mp mq
      simp only [mem_singleton] at mp mq
      exact absurd (mp.trans mq.symm) hne
  have mate : ∀ p q, p ≠ q → bgm K p = bgm K q → ¬ (isW w₁ w₂ w₃ p ∧ isW w₁ w₂ w₃ q) →
      bag p = bag q ∧ ¬ isW w₁ w₂ w₃ p ∧ ¬ isW w₁ w₂ w₃ q := fun p q hne e hn => by
    have h := ((bgm_iff K).1 e).resolve_right hn
    exact ⟨h, fun h' => hne ((K.off p h').2.2.2.1 q h.symm).symm, fun h' => hne ((K.off q h').2.2.2.1 p h)⟩
  have unr : ∀ (M : Finset P) (w : P), isW w₁ w₂ w₃ w → (∀ p ∈ M, lnk tr M p ≤ 2 * L) →
      (∀ p, isW w₁ w₂ w₃ p → lnk tr M p ≤ B) → ∀ p ∈ M ∪ {w₁, w}, uln tr (bgm K) (M ∪ {w₁, w}) p + 2 ≤ 2 * L' := by
    intro M w hw h h' p hp
    by_cases hpw : isW w₁ w₂ w₃ p
    · have h1 : uln tr (bgm K) (M ∪ {w₁, w}) p ≤ uln tr (bgm K) M p := uln_mono fun q hq hne => by
        rcases mem_union.1 hq with hq | hq
        · exact hq
        · refine absurd ((bgm_iff K).2 (Or.inr ⟨?_, hpw⟩)) hne
          simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          exacts [Or.inl rfl, hw]
      have h2 := uln_le (tr := tr) (bag := bgm K) M p
      have := h' p hpw; omega
    · have hpM : p ∈ M := by
        rcases mem_union.1 hp with hp | hp
        · exact hp
        · simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl
          exacts [absurd (Or.inl rfl) hpw, absurd hw hpw]
      have h1 := uln_le (tr := tr) (bag := bgm K) (M ∪ {w₁, w}) p
      have h2 := lnk_union (tr := tr) M {w₁, w} p
      have h3 := lnk_two H K w₁ w p
      have := h p hpM; omega
  refine ⟨H.card3, H.deg, H.two, H.h0, H.h1, H.h01, H.C4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, adj, hok⟩
  · rw [fb_old K p0]; exact H.fC
  · intro p hp
    have h := wC K hp
    rw [mem0 h, mem1 h]; exact H.dis p hp
  · intro v
    have hb : ∃ p, bgm K p = v := by
      obtain ⟨p, hp⟩ := H.surj v.1
      have : ¬ (p = w₂ ∨ p = w₃) := by
        rintro (h | h)
        exacts [v.2.1 (by rw [← hp, h]), v.2.2 (by rw [← hp, h])]
      exact ⟨p, Subtype.ext (by unfold bgm; rw [dif_neg this]; exact hp)⟩
    obtain ⟨p, rfl⟩ := hb
    by_cases hw : isW w₁ w₂ w₃ p
    · right; left
      have : bgm K p = bgm K w₁ := (bgm_iff K).2 (Or.inr ⟨hw, Or.inl rfl⟩)
      rw [this]
      have k2 : w₂ ∉ M₁ ∪ {w₁, w₃} := by
        simp only [mem_union, mem_insert, mem_singleton, not_or]
        exact ⟨(K.off w₂ (by simp)).2.2.1, K.n12.symm, K.n23⟩
      have k3 : w₃ ∉ M₀ ∪ {w₁, w₂} := by
        simp only [mem_union, mem_insert, mem_singleton, not_or]
        exact ⟨(K.off w₃ (by simp)).2.1, K.n13.symm, K.n23.symm⟩
      exact ⟨w₁, w₂, w₃, by simp, by simp, by simp, k2, by simp, k3, fb_new K⟩
    · have hf := fb_old K hw
      have al : ∀ x ∈ fb bag (bag p), ¬ isW w₁ w₂ w₃ x := fun x hx h => by
        have := (K.off x h).2.2.2.1 p (mem_fb.1 hx).symm
        exact hw (this ▸ h)
      rcases H.ty (bag p) with h | ⟨y, x, x', a1, a2, a3, a4, a5, a6, e⟩ | ⟨x, x', a1, a2, a3, a4, a5, e, a6⟩ |
        ⟨x, x', a1, a2, a3, a4, a5, e, a6⟩ | ⟨x, a1, a2, e⟩
      · exact Or.inl ((bgm_iff K).2 (Or.inl h))
      · have h1 := al y (by rw [e]; simp); have h2 := al x (by rw [e]; simp); have h3 := al x' (by rw [e]; simp)
        refine Or.inr (Or.inl ⟨y, x, x', (mem0 h1).2 a1, (mem1 h1).2 a2, (mem0 h2).2 a3, fun h => a4 ((mem1 h2).1 h), (mem1 h3).2 a5,
          fun h => a6 ((mem0 h3).1 h), by rw [hf, e]⟩)
      · have h2 := al x (by rw [e]; simp); have h3 := al x' (by rw [e]; simp)
        refine Or.inr (Or.inr (Or.inl ⟨x, x', a1, (mem0 h2).2 a2, fun h => a3 ((mem1 h2).1 h), (mem0 h3).2 a4,
          fun h => a5 ((mem1 h3).1 h), by rw [hf, e], fun X => ?_⟩))
        have := a6 X; omega
      · have h2 := al x (by rw [e]; simp); have h3 := al x' (by rw [e]; simp)
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨x, x', a1, (mem1 h2).2 a2, fun h => a3 ((mem0 h2).1 h), (mem1 h3).2 a4,
          fun h => a5 ((mem0 h3).1 h), by rw [hf, e], fun X => ?_⟩)))
        have := a6 X; omega
      · have h2 := al x (by rw [e]; simp)
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, fun h => a1 ((mem0 h2).1 h), fun h => a2 ((mem1 h2).1 h), by rw [hf, e]⟩)))
  · have h1 : (M₀ ∪ {w₁, w₂}) ∩ (M₁ ∪ {w₁, w₃}) ⊆ insert w₁ (M₀ ∩ M₁) := fun p hp => mem_insert.2 (jw p hp)
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    have := H.cJ
    omega
  · exact unr M₀ w₂ (Or.inr (Or.inl rfl)) H.nr₀ fun p h => (K.off p h).2.2.2.2.1
  · exact unr M₁ w₃ (Or.inr (Or.inr rfl)) H.nr₁ fun p h => (K.off p h).2.2.2.2.2
  · intro p q h1 h2 h3 h4 hne e X _
    have hn : ¬ (isW w₁ w₂ w₃ p ∧ isW w₁ w₂ w₃ q) := by
      have key : ∀ p, isW w₁ w₂ w₃ p → p ∈ M₀ ∪ {w₁, w₂} → p ∉ M₁ ∪ {w₁, w₃} → p = w₂ := by
        rintro p (rfl | rfl | rfl) _ h
        exacts [absurd (by simp) h, rfl, absurd (by simp) h]
      rintro ⟨n1, n2⟩; exact hne ((key p n1 h1 h2).trans (key q n2 h3 h4).symm)
    obtain ⟨e', n1, n2⟩ := mate p q hne e hn
    rw [mem0 n1] at h1; rw [mem1 n1] at h2; rw [mem0 n2] at h3; rw [mem1 n2] at h4
    have := pairs p q (fun h => (H.dis p h).1 h1) (fun h => h2 h.2) (fun h => h4 h.2) (iff_of_true h1 h3) hne e' X
    omega
  · intro p q h1 h2 h3 h4 hne e X _
    have hn : ¬ (isW w₁ w₂ w₃ p ∧ isW w₁ w₂ w₃ q) := by
      have key : ∀ p, isW w₁ w₂ w₃ p → p ∈ M₁ ∪ {w₁, w₃} → p ∉ M₀ ∪ {w₁, w₂} → p = w₃ := by
        rintro p (rfl | rfl | rfl) _ h
        exacts [absurd (by simp) h, absurd (by simp) h, rfl]
      rintro ⟨n1, n2⟩; exact hne ((key p n1 h1 h2).trans (key q n2 h3 h4).symm)
    obtain ⟨e', n1, n2⟩ := mate p q hne e hn
    rw [mem1 n1] at h1; rw [mem0 n1] at h2; rw [mem1 n2] at h3; rw [mem0 n2] at h4
    have := pairs p q (fun h => (H.dis p h).2 h1) (fun h => h2 h.1) (fun h => h4 h.1) (iff_of_false h2 h4) hne e' X
    omega
  · intro p q t h1 h2 h3 X
    have := pr₂ p q t h1 h2 h3 X; omega
  · intro p hp
    rcases jw p hp with h | h
    · have := uln_new H K h; omega
    · have h1 := uln_le_old K ((M₀ ∪ {w₁, w₂}) ∪ (M₁ ∪ {w₁, w₃})) p
      rw [union_union_union_comm] at h1 ⊢
      have h2 := uln_union (tr := tr) (bag := bag) (M₀ ∪ M₁) ({w₁, w₂} ∪ {w₁, w₃}) p
      have h3 := uln_le (tr := tr) (bag := bag) ({w₁, w₂} ∪ {w₁, w₃}) p
      have h4 := lnk_three H K p
      have h5 := H.uJ p h
      omega
  · intro p hp hp'
    by_cases h : isW w₁ w₂ w₃ p
    · have key : ∀ w, w ≠ w₁ → isW w₁ w₂ w₃ w → 2 ≤ (univ.filter fun t => w ∈ tr t ∧ w₁ ∈ tr t).card → 2 ≤ mates tr (bgm K) w :=
        fun w hne hw h2 => h2.trans (card_le_card fun t ht => by
          obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
          exact mem_filter.2 ⟨mem_At.2 h1, w₁, h2, hne.symm, (bgm_iff K).2 (Or.inr ⟨Or.inl rfl, hw⟩)⟩)
      rcases h with rfl | rfl | rfl
      · exact absurd (by simp) hp'
      · exact key _ K.n12.symm (Or.inr (Or.inl rfl)) K.two₂
      · exact key _ K.n13.symm (Or.inr (Or.inr rfl)) K.two₃
    · have h1 : p ∈ M₀ ∪ M₁ := by
        rcases mem_union.1 hp with hp | hp
        exacts [mem_union_left _ ((mem0 h).1 hp), mem_union_right _ ((mem1 h).1 hp)]
      refine (H.mt p h1 fun h' => hp' ?_).trans (mates_ge K p)
      obtain ⟨h2, h3⟩ := mem_inter.1 h'
      exact mem_inter.2 ⟨(mem0 h).2 h2, (mem1 h).2 h3⟩
  · intro p
    have := ovr_le' K p
    have := e1 p
    have := H.ov p
    omega
  · have h1 : ∑ p ∈ Cᶜ, ovr tr (bgm K) p ≤ ∑ p ∈ Cᶜ, ovr tr bag p + ∑ p ∈ Cᶜ, (ex tr w₁ w₂ w₃ p).card := by
      rw [← sum_add_distrib]; exact sum_le_sum fun p _ => ovr_le' K p
    have h2 := ex_sum K H.card3 H.two Cᶜ
    have h3 := H.tot
    omega
  · omega
  · have := un_le'' K p0
    have := e1 P₀
    have := card_pos.2 ⟨_, H.h0⟩
    omega
  · have := un_le'' K p1
    have := e1 P₁
    have := card_pos.2 ⟨_, H.h0⟩
    omega
  · have := un_ge' K P₀
    have := un_ge' K P₁
    omega
  · intro p hp h0 h1
    have h2 := lnk_union (tr := tr) (M₀ ∪ M₁) ({w₁, w₂} ∪ {w₁, w₃}) p
    have h4 := lnk_three H K p
    have h5 := H.low p hp h0 h1
    rw [union_union_union_comm]
    omega
  · omega
  · intro k A h1 h2 h3 h4
    exact (H.cut k A h1 (by omega) h3 h4).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  · intro p q t h1 h2 h3 X
    have := co p q t h1 h2 h3 X; omega

end

end ReflReduce
