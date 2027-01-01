import ReflFine.Count
import ReflTiny.Count

/-! Merging the three bags of one line: a tree that contains a given line. -/

namespace ReflReduce

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open Classical
open ReflFine (fb mem_fb uln uln_mono uln_le uln_union TJ TW TS)

attribute [-instance] Subtype.instDecidableEq

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]

/-- Three points on a line `t₀`, each alone in its bag, off `C`, `M₀`, `M₁`, with few lines to `M₀` and `M₁`. -/
structure Tri (tr : T → Finset P) (bag : P → V) (C M₀ M₁ : Finset P) (t₀ : T) (w₁ w₂ w₃ : P) (B : ℕ) : Prop where
  n12 : w₁ ≠ w₂
  n13 : w₁ ≠ w₃
  n23 : w₂ ≠ w₃
  tr₀ : tr t₀ = {w₁, w₂, w₃}
  off : ∀ w, w = w₁ ∨ w = w₂ ∨ w = w₃ → w ∉ C ∧ w ∉ M₀ ∧ w ∉ M₁ ∧ (∀ q, bag q = bag w → q = w) ∧
    lnk tr M₀ w ≤ B ∧ lnk tr M₁ w ≤ B
  two₂ : 2 ≤ (univ.filter fun t => w₂ ∈ tr t ∧ w₁ ∈ tr t).card
  two₃ : 2 ≤ (univ.filter fun t => w₃ ∈ tr t ∧ w₁ ∈ tr t).card

/-- the bags without two of them -/
abbrev Vm (bag : P → V) (w₂ w₃ : P) : Type u := {v : V // v ≠ bag w₂ ∧ v ≠ bag w₃}

section
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {t₀ : T} {w₁ w₂ w₃ : P} {B : ℕ}
variable (K : Tri tr bag C M₀ M₁ t₀ w₁ w₂ w₃ B)

/-- the merged bags -/
noncomputable def bgm (K : Tri tr bag C M₀ M₁ t₀ w₁ w₂ w₃ B) (p : P) : Vm bag w₂ w₃ :=
  if h : p = w₂ ∨ p = w₃ then ⟨bag w₁, fun e => K.n12 ((K.off w₂ (by simp)).2.2.2.1 _ e), fun e => K.n13 ((K.off w₃ (by simp)).2.2.2.1 _ e)⟩
  else ⟨bag p, fun e => h (Or.inl ((K.off w₂ (by simp)).2.2.2.1 _ e)), fun e => h (Or.inr ((K.off w₃ (by simp)).2.2.2.1 _ e))⟩

include K

/-- one of the three points -/
abbrev isW (w₁ w₂ w₃ : P) (p : P) : Prop := p = w₁ ∨ p = w₂ ∨ p = w₃

lemma bgm_iff {p q : P} : bgm K p = bgm K q ↔ bag p = bag q ∨ (isW w₁ w₂ w₃ p ∧ isW w₁ w₂ w₃ q) := by
  have e1 := (K.off w₁ (by simp)).2.2.2.1
  have key : ∀ p, (bgm K p).1 = bag p ∧ ¬ (p = w₂ ∨ p = w₃) ∨ (bgm K p).1 = bag w₁ ∧ (p = w₂ ∨ p = w₃) := fun p => by
    unfold bgm
    by_cases h : p = w₂ ∨ p = w₃
    · rw [dif_pos h]; exact Or.inr ⟨rfl, h⟩
    · rw [dif_neg h]; exact Or.inl ⟨rfl, h⟩
  rw [Subtype.ext_iff]
  constructor
  · intro h
    rcases key p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key q with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] at h
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl (e1 _ h), Or.inr h4⟩
    · exact Or.inr ⟨Or.inr h2, Or.inl (e1 _ h.symm)⟩
    · exact Or.inr ⟨Or.inr h2, Or.inr h4⟩
  · rintro (h | ⟨h, h'⟩)
    · have al : ∀ {p q}, bag p = bag q → (p = w₂ ∨ p = w₃) → q = p := fun {p q} h h2 =>
        (K.off p (Or.inr h2)).2.2.2.1 q h.symm
      rcases key p with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases key q with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [h1, h3, h]
        · exact absurd (al h.symm h4 ▸ h4) h2
      · rw [al h h2]
    · have : ∀ {p}, isW w₁ w₂ w₃ p → (bgm K p).1 = bag w₁ := fun {p} h => by
        rcases key p with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h.resolve_right h2]
        · exact h1
      rw [this h, this h']

lemma wC {p : P} (h : p ∈ C) : ¬ isW w₁ w₂ w₃ p := fun h' => (K.off p h').1 h
lemma wM₀ {p : P} (h : p ∈ M₀) : ¬ isW w₁ w₂ w₃ p := fun h' => (K.off p h').2.1 h
lemma wM₁ {p : P} (h : p ∈ M₁) : ¬ isW w₁ w₂ w₃ p := fun h' => (K.off p h').2.2.1 h

lemma us_old {t : T} (h : Us tr (bgm K) t) : Us tr bag t := fun p hp q hq e => h p hp q hq ((bgm_iff K).2 (Or.inl e))

/-- the lines at `p` with two of the three points, if `p` is none of them -/
noncomputable def ex (tr : T → Finset P) (w₁ w₂ w₃ p : P) : Finset T :=
  (At tr p).filter fun t => ¬ isW w₁ w₂ w₃ p ∧ ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧ isW w₁ w₂ w₃ q ∧ isW w₁ w₂ w₃ q'

lemma ex_sum (h3 : ∀ t, (tr t).card = 3) (two : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2) (X : Finset P) :
    ∑ p ∈ X, (ex tr w₁ w₂ w₃ p).card ≤ 6 := by
  set 𝓛 : Finset T := univ.filter fun t => ∃ q ∈ tr t, ∃ q' ∈ tr t, q ≠ q' ∧ isW w₁ w₂ w₃ q ∧ isW w₁ w₂ w₃ q' with h𝓛
  have h1 : 𝓛 ⊆ ((univ.filter fun t => w₁ ∈ tr t ∧ w₂ ∈ tr t) ∪ (univ.filter fun t => w₁ ∈ tr t ∧ w₃ ∈ tr t)) ∪
      univ.filter fun t => w₂ ∈ tr t ∧ w₃ ∈ tr t := by
    intro t ht
    obtain ⟨-, q, hq, q', hq', hne, hw, hw'⟩ := mem_filter.1 ht
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;> tauto
  have h2 : 𝓛.card ≤ 6 := by
    have a1 := card_union_le ((univ.filter fun t => w₁ ∈ tr t ∧ w₂ ∈ tr t) ∪ (univ.filter fun t => w₁ ∈ tr t ∧ w₃ ∈ tr t))
      (univ.filter fun t => w₂ ∈ tr t ∧ w₃ ∈ tr t)
    have a2 := card_union_le (univ.filter fun t => w₁ ∈ tr t ∧ w₂ ∈ tr t) (univ.filter fun t => w₁ ∈ tr t ∧ w₃ ∈ tr t)
    have a3 := two _ _ K.n12
    have a4 := two _ _ K.n13
    have a5 := two _ _ K.n23
    have a6 := card_le_card h1
    omega
  refine le_trans ?_ h2
  rw [← card_biUnion]
  · refine card_le_card fun t ht => ?_
    obtain ⟨p, -, hp⟩ := mem_biUnion.1 ht
    obtain ⟨-, -, h⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_univ _, h⟩
  · intro p _ p' _ hne
    refine disjoint_left.2 fun t ht ht' => ?_
    obtain ⟨h4, h5, q, hq, q', hq', n1, hw, hw'⟩ := mem_filter.1 ht
    obtain ⟨h4', h5', -⟩ := mem_filter.1 ht'
    have k1 : p ≠ q := fun e => h5 (e ▸ hw)
    have k2 : p ≠ q' := fun e => h5 (e ▸ hw')
    have k3 : p' ≠ q := fun e => h5' (e ▸ hw)
    have k4 : p' ≠ q' := fun e => h5' (e ▸ hw')
    have h6 : ({p, p', q, q'} : Finset P).card ≤ 3 := by
      rw [← h3 t]; refine card_le_card ?_
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [mem_At.1 h4, mem_At.1 h4', hq, hq']
    rw [card_insert_of_notMem (by simp [hne, k1, k2]), card_insert_of_notMem (by simp [k3, k4]), card_pair n1] at h6
    omega

lemma ex_le (h3 : ∀ t, (tr t).card = 3) (two : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2) (p : P) :
    (ex tr w₁ w₂ w₃ p).card ≤ 6 := by
  simpa using ex_sum K h3 two {p}

lemma ovr_le' (p : P) : ovr tr (bgm K) p ≤ ovr tr bag p + (ex tr w₁ w₂ w₃ p).card := by
  refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
  obtain ⟨h1, q, hq, q', hq', hne, e, hn⟩ := mem_filter.1 ht
  have hn' : ¬ (bag q = bag p ∨ isW w₁ w₂ w₃ q ∧ isW w₁ w₂ w₃ p) := fun h => hn ((bgm_iff K).2 h)
  rcases (bgm_iff K).1 e with h | ⟨h, h'⟩
  · exact mem_union_left _ (mem_filter.2 ⟨h1, q, hq, q', hq', hne, h, fun h => hn' (Or.inl h)⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨h1, fun hp => hn' (Or.inr ⟨h, hp⟩), q, hq, q', hq', hne, h, h'⟩)

lemma un_le'' {p : P} (hp : ¬ isW w₁ w₂ w₃ p) : un tr (bgm K) p ≤ un tr bag p + (ex tr w₁ w₂ w₃ p).card := by
  refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2⟩ := mem_filter.1 ht
  unfold Us at h2; push Not at h2
  obtain ⟨q, hq, q', hq', e, hne⟩ := h2
  rcases (bgm_iff K).1 e with h | ⟨h, h'⟩
  · exact mem_union_left _ (mem_filter.2 ⟨h1, fun hu => hne (hu q hq q' hq' h)⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨h1, hp, q, hq, q', hq', hne, h, h'⟩)

lemma un_ge' (p : P) : un tr bag p ≤ un tr (bgm K) p :=
  card_le_card fun t ht => by
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, fun h => h2 (us_old K h)⟩

lemma mates_ge (p : P) : mates tr bag p ≤ mates tr (bgm K) p :=
  card_le_card fun t ht => by
    obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, q, h2, h3, (bgm_iff K).2 (Or.inl h4)⟩

lemma uln_le_old (X : Finset P) (p : P) : uln tr (bgm K) X p ≤ uln tr bag X p :=
  card_le_card fun t ht => by
    obtain ⟨h1, hu, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, us_old K hu, h2⟩

lemma fb_old {p : P} (hp : ¬ isW w₁ w₂ w₃ p) : fb (bgm K) (bgm K p) = fb bag (bag p) := by
  ext q; rw [mem_fb, mem_fb, bgm_iff K]; tauto

lemma fb_new : fb (bgm K) (bgm K w₁) = {w₁, w₂, w₃} := by
  ext q; rw [mem_fb, bgm_iff K]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl ((K.off w₁ (by simp)).2.2.2.1 _ h)
    · exact h
  · exact fun h => Or.inr ⟨h, Or.inl rfl⟩

/-- **From a forest of the merged bags to a tree with the line `t₀`.** -/
theorem tree_of_merged {S : Finset (TU tr (bgm K))} (hS : IsForest (ta tr (bgm K)) S)
    (hc : 2 * S.card + 1 = Fintype.card (Vm bag w₂ w₃)) (hsu : Function.Surjective bag) :
    ∃ S' : Finset T, (∀ t ∈ S', Us tr bag t) ∧ t₀ ∈ S' ∧ 2 * S'.card + 1 = Fintype.card V ∧
      ∀ R : Setoid V, (∀ t ∈ S', ∀ p ∈ tr t, ∀ q ∈ tr t, R (bag p) (bag q)) → ∀ x y, R x y := by
  have al := fun w h => (K.off w h).2.2.2.1
  have h0 : ∀ t ∈ S, t.1 ≠ t₀ := fun t _ h => by
    have := t.2
    rw [h] at this
    exact K.n12 (this w₁ (by rw [K.tr₀]; simp) w₂ (by rw [K.tr₀]; simp) ((bgm_iff K).2 (Or.inr ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)))
  have cV : Fintype.card (Vm bag w₂ w₃) + 2 = Fintype.card V := by
    have h1 : Fintype.card (Vm bag w₂ w₃) = (univ \ {bag w₂, bag w₃}).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    have h2 := card_sdiff_add_card_eq_card (subset_univ ({bag w₂, bag w₃} : Finset V))
    rw [card_pair (fun h => K.n23 (al w₃ (by simp) _ h)), card_univ] at h2
    omega
  refine ⟨insert t₀ (S.image Subtype.val), ?_, mem_insert_self _ _, ?_, fun R hR => ?_⟩
  · intro t ht
    rcases mem_insert.1 ht with rfl | ht
    · intro p hp q hq e
      rw [K.tr₀] at hp hq
      simp only [mem_insert, mem_singleton] at hp hq
      exact al q hq _ e
    · obtain ⟨t, -, rfl⟩ := mem_image.1 ht
      exact us_old K t.2
  · rw [card_insert_of_notMem (fun h => by obtain ⟨t, ht, e⟩ := mem_image.1 h; exact h0 t ht e),
      card_image_of_injective _ Subtype.val_injective]
    omega
  · have hW : ∀ w, isW w₁ w₂ w₃ w → R (bag w) (bag w₁) := fun w hw =>
      hR t₀ (mem_insert_self _ _) w (by rw [K.tr₀]; simpa using hw) w₁ (by rw [K.tr₀]; simp)
    have hb : ∀ p, R (bag p) (bgm K p).1 := fun p => by
      unfold bgm
      by_cases h : p = w₂ ∨ p = w₃
      · rw [dif_pos h]; exact hW p (Or.inr h)
      · rw [dif_neg h]
    have h1 : classes (joinS (ta tr (bgm K)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (ta tr (bgm K)) (S : Set _) ≤ R.comap Subtype.val := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, he, hxe, hye⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hxe
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hye
      have := hR t.1 (mem_insert_of_mem (mem_image_of_mem _ he)) p hp q hq
      exact R.trans (R.trans (R.symm (hb p)) this) (hb q)
    intro x y
    obtain ⟨p, rfl⟩ := hsu x
    obtain ⟨q, rfl⟩ := hsu y
    have h4 : R (bgm K p).1 (bgm K q).1 :=
      h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ (bgm K p)) (Quotient.mk _ (bgm K q))))
    exact R.trans (hb p) (R.trans h4 (R.symm (hb q)))

end

end ReflReduce
