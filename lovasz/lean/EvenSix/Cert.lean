import EvenSix.Data
import EvenEight.Few12

/-! Certificates over the trivial subgroup, and words that follow from relations. -/

namespace EvenSix

open EvenEight EvenEight.Cert

/-- no fact by definition is a loop at the first point -/
def noLoop (C : Cert) : Bool := C.facts.all fun f => f.2.2.2 != none || f.2.2.1 != 0

/-- The facts give a path from the first point to itself with the letters of `w`. -/
def proves (C : Cert) (l w : List ℕ) : Bool :=
  okFacts C [] C.facts && noLoop C && match walk C.facts.reverse l 0 [] with
    | none => false
    | some (i, v) => i == 0 && (v.filter fun x => x != 3) == w

variable {G : Type*} [Group G] {a b c : G} {D : Subgroup G}

section
variable (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (C : Cert)
include ha hb hc

lemma facts_sound (hr : ∀ r ∈ C.rels, ev a b c r = 1) :
    ∀ (fs acc : List Fact), okFacts C acc fs = true → (∀ f ∈ fs, f.2.2.2 ≠ none ∨ f.2.2.1 ≠ 0) →
    (∀ f ∈ acc, lt a b c f.2.1 • C.pt a b c D f.1 = C.pt a b c D f.2.2.1) →
    ∀ f ∈ fs, lt a b c f.2.1 • C.pt a b c D f.1 = C.pt a b c D f.2.2.1 := by
  intro fs
  induction fs with
  | nil => intro _ _ _ _ f hf; exact absurd hf (by simp)
  | cons f fs ih =>
    intro acc h1 h0 h2
    rw [okFacts, Bool.and_eq_true] at h1
    have h3 : lt a b c f.2.1 • C.pt a b c D f.1 = C.pt a b c D f.2.2.1 := by
      have h4 := h1.1
      have h0 := h0 f (List.mem_cons_self ..)
      unfold okFact at h4
      split at h4
      · rename_i hn
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
        rcases h4 with ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ | h5
        · exact absurd h6 (h0.resolve_left (not_not.2 hn))
        · rw [pt, pt, h5, ev_cons]; rfl
      · split at h4
        · exact absurd h4 (by simp)
        · rename_i i w hw
          rw [Bool.and_eq_true, beq_iff_eq] at h4
          have h5 := walk_sound C (lt_sq ha hb hc) h2 (C.pt a b c D f.2.2.1) _ _ _ _ _ hw (by simp)
          have h6 := isRel_sound ha hb hc hr h4.2
          rw [ev_filter, ev_cons] at h6
          rw [← h4.1, ← h5, smul_smul, h6, one_smul]
    intro f' hf'
    rcases List.mem_cons.1 hf' with rfl | hf'
    · exact h3
    · exact ih (f :: acc) h1.2 (fun f'' h => h0 f'' (List.mem_cons_of_mem _ h)) (fun f'' hf'' => by
        rcases List.mem_cons.1 hf'' with rfl | hf''
        exacts [h3, h2 _ hf'']) f' hf'

omit ha hb hc in
lemma noLoop_iff (h : noLoop C = true) : ∀ f ∈ C.facts, f.2.2.2 ≠ none ∨ f.2.2.1 ≠ 0 := by
  intro f hf
  have := List.all_eq_true.1 h f hf
  simpa [Bool.or_eq_true, bne_iff_ne] using this

/-- **A word that follows from the relations.** -/
theorem proves_sound (hr : ∀ r ∈ C.rels, ev a b c r = 1) {l w : List ℕ} (h0 : C.words.getD 0 [] = [])
    (h : proves C l w = true) : ev a b c w = 1 := by
  rw [proves, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hf := facts_sound (D := (⊥ : Subgroup G)) ha hb hc C hr C.facts [] h1 (noLoop_iff C h2) (by simp)
  split at h3
  · exact absurd h3 (by simp)
  · rename_i i v hw
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h3
    have h5 := walk_sound C (lt_sq ha hb hc) (fun f hf' => hf f (List.mem_reverse.1 hf'))
      (C.pt a b c (⊥ : Subgroup G) 0) _ _ _ _ _ hw (by simp)
    rw [h3.1, ← ev_filter, h3.2, pt, h0] at h5
    have h6 : ((ev a b c w * 1 : G) : G ⧸ (⊥ : Subgroup G)) = ((1 : G) : G ⧸ (⊥ : Subgroup G)) := h5
    have h7 := QuotientGroup.eq.1 h6.symm
    simpa using h7

/-- **The points of a certificate over the trivial subgroup are all elements.** -/
theorem cover (hgen : Subgroup.closure {a, b, c} = ⊤) [Finite G] (hr : ∀ r ∈ C.rels, ev a b c r = 1)
    (h : C.ok = true) (hl : noLoop C = true) (x : G) : ∃ i ∈ C.live, x = ev a b c (C.words.getD i []) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hf := facts_sound (D := (⊥ : Subgroup G)) ha hb hc C hr C.facts [] h1 (noLoop_iff C hl) (by simp)
  have hs : ∀ g ∈ [0, 1, 2], ∀ i ∈ C.live, ∃ j ∈ C.live,
      lt a b c g • C.pt a b c (⊥ : Subgroup G) i = C.pt a b c ⊥ j := by
    intro g hg i hi
    obtain ⟨f, h5, h6, ⟨h7, h8⟩ | ⟨h7, h8⟩⟩ := h4 i hi g hg
    · exact ⟨_, h8, by rw [← h6, ← h7]; exact hf f h5⟩
    · refine ⟨_, h8, ?_⟩
      rw [← h6, ← h7, ← hf f h5, smul_smul, lt_sq ha hb hc, one_smul]
  have hinv : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y ∧ ∀ i ∈ C.live, ∃ j ∈ C.live,
      y • C.pt a b c (⊥ : Subgroup G) i = C.pt a b c ⊥ j := by
    rintro y (rfl | rfl | rfl)
    · exact ⟨inv_eq_of_mul_eq_one_left ha, hs 0 (by simp)⟩
    · exact ⟨inv_eq_of_mul_eq_one_left hb, hs 1 (by simp)⟩
    · exact ⟨inv_eq_of_mul_eq_one_left hc, hs 2 (by simp)⟩
  have key : ∀ x ∈ Subgroup.closure ({a, b, c} : Set G), ∃ j ∈ C.live,
      ((x : G) : G ⧸ (⊥ : Subgroup G)) = C.pt a b c ⊥ j := by
    intro x hx
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨0, h3, by rw [pt, h2]; rfl⟩
    | mul_left y hy x _ ih =>
      obtain ⟨i, hi, e⟩ := ih
      obtain ⟨j, hj, e'⟩ := (hinv y hy).2 i hi
      exact ⟨j, hj, by rw [← e', ← e]; rfl⟩
    | inv_mul_cancel y hy x _ ih =>
      obtain ⟨i, hi, e⟩ := ih
      obtain ⟨j, hj, e'⟩ := (hinv y hy).2 i hi
      exact ⟨j, hj, by rw [(hinv y hy).1, ← e', ← e]; rfl⟩
  obtain ⟨j, hj, e⟩ := key x (by rw [hgen]; trivial)
  refine ⟨j, hj, ?_⟩
  have h7 := QuotientGroup.eq.1 e
  rw [Subgroup.mem_bot, inv_mul_eq_one] at h7
  exact h7

end

set_option maxRecDepth 100000 in
lemma zA_ok : proves zA gA [1, 2, 1, 2, 1, 2] = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma zB_ok : proves zB gB [1, 2, 1, 2, 1, 2] = true := by decide +kernel

/-- the points of `C` are the beginnings of the walk `w` -/
def onWalk (C : Cert) (w : List ℕ) : Bool := C.live == List.range 48 && w.length == 48 &&
  (List.range 48).all fun i => C.words.getD i [] == (w.take i).reverse

set_option maxRecDepth 100000 in
lemma qA_ok : (qA.ok && noLoop qA && onWalk qA wA.reverse) = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma qB_ok : (qB.ok && noLoop qB && onWalk qB wB.reverse) = true := by decide +kernel

end EvenSix
