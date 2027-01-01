import OddLift.Weights

/-! From weights to states: if only the constant functions respect some weights, then the weights can
be replaced by states `α` and `β`, one hexagon at a time. -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace Straight

namespace Sys

variable {E : Type*} [Fintype E] [DecidableEq E] {Y : Sys E} {F : Type*} [Field F] [CharP F 2]

/-- Only functions that are constant off `P` respect the weights. -/
def Cst (Y : Sys E) (P : E → Prop) (w : E → F × F) : Prop :=
  ∀ f : E → F, Y.Sol w (fun _ => True) f → (∀ x, P x → f x = 0) → ∀ x y, ¬ P x → ¬ P y → f x = f y

/-- The same weight on the whole of every free hexagon. -/
def WInv (Y : Sys E) (w : E → F × F) : Prop := ∀ x, Y.Fr x → w (Y.α x) = w x ∧ w (Y.β x) = w x

lemma WInv.hex {w : E → F × F} (h : Y.WInv w) {t x : E} (ht : Y.Fr t) (hx : x ∈ Y.hex t) : w x = w t := by
  have hα := Y.Frα _ ht
  have hβ := Y.Frβ _ ht
  rcases Y.mem_hex.1 hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (h _ ht).1
  · exact (h _ ht).2
  · rw [(h _ hβ).1, (h _ ht).2]
  · rw [(h _ hα).2, (h _ ht).1]
  · rw [Y.b_eq _ ht, (h _ (Y.Frβ _ hα)).1, (h _ hα).2, (h _ ht).1]

/-- Another weight on one hexagon. -/
noncomputable def wupd (Y : Sys E) (w : E → F × F) (t : E) (p : F × F) (x : E) : F × F :=
  if x ∈ Y.hex t then p else w x

lemma wupd_in {w : E → F × F} {t x : E} {p : F × F} (h : x ∈ Y.hex t) : Y.wupd w t p x = p := by
  simp [wupd, h]

lemma wupd_out {w : E → F × F} {t x : E} {p : F × F} (h : x ∉ Y.hex t) : Y.wupd w t p x = w x := by
  simp [wupd, h]

lemma winv_upd {w : E → F × F} (h : Y.WInv w) {t : E} (ht : Y.Fr t) (p : F × F) :
    Y.WInv (Y.wupd w t p) := by
  intro x hx
  constructor
  · simp only [wupd, hex_α_iff ht hx, (h x hx).1]
  · simp only [wupd, hex_β_iff ht hx, (h x hx).2]

/-- A hexagon outside of which two functions respect the weights `w`, with `α` and `β` there. Some
combination of them respects the weight `(m, l)`. -/
lemma combine {m l x y z u v k : F} (h : x * k + x * u + y * u + y * v + z * v + z * k = 0)
    (hf : ¬ (x = y ∧ y = z)) (hg : ¬ (u = v ∧ v = k)) (hml : m ≠ 0 ∨ l ≠ 0) :
    ∃ p q : F, m * (q * (k + u)) = l * (p * (y + z)) ∧ m * (q * (u + v)) = l * (p * (z + x)) ∧
      m * (q * (v + k)) = l * (p * (x + y)) ∧
      ¬ (q * (k + u) = 0 ∧ q * (u + v) = 0 ∧ p * (y + z) = 0 ∧ p * (z + x) = 0) := by
  have h2 := two_F (F := F)
  have hc : ∀ {u v : F}, u + v = 0 → u = v := fun {u v} h => by linear_combination h - v * h2
  -- the two triples of differences are proportional
  have key : (k + u) * (z + x) = (u + v) * (y + z) := by grind
  have hb : y + z ≠ 0 ∨ z + x ≠ 0 := by
    by_contra h'; rw [not_or, not_not, not_not] at h'
    have h3 := hc h'.1; have h4 := hc h'.2
    exact hf ⟨by rw [← h4, h3], h3⟩
  have ha : k + u ≠ 0 ∨ u + v ≠ 0 := by
    by_contra h'; rw [not_or, not_not, not_not] at h'
    have h3 := hc h'.1; have h4 := hc h'.2
    exact hg ⟨h4, by rw [← h4, h3]⟩
  rcases hb with hb | hb
  · have ha' : k + u ≠ 0 := by
      rcases ha with h3 | h3
      · exact h3
      · intro h4; rw [h4, zero_mul] at key
        exact (mul_ne_zero h3 hb) key.symm
    refine ⟨m * (k + u), l * (y + z), by ring, by linear_combination (-(m * l)) * key, by grind, ?_⟩
    rintro ⟨h3, -, h5, -⟩
    rcases hml with h6 | h6
    · exact mul_ne_zero (mul_ne_zero h6 ha') hb h5
    · exact mul_ne_zero (mul_ne_zero h6 hb) ha' h3
  · have ha' : u + v ≠ 0 := by
      rcases ha with h3 | h3
      · intro h4; rw [h4, zero_mul] at key
        exact (mul_ne_zero h3 hb) key
      · exact h3
    refine ⟨m * (u + v), l * (z + x), by linear_combination (m * l) * key, by ring, by grind, ?_⟩
    rintro ⟨-, h3, -, h5⟩
    rcases hml with h6 | h6
    · exact mul_ne_zero (mul_ne_zero h6 ha') hb h5
    · exact mul_ne_zero (mul_ne_zero h6 hb) ha' h3

/-- **Replacing a weight by a state.** -/
lemma replaceW {P : E → Prop} {w : E → F × F} (hP : ∀ x, Y.Fr x → ¬ P x) (hw : Y.WInv w)
    (h0 : ∀ x, Y.Fr x → w x ≠ 0) (h : Y.Cst P w) {t : E} (ht : Y.Fr t) :
    Y.Cst P (Y.wupd w t (1, 0)) ∨ Y.Cst P (Y.wupd w t (0, 1)) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  unfold Cst at hA hB
  push Not at hA hB
  obtain ⟨f, hf, fP, x1, y1, hx1, hy1, hne⟩ := hA
  obtain ⟨g, hg, gP, x2, y2, hx2, hy2, hne'⟩ := hB
  have h2 := two_F (F := F)
  have hw1 := winv_upd hw ht (1, 0)
  have hw2 := winv_upd hw ht (0, 1)
  have n0 : w t ≠ 0 := h0 t ht
  have hml : (w t).1 ≠ 0 ∨ (w t).2 ≠ 0 := by
    by_contra h; rw [not_or, not_not, not_not] at h
    exact n0 (Prod.ext h.1 h.2)
  -- the relations of `f` and `g` on the hexagon
  obtain ⟨a1, a2, a3⟩ := hf.three ht (p := (1, 0)) fun y hy => ⟨trivial, wupd_in hy⟩
  obtain ⟨b1, b2, b3⟩ := hg.three ht (p := (0, 1)) fun y hy => ⟨trivial, wupd_in hy⟩
  simp only [one_mul, zero_mul] at a1 a2 a3 b1 b2 b3
  have hc : ∀ {u v : F}, u + v = 0 → u = v := fun {u v} h => by linear_combination h - v * h2
  have a1 := hc a1
  have a2 := hc a2
  have a3 := hc a3
  have b1 := hc b1.symm
  have b2 := hc b2.symm
  have b3 := hc b3.symm
  have hpair := pairing hf hg ht fun x hx hx' => by
    have e1 : Y.wupd w t (1, 0) x = w x := wupd_out hx'
    have e2 : Y.wupd w t (0, 1) x = w x := wupd_out hx'
    exact ⟨e1 ▸ h0 x hx, trivial, trivial, by rw [e1, e2], fun y hy => hw1.hex hx hy⟩
  -- a combination that respects the weight of the hexagon respects all weights
  have ext : ∀ f' : E → F, (∀ x, P x → f' x = 0) → (∀ p : F × F, Y.Sol (Y.wupd w t p) (fun x => x ∉ Y.hex t) f') →
      (w t).1 * (f' t + f' (Y.α t)) = (w t).2 * (f' (Y.b t) + f' (Y.α (Y.β t))) →
      (w t).1 * (f' (Y.β (Y.α t)) + f' (Y.b t)) = (w t).2 * (f' (Y.β t) + f' t) →
      (w t).1 * (f' (Y.α (Y.β t)) + f' (Y.β t)) = (w t).2 * (f' (Y.α t) + f' (Y.β (Y.α t))) →
      ∀ x y, ¬ P x → ¬ P y → f' x = f' y := by
    intro f' f'P hs c1 c2 c3
    refine h f' ?_ f'P
    have hs := hs 0
    have hsum := hs.sum t ht
    refine ⟨hs.lk, hs.out, hs.sum, fun x hx _ => ?_⟩
    by_cases hx' : x ∈ Y.hex t
    · have hα := Y.Frα _ ht
      have hβ := Y.Frβ _ ht
      rw [hw.hex ht hx']
      rcases Y.mem_hex.1 hx' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact c1
      · rw [Y.αα _ ht, bα ht, αβα ht]; linear_combination c1
      · rw [bβ ht, Y.ββ _ ht]; linear_combination c3
      · have e' : Y.α (Y.β (Y.α (Y.β t))) = Y.β (Y.α t) := by rw [βαβ ht, αb ht]
        rw [Y.αα _ hβ, bαβ ht, e']; exact c3
      · have e : Y.α (Y.β (Y.β (Y.α t))) = t := by rw [Y.ββ _ hα, Y.αα _ ht]
        rw [αβα ht, bβα ht, e]; exact c2
      · rw [αb ht, Y.bb, βb ht, Y.αα _ hβ]; linear_combination c2
    · have := hs.eq x hx hx'
      rwa [wupd_out hx'] at this
  have hf' : ∀ p : F × F, Y.Sol (Y.wupd w t p) (fun x => x ∉ Y.hex t) f := fun p =>
    hf.congr fun x _ hx => ⟨trivial, by rw [wupd_out hx, wupd_out hx]⟩
  have hg' : ∀ p : F × F, Y.Sol (Y.wupd w t p) (fun x => x ∉ Y.hex t) g := fun p =>
    hg.congr fun x _ hx => ⟨trivial, by rw [wupd_out hx, wupd_out hx]⟩
  -- neither function is constant on the hexagon
  have n1 : ¬ (f t = f (Y.β (Y.α t)) ∧ f (Y.β (Y.α t)) = f (Y.α (Y.β t))) := by
    rintro ⟨e1, e2⟩
    have q1 := a1.symm
    have q2 : f (Y.β (Y.α t)) = f t := e1.symm
    have q3 : f (Y.b t) = f t := a2.symm.trans q2
    have q4 : f (Y.α (Y.β t)) = f t := e2.symm.trans q2
    have q5 : f (Y.β t) = f t := a3.symm.trans q4
    refine hne (ext f fP hf' ?_ ?_ ?_ x1 y1 hx1 hy1) <;> simp only [q1, q2, q3, q4, q5, addF, mul_zero]
  have n2 : ¬ (g (Y.α t) = g (Y.b t) ∧ g (Y.b t) = g t) := by
    rintro ⟨e1, e2⟩
    have q1 : g (Y.α t) = g t := e1.trans e2
    have q2 : g (Y.β (Y.α t)) = g t := b3.symm.trans q1
    have q4 : g (Y.α (Y.β t)) = g t := b1.symm.trans e2
    refine hne' (ext g gP hg' ?_ ?_ ?_ x2 y2 hx2 hy2) <;> simp only [q1, q2, e2, q4, b2, addF, mul_zero]
  obtain ⟨p, q, k1, k2, k3, k4⟩ := combine (m := (w t).1) (l := (w t).2) (x := f t)
    (y := f (Y.β (Y.α t))) (z := f (Y.α (Y.β t))) (u := g (Y.α t)) (v := g (Y.b t)) (k := g t)
    (by rw [← a1, ← a2, ← a3, b2, ← b3, ← b1] at hpair; linear_combination hpair) n1 n2 hml
  have key := ext (p • f + q • g) (fun x hx => by simp [fP x hx, gP x hx])
    (fun p' => (hf' p').smul p |>.add ((hg' p').smul q)) ?_ ?_ ?_
  · -- the combination is constant, which is impossible
    have hPt : ∀ {x}, x ∈ Y.hex t → ¬ P x := fun hx => hP _ (hex_Fr ht hx)
    have m0 := hPt (Y.self_mem t)
    have m1 := hPt (x := Y.α t) (by rw [mem_hex]; simp)
    have m2 := hPt (x := Y.β (Y.α t)) (by rw [mem_hex]; simp)
    have m3 := hPt (x := Y.b t) (by rw [mem_hex]; simp)
    have m4 := hPt (x := Y.α (Y.β t)) (by rw [mem_hex]; simp)
    have m5 := hPt (x := Y.β t) (by rw [mem_hex]; simp)
    have c1 := key _ _ m0 m1
    have c2 := key _ _ m2 m3
    have c3 := key _ _ m3 m4
    have c4 := key _ _ m5 m0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b2, ← b3, ← b1, ← a1, ← a2, ← a3] at c1 c2 c3 c4
    apply k4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b2, ← b3, ← b1, ← a1, ← a2, ← a3]
    grind
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b2, ← b3, ← b1, ← a1, ← a2, ← a3]
    grind
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b2, ← b3, ← b1, ← a1, ← a2, ← a3]
    grind

/-- **From weights to states.** If only the functions that are constant off `P` respect the weights, then the
same holds for some choice of `α` or `β` on every free hexagon. -/
theorem exists_state_of_weights {P : E → Prop} {w : E → F × F} (hP : ∀ x, Y.Fr x → ¬ P x)
    (hPτ : ∀ x, P (Y.τ x) ↔ P x) (hPb : ∀ x, ¬ Y.Fr x → (P (Y.b x) ↔ P x)) (hw : Y.WInv w)
    (h0 : ∀ x, Y.Fr x → w x ≠ 0) (h : Y.Cst P w) :
    ∃ st, Y.Inv st ∧ Y.OC P st ∧ ∀ x, Y.Fr x → st x ≠ 2 := by
  induction hn : (univ.filter fun x => Y.Fr x ∧ w x ≠ (1, 0) ∧ w x ≠ (0, 1)).card using
    Nat.strong_induction_on generalizing w with
  | _ n ih =>
  by_cases h1 : ∃ t, Y.Fr t ∧ w t ≠ (1, 0) ∧ w t ≠ (0, 1)
  · obtain ⟨t, ht, h2⟩ := h1
    have key : ∀ p : F × F, (p = (1, 0) ∨ p = (0, 1)) → Y.Cst P (Y.wupd w t p) →
        ∃ st, Y.Inv st ∧ Y.OC P st ∧ ∀ x, Y.Fr x → st x ≠ 2 := fun p hp hO => by
      have hp0 : p ≠ 0 := by
        rintro rfl
        rcases hp with h | h
        · exact zero_ne_one (congrArg Prod.fst h)
        · exact zero_ne_one (congrArg Prod.snd h)
      refine ih _ ?_ (winv_upd hw ht p) (fun x hx => ?_) hO rfl
      · rw [← hn]
        refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩)
        · obtain ⟨-, h3, h4⟩ := mem_filter.1 hx
          refine mem_filter.2 ⟨mem_univ _, h3, ?_⟩
          by_cases hx' : x ∈ Y.hex t
          · rw [wupd_in hx'] at h4; exact absurd hp (by tauto)
          · rwa [wupd_out hx'] at h4
        · have h3 : t ∈ univ.filter fun x => Y.Fr x ∧ w x ≠ (1, 0) ∧ w x ≠ (0, 1) :=
            mem_filter.2 ⟨mem_univ _, ht, h2⟩
          rw [← he] at h3
          have h4 := (mem_filter.1 h3).2.2
          rw [wupd_in (Y.self_mem t)] at h4
          exact absurd hp (by tauto)
      · by_cases hx' : x ∈ Y.hex t
        · rw [wupd_in hx']; exact hp0
        · rw [wupd_out hx']; exact h0 x hx
    rcases replaceW hP hw h0 h ht with h3 | h3
    · exact key _ (Or.inl rfl) h3
    · exact key _ (Or.inr rfl) h3
  · push Not at h1
    let st : E → Fin 3 := fun x => if w x = (1, 0) then 0 else 1
    have hst : Y.Inv st := fun x hx => by
      simp only [st, (hw x hx).1, (hw x hx).2, and_self]
    have hst2 : ∀ x, st x ≠ 2 := fun x => by
      simp only [st]; split_ifs <;> decide
    have hpF : ∀ x, P (Y.pair st x) ↔ P x := fun x => by
      by_cases hx : Y.Fr x
      · refine iff_of_false ?_ (hP x hx)
        rcases fin3 (st x) with h0 | h0 | h0
        · rw [pair_zero hx h0]; exact hP _ (Y.Frα _ hx)
        · rw [pair_one hx h0]; exact hP _ (Y.Frβ _ hx)
        · exact absurd h0 (hst2 x)
      · rw [pair_out hx]; exact hPb x hx
    refine ⟨st, hst, fun z zτ zp x y hx hy => ?_, fun x _ => hst2 x⟩
    have h01 : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
    have key := h (fun x => if P x then 0 else if z x = 1 then 1 else 0) ?_ (fun x hx => by simp [hx])
      x y hx hy
    · simp only [hx, hy, ite_false] at key
      by_cases h3 : z x = 1 <;> by_cases h4 : z y = 1
      · rw [h3, h4]
      · simp [h3, h4] at key
      · simp [h3, h4] at key
      · rw [h01 _ h3, h01 _ h4]
    · refine ((sol_state hst).2 ⟨fun x => ?_, fun x => ?_⟩).congr fun x hx _ => ⟨trivial, ?_⟩
      · simp only [hPτ, zτ]
      · simp only [hpF, zp]
      · by_cases h3 : w x = (1, 0)
        · simp [st, h3, wt]
        · simp [st, h1 x hx h3, wt]

end Sys

end Straight
