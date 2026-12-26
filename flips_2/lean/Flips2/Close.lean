import Flips2.Step
import Flips2.Stacks

/-!
# Closing the circle: from windows of width `m + 2` to stacks of `m + 5` pancakes

A stack is a circle of the beads `1, …, n`, cut at a gap and read in one direction. Read from the
largest bead `n = m + 5`, the circle is a word on the positions `0, …, m + 3`.
-/

namespace Flips2
open List

/-- the letters at positions `0, …, M - 1`, written `1, 2, …` -/
def word (M : ℕ) (x : W) : List ℕ := (List.range M).map fun i => x i + 1

/-- the circle `u, N`, cut after `h` beads of `u` -/
def stk (N : ℕ) (u : List ℕ) (h : ℕ) : List ℕ := u.drop h ++ N :: u.take h

theorem word_length (M x) : (word M x).length = M := by simp [word]

theorem word_split {M j : ℕ} (hj : j + 1 < M) (x : W) : ∃ P Q, ∃ a b, P.length = j ∧
    word M x = P ++ a :: b :: Q ∧ word M (x * s j) = P ++ b :: a :: Q := by
  have h1 : List.range M = List.range j ++ j :: (j + 1) :: range' (j + 2) (M - (j + 2)) := by
    rw [range_eq_range', range_eq_range', show M = j + (1 + (1 + (M - (j + 2)))) by omega, ← range'_append_1,
      ← range'_append_1, ← range'_append_1]
    simp [show 0 + j = j by omega, Nat.add_assoc]
    congr 1; omega
  refine ⟨(List.range j).map fun i => x i + 1, (range' (j + 2) (M - (j + 2))).map fun i => x i + 1,
    x j + 1, x (j + 1) + 1, by simp, by simp [word, h1], ?_⟩
  unfold word
  rw [h1, map_append, map_cons, map_cons]
  congr 1
  · refine map_congr_left fun i hi => ?_
    rw [mem_range] at hi
    rw [Equiv.Perm.mul_apply, s_ne (by omega) (by omega)]
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, s_l, s_r]
    congr 2
    refine map_congr_left fun i hi => ?_
    rw [mem_range'_1] at hi
    rw [Equiv.Perm.mul_apply, s_ne (by omega) (by omega)]

/-- words on the positions `0, …, M - 1` -/
def Sup (M : ℕ) (x : W) : Prop := ∀ i, M ≤ i → x i = i

theorem word_inj {M x y} (hx : Sup M x) (hy : Sup M y) (h : word M x = word M y) : x = y := by
  ext i
  by_cases hi : i < M
  · have := congrArg (fun l : List ℕ => l[i]?) h
    simpa [word, hi] using this
  · rw [hx i (by omega), hy i (by omega)]

theorem word_perm {M x} (hx : Sup M x) : word M x ~ range' 1 M := by
  have h1 : (word M x).Nodup := by
    unfold word; exact Nodup.map (fun a b h => by simpa using h) nodup_range
  refine (List.perm_of_nodup_nodup_toFinset_eq h1 nodup_range' ?_)
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro a ha
    simp only [word, mem_toFinset, mem_map, mem_range, mem_range'_1] at ha ⊢
    obtain ⟨i, hi, rfl⟩ := ha
    have : x i < M := by
      by_contra h
      have h2 := hx (x i) (by omega)
      have := x.injective h2; omega
    omega
  · rw [toFinset_card_of_nodup h1, toFinset_card_of_nodup nodup_range']; simp [word]

theorem exists_word {M : ℕ} {u : List ℕ} (h : u ~ range' 1 M) : ∃ x, Sup M x ∧ word M x = u := by
  classical
  have hl : u.length = M := by simpa using h.length_eq
  have hn : u.Nodup := h.nodup_iff.2 nodup_range'
  have hm : ∀ a, a ∈ u ↔ 1 ≤ a ∧ a ≤ M := fun a => by rw [h.mem_iff, mem_range'_1]; omega
  let f : ℕ → ℕ := fun i => if h : i < u.length then u[i] - 1 else i
  have hf : ∀ i (h : i < u.length), f i = u[i] - 1 ∧ 1 ≤ u[i] ∧ u[i] ≤ M := fun i h =>
    ⟨by simp [f, h], (hm _).1 (getElem_mem h)⟩
  have hf2 : ∀ i, ¬ i < u.length → f i = i := fun i h => by simp [f, h]
  have inj : Function.Injective f := by
    intro i j e
    by_cases h1 : i < u.length <;> by_cases h2 : j < u.length
    · have := hf i h1; have := hf j h2
      exact (hn.getElem_inj_iff).1 (show u[i] = u[j] by omega)
    · have := hf i h1; have := hf2 j h2; omega
    · have := hf j h2; have := hf2 i h1; omega
    · rw [hf2 i h1, hf2 j h2] at e; exact e
  have sur : Function.Surjective f := by
    intro j
    by_cases h : j < M
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((hm (j + 1)).2 (by omega))
      exact ⟨i, by rw [(hf i hi).1, e]; simp⟩
    · exact ⟨j, hf2 j (by omega)⟩
  refine ⟨Equiv.ofBijective f ⟨inj, sur⟩, fun i hi => hf2 i (by omega), ?_⟩
  refine List.ext_getElem (by simp [word, hl]) fun i h1 h2 => ?_
  have := hf i h2
  simp only [word, getElem_map, getElem_range]
  show f i + 1 = u[i]
  omega

theorem stk_perm {N u h} (hu : u ~ range' 1 (N - 1)) (hN : 1 ≤ N) : IsStack N (stk N u h) := by
  unfold IsStack stk
  refine perm_middle.trans ?_
  have : range' 1 N = range' 1 (N - 1) ++ [N] := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, range'_1_concat]
    simp; omega
  rw [this]
  refine Perm.trans ?_ (perm_append_singleton _ _).symm
  refine Perm.cons _ (Perm.trans ?_ hu)
  exact perm_append_comm.trans (by rw [take_append_drop])

theorem cut_unique {a : ℕ} : ∀ {p q p' q' : List ℕ}, a ∉ p → a ∉ p' → p ++ a :: q = p' ++ a :: q' → p = p' ∧ q = q'
  | [], _, [], _, _, _, h => by simpa using h
  | [], _, _ :: _, _, _, h', h => by simp at h h'; exact absurd h.1 h'.1
  | _ :: _, _, [], _, h', _, h => by simp at h h'; exact absurd h.1.symm h'.1
  | x :: p, q, y :: p', q', h1, h2, h => by
    simp only [cons_append, cons.injEq] at h
    obtain ⟨e1, e2⟩ := cut_unique (fun c => h1 (mem_cons_of_mem _ c)) (fun c => h2 (mem_cons_of_mem _ c)) h.2
    exact ⟨by rw [h.1, e1], e2⟩

theorem stk_split {N u u' h h'} (hu : N ∉ u) (hu' : N ∉ u') (hh : h ≤ u.length) (hh' : h' ≤ u'.length)
    (e : stk N u h = stk N u' h') : u = u' ∧ h = h' := by
  unfold stk at e
  have h1 : N ∉ u.drop h := fun c => hu (mem_of_mem_drop c)
  have h2 : N ∉ u'.drop h' := fun c => hu' (mem_of_mem_drop c)
  obtain ⟨e1, e2⟩ := cut_unique h1 h2 e
  refine ⟨?_, ?_⟩
  · rw [← take_append_drop h u, ← take_append_drop h' u', e1, e2]
  · have := congrArg length e2; simp at this; omega

theorem stk_reverse {N u h} (hh : h ≤ u.length) : (stk N u h).reverse = stk N u.reverse (u.length - h) := by
  unfold stk
  rw [reverse_append, reverse_cons, drop_reverse, take_reverse]
  simp [show u.length - (u.length - h) = h by omega]

/-! ## Moves on stacks -/

theorem flip_pred {l : List ℕ} {a : ℕ} {N : ℕ} (h : l.length + 1 = N) : flip (N - 1) (l ++ [a]) = (a :: l).reverse := by
  subst h; simp [flip]

theorem bead_stk {N u h} (hN : u.length + 1 = N) (hh : h < u.length) :
    flip (N - 1) (stk N u (h + 1)) = (stk N u h).reverse := by
  unfold stk
  rw [take_succ_eq_append_getElem hh, drop_eq_getElem_cons hh, ← cons_append, ← append_assoc]
  rw [flip_pred (by simp; omega)]
  rfl

theorem bead_top {N u} (hN : u.length + 1 = N) : flip (N - 1) (stk N u 0) = (stk N u u.length).reverse := by
  unfold stk; simp only [drop_zero, take_zero, drop_length, take_length, nil_append]
  exact flip_pred hN

theorem flip_two (a b : ℕ) (l : List ℕ) : flip 2 (a :: b :: l) = b :: a :: l := by simp [flip]

theorem turnL_stk {N M j : ℕ} (hj : j + 1 < M) (x : W) :
    flip 2 (stk N (word M x) j) = stk N (word M (x * s j)) j := by
  obtain ⟨P, Q, a, b, h1, h2, h3⟩ := word_split hj x
  rw [h2, h3]; unfold stk
  rw [drop_left' h1, drop_left' h1, take_left' h1, take_left' h1]
  exact flip_two _ _ _

theorem turnR_stk {N M j : ℕ} (hj : j + 1 < M) (x : W) :
    flip 2 (stk N (word M x) (j + 2)).reverse = (stk N (word M (x * s j)) (j + 2)).reverse := by
  obtain ⟨P, Q, a, b, h1, h2, h3⟩ := word_split hj x
  have e : ∀ a b : ℕ, P ++ a :: b :: Q = (P ++ [a, b]) ++ Q := by simp
  rw [h2, h3, e, e]; unfold stk
  have hl : ∀ a b : ℕ, (P ++ [a, b]).length = j + 2 := by simp [h1]
  rw [drop_left' (hl _ _), drop_left' (hl _ _), take_left' (hl _ _), take_left' (hl _ _)]
  simp [flip]

/-! ## The network of stacks -/

/-- the stack at a gap `g`, seen from its left or right side -/
def Phi (m : ℕ) (v : Vx) : List ℕ :=
  if v.2.2 then (stk (m + 5) (word (m + 4) v.1) (v.2.1 + 1)).reverse else stk (m + 5) (word (m + 4) v.1) (v.2.1 + 1)

variable {m : ℕ} {B : Set Item} {T : Set (W × ℕ)} {b : Item → W} {tJ tK tN : List (ℕ × ℕ)} {n : ℕ}
variable {ι : Type*} {c : ι → W} {r : ι} {par : ι → ι} {ex en : ι → Item}

theorem close (hm : 4 ≤ m) (hw : Win m B T b tJ tK) (ht : Tree m B b c r par ex en) (hT : TyOK tJ tN n)
    (hnK : Good tK nu) (hB : Built r par Set.univ) (hsup : ∀ k, Sup (m + 4) (c k)) (hlt : ∀ k, c k 0 < c k (m + 3))
    (hcov : ∀ x, Sup (m + 4) x → x 0 < x (m + 3) → ∃ k, (c k)⁻¹ * x ∈ G (m + 2)) {k1} (hk1 : k1 ≠ r)
    (hty : tN ≠ []) :
    ∃ p, ∃ w : (flipGraph (m + 5) 2).Walk p p, w.IsHamiltonianCycle := by
  classical
  let H : W → Prop := fun x => Sup (m + 4) x ∧ x 0 < x (m + 3)
  have hH : ∀ k, ∀ x ∈ G (m + 2), H (c k * x) := by
    intro k x hx
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, hx i (.inr (by omega)), hsup k i hi]
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx 0 (.inl rfl), hx (m + 3) (.inr (by omega))]
      exact hlt k
  let ZE := Ze m b c r par ex
  let ZS := Zs m b c r par ex
  have hdis : ∀ x ∈ ZS, x ∉ ZE := fun x h => zs_not_ze hm hw ht h
  have hZH : ∀ x, x ∈ ZE ∨ x ∈ ZS → H x := by
    rintro x (⟨k, hk, _, hj⟩ | ⟨k, hk, _, hj⟩) <;>
    · obtain ⟨k', g, hg, rfl⟩ := js_G hm hw ht hk hj; exact hH k' g hg
  have oE : ∀ x ∈ ZE, x * s (m + 2) ∈ ZE ∧ x * s m ∈ ZE := by
    rintro x ⟨k, hk, ⟨e, he⟩, hj⟩
    have h1 := js_mul_o hm ht hk hj
    have h2 := js_mul_t hm ht hk hj
    simp only [he, Item.o, Item.t] at h1 h2
    exact ⟨⟨k, hk, ⟨e, he⟩, h1⟩, ⟨k, hk, ⟨e, he⟩, h2⟩⟩
  have oS : ∀ x ∈ ZS, x * s 0 ∈ ZS ∧ x * s 2 ∈ ZS := by
    rintro x ⟨k, hk, ⟨e, he⟩, hj⟩
    have h1 := js_mul_o hm ht hk hj
    have h2 := js_mul_t hm ht hk hj
    simp only [he, Item.o, Item.t] at h1 h2
    exact ⟨⟨k, hk, ⟨e, he⟩, h1⟩, ⟨k, hk, ⟨e, he⟩, h2⟩⟩
  -- the switched squares
  let T' : W → ℕ → Prop := fun x g => (∃ k y, (y, g) ∈ T ∧ x = c k * y) ∨ (g = m + 1 ∧ x ∈ ZE) ∨ (g = 1 ∧ x ∈ ZS)
  have hT' : ∀ x g, T' x (g + 1) → H x ∧ g ≤ m ∧ T' (x * s (g + 2)) (g + 1) ∧ T' (x * s g) (g + 1) := by
    rintro x g (⟨k, y, h1, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hw.Tm _ _ h1
      exact ⟨hH k y g1, by omega, .inl ⟨k, _, g4, by simp [mul_assoc]⟩, .inl ⟨k, _, g5, by simp [mul_assoc]⟩⟩
    · obtain rfl : g = m := by omega
      exact ⟨hZH x (.inl h2), le_rfl, .inr (.inl ⟨rfl, (oE x h2).1⟩), .inr (.inl ⟨rfl, (oE x h2).2⟩)⟩
    · obtain rfl : g = 0 := by omega
      exact ⟨hZH x (.inr h2), by omega, .inr (.inr ⟨rfl, (oS x h2).2⟩), .inr (.inr ⟨rfl, (oS x h2).1⟩)⟩
  have hTpos : ∀ x g, T' x g → 1 ≤ g ∧ g ≤ m + 1 := by
    rintro x g (⟨k, y, h1, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := hw.Tm _ _ h1; omega
    · omega
    · omega
  let S : Set (List ℕ) := {p | ∃ x g, T' x g ∧ (p = Phi m (x, g, false) ∨ p = Phi m (x, g, true))}
  have stP : ∀ x, Sup (m + 4) x → ∀ h, IsStack (m + 5) (stk (m + 5) (word (m + 4) x) h) := fun x hx h =>
    stk_perm (word_perm hx) (by omega)
  have revst : ∀ {p}, IsStack (m + 5) p → IsStack (m + 5) p.reverse := fun h => (reverse_perm _).trans h
  have flr : ∀ {p}, IsStack (m + 5) p → flip (m + 5) p = p.reverse := fun h => flip_all h
  -- turning at a switched gap
  have tL : ∀ x g, g ≤ m → flip 2 (Phi m (x, g + 1, false)) = Phi m (x * s (g + 2), g + 1, false) :=
    fun x g hg => turnL_stk (j := g + 2) (by omega) x
  have tR : ∀ x g, g ≤ m → flip 2 (Phi m (x, g + 1, true)) = Phi m (x * s g, g + 1, true) :=
    fun x g hg => turnR_stk (j := g) (by omega) x
  have hS : ∀ p, IsStack (m + 5) p → p ∈ S → flip 2 p ∈ S ∧ flip (m + 5) p ∈ S := by
    rintro p hp ⟨x, g, h, h'⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by have := hTpos x g h; omega⟩
    obtain ⟨h1, h2, h3, h4⟩ := hT' x g h
    rw [flr hp]
    rcases h' with rfl | rfl
    · rw [tL x g h2]
      exact ⟨⟨_, _, h3, .inl rfl⟩, ⟨_, _, h, .inr rfl⟩⟩
    · rw [tR x g h2]
      exact ⟨⟨_, _, h4, .inr rfl⟩, ⟨_, _, h, .inl (by simp [Phi])⟩⟩
  -- a stack that is not at a switched gap
  have notS : ∀ x, H x → ∀ h ≤ m + 4, (∀ g, h = g + 1 → ¬ T' x g) → stk (m + 5) (word (m + 4) x) h ∉ S := by
    intro x hx h hh hn ⟨x', g, h1, h2⟩
    have hg := hTpos x' g h1
    have hx' : H x' := by
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      exact (hT' x' g h1).1
    have nm : ∀ y, Sup (m + 4) y → m + 5 ∉ word (m + 4) y := fun y hy c => by
      have := (word_perm hy).mem_iff.1 c; simp at this; omega
    rcases h2 with h2 | h2
    · obtain ⟨e1, e2⟩ := stk_split (nm x hx.1) (nm x' hx'.1) (by rw [word_length]; exact hh)
        (by rw [word_length]; show g + 1 ≤ m + 4; omega) h2
      have := word_inj hx.1 hx'.1 e1
      subst this; exact hn g e2 h1
    · have h3 : (Phi m (x', g, true)) = stk (m + 5) (word (m + 4) x').reverse (m + 4 - (g + 1)) := by
        show (stk _ _ _).reverse = _
        rw [stk_reverse (by rw [word_length]; show g + 1 ≤ m + 4; omega), word_length]
      rw [h3] at h2
      obtain ⟨e1, _⟩ := stk_split (nm x hx.1) (by rw [mem_reverse]; exact nm x' hx'.1)
        (by rw [word_length]; exact hh) (by rw [length_reverse, word_length]; omega) h2
      have a0 := congrArg (fun l : List ℕ => l[0]?) e1
      have a1 := congrArg (fun l : List ℕ => l[m + 3]?) e1
      rw [getElem?_reverse (by rw [word_length]; omega), word_length] at a0 a1
      simp [word] at a0 a1
      have := hx.2; have := hx'.2; omega
  let St := RStep (m + 5) 2 S
  have straight : ∀ x, H x → ∀ h ≤ m + 4, (∀ g, h = g + 1 → ¬ T' x g) →
      Conn St (stk (m + 5) (word (m + 4) x) h) (stk (m + 5) (word (m + 4) x) h).reverse := by
    intro x hx h hh hn
    refine .of ⟨stP x hx.1 h, .inr ?_⟩
    rw [rule, ite_eq_right (notS x hx h hh hn), flr (stP x hx.1 h)]
  have bead : ∀ x, H x → ∀ h < m + 4, 
      Conn St (stk (m + 5) (word (m + 4) x) h).reverse (stk (m + 5) (word (m + 4) x) (h + 1)) := by
    intro x hx h hh
    refine Conn.symm (.of ⟨stP x hx.1 _, .inl ?_⟩)
    exact (bead_stk (by rw [word_length]) (by rw [word_length]; exact hh)).symm
  have beadT : ∀ x, H x →
      Conn St (stk (m + 5) (word (m + 4) x) (m + 4)).reverse (stk (m + 5) (word (m + 4) x) 0) := by
    intro x hx
    refine Conn.symm (.of ⟨stP x hx.1 _, .inl ?_⟩)
    have := bead_top (N := m + 5) (u := word (m + 4) x) (by rw [word_length])
    rw [word_length] at this; exact this.symm
  let R : Vx → Vx → Prop := fun u v => Conn St (Phi m u) (Phi m v)
  -- around the outside
  have out : ∀ x, H x → Conn St (stk (m + 5) (word (m + 4) x) (m + 3)) (stk (m + 5) (word (m + 4) x) 2) := by
    intro x hx
    have no : ∀ h, h = 0 ∨ h = 1 ∨ m + 3 ≤ h → ∀ g, h = g + 1 → ¬ T' x g := by
      rintro h hh g rfl hc; have := hTpos x g hc; omega
    have a1 := straight x hx (m + 3) (by omega) (no _ (by omega))
    have a2 := bead x hx (m + 3) (by omega)
    have a3 := straight x hx (m + 4) (by omega) (no _ (by omega))
    have a4 := beadT x hx
    have a5 := straight x hx 0 (by omega) (no _ (by omega))
    have a6 := bead x hx 0 (by omega)
    have a7 := straight x hx 1 (by omega) (no _ (by omega))
    have a8 := bead x hx 1 (by omega)
    exact ((((((a1.trans a2).trans a3).trans a4).trans a5).trans a6).trans a7).trans a8
  have onS : ∀ x g, T' x (g + 1) → Conn St (Phi m (x, g + 1, false)) (Phi m (x * s (g + 2), g + 1, false)) ∧
      Conn St (Phi m (x, g + 1, true)) (Phi m (x * s g, g + 1, true)) := by
    intro x g h
    obtain ⟨h1, h2, _, _⟩ := hT' x g h
    refine ⟨.of ⟨stP x h1.1 _, .inr ?_⟩, .of ⟨revst (stP x h1.1 _), .inr ?_⟩⟩
    · rw [rule, ite_eq_left ⟨x, g + 1, h, .inl rfl⟩, tL x g h2]
    · have : (stk (m + 5) (word (m + 4) x) (g + 1 + 1)).reverse ∈ S := ⟨x, g + 1, h, .inr rfl⟩
      show _ = rule _ _ _ (stk (m + 5) (word (m + 4) x) (g + 1 + 1)).reverse
      rw [rule, ite_eq_left this]; exact (tR x g h2).symm
  have hA : Around R m T c ZE ZS ∅ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun k x hx g h1 h2 => .of (bead _ (hH k x hx) (g + 1) (by omega))
    · intro k x hx g h1 h2 h3
      refine .of (straight _ (hH k x hx) (g + 1) (by omega) ?_)
      rintro g' h4 (⟨k', y, h5, h6⟩ | ⟨h5, _⟩ | ⟨h5, _⟩)
      · obtain rfl : g = g' := by omega
        have : k' = k := ht.cos _ _ (by
          have : (c k')⁻¹ * c k = y * x⁻¹ := by rw [eq_mul_inv_iff_mul_eq, mul_assoc, h6]; group
          rw [this]; exact mul_mem (hw.Tm _ _ h5).1 (inv_mem hx))
        subst this
        exact h3 (by rwa [mul_left_cancel h6])
      · omega
      · omega
    · exact fun k x g h => .of (onS _ g (.inl ⟨k, x, h, rfl⟩)).1
    · exact fun k x g h => .of (onS _ g (.inl ⟨k, x, h, rfl⟩)).2
    · intro k x hx h
      refine .of (straight _ (hH k x hx) (m + 2) (by omega) ?_)
      rintro g' h4 (⟨k', y, h5, h6⟩ | ⟨_, h5⟩ | ⟨h5, _⟩)
      · have := hw.Tm _ _ h5; omega
      · exact h h5
      · omega
    · exact fun y hy => .of (onS y m (.inr (.inl ⟨rfl, hy⟩))).1
    · exact fun y hy => .of (onS y m (.inr (.inl ⟨rfl, hy⟩))).2
    · intro k x hx h _
      refine .of ((out _ (hH k x hx)).trans (straight _ (hH k x hx) 2 (by omega) ?_))
      rintro g' h4 (⟨k', y, h5, h6⟩ | ⟨h5, _⟩ | ⟨_, h5⟩)
      · have := hw.Tm _ _ h5; omega
      · omega
      · exact h h5
    · exact fun y hy => .of (out y (hZH y (.inr hy)))
    · exact fun y hy => .of (onS y 0 (.inr (.inr ⟨rfl, hy⟩))).1
    · exact fun y hy => .of (onS y 0 (.inr (.inr ⟨rfl, hy⟩))).2
  have h0 := (Tree.robust hm hw ht hA (fun _ _ _ h => absurd h (Set.notMem_empty _)) hT
    (fun _ _ _ _ _ _ _ h => absurd h (Set.notMem_empty _)) hB).1
  have flat : ∀ {u v}, Conn R u v → Conn St (Phi m u) (Phi m v) := fun h => h.bind fun _ _ h => h
  have tot : ∀ {u v}, u ∈ UA m c Set.univ → v ∈ UA m c Set.univ → Conn St (Phi m u) (Phi m v) := by
    intro u v hu hv
    refine flat (h0.total ?_ (i := Kp m b c par ex n tN k1) (.inr ⟨k1, trivial, hk1, rfl⟩) ?_ hu hv)
    · rintro d (⟨k, _, a, ha, hf, rfl⟩ | ⟨k, _, hk, rfl⟩)
      · refine Pt_closable hm hw ht hA ha hf ?_ (fun _ _ => Set.notMem_empty _)
        cases a
        · exact hnK
        · exact hT.nJ
        · exact nuL
      · exact Kp_closable hm hw ht hA hT hk (fun _ _ => Set.notMem_empty _)
    · rcases ht.side k1 hk1 with ⟨e, _, he, _⟩ | ⟨e, _, he, _⟩
      · simpa [Kp, he, port] using hty
      · simp [Kp, he, TS]
  -- every stack is joined to a point inside a window
  have reach : ∀ x, H x → ∀ h ≤ m + 4, ∃ u ∈ UA m c Set.univ,
      Conn St (stk (m + 5) (word (m + 4) x) h) (Phi m u) ∧ Conn St (stk (m + 5) (word (m + 4) x) h).reverse (Phi m u) := by
    intro x hx
    obtain ⟨k, hk⟩ := hcov x hx.1 hx.2
    have e : c k * ((c k)⁻¹ * x) = x := by group
    have mL : ∀ g, 2 ≤ g → g ≤ m + 1 → (x, g, false) ∈ UA m c Set.univ := fun g h1 h2 =>
      ⟨k, trivial, ((c k)⁻¹ * x, g, false), ⟨hk, by dsimp only; omega, h2, fun _ => h1, by simp⟩, by simp⟩
    have mR : ∀ g, 1 ≤ g → g ≤ m → (x, g, true) ∈ UA m c Set.univ := fun g h1 h2 =>
      ⟨k, trivial, ((c k)⁻¹ * x, g, true), ⟨hk, h1, by dsimp only; omega, by simp, fun _ => h2⟩, by simp⟩
    let w := fun h => stk (m + 5) (word (m + 4) x) h
    have no : ∀ h, h = 0 ∨ h = 1 ∨ m + 3 ≤ h → ∀ g, h = g + 1 → ¬ T' x g := by
      rintro h hh g rfl hc; have := hTpos x g hc; omega
    have a1 := straight x hx (m + 3) (by omega) (no _ (by omega))
    have a2 := bead x hx (m + 3) (by omega)
    have a3 := straight x hx (m + 4) (by omega) (no _ (by omega))
    have a4 := beadT x hx
    have a5 := straight x hx 0 (by omega) (no _ (by omega))
    have a6 := bead x hx 0 (by omega)
    have a7 := straight x hx 1 (by omega) (no _ (by omega))
    have a8 := bead x hx 1 (by omega)
    have a0 := bead x hx (m + 2) (by omega)
    -- the outside is joined to the inside
    have key : ∃ u ∈ UA m c Set.univ, Conn St (w (m + 3)) (Phi m u) := by
      by_cases hz : x ∈ ZS
      · have := hA.estr k _ hk (by rw [e]; exact hdis x hz)
        rw [e] at this
        exact ⟨_, mL (m + 1) (by omega) le_rfl, a0.symm.trans (flat this).symm⟩
      · have := hA.arc k _ hk (by rw [e]; exact hz) (Set.notMem_empty _)
        rw [e] at this
        exact ⟨_, mR 1 le_rfl (by omega), flat this⟩
    obtain ⟨u, hu, ku⟩ := key
    have b1 := a1.symm.trans ku
    have b2 := a2.symm.trans b1
    have b3 := a3.symm.trans b2
    have b4 := a4.symm.trans b3
    have b5 := a5.symm.trans b4
    have b6 := a6.symm.trans b5
    have b7 := a7.symm.trans b6
    have b8 := a8.symm.trans b7
    have b0 := a0.trans ku
    intro h hh
    by_cases c1 : h = 0
    · subst c1; exact ⟨u, hu, b4, b5⟩
    by_cases c2 : h = 1
    · subst c2; exact ⟨u, hu, b6, b7⟩
    by_cases c3 : h = m + 4
    · subst c3; exact ⟨u, hu, b2, b3⟩
    by_cases c4 : h = m + 3
    · subst c4; exact ⟨u, hu, ku, b1⟩
    have t0 := mR 1 le_rfl (by omega)
    by_cases c5 : h = 2
    · subst c5; exact ⟨u, hu, b8, tot t0 hu⟩
    by_cases c6 : h = m + 2
    · subst c6; exact ⟨u, hu, tot (mL (m + 1) (by omega) le_rfl) hu, b0⟩
    obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
    exact ⟨(x, g, false), mL g (by omega) (by omega), .rfl', tot (mR g (by omega) (by omega)) (mL g (by omega) (by omega))⟩
  have all : ∀ p, IsStack (m + 5) p → ∃ u ∈ UA m c Set.univ, Conn St p (Phi m u) := by
    intro p hp
    have hmem : m + 5 ∈ p := by rw [hp.mem_iff, mem_range'_1]; omega
    obtain ⟨A, C, rfl⟩ := append_of_mem hmem
    have hu : C ++ A ~ range' 1 (m + 4) := by
      have h1 : range' 1 (m + 5) = range' 1 (m + 4) ++ [m + 5] := by
        rw [show m + 5 = (m + 4) + 1 by omega, range'_1_concat]; simp; omega
      have h2 : (m + 5) :: (C ++ A) ~ (m + 5) :: range' 1 (m + 4) := by
        refine Perm.trans ?_ (hp.trans (by rw [h1]; exact perm_append_singleton _ _))
        exact (perm_append_comm.cons _).trans perm_middle.symm
      exact h2.cons_inv
    have hlen : C.length + A.length = m + 4 := by simpa using hu.length_eq
    obtain ⟨x, hx, ex⟩ := exists_word hu
    have hp1 : A ++ (m + 5) :: C = stk (m + 5) (word (m + 4) x) C.length := by
      rw [ex]; simp [stk]
    rcases Nat.lt_trichotomy (x 0) (x (m + 3)) with h | h | h
    · obtain ⟨u, hu, h1, _⟩ := reach x ⟨hx, h⟩ C.length (by omega)
      exact ⟨u, hu, by rw [hp1]; exact h1⟩
    · have := x.injective h; omega
    · obtain ⟨y, hy, ey⟩ := exists_word ((reverse_perm _).trans hu)
      have e0 := congrArg (fun l : List ℕ => l[0]?) ey
      have e1 := congrArg (fun l : List ℕ => l[m + 3]?) ey
      rw [← ex] at e0 e1
      rw [getElem?_reverse (by rw [word_length]; omega), word_length] at e0 e1
      simp [word] at e0 e1
      obtain ⟨u, hu, _, h2⟩ := reach y ⟨hy, by omega⟩ A.length (by omega)
      refine ⟨u, hu, ?_⟩
      have : (stk (m + 5) (word (m + 4) y) A.length).reverse = A ++ (m + 5) :: C := by
        rw [ey, reverse_append]
        simp [stk]
      rwa [this] at h2
  refine ham_of_rule (by omega) le_rfl (by omega) S hS fun p q hp hq => ?_
  obtain ⟨u, hu, h1⟩ := all p hp
  obtain ⟨v, hv, h2⟩ := all q hq
  exact (h1.trans (tot hu hv)).trans h2.symm

end Flips2
