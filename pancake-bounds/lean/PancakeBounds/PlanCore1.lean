import PancakeBounds.PlanGood
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Rows without trees: pieces of the target line

Towards `core_rows`. `St R N` is the state in which the cuts `R` and the arrows of `N` are made. `sep` shows that two
pancakes are on different pieces: it follows the arrows of finished vertices and then compares places on the line.
-/

namespace Pancake.FT
open Pancake.Rows
namespace TargetData
variable {t K : ℕ} (d : TargetData t K) (ch : Fin t → Bool)

/-- the place of a pancake on the line -/
def pos (p : Lt t) : ℕ := 3 * (p.1 : ℕ) + (p.2 : ℕ)
/-- the place of a cut: the place of the pancake right of it -/
def ps (c : Ct t) : ℕ := 3 * (c.1 : ℕ) + (if c.2 then 1 else 0)

theorem pos_sx (c : Ct t) : pos (sx c).1 = 3 * (c.1 : ℕ) := by simp [pos, sx]
theorem pos_sw_t (i : Fin t) : pos (sw (i, true)).1 = 3 * (i : ℕ) + 1 := by simp [pos, sw]
theorem pos_sw_f {i : Fin t} (h : 0 < (i : ℕ)) : pos (sw (i, false)).1 + 1 = 3 * (i : ℕ) := by
  simp [pos, sw]; omega
theorem ps_t (i : Fin t) : ps (i, true) = 3 * (i : ℕ) + 1 := by simp [ps]
theorem ps_f (i : Fin t) : ps (i, false) = 3 * (i : ℕ) := by simp [ps]
theorem sw_ne (c : Ct t) : (sw c).1.2 ≠ 0 := by obtain ⟨i, _ | _⟩ := c <;> simp [sw]

/-- the cuts `R` and the contacts of the vertices `N` are made -/
def St (R : Set (Ct t)) (N : Set (Fin t)) : Links (Lt t) :=
  {l | (∃ c, (c ∈ d.cutsIn ∨ c ∈ d.glue) ∧ c ∉ R ∧ l = cutL c) ∨
    (∃ i ∈ d.block, l = s(((i, 1), true), ((i, 2), false))) ∨
    ∃ k ∈ N, ∃ τ, d.tg k = some τ ∧ l = arrow ch k τ}

theorem pos_of {c : Ct t} (h : c ∈ d.cutsIn ∨ c ∈ d.glue) : 0 < (c.1 : ℕ) := by
  rcases Nat.eq_zero_or_pos (c.1 : ℕ) with h1 | h1
  · exact absurd (by rw [h1]; exact Nat.zero_mod K) (d.inside c h)
  · exact h1

/-- follow the arrows of the vertices in `N₁` -/
theorem exists_root (N₁ : Set (Fin t)) : ∃ φ : Lt t → Lt t, (∀ p, (p.2 = 0 → p.1 ∉ N₁) → φ p = p) ∧
    ∀ k ∈ N₁, ∀ τ, d.tg k = some τ → φ (k, 0) = φ (tslot ch τ).1 := by
  classical
  have wf : WellFounded fun i j : Fin t => d.rank j < d.rank i := by
    have : IsTrans (Fin t) fun i j => d.rank j < d.rank i := ⟨fun _ _ _ h h' => h'.trans h⟩
    have : Std.Irrefl fun i j : Fin t => d.rank j < d.rank i := ⟨fun _ => lt_irrefl _⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  let F : (k : Fin t) → ((j : Fin t) → d.rank k < d.rank j → Lt t) → Lt t := fun k rec =>
    match h : d.tg k with
    | some (.x j) => if j ∈ N₁ then rec j (d.rank_lt k j h) else (j, 0)
    | some (.w c) => (sw c).1
    | none => (k, 0)
  refine ⟨fun p => if p.2 = 0 ∧ p.1 ∈ N₁ then wf.fix F p.1 else p, fun p hp => ?_, fun k hk τ hτ => ?_⟩
  · exact ite_eq_right fun h => hp h.1 h.2
  · dsimp only
    rw [ite_eq_left ⟨rfl, hk⟩, wf.fix_eq]
    cases τ with
    | w c =>
      rw [ite_eq_right (fun h => sw_ne c h.1)]
      simp only [F]; split <;> simp_all [tslot]
    | x j =>
      have e : (tslot ch (.x j) : End (Lt t)).1 = (j, 0) := rfl
      simp only [F, e]; split
      · next j' h => cases Option.some.inj (hτ.symm.trans h); simp only [true_and]; rfl
      · next h => cases hτ.symm.trans h
      · next h => cases hτ.symm.trans h

/-- **Collapse.** The vertices `N₁` are finished; a function `f` of the places on the line does not change at the
remaining links and along the other arrows. Then it is the same on a piece. -/
theorem sep {β : Type*} {R : Set (Ct t)} {N : Set (Fin t)} (N₁ : Set (Fin t)) (f : ℕ → β)
    (h1 : ∀ c, 0 < (c.1 : ℕ) → c ∉ R → c ∈ d.cutsIn ∨ c ∈ d.glue → f (ps c - 1) = f (ps c))
    (h2 : ∀ i : ℕ, f (3 * i + 1) = f (3 * i + 2)) (h3 : ∀ k ∈ N₁, ∀ b, (k, b) ∈ R)
    (h4 : ∀ k ∈ N, k ∉ N₁ → ∀ τ, d.tg k = some τ → ∃ c, τ = .w c ∧ f (3 * k) = f (pos (sw c).1))
    {u w : Lt t} (hu : u.2 = 0 → u.1 ∉ N₁) (hw : w.2 = 0 → w.1 ∉ N₁) (h : SamePiece (d.St ch R N) u w) :
    f (pos u) = f (pos w) := by
  obtain ⟨φ, p1, p2⟩ := d.exists_root ch N₁
  have := SamePiece.const (fun p => f (pos (φ p))) ?_ h
  · simpa only [p1 _ hu, p1 _ hw] using this
  suffices H : ∀ e f' : End (Lt t), s(e, f') ∈ d.St ch R N →
      ∃ a b : Lt t, ((e.1 = a ∧ f'.1 = b) ∨ (e.1 = b ∧ f'.1 = a)) ∧ f (pos (φ a)) = f (pos (φ b)) by
    intro e f' hef
    obtain ⟨a, b, ⟨h5, h6⟩ | ⟨h5, h6⟩, h7⟩ := H e f' hef
    · rw [h5, h6]; exact h7
    · rw [h5, h6]; exact h7.symm
  have red : ∀ {e f' x y : End (Lt t)}, s(e, f') = s(x, y) →
      ((e.1 = x.1 ∧ f'.1 = y.1) ∨ (e.1 = y.1 ∧ f'.1 = x.1)) := by
    intro e f' x y h
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rintro e f' (⟨c, hc, hcR, hl⟩ | ⟨i, -, hl⟩ | ⟨k, hk, τ, hτ, hl⟩)
  · refine ⟨_, _, red hl, ?_⟩
    have hc1 : c.1 ∉ N₁ := fun h => hcR (h3 _ h c.2)
    rw [p1 _ (fun h => absurd h (sw_ne c)), p1 (sx c).1 (fun _ => hc1), pos_sx]
    have h0 := d.pos_of hc
    have := h1 c h0 hcR hc
    obtain ⟨i, _ | _⟩ := c
    · rw [ps_f] at this; rw [show pos (sw (i, false)).1 = 3 * (i : ℕ) - 1 by
        have := pos_sw_f (i := i) h0; have h0 : 0 < (i : ℕ) := h0; omega]
      exact this
    · rw [ps_t] at this; rw [pos_sw_t]; exact this.symm
  · refine ⟨_, _, red hl, ?_⟩
    rw [p1 _ (by simp), p1 _ (by simp)]
    exact h2 i
  · refine ⟨_, _, red hl, ?_⟩
    by_cases hk1 : k ∈ N₁
    · have := p2 k hk1 τ hτ
      simp only [sx]; rw [this]
    · obtain ⟨c, rfl, h5⟩ := h4 k hk hk1 τ hτ
      simp only [tslot]
      rw [p1 _ (fun h => absurd h (sw_ne c)), p1 (sx (k, ch k)).1 (fun _ => hk1), pos_sx]
      exact h5

/-- no link passes the place `P` -/
def Brk (R : Set (Ct t)) (P : ℕ) : Prop :=
  P % 3 ≠ 2 ∧ ∀ c, c ∈ d.cutsIn ∨ c ∈ d.glue → c ∉ R → ps c ≠ P
/-- the places `x`, `y` are separated on the line -/
def SepBy (R : Set (Ct t)) (x y : ℕ) : Prop := ∃ P, d.Brk R P ∧ (x < P ∧ P ≤ y ∨ y < P ∧ P ≤ x)

variable {d ch}
theorem Brk.mono {R R' : Set (Ct t)} (h : R ⊆ R') {P : ℕ} (hP : d.Brk R P) : d.Brk R' P :=
  ⟨hP.1, fun c hc hR => hP.2 c hc fun h' => hR (h h')⟩
theorem SepBy.mono {R R' : Set (Ct t)} (h : R ⊆ R') {x y : ℕ} (hP : d.SepBy R x y) : d.SepBy R' x y := by
  obtain ⟨P, h1, h2⟩ := hP; exact ⟨P, h1.mono h, h2⟩
theorem ps_inj {c c' : Ct t} (h : ps c = ps c') : c = c' := by
  obtain ⟨i, b⟩ := c; obtain ⟨j, b'⟩ := c'
  have : (i : ℕ) = j ∧ b = b' := by cases b <;> cases b' <;> simp [ps] at h ⊢ <;> omega
  rw [Fin.ext this.1, this.2]
theorem brk_of_mem {R : Set (Ct t)} {c : Ct t} (h : c ∈ R) : d.Brk R (ps c) :=
  ⟨by obtain ⟨i, _ | _⟩ := c <;> simp [ps], fun c' _ h2 h3 => h2 (by rwa [ps_inj h3])⟩

/-- on the line a break separates -/
theorem brk_iff {R : Set (Ct t)} {N : Set (Fin t)} (hN : ∀ k ∈ N, ∀ b, (k, b) ∈ R) {P : ℕ} (hP : d.Brk R P)
    {u w : Lt t} (hu : u.2 = 0 → u.1 ∉ N) (hw : w.2 = 0 → w.1 ∉ N) (h : SamePiece (d.St ch R N) u w) :
    P ≤ pos u ↔ P ≤ pos w := by
  refine iff_of_eq (d.sep ch (R := R) N (fun x => P ≤ x) (fun c h0 hc hc' => ?_) (fun i => ?_) hN
    (fun k h1 h2 => absurd h1 h2) hu hw h)
  · have := hP.2 c hc' hc
    apply propext; omega
  · have := hP.1
    apply propext; omega

theorem St_mono {R R' : Set (Ct t)} (h : R ⊆ R') (N : Set (Fin t)) : d.St ch R' N ⊆ d.St ch R N := by
  rintro l (⟨c, h1, h2, h3⟩ | h1)
  · exact Or.inl ⟨c, h1, fun h' => h2 (h h'), h3⟩
  · exact Or.inr h1

/-! ### The ends at a cut -/

/-- the visit `v` is one of the cut `c` -/
def At (v : Visit (Lt t)) (c : Ct t) : Prop := v = (sw c, sx c) ∨ v = (sx c, sw c)

theorem At.ends {v : Visit (Lt t)} {c : Ct t} (h : At v c) {u : End (Lt t)} (hu : u = v.1 ∨ u = v.2) :
    u = sw c ∨ u = sx c := by
  rcases h with rfl | rfl
  · exact hu
  · exact hu.symm
theorem At.cut {v : Visit (Lt t)} {c : Ct t} (h : At v c) : cut v = cutL c := by
  rcases h with rfl | rfl
  · rfl
  · exact Sym2.eq_swap

/-- the right end of the link at a cut, and the left end -/
def re (c : Ct t) : End (Lt t) := if c.2 then sw c else sx c
def le (c : Ct t) : End (Lt t) := if c.2 then sx c else sw c

theorem ends_pos {c : Ct t} (h0 : 0 < (c.1 : ℕ)) {u : End (Lt t)} (h : u = sw c ∨ u = sx c) :
    (pos u.1 = ps c ∧ u = re c) ∨ (pos u.1 + 1 = ps c ∧ u = le c) := by
  obtain ⟨i, _ | _⟩ := c <;> rcases h with rfl | rfl
  · exact Or.inr ⟨by rw [pos_sw_f (i := i) h0, ps_f], rfl⟩
  · exact Or.inl ⟨by rw [pos_sx, ps_f], rfl⟩
  · exact Or.inl ⟨by rw [pos_sw_t, ps_t], rfl⟩
  · exact Or.inr ⟨by rw [pos_sx, ps_t], rfl⟩

theorem oneLink_two {H : Links (Lt t)} {v v' : Visit (Lt t)} {a a' : Ct t} (h : At v a) (h' : At v' a')
    {s t : End (Lt t)} (hH : ∀ u w, (u = sw a ∨ u = sx a) → (w = sw a' ∨ w = sx a') → SamePiece H u.1 w.1 →
      s(u, w) = s(s, t)) : OneLink H [v, v'] s t := by
  intro x hx y hy hne u w hu hw hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · exact hH u w (h.ends hu) (h'.ends hw) hp
  · rw [Sym2.eq_swap]; exact hH w u (h.ends hw) (h'.ends hu) (.symm _ _ hp)
  · exact absurd rfl hne

/-! ### Rows -/

/-- the in-cut of an arrow -/
def inc (ch : Fin t → Bool) : Tg t → Ct t
  | .w c => c
  | .x j => (j, !ch j)
def other (ch : Fin t → Bool) : Tg t → End (Lt t)
  | .w c => sx c
  | .x j => sw (j, !ch j)
theorem at_inc (ch : Fin t → Bool) (τ : Tg t) : At (tslot ch τ, other ch τ) (inc ch τ) := by
  cases τ
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem inc_fst (ch : Fin t → Bool) (τ : Tg t) : (inc ch τ).1 = τ.owner := by cases τ <;> rfl

/-- the row of one arrow -/
def rowA (ch : Fin t → Bool) (w : Fin t) (τ : Tg t) : Row (Lt t) :=
  [(sw (w, ch w), sx (w, ch w)), (tslot ch τ, other ch τ)]

/-- `RowGood` and `OneLinkAll` in the state `St R N`; `T` are the tree vertices -/
structure Gd (d : TargetData t K) (ch : Fin t → Bool) (T : Set (Fin t)) (R : Set (Ct t)) (N : Set (Fin t))
    (r : Row (Lt t)) : Prop where
  one : ∃ s t, OneLink (d.St ch R N) r s t
  con : ∀ a b, s(a, b) ∈ contacts r → ¬ SamePiece (d.St ch R N) a.1 b.1 ∨
    ∃ v ∈ T, ∀ b', ¬ SamePiece (d.St ch (insert (v, b') R) N) a.1 b.1
  tight : ∃ s t, OneLinkAll (d.St ch R N) r s t

theorem cutEnd_visit {α : Type} {r : Row α} {u : End α} (h : CutEnd r u) : ∃ v ∈ r, u = v.1 ∨ u = v.2 := by
  obtain ⟨w, v, hv, h⟩ := h
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨v, hv, Or.inl h⟩
  · exact ⟨v, hv, Or.inr h⟩

/-- if the two ends at each cut are on different pieces, the only link is one between different cuts -/
theorem tight_of {α : Type} {H : Links α} {r : Row α} {s t : End α} (h : OneLink H r s t)
    (h' : ∀ v ∈ r, ¬ SamePiece H v.1.1 v.2.1) : OneLinkAll H r s t := by
  intro u w hu hw hne hp
  obtain ⟨v, hv, h1⟩ := cutEnd_visit hu
  obtain ⟨v', hv', h2⟩ := cutEnd_visit hw
  by_cases e : v = v'
  · subst e
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · exact absurd hp (h' v hv)
    · exact absurd (.symm _ _ hp) (h' v hv)
    · exact absurd rfl hne
  · exact h v hv v' hv' e u w h1 h2 hp

variable {T : Set (Fin t)} {R : Set (Ct t)} {N : Set (Fin t)}

theorem swap_not {G : Set (Ct t) → Links (Lt t)} {a b : Lt t}
    (h : ¬ SamePiece (G R) a b ∨ ∃ v ∈ T, ∀ b', ¬ SamePiece (G (insert (v, b') R)) a b) :
    ¬ SamePiece (G R) b a ∨ ∃ v ∈ T, ∀ b', ¬ SamePiece (G (insert (v, b') R)) b a := by
  rcases h with h | ⟨v, hv, h⟩
  · exact Or.inl fun h' => h (.symm _ _ h')
  · exact Or.inr ⟨v, hv, fun b' h' => h b' (.symm _ _ h')⟩

/-- the ends at a finished cut are separated on the line -/
theorem cut_sep (hN : ∀ k ∈ N, ∀ b, (k, b) ∈ R) {R' : Set (Ct t)} (hR : R ⊆ R') {a : Ct t} (ha : a ∈ d.cutsIn)
    (haR : a ∉ R) (haR' : a ∈ R') : ¬ SamePiece (d.St ch R' N) (sw a).1 (sx a).1 := by
  intro h
  have h1 := brk_iff (fun k hk b => hR (hN k hk b)) (brk_of_mem haR') (fun h => absurd h (sw_ne a))
    (fun _ h => haR (hN _ h a.2)) h
  have h0 := d.pos_of (Or.inl ha)
  obtain ⟨i, _ | _⟩ := a
  · have := pos_sw_f (i := i) h0; rw [pos_sx, ps_f] at h1; dsimp only at h1 ⊢; omega
  · have := pos_sw_t i; rw [pos_sx, ps_t] at h1; dsimp only at h1 ⊢; omega

theorem one_single {H : Links (Lt t)} {v : Visit (Lt t)} (s : End (Lt t)) : OneLink H [v] s s :=
  fun _ hv _ hv' h => absurd ((List.mem_singleton.1 hv).trans (List.mem_singleton.1 hv').symm) h

theorem gd_one (hN : ∀ k ∈ N, ∀ b, (k, b) ∈ R) {a : Ct t} (ha : a ∈ d.cutsIn) (haR : a ∉ R) :
    Gd d ch T (R ∪ {a}) N [(sw a, sx a)] where
  one := ⟨sw a, sw a, one_single _⟩
  con := by simp [contacts]
  tight := ⟨sw a, sw a, tight_of (one_single _) (by
    intro v hv
    rw [List.mem_singleton.1 hv]
    exact cut_sep hN Set.subset_union_left ha haR (by simp))⟩

theorem at_ring {G : Links (Lt t)} {v : Visit (Lt t)} {a : Ct t} (h : At v a)
    (h' : ¬ SamePiece G (sw a).1 (sx a).1) : ¬ SamePiece G v.1.1 v.2.1 := by
  rcases h with rfl | rfl
  · exact h'
  · exact fun h => h' (.symm _ _ h)

/-- the first row of a cycle -/
theorem gd_first (hN : ∀ k ∈ N, ∀ b, (k, b) ∈ R) {w : Fin t} {τ : Tg t} (ha : (w, ch w) ∈ d.cutsIn)
    (ha' : inc ch τ ∈ d.cutsIn) (haR : (w, ch w) ∉ R) (ha'R : inc ch τ ∉ R) (hne : inc ch τ ≠ (w, ch w))
    (hC : d.SepBy (R ∪ {(w, ch w), inc ch τ}) (3 * w) (pos (tslot ch τ).1) ∨
      ∃ v ∈ T, ∀ b, d.SepBy (insert (v, b) (R ∪ {(w, ch w), inc ch τ})) (3 * w) (pos (tslot ch τ).1)) :
    Gd d ch T (R ∪ {(w, ch w), inc ch τ}) N (rowA ch w τ) := by
  have key : ∀ {c : Ct t} {u : End (Lt t)}, (c ∉ R) → (u = sw c ∨ u = sx c) → u.1.2 = 0 → u.1.1 ∉ N := by
    rintro c u hc (rfl | rfl) h
    · exact absurd h (sw_ne c)
    · exact fun h => hc (hN _ h c.2)
  have hN' : ∀ {R'}, R ⊆ R' → ∀ k ∈ N, ∀ b, (k, b) ∈ R' := fun h k hk b => h (hN k hk b)
  have hsub : R ⊆ R ∪ {(w, ch w), inc ch τ} := Set.subset_union_left
  have ha0 := d.pos_of (Or.inl ha)
  have ha0' := d.pos_of (Or.inl ha')
  have hat := at_inc ch τ
  have e1 : tslot ch τ = sw (inc ch τ) ∨ tslot ch τ = sx (inc ch τ) := hat.ends (Or.inl rfl)
  have con : ∀ {R'}, R ⊆ R' → d.SepBy R' (3 * w) (pos (tslot ch τ).1) →
      ¬ SamePiece (d.St ch R' N) (sx (w, ch w)).1 (tslot ch τ).1 := by
    rintro R' h ⟨P, hP, hP'⟩ h'
    have := brk_iff (hN' h) hP (key haR (Or.inr rfl)) (key ha'R e1) h'
    rw [pos_sx] at this
    dsimp only at this
    omega
  have ring : ∀ v ∈ rowA ch w τ, ¬ SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) v.1.1 v.2.1 := by
    intro v hv
    simp only [rowA, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact cut_sep hN hsub ha haR (by simp)
    · exact at_ring hat (cut_sep hN hsub ha' ha'R (by simp))
  suffices one : ∃ s t, OneLink (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) (rowA ch w τ) s t by
    refine ⟨one, ?_, by obtain ⟨s, t, h⟩ := one; exact ⟨s, t, tight_of h ring⟩⟩
    intro a b hab
    have hab' : s(a, b) = s(sx (w, ch w), tslot ch τ) := by simpa [rowA, contacts] using hab
    have H : ¬ SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) (sx (w, ch w)).1 (tslot ch τ).1 ∨
        ∃ v ∈ T, ∀ b', ¬ SamePiece (d.St ch (insert (v, b') (R ∪ {(w, ch w), inc ch τ})) N)
          (sx (w, ch w)).1 (tslot ch τ).1 := by
      rcases hC with h | ⟨v, hv, h⟩
      · exact Or.inl (con hsub h)
      · exact Or.inr ⟨v, hv, fun b' => con (hsub.trans (Set.subset_insert _ _)) (h b')⟩
    rcases Sym2.eq_iff.1 hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact H
    · exact swap_not (G := fun R => d.St ch R N) H
  have hP1 : d.Brk (R ∪ {(w, ch w), inc ch τ}) (ps (w, ch w)) := brk_of_mem (by simp)
  have hP2 : d.Brk (R ∪ {(w, ch w), inc ch τ}) (ps (inc ch τ)) := brk_of_mem (by simp)
  have hps : ps (inc ch τ) ≠ ps (w, ch w) := fun h => hne (ps_inj h)
  have main : ∀ u z, (u = sw (w, ch w) ∨ u = sx (w, ch w)) → (z = sw (inc ch τ) ∨ z = sx (inc ch τ)) →
      SamePiece (d.St ch (R ∪ {(w, ch w), inc ch τ}) N) u.1 z.1 →
      (ps (w, ch w) < ps (inc ch τ) ∧ u = re (w, ch w) ∧ z = le (inc ch τ)) ∨
      (ps (inc ch τ) < ps (w, ch w) ∧ u = le (w, ch w) ∧ z = re (inc ch τ)) := by
    intro u z hu hz h
    have h1 := brk_iff (hN' hsub) hP1 (key haR hu) (key ha'R hz) h
    have h2 := brk_iff (hN' hsub) hP2 (key haR hu) (key ha'R hz) h
    rcases ends_pos ha0 hu with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases ends_pos ha0' hz with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · omega
    · exact Or.inl ⟨by omega, h4, h6⟩
    · exact Or.inr ⟨by omega, h4, h6⟩
    · omega
  rcases lt_or_gt_of_ne hps with h | h
  · refine ⟨le (w, ch w), re (inc ch τ), oneLink_two (Or.inl rfl) hat fun u z hu hz hp => ?_⟩
    rcases main u z hu hz hp with ⟨h1, -, -⟩ | ⟨-, rfl, rfl⟩
    · omega
    · rfl
  · refine ⟨re (w, ch w), le (inc ch τ), oneLink_two (Or.inl rfl) hat fun u z hu hz hp => ?_⟩
    rcases main u z hu hz hp with ⟨-, rfl, rfl⟩ | ⟨h1, -, -⟩
    · rfl
    · omega

end TargetData
end Pancake.FT
