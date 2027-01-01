import PancakeBounds.ThreeLay
import PancakeBounds.AdaptBound

/-!
# The layout is fair, and the number of its blocks
-/

namespace Pancake.Three
open Pancake.FT Pancake.FT.Long Pancake.FT.Adapt

namespace Dat
variable {D : Dat} {n K : ℕ} {d : Line (Fin n) n K} {p : Equiv.Perm ℤ}

section
variable (hF : D.Fine n p)
include hF

/-- the letters that are in no block -/
theorem no_block {z : ℤ} (h : ¬ ∃ j, D.Op n p j z) : D.Fr n z ∨ ∃ e, D.DE n p e ∧ (z = e ∨ z = e + 1) := by
  have h0 : ¬ D.RL z := by rintro ⟨m, hm, i, hi, e⟩; exact h ⟨m, .inl ⟨hm, i, hi, e⟩⟩
  by_cases h1 : D.BE n z
  · right
    have hP : D.PP n z := ⟨h1, h0, fun h2 => h0 ((BE.rl hF h1).2 h2)⟩
    refine ⟨z, ?_, .inl rfl⟩
    by_contra h2; exact h ⟨z, .inr ⟨hP, h2, .inl rfl⟩⟩
  by_cases h2 : D.BE n (z - 1)
  · right
    have hP : D.PP n (z - 1) := ⟨h2, fun h3 => h0 (by have := (BE.rl hF h2).1 h3; rwa [sub_add_cancel] at this), by rwa [sub_add_cancel]⟩
    refine ⟨z - 1, ?_, .inr (by omega)⟩
    by_contra h3; exact h ⟨z - 1, .inr ⟨hP, h3, .inr (.inl (by omega))⟩⟩
  exact .inl ⟨h0, h1, h2⟩

theorem gl_same {j j' x : ℤ} (h : D.Gl n p j x) (h' : D.Gl n p j' (x + 1)) : j = j' :=
  Op.uniq hF (Gl.op hF h).2 (Gl.op hF h').1

/-- along a block of a shape all letters are listed in the same direction -/
theorem dir_const {m : ℤ} (hm : m ∈ D.Cen) : ∀ B ∈ (D.S m).blk, ∀ i ∈ B, ∀ i' ∈ B, D.dir m i = D.dir m i' := by
  intro B hB
  have key : ∀ (C : List ℕ), (∀ i i', [i, i'] <:+: C → D.dir m i' = D.dir m i) → ∀ i ∈ C, ∀ j, C.head? = some j → D.dir m i = D.dir m j := by
    intro C
    induction C with
    | nil => intro _ i hi; simp at hi
    | cons a C ih =>
      intro h i hi j hj
      simp only [List.head?_cons, Option.some.injEq] at hj; subst hj
      rcases List.mem_cons.1 hi with rfl | hi
      · rfl
      · cases C with
        | nil => simp at hi
        | cons b C =>
          rw [ih (fun i i' h1 => h i i' (h1.trans (List.suffix_cons a _).isInfix)) i hi b rfl]
          exact h a b ⟨[], C, by simp⟩
  intro i hi i' hi'
  obtain ⟨j, hj⟩ : ∃ j, B.head? = some j := by cases B with
    | nil => simp at hi
    | cons a B => exact ⟨a, rfl⟩
  have h1 := key B fun i i' h => ((hF.ins m hm).run B hB i i' h).1
  rw [h1 i hi j hj, h1 i' hi' j hj]

/-- a letter of a shape that is not glued to the next one is at the right end of its block -/
theorem right_end {m : ℤ} (hm : m ∈ D.Cen) {B : List ℕ} (hB : B ∈ (D.S m).blk) {i : ℕ} (hi : i ∈ B) (h : ¬ D.Gl n p m (D.g m i)) :
    (D.dir m i = true ∧ B.getLast? = some i) ∨ (D.dir m i = false ∧ B.head? = some i) := by
  cases hd : D.dir m i with
  | true =>
    refine .inl ⟨rfl, (last_or hi).resolve_right ?_⟩
    rintro ⟨k, hk⟩
    exact h (.inl ⟨hm, B, hB, i, k, hk, .inl ⟨hd, rfl⟩⟩)
  | false =>
    refine .inr ⟨rfl, (head_or hi).resolve_right ?_⟩
    rintro ⟨k, hk⟩
    exact h (.inl ⟨hm, B, hB, k, i, hk, .inr ⟨((hF.ins m hm).run B hB k i hk).1 ▸ hd, rfl⟩⟩)
theorem left_end {m : ℤ} (hm : m ∈ D.Cen) {B : List ℕ} (hB : B ∈ (D.S m).blk) {i : ℕ} (hi : i ∈ B) (h : ¬ D.Gl n p m (D.g m i - 1)) :
    (D.dir m i = true ∧ B.head? = some i) ∨ (D.dir m i = false ∧ B.getLast? = some i) := by
  have hI := hF.ins m hm
  cases hd : D.dir m i with
  | true =>
    refine .inl ⟨rfl, (head_or hi).resolve_right ?_⟩
    rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := hI.run B hB k i hk
    rw [hd] at h1
    rcases h2 with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h (.inl ⟨hm, B, hB, k, i, hk, .inl ⟨h1.symm, by omega⟩⟩)
    · rw [h2] at h1; simp at h1
  | false =>
    refine .inr ⟨rfl, (last_or hi).resolve_right ?_⟩
    rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := hI.run B hB i k hk
    rcases h2 with ⟨h2, -⟩ | ⟨-, h2⟩
    · rw [hd] at h2; simp at h2
    · exact h (.inl ⟨hm, B, hB, i, k, hk, .inr ⟨hd, by omega⟩⟩)

/-- **No block is crossed.** -/
theorem uncrossed {A E : ℤ} (hA : ¬ ∃ j, D.Op n p j A) (hE : ¬ ∃ j, D.Op n p j E) (h0 : 0 ≤ A) (h1 : E + 1 < n) (hAE : A + 3 ≤ E)
    (hg : ∀ x, A < x → x + 1 < E → ∃ j, D.Gl n p j x) (h2 : p (E - 1) = A) : p (A + 1) ≠ E := by
  intro h3
  obtain ⟨j, hj⟩ := hg (A + 1) (by omega) (by omega)
  have hall : ∀ k : ℕ, A + 1 + k + 1 < E → D.Gl n p j (A + 1 + k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hj
    | succ k ih =>
      intro h
      have h4 := ih (by push_cast at h; omega)
      obtain ⟨j', h5⟩ := hg (A + 1 + (k + 1 : ℕ)) (by omega) (by omega)
      have h6 : A + 1 + ((k + 1 : ℕ) : ℤ) = A + 1 + k + 1 := by push_cast; ring
      rw [h6] at h5 ⊢
      rwa [gl_same hF h4 h5]
  have hgl : ∀ x, A < x → x + 1 < E → D.Gl n p j x := fun x hx hx' => by
    have := hall (x - A - 1).toNat (by omega)
    rwa [show A + 1 + ((x - A - 1).toNat : ℤ) = x by omega] at this
  have hop : ∀ x, A < x → x < E → D.Op n p j x := fun x hx hx' => by
    by_cases h4 : x + 1 < E
    · exact (Gl.op hF (hgl x hx h4)).1
    · have := (Gl.op hF (hgl (x - 1) (by omega) (by omega))).2
      rwa [sub_add_cancel] at this
  by_cases hjC : j ∈ D.Cen
  · have hI := hF.ins j hjC
    obtain ⟨i, hi, e⟩ := cen_op hF hjC (hop (A + 1) (by omega) (by omega))
    obtain ⟨B, hB, hiB⟩ := hI.ok.2 i hi
    have walk : ∀ k : ℕ, A + 1 + k < E → ∃ i' ∈ B, D.g j i' = A + 1 + k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨i, hiB, by simpa using e⟩
      | succ k ih =>
        intro h
        obtain ⟨i', hi', e'⟩ := ih (by push_cast at h; omega)
        have h4 := hgl (A + 1 + k) (by omega) (by push_cast at h; omega)
        rcases h4 with ⟨-, B', hB', k₁, k₂, hk, h5⟩ | ⟨h5, -⟩
        swap; · exact absurd hjC (PP.not_cen hF h5)
        have a1 : k₁ ∈ B' := hk.subset (by simp)
        have a2 : k₂ ∈ B' := hk.subset (by simp)
        have hi'k := hI.ok.1 B hB i' hi'
        rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · obtain rfl : k₁ = i' := hI.inj _ (hI.ok.1 B' hB' _ a1) _ hi'k (by omega)
          obtain rfl := hI.inn.2.2.1 B hB B' hB' _ hi' a1
          refine ⟨k₂, a2, ?_⟩
          rcases (hI.run B hB _ _ hk).2 with ⟨-, h7⟩ | ⟨h7, -⟩
          · push_cast; omega
          · rw [h5] at h7; simp at h7
        · obtain rfl : k₂ = i' := hI.inj _ (hI.ok.1 B' hB' _ a2) _ hi'k (by omega)
          obtain rfl := hI.inn.2.2.1 B hB B' hB' _ hi' a2
          refine ⟨k₁, a1, ?_⟩
          rcases (hI.run B hB _ _ hk).2 with ⟨h7, -⟩ | ⟨-, h7⟩
          · rw [h5] at h7; simp at h7
          · push_cast; omega
    obtain ⟨i', hi', e'⟩ := walk (E - 1 - A - 1).toNat (by omega)
    have e' : D.g j i' = E - 1 := by omega
    have l1 := left_end hF hjC hB hiB fun h => hA ⟨j, by have := (Gl.op hF h).1; rwa [e, add_sub_cancel_right] at this⟩
    have l2 := right_end hF hjC hB hi' fun h => hE ⟨j, by have := (Gl.op hF h).2; rwa [e', sub_add_cancel] at this⟩
    have l3 := dir_const hF hjC B hB i hiB i' hi'
    have bA : Ball p 16 j A := by
      have := (hI.ball i hi).sub1
      rw [e, add_sub_cancel_right] at this
      exact this.mono (by omega)
    have bE : Ball p 16 j E := by
      have := (hI.ball i' (hI.ok.1 B hB i' hi')).add1
      rw [e', sub_add_cancel] at this
      exact this.mono (by omega)
    have sA : Sgl D.ψ (D.S j) (D.g j) A := by
      by_contra h; obtain ⟨k, hk, -⟩ := near_block hF hjC bA h; exact hA ⟨k, hk⟩
    have sE : Sgl D.ψ (D.S j) (D.g j) E := by
      by_contra h; obtain ⟨k, hk, -⟩ := near_block hF hjC bE h; exact hE ⟨k, hk⟩
    rcases l1 with ⟨m1, m2⟩ | ⟨m1, m2⟩ <;> rcases l2 with ⟨m3, m4⟩ | ⟨m3, m4⟩
    · refine hI.uncr B hB i i' (A + 1) (E - 1) m2 m4 (.inl ⟨m1, e.symm, e'.symm⟩) (by rwa [add_sub_cancel_right]) (by rwa [sub_add_cancel]) (by omega) (by omega)
    · rw [l3, m3] at m1; simp at m1
    · rw [l3, m3] at m1; simp at m1
    · refine hI.uncr B hB i' i (A + 1) (E - 1) m4 m2 (.inr ⟨m3, e.symm, e'.symm⟩) (by rwa [add_sub_cancel_right]) (by rwa [sub_add_cancel]) (by omega) (by omega)
  · have hl : ∀ x, D.Gl n p j x → D.PP n j ∧ ¬ D.DE n p j ∧ (x = j ∨ D.XE n p j ∧ (x = j - 1 ∨ x = j + 1)) := by
      rintro x (⟨h, -⟩ | h)
      · exact absurd h hjC
      · exact h
    obtain ⟨hP, hD, h4⟩ := hl _ hj
    have hPj : ∀ x, x = j ∨ x = j + 1 ∨ D.XE n p j ∧ (x = j - 1 ∨ x = j + 2) → D.Op n p j x := fun x h => .inr ⟨hP, hD, h⟩
    by_cases hX : D.XE n p j
    · have h5 : A + 2 = j := by
        by_contra h5
        exact hA ⟨j, hPj _ (by simp only [hX, true_and] at h4 ⊢; omega)⟩
      have h6 : E = j + 3 := by
        have a1 : ∀ x, D.Op n p j x → x ≤ j + 2 := by
          rintro x (⟨h, -⟩ | ⟨-, -, h⟩)
          · exact absurd h hjC
          · omega
        have a2 := a1 (E - 1) (hop _ (by omega) (by omega))
        by_contra h6
        exact hE ⟨j, hPj _ (by simp only [hX, true_and]; omega)⟩
      have hC := hX.1
      obtain ⟨-, c1, c2, c3, c4, c5, c6⟩ := hC
      refine hX.2 ⟨hX.1, ?_, ?_⟩
      · rcases no_block hF hA with h7 | ⟨e, h7, h8 | h8⟩
        · rwa [show j - 2 = A by omega]
        · exact absurd h7.1.1.1 (by rw [← h8, show A = j - 1 - 1 by omega]; exact c3.2.2)
        · have h9 := h7.1.2.2.2.2.2.2
          rw [show e + 2 = j - 1 by omega, ← c5] at h9
          have := p.injective h9; omega
      · rcases no_block hF hE with h7 | ⟨e, h7, h8 | h8⟩
        · rwa [show j + 3 = E by omega]
        · have h9 := h7.1.2.2.2.2.2.1
          rw [show e - 1 = j + 2 by omega, ← c6] at h9
          have := p.injective h9; omega
        · exact absurd h7.1.1.1 (by rw [show e = j + 2 by omega]; exact c4.2.1)
    · have h5 : j = A + 1 := by simp only [hX, false_and, or_false] at h4; omega
      have h6 : E = A + 3 := by
        by_contra h6
        have := (hl _ (hgl (A + 2) (by omega) (by omega))).2.2
        simp only [hX, false_and, or_false] at this; omega
      have hC : D.CE n p j := by
        refine ⟨hP, by omega, by omega, ?_, ?_, by rw [show j + 1 = E - 1 by omega, h2]; omega, by rw [h5, h3]; omega⟩
        · rw [show j - 1 = A by omega]
          rcases no_block hF hA with h7 | ⟨e, h7, h8 | h8⟩
          · exact h7
          · have a1 := h7.1.1.1.2.2.2; have a2 := hP.1.2.2.1
            rw [show e + 1 = j by omega, a2] at a1; omega
          · exact absurd hP.1 (by have := h7.1.2.2.2.2.1.2.1; rwa [show e + 2 = j by omega] at this)
        · rw [show j + 2 = E by omega]
          rcases no_block hF hE with h7 | ⟨e, h7, h8 | h8⟩
          · exact h7
          · exact absurd hP.1 (by have := h7.1.2.2.2.1.2.2; rwa [show e - 1 - 1 = j by omega] at this)
          · have a1 := h7.1.1.1.2.2.1; have a2 := hP.1.2.2.2
            rw [show e = j + 1 by omega, a2] at a1; omega
      exact hX ⟨hC, hD⟩
end

/-! ### Neighbouring letters that are in no block -/

variable (D) in
/-- the phase goes on in the normal way after the letter `x` -/
def Rg (x : ℤ) : Prop := (rr D.ψ x = 0 → rr D.ψ (x + 1) = 1) ∧ (rr D.ψ x = 1 → rr D.ψ (x + 1) = 2) ∧ (rr D.ψ x = 2 → rr D.ψ (x + 1) = 2 → x ∈ D.Cen)

section
variable (hF : D.Fine n p)
include hF

theorem fr_zero {z : ℤ} (h : D.Fr n z) (h1 : D.Rg z) (h2 : D.Rg (z - 1)) (h3 : 1 ≤ z) (h4 : z + 2 < n) : rr D.ψ z = 0 := by
  rw [Rg, sub_add_cancel] at h2
  rcases rr_cases D.ψ z with h5 | h5 | h5
  · exact h5
  · exact absurd ⟨by omega, by omega, h5, h1.2.1 h5⟩ h.2.1
  · rcases rr_cases D.ψ (z - 1) with h6 | h6 | h6
    · rw [h2.1 h6] at h5; omega
    · exact absurd ⟨by omega, by omega, h6, by rwa [sub_add_cancel]⟩ h.2.2
    · have h7 := h2.2.2 h6 h5
      obtain ⟨i, hi, e⟩ := (hF.ins _ h7).right
      exact absurd ⟨z - 1, h7, i, hi, by omega⟩ h.1

theorem free_zero {z : ℤ} (h : ¬ ∃ j, D.Op n p j z) (hr : ∀ x, z - 4 ≤ x → x ≤ z → D.Rg x) (h3 : 5 ≤ z) (h4 : z + 2 < n) : rr D.ψ z = 0 := by
  rcases no_block hF h with h5 | ⟨e, h5, h6⟩
  · exact fr_zero hF h5 (hr _ (by omega) (by omega)) (hr _ (by omega) (by omega)) (by omega) h4
  · exfalso
    have a1 := fr_zero hF h5.1.2.2.2.1 (hr _ (by omega) (by omega)) (hr _ (by omega) (by omega)) (by omega) (by omega)
    have a2 := fr_zero hF h5.2.1 (hr _ (by omega) (by omega)) (hr _ (by omega) (by omega)) (by omega) (by omega)
    have a3 := (hr (e - 2) (by omega) (by omega)).1 a2
    rw [show e - 2 + 1 = e - 1 by ring] at a3; omega

/-- neighbouring letters without block are rare -/
theorem alt_card : {a : Fin n | (¬ ∃ j, D.Op n p j ((a : ℕ) : ℤ)) ∧ ¬ ∃ j, D.Op n p j (((a : ℕ) : ℤ) + 1)}.ncard ≤
    7 * {x : ℤ | 0 ≤ x ∧ x < n ∧ ¬ D.Rg x}.ncard + 9 := by
  classical
  set I := {x : ℤ | 0 ≤ x ∧ x < n ∧ ¬ D.Rg x}
  have hI : I.Finite := (Set.finite_Icc (0 : ℤ) n).subset fun x hx => ⟨hx.1, hx.2.1.le⟩
  let T : ℕ → Set (Fin n) := fun t => {a | ((a : ℕ) : ℤ) - 4 + t ∈ I}
  have hT : ∀ t, (T t).ncard ≤ I.ncard := fun t => by
    refine Set.ncard_le_ncard_of_injOn (fun a : Fin n => ((a : ℕ) : ℤ) - 4 + t) (fun a ha => ha) (fun a _ b _ h => Fin.ext ?_) hI
    simp only at h; omega
  let U : Set (Fin n) := {a | (a : ℕ) < 5} ∪ {a | n ≤ (a : ℕ) + 4}
  have hU : U.ncard ≤ 9 := by
    refine (Set.ncard_union_le _ _).trans ?_
    have h1 : {a : Fin n | (a : ℕ) < 5}.ncard ≤ 5 := by
      have := Set.ncard_le_ncard_of_injOn (s := {a : Fin n | (a : ℕ) < 5}) (t := (Finset.range 5 : Set ℕ)) (fun a : Fin n => (a : ℕ)) (fun a ha => by simpa using ha)
        (fun a _ b _ h => Fin.ext h) (Finset.finite_toSet _)
      rwa [Set.ncard_coe_finset, Finset.card_range] at this
    have h2 : {a : Fin n | n ≤ (a : ℕ) + 4}.ncard ≤ 4 := by
      have := Set.ncard_le_ncard_of_injOn (s := {a : Fin n | n ≤ (a : ℕ) + 4}) (t := (Finset.range 4 : Set ℕ)) (fun a : Fin n => n - 1 - (a : ℕ))
        (fun a ha => by have h3 : n ≤ (a : ℕ) + 4 := ha; have := a.2; simp; omega)
        (fun a _ b _ h => Fin.ext (by have h4 : n - 1 - (a : ℕ) = n - 1 - (b : ℕ) := h; have := a.2; have := b.2; omega)) (Finset.finite_toSet _)
      rwa [Set.ncard_coe_finset, Finset.card_range] at this
    omega
  have hsub : {a : Fin n | (¬ ∃ j, D.Op n p j ((a : ℕ) : ℤ)) ∧ ¬ ∃ j, D.Op n p j (((a : ℕ) : ℤ) + 1)} ⊆
      U ∪ (T 0 ∪ (T 1 ∪ (T 2 ∪ (T 3 ∪ (T 4 ∪ T 5))))) := by
    rintro a ⟨h1, h2⟩
    by_contra h3
    simp only [U, Set.mem_union, not_or, Set.mem_ofPred_eq] at h3
    obtain ⟨⟨h4, h5⟩, t0, t1, t2, t3, t4, t5⟩ := h3
    have hr : ∀ x, ((a : ℕ) : ℤ) - 4 ≤ x → x ≤ (a : ℕ) + 1 → D.Rg x := by
      intro x hx hx'
      by_contra hn
      have hxI : x ∈ I := ⟨by omega, by omega, hn⟩
      have hc : x = ((a : ℕ) : ℤ) - 4 + (0 : ℕ) ∨ x = ((a : ℕ) : ℤ) - 4 + (1 : ℕ) ∨ x = ((a : ℕ) : ℤ) - 4 + (2 : ℕ) ∨ x = ((a : ℕ) : ℤ) - 4 + (3 : ℕ) ∨
        x = ((a : ℕ) : ℤ) - 4 + (4 : ℕ) ∨ x = ((a : ℕ) : ℤ) - 4 + (5 : ℕ) := by omega
      rcases hc with h | h | h | h | h | h <;> rw [h] at hxI
      exacts [t0 hxI, t1 hxI, t2 hxI, t3 hxI, t4 hxI, t5 hxI]
    have b1 := free_zero hF h1 (fun x hx hx' => hr x (by omega) (by omega)) (by omega) (by omega)
    have b2 := free_zero hF h2 (fun x hx hx' => hr x (by omega) (by omega)) (by omega) (by omega)
    have b3 := (hr _ (by omega) (by omega)).1 b1
    omega
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  have u0 := Set.ncard_union_le U (T 0 ∪ (T 1 ∪ (T 2 ∪ (T 3 ∪ (T 4 ∪ T 5)))))
  have u1 := Set.ncard_union_le (T 0) (T 1 ∪ (T 2 ∪ (T 3 ∪ (T 4 ∪ T 5))))
  have u2 := Set.ncard_union_le (T 1) (T 2 ∪ (T 3 ∪ (T 4 ∪ T 5)))
  have u3 := Set.ncard_union_le (T 2) (T 3 ∪ (T 4 ∪ T 5))
  have u4 := Set.ncard_union_le (T 3) (T 4 ∪ T 5)
  have u5 := Set.ncard_union_le (T 4) (T 5)
  have := hT 0; have := hT 1; have := hT 2; have := hT 3; have := hT 4; have := hT 5
  omega
end

/-- **The layout is fair.** -/
theorem fair (hF : D.Fine n p) (hd : Stk n K d p) {M : ℕ} (f : Fin n → Fin M) :
    ((D.lay hF hd).coarse f).Fair (7 * {x : ℤ | 0 ≤ x ∧ x < n ∧ ¬ D.Rg x}.ncard + 9) where
  all a ha := (hd.kept a).2 ha
  next := by
    rintro x ⟨j, hj⟩
    have := (Op.range hF (Gl.op hF hj).2).2.2; omega
  alt := by
    refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (alt_card hF)
    rintro a ⟨h1, b, hb, h2⟩
    refine ⟨fun h => h1 ((lay_Bl hF hd).2 h), fun h => h2 ((lay_Bl hF hd).2 ?_)⟩
    rwa [show ((b : ℕ) : ℤ) = (a : ℕ) + 1 by exact_mod_cast hb]
  free := by
    intro a b ha hb hab hg hak hbk h1 h2
    have ha' : ¬ ∃ j, D.Op n p j ((a : ℕ) : ℤ) := fun h => ha ((lay_Bl hF hd).2 h)
    have hb' : ¬ ∃ j, D.Op n p j ((b : ℕ) : ℤ) := fun h => hb ((lay_Bl hF hd).2 h)
    have p1 := hd.above a ((hd.kept a).1 hak)
    have p2 := hd.above b ((hd.kept b).1 hbk)
    have hab' : (a : ℕ) < b := hab
    have hbn : (b : ℕ) + 1 < n := by
      by_contra h3
      have h4 := b.2
      obtain ⟨c, hc⟩ := d.pos.surjective ⟨n - 1, by have := hd.pos; omega⟩
      have h5 : (d.pos c : ℕ) = n - 1 := by rw [hc]
      have h6 := hd.bot c (by omega)
      have h7 : b = c := Fin.ext (by omega)
      have h8 := (hd.kept b).1 hbk
      rw [h7] at h8; omega
    have e1 : ((d.nx a : ℕ) : ℤ) = (b : ℕ) - 1 := by omega
    have e2 : ((d.nx b : ℕ) : ℤ) = (a : ℕ) + 1 := by omega
    rw [e1] at p1; rw [e2] at p2
    have h3 : (a : ℕ) + 3 ≤ b := by
      by_contra h3
      have h4 : (b : ℕ) = a + 1 ∨ (b : ℕ) = a + 2 := by omega
      rcases h4 with h4 | h4
      · have h5 := d.pos_nx hak
        rw [show d.nx a = a from Fin.ext (by omega)] at h5; omega
      · rw [show ((b : ℕ) : ℤ) - 1 = (a : ℕ) + 1 by omega, p2] at p1; omega
    refine uncrossed hF ha' hb' (by omega) (by omega) (by omega) (fun x hx hx' => ?_) p1 p2
    have h4 := fz_val hd.pos (by omega : 0 ≤ x) (by omega)
    obtain ⟨j, hj⟩ := hg (fz hd.pos x) (by rw [Fin.lt_def]; omega) (by omega)
    exact ⟨j, by rwa [h4] at hj⟩

/-! ### The size of the operations -/

theorem _root_.Pancake.Three.ball_card (p : Equiv.Perm ℤ) (x : ℤ) : ∀ k : ℕ, ∃ s : Finset ℤ, s.card ≤ 5 ^ k ∧ ∀ y, Ball p k x y → y ∈ s := by
  intro k
  induction k with
  | zero => exact ⟨{x}, by simp, fun y hy => by simpa using (show x = y from hy).symm⟩
  | succ k ih =>
    obtain ⟨s, h1, h2⟩ := ih
    refine ⟨s.biUnion fun z => {z, z + 1, z - 1, p z, p.symm z}, ?_, ?_⟩
    · refine (Finset.card_biUnion_le_card_mul _ _ 5 fun z _ => Finset.card_le_five).trans ?_
      rw [pow_succ]; exact Nat.mul_le_mul_right _ h1
    · rintro y ⟨z, hz, h⟩
      refine Finset.mem_biUnion.2 ⟨z, h2 z hz, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h with rfl | rfl | rfl | rfl | h
      · simp
      · simp
      · simp
      · simp
      · right; right; right; right; rw [← h, Equiv.symm_apply_apply]

open Classical in
theorem op_size (hF : D.Fine n p) (hd : Stk n K d p) (i : Fin n) :
    (Finset.univ.filter fun a => ((D.lay hF hd).coarse fun i => fz hd.pos (D.grp n p ((i : ℕ) : ℤ))).Bl a ∧
      ((D.lay hF hd).coarse fun i => fz hd.pos (D.grp n p ((i : ℕ) : ℤ))).own a = i).card ≤ 5 ^ 40 + 4 := by
  obtain ⟨s, h1, h2⟩ := ball_card p ((i : ℕ) : ℤ) 40
  have h3 : (Finset.Icc (((i : ℕ) : ℤ) - 1) ((i : ℕ) + 2)).card = 4 := by rw [Int.card_Icc]; omega
  refine (Finset.card_le_card_of_injOn (t := s ∪ Finset.Icc (((i : ℕ) : ℤ) - 1) ((i : ℕ) + 2)) (fun a : Fin n => ((a : ℕ) : ℤ)) ?_ ?_).trans
    ((Finset.card_union_le _ _).trans (by omega))
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
    obtain ⟨h4, h5⟩ := ha
    obtain ⟨j, hj⟩ := (lay_Bl hF hd).1 h4
    have hjr := (Op.range hF hj).1
    have h6 : fz hd.pos (D.grp n p j) = i := by
      rw [← h5]; show _ = fz hd.pos (D.grp n p _)
      rw [lay_own hF hd hj, fz_val hd.pos hjr.1 (by omega)]
    suffices h : ((a : ℕ) : ℤ) ∈ s ∪ Finset.Icc (((i : ℕ) : ℤ) - 1) ((i : ℕ) + 2) from h
    rw [Finset.mem_union]
    by_cases h7 : ∃ m ∈ D.Cen, ∃ x, Ball p 16 m x ∧ D.Op n p j x
    · rw [grp, dite_eq_left h7] at h6
      obtain ⟨hm, x, hx, hjx⟩ := h7.choose_spec
      set m := h7.choose
      have hmr := hF.inside m hm m ((Ball.zero m).mono (by omega))
      have h8 := fz_val hd.pos (by omega : 0 ≤ m) (by omega)
      rw [h6] at h8
      refine .inl (h2 _ ?_)
      rw [h8]
      by_cases hjC : j ∈ D.Cen
      · exact ((hx.trans (cen_ball hF hjC hjx).symm).trans (cen_ball hF hjC hj)).mono (by omega)
      · have a1 := op_near hjC hjx hj
        exact (hx.near (by omega) (by omega)).mono (by omega)
    · rw [grp, dite_eq_right h7] at h6
      have h8 := fz_val hd.pos hjr.1 (by omega : j < n)
      rw [h6] at h8
      refine .inr (Finset.mem_Icc.2 ?_)
      rcases hj with ⟨hjC, hj'⟩ | ⟨-, -, h9⟩
      · obtain ⟨k, hk, e⟩ := (hF.ins j hjC).mid
        exact absurd ⟨j, hjC, j, (Ball.zero j).mono (by omega), .inl ⟨hjC, k, hk, e⟩⟩ h7
      · omega
  · exact fun a _ b _ h => Fin.ext (by simpa using h)

/-! ### The number of blocks -/

variable (D) in
/-- a base pair `(e, e + 1)` in a block of the shape at `m` -/
def IsB (m : ℤ) (B : List ℕ) (e : ℤ) : Prop := rr D.ψ e = 1 ∧ ∃ i i', [i, i'] <:+: B ∧ ((D.dir m i = true ∧ D.g m i = e) ∨ (D.dir m i = false ∧ D.g m i' = e))

section
variable (hF : D.Fine n p)
include hF

omit hF in
theorem IsB.mem {m : ℤ} {B : List ℕ} {e : ℤ} (h : D.IsB m B e) : ∃ i ∈ B, D.g m i = e := by
  obtain ⟨-, i, i', h1, ⟨-, h2⟩ | ⟨-, h2⟩⟩ := h
  · exact ⟨i, h1.subset (by simp), h2⟩
  · exact ⟨i', h1.subset (by simp), h2⟩

theorem IsB.uniq {m m' : ℤ} (hm : m ∈ D.Cen) (hm' : m' ∈ D.Cen) {B B' : List ℕ} (hB : B ∈ (D.S m).blk) (hB' : B' ∈ (D.S m').blk) {e : ℤ}
    (h : D.IsB m B e) (h' : D.IsB m' B' e) : m = m' ∧ B = B' := by
  obtain ⟨i, hi, e1⟩ := h.mem; obtain ⟨i', hi', e2⟩ := h'.mem
  have hI := hF.ins m hm
  have hik := hI.ok.1 B hB i hi
  have hik' := (hF.ins m' hm').ok.1 B' hB' i' hi'
  obtain rfl := hF.disj m hm m' hm' i hik i' hik' (e1.trans e2.symm)
  obtain rfl := hI.inj i hik i' hik' (e1.trans e2.symm)
  exact ⟨rfl, hI.inn.2.2.1 B hB B' hB' i hi hi'⟩
end

open Classical in
/-- **The number of blocks** is at most the number of base pairs, minus one for each block with two base pairs. -/
theorem count (hF : D.Fine n p) (hd : Stk n K d p) (C₂ : Finset ℤ)
    (h₂ : ∀ m ∈ C₂, m ∈ D.Cen ∧ ∃ B ∈ (D.S m).blk, ∃ e e', e ≠ e' ∧ D.IsB m B e ∧ D.IsB m B e') :
    n + C₂.card ≤ (D.lay hF hd).gl.ncard + {a | ¬ (D.lay hF hd).Bl a}.ncard + {e : ℤ | 0 ≤ e ∧ e < n ∧ rr D.ψ e = 1}.ncard := by
  set L := D.lay hF hd
  set T := {e : ℤ | 0 ≤ e ∧ e < n ∧ rr D.ψ e = 1}
  have hT : T.Finite := (Set.finite_Icc (0 : ℤ) n).subset fun x hx => ⟨hx.1, hx.2.1.le⟩
  let La : Set (Fin n) := {x | L.Bl x ∧ x ∉ L.gl}
  have hn : n = L.gl.ncard + {a | ¬ L.Bl a}.ncard + La.ncard := by
    have h1 : (Set.univ : Set (Fin n)) = (L.gl ∪ {a | ¬ L.Bl a}) ∪ La := by
      ext x; simp only [La, Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      by_cases h1 : x ∈ L.gl <;> by_cases h2 : L.Bl x <;> simp [h1, h2]
    have h2 : Disjoint L.gl {a | ¬ L.Bl a} := Set.disjoint_left.2 fun x hx h => h (.inl hx)
    have h3 : Disjoint (L.gl ∪ {a | ¬ L.Bl a}) La := Set.disjoint_left.2 fun x hx h => hx.elim h.2 fun h' => h' h.1
    have h4 : (Set.univ : Set (Fin n)).ncard = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← Set.ncard_union_eq h2, ← Set.ncard_union_eq h3, ← h1, h4]
  -- a base pair in each block of a shape
  have hb : ∀ m B, ∃ e, m ∈ D.Cen → B ∈ (D.S m).blk → D.IsB m B e := fun m B => by
    by_cases h : m ∈ D.Cen ∧ B ∈ (D.S m).blk
    · obtain ⟨i, i', h1, h2 | h2⟩ := (hF.ins m h.1).base B h.2
      · exact ⟨D.g m i, fun _ _ => ⟨h2.2, i, i', h1, .inl ⟨h2.1, rfl⟩⟩⟩
      · exact ⟨D.g m i', fun _ _ => ⟨h2.2, i, i', h1, .inr ⟨h2.1, rfl⟩⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ch hch using hb
  have hE : ∀ x : Fin n, ∃ e, x ∈ La → (D.Op n p e ((x : ℕ) : ℤ) ∧ e ∉ D.Cen) ∨
      ∃ m ∈ D.Cen, ∃ B ∈ (D.S m).blk, ∃ i ∈ B, D.g m i = ((x : ℕ) : ℤ) ∧ e = ch m B := fun x => by
    by_cases hx : x ∈ La
    · obtain ⟨j, hj⟩ := (lay_Bl hF hd).1 hx.1
      by_cases hjC : j ∈ D.Cen
      · obtain ⟨i, hi, e⟩ := cen_op hF hjC hj
        obtain ⟨B, hB, hiB⟩ := (hF.ins j hjC).ok.2 i hi
        exact ⟨ch j B, fun _ => .inr ⟨j, hjC, B, hB, i, hiB, e, rfl⟩⟩
      · exact ⟨j, fun _ => .inl ⟨hj, hjC⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose E hE using hE
  have hO : ∀ m, ∃ e, m ∈ C₂ → ∃ B ∈ (D.S m).blk, D.IsB m B e ∧ e ≠ ch m B := fun m => by
    by_cases hm : m ∈ C₂
    · obtain ⟨-, B, hB, e, e', h1, h2, h3⟩ := h₂ m hm
      by_cases h4 : e = ch m B
      · exact ⟨e', fun _ => ⟨B, hB, h3, fun h5 => h1 (h4.trans h5.symm)⟩⟩
      · exact ⟨e, fun _ => ⟨B, hB, h2, h4⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose O hO using hO
  have hPP : ∀ {j x}, D.Op n p j x → j ∉ D.Cen → D.PP n j ∧ ¬ D.DE n p j ∧ (x = j ∨ x = j + 1 ∨ D.XE n p j ∧ (x = j - 1 ∨ x = j + 2)) := by
    rintro j x (⟨h, -⟩ | h) hj
    · exact absurd h hj
    · exact h
  have hIsT : ∀ m ∈ D.Cen, ∀ B ∈ (D.S m).blk, ∀ e, D.IsB m B e → e ∈ T ∧ D.RL e := fun m hm B hB e h => by
    obtain ⟨i, hi, e1⟩ := h.mem
    have hik := (hF.ins m hm).ok.1 B hB i hi
    have h1 := Op.range hF (.inl ⟨hm, i, hik, e1⟩ : D.Op n p m e)
    exact ⟨⟨h1.2.1, by omega, h.1⟩, m, hm, i, hik, e1⟩
  have hlast : ∀ x ∈ La, ∀ j, ¬ D.Gl n p j ((x : ℕ) : ℤ) := fun x hx j h => hx.2 ⟨j, h⟩
  have hET : ∀ x ∈ La, E x ∈ T := fun x hx => by
    rcases hE x hx with ⟨h1, h2⟩ | ⟨m, hm, B, hB, i, hi, -, h2⟩
    · have h3 := (hPP h1 h2).1.1; exact ⟨h3.1, by have := h3.2.1; omega, h3.2.2.1⟩
    · rw [h2]; exact (hIsT m hm B hB _ (hch m B hm hB)).1
  have hinj : Set.InjOn E La := by
    intro x hx y hy hxy
    have sym : ∀ x ∈ La, ∀ y ∈ La, E x = E y → (D.Op n p (E x) ((x : ℕ) : ℤ) ∧ E x ∉ D.Cen) →
        ¬ ∃ m ∈ D.Cen, ∃ B ∈ (D.S m).blk, ∃ i ∈ B, D.g m i = ((y : ℕ) : ℤ) ∧ E y = ch m B := by
      rintro x hx y hy hxy ⟨h1, h2⟩ ⟨m, hm, B, hB, i, hi, -, h3⟩
      have h4 := (hIsT m hm B hB _ (hch m B hm hB)).2
      rw [← h3, ← hxy] at h4
      exact (hPP h1 h2).1.2.1 h4
    rcases hE x hx with h1 | h1 <;> rcases hE y hy with h2 | h2
    · have key : ∀ x ∈ La, ∀ j, D.Op n p j ((x : ℕ) : ℤ) → j ∉ D.Cen → (D.XE n p j ∧ ((x : ℕ) : ℤ) = j + 2) ∨ (¬ D.XE n p j ∧ ((x : ℕ) : ℤ) = j + 1) := by
        intro x hx j h3 h4
        obtain ⟨h5, h6, h7⟩ := hPP h3 h4
        have hG : ∀ z, z = j ∨ D.XE n p j ∧ (z = j - 1 ∨ z = j + 1) → D.Gl n p j z := fun z hz => .inr ⟨h5, h6, hz⟩
        by_cases hX : D.XE n p j
        · refine .inl ⟨hX, ?_⟩
          by_contra h8
          refine hlast x hx j (hG _ ?_)
          simp only [hX, true_and] at h7 ⊢; omega
        · refine .inr ⟨hX, ?_⟩
          by_contra h8
          refine hlast x hx j (hG _ ?_)
          simp only [hX, false_and, or_false] at h7 ⊢; omega
      have h3 := key x hx _ h1.1 h1.2; have h4 := key y hy _ h2.1 h2.2
      rw [← hxy] at h4
      refine Fin.ext ?_
      rcases h3 with ⟨h3, h5⟩ | ⟨h3, h5⟩ <;> rcases h4 with ⟨h4, h6⟩ | ⟨h4, h6⟩
      · omega
      · exact absurd h3 h4
      · exact absurd h4 h3
      · omega
    · exact absurd h2 (sym x hx y hy hxy h1)
    · exact absurd h1 (sym y hy x hx hxy.symm h2)
    · obtain ⟨m, hm, B, hB, i, hi, e1, e2⟩ := h1
      obtain ⟨m', hm', B', hB', i', hi', e3, e4⟩ := h2
      have h3 := hch m B hm hB; have h4 := hch m' B' hm' hB'
      rw [← e4, ← hxy, e2] at h4
      obtain ⟨rfl, rfl⟩ := IsB.uniq hF hm hm' hB hB' h3 h4
      have r1 := right_end hF hm hB hi (by rw [e1]; exact hlast x hx m)
      have r2 := right_end hF hm hB hi' (by rw [e3]; exact hlast y hy m)
      have r3 := dir_const hF hm B hB i hi i' hi'
      have r4 : i = i' := by
        rcases r1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases r2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · rw [a2] at b2; exact Option.some.inj b2
        · rw [r3, b1] at a1; simp at a1
        · rw [r3, b1] at a1; simp at a1
        · rw [a2] at b2; exact Option.some.inj b2
      subst r4
      exact Fin.ext (by rw [e1] at e3; exact_mod_cast e3)
  have hO' : ∀ m ∈ C₂, ∃ B ∈ (D.S m).blk, D.IsB m B (O m) ∧ O m ≠ ch m B := fun m hm => hO m hm
  have hOT : ∀ m ∈ (C₂ : Set ℤ), O m ∈ T := fun m hm => by
    obtain ⟨B, hB, h1, -⟩ := hO' m hm
    exact (hIsT m (h₂ m hm).1 B hB _ h1).1
  have hOinj : Set.InjOn O (C₂ : Set ℤ) := by
    intro m hm m' hm' h
    obtain ⟨B, hB, h1, -⟩ := hO' m hm; obtain ⟨B', hB', h2, -⟩ := hO' m' hm'
    rw [← h] at h2
    exact (IsB.uniq hF (h₂ m hm).1 (h₂ m' hm').1 hB hB' h1 h2).1
  have hdis : Disjoint (E '' La) (O '' (C₂ : Set ℤ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨m, hm, h⟩
    obtain ⟨B, hB, h1, h2⟩ := hO' m hm
    have hmC := (h₂ m hm).1
    rcases hE x hx with ⟨h3, h4⟩ | ⟨m', hm', B', hB', i, hi, -, h3⟩
    · have h5 := (hIsT m hmC B hB _ h1).2
      rw [h] at h5; exact (hPP h3 h4).1.2.1 h5
    · have h4 := hch m' B' hm' hB'
      rw [← h3, ← h] at h4
      obtain ⟨rfl, rfl⟩ := IsB.uniq hF hmC hm' hB hB' h1 h4
      exact h2 (h.trans h3)
  have h5 : (E '' La ∪ O '' (C₂ : Set ℤ)).ncard ≤ T.ncard := Set.ncard_le_ncard (by
    rintro _ (⟨x, hx, rfl⟩ | ⟨m, hm, rfl⟩); exacts [hET x hx, hOT m hm]) hT
  rw [Set.ncard_union_eq hdis (Set.toFinite _) ((Finset.finite_toSet _).image _), hinj.ncard_image, hOinj.ncard_image,
    Set.ncard_coe_finset] at h5
  omega

/-- **The plan for a layout with groups.** `n` plus the number of base pairs, minus one for each block with two base pairs. -/
theorem plan (h2 : Shape.pair.Good) (h4 : Shape.cpair.Good) : ∃ C : ℚ, 0 ≤ C ∧ ∀ ε : ℚ, 0 < ε → ∃ n₀ : ℕ, ∀ (n K : ℕ) (d : Line (Fin n) n K)
    (p : Equiv.Perm ℤ) (D : Dat) (C₂ : Finset ℤ), n₀ ≤ n → Stk n K d p → D.Fine n p →
    (∀ m ∈ C₂, m ∈ D.Cen ∧ ∃ B ∈ (D.S m).blk, ∃ e e', e ≠ e' ∧ D.IsB m B e ∧ D.IsB m B e') →
    ∃ m : ℕ, Reach m (List.ofFn d.pos.symm) (List.finRange n) ∧
      (m : ℚ) ≤ n + {e : ℤ | 0 ≤ e ∧ e < n ∧ rr D.ψ e = 1}.ncard - C₂.card + C * ({x : ℤ | 0 ≤ x ∧ x < n ∧ ¬ D.Rg x}.ncard + 1) + ε * n := by
  obtain ⟨C, hC, h⟩ := Lay.plan_theorem (5 ^ 40 + 4)
  refine ⟨10 * C, by positivity, fun ε hε => ?_⟩
  obtain ⟨n₀, hn₀⟩ := h ε hε
  refine ⟨n₀, fun n K d p D C₂ hn hd hF h₂ => ?_⟩
  obtain ⟨m, h5, h6⟩ := hn₀ n n K _ d _ hn le_rfl (fair hF hd fun i => fz hd.pos (D.grp n p ((i : ℕ) : ℤ))) (poss hF hd h2 h4) (op_size hF hd)
  refine ⟨m, h5, h6.trans ?_⟩
  have h7 : ((n + C₂.card : ℕ) : ℚ) ≤ ((D.lay hF hd).gl.ncard + {a | ¬ (D.lay hF hd).Bl a}.ncard + {e : ℤ | 0 ≤ e ∧ e < n ∧ rr D.ψ e = 1}.ncard : ℕ) := by
    exact_mod_cast count hF hd C₂ h₂
  push_cast at h7 ⊢
  have e1 : ((D.lay hF hd).coarse fun i => fz hd.pos (D.grp n p ((i : ℕ) : ℤ))).gl.ncard = (D.lay hF hd).gl.ncard := rfl
  have e2 : {a | ¬ ((D.lay hF hd).coarse fun i => fz hd.pos (D.grp n p ((i : ℕ) : ℤ))).Bl a}.ncard = {a | ¬ (D.lay hF hd).Bl a}.ncard := rfl
  rw [e1, e2]
  have h8 : (0 : ℚ) ≤ C * {x : ℤ | 0 ≤ x ∧ x < n ∧ ¬ D.Rg x}.ncard := by positivity
  linarith
end Dat
end Pancake.Three
