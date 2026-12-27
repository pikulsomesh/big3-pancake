import PancakeBounds.BurntGame

/-!
# The moves of a round
-/

namespace Pancake.FT
open Pancake.Rows
open scoped Classical

variable {α : Type} {P : Par} {G H X₀ E₀ X E : Links α} {Q : Stack α} {n₀ : ℕ} {v₀ : ℤ} {U F T W D : List (Stack α)}
  {c₁ c₂ : List (Row α)} {j : ℕ}

theorem Game.disH (g : Game P G H X₀ E₀ n₀ v₀ U F T W D c₁ c₂ X E j) (C : Ctx G H Q) : Disjoint X H :=
  C.dis.mono_left (g.R.subX.trans g.hXG)

theorem Ctx.mH (C : Ctx G H Q) : Matching H := (Full.matching C.hQ).mono C.sub

/-- a cut of a piece in the first class -/
theorem Game.sac [Fintype α] {A₀ B : Stack α} {x y : End α}
    (g : Game P G H X₀ E₀ n₀ v₀ ((A₀ ++ [x] ++ y :: B) :: U) F T W D c₁ c₂ X E j) (C : Ctx G H Q)
    (hl : s(lower x, y) ∈ X) {g' t : ℕ}
    (hg : mu (Al H X) (Al H (X \ {s(lower x, y)})) (A₀ ++ [x] ++ y :: B) + g' ≤
      mo (Al H (X \ {s(lower x, y)})) (A₀ ++ [x]) + mo (Al H (X \ {s(lower x, y)})) (y :: B))
    (ht : big P.c (Al H (X \ {s(lower x, y)})) (A₀ ++ [x]) + big P.c (Al H (X \ {s(lower x, y)})) (y :: B) ≤
      big P.c (Al H X) (A₀ ++ [x] ++ y :: B) + t)
    (hv : ((P.a : ℤ) + P.b) * 4 + t + 1 ≤ P.b * g') :
    Game P G H X₀ E₀ n₀ v₀ U ((A₀ ++ [x]) :: (y :: B) :: F) ((A₀ ++ [x] ++ y :: B) :: T) W D ([(lower x, y)] :: c₁) c₂
      (X \ {s(lower x, y)}) E (j + 1) := by
  refine g.step (I := [A₀ ++ [x] ++ y :: B]) (O := [A₀ ++ [x], y :: B]) (Z := U ++ F ++ D) (k := 4) (g' := g') (t := t)
    (g.R.sac hl (g.dis C)) Set.sdiff_subset (by simp) ?_ ?_ (by simp) (by simp) ?_ (by simp) ?_
    {lower x, mt H (lower x), y, mt H y} (Al.kill_one C.mH) (card_four _ _ _ _) (by omega) ?_ ?_ (by simpa using hv)
  · have := (List.perm_middle (a := A₀ ++ [x]) (l₁ := U) (l₂ := (y :: B) :: (F ++ D))).trans
      (List.Perm.cons _ (List.perm_middle (a := y :: B) (l₁ := U) (l₂ := F ++ D)))
    simpa using this
  · simp [nm]
  · intro p hp
    exact (List.perm_middle.mem_iff.1 hp)
  · intro p hp
    simp only [List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto
  · simpa [Sm_cons, Sm_nil] using hg
  · simpa [Sm_cons, Sm_nil] using ht

/-- the long tail is cut off -/
theorem Game.tail [Fintype α] {P₀ B : Stack α} {z : End α}
    (g : Game P G H X₀ E₀ n₀ v₀ ((P₀ ++ z :: B) :: U) F T W D c₁ c₂ X E j) (C : Ctx G H Q) (hc : 4 * P.a + 4 * P.b + 1 ≤ P.b * (P.s - 6))
    (hz : z ∈ Al H X) (hB : ∀ x ∈ B, x ∉ Al H X) (hs : P.s ≤ al (Al H X) (z :: B)) :
    Moved P G H X₀ E₀ n₀ v₀ (U.length + 1) j := by
  have hnd := g.R.pnd (p := P₀ ++ z :: B) (by simp)
  have h7 := P.hs'
  obtain ⟨u, hu, hu2⟩ : ∃ u ∈ z :: B, lower u ∈ Al H X := by
    by_contra h
    push Not at h
    rw [al_cons, al_zero hB fun x hx => h x (List.mem_cons_of_mem _ hx), ew_pos] at hs
    split_ifs at hs <;> omega
  obtain ⟨Z₁, y₁, Z₂, h1, h2, h3⟩ := first_split (q := fun u => lower u ∈ Al H X) ⟨u, hu, hu2⟩
  have hp : P₀ ++ z :: B = (P₀ ++ Z₁) ++ y₁ :: Z₂ := by rw [h1]; simp
  obtain ⟨⟨f, hf⟩, -⟩ := id h2
  have hf2 := g.R.piece (p := P₀ ++ z :: B) (by simp) (.inl hf) (by rw [hp]; simp [lower])
  rw [hp] at hf2 hnd
  obtain ⟨V, rfl⟩ := nbr_right hnd hf2
  have hp : P₀ ++ z :: B = (P₀ ++ Z₁) ++ [y₁] ++ f :: V := by rw [h1]; simp
  have sB : ∀ x ∈ f :: V, x ∈ B := by
    intro x hx
    cases Z₁ with
    | nil => rw [(List.cons.inj h1).2]; exact hx
    | cons c Z₁ => rw [(List.cons.inj h1).2]; simp at hx ⊢; tauto
  have nm1 : ¬ Mono (Al H X) (P₀ ++ z :: B) :=
    not_mono (z := z) (u := y₁) (by simp) hz (by rw [hp]; simp) h2
  have hw : al (Al H X) (z :: B) ≤ 2 + al (Al H X) (f :: V) := by
    have h4 : al (Al H X) (Z₁ ++ [y₁]) ≤ 2 := by
      have e : z :: B = Z₁ ++ [y₁] ++ f :: V := by rw [h1]; simp
      cases Z₁ with
      | nil => simp only [List.nil_append, al_cons, al_nil]; have := ew_le_two (A := Al H X) y₁.1; omega
      | cons c Z₁ =>
        have e2 := (List.cons.inj e).2
        rw [← (List.cons.inj e).1] at h3 ⊢
        have q1 : al (Al H X) Z₁ = 0 := al_zero (fun x hx => hB x (by rw [e2]; simp [hx]))
          fun x hx => h3 x (List.mem_cons_of_mem _ hx)
        have q2 : y₁ ∉ Al H X := hB _ (by rw [e2]; simp)
        rw [List.cons_append, al_cons, al_append, q1, al_cons, al_nil, ew_pos, ew_pos]
        have q3 := h3 z List.mem_cons_self
        simp only [q2, q3, ite_false]
        split_ifs <;> omega
    have e : z :: B = (Z₁ ++ [y₁]) ++ f :: V := by rw [h1]; simp
    rw [e, al_append]; omega
  have hA' : Al H (X \ {s(lower y₁, f)}) ⊆ Al H X := Al.anti Set.sdiff_subset
  have hd : al (Al H X) (f :: V) ≤ al (Al H (X \ {s(lower y₁, f)})) (f :: V) + 4 := by
    have hnd2 : (nm [f :: V]).Nodup := by
      have h5 : ((P₀ ++ Z₁ ++ [y₁] ++ f :: V).map Prod.fst).Nodup := by simpa using hnd
      rw [List.map_append, List.nodup_append] at h5
      simpa [nm] using h5.2.1
    have := drop (A := Al H X) hnd2 {lower y₁, mt H (lower y₁), f, mt H f} (Al.kill_one (X := X) C.mH)
    simp only [Sm_cons, Sm_nil, add_zero] at this
    exact this.trans (Nat.add_le_add_left (card_four _ _ _ _) _)
  have hm : mo (Al H (X \ {s(lower y₁, f)})) (f :: V) = al (Al H (X \ {s(lower y₁, f)})) (f :: V) :=
    mo_eq (.inl fun x hx h => hB x (sB x hx) (hA' h))
  rw [hp] at g
  have := g.sac C hf (g' := P.s - 6) (t := 0) ?_ ?_ ?_
  · exact ⟨_, _, _, _, _, _, _, _, _, this, by omega⟩
  · rw [← hp, mu_zero nm1, hm]; omega
  · have q1 := al_mono hA' (P₀ ++ Z₁ ++ [y₁] ++ f :: V)
    rw [al_append] at q1
    unfold big; omega
  · have : ((4 * P.a + 4 * P.b + 1 : ℕ) : ℤ) ≤ ((P.b * (P.s - 6) : ℕ) : ℤ) := by exact_mod_cast hc
    push_cast at this ⊢
    push_cast at this
    linarith

theorem hv_contact {e e' : ℕ} (h : e' = e + 1) :
    ((P.a : ℤ) + P.b) * (6 : ℕ) + P.s + 1 ≤ P.b * (0 : ℕ) + P.d * ((e' : ℤ) - e) := by
  rw [h]; unfold Par.d; push_cast; linarith

/-- a contact with another piece -/
theorem Game.touch [Fintype α] {A₀ B M V : Stack α} {a z u v : End α}
    (g : Game P G H X₀ E₀ n₀ v₀ ((A₀ ++ [a] ++ z :: B) :: (M ++ [u] ++ v :: V) :: U) F T W D c₁ c₂ X E j) (C : Ctx G H Q)
    (h1 : s(lower a, z) ∈ X) (h2 : s(lower u, v) ∈ X) (hH : s(z, lower u) ∈ H)
    (hB : ∀ x ∈ B, x ∉ Al H X) (hs : al (Al H X) (z :: B) ≤ P.s) :
    Moved P G H X₀ E₀ n₀ v₀ (U.length + 2) j := by
  have hz : z ∈ Al H X := ⟨⟨_, by rw [Sym2.eq_swap]; exact h1⟩, _, hH, _, h2⟩
  have hu := Al.mate hH C.mH hz
  have hA' : Al H (X \ {s(lower a, z), s(lower u, v)}) ⊆ Al H X := Al.anti Set.sdiff_subset
  have hz' : z ∉ Al H (X \ {s(lower a, z), s(lower u, v)}) :=
    Al.gone (y := lower a) (g.R.mat.mono Set.subset_union_left) (by rw [Sym2.eq_swap]; exact h1)
      (by rw [Sym2.eq_swap]; exact .inl rfl)
  have R' := (g.R.mark.mark.congr (.refl _) (List.Perm.swap _ _ _)).touch h1 h2 hH (g.dis C)
  refine ⟨_, _, _, _, _, _, _, _, _, g.step (I := [A₀ ++ [a] ++ z :: B, M ++ [u] ++ v :: V])
    (O := [A₀ ++ [a], M ++ [u] ++ z :: B, v :: V]) (Z := U ++ F ++ D) (k := 6) (g' := 0) (t := P.s)
    R' Set.sdiff_subset (by simp) ?_ ?_ (by simp) (by simp) ?_ (by simp) ?_
    {lower a, mt H (lower a), z, lower u, v, mt H v} (Al.kill_two C.mH hH) (card_six _ _ _ _ _ _) le_rfl ?_ ?_ ?_, by omega⟩
  · exact List.perm_append_comm_assoc _ _ _
  · have : ∀ a b c d : List α, (a ++ ((c ++ b) ++ d)).Perm ((a ++ b) ++ (c ++ d)) := by
      intro a b c d
      have := (List.perm_append_comm (l₁ := c) (l₂ := b)).append_left a |>.append_right d
      simpa using this
    have := this ((A₀ ++ [a]).map Prod.fst) ((z :: B).map Prod.fst) ((M ++ [u]).map Prod.fst) ((v :: V).map Prod.fst)
    simpa [nm] using this
  · intro p hp
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto
  · intro p hp
    simp only [List.cons_append, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto
  · have := touch_mu (A₀ := A₀ ++ [a]) (M := M) (V := V) (v := v) hA' hz hu hz' hB
    simp only [Sm_cons, Sm_nil]; omega
  · have q1 := al_mono hA' (A₀ ++ [a])
    have q2 := al_mono hA' (M ++ [u])
    have q3 := al_mono hA' (z :: B)
    have q4 := al_mono hA' (v :: V)
    simp only [Sm_cons, Sm_nil, big]
    rw [al_append _ (A₀ ++ [a]) (z :: B), al_append _ (M ++ [u]) (v :: V), al_append _ (M ++ [u]) (z :: B)]
    omega
  · exact hv_contact (g.R.new (g.disH C) (by rw [Sym2.eq_swap]; exact h1) hH)

/-- a contact within the piece -/
theorem Game.same [Fintype α] {M N N₁ N₂ B : Stack α} {a z u v : End α}
    (g : Game P G H X₀ E₀ n₀ v₀ ((M ++ [u] ++ (N ++ z :: B)) :: U) F T W D c₁ c₂ X E j) (C : Ctx G H Q)
    (hv : N = v :: N₁) (ha : N = N₂ ++ [a])
    (h1 : s(lower a, z) ∈ X) (h2 : s(lower u, v) ∈ X) (hH : s(z, lower u) ∈ H) :
    Moved P G H X₀ E₀ n₀ v₀ (U.length + 1) j := by
  have hz : z ∈ Al H X := ⟨⟨_, by rw [Sym2.eq_swap]; exact h1⟩, _, hH, _, h2⟩
  have hu := Al.mate hH C.mH hz
  have hA' : Al H (X \ {s(lower a, z), s(lower u, v)}) ⊆ Al H X := Al.anti Set.sdiff_subset
  have R' := g.R.mark.same hv ha h1 h2 hH (g.dis C)
  refine ⟨_, _, _, _, _, _, _, _, _, g.step (I := [M ++ [u] ++ (N ++ z :: B)])
    (O := [M ++ [u] ++ z :: B, N]) (Z := U ++ F ++ D) (k := 6) (g' := 0) (t := P.s)
    R' Set.sdiff_subset (by simp) ?_ ?_ (by simp) (by simp) ?_ (by simp) ?_
    {lower a, mt H (lower a), z, lower u, v, mt H v} (Al.kill_two C.mH hH) (card_six _ _ _ _ _ _) le_rfl ?_ ?_ ?_, by omega⟩
  · exact List.perm_append_comm_assoc _ _ _
  · have : ∀ a b c : List α, ((a ++ c) ++ b).Perm (a ++ (b ++ c)) := by
      intro a b c
      have := (List.perm_append_comm (l₁ := c) (l₂ := b)).append_left a
      simpa using this
    have := this ((M ++ [u]).map Prod.fst) (N.map Prod.fst) ((z :: B).map Prod.fst)
    simpa [nm] using this
  · intro p hp
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto
  · intro p hp
    simp only [List.cons_append, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto
  · simp only [Sm_cons, Sm_nil]
    rw [mu_zero (not_mono (z := z) (u := u) (by simp) hz (by simp) hu)]; omega
  · have q1 := al_mono hA' (M ++ [u])
    have q2 := al_mono hA' N
    have q3 := al_mono hA' (z :: B)
    simp only [Sm_cons, Sm_nil, big]
    rw [al_append _ (M ++ [u]) (z :: B), al_append _ (M ++ [u]) (N ++ z :: B), al_append _ N (z :: B)]
    omega
  · exact hv_contact (g.R.new (g.disH C) (by rw [Sym2.eq_swap]; exact h1) hH)

theorem Game.turn [Fintype α] {M N N₁ N₂ B : Stack α} {a z u v : End α}
    (g : Game P G H X₀ E₀ n₀ v₀ ((M ++ [u] ++ (N ++ z :: B)) :: U) F T W D c₁ c₂ X E j) (C : Ctx G H Q)
    (hv : N = v :: N₁) (ha : N = N₂ ++ [a])
    (h1 : s(lower a, z) ∈ X) (h2 : s(lower u, v) ∈ X) (hH : s(z, v) ∈ H) (hB : ∀ x ∈ B, x ∉ Al H X) :
    Moved P G H X₀ E₀ n₀ v₀ (U.length + 1) j := by
  have h2' : s(v, lower u) ∈ X := by rw [Sym2.eq_swap]; exact h2
  have hz : z ∈ Al H X := ⟨⟨_, by rw [Sym2.eq_swap]; exact h1⟩, _, hH, _, h2'⟩
  have hA' : Al H (X \ {s(lower a, z), s(lower u, v)}) ⊆ Al H X := Al.anti Set.sdiff_subset
  have hz' : z ∉ Al H (X \ {s(lower a, z), s(lower u, v)}) :=
    Al.gone (y := lower a) (g.R.mat.mono Set.subset_union_left) (by rw [Sym2.eq_swap]; exact h1)
      (by rw [Sym2.eq_swap]; exact .inl rfl)
  have R' := g.R.mark.turn hv ha h1 h2 hH (g.dis C)
  refine ⟨_, _, _, _, _, _, _, _, _, g.step (I := [M ++ [u] ++ (N ++ z :: B)])
    (O := [M ++ [u], rv N ++ z :: B]) (Z := U ++ F ++ D) (k := 6) (g' := 0) (t := P.s)
    R' Set.sdiff_subset (by simp) ?_ ?_ (by simp) (by simp) ?_ (by simp) ?_
    {lower a, mt H (lower a), z, v, lower u, mt H (lower u)} ?_ (card_six _ _ _ _ _ _) le_rfl ?_ ?_ ?_, by omega⟩
  · exact List.perm_append_comm_assoc _ _ _
  · have := ((List.reverse_perm (N.map Prod.fst)).append_right ((z :: B).map Prod.fst)).append_left ((M ++ [u]).map Prod.fst)
    simpa [nm, rv_map_fst, -List.reverse_perm] using this
  · intro p hp
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto
  · intro p hp
    simp only [List.cons_append, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto
  · have := Al.kill_two (X := X) (x := lower a) (w := lower u) C.mH hH
    rwa [Sym2.eq_swap (a := v)] at this
  · have := turn_mu (M := M ++ [u]) (N := N) hA' hz hz' hB
    simp only [Sm_cons, Sm_nil]; omega
  · have q1 := al_mono hA' (M ++ [u])
    have q2 := al_mono hA' N
    have q3 := al_mono hA' (z :: B)
    simp only [Sm_cons, Sm_nil, big]
    rw [al_append _ (rv N) (z :: B), al_append _ (M ++ [u]) (N ++ z :: B), al_append _ N (z :: B), al_rv]
    omega
  · exact hv_contact (g.R.new (g.disH C) (by rw [Sym2.eq_swap]; exact h1) hH)

/-- a contact that would close a ring: first a cut within the ring -/
theorem Game.ring [Fintype α] {A₀ M₁ M₂ K₁ K₂ V : Stack α} {a z x y u v : End α}
    (g : Game P G H X₀ E₀ n₀ v₀ ((A₀ ++ [a] ++ (M₁ ++ [x] ++ (y :: M₂ ++ v :: V))) :: U) F T W D c₁ c₂ X E j) (C : Ctx G H Q)
    (hz0 : M₁ ++ [x] = z :: K₁) (hu0 : y :: M₂ = K₂ ++ [u])
    (h0 : s(lower x, y) ∈ X) (h1 : s(lower a, z) ∈ X) (h2 : s(lower u, v) ∈ X) (hH : s(z, lower u) ∈ H)
    (hv : v ∉ Al H X) (hy : y ∉ Al H X) :
    Moved P G H X₀ E₀ n₀ v₀ (U.length + 1) j := by
  have hz : z ∈ Al H X := ⟨⟨_, by rw [Sym2.eq_swap]; exact h1⟩, _, hH, _, h2⟩
  have hu := Al.mate hH C.mH hz
  have hnd := g.R.pnd (p := A₀ ++ [a] ++ (M₁ ++ [x] ++ (y :: M₂ ++ v :: V))) (by simp)
  have hx1 : x.1 ∈ (z :: K₁).map Prod.fst := by rw [← hz0]; simp
  have hy1 : y.1 ∈ (K₂ ++ [u]).map Prod.fst := by rw [← hu0]; simp
  have e1 : A₀ ++ [a] ++ (M₁ ++ [x] ++ (y :: M₂ ++ v :: V)) = (A₀ ++ [a] ++ M₁) ++ [x] ++ y :: (M₂ ++ v :: V) := by simp
  have e2 : (A₀ ++ [a] ++ M₁) ++ [x] = A₀ ++ [a] ++ z :: K₁ := by rw [List.append_assoc, hz0]
  have e3 : y :: (M₂ ++ v :: V) = K₂ ++ [u] ++ v :: V := by rw [← List.cons_append, hu0]
  have hnd2 : ((A₀ ++ [a]).map Prod.fst ++ ((z :: K₁).map Prod.fst ++ ((K₂ ++ [u]).map Prod.fst ++ (v :: V).map Prod.fst))).Nodup := by
    rw [hz0, hu0] at hnd
    simpa using hnd
  have d1 := app_disj hnd2
  have hnd3 := (List.nodup_append.1 hnd2).2.1
  have d2 := app_disj hnd3
  have d3 := app_disj (List.nodup_append.1 hnd3).2.1
  have R1 := g.R
  rw [e1] at R1
  have R2 := R1.sac h0 (g.dis C)
  rw [e2, e3] at R2
  have h1' : s(lower a, z) ∈ X \ {s(lower x, y)} := by
    refine ⟨h1, fun h => ?_⟩
    have h : s(lower a, z) = s(lower x, y) := h
    rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
    · exact d2 _ (by simp) (List.mem_append_left _ (h ▸ hy1))
    · have : a.1 = y.1 := by have := congrArg Prod.fst h; exact this
      exact d1 a.1 (by simp) (List.mem_append_right _ (List.mem_append_left _ (this ▸ hy1)))
  have h2' : s(lower u, v) ∈ X \ {s(lower x, y)} := by
    refine ⟨h2, fun h => ?_⟩
    have h : s(lower u, v) = s(lower x, y) := h
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
    · have : u.1 = x.1 := by have := congrArg Prod.fst h; exact this
      exact d2 _ hx1 (List.mem_append_left _ (by rw [← this]; simp))
    · have : v.1 = x.1 := by have := congrArg Prod.fst h; exact this
      exact d2 _ hx1 (List.mem_append_right _ (by rw [← this]; simp))
  have R' := R2.touch h1' h2' hH ((g.dis C).mono_left Set.sdiff_subset)
  have hX : (X \ {s(lower x, y)}) \ {s(lower a, z), s(lower u, v)} ⊆ X := Set.sdiff_subset.trans Set.sdiff_subset
  have hA' := Al.anti (H := H) hX
  have ep : A₀ ++ [a] ++ (M₁ ++ [x] ++ (y :: M₂ ++ v :: V)) = A₀ ++ [a] ++ (z :: K₁ ++ (K₂ ++ [u] ++ v :: V)) := by
    rw [hz0, hu0]
  refine ⟨_, _, _, _, _, _, _, _, _, g.step (I := [A₀ ++ [a] ++ (M₁ ++ [x] ++ (y :: M₂ ++ v :: V))])
    (O := [A₀ ++ [a], K₂ ++ [u] ++ z :: K₁, v :: V]) (Z := U ++ F ++ D) (k := 6) (g' := 0) (t := P.s)
    R' hX (by simp) ?_ ?_ (by simp) (by simp) ?_ (by simp) ?_
    {lower a, mt H (lower a), z, lower u, lower x, mt H (lower x)} (Al.kill_three C.mH hH hv hy)
    (card_six _ _ _ _ _ _) le_rfl ?_ ?_ ?_, by omega⟩
  · exact List.perm_append_comm_assoc _ _ _
  · rw [ep]
    have : ∀ a b c d : List α, (a ++ ((c ++ b) ++ d)).Perm (a ++ (b ++ (c ++ d))) := by
      intro a b c d
      have := (List.perm_append_comm (l₁ := c) (l₂ := b)).append_left a |>.append_right d
      simpa using this
    have := this ((A₀ ++ [a]).map Prod.fst) ((z :: K₁).map Prod.fst) ((K₂ ++ [u]).map Prod.fst) ((v :: V).map Prod.fst)
    simpa [nm] using this
  · intro p hp
    rw [show A₀ ++ [a] ++ z :: K₁ ++ (K₂ ++ [u] ++ v :: V) = A₀ ++ [a] ++ (M₁ ++ [x] ++ (y :: M₂ ++ v :: V)) by
      rw [ep]; simp] at hp
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto
  · intro p hp
    simp only [List.cons_append, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto
  · simp only [Sm_cons, Sm_nil]
    rw [mu_zero]
    · omega
    · rw [ep]; exact not_mono (z := z) (u := u) (by simp) hz (by simp) hu
  · have q1 := al_mono hA' (A₀ ++ [a])
    have q2 := al_mono hA' (K₂ ++ [u])
    have q3 := al_mono hA' (z :: K₁)
    have q4 := al_mono hA' (v :: V)
    simp only [Sm_cons, Sm_nil, big]
    rw [ep, al_append _ (A₀ ++ [a]), al_append _ (z :: K₁), al_append _ (K₂ ++ [u]) (v :: V), al_append _ (K₂ ++ [u]) (z :: K₁)]
    omega
  · exact hv_contact (g.R.new (g.disH C) (by rw [Sym2.eq_swap]; exact h1) hH)

end Pancake.FT
