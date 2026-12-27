import ReflDenseEven.Choice
import ReflDense.Bags
import Reflection.Assemble

/-! One cycle, if points on a common hexagon have few common neighbours: for `K₀ = 1`, and the lift from
`G/K₀` to `G` as in `ReflDense`, where the two hexagons for the long cycle are given. -/

namespace ReflDenseEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddOverlap (OddNormal Ker pull pull_valid pull_iff pull_same pull_ker pull_down Circle)
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2 one_cycle_lift
  exists_h0 exists_red
open ReflDense hiding exists_cho3
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-! ### `K₀ = 1` -/

section one
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- **One cycle** for `D ∩ aDa = {1, r}`. -/
theorem one_cycle [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n) (hv : Even (Nat.card (G ⧸ D)))
    (hD : Nat.card D = 2 * orderOf (c * b)) {L : ℕ} (hL : ColCommon a D L)
    (hm0 : 10 ^ 64 ≤ orderOf (c * b)) (hm : 10 ^ 35 * L ≤ orderOf (c * b)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨g, i, neg, R⟩ := exists_ring H xa xb xc E
  obtain ⟨E₀, Rm₀, K₀, hin, hM₀⟩ := exists_red H I xa xb xc E R hL (by omega)
  let T := orderOf (c * b) / 10 ^ 32 + 1
  have hT := Nat.lt_div_mul_add (a := orderOf (c * b)) (show 0 < 10 ^ 32 by norm_num)
  have hT' := Nat.div_mul_le_self (orderOf (c * b)) (10 ^ 32)
  let Ex := Finset.univ.filter fun p : G ⧸ D => T ≤
    (Lk a b c r D g i 0 p).card + (Lk a b c r D g i 1 p).card
  have hEx : Ex.card ≤ 10 ^ 32 := by
    by_contra hcon
    push Not at hcon
    have h1 : Ex.card * T ≤ orderOf (c * b) := few_over H R T
    have h2 := Nat.mul_le_mul_right T hcon.le
    simp only [T] at h1 h2
    omega
  obtain ⟨E₁, Rm, -, K', -, hEa, hM₁⟩ := extend H I xa xb xc E R K₀ hin Ex (by omega)
  obtain ⟨S, -, h1, h2, h3⟩ := tree_of_red_col H I xa xb xc E R K' hL (T := T)
    (M := 42 + 27 * L + 4 * 10 ^ 32) (N := 2 * (42 + 27 * L + 4 * 10 ^ 32) + 2 + T) (by omega)
    (fun v hv => by
      have h1 := card_Nn H xb xc E R (v := v) fun k h => hv (Or.inl (by rw [← h]; exact dirtyP k))
      have h2 : ¬ T ≤ _ := fun h => hv (hEa _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      omega) le_rfl (by omega) (by simp only [T]; omega) hD hv
  have := Fintype.ofFinite (Cyl a b c g i neg)
  rw [Nat.card_eq_fintype_card] at h3
  refine one_cycle_of_tree H.toHex I (col0_valid H (cv H xb xc E R)) (v := cyl a b c g i neg)
    (fun z => ?_) (fun x y => cyl_eq) h1 h2 h3
  induction z using SimpleGraph.ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩

end one

/-! ### In `G` -/

section lift
variable {G Q : Type u} [Group G] [Group Q] [Fintype G] [Fintype Q] {a b c : G} {D : Subgroup G}
  {n : ℕ} {π : G →* Q} {χ : G →* ℤˣ} {χq : Q →* ℤˣ} {r : Q} {n' : ℕ}
  {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}
  (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
  (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π) (hker : π.ker = Ker b c n)
  (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
  (E : Fl (π a) (π b) (π c) (D.map π) χq r n') (R : Ring (π a) (π b) (π c) (D.map π) χq g i neg)
include O H I xb xc hπ hker Hq Iq ya yb yc E R

/-- **The lift**, for given hexagons at the special cycles. -/
theorem one_cycle_lift (hv : Even (Nat.card (Q ⧸ D.map π)))
    (hD : Nat.card (D.map π) = 2 * orderOf (π c * π b)) {L : ℕ}
    (hL : ColCommon (π a) (D.map π) L) (hm0 : 10 ^ 64 ≤ orderOf (π c * π b))
    (hm : 10 ^ 35 * L ≤ orderOf (π c * π b))
    (hK : ∃ e z₀ e₁, Cho3 (π a) (π b) (π c) (D.map π) g i neg e z₀ e₁) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have C := cv Hq yb yc E R
  have h0 := ShortChains.col0_valid Hq C
  obtain ⟨e, z₀, e₁, K⟩ := hK
  have := Fintype.ofFinite {z // Spc (π a) (π b) (π c) (D.map π) g i neg z}
  obtain ⟨Rm₀, K₀, hin, hM₀⟩ := K.red Hq Iq ya yb yc E R hL
  -- the points over many bands
  let T := orderOf (π c * π b) / 10 ^ 32 + 1
  have hT := Nat.lt_div_mul_add (a := orderOf (π c * π b)) (show 0 < 10 ^ 32 by norm_num)
  have hT' := Nat.div_mul_le_self (orderOf (π c * π b)) (10 ^ 32)
  let Ex := Finset.univ.filter fun p : Q ⧸ D.map π => T ≤
    (Lk (π a) (π b) (π c) r (D.map π) g i 0 p).card + (Lk (π a) (π b) (π c) r (D.map π) g i 1 p).card
  have hEx : Ex.card ≤ 10 ^ 32 := by
    by_contra hcon
    push Not at hcon
    have h1 : Ex.card * T ≤ orderOf (π c * π b) := few_over Hq R T
    have h2 := Nat.mul_le_mul_right T hcon.le
    simp only [T] at h1 h2
    omega
  obtain ⟨E₁, Rm, s00, K', -, hEa, hM₁⟩ := extend Hq Iq ya yb yc E R K₀ hin Ex (by omega)
  obtain ⟨S, s01, s1, s2, s3⟩ := tree_of_red_col Hq Iq ya yb yc E R K' hL (T := T)
    (M := 42 + 27 * L + 4 * 10 ^ 32) (N := 2 * (42 + 27 * L + 4 * 10 ^ 32) + 2 + T) (by omega)
    (fun v hv => by
      have h1 := card_Nn Hq yb yc E R (v := v) fun k h => hv (Or.inl (by rw [← h]; exact dirtyP k))
      have h2 : ¬ T ≤ _ := fun h => hv (hEa _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      omega) le_rfl (by omega) (by simp only [T]; omega) hD hv
  have s0 := s00.trans s01
  have := Fintype.ofFinite (Cyl (π a) (π b) (π c) g i neg)
  rw [Nat.card_eq_fintype_card] at s3
  set cl := cyl (π a) (π b) (π c) g i neg with hcl
  have M₀ : TreeOn (π a) (π b) (π c) (col0 (π a) (π b) (π c) g i neg) cl S :=
    ⟨h0, fun z => by
      induction z using SimpleGraph.ConnectedComponent.ind with | _ x => exact ⟨x, rfl⟩,
      fun x y => cyl_eq, s1, s2, s3⟩
  have me : ∀ z, e z ∈ S := fun z => s0 (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ z)))
  have me1 : e₁ ∈ S := s0 (Finset.mem_insert_self _ _)
  obtain ⟨V', fV, col1, v', M, hout, hin, hcP, hcl'⟩ := M₀.switch Hq.toHex Iq (me z₀)
  -- the cycles at the hexagons
  have nsp : ∀ z s, ¬ Spc (π a) (π b) (π c) (D.map π) g i neg (cl (nb (π a) (π b) (e z) s)) :=
    fun z s => not_spc Hq Iq ya yb yc E R (K.clean z s)
  have nsp1 : ∀ s, ¬ Spc (π a) (π b) (π c) (D.map π) g i neg (cl (nb (π a) (π b) e₁ s)) :=
    fun s => not_spc Hq Iq ya yb yc E R (K.fre₁ s).clean
  have trip : ∀ f ∈ S, ∀ x ∈ hexagon (π a) (π b) f, cl x = cl f ∨ ∃ s, cl x = cl (nb (π a) (π b) f s) := by
    intro f hf x hx
    have hb : ∀ y ∈ hexagon (π a) (π b) f, cl (y * π b) = cl y := fun y hy =>
      (cyl_eq.2 (Iq.adj h0 (by simp) y (by rw [s1 f hf y hy]; exact Iq.ab.symm)).reachable).symm
    have b1 := hb _ (mem_hexagon_self f)
    have b2 := hb (f * π a) (mem_hexagon.2 (by simp))
    have b3 := hb (f * π b * π a) (mem_hexagon.2 (by simp))
    rw [mem_hexagon] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl b1
    · exact Or.inr ⟨false, rfl⟩
    · exact Or.inr ⟨false, b2⟩
    · exact Or.inr ⟨true, rfl⟩
    · exact Or.inr ⟨true, b3⟩
  let Tr : Q → Cyl (π a) (π b) (π c) g i neg → Prop := fun f z =>
    z = cl f ∨ ∃ s, z = cl (nb (π a) (π b) f s)
  have T0 : ∀ x, Tr (e z₀) (cl x) → v' x = v' (e z₀) := by
    rintro x (h | ⟨_ | _, h⟩)
    exacts [hin x (Or.inl h), hin x (Or.inr (Or.inl h)), hin x (Or.inr (Or.inr h))]
  have T0' : ∀ x y, v' x = v' y → ¬ Tr (e z₀) (cl x) → cl x = cl y := fun x y h h1 =>
    hcP x y h (fun h2 => h1 (Or.inl h2)) (fun h2 => h1 (Or.inr ⟨false, h2⟩))
      fun h2 => h1 (Or.inr ⟨true, h2⟩)
  have d1 : ∀ z z' t, z ≠ z' → Tr (e z) t → ¬ Tr (e z') t := by
    rintro z z' t hz (h | ⟨s, h⟩) (h' | ⟨s', h'⟩)
    · exact hz (Subtype.ext (by rw [← K.val, ← K.val]; exact h.symm.trans h'))
    · exact nsp z' s' (by rw [← h', h, hcl, K.val]; exact z.2)
    · exact nsp z s (by rw [← h, h', hcl, K.val]; exact z'.2)
    · exact hz (K.cy Hq Iq ya yb yc E R (h.symm.trans h')).1
  have d2 : ∀ z t, z ≠ z₀ → Tr (e z) t → ¬ Tr e₁ t := by
    rintro z t hz (h | ⟨s, h⟩) (h' | ⟨s', h'⟩)
    · rcases K.val₁ with h1 | h1
      · refine nsp z₀ true ?_
        rw [hcl, ← h1, ← hcl, ← h', h, hcl, K.val]; exact z.2
      · exact hz (Subtype.ext (by rw [← K.val, ← K.val]; exact h.symm.trans (h'.trans h1)))
    · exact nsp1 s' (by rw [← h', h, hcl, K.val]; exact z.2)
    · rcases K.val₁ with h1 | h1
      · exact hz (K.cy Hq Iq ya yb yc E R (h.symm.trans (h'.trans h1))).1
      · refine nsp z s ?_
        rw [← h, h']; rw [hcl, h1, K.val]; exact z₀.2
    · exact K.cy₁ Hq Iq ya yb yc E R (h.symm.trans h')
  have ne1 : e₁ ≠ e z₀ := fun h => K.dis₁ z₀ true true (by rw [h]; exact Or.inl rfl)
  have einj : ∀ z z', e z = e z' → z = z' := fun z z' h => Subtype.ext (by rw [← K.val, ← K.val, h])
  let T : Finset Q := insert e₁ ((Finset.univ.erase z₀).image e)
  have hTc : ∀ f ∈ T, f = e₁ ∨ ∃ z, z ≠ z₀ ∧ f = e z := by
    intro f hf
    rcases Finset.mem_insert.1 hf with h | h
    · exact Or.inl h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨z, (Finset.mem_erase.1 hz).1, rfl⟩
  have hTz : ∀ z, z ≠ z₀ → e z ∈ T := fun z hz => Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩))
  have hTS : T ⊆ S.erase (e z₀) := by
    intro f hf
    rcases hTc f hf with rfl | ⟨z, hz, rfl⟩
    · exact Finset.mem_erase.2 ⟨ne1, me1⟩
    · exact Finset.mem_erase.2 ⟨fun h => hz (einj _ _ h), me z⟩
  have hFre : ∀ f ∈ T, ∀ s, Fre (π a) (π b) (π c) (D.map π) g i neg (nb (π a) (π b) f s : Q) ∧
      ¬ Tr (e z₀) (cl (nb (π a) (π b) f s)) := by
    intro f hf s
    rcases hTc f hf with rfl | ⟨z, hz, rfl⟩
    · refine ⟨K.fre₁ s, ?_⟩
      rintro (h | ⟨s', h⟩)
      · exact nsp1 s (by rw [h, hcl, K.val]; exact z₀.2)
      · exact K.cy₁ Hq Iq ya yb yc E R h.symm
    · exact ⟨K.fre z hz s, d1 z z₀ _ hz (Or.inr ⟨s, rfl⟩)⟩
  have hcirc : ∀ f ∈ T, ∀ s, Circle (π a) (D.map π) col1 (nb (π a) (π b) f s) := by
    intro f hf s d hd
    obtain ⟨h1, h2⟩ := hFre f hf s
    have h3 : ((nb (π a) (π b) f s * d : Q) : Q ⧸ D.map π) = nb (π a) (π b) f s :=
      QuotientGroup.mk_mul_of_mem _ hd
    rw [hout _ fun h4 => h2 ?_]
    · exact fre_col Hq yb yc E R (by rw [h3]; exact h1)
    · have h5 : cl (nb (π a) (π b) f s) = cl (nb (π a) (π b) f s * d) :=
        cyl_eq.2 (full_clean Hq Iq ya yb yc E R h1.clean h3)
      rw [h5]; exact trip _ (me z₀) _ h4
  refine lift_many O H I xb xc hπ hker Iq M hTS (fun f hf => hcirc f hf false)
    (fun f hf => hcirc f hf true) (fun f hf f' hf' hne x hx y hy h => ?_) fun x hx => ?_
  · have tx := trip f (Finset.mem_erase.1 (hTS hf)).2 x hx
    have ty := trip f' (Finset.mem_erase.1 (hTS hf')).2 y hy
    rcases hTc f hf with rfl | ⟨z, hz, rfl⟩ <;> rcases hTc f' hf' with rfl | ⟨z', hz', rfl⟩
    · exact hne rfl
    · have h1 := T0' y x h.symm (d1 z' z₀ _ hz' ty)
      exact d2 z' _ hz' ty (h1 ▸ tx)
    · have h1 := T0' x y h (d1 z z₀ _ hz tx)
      exact d2 z _ hz tx (h1 ▸ ty)
    · have h1 := T0' x y h (d1 z z₀ _ hz tx)
      exact d1 z z' _ (fun h => hne (by rw [h])) tx (h1 ▸ ty)
  · -- the other cycles are single
    have x0 : ¬ Tr (e z₀) (cl (π x)) := fun h => by
      refine hx e₁ (Finset.mem_insert_self _ _) ((T0 _ h).trans (T0 _ ?_).symm)
      exact K.val₁.elim (fun h => Or.inr ⟨true, h⟩) Or.inl
    have x1 : ¬ Spc (π a) (π b) (π c) (D.map π) g i neg (cl (π x)) := fun h => by
      by_cases hz : (⟨_, h⟩ : {z // Spc (π a) (π b) (π c) (D.map π) g i neg z}) = z₀
      · exact x0 (Or.inl (by rw [hcl, K.val, ← hz]))
      · exact hx _ (hTz _ hz) (hcl' _ _ (K.val ⟨_, h⟩).symm)
    intro κ hκ
    refine reach_transfer (P := fun y => ¬ Tr (e z₀) (cl (π y))) I (pull_valid Iq h0)
      (pull_valid Iq M.valid) (fun y y' h hy => ?_) (fun y hy => ?_) x0
      (single_clean O H I xb xc hπ hker Hq Iq ya yb yc E R x1 κ hκ)
    · have := cyl_eq.2 (pull_down Iq h0 h)
      beta_reduce; rw [hcl, ← this]; exact hy
    · have h3 : π y ∉ hexagon (π a) (π b) (e z₀) := fun h => hy (trip _ (me z₀) _ h)
      unfold pull; rw [hout _ h3]

end lift

end ReflDenseEven
