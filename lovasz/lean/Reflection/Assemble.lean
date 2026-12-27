import Reflection.Pick
import Reflection.Multi

/-! The 2-factor of `G/K₀` and its lift to `G` (`ODD_OVERLAP.md`, section 5, any odd `|K₀|`). -/

namespace Reflection

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddOverlap (OddNormal Ker pull pull_valid pull_iff pull_same pull_ker pull_down Circle)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-! ### In the quotient -/

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}
  (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E R

/-- The 2-factor is not changed at free points. -/
lemma fre_col {x : G} (h : Fre a b c D g i neg (x : G ⧸ D)) : col0 a b c g i neg x = a := by
  refine ShortChains.col_a (fun h1 => ?_) fun h1 => ?_
  · obtain ⟨k, hk⟩ := InC.on H (cv H xb xc E R) h1
    exact h.1 (Or.inl ⟨k, hk⟩)
  · obtain ⟨u, hu, h2, -⟩ := InB.pt H (cv H xb xc E R) h1
    rcases cut_form H hu with ⟨k, hk, rfl⟩ | ⟨k, j, s, h0, hj, e, -⟩
    · exact h.1 (Or.inr ⟨k, hk, h2⟩)
    · exact h.2 _ ⟨k, j, s, h0, hj, h2.trans e, rfl⟩

include xa

/-- The 2-factor at a clean point with a cut edge. -/
lemma band_col {u w : G} (hu : Cut a b c g i neg u) (hc : ¬ Dirty a b c D g i neg (u : G ⧸ D))
    (hw : w ∈ D) : col0 a b c g i neg (u * w) = a ∨
      col0 a b c g i neg (u * w) = b ∧ (w = 1 ∨ w = b) := by
  have C := cv H xb xc E R
  have hx' : ((u * w : G) : G ⧸ D) = u := QuotientGroup.mk_mul_of_mem u hw
  by_cases h1 : InB a b c g i neg (u * w)
  · refine Or.inr ⟨ShortChains.col_b H C h1, ?_⟩
    obtain ⟨u', hu', h2, h3⟩ := InB.pt H C h1
    rw [hx'] at h2
    have h4 : u = u' := by
      by_contra hne
      obtain ⟨k, j, s, j', s', h0, hj, h0', hj', e1, e2, -⟩ := cut_two H xa xb xc E R hu hu' h2 hne
      refine hc (Or.inr (Or.inl fun l => ?_))
      rcases t2 k l with rfl | rfl
      exacts [⟨_, j, s, h0, hj, e1, rfl⟩, ⟨_, j', s', h0', hj', e2, rfl⟩]
    subst h4
    rcases h3 with h3 | h3
    · exact Or.inl (by simpa using h3)
    · exact Or.inr (mul_left_cancel h3)
  · refine Or.inl (ShortChains.col_a (fun h2 => ?_) h1)
    obtain ⟨l, hl⟩ := InC.on H C h2
    exact hc (Or.inl (Or.inl ⟨l, by rw [← hx', hl]⟩))

end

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

/-- The cycles that are not special are single in `G`. -/
lemma single_clean {x : G}
    (h : ¬ Spc (π a) (π b) (π c) (D.map π) g i neg (cyl (π a) (π b) (π c) g i neg (π x))) :
    ∀ κ ∈ Ker b c n,
      (fac a b c (pull π a b c (col0 (π a) (π b) (π c) g i neg))).Reachable x (κ * x) := by
  have C := cv Hq yb yc E R
  have h0 := ShortChains.col0_valid Hq C
  have hv := pull_valid Iq h0
  have hinv : ∀ κ ∈ Ker b c n, ∀ x, pull π a b c (col0 (π a) (π b) (π c) g i neg) (κ * x) =
      pull π a b c (col0 (π a) (π b) (π c) g i neg) x := fun κ hκ x =>
    pull_ker (by rw [← hker] at hκ; exact hκ) x
  -- an element of a clean point on this cycle
  obtain ⟨q, q1, q2, q3⟩ := rep_reach Hq Iq ya yb yc E R (π x)
  obtain ⟨y, rfl⟩ := hπ q
  have hc : ¬ Dirty (π a) (π b) (π c) (D.map π) g i neg (π y : Q ⧸ D.map π) := fun h1 =>
    h ⟨π x, rfl, by rw [← q2]; exact h1⟩
  have h2 := pull_same Iq h0 I q3
  rw [hker] at h2
  refine OddOverlap.single_transfer hinv h2 ?_
  by_cases hf : ∀ q, ¬ Bd (π a) (π b) (π c) (D.map π) g i (π y : Q ⧸ D.map π) q
  · -- a single circle
    have hF : Fre (π a) (π b) (π c) (D.map π) g i neg (π y : Q ⧸ D.map π) :=
      ⟨fun h => hc (Or.inl h), hf⟩
    have h3 : Circle (π a) (D.map π) (col0 (π a) (π b) (π c) g i neg) (π y) := fun d hd =>
      fre_col Hq yb yc E R (by rw [QuotientGroup.mk_mul_of_mem _ hd]; exact hF)
    exact fun κ hκ => (OddOverlap.pull_circle Iq h0 I h3).single O H I hv hκ
  · -- a pair
    push Not at hf
    obtain ⟨p, hp⟩ := hf
    have hc' := clean_band Hq yb yc E R hp hc
    obtain ⟨k, j, s, j0, hj, e1, e2⟩ := hp
    obtain ⟨z, hz⟩ := hπ (g k * (π c * π b) ^ j)
    have hcl : ∀ s, ¬ Dirty (π a) (π b) (π c) (D.map π) g i neg
        (nb (π a) (π b) (g k * (π c * π b) ^ j) s : Q) := fun s' => by
      by_cases hs : s = s'
      · subst hs; rwa [← e1]
      · obtain rfl := bnot_of_ne hs; rwa [← e2]
    obtain ⟨b0, b1, b2⟩ := band_ends Hq Iq ya yb yc C j0 hj
    have hin : ∀ q, q = π z ∨ q = π z * π b → col0 (π a) (π b) (π c) g i neg q = π c := fun q hq =>
      ShortChains.col_c Hq C (Inner.inC Hq ⟨k, j, j0, hj, by rwa [hz] at hq⟩)
    have hk : ∀ w : G, π w = 1 → w ∈ Ker b c n := fun w hw => by rw [← hker]; exact hw
    have hk' : ∀ w : G, π w = π b → w * b ∈ Ker b c n := fun w hw => hk _ (by
      rw [map_mul, hw, Iq.b2])
    -- the inner edge is on the cycle
    have hzy : (fac (π a) (π b) (π c) (col0 (π a) (π b) (π c) g i neg)).Reachable (π y) (π z) := by
      have s0 := step_a Hq Iq C (x := π z) (Or.inl (Inner.inC Hq ⟨k, j, j0, hj, by
        rw [hz]; exact Or.inl rfl⟩))
      have s1 : (fac (π a) (π b) (π c) (col0 (π a) (π b) (π c) g i neg)).Reachable
          (nb (π a) (π b) (g k * (π c * π b) ^ j) false) (π z) := by
        rw [← hz]; exact s0.symm
      have s2 := full_clean Hq Iq ya yb yc E R hc e1.symm
      refine s2.trans ?_
      cases s
      · exact s1
      · exact b1.symm.trans s1
    have h4 := pull_same Iq h0 I hzy
    rw [hker] at h4
    refine OddOverlap.single_transfer hinv h4
      (OddOverlap.pair_single O H I hv xb xc hinv ?_ ?_ ?_ ?_)
    · rw [pull_iff Iq h0 I (by simp)]; exact hin _ (Or.inl rfl)
    · rw [pull_iff Iq h0 I (by simp), map_mul]; exact hin _ (Or.inr rfl)
    · intro w hw
      rw [pull_iff Iq h0 I (by simp), pull_iff Iq h0 I (by simp)]
      have hu : Cut (π a) (π b) (π c) g i neg (π z * π a * π b) :=
        Or.inl ⟨k, j, j0, hj, Or.inr (by rw [hz])⟩
      have h3 := band_col Hq ya yb yc E R hu (by rw [Hq.pb, hz]; exact hcl false)
        (mul_mem Hq.b_mem (Subgroup.mem_map_of_mem π hw))
      rw [show π z * π a * π b * (π b * π w) = π (z * a * w) by
        rw [← mul_assoc, Hq.bb]; simp] at h3
      refine h3.imp id (And.imp id fun h4 => ?_)
      rcases h4 with h4 | h4
      · refine Or.inr (hk' w ?_)
        rw [← mul_one (π b), ← h4, ← mul_assoc, Iq.b2, one_mul]
      · exact Or.inl (hk w (by simpa using h4))
    · intro w hw
      rw [pull_iff Iq h0 I (by simp), pull_iff Iq h0 I (by simp)]
      have hu : Cut (π a) (π b) (π c) g i neg (π z * π b * π a) :=
        Or.inl ⟨k, j, j0, hj, Or.inl (by rw [hz])⟩
      have h3 := band_col Hq ya yb yc E R hu (by rw [hz]; exact hcl true)
        (Subgroup.mem_map_of_mem π hw)
      rw [show π z * π b * π a * π w = π (z * b * a * w) by simp] at h3
      exact h3.imp id (And.imp id (Or.imp (hk w) (hk' w)))

/-- **The lift.** -/
theorem one_cycle_lift (hv : Even (Nat.card (Q ⧸ D.map π)))
    (hD : Nat.card (D.map π) = 2 * orderOf (π c * π b)) {J : ℕ}
    (hJ : Common (π a) (D.map π) J) (hm : 150000 * J ≤ orderOf (π c * π b)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have C := cv Hq yb yc E R
  have h0 := ShortChains.col0_valid Hq C
  have J1 := one_le_J2 Hq R hJ
  obtain ⟨e, z₀, e₁, K⟩ := exists_cho2 Hq Iq ya yb yc E R hJ (by omega)
  have := Fintype.ofFinite {z // Spc (π a) (π b) (π c) (D.map π) g i neg z}
  obtain ⟨Rm, K', hM⟩ := K.red Hq Iq ya yb yc E R hJ
  obtain ⟨S, s0, s1, s2, s3⟩ := tree_of_red Hq Iq ya yb yc E R K' hJ hM (by omega) (by omega) hD hv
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
    · refine nsp z₀ true ?_
      have := K.val₁
      rw [hcl, ← this, ← hcl, ← h', h, hcl, K.val]; exact z.2
    · exact nsp1 s' (by rw [← h', h, hcl, K.val]; exact z.2)
    · exact hz (K.cy Hq Iq ya yb yc E R (h.symm.trans (h'.trans K.val₁))).1
    · exact K.cy₁ Hq Iq ya yb yc E R (h.symm.trans h')
  have ne1 : e₁ ≠ e z₀ := fun h => nsp z₀ true (by
    rw [hcl, ← K.val₁, h, K.val]; exact z₀.2)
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
      exact Or.inr ⟨true, K.val₁⟩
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

end Reflection
