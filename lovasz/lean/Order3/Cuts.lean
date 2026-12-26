import Order3.Map

/-! Theorem U: translations by the powers of `t`, and no edge off the closed walk is a bridge. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G]

namespace Trio
variable (T : Trio G) [Fintype G]

lemma zα (g : G) : T.zig.α g = g * T.b := rfl
lemma zτ (g : G) : T.zig.τ g = T.tau g := rfl

lemma mem_D {d : G} : d ∈ T.zig.D ↔ ∃ i : ℤ, d = T.t ^ i ∨ d = T.t ^ i * T.b := by
  simp only [zig, Finset.mem_filter, Finset.mem_univ, true_and]; rfl

lemma x_φ (g : G) : T.χ (T.zig.φ g) = - T.χ g := by
  rw [Zig.φ, zτ, T.x_tau, zα, T.x_b]

lemma x_ψ (g : G) : T.χ (T.zig.ψ g) = - T.χ g := by
  rw [Zig.ψ, zτ, zτ, zα, T.x_b, T.x_tau, T.x_tau]

/-- Left translation by a power of `t`. -/
def tl (i : ℤ) : Equiv.Perm G := Equiv.mulLeft (T.t ^ i)

lemma tl_apply (i : ℤ) (g : G) : T.tl i g = T.t ^ i * g := rfl
lemma tl_symm (i : ℤ) (g : G) : (T.tl i).symm g = T.t ^ (-i) * g := by
  rw [zpow_neg]; rfl

lemma tau_t (i : ℤ) (g : G) : T.tau (T.t ^ i * g) = T.t ^ i * T.tau g := by
  have : T.χ (T.t ^ i * g) = T.χ g := by rw [map_mul, T.xti, one_mul]
  rw [tau, tau, this]
  split_ifs <;> simp only [mul_assoc]

lemma aut (i : ℤ) : Aut T.zig (T.tl i) :=
  ⟨fun _ => (mul_assoc _ _ _).symm, fun h => (T.tau_t i h).symm⟩

lemma φ_t (i : ℤ) (g : G) : T.zig.φ (T.t ^ i * g) = T.t ^ i * T.zig.φ g := by
  rw [Zig.φ, Zig.φ, zτ, zτ, zα, zα, mul_assoc, T.tau_t]

lemma ψ_t (i : ℤ) (g : G) : T.zig.ψ (T.t ^ i * g) = T.t ^ i * T.zig.ψ g := by
  rw [Zig.ψ, Zig.ψ, zτ, zτ, zτ, zτ, zα, zα, T.tau_t, T.tau_t, mul_assoc]

lemma ttL (i j : ℤ) (g : G) : T.t ^ i * (T.t ^ j * g) = T.t ^ (i + j) * g := by
  rw [← mul_assoc, zpow_add]

lemma D_t {i : ℤ} {g : G} (h : g ∈ T.zig.D) : T.t ^ i * g ∈ T.zig.D := by
  rw [mem_D] at h ⊢
  obtain ⟨j, rfl | rfl⟩ := h
  · exact ⟨i + j, Or.inl (zpow_add _ _ _).symm⟩
  · exact ⟨i + j, Or.inr (T.ttL _ _ _)⟩

lemma C_t {i : ℤ} {g : G} : T.t ^ i * g ∈ T.zig.C ↔ g ∈ T.zig.C := by
  have key : ∀ (i : ℤ) (g : G), g ∈ T.zig.C → T.t ^ i * g ∈ T.zig.C := by
    rintro i _ ⟨d, hd, rfl | rfl | rfl⟩
    · exact ⟨_, T.D_t hd, Or.inl rfl⟩
    · exact ⟨_, T.D_t hd, Or.inr (Or.inl (T.φ_t _ _).symm)⟩
    · exact ⟨_, T.D_t hd, Or.inr (Or.inr (by rw [T.φ_t, T.φ_t]))⟩
  exact ⟨fun h => by have := key (-i) _ h; rw [T.ttL] at this; simpa using this, key i g⟩

variable [DecidableEq G]

lemma V_t {i : ℤ} {g : G} : T.t ^ i * g ∈ T.zig.V ↔ g ∈ T.zig.V := by
  rw [Zig.mem_V, Zig.mem_V, T.C_t]

lemma mem_trt {i : ℤ} {g : G} {A : Finset G} : g ∈ tr (T.tl i) A ↔ T.t ^ (-i) * g ∈ A := by
  rw [mem_tr, tl_symm]

lemma tr_V (i : ℤ) : tr (T.tl i) T.zig.V = T.zig.V := by
  ext g; rw [mem_trt, T.V_t]

lemma base_C : (1 : G) ∈ T.zig.C := T.zig.D_mem_C T.zig.base_mem

lemma D_card : 2 ≤ T.zig.D.card := by
  have h : ({1, T.b} : Finset G) ⊆ T.zig.D := by
    intro g hg
    rw [mem_D]
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact ⟨0, Or.inl (by simp)⟩
    · exact ⟨0, Or.inr (by simpa using hg)⟩
  have := Finset.card_le_card h
  rwa [Finset.card_pair] at this
  intro h
  have := congrArg T.χ h
  rw [map_one, T.xb] at this
  exact absurd this (by decide)

lemma cards : T.zig.V.card + 3 * T.zig.D.card = Fintype.card G := by
  classical
  have h1 : (Finset.univ.filter fun g => g ∈ T.zig.C).card = 3 * T.zig.D.card := by
    rw [← T.zig.ncard_C, ← Set.ncard_coe_finset]; congr 1; ext g; simp
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
    (fun g => g ∈ T.zig.C)
  rw [h1, Finset.card_univ] at h2
  have h3 : T.zig.V.card = (Finset.univ.filter fun g => ¬ g ∈ T.zig.C).card := by
    congr 1
  omega

/-- The two kinds of sites: `ψ (t^i)`, odd, and `ψ (t^i b)`, even. -/
lemma site_kind {g : G} (hg : g ∉ T.zig.C) (h : g * T.b ∈ T.zig.C) :
    ∃ i : ℤ, g = T.t ^ i * T.zig.ψ 1 ∧ T.χ g = -1 ∨ g = T.t ^ i * T.zig.ψ T.b ∧ T.χ g = 1 := by
  obtain ⟨d, hd, rfl⟩ := (T.zig.site_iff hg).1 h
  obtain ⟨i, rfl | rfl⟩ := T.mem_D.1 hd
  · exact ⟨i, Or.inl ⟨by rw [← T.ψ_t, mul_one], by rw [T.x_ψ, T.xti]⟩⟩
  · exact ⟨i, Or.inr ⟨by rw [← T.ψ_t], by rw [T.x_ψ, T.x_tb, neg_neg]⟩⟩

/-- No edge off the closed walk is a bridge. -/
lemma no_bridge {A : Finset G} (h : TC T.zig A) (hAV : A ⊆ T.zig.V) :
    (cut T.zig T.zig.V A).card ≠ 1 := by
  classical
  intro h1
  obtain ⟨H, hH⟩ : ∃ H, H = T.zig := ⟨_, rfl⟩
  rw [← hH] at h hAV h1
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun A : Finset G =>
    TC H A ∧ A ⊆ H.V ∧ (cut H H.V A).card = 1) Finset.card ⟨A, by simpa using ⟨h, hAV, h1⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hmin
  obtain ⟨h, hAV, h1⟩ := hA
  have hsmall : ∀ X, TC H X → X ⊆ A → X.card < A.card → 0 < X.card →
      2 ≤ (cut H H.V X).card := by
    intro X hT hX hlt hpos
    have h2 : (cut H H.V X).card ≠ 1 := fun h2 => by
      have := hmin X ⟨hT, hX.trans hAV, h2⟩; omega
    have h3 : (cut H H.V X).card ≠ 0 := fun h3 => by
      have h4 := hmin (A \ X) ⟨Zig.TC.sdiff H h hT, Finset.sdiff_subset.trans hAV, by
        rw [H.cut_remove hAV hX h3, h1]⟩
      rw [Finset.card_sdiff_of_subset hX] at h4
      omega
    omega
  have hau : ∀ i, Aut H (T.tl i) := fun i => hH ▸ T.aut i
  have htV : ∀ i, tr (T.tl i) H.V = H.V := fun i => hH ▸ T.tr_V i
  have hb : ∀ i : ℤ, (A ∩ tr (T.tl i) A).Nonempty → tr (T.tl i) A = A := by
    intro i hne
    by_contra hn
    have hl := Zig.inter_lt hn
    have hT := tr_TC (hau i) h
    have hV := htV i
    have h3 := cut_inter_union (H := H) H.V A (tr (T.tl i) A)
    have hcd : (cut H H.V (tr (T.tl i) A)).card = 1 := by
      rw [cut_tr (hau i) _ A hV, card_tr, h1]
    have h4 := hsmall _ (h.inter hT) Finset.inter_subset_left hl hne.card_pos
    have h10 : (A \ tr (T.tl i) A).card + (A ∩ tr (T.tl i) A).card = A.card :=
      Finset.card_sdiff_add_card_inter _ _
    have h9 := hne.card_pos
    have h5 := hsmall _ (Zig.TC.sdiff H h hT) Finset.sdiff_subset (by omega) (by omega)
    have h11 : (tr (T.tl i) A \ A).card + (tr (T.tl i) A ∩ A).card = (tr (T.tl i) A).card :=
      Finset.card_sdiff_add_card_inter _ _
    rw [Finset.inter_comm, card_tr] at h11
    have h6 := hsmall (tr (T.tl (-i)) (tr (T.tl i) A \ A))
      (tr_TC (hau _) (Zig.TC.sdiff H hT h)) (by
      intro g hg
      rw [T.mem_trt, Finset.mem_sdiff, T.mem_trt, T.ttL] at hg
      simpa using hg.1) (by rw [card_tr]; omega) (by rw [card_tr]; omega)
    rw [cut_tr (hau _) _ _ (htV _), card_tr] at h6
    have h7 := H.cut_diff_V hAV (B := tr (T.tl i) A) (by
      intro g hg
      rw [← hV, mem_tr]; exact hAV (mem_tr.1 hg))
    omega
  have hC : (1 : G) ∈ H.C := hH ▸ T.base_C
  have hne : A.Nonempty := by
    obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.1 h1
    have : g₀ ∈ cut H H.V A := by rw [hg₀]; simp
    exact ⟨g₀, (mem_cut.1 this).1⟩
  have h3 := H.cut3 h hne (fun h => by
    have := hAV (h ▸ Finset.mem_univ (1 : G))
    exact (H.mem_V.1 this) hC)
  let S := cut H Finset.univ A \ cut H H.V A
  have hSc : (cut H Finset.univ A).card ≤ S.card + 1 := by
    have := Finset.le_card_sdiff (cut H H.V A) (cut H Finset.univ A)
    change _ ≤ S.card at this
    omega
  have hs : ∀ g ∈ S, g ∈ A ∧ ∃ i : ℤ, g = T.t ^ i * H.ψ 1 ∧ T.χ g = -1 ∨
      g = T.t ^ i * H.ψ T.b ∧ T.χ g = 1 := by
    intro g hg
    simp only [S, Finset.mem_sdiff, mem_cut, Finset.mem_univ, true_and] at hg
    refine ⟨hg.1.1, ?_⟩
    have h7 := H.mem_V.1 (hAV hg.1.1)
    have h8 : H.α g ∈ H.C := by
      by_contra h8
      exact hg.2 ⟨hg.1.1, H.mem_V.2 h8, hg.1.2⟩
    rw [hH] at h7 h8 ⊢
    exact T.site_kind h7 h8
  -- two sites of the same kind give a translation that fixes the bridge
  have hinj : Set.InjOn T.χ (S : Set G) := by
    intro g₁ h5 g₂ h6 hx
    obtain ⟨m1, i, e1⟩ := hs g₁ h5
    obtain ⟨m2, j, e2⟩ := hs g₂ h6
    have hd : g₂ = T.t ^ (j - i) * g₁ := by
      rcases e1 with ⟨e1, x1⟩ | ⟨e1, x1⟩ <;> rcases e2 with ⟨e2, x2⟩ | ⟨e2, x2⟩
      · rw [e1, e2, T.ttL, sub_add_cancel]
      · rw [x1, x2] at hx; exact absurd hx (by decide)
      · rw [x1, x2] at hx; exact absurd hx (by decide)
      · rw [e1, e2, T.ttL, sub_add_cancel]
    have h8 := hb (j - i) ⟨g₂, by
      rw [Finset.mem_inter, T.mem_trt]
      refine ⟨m2, ?_⟩
      rw [hd, T.ttL]; simpa using m1⟩
    obtain ⟨g₀, hg₀⟩ := Finset.card_eq_one.1 h1
    have h9 := cut_tr (hau (j - i)) H.V A (htV _)
    rw [h8, hg₀] at h9
    have h10 : g₀ ∈ tr (T.tl (j - i)) {g₀} := by rw [← h9]; simp
    rw [T.mem_trt, Finset.mem_singleton, mul_eq_right, zpow_neg, inv_eq_one] at h10
    rw [hd, h10, one_mul]
  have hS2 : S.card ≤ 2 := by
    have := Finset.card_le_card_of_injOn (t := ({1, -1} : Finset ℤˣ)) T.χ
      (fun g _ => by rcases T.x1 g with h | h <;> simp [h]) hinj
    exact this.trans (Finset.card_le_two)
  have hcard := T.cards
  have hD := T.D_card
  rw [← hH] at hcard hD
  have hAc := Finset.card_le_card hAV
  have h6 : A.card < 6 := by
    by_contra h6
    have := H.cut4 h (not_lt.1 h6) (by omega)
    omega
  have h33 := H.card_three h
  have hpos := hne.card_pos
  obtain ⟨g₁, h5, g₂, h6', h7⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
  apply h7
  apply hinj h5 h6'
  -- `A` is one hexagon, on which the parity is constant
  obtain ⟨g, hg⟩ := hne
  have hg1 := h _ hg
  have hg2 := h _ hg1
  have hxt : ∀ g, T.χ (H.τ g) = T.χ g := fun g => by rw [hH]; exact T.x_tau g
  have hsub : ({g, H.τ g, H.τ (H.τ g)} : Finset G) ⊆ A := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hg, hg1, hg2]
  have h3c : ({g, H.τ g, H.τ (H.τ g)} : Finset G).card = 3 := by
    obtain ⟨n1, n2⟩ := H.gt_ne g
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, n1.symm, n2.symm, (H.t1 _).symm, rfl⟩
  have hAeq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hx : ∀ y ∈ A, T.χ y = T.χ g := by
    intro y hy
    rw [← hAeq] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [rfl, hxt _, by rw [hxt, hxt]]
  rw [hx _ (hs _ h5).1, hx _ (hs _ h6').1]

lemma cuts : Zig.Cuts T.zig where
  no_bridge := T.no_bridge
  card4 := by have := T.card4; rwa [Nat.card_eq_fintype_card] at this
  two_le := T.D_card

end Trio
end Order3
