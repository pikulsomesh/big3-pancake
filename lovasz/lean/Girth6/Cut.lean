import Girth6.Sym

/-! Every proper set of hexagons has at least six links leaving it. -/

open Finset

namespace Girth6

variable {H : Type*} [DecidableEq H] [Fintype H] {τ : H × Fin 6 → H × Fin 6}

/-- Link ends in `S` whose other end is outside. -/
def dl (τ : H × Fin 6 → H × Fin 6) (S : Finset H) : ℕ :=
  (univ.filter fun x : H × Fin 6 => x.1 ∈ S ∧ (τ x).1 ∉ S).card

lemma dl_compl (inv : ∀ x, τ (τ x) = x) (S : Finset H) : dl τ Sᶜ = dl τ S := by
  unfold dl
  refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
  · intro x hx; simp only [mem_filter, mem_univ, true_and, mem_compl, not_not] at *
    rw [inv]; exact ⟨hx.2, hx.1⟩
  · intro x _ y _ h; rw [← inv x, h, inv]
  · intro x hx; simp only [mem_filter, mem_univ, true_and, mem_compl, not_not] at *
    exact ⟨τ x, by rw [inv]; exact ⟨hx.2, hx.1⟩, inv x⟩

lemma dl_submod (S R : Finset H) : dl τ (S ∩ R) + dl τ (S ∪ R) ≤ dl τ S + dl τ R := by
  unfold dl
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [mem_inter, mem_union]
  by_cases h1 : x.1 ∈ S <;> by_cases h2 : x.1 ∈ R <;> by_cases h3 : (τ x).1 ∈ S <;>
    by_cases h4 : (τ x).1 ∈ R <;> simp [h1, h2, h3, h4]

lemma dl_map (g : Sym τ) (S : Finset H) : dl τ (S.map g.σ.toEmbedding) = dl τ S := by
  symm
  unfold dl
  have key : ∀ x, (g.app x).1 ∈ S.map g.σ.toEmbedding ↔ x.1 ∈ S := fun x => by simp [Sym.app]
  refine Finset.card_bij (fun x _ => g.app x) ?_ ?_ ?_
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at *
    rw [g.app_comm, key, key]; exact hx
  · intro x _ y _ h; exact g.app_inj h
  · intro y hy
    obtain ⟨x, rfl⟩ := g.app_surj y
    simp only [mem_filter, mem_univ, true_and] at *
    rw [g.app_comm, key, key] at hy
    exact ⟨x, hy, rfl⟩

/-- Hexagons with links: every hexagon has a symmetry that rotates it by a third of a turn. -/
structure Rot (τ : H × Fin 6 → H × Fin 6) : Prop where
  inv : ∀ x, τ (τ x) = x
  ne : ∀ x, τ x ≠ x
  rot : ∀ h, ∃ g : Sym τ, g.σ h = h ∧ g.fl h = false ∧ ∀ x, g.π h x ≠ x

/-- The hypotheses on a system of hexagons. Symmetries move every link to every other link. Every
hexagon has a symmetry that rotates it by a third of a turn. Either all hexagons are equivalent, or
the two ends of each edge of the first matching have links to the same hexagon, or solutions that
are all constant on one hexagon are all constant on every hexagon. -/
structure Good (τ : H × Fin 6 → H × Fin 6) : Prop extends Rot τ where
  conn : ∀ S : Finset H, S.Nonempty → (∀ x, x.1 ∈ S → (τ x).1 ∈ S) → S = univ
  trans : ∀ x y, ∃ g : Sym τ, g.app x = y ∨ g.app x = τ y
  hex : (∀ h k, ∃ g : Sym τ, g.σ h = k) ∨ (∀ h i, (τ (h, ma i)).1 = (τ (h, i)).1) ∨
    ∀ k, (∀ Q ∈ GSol τ, ¬ NC (Q k)) → ∀ Q ∈ GSol τ, ∀ h, ¬ NC (Q h)

lemma Good.dl_pos (G : Good τ) {S : Finset H} (h0 : S.Nonempty) (h1 : S ≠ univ) : 0 < dl τ S := by
  by_contra h
  apply h1
  apply G.conn S h0
  intro x hx
  by_contra h2
  apply h
  exact Finset.card_pos.2 ⟨x, by simp [hx, h2]⟩

/-- Every proper nonempty set of hexagons has at least six links leaving it. -/
theorem Good.six_le (G : Good τ) {S : Finset H} (h0 : S.Nonempty) (h1 : S ≠ univ) :
    6 ≤ dl τ S := by
  -- a set with the fewest leaving links, and then the fewest hexagons
  let Pr : Finset (Finset H) := univ.filter fun S => S.Nonempty ∧ S ≠ univ
  have hPr : ∀ S, S ∈ Pr ↔ S.Nonempty ∧ S ≠ univ := fun S => by simp [Pr]
  obtain ⟨A₀, hA₀, hmin₀⟩ := Finset.exists_min_image Pr (dl τ) ⟨S, (hPr S).2 ⟨h0, h1⟩⟩
  obtain ⟨A, hA, hminA⟩ := Finset.exists_min_image (Pr.filter fun S => dl τ S = dl τ A₀)
    Finset.card ⟨A₀, by simp [hA₀]⟩
  rw [Finset.mem_filter] at hA
  obtain ⟨hA, hAk⟩ := hA
  have hmin : ∀ S, S.Nonempty → S ≠ univ → dl τ A ≤ dl τ S := fun S h h' => by
    rw [hAk]; exact hmin₀ S ((hPr S).2 ⟨h, h'⟩)
  have hmin2 : ∀ S, S.Nonempty → S ≠ univ → dl τ S = dl τ A → A.card ≤ S.card := fun S h h' h'' =>
    hminA S (by rw [Finset.mem_filter, hPr]; exact ⟨⟨h, h'⟩, h''.trans hAk⟩)
  rw [hPr] at hA
  refine le_trans ?_ (hmin S h0 h1)
  have hcompl : A.card ≤ Aᶜ.card := by
    refine hmin2 _ ?_ ?_ (dl_compl G.inv A)
    · rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hA.2
    · rw [ne_eq, Finset.compl_eq_univ_iff]; exact hA.1.ne_empty
  have hcard := Finset.card_add_card_compl A
  -- no link inside `A`
  have hin : ∀ x, x.1 ∈ A → (τ x).1 ∉ A := by
    intro x hx hx'
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (G.dl_pos hA.1 hA.2)
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨g, hg⟩ := G.trans x w
    set R := A.map g.σ.toEmbedding with hR
    have hRc : R.card = A.card := Finset.card_map _
    have key : ∀ x, x.1 ∈ A → (g.app x).1 ∈ R := fun x h => by simpa [hR, Sym.app] using h
    have a1 : (g.app x).1 ∈ R := key x hx
    have a2 : (τ (g.app x)).1 ∈ R := by rw [g.app_comm]; exact key _ hx'
    have h23 : w.1 ∈ R ∧ (τ w).1 ∈ R := by
      rcases hg with hg | hg
      · rw [hg] at a1 a2; exact ⟨a1, a2⟩
      · rw [hg] at a1 a2; rw [G.inv] at a2; exact ⟨a2, a1⟩
    obtain ⟨h2, h3⟩ := h23
    have hne : (A ∩ R).Nonempty := ⟨w.1, by simp [hw.1, h2]⟩
    have h4 := Finset.card_union_add_card_inter A R
    have h5 := Finset.card_pos.2 hne
    have hAR : A ∩ R ≠ univ := fun h => hw.2 (by
      have : (τ w).1 ∈ A ∩ R := h ▸ mem_univ _
      exact (mem_inter.1 this).1)
    have hU : A ∪ R ≠ univ := fun h => by
      rw [h, Finset.card_univ] at h4
      omega
    have h6 := hmin _ hne hAR
    have h7 := hmin _ (hne.mono (Finset.inter_subset_union)) hU
    have h8 := dl_submod (τ := τ) A R
    have h9 : dl τ R = dl τ A := dl_map g A
    have h10 := hmin2 _ hne hAR (by omega)
    have h11 : A ∩ R = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h10
    have h12 : A ∩ R = R := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hw.2 (h11 ▸ h12.symm ▸ h3)
  obtain ⟨a, ha⟩ := hA.1
  unfold dl
  have : (univ.image fun i : Fin 6 => (a, i)).card = 6 := by
    rw [Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).2)]; rfl
  refine this.symm.le.trans (Finset.card_le_card ?_)
  intro x hx
  simp only [mem_image, mem_univ, true_and] at hx
  obtain ⟨i, rfl⟩ := hx
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨ha, hin _ ha⟩

end Girth6
