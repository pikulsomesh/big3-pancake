import OrderSix.Lemma5

/-! The forest for the face (`lovasz/order6/ORDER6.md`, Theorem B), and the Hamilton cycle. -/

namespace OrderSix

universe u

open Finset HardCase PathTheorem
open Face (nZ FF zz n1 cr)
open FaceAny (Arc)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n l k φ : ℕ}

/-- The numbers for one pair of orders. Large sets have at least `k` points, `φ` is the bound for the
edges that leave them, and no `s` points are pairwise neighbours (if that is used). -/
structure Num (a : G) (D : Subgroup G) (n l k φ s : ℕ) : Prop where
  k1 : 3 ≤ k
  kn : k ≤ n
  hφk : φ ≤ 2 * (k * n)
  small : ∀ i, k ≤ i → i + 2 ≤ 2 * k → i * i + φ ≤ 2 * (i * n) + i ∨
      (∀ K, Clique a D K → K.card ≠ s) ∧ s ≤ i ∧ i * i + φ + 2 * s ≤ 2 * (i * n) + i + 2 * i + 2
  clique : k + 1 ≤ n ∨ ∀ K, Clique a D K → K.card + 1 ≠ n
  iso : 2 * l < 3 * n ∧ n ≤ l ∨ n = 5 ∧ l = 8
  num2 : 4 * l + 2 * (l * n) < 3 * φ + 2 * l
  num3 : 2 * l + 2 * (l * n) + 2 * n < 3 * φ + 2 * l
  hφ : 2 * n ≤ φ

variable [Fintype G] {s : ℕ} (H : FaceG a b c D n l)
include H

/-- many triples between two sets -/
lemma FaceG.conn (A : Finset (G ⧸ D)) (hA : ∀ z ∈ ring a c D, z ∉ A) (j : ℕ) (h1 : j ≤ A.card)
    (h2 : j ≤ (univ.filter fun x => x ∉ ring a c D ∧ x ∉ A).card) (h3 : j + l ≤ 2 * n) :
    j * 6 ≤ FF (tri a b D) (ring a c D) A := by
  set B := univ.filter fun x => x ∉ ring a c D ∧ x ∉ A with hB
  have hBZ : ∀ z ∈ ring a c D, z ∉ B := fun z hz h => (mem_filter.1 h).2.1 hz
  have hAB : Disjoint A B := disjoint_left.2 fun x h h' => (mem_filter.1 h').2.2 h
  have h4 := FaceSmall.lemmaC H.toPts (Z := ring a c D) A B hAB hBZ j h1 h2 (by
    rw [H.card_ring, H.deg_two_m, card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => ?_)]
    · omega
    · exact h.2.2 (mem_filter.2 ⟨mem_univ _, h.1, h.2.1⟩))
  rw [H.unit_eq] at h4
  exact h4.trans (FaceSmall.meet_le H.tri_card A B hA hBZ hAB)

lemma FaceG.cut_of (N : Num a D n l k φ s) (B : Finset (G ⧸ D)) (h1 : k ≤ B.card) (h2 : k ≤ Bᶜ.card) :
    φ * 6 ≤ 2 * cr (tri a b D) B :=
  H.cut s (by have := N.k1; omega) N.hφk N.small B h1 h2

lemma FaceG.cod6 (x y : G ⧸ D) (h : x ≠ y) :
    (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card ≤ 6 := by
  have := FaceSmall.cod_le H.toPts x y h
  rwa [H.unit_eq] at this

/-- The face satisfies the conditions of the count. -/
lemma FaceG.toRing (N : Num a D n l k φ s) :
    Ring (tri a b D) (n * 6) n 6 l k φ (ring a c D) := by
  have hpos : ∀ A : Finset (G ⧸ D), (∀ z ∈ ring a c D, z ∉ A) → A.Nonempty →
      (∃ x, x ∉ ring a c D ∧ x ∉ A) → 0 < FF (tri a b D) (ring a c D) A := by
    intro A hA h1 ⟨x, hx⟩
    have := H.conn A hA 1 (card_pos.2 h1) (card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩)
      (by have := H.hln; omega)
    omega
  have R : (∀ A : Finset (G ⧸ D), (∀ z ∈ ring a c D, z ∉ A) → n ≤ A.card →
      n ≤ (univ.filter fun x => x ∉ ring a c D ∧ x ∉ A).card →
      l * 6 < FF (tri a b D) (ring a c D) A + n * 6) → Ring (tri a b D) (n * 6) n 6 l k φ (ring a c D) :=
    fun iso =>
    { card3 := H.tri_card
      wpos := by norm_num
      hn := H.hn
      hM := rfl
      deg := H.deg
      cod := H.cod6
      one := fun x hx => H.one hx
      few := H.few
      ends := H.zeta
      cut := H.cut_of N
      hk := N.kn
      clique := by
        intro R _ hR h
        rcases N.clique with h1 | h1
        · omega
        · refine absurd hR (h1 R fun x hx y hy hxy => ?_)
          by_contra h2
          have := h x hx y hy hxy
          have h3 := H.cod_not hxy h2
          unfold cd at h3
          omega
      pos := hpos
      iso := iso
      hl := H.hln
      num2 := N.num2
      num3 := N.num3
      hφ := N.hφ }
  rcases N.iso with h | ⟨rfl, rfl⟩
  · refine R fun A hA h1 h2 => ?_
    have := H.hln
    have := H.conn A hA (2 * n - l) (by omega) (by omega) (by omega)
    omega
  · refine R fun A hA h1 h2 => ?_
    -- the bound for the size of a set does not use `iso`
    have hsize : ∀ A : Finset (G ⧸ D), (∀ z ∈ ring a c D, z ∉ A) →
        A.card * (5 * 6) + A.card * 6 ≤ A.card * A.card * 6 + FF (tri a b D) (ring a c D) A +
          zz (tri a b D) (ring a c D) A := by
      intro A hA
      have h3 := pairs_le H.cod6 A
      have h4 := size_gen H.tri_card H.deg A hA
      omega
    have hzz : ∀ A : Finset (G ⧸ D), (∀ z ∈ ring a c D, z ∉ A) →
        zz (tri a b D) (ring a c D) A ≤ A.card * 6 := fun A hA =>
      zz_gen H.tri_card (fun x hx => H.one hx) A hA
    have := H.lemma5 hpos hsize hzz (fun B h3 h4 => by
      refine H.cut (k := 3) (φ := 24) 0 (by norm_num) (by norm_num) (fun i h5 h6 => Or.inl ?_) B h3 h4
      rcases (by omega : i = 3 ∨ i = 4) with rfl | rfl <;> norm_num) A hA (card_pos.1 (by omega))
      (by
        obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (univ.filter fun x => x ∉ ring a c D ∧ x ∉ A).card by omega)
        exact ⟨x, (mem_filter.1 hx).2⟩)
    omega

/-- **Theorem B** of `ORDER6.md`: the forest. -/
theorem FaceG.forest (N : Num a D n l k φ s) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, JoinsAll a b (ring a c D : Set (G ⧸ D)) S ∧
      2 * S.card + (ring a c D).card = Nat.card (G ⧸ D) := by
  have h0 : ((1 : G) : G ⧸ D) ∈ ring a c D := mem_ring.2 ⟨1, Subgroup.one_mem _, rfl⟩
  rcases Order4.forest_or_part H.toPts hv (H.card_ring ▸ H.even) h0 with h | ⟨P, hP⟩
  · exact h
  have hS := FaceSmall.toSys H.toPts h0 (by rw [H.deg_two_m]; have := H.hn; omega)
    (by rw [H.card_ring]; have := H.hl; omega)
  rw [H.unit_eq, H.cardD, show 3 * (2 * n) = n * 6 by ring] at hS
  refine (FaceSmall.no_normal_of hS P hP
    (fun I₀ I₁ => (H.toRing N).no_bad I₀ I₁ (FaceSmall.pts P _)) ?_).elim
  have := P.count
  convert this

end OrderSix
