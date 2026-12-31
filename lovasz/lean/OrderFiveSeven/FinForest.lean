import OrderFiveSeven.SixPoints

/-! A forest for the six points of `(abacac)² = 1` in a finite group, from a table for the cosets of `⟨b, c⟩`. -/

namespace OrderFiveSeven

universe u

open HardCase OrderSix PathTheorem Finset
open OrderFive (Data ac ac_mul ac_one)

/-- the rows of the points of a triple -/
noncomputable def triR (A : Data) (w : List ℕ) : ℕ × ℕ × ℕ := (A.follow w 0, A.follow (0 :: w) 0, A.follow (0 :: 1 :: w) 0)

/-- each triple has a new point and an old point; at the end all points are reached -/
noncomputable def growF (A : Data) : List (List ℕ) → List ℕ → Bool
  | [], L => Nat.beq (Nat.succ (bits L)) (Nat.pow 2 A.N)
  | w :: S, L => (fun r => ((!L.any (Nat.beq r.1)) && (L.any (Nat.beq r.2.1) || L.any (Nat.beq r.2.2))) &&
      growF A S (r.1 :: r.2.1 :: r.2.2 :: L)) (triR A w)

noncomputable def zrows (A : Data) : List ℕ := (List.range 6).map fun i => A.follow (sixPt i).reverse 0
/-- the rows from which the first row can be reached by a word of `reps` -/
noncomputable def orbR (A : Data) (reps : List (List ℕ)) : List ℕ := reps.flatMap fun w => (List.range 14).map fun y => A.follow (w ++ dw y) 0

/-- the checks: the triples `S` are a forest around the six points, and no two rows are the same point -/
structure FinC (A : Data) (R S reps : List (List ℕ)) : Prop where
  ok : A.Ok (base 7 7 ++ R) [[1], [2]]
  lt : ∀ w ∈ S ++ reps, ∀ g ∈ w, g < 3
  pos : 0 < A.N
  len : 2 * S.length + 6 = A.N
  six : (zrows A).Nodup
  grow : growF A S (zrows A) = true
  orb : bits (0 :: orbR A reps) + 1 = 2 ^ A.N

lemma mem_any {L : List ℕ} {x : ℕ} : L.any (Nat.beq x) = true ↔ x ∈ L := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, h⟩ => by rw [Nat.eq_of_beq_eq_true h]; exact hy, fun h => ⟨x, h, Nat.beq_refl x⟩⟩

lemma full_bits {L : List ℕ} {N : ℕ} (h : bits L + 1 = 2 ^ N) {x : ℕ} (hx : x < N) : x ∈ L := by
  rw [← testBit_bits, show bits L = 2 ^ N - 1 by omega, Nat.testBit_two_pow_sub_one]; simpa using hx

section
variable {G : Type u} [Group G] {a b c : G}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

lemma exists_word (I : TheoremD.Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤) (g : G) : ∃ w : List ℕ, (∀ x ∈ w, x < 3) ∧ ev a b c w = g := by
  have h : g ∈ Subgroup.closure {a, b, c} := by rw [hgen]; trivial
  have key : ∀ x ∈ ({a, b, c} : Set G), ∃ n < 3, let3 a b c n = x := by
    rintro x (rfl | rfl | rfl)
    exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩]
  have h2 : ∀ x ∈ ({a, b, c} : Set G), x⁻¹ = x := by
    rintro x (rfl | rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  induction h using Subgroup.closure_induction_right with
  | one => exact ⟨[], by simp, rfl⟩
  | mul_right x _ y hy h =>
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨n, hn, rfl⟩ := key y hy
    refine ⟨w ++ [n], fun g hg => ?_, by rw [ev_append, ev_cons, ev_nil, mul_one]⟩
    rcases List.mem_append.1 hg with h | h
    exacts [hw g h, by rw [List.mem_singleton.1 h]; exact hn]
  | mul_inv_cancel x _ y hy h =>
    rw [h2 y hy]
    obtain ⟨w, hw, rfl⟩ := h
    obtain ⟨n, hn, rfl⟩ := key y hy
    refine ⟨w ++ [n], fun g hg => ?_, by rw [ev_append, ev_cons, ev_nil, mul_one]⟩
    rcases List.mem_append.1 hg with h | h
    exacts [hw g h, by rw [List.mem_singleton.1 h]; exact hn]

variable {A : Data} {R S reps : List (List ℕ)}

theorem fin_forest [Fintype G] (F : FinC A R S reps) (I : TheoremD.Invs a b c) (hB : ∀ w ∈ base 7 7, ev a b c w = 1)
    (hR : ∀ w ∈ R, ev a b c w = 1) (hgen : Subgroup.closure {a, b, c} = ⊤) (hreps : ∀ w ∈ reps, ev a b c w ∉ 𝔻) :
    (sixPts a b c).card = 6 ∧ ∃ T : Finset G, JoinsAll a b ((sixPts a b c : Finset (G ⧸ 𝔻)) : Set (G ⧸ 𝔻)) T ∧ 2 * T.card + 6 = Nat.card (G ⧸ 𝔻) := by
  classical
  have mb : b ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have mc : c ∈ 𝔻 := Subgroup.subset_closure (by simp)
  have fixD : ∀ d ∈ 𝔻, ac (((1 : G) : G ⧸ 𝔻)) d = ((1 : G) : G ⧸ 𝔻) := fun d hd => by
    rw [ac, Pts.smul_mk, mul_one]; exact QuotientGroup.eq.2 (by simpa using hd)
  obtain ⟨V, h0, H⟩ := F.ok.spec I.a2 I.b2 I.c2 (fun w hw => (List.mem_append.1 hw).elim (hB w) (hR w)) (((1 : G) : G ⧸ 𝔻)) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact fixD _ (by simpa [ev_cons] using mb)
    · exact fixD _ (by simpa [ev_cons] using mc))
  have hV : ∀ w : List ℕ, (∀ g ∈ w, g < 3) → V (A.follow w 0) = (((ev a b c w)⁻¹ : G) : G ⧸ 𝔻) := fun w hw => by
    rw [H.follow F.ok hw F.pos, h0, ac, Pts.smul_mk, mul_one]
  have flt : ∀ w : List ℕ, (∀ g ∈ w, g < 3) → A.follow w 0 < A.N := fun w hw => F.ok.follow_lt hw F.pos
  have dl : ∀ y, ∀ g ∈ dw y, g < 3 := by
    intro y g hg
    simp only [dw, List.mem_append, List.mem_flatten, List.mem_replicate] at hg
    rcases hg with ⟨l, ⟨-, rfl⟩, h⟩ | ⟨-, rfl⟩
    · simp at h; omega
    · norm_num
  -- the rows other than the first are not the first point
  have orb : ∀ m < A.N, m ≠ 0 → ∃ w y, w ∈ reps ∧ A.follow (w ++ dw y) 0 = m := by
    intro m hm hm0
    rcases List.mem_cons.1 (full_bits F.orb hm) with h | h
    · exact (hm0 h).elim
    · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
      obtain ⟨y, -, h⟩ := List.mem_map.1 h
      exact ⟨w, y, hw, h⟩
  have wl : ∀ w y, w ∈ reps → ∀ g ∈ w ++ dw y, g < 3 := fun w y hw g hg =>
    (List.mem_append.1 hg).elim (F.lt w (List.mem_append_right _ hw) g) (dl y g)
  have ne0 : ∀ m < A.N, m ≠ 0 → V m ≠ V 0 := by
    intro m hm hm0 h
    obtain ⟨w, y, hw, rfl⟩ := orb m hm hm0
    rw [hV _ (wl w y hw), h0] at h
    have h1 := QuotientGroup.eq.1 h
    rw [inv_inv, mul_one, ev_append] at h1
    exact hreps w hw ((Subgroup.mul_mem_cancel_right _ (dw_mem y)).1 h1)
  have inj : ∀ i < A.N, ∀ j < A.N, V i = V j → i = j := by
    intro i hi j hj h
    obtain ⟨u, hu, hj0⟩ : ∃ u : List ℕ, (∀ g ∈ u, g < 3) ∧ A.follow u 0 = j := by
      by_cases h : j = 0
      · exact ⟨[], by simp, h.symm⟩
      · obtain ⟨w, y, hw, h⟩ := orb j hj h; exact ⟨_, wl w y hw, h⟩
    have hr : ∀ g ∈ u.reverse, g < 3 := fun g hg => hu g (List.mem_reverse.1 hg)
    have e1 : A.follow u.reverse j = 0 := by rw [← hj0]; exact F.ok.follow_reverse hu F.pos
    have e2 : V (A.follow u.reverse i) = V 0 := by
      rw [H.follow F.ok hr hi, h, ← H.follow F.ok hr hj, e1]
    have e3 : A.follow u.reverse i = 0 := by
      by_contra h3; exact ne0 _ (F.ok.follow_lt hr hi) h3 e2
    have e4 := F.ok.follow_reverse hr hi
    rw [List.reverse_reverse, e3, hj0] at e4
    exact e4.symm
  have surj : ∀ p : G ⧸ 𝔻, ∃ x < A.N, V x = p := by
    intro p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨w, hw, e⟩ := exists_word I hgen g⁻¹
    exact ⟨_, flt w hw, by rw [hV w hw, e, inv_inv]⟩
  have hN : Nat.card (G ⧸ 𝔻) = A.N := by
    rw [← Nat.card_fin A.N]
    refine (Nat.card_congr (Equiv.ofBijective (fun x : Fin A.N => V x) ⟨fun x y h => Fin.ext (inj _ x.2 _ y.2 h), fun p => ?_⟩)).symm
    obtain ⟨x, hx, h⟩ := surj p
    exact ⟨⟨x, hx⟩, h⟩
  -- the six points
  have p3 : ∀ i < 6, ∀ g ∈ (sixPt i).reverse, g < 3 := fun i hi g hg => pt_lt i (by omega) g (List.mem_reverse.1 hg)
  have hz : ∀ i < 6, V (A.follow (sixPt i).reverse 0) = (ev a b c (sixPt i) : G) := fun i hi => by
    rw [hV _ (p3 i hi), OrderFive.ev_rev I, inv_inv]
  have zlt : ∀ x ∈ zrows A, x < A.N := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact flt _ (p3 i (List.mem_range.1 hi))
  have hsix : (sixPts a b c).card = 6 := by
    have h1 : sixPts a b c = (zrows A).toFinset.image V := by
      ext p
      rw [mem_sixPts, mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨_, List.mem_toFinset.2 (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩), hz i hi⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
        exact ⟨i, List.mem_range.1 hi, (hz i (List.mem_range.1 hi)).symm⟩
    rw [h1, card_image_of_injOn, List.toFinset_card_of_nodup F.six]
    · simp [zrows]
    · intro x hx y hy h
      exact inj _ (zlt x (List.mem_toFinset.1 (mem_coe.1 hx))) _ (zlt y (List.mem_toFinset.1 (mem_coe.1 hy))) h
  have Slt : ∀ w ∈ S, ∀ g ∈ w, g < 3 := fun w hw => F.lt w (List.mem_append_left _ hw)
  have tr : ∀ w : List ℕ, (∀ g ∈ w, g < 3) → V (triR A w).1 = (((ev a b c w)⁻¹ : G) : G ⧸ 𝔻) ∧
      V (triR A w).2.1 = (((ev a b c w)⁻¹ * a : G) : G ⧸ 𝔻) ∧ V (triR A w).2.2 = (((ev a b c w)⁻¹ * b * a : G) : G ⧸ 𝔻) := by
    intro w hw
    have ia := inv_eq_of_mul_eq_one_left I.a2
    have ib := inv_eq_of_mul_eq_one_left I.b2
    refine ⟨hV w hw, ?_, ?_⟩
    · refine (hV (0 :: w) fun g hg => ?_).trans ?_
      · rcases List.mem_cons.1 hg with rfl | h; exacts [by norm_num, hw g h]
      · rw [ev_cons, mul_inv_rev, let0, ia]
    · refine (hV (0 :: 1 :: w) fun g hg => ?_).trans ?_
      · rcases List.mem_cons.1 hg with rfl | h
        · norm_num
        · rcases List.mem_cons.1 h with rfl | h; exacts [by norm_num, hw g h]
      · rw [ev_cons, ev_cons, mul_inv_rev, mul_inv_rev, let0, let1, ia, ib]
  -- growing the forest
  have grow : ∀ (S' : List (List ℕ)) (L : List ℕ), growF A S' L = true →
      (∀ Q : Setoid (G ⧸ 𝔻), (∀ x ∈ L, Q (V x) (V 0)) → (∀ w ∈ S', Q (V (triR A w).1) (V (triR A w).2.1) ∧ Q (V (triR A w).1) (V (triR A w).2.2)) →
        ∀ x < A.N, Q (V x) (V 0)) ∧ (S'.map fun w => (triR A w).1).Nodup ∧ ∀ w ∈ S', (triR A w).1 ∉ L := by
    intro S'
    induction S' with
    | nil =>
      intro L h
      refine ⟨fun Q hQ _ x hx => hQ x (full_bits (Nat.eq_of_beq_eq_true h) hx), by simp, by simp⟩
    | cons w S' ih =>
      intro L h
      rw [growF] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, mem_any] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨i1, i2, i3⟩ := ih _ h3
      refine ⟨fun Q hQ hS => i1 Q ?_ fun v hv => hS v (List.mem_cons_of_mem _ hv), ?_, ?_⟩
      · obtain ⟨g1, g2⟩ := hS w (List.mem_cons_self ..)
        have g0 : Q (V (triR A w).1) (V 0) := by
          rcases h2 with h2 | h2
          exacts [Q.trans g1 (hQ _ h2), Q.trans g2 (hQ _ h2)]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        exacts [g0, Q.trans (Q.symm g1) g0, Q.trans (Q.symm g2) g0, hQ x hx]
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun h => ?_, i2⟩
        obtain ⟨v, hv, e⟩ := List.mem_map.1 h
        exact i3 v hv (by rw [e]; exact List.mem_cons_self ..)
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact h1
        · exact fun h => i3 v hv (by simp [h])
  obtain ⟨g1, g2, -⟩ := grow S _ F.grow
  have nd : (S.map fun w => (ev a b c w)⁻¹).Nodup := by
    refine List.Nodup.of_map (fun g : G => (g : G ⧸ 𝔻)) ?_
    rw [List.map_map]
    have e : S.map ((fun g : G => (g : G ⧸ 𝔻)) ∘ fun w => (ev a b c w)⁻¹) = (S.map fun w => (triR A w).1).map V := by
      rw [List.map_map]; exact List.map_congr_left fun w hw => (tr w (Slt w hw)).1.symm
    rw [e]
    refine List.Nodup.map_on ?_ g2
    intro x hx y hy h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hy
    exact inj _ (flt w (Slt w hw)) _ (flt w' (Slt w' hw')) h
  refine ⟨hsix, (S.map fun w => (ev a b c w)⁻¹).toFinset, ?_, ?_⟩
  · intro Q hQ
    have hz0 : V 0 ∈ ((sixPts a b c : Finset (G ⧸ 𝔻)) : Set (G ⧸ 𝔻)) := by
      refine mem_coe.2 (mem_sixPts.2 ⟨0, by norm_num, ?_⟩)
      rw [h0]; simp [sixPt, sixWs]
    have hall := g1 Q (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      refine hQ.1 _ ?_ _ hz0
      rw [hz i (List.mem_range.1 hi)]
      exact mem_coe.2 (mem_sixPts.2 ⟨i, List.mem_range.1 hi, rfl⟩)) (fun w hw => by
      obtain ⟨e1, e2, e3⟩ := tr w (Slt w hw)
      rw [e1, e2, e3]
      exact hQ.2 _ (List.mem_toFinset.2 (List.mem_map.2 ⟨w, hw, rfl⟩)))
    intro p q
    obtain ⟨x, hx, rfl⟩ := surj p
    obtain ⟨y, hy, rfl⟩ := surj q
    exact Q.trans (hall x hx) (Q.symm (hall y hy))
  · rw [List.toFinset_card_of_nodup nd, List.length_map, hN, F.len]
end

end OrderFiveSeven
