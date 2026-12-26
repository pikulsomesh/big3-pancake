import Face.Relations

/-! The Corollary of Theorem M (`lovasz/FACE.md`): a condition on the length of the extra
relations is enough. Words are lists over `Fin 3`, where 0, 1, 2 stand for `a`, `b`, `c`. -/

namespace FaceRelations

universe u

open HardCase NoShort PathTheorem Pts
open Face hiding val

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section Words
variable {m l : ℕ}

lemma word_D {δ : Tri m l} (hδ : δ ∈ Subgroup.closure {tb m l, tc m l}) :
    ∃ L : List (Fin 3), L.count 0 = 0 ∧ val (ta m l) (tb m l) (tc m l) L = δ := by
  induction hδ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨[1], by decide, by simp [val]⟩
    · rw [Set.mem_singleton_iff.1 hx]; exact ⟨[2], by decide, by simp [val]⟩
  | one => exact ⟨[], rfl, by simp [val]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨L, h1, h2⟩ := hx
    obtain ⟨L', h3, h4⟩ := hy
    exact ⟨L ++ L', by rw [List.count_append, h1, h3], by rw [val_append, h2, h4]⟩
  | inv x _ hx =>
    obtain ⟨L, h1, h2⟩ := hx
    exact ⟨L.reverse, by rw [List.count_reverse, h1], by rw [val_reverse ta2 tb2 tc2, h2]⟩

lemma word_M (n : ℕ) {w : Tri m l} (hw : w ∈ M (ta m l) (tb m l) (tc m l) n) :
    ∃ L : List (Fin 3), L.count 0 ≤ n ∧ val (ta m l) (tb m l) (tc m l) L = w := by
  induction n generalizing w with
  | zero => exact ⟨[], by simp, by rw [show w = 1 from hw]; simp [val]⟩
  | succ n ih =>
    rcases hw with hw | ⟨w', hw', δ, hδ, rfl⟩
    · obtain ⟨L, h1, h2⟩ := ih hw
      exact ⟨L, by omega, h2⟩
    · obtain ⟨L, h1, rfl⟩ := ih hw'
      obtain ⟨L', h2, rfl⟩ := word_D hδ
      refine ⟨L ++ L' ++ [0], ?_, by rw [val_append, val_append]; simp [val]⟩
      rw [List.count_append, List.count_append, h2]; simpa using h1

lemma word_Al (n : ℕ) {w : Tri m l} (hw : w ∈ Al m l n) :
    ∃ L : List (Fin 3), L.count 0 ≤ n ∧ val (ta m l) (tb m l) (tc m l) L = w := by
  obtain ⟨w, hw, δ, hδ, rfl⟩ := hw
  obtain ⟨L, h1, rfl⟩ := word_M n hw
  obtain ⟨L', h2, rfl⟩ := word_D hδ
  exact ⟨L ++ L', by rw [List.count_append, h2]; exact h1, val_append _ _⟩

/-- The homomorphism from the triangle group. -/
lemma exists_hom {G : Type*} [Group G] {a b c : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hab : (a * b) ^ 3 = 1) (hbc : (b * c) ^ m = 1) (hac : (a * c) ^ l = 1) :
    ∃ f : Tri m l →* G, f (ta m l) = a ∧ f (tb m l) = b ∧ f (tc m l) = c := by
  have hr : ∀ r ∈ rels m l, FreeGroup.lift ![a, b, c] r = 1 := by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    exacts [ha, hb, hc, hab, hbc, hac]
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr, PresentedGroup.toGroup.of hr,
    PresentedGroup.toGroup.of hr⟩

end Words

section Lift
variable {m l : ℕ} {G : Type u} [Group G] {f : Tri m l →* G}

lemma lift_mem {x y : Tri m l} {g : G} (h : g ∈ Subgroup.closure {f x, f y}) :
    ∃ e ∈ Subgroup.closure {x, y}, f e = g := by
  rw [← Set.image_pair, ← MonoidHom.map_closure] at h
  exact h

lemma map_mem {x y e : Tri m l} (h : e ∈ Subgroup.closure {x, y}) :
    f e ∈ Subgroup.closure {f x, f y} := by
  rw [← Set.image_pair, ← MonoidHom.map_closure]
  exact Subgroup.mem_map_of_mem f h

variable (hm : 5 ≤ m) (hl : 4 ≤ l) {R : ℕ} (hR : ∀ w ∈ Al m l R, f w = 1 → w = 1)
include hm hl hR

local notation "a'" => ta m l
local notation "b'" => tb m l
local notation "c'" => tc m l
local notation "DG" => Subgroup.closure {f (tb m l), f (tc m l)}
local notation "EG" => Subgroup.closure {f (ta m l), f (tc m l)}

lemma lift_P1 (h2 : 2 ≤ R) {x : G} (hx : x ∈ DG) (h : f a' * x * f a' ∈ DG) : x = 1 := by
  obtain ⟨d⟩ := exists_data (show 3 ≤ m by omega) hl
  obtain ⟨δ, hδ, rfl⟩ := lift_mem hx
  obtain ⟨δ', hδ', h1⟩ := lift_mem h
  have h3 : a' * δ * a' * δ'⁻¹ = 1 := hR _ (Al_mono h2 (Al_mul (Al_mul (Al_mul Al_a (Al_D hδ)) Al_a)
    (Al_D (Subgroup.inv_mem _ hδ')))) (by simp only [map_mul, map_inv]; rw [h1]; group)
  rw [aD d hm hl hδ (by rw [mul_inv_eq_one.1 h3]; exact hδ'), map_one]

lemma lift_edge (h2 : l / 2 + 2 ≤ R) {x x' δ δ' : G} (hx : x ∈ EG) (hx' : x' ∈ EG) (hδ : δ ∈ DG)
    (hδ' : δ' ∈ DG) (h : x * δ * f a' = x' * δ') : δ = 1 ∨ δ = f c' := by
  obtain ⟨d⟩ := exists_data (show 3 ≤ m by omega) hl
  obtain ⟨x, kx, rfl⟩ := lift_mem hx
  obtain ⟨x', kx', rfl⟩ := lift_mem hx'
  obtain ⟨δ, kδ, rfl⟩ := lift_mem hδ
  obtain ⟨δ', kδ', rfl⟩ := lift_mem hδ'
  have h3 : x'⁻¹ * x * δ * a' * δ'⁻¹ = 1 := by
    refine hR _ (Al_mono (show l / 2 + 0 + 1 + 0 ≤ R by omega) (Al_mul (Al_mul (Al_mul
      (Al_half hl (Subgroup.mul_mem _ (Subgroup.inv_mem _ kx') kx)) (Al_D kδ)) Al_a)
      (Al_D (Subgroup.inv_mem _ kδ')))) ?_
    simp only [map_mul, map_inv]
    calc (f x')⁻¹ * f x * f δ * f a' * (f δ')⁻¹ = (f x')⁻¹ * (f x * f δ * f a') * (f δ')⁻¹ := by group
      _ = 1 := by rw [h]; group
  have h4 : x * δ * a' = x' * δ' := by
    calc x * δ * a' = x' * (x'⁻¹ * x * δ * a' * δ'⁻¹) * δ' := by group
      _ = _ := by rw [h3, mul_one]
  rcases edge_face d hm hl kx kx' kδ kδ' h4 with rfl | rfl
  exacts [.inl (map_one f), .inr rfl]

lemma lift_two (h2 : l / 2 + 2 ≤ R) {x x' δ δ' ε : G} (hx : x ∈ EG) (hx' : x' ∈ EG) (hδ : δ ∈ DG)
    (hδ' : δ' ∈ DG) (hε : ε ∈ DG) (h : x * δ * f a' * ε * f a' = x' * δ') :
    (δ = 1 ∨ δ = f c') ∨ ε = 1 ∨ ε = f b' := by
  obtain ⟨d⟩ := exists_data (show 3 ≤ m by omega) hl
  obtain ⟨x, kx, rfl⟩ := lift_mem hx
  obtain ⟨x', kx', rfl⟩ := lift_mem hx'
  obtain ⟨δ, kδ, rfl⟩ := lift_mem hδ
  obtain ⟨δ', kδ', rfl⟩ := lift_mem hδ'
  obtain ⟨ε, kε, rfl⟩ := lift_mem hε
  have h3 : x'⁻¹ * x * δ * a' * ε * a' * δ'⁻¹ = 1 := by
    refine hR _ (Al_mono (show l / 2 + 0 + 1 + 0 + 1 + 0 ≤ R by omega) (Al_mul (Al_mul (Al_mul
      (Al_mul (Al_mul (Al_half hl (Subgroup.mul_mem _ (Subgroup.inv_mem _ kx') kx)) (Al_D kδ)) Al_a)
      (Al_D kε)) Al_a) (Al_D (Subgroup.inv_mem _ kδ')))) ?_
    simp only [map_mul, map_inv]
    calc (f x')⁻¹ * f x * f δ * f a' * f ε * f a' * (f δ')⁻¹
        = (f x')⁻¹ * (f x * f δ * f a' * f ε * f a') * (f δ')⁻¹ := by group
      _ = 1 := by rw [h]; group
  have h4 : x * δ * a' * ε * a' = x' * δ' := by
    calc x * δ * a' * ε * a' = x' * (x'⁻¹ * x * δ * a' * ε * a' * δ'⁻¹) * δ' := by group
      _ = _ := by rw [h3, mul_one]
  rcases two_edges d hm hl kx kx' kδ kδ' kε h4 with (rfl | rfl) | rfl | rfl
  exacts [.inl (.inl (map_one f)), .inl (.inr rfl), .inr (.inl (map_one f)), .inr (.inr rfl)]

/-- Two different faces have at most one common point. -/
lemma lift_faces (h2 : l ≤ R) : Faces (f a') (f c') DG := by
  obtain ⟨d⟩ := exists_data (show 3 ≤ m by omega) hl
  rintro g h p q hpq ⟨e1, he1, rfl⟩ ⟨e3, he3, rfl⟩ ⟨e2, he2, hp⟩ ⟨e4, he4, hq⟩
  have k1 := QuotientGroup.eq.1 hp.symm
  have k2 := QuotientGroup.eq.1 hq.symm
  obtain ⟨x, hx, ex⟩ := lift_mem (Subgroup.mul_mem _ (Subgroup.inv_mem _ he3) he1)
  obtain ⟨y, hy, ey⟩ := lift_mem (Subgroup.mul_mem _ (Subgroup.inv_mem _ he2) he4)
  obtain ⟨δ, hδ, eδ⟩ := lift_mem k1
  obtain ⟨δ', hδ', eδ'⟩ := lift_mem k2
  have h3 : x * δ * y * δ'⁻¹ = 1 := by
    refine hR _ (Al_mono (show l / 2 + 0 + l / 2 + 0 ≤ R by omega) (Al_mul (Al_mul (Al_mul
      (Al_half hl hx) (Al_D hδ)) (Al_half hl hy)) (Al_D (Subgroup.inv_mem _ hδ')))) ?_
    simp only [map_mul, map_inv, ex, ey, eδ, eδ']
    group
  have hxD : x⁻¹ ∉ Subgroup.closure {b', c'} := fun h4 => hpq (by
    rw [QuotientGroup.eq]
    have h5 := map_mem (f := f) h4
    rw [map_inv, ex] at h5
    convert h5 using 1
    group)
  have h4 : δ = 1 ∨ δ = c' := by
    refine two_faces d hm hl hδ hy (Subgroup.inv_mem _ hx) hxD ?_
    unfold SP
    have : δ * y = x⁻¹ * δ' := by
      calc δ * y = x⁻¹ * (x * δ * y * δ'⁻¹) * δ' := by group
        _ = _ := by rw [h3, mul_one]
    rw [this, mul_inv_rev, inv_mul_cancel_right]
    exact Subgroup.inv_mem _ hδ'
  have h5 : f δ ∈ EG := by
    rcases h4 with rfl | rfl
    · rw [map_one]; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
  have h6 : g⁻¹ * h = e1 * f δ * e2⁻¹ := by rw [eδ]; group
  rw [h6]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ he1 h5) (Subgroup.inv_mem _ he2)

end Lift

open Classical in
/-- **Corollary of Theorem M.** Let `|ac| ≤ |bc|` with `|ac|` even and at least 4. If every word with
at most `|ac|` letters `a` that is 1 in `G` is already 1 in the triangle group, then the Cayley graph
has a Hamilton cycle. If `9 |ac| ≤ 8 |bc|`, words with at most `|ac|/2 + 2` letters `a` are enough. -/
theorem hamilton_of_relations {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : Even (orderOf (a * c))) (hl4 : 4 ≤ orderOf (a * c))
    (hlm : orderOf (a * c) ≤ orderOf (b * c)) (R : ℕ)
    (hR : R = orderOf (a * c) ∨ 9 * orderOf (a * c) ≤ 8 * orderOf (b * c) ∧ R = orderOf (a * c) / 2 + 2)
    (hrel : ∀ L : List (Fin 3), L.count 0 ≤ R → val a b c L = 1 →
      val (ta (orderOf (b * c)) (orderOf (a * c))) (tb (orderOf (b * c)) (orderOf (a * c)))
        (tc (orderOf (b * c)) (orderOf (a * c))) L = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h4 : orderOf (a * c) = 4
  · exact Order4.hamilton_cycle_of_order4 a b c ha hb hc hab hac hbc hgen h3 (.inl h4)
  have hl5 : 5 ≤ orderOf (a * c) := by omega
  have I := invs_of_order ha hb hc hab hac hbc
  have hab3 := braid_of_pow I h3
  obtain ⟨f, fa, fb, fc⟩ := exists_hom (m := orderOf (b * c)) (l := orderOf (a * c))
    (by rw [← ha, pow_orderOf_eq_one] : a ^ 2 = 1) (by rw [← hb, pow_orderOf_eq_one] : b ^ 2 = 1)
    (by rw [← hc, pow_orderOf_eq_one] : c ^ 2 = 1) h3 (pow_orderOf_eq_one _) (pow_orderOf_eq_one _)
  have hm : 5 ≤ orderOf (b * c) := hl5.trans hlm
  have hR2 : orderOf (a * c) / 2 + 2 ≤ R := by omega
  have hw : ∀ w ∈ Al (orderOf (b * c)) (orderOf (a * c)) R, f w = 1 → w = 1 := by
    intro w hw h1
    obtain ⟨L, l1, rfl⟩ := word_Al R hw
    exact hrel L l1 (by rw [← h1, val_map, fa, fb, fc])
  have q1 := fun {x} => lift_P1 (f := f) hm hl4 hw (by omega) (x := x)
  have q2 := fun {x x' δ δ'} => lift_edge (f := f) hm hl4 hw hR2 (x := x) (x' := x') (δ := δ) (δ' := δ')
  have q3 := fun {x x' δ δ' ε} => lift_two (f := f) hm hl4 hw hR2 (x := x) (x' := x') (δ := δ)
    (δ' := δ') (ε := ε)
  have q4 := lift_faces (f := f) (R := R) hm hl4 hw
  rw [fa, fb, fc] at q1 q3
  rw [fa, fb, fc] at q4
  rw [fa, fb, fc] at q2
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have haE : a ∈ Subgroup.closure {a, c} := Subgroup.subset_closure (by simp)
  have hcE : c ∈ Subgroup.closure {a, c} := Subgroup.subset_closure (by simp)
  have HX : Hex a b (Subgroup.closure {b, c}) := ⟨I.a2, I.b2, hab3, hbD⟩
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  have P : Pts a b c (Subgroup.closure {b, c}) := ⟨HX, I.c2, rfl, hgen, haD⟩
  -- two different points of a triple are joined by an edge
  have flag : ∀ g, ∀ p ∈ tri a b (Subgroup.closure {b, c}) g,
      ∀ q ∈ tri a b (Subgroup.closure {b, c}) g, p ≠ q →
      ∃ h : G, tri a b (Subgroup.closure {b, c}) h = tri a b (Subgroup.closure {b, c}) g ∧
        (h : G ⧸ Subgroup.closure {b, c}) = p ∧ ((h * a : G) : G ⧸ Subgroup.closure {b, c}) = q := by
    intro g p hp q hq hpq
    have key : ∃ h : G, tri a b (Subgroup.closure {b, c}) h = tri a b (Subgroup.closure {b, c}) g ∧
        (h : G ⧸ Subgroup.closure {b, c}) = p := by
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨g, rfl, rfl⟩
      · exact ⟨g * a, P.tri_a g, rfl⟩
      · exact ⟨g * b * a, by rw [P.tri_a, P.tri_b], rfl⟩
    obtain ⟨h, h1, rfl⟩ := key
    rw [← h1] at hq
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨h, h1, rfl, rfl⟩
    · exact ⟨h * b, by rw [P.tri_b, h1], P.pb h, rfl⟩
  have hmem : ∀ g : G, (∃ e ∈ Subgroup.closure {a, c}, (e : G ⧸ Subgroup.closure {b, c}) = g) →
      ∃ e ∈ Subgroup.closure {a, c}, ∃ δ ∈ Subgroup.closure {b, c}, g = e * δ := by
    rintro g ⟨e, he, h⟩
    exact ⟨e, he, e⁻¹ * g, QuotientGroup.eq.1 h, by group⟩
  refine theoremM a b c ha hb hc hab hac hbc hgen h3 hl hl4 hlm (fun x hx h => q1 hx h)
    (Finset.univ.filter fun p => ∃ e ∈ Subgroup.closure {a, c},
      (e : G ⧸ Subgroup.closure {b, c}) = p) (by simp) ?_ ?_ ?_
  · rintro g ⟨p, hp, q, hq, hpq, hpZ, hqZ⟩
    obtain ⟨h, h1, rfl, rfl⟩ := flag g p hp q hq hpq
    obtain ⟨e, he, δ, hδ, h5⟩ := hmem h (by simpa using hpZ)
    obtain ⟨e', he', δ', hδ', h6⟩ := hmem (h * a) (by simpa using hqZ)
    refine ⟨h, ?_, h1.symm⟩
    rw [h5] at h6 ⊢
    rcases q2 he he' hδ hδ' h6 with rfl | rfl
    · rwa [mul_one]
    · exact Subgroup.mul_mem _ he hcE
  · rintro p hp g h hpg hph ⟨q, hq, hqZ⟩ ⟨q', hq', hqZ'⟩
    obtain ⟨g, h1, e1, rfl⟩ := flag g p hpg q hq (fun h => hp (h ▸ hqZ))
    obtain ⟨h, h2, e2, rfl⟩ := flag h p hph q' hq' (fun h => hp (h ▸ hqZ'))
    rw [← h1, ← h2]
    obtain ⟨e, he, δ, hδ, h5⟩ := hmem (g * a) (by simpa using hqZ)
    obtain ⟨e', he', δ', hδ', h6⟩ := hmem (h * a) (by simpa using hqZ')
    have hε : g⁻¹ * h ∈ Subgroup.closure {b, c} := QuotientGroup.eq.1 (e1.trans e2.symm)
    have h7 : g = e * δ * a := by rw [← h5, mul_assoc, I.a2, mul_one]
    have h8 : e * δ * a * (g⁻¹ * h) * a = e' * δ' := by rw [← h6, ← h7]; group
    rcases q3 he he' hδ hδ' hε h8 with h9 | h9 | h9
    · refine absurd ?_ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨g, ?_, e1⟩
      rw [h7]
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ he ?_) haE
      rcases h9 with rfl | rfl
      exacts [Subgroup.one_mem _, hcE]
    · rw [inv_mul_eq_one.1 h9]
    · rw [inv_mul_eq_iff_eq_mul.1 h9, P.tri_b]
  · rcases hR with h | h
    · exact .inr (q4 h.ge)
    · exact .inl h.1

/-- Exchanging `a` and `b` in a word. -/
def swapW (L : List (Fin 3)) : List (Fin 3) := L.map (Equiv.swap 0 1)

lemma val_swapW {G : Type*} [Group G] (a b c : G) (L : List (Fin 3)) :
    val b a c (swapW L) = val a b c L := by
  unfold val swapW
  rw [List.map_map]
  congr 2
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]

lemma count_swapW (L : List (Fin 3)) : (swapW L).count 1 = L.count 0 := by
  have := List.count_map_of_injective L (Equiv.swap (0 : Fin 3) 1) (Equiv.injective _) 0
  rwa [Equiv.swap_apply_left] at this

/-- The same with `a` and `b` exchanged: `|bc| ≤ |ac|` with `|bc|` even, and the letters `b` are
counted. -/
theorem hamilton_of_relations' {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : Even (orderOf (b * c))) (hl4 : 4 ≤ orderOf (b * c))
    (hlm : orderOf (b * c) ≤ orderOf (a * c)) (R : ℕ)
    (hR : R = orderOf (b * c) ∨ 9 * orderOf (b * c) ≤ 8 * orderOf (a * c) ∧ R = orderOf (b * c) / 2 + 2)
    (hrel : ∀ L : List (Fin 3), L.count 1 ≤ R → val a b c L = 1 →
      val (ta (orderOf (b * c)) (orderOf (a * c))) (tb (orderOf (b * c)) (orderOf (a * c)))
        (tc (orderOf (b * c)) (orderOf (a * c))) L = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have inv3 : ∀ {H : Type u} [Group H] {x y : H}, x * x = 1 → y * y = 1 → (x * y) ^ 3 = 1 →
      (y * x) ^ 3 = 1 := by
    intro H _ x y hx hy h
    rw [← inv_eq_one, ← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left hx,
      inv_eq_of_mul_eq_one_left hy, h]
  have h3' : (b * a) ^ 3 = 1 := inv3 (by rw [← pow_two, ← ha, pow_orderOf_eq_one])
    (by rw [← pow_two, ← hb, pow_orderOf_eq_one]) h3
  have := hamilton_of_relations b a c hb ha hc hab.symm hbc hac
    (by rw [Set.insert_comm]; exact hgen) h3' hl hl4 hlm R hR (fun L h1 h2 => ?_)
  · rwa [Set.insert_comm] at this
  · obtain ⟨f, fa, fb, fc⟩ := exists_hom (m := orderOf (b * c)) (l := orderOf (a * c))
      (a := tb (orderOf (a * c)) (orderOf (b * c))) (b := ta (orderOf (a * c)) (orderOf (b * c)))
      (c := tc (orderOf (a * c)) (orderOf (b * c)))
      (by rw [pow_two]; exact tb2) (by rw [pow_two]; exact ta2) (by rw [pow_two]; exact tc2)
      (by
        have h := tab (m := orderOf (a * c)) (l := orderOf (b * c))
        rw [← inv_eq_one, ← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left ta2,
          inv_eq_of_mul_eq_one_left tb2, h]) tac tbc
    have h5 := hrel (swapW L) (by rw [count_swapW]; exact h1) (by rw [val_swapW]; exact h2)
    have h6 := congrArg f h5
    rw [val_map, fa, fb, fc, map_one, val_swapW] at h6
    exact h6

end FaceRelations

#print axioms FaceRelations.hamilton_of_relations
#print axioms FaceRelations.hamilton_of_relations'
