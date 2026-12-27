import OrderSix.Face
import FaceSmall.Main

/-! A Hamilton cycle from the closed walk `(abac)³ = 1` through six points. This replaces the written
cycles for the two groups with 2,184 and 21,504 elements in `lovasz/order6/ORDER6.md`, section 6.3. -/

namespace OrderSix

universe u

open HardCase PathTheorem Finset FaceSmall
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

/-- `b, c, b, c, …` -/
def alt (b c : G) (i : ℕ) : G := if i % 2 = 0 then b else c

/-- If `D ∩ aDa = 1`, two triples have at most one point in common. -/
lemma tri_unique {D : Subgroup G} (H : Pts a b c D) (hfree : ∀ x ∈ D, a * x * a ∈ D → x = 1) {g h : G} {p q : G ⧸ D}
    (hpq : p ≠ q) (h1 : p ∈ tri a b D g) (h2 : q ∈ tri a b D g) (h3 : p ∈ tri a b D h)
    (h4 : q ∈ tri a b D h) : tri a b D g = tri a b D h := by
  have key : ∀ g, p ∈ tri a b D g → q ∈ tri a b D g →
      ∃ k : G, (k : G ⧸ D) = p ∧ ((k * a : G) : G ⧸ D) = q ∧ tri a b D k = tri a b D g := by
    intro g h1 h2
    obtain ⟨k, rfl, ht⟩ := H.exists_flag h1
    rw [← ht] at h2
    simp only [tri, mem_insert, mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨k, rfl, rfl, ht⟩
    · exact ⟨k * b, H.pb k, rfl, by rw [H.tri_b, ht]⟩
  obtain ⟨k, k1, k2, k3⟩ := key g h1 h2
  obtain ⟨k', k1', k2', k3'⟩ := key h h3 h4
  have e1 := QuotientGroup.eq.1 (k1.trans k1'.symm)
  have e2 := QuotientGroup.eq.1 (k2.trans k2'.symm)
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have e3 := hfree _ e1 (by
    rw [mul_inv_rev, ia] at e2
    simpa only [mul_assoc] using e2)
  rw [← k3, ← k3', inv_mul_eq_one.1 e3]

variable [Fintype G]

theorem Ok.cycle_loop [DecidableEq G] (O : Ok a b c l m) (hm : 6 ≤ m) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h : (a * b * a * c) ^ 3 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := O.I
  have braid := braid_of_pow I O.h3
  set D := Subgroup.closure {b, c} with hD
  have hb : b ∈ D := O.b_mem
  have hc : c ∈ D := O.c_mem
  have haD : a ∉ D := O.a_notMem
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have H : Pts a b c D := ⟨⟨I.a2, I.b2, braid, hb⟩, I.c2, rfl, hgen, haD⟩
  rcases Nat.even_or_odd (Nat.card (G ⧸ D)) with hv | hodd
  swap
  · exact cycle_of_odd I (orderOf_eq_prime (by rw [pow_two, I.a2]) I.a1)
      (orderOf_eq_prime (by rw [pow_two, I.b2]) I.b1) (orderOf_eq_prime (by rw [pow_two, I.c2]) I.c1)
      hgen O.h3 (Nat.not_even_iff_odd.2 hodd)
  -- products of the walk that are not in `D`
  have can : ∀ {x y : G}, y ∈ D → x ∉ D → x * y ∉ D := fun hy hx h => hx ((Subgroup.mul_mem_cancel_right _ hy).1 h)
  have can' : ∀ {x y : G}, x ∈ D → y ∉ D → x * y ∉ D := fun hx hy h => hy ((Subgroup.mul_mem_cancel_left _ hx).1 h)
  have conj : ∀ y ∈ D, y ≠ 1 → a * y * a ∉ D := fun y hy h1 h2 => h1 (O.free y hy h2)
  have n1 : a * b ∉ D := can hb haD
  have n2 : a * c ∉ D := can hc haD
  have n3 : a * b * a * c ∉ D := can hc (conj b hb I.b1)
  have n4 : a * c * a * b ∉ D := can hb (conj c hc I.c1)
  have n5 : a * b * a * c * a * b ∉ D := by
    have : a * b * a * c * a * b = b * (a * (b * c) * a) * b := by rw [braid]; group
    rw [this]
    refine can hb (can' hb (conj _ (Subgroup.mul_mem _ hb hc) fun h => I.bc ?_))
    rw [eq_inv_of_mul_eq_one_left h, ic]
  have n6 : a * c * a * b * a * c ∉ D := by
    have : a * c * a * b * a * c = a * (c * b) * a * (b * c) := by
      rw [show a * c * a * b * a * c = a * c * (a * b * a) * c by group, braid]; group
    rw [this]
    refine can (Subgroup.mul_mem _ hb hc) (conj _ (Subgroup.mul_mem _ hc hb) fun h => I.bc ?_)
    rw [eq_inv_of_mul_eq_one_right h, ic]
  have hclosed : a * b * a * c * a * b * a * c * a * b * a * c = 1 := by
    rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have n7 : a * b * a * c * a * b * a * c ∉ D := by
    have : a * b * a * c * a * b * a * c = (a * b * a * c)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← hclosed]; group
    rw [this]; exact fun h => n3 ((Subgroup.inv_mem_iff _).1 h)
  have n8 : a * c * a * b * a * c * a * b ∉ D := by
    have : a * c * a * b * a * c * a * b = (a * b)⁻¹ * (a * b * a * c * a * b * a * c) * (a * b) := by group
    have e : a * b * a * c * a * b * a * c * (a * b * a * c) = 1 := by rw [← hclosed]; group
    rw [this, eq_inv_of_mul_eq_one_left e,
      show (a * b)⁻¹ * (a * b * a * c)⁻¹ * (a * b) = (a * c * a * b)⁻¹ by group]
    exact fun h => n4 ((Subgroup.inv_mem_iff _).1 h)
  have n9 : a * b * a * c * a * b * a * c * a * b ∉ D := by
    have : a * b * a * c * a * b * a * c * a * b = (a * c)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← hclosed]; group
    rw [this]; exact fun h => n2 ((Subgroup.inv_mem_iff _).1 h)
  have a0 : alt b c 0 = b := rfl
  have a1 : alt b c 1 = c := rfl
  have a2 : alt b c 2 = b := rfl
  have a3 : alt b c 3 = c := rfl
  have a4 : alt b c 4 = b := rfl
  have a5 : alt b c 5 = c := rfl
  have w0 : HardCase.walk a (alt b c) 0 = 1 := rfl
  have w1 : HardCase.walk a (alt b c) 1 = a * b := by simp [HardCase.walk, a0]
  have w2 : HardCase.walk a (alt b c) 2 = a * b * a * c := by rw [HardCase.walk, w1, a1]
  have w3 : HardCase.walk a (alt b c) 3 = a * b * a * c * a * b := by rw [HardCase.walk, w2, a2]
  have w4 : HardCase.walk a (alt b c) 4 = a * b * a * c * a * b * a * c := by rw [HardCase.walk, w3, a3]
  have w5 : HardCase.walk a (alt b c) 5 = a * b * a * c * a * b * a * c * a * b := by rw [HardCase.walk, w4, a4]
  have w6 : HardCase.walk a (alt b c) 6 = 1 := by rw [HardCase.walk, w5, a5, hclosed]
  have hlt : ∀ i < 6, ∀ j < 6, i < j →
      ((HardCase.walk a (alt b c) i : G) : G ⧸ D) ≠ (HardCase.walk a (alt b c) j : G) := by
    intro i hi j hj hij he
    have he := QuotientGroup.eq.1 he
    interval_cases i <;> interval_cases j <;> simp only [w0, w1, w2, w3, w4, w5] at he <;>
      first
      | (exfalso; omega)
      | (refine n1 ?_; convert he using 1; group; done)
      | (refine n2 ?_; convert he using 1; group; done)
      | (refine n3 ?_; convert he using 1; group; done)
      | (refine n4 ?_; convert he using 1; group; done)
      | (refine n5 ?_; convert he using 1; group; done)
      | (refine n6 ?_; convert he using 1; group; done)
      | (refine n7 ?_; convert he using 1; group; done)
      | (refine n8 ?_; convert he using 1; group; done)
      | (refine n9 ?_; convert he using 1; group; done)
  have W : ShortWalk a b c D 6 (alt b c) :=
    { letters := fun i => by unfold alt; split_ifs <;> simp
      closed := w6
      distinct := fun i hi j hj he => by
        rcases lt_trichotomy i j with h | h | h
        · exact absurd he (hlt i hi j hj h)
        · exact h
        · exact absurd he.symm (hlt j hj i hi h) }
  -- three triples have all their points on the walk
  have T : ∀ i ∈ [0, 2, 4], tri a b D (HardCase.walk a (alt b c) i) =
      {((HardCase.walk a (alt b c) i : G) : G ⧸ D), ((HardCase.walk a (alt b c) (i + 1) : G) : G ⧸ D),
        ((HardCase.walk a (alt b c) ((i + 2) % 6) : G) : G ⧸ D)} := by
    intro i hi
    have hi2 : alt b c i = b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    have hi3 : alt b c (i + 1) = c := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    have hi4 : HardCase.walk a (alt b c) ((i + 2) % 6) = HardCase.walk a (alt b c) (i + 2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · rfl
      · rfl
      · exact w0.trans w6.symm
    have e1 : ((HardCase.walk a (alt b c) (i + 1) : G) : G ⧸ D) = (HardCase.walk a (alt b c) i * a : G) := by
      rw [HardCase.walk, hi2, QuotientGroup.mk_mul_of_mem _ hb]
    have e2 : ((HardCase.walk a (alt b c) (i + 2) : G) : G ⧸ D) = (HardCase.walk a (alt b c) i * b * a : G) := by
      rw [HardCase.walk, HardCase.walk, hi2, hi3, QuotientGroup.mk_mul_of_mem _ hc,
        show HardCase.walk a (alt b c) i * a * b * a = HardCase.walk a (alt b c) i * (a * b * a) by group, braid,
        show HardCase.walk a (alt b c) i * (b * a * b) = HardCase.walk a (alt b c) i * b * a * b by group,
        QuotientGroup.mk_mul_of_mem _ hb]
    rw [hi4, e1, e2, tri]
    congr!
  set P : ℕ → G ⧸ D := fun i => ((HardCase.walk a (alt b c) i : G) : G ⧸ D) with hP
  have hZ : ∀ i < 6, P i ∈ walkPoints a D 6 (alt b c) := fun i hi => mem_walkPoints.2 ⟨i, hi, rfl⟩
  have full : ∀ k ∈ [0, 2, 4], ∀ i ∈ [k, k + 1, (k + 2) % 6], ∀ j ∈ [k, k + 1, (k + 2) % 6], i < j → j < 6 →
      ∀ g, P i ∈ tri a b D g → P j ∈ tri a b D g → ∀ x ∈ tri a b D g, x ∈ walkPoints a D 6 (alt b c) := by
    intro k hk i hi j hj hij hj6 g h1 h2 x hx
    have hT : tri a b D (HardCase.walk a (alt b c) k) = {P k, P (k + 1), P ((k + 2) % 6)} := T k hk
    have mem : ∀ i ∈ [k, k + 1, (k + 2) % 6], P i ∈ tri a b D (HardCase.walk a (alt b c) k) := by
      intro i hi
      rw [hT]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp
    rw [tri_unique H O.free (hlt i (by omega) j hj6 hij) h1 h2 (mem i hi) (mem j hj), hT] at hx
    have hk6 : k + 1 < 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hZ _ (by omega)
    · exact hZ _ hk6
    · exact hZ _ (Nat.mod_lt _ (by norm_num))
  -- only six pairs are left for the blocked triples
  let L : Finset (ℕ × ℕ) := {(0, 3), (1, 3), (1, 4), (1, 5), (2, 5), (3, 5)}
  have hp : blocked a b D (walkPoints a D 6 (alt b c)) ≤ 6 * unit a D := by
    have h1 : (univ.filter fun g => ((tri a b D g).filter fun p => p ∈ walkPoints a D 6 (alt b c)).card = 2) ⊆
        L.biUnion fun e => univ.filter fun g => P e.1 ∈ tri a b D g ∧ P e.2 ∈ tri a b D g := by
      intro g hg
      have hg := (mem_filter.1 hg).2
      obtain ⟨p, q, hpq, he⟩ := card_eq_two.1 hg
      have hp : p ∈ (tri a b D g).filter fun p => p ∈ walkPoints a D 6 (alt b c) := by rw [he]; simp
      have hq : q ∈ (tri a b D g).filter fun p => p ∈ walkPoints a D 6 (alt b c) := by rw [he]; simp
      obtain ⟨hp, hp'⟩ := mem_filter.1 hp
      obtain ⟨hq, hq'⟩ := mem_filter.1 hq
      obtain ⟨i, hi, rfl⟩ := mem_walkPoints.1 hp'
      obtain ⟨j, hj, rfl⟩ := mem_walkPoints.1 hq'
      have main : ∀ i < 6, ∀ j < 6, i < j → P i ∈ tri a b D g → P j ∈ tri a b D g → (i, j) ∈ L := by
        intro i hi j hj hij h1 h2
        by_contra hL
        have hk : ∃ k ∈ [0, 2, 4], i ∈ [k, k + 1, (k + 2) % 6] ∧ j ∈ [k, k + 1, (k + 2) % 6] := by
          revert hL; clear h1 h2
          interval_cases i <;> interval_cases j <;> first | omega | (simp [L]; done) | decide
        obtain ⟨k, hk, hik, hjk⟩ := hk
        rw [filter_true_of_mem (full k hk i hik j hjk hij hj g h1 h2), H.tri_card] at hg
        omega
      rcases lt_trichotomy i j with h | h | h
      · exact mem_biUnion.2 ⟨(i, j), main i hi j hj h hp hq, mem_filter.2 ⟨mem_univ _, hp, hq⟩⟩
      · exact absurd (by rw [h]) hpq
      · exact mem_biUnion.2 ⟨(j, i), main j hj i hi h hq hp, mem_filter.2 ⟨mem_univ _, hq, hp⟩⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul L _ (unit a D) fun e he => ?_).trans (by simp [L])
    refine cod_le H _ _ ?_
    have : e.1 < e.2 ∧ e.2 < 6 := by
      revert e; decide
    exact hlt _ (by omega) _ this.2 this.1
  have H2 : Free2 a b c D m := { toPts := H, free := O.free, cardD := by rw [hD, card_dihedral I, O.hm] }
  have hcard : (walkPoints a D 6 (alt b c)).card = 6 := W.card_points
  have hd := H2.deg_two_m
  have hu : 0 < unit a D := by
    have := unit_mul (a := a) (D := D)
    rw [hd, H2.cardD] at this
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at this
    omega
  obtain ⟨S, hS, hS'⟩ := forest H (Z := walkPoints a D 6 (alt b c)) (by omega) hv (by rw [hcard]; decide)
    (by omega) (by omega) (by rw [hd]; nlinarith)
  convert W.hamiltonian (by norm_num) I braid hS hS'

end OrderSix
