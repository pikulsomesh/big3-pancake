import EvenSix.Cert
import Obstructions.CliqueBlocks

/-! Eight points and six neighbours: one closed walk of length 48 modulo `K` gives a Hamilton cycle for every
order of `K`. -/

namespace EvenSix

open EvenEight EvenEight.Cert TheoremD

variable {G : Type*} [Group G] {a b c : G}

lemma ev_map {G' : Type*} [Group G'] (π : G →* G') (w : List ℕ) :
    π (ev a b c w) = ev (π a) (π b) (π c) w := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [ev_cons, ev_cons, map_mul, ih]
    congr 1
    rcases g with _ | _ | _ | g <;> simp [lt]

/-- the walk that repeats the letters of `W` -/
def fw (a b c : G) (W : List ℕ) : ℕ → G
  | 0 => 1
  | t + 1 => fw a b c W t * lt a b c (W.getD (t % W.length) 0)

lemma fw_take (W : List ℕ) : ∀ i ≤ W.length, fw a b c W i = ev a b c (W.take i)
  | 0, _ => by simp [fw]
  | i + 1, h => by
    rw [fw, fw_take W i (by omega), Nat.mod_eq_of_lt (by omega), List.take_add_one, ev_append,
      List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]
    simp [ev]

lemma fw_add (W : List ℕ) : ∀ t, fw a b c W (W.length + t) = ev a b c W * fw a b c W t
  | 0 => by rw [Nat.add_zero, fw_take W _ le_rfl, List.take_length, fw, mul_one]
  | t + 1 => by rw [← Nat.add_assoc, fw, fw_add W t, fw, Nat.add_mod_left, mul_assoc]

lemma fw_mul (W : List ℕ) (r : ℕ) : ∀ q, fw a b c W (W.length * q + r) = ev a b c W ^ q * fw a b c W r
  | 0 => by simp
  | q + 1 => by rw [show W.length * (q + 1) + r = W.length + (W.length * q + r) by ring, fw_add, fw_mul W r q,
      pow_succ', mul_assoc]

/-- **A closed walk modulo `K` whose value generates `K`.** -/
theorem ham_of_walk [Fintype G] [DecidableEq G] (I : Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (K : Subgroup G) [K.Normal] (C : Cert) (W : List ℕ) (hC : (C.ok && noLoop C && onWalk C W) = true)
    (hW : ∀ i < 48, W.getD i 0 < 3) (hr : ∀ r ∈ C.rels, ev a b c r ∈ K) (h48 : 48 ≤ Nat.card (G ⧸ K))
    (hK : K = Subgroup.zpowers (ev a b c W)) :
    Nat.card (G ⧸ K) = 48 ∧
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at hC
  obtain ⟨⟨h1, h2⟩, h3⟩ := hC
  rw [onWalk, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, List.all_eq_true] at h3
  obtain ⟨⟨hlive, hlen⟩, hwords⟩ := h3
  let π : G →* G ⧸ K := QuotientGroup.mk' K
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hk : ∀ {x}, π x = 1 ↔ x ∈ K := fun {x} => QuotientGroup.eq_one_iff x
  have sq : ∀ {x : G}, x * x = 1 → π x * π x = 1 := fun h => by rw [← map_mul, h, map_one]
  have hgen' : Subgroup.closure {π a, π b, π c} = ⊤ := by
    have := congrArg (Subgroup.map π) hgen
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective π hπ] at this
    rw [← this]; congr 1
    simp [Set.image_insert_eq]
  have hsurj : Function.Surjective fun i : Fin 48 => π (fw a b c W i) := by
    intro x
    obtain ⟨i, hi, h⟩ := cover (sq I.a2) (sq I.b2) (sq I.c2) C hgen'
      (fun r h => by rw [← ev_map]; exact hk.2 (hr r h)) h1 h2 x⁻¹
    rw [hlive, List.mem_range] at hi
    have h4 := hwords i (List.mem_range.2 hi)
    rw [beq_iff_eq] at h4
    rw [h4, ev_reverse (sq I.a2) (sq I.b2) (sq I.c2), inv_inj] at h
    refine ⟨⟨i, hi⟩, ?_⟩
    change π (fw a b c W i) = x
    rw [fw_take W i (by omega), ev_map, h]
  have hle : Nat.card (G ⧸ K) ≤ 48 := by
    have := Nat.card_le_card_of_surjective _ hsurj; rwa [Nat.card_fin] at this
  have hcard : Nat.card (G ⧸ K) = 48 := le_antisymm hle h48
  have hinj : Function.Injective fun i : Fin 48 => π (fw a b c W i) :=
    ((Nat.bijective_iff_surjective_and_card _).2 ⟨hsurj, by rw [Nat.card_fin, hcard]⟩).1
  refine ⟨hcard, ?_⟩
  set U := ev a b c W with hU
  have hUK : U ∈ K := by rw [hK]; exact Subgroup.mem_zpowers _
  have hn : Nat.card K = orderOf U := by rw [hK, Nat.card_zpowers]
  have hpos : 0 < orderOf U := orderOf_pos U
  have hN : Fintype.card G = 48 * orderOf U := by
    rw [← Nat.card_eq_fintype_card, Subgroup.card_eq_card_quotient_mul_card_subgroup K, hcard, hn]
  have hq : ∀ i, fw a b c W i = U ^ (i / 48) * fw a b c W (i % 48) := fun i => by
    conv_lhs => rw [← Nat.div_add_mod i 48, ← hlen, fw_mul]
    rw [hlen]
  have hπq : ∀ i, π (fw a b c W i) = π (fw a b c W (i % 48)) := fun i => by
    rw [hq i, map_mul, map_pow, hk.2 hUK, one_pow, one_mul]
  refine ⟨_, CliqueBlocks.ham_of_seq (fw a b c W) (48 * orderOf U) (by omega) hN (fun i => ?_) ?_ ?_⟩
  · have h5 := hW (i % W.length) (by rw [hlen]; exact Nat.mod_lt _ (by norm_num))
    rw [SimpleGraph.mulCayley_adj, fw]
    generalize W.getD (i % W.length) 0 = g at h5
    have : lt a b c g ≠ 1 ∧ lt a b c g ∈ ({a, b, c} : Set G) := by
      interval_cases g
      · exact ⟨I.a1, by simp [lt]⟩
      · exact ⟨I.b1, by simp [lt]⟩
      · exact ⟨I.c1, by simp [lt]⟩
    exact ⟨fun h => this.1 (by simpa using h), Or.inl (by simpa using this.2)⟩
  · rw [hq]; simp [fw, pow_orderOf_eq_one]
  · intro i j hi hj h
    have h5 : i % 48 = j % 48 := by
      have h6 : π (fw a b c W (i % 48)) = π (fw a b c W (j % 48)) := by rw [← hπq, ← hπq, h]
      exact congrArg Fin.val (hinj (a₁ := ⟨i % 48, Nat.mod_lt _ (by norm_num)⟩)
        (a₂ := ⟨j % 48, Nat.mod_lt _ (by norm_num)⟩) h6)
    rw [hq i, hq j, h5, mul_left_inj] at h
    have h7 := pow_injOn_Iio_orderOf (Set.mem_Iio.2 (Nat.div_lt_of_lt_mul hi))
      (Set.mem_Iio.2 (Nat.div_lt_of_lt_mul hj)) h
    omega

end EvenSix
