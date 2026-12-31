import TwoFaces.Main
import OddOverlap.Walks
import OddOverlap.Quot

/-! Two faces joined by a grid when `D ∩ aDa` has odd order (`TWO_FACES.md`, section 2). -/

namespace OddOverlap

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop Finset
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {n : ℕ} {π : G →* Q}

/-- If the kernel lies in `D`, points of `G` and of the quotient are the same. -/
lemma mk_map_iff (hK : π.ker ≤ D) (x y : G) :
    ((π x : Q) : Q ⧸ D.map π) = (π y : Q) ↔ (x : G ⧸ D) = y := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
  constructor
  · rintro ⟨d, hd, h⟩
    have h1 : d⁻¹ * (x⁻¹ * y) ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have := D.mul_mem hd (hK h1)
    rwa [mul_inv_cancel_left] at this
  · exact Subgroup.mem_map_of_mem π

/-- An element that keeps no `a`-edge free lies, with its `a`-neighbour, in `Z`. -/
lemma good_off {cq : G → G} {Z : Set (G ⧸ D)} (hG : Good a b c Z ∅ cq)
    (ne1 : ∀ g : G, (g : G ⧸ D) ≠ (g * a : G)) {x : G} (h : cq x ≠ a) :
    (x : G ⧸ D) ∈ Z ∧ ((x * a : G) : G ⧸ D) ∈ Z := by
  let R : Setoid (G ⧸ D) := ⟨fun p q => p = q ∨ (p ∈ Z ∧ q ∈ Z),
    ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, fun h h' => by
      rcases h with rfl | h
      · exact h'
      · rcases h' with rfl | h'
        · exact Or.inr h
        · exact Or.inr ⟨h.1, h'.2⟩⟩⟩
  exact (((hG.free x).resolve_left h) R ⟨fun p hp q hq => Or.inr ⟨hp, hq⟩, by simp⟩).resolve_left
    (ne1 x)

/-- **Lifting a good 2-factor.** `K = ⟨(bc)ⁿ⟩` is normal of odd order and `Q = G/K`. A 2-factor of `Q`
is one cycle on the points of `Z` and leaves the other points alone. A forest of triples of points of
`G` that joins everything to `Z` gives a Hamilton cycle of `G`. The number of cycles above the cycle at
`Z` plays no role. -/
theorem hamilton_of_good_quot [Fintype G] [DecidableEq G] (O : OddNormal a b c n) (H : Pts a b c D)
    (I : Invs a b c) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π)
    (hker : π.ker = Ker b c n) (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c))
    {cq : Q → Q} {Z' : Set (Q ⧸ D.map π)} (hG : Good (π a) (π b) (π c) Z' ∅ cq)
    {Z : Finset (G ⧸ D)} (hZ : ∀ x : G, (x : G ⧸ D) ∈ Z ↔ ((π x : Q) : Q ⧸ D.map π) ∈ Z')
    (hne : Z.Nonempty) (hlt : Z.card < Nat.card (G ⧸ D)) {S : Finset G}
    (hS : JoinsAll a b (Z : Set (G ⧸ D)) S) (hcard : 2 * S.card + Z.card = Nat.card (G ⧸ D)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have h0q := hG.valid
  have h0 := pull_valid Iq h0q
  set col := pull π a b c cq with hcol
  have hKD : Ker b c n ≤ D := by
    rw [Subgroup.zpowers_le]; exact D.pow_mem (D.mul_mem H.b_mem H.c_mem) n
  have hk : ∀ κ ∈ Ker b c n, π κ = 1 := fun κ hκ => by rw [← hker] at hκ; exact hκ
  have hmk : ∀ κ ∈ Ker b c n, ∀ x : G, ((κ * x : G) : G ⧸ D) = x := fun κ hκ x => by
    rw [← mk_map_iff (π := π) (hker ▸ hKD), map_mul, hk κ hκ, one_mul]
  have hoff : ∀ x, col x ≠ a → (x : G ⧸ D) ∈ Z ∧ ((x * a : G) : G ⧸ D) ∈ Z := by
    intro x hx
    have := good_off hG Hq.ne1 (x := π x)
      fun h => hx ((pull_iff Iq h0q I (by simp) x).2 h)
    rwa [← map_mul, ← hZ, ← hZ] at this
  have hcirc : ∀ x : G, (x : G ⧸ D) ∉ Z → Circle a D col x := fun x hx d hd => by
    by_contra h
    have := (hoff _ h).1
    rw [QuotientGroup.mk_mul_of_mem x hd] at this
    exact hx this
  let v : G → {p // p ∉ Z} ⊕ Unit := fun y => vtx Z () (y : G ⧸ D)
  have hv1 : ∀ (y : G) (h : (y : G ⧸ D) ∉ Z), v y = Sum.inl ⟨y, h⟩ := fun y h => vtx_inl.2 rfl
  have hv2 : ∀ (y : G), (y : G ⧸ D) ∈ Z → v y = Sum.inr () := fun y h => vtx_inr.2 ⟨h, rfl⟩
  have hvp : ∀ y y' : G, (y : G ⧸ D) = y' → v y = v y' := fun y y' h => by simp only [v, h]
  have hsurj : Function.Surjective v := by
    rintro (⟨p, hp⟩ | ⟨⟩)
    · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨y, hv1 y hp⟩
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨y, hv2 y hp⟩
  have hcardV : Fintype.card ({p // p ∉ Z} ⊕ Unit) + Z.card = Nat.card (G ⧸ D) + 1 := by
    have := card_le_univ Z
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype_compl, Fintype.card_coe,
      Nat.card_eq_fintype_card]
    omega
  have hJ : JoinsV a b v S := by
    intro R hR p q
    obtain ⟨y, rfl⟩ := hsurj p
    obtain ⟨y', rfl⟩ := hsurj q
    refine hS (R.comap fun p => vtx Z () p) ⟨fun p hp q hq => ?_, hR⟩ (y : G ⧸ D) y'
    show R (vtx Z () p) (vtx Z () q)
    rw [vtx_inr.2 ⟨hp, rfl⟩, vtx_inr.2 ⟨hq, rfl⟩]
  obtain ⟨p, hp⟩ : ∃ p, p ∉ Z := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (fun p _ => hcon p : (univ : Finset (G ⧸ D)) ⊆ Z)
    rw [card_univ, ← Nat.card_eq_fintype_card] at this
    omega
  obtain ⟨e, he, y, hy, hyv⟩ := exists_touch hJ (w := Sum.inr ()) (w' := Sum.inl ⟨p, hp⟩) (by simp)
  obtain ⟨S', hyS, hS'c, hJ', -⟩ := rebase H.toHex (fun _ _ y _ => hvp _ _ (H.pb y)) hJ he hy
  have hS'c' : 2 * S'.card + 1 ≤ Fintype.card ({p // p ∉ Z} ⊕ Unit) := by omega
  have hfree : ∀ e ∈ S', ∀ y ∈ hexagon a b e, col y = a := by
    intro e he y hy
    by_contra hya
    obtain ⟨hp, hq⟩ := hoff y hya
    have k1 : (y : G ⧸ D) ∈ tri a b D e := by rw [← tri_hexagon H hy]; simp [tri]
    have k2 : ((y * a : G) : G ⧸ D) ∈ tri a b D e := by rw [← tri_hexagon H hy]; simp [tri]
    refine H.ne1 y ?_
    obtain ⟨n1, n2, n3⟩ := tree_ne hJ' hS'c' he
    simp only [tri, mem_insert, mem_singleton] at k1 k2
    generalize (y : G ⧸ D) = p at *
    generalize ((y * a : G) : G ⧸ D) = q at *
    rcases k1 with rfl | rfl | rfl <;> rcases k2 with rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd ((hv2 _ hp).trans (hv2 _ hq).symm) (by assumption)
        | exact absurd ((hv2 _ hq).trans (hv2 _ hp).symm) (by assumption)
  obtain ⟨n1, n2, -⟩ := tree_ne hJ' hS'c' hyS
  have hv : ∀ x x', v x = v x' ↔ ∃ κ ∈ Ker b c n, (fac a b c col).Reachable (κ * x) x' := by
    intro x x'
    constructor
    · intro h
      by_cases hx : (x : G ⧸ D) ∈ Z
      · rw [hv2 x hx] at h
        have hx' := (vtx_inr.1 h.symm).1
        have := pull_same Iq h0q I (hG.rZ (π x) (π x') ((hZ _).1 hx) ((hZ _).1 hx'))
        rwa [hker] at this
      · rw [hv1 x hx] at h
        refine ⟨1, one_mem _, ?_⟩
        rw [one_mul]
        exact (hcirc x hx).reach I h0 H.D_eq (vtx_inl.1 h.symm).symm
    · rintro ⟨κ, hκ, ⟨w⟩⟩
      rw [← hvp _ _ (hmk κ hκ x)]
      clear_value v
      generalize κ * x = z at w ⊢
      induction w with
      | nil => rfl
      | cons hadj _ ih =>
        refine Eq.trans ?_ ih
        obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
        rcases hs with rfl | rfl | rfl
        · obtain ⟨p1, p2⟩ := hoff _ (Ne.symm h1)
          rw [hv2 _ p1, hv2 _ p2]
        · exact hvp _ _ (H.pb _).symm
        · exact hvp _ _ (QuotientGroup.mk_mul_of_mem _ H.c_mem).symm
  obtain ⟨col', h1, h2⟩ := lift_tree O H I h0 xb xc (fun κ hκ x => pull_ker (hk κ hκ) x) hsurj
    hv hyS
    (hcirc _ fun h => n1 (hyv.trans (hv2 _ h).symm))
    (hcirc _ fun h => n2 (hyv.trans (hv2 _ h).symm))
    (fun y' hy' κ hκ => (hcirc y' fun h => hy' ((hv2 _ h).trans hyv.symm)).single O H I h0 hκ)
    hfree hJ' hS'c'
  exact I.hamiltonian h1 h2

/-- If `|D ∩ aDa|` is odd, it is a normal subgroup `⟨(bc)ⁿ⟩`. -/
theorem oddNormal_of_overlap [Finite G] (I : Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hodd : Odd (overlap a (Subgroup.closure {b, c}))) :
    ∃ n, OddNormal a b c n ∧ orderOf (b * c) = overlap a (Subgroup.closure {b, c}) * n ∧
      (Subgroup.closure {b, c} ⊓ (Subgroup.closure {b, c}).map (MulAut.conj a).toMonoidHom :
        Subgroup G) = Ker b c n := by
  unfold overlap at hodd ⊢
  set K : Subgroup G := Subgroup.closure {b, c} ⊓
    (Subgroup.closure {b, c}).map (MulAut.conj a).toMonoidHom with hKdef
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c} := by
    intro x
    rw [hKdef, Subgroup.mem_inf]
    refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      rwa [show a * (a * y * a) * a = (a * a) * y * (a * a) by group, I.a2, one_mul, mul_one]
    · refine ⟨_, h, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      rw [show a * (a * x * a) * a = (a * a) * x * (a * a) by group, I.a2, one_mul, mul_one]
  have hrot : K ≤ Subgroup.zpowers (b * c) := by
    intro x hx
    obtain ⟨-, -, hmem⟩ := dihedral I
    rcases (hmem x).1 ((hK x).1 hx).1 with h | h
    · exact h
    · have h1 : x * x = 1 := by
        obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 h
        have hk : (b * c) ^ k = b * x := hk
        have := CoreWalk.conj_b (n := k) I
        rw [hk, ← mul_assoc, I.b2, one_mul, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2] at this
        have h2 : x = x⁻¹ := mul_right_cancel this
        nth_rw 2 [h2]; exact mul_inv_cancel x
      have h2 : (⟨x, hx⟩ : K) ^ 2 = 1 := Subtype.ext (by rw [Subgroup.coe_pow, pow_two]; exact h1)
      have h3 : (⟨x, hx⟩ : K) ^ Nat.card K = 1 := pow_card_eq_one'
      obtain ⟨m, hm⟩ := hodd
      rw [hm, pow_succ, pow_mul, h2, one_pow, one_mul] at h3
      rw [show x = 1 from congrArg Subtype.val h3]; exact one_mem _
  -- `K = ⟨(bc)ⁿ⟩`
  have m0 : 0 < orderOf (b * c) := orderOf_pos _
  have hdvd : Nat.card K ∣ orderOf (b * c) := by
    rw [← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le hrot
  obtain ⟨n, hn⟩ := hdvd
  have hq : 0 < Nat.card K := Nat.card_pos
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn; omega
  have hKn : ∀ K' : Subgroup G, K' ≤ Subgroup.zpowers (b * c) → Nat.card K' = Nat.card K →
      K' = Subgroup.zpowers ((b * c) ^ n) := by
    intro K' h1 h2
    refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) ?_
    · obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 (h1 hx)
      have h4 : (b * c) ^ (j * Nat.card K) = 1 := by
        have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hx⟩ : K')))
        rw [pow_mul, ← h2]
        exact this
      have h5 := orderOf_dvd_of_pow_eq_one h4
      rw [hn, mul_comm j] at h5
      obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left hq h5
      beta_reduce
      rw [ht, pow_mul]
      exact Subgroup.npow_mem_zpowers _ _
    · rw [Nat.card_zpowers, h2, orderOf_pow_of_dvd n0.ne' ⟨_, by rw [hn, mul_comm]⟩, hn,
        Nat.mul_div_cancel _ n0]
  have e := hKn K hrot rfl
  have hnorm : K.Normal := by
    have key : ∀ s ∈ ({a, b, c} : Set G), ∀ x ∈ K, s * x * s⁻¹ ∈ K := by
      have inv : ∀ s, (∀ k : ℕ, s * (b * c) ^ k * s = ((b * c) ^ k)⁻¹) → s⁻¹ = s →
          ∀ x ∈ K, s * x * s⁻¹ ∈ K := by
        intro s h1 h2 x hx
        obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hrot hx)
        rw [h2]
        have := K.inv_mem hx
        rwa [← h1 k] at this
      rintro s (rfl | rfl | rfl)
      · intro x hx
        rw [inv_eq_of_mul_eq_one_left I.a2]
        obtain ⟨h1, h2⟩ := (hK x).1 hx
        refine (hK _).2 ⟨h2, ?_⟩
        rwa [show s * (s * x * s) * s = (s * s) * x * (s * s) by group, I.a2, one_mul, mul_one]
      · exact inv s (fun k => CoreWalk.conj_b (n := k) I) (inv_eq_of_mul_eq_one_left I.b2)
      · exact inv s (fun k => CoreWalk.conj_c (n := k) I) (inv_eq_of_mul_eq_one_left I.c2)
    have hs : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s := by
      rintro s (rfl | rfl | rfl)
      exacts [inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2,
        inv_eq_of_mul_eq_one_left I.c2]
    refine ⟨fun x hx y => ?_⟩
    have hy : y ∈ Subgroup.closure {a, b, c} := by rw [hgen]; trivial
    induction hy using Subgroup.closure_induction_right generalizing x with
    | one => simpa using hx
    | mul_right y _ s hs' ih =>
      have := ih _ (key s hs' x hx)
      rwa [show y * (s * x * s⁻¹) * y⁻¹ = y * s * x * (y * s)⁻¹ by group] at this
    | mul_inv_cancel y _ s hs' ih =>
      have := ih _ (key s hs' x hx)
      rw [hs s hs']
      rwa [show y * (s * x * s⁻¹) * y⁻¹ = y * s * x * (y * s)⁻¹ by group] at this
  refine ⟨n, ⟨n0, ⟨_, by rw [hn, mul_comm]⟩, e ▸ hnorm, ?_⟩, hn, e⟩
  rwa [e, Nat.card_zpowers] at hodd

end OddOverlap

namespace TwoFaces

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap Finset
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The change made in `G/K`, for any set of points. If the elements `f i` of the points of `Z` give in
every quotient by a subgroup of `D` a 2-factor that is one cycle on them, `G` has a Hamilton cycle. -/
theorem of_good {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : a * b * (c * (a * b) * c) = c * (a * b) * c * (a * b))
    (hodd : Odd (Nat.card (Subgroup.closure {b, c} ⊓
      (Subgroup.closure {b, c}).map (MulAut.conj a).toMonoidHom : Subgroup G)))
    {l : ℕ} (hlD : (a * c) ^ l ∈ Subgroup.closure {b, c})
    {Z : Finset (G ⧸ Subgroup.closure {b, c})} (hZ : ∀ p, p ∈ Z ↔ ∃ i < 2 * l + 2, p = (pts a b c l i : G))
    (hZe : Even Z.card) (hZ4 : 4 ≤ Z.card)
    (hd : 2 * Z.card ≤
      {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard)
    (hgood : ∀ {Q : Type u} [Group Q] [Finite Q] {a' b' c' : Q} {D' : Subgroup Q} {χ : Q →* ℤˣ},
      Invs a' b' c' → a' * b' * (c' * (a' * b') * c') = c' * (a' * b') * c' * (a' * b') →
      a' * b' * a' = b' * a' * b' → (a' * c') ^ l = 1 → D' = Subgroup.closure {b', c'} →
      χ a' = -1 → χ b' = -1 → χ c' = -1 → b' * c' ≠ c' * b' →
      (∀ i j, ((pts a' b' c' l i : Q) : Q ⧸ D') = (pts a' b' c' l j : Q) ↔
        ((pts a b c l i : G) : G ⧸ Subgroup.closure {b, c}) = (pts a b c l j : G)) →
      ∃ col, Good a' b' c' (((Finset.range (2 * l + 2)).image fun i =>
        ((pts a' b' c' l i : Q) : Q ⧸ D') : Finset (Q ⧸ D')) : Set (Q ⧸ D')) ∅ col) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  have braid := braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  change _ ≤ (nbrs a (Subgroup.closure {b, c})).ncard at hd
  have haD : a ∉ Subgroup.closure {b, c} := notMem_of_degree (by omega)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨n, O, hmn, hKn⟩ := oddNormal_of_overlap I hgen hodd
  have hn3 : 3 ≤ n := by
    have h1 := degree_eq I
    rw [hmn] at h1
    have h2 : 0 < overlap a (Subgroup.closure {b, c}) := hodd.pos
    have h4 : (nbrs a (Subgroup.closure {b, c})).ncard = 2 * n :=
      Nat.eq_of_mul_eq_mul_right h2 (by rw [h1]; ring)
    omega
  -- `(ac)^l` lies in `K`
  have hlK : (a * c) ^ l ∈ Ker b c n := by
    have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
    have h1 : a * (a * c) ^ l * a = ((a * c) ^ l)⁻¹ := by
      have := map_pow (MulAut.conj a).toMonoidHom (a * c) l
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia] at this
      rw [this, ← inv_pow, mul_inv_rev, ia, inv_eq_of_mul_eq_one_left I.c2, ← mul_assoc, I.a2, one_mul]
    have h2 : (a * c) ^ l ∈ (Subgroup.closure {b, c} ⊓
        (Subgroup.closure {b, c}).map (MulAut.conj a).toMonoidHom : Subgroup G) := by
      refine ⟨hlD, ((a * c) ^ l)⁻¹, inv_mem hlD, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      rw [← h1, show a * (a * (a * c) ^ l * a) * a = (a * a) * (a * c) ^ l * (a * a) by group, I.a2,
        one_mul, mul_one]
    rwa [hKn] at h2
  -- the quotient
  have hN := O.normal
  let π : G →* G ⧸ Ker b c n := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : π.ker = Ker b c n := QuotientGroup.ker_mk' _
  have hKD : π.ker ≤ Subgroup.closure {b, c} := by
    rw [hker, Subgroup.zpowers_le]; exact Subgroup.pow_mem _ (mul_mem H.b_mem H.c_mem) n
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ Ker b c n := fun x => by
    rw [← MonoidHom.mem_ker, hker]
  have hKχ : ∀ x ∈ Ker b c n, χ x = 1 := fun x hx => sign_K xb xc hx
  have hne : ∀ x y : G, y * y = 1 → π x = π y → x * y ∈ Ker b c n := fun x y hy h => by
    rw [← hK1, map_mul, h, ← map_mul, hy, map_one]
  have h1ne : ∀ s : G, χ s = -1 → π s ≠ 1 := fun s hs h => by
    have := hKχ s ((hK1 s).1 h)
    rw [hs] at this; exact absurd this (by decide)
  have aD : ∀ s ∈ Subgroup.closure {b, c}, s * s = 1 → π a ≠ π s := fun s hs h2 h => by
    have h4 := hKD (hker ▸ hne a s h2 h)
    have := mul_mem h4 hs
    rw [mul_assoc, h2, mul_one] at this
    exact haD this
  have Iq : Invs (π a) (π b) (π c) := by
    refine ⟨by rw [← map_mul, I.a2, map_one], by rw [← map_mul, I.b2, map_one],
      by rw [← map_mul, I.c2, map_one], h1ne a xa, h1ne b xb, h1ne c xc, aD b H.b_mem I.b2,
      aD c H.c_mem I.c2, fun h => ?_⟩
    have h4 := least O.dvd 1 (by rw [pow_one]; exact hne b c I.c2 h)
    have := Nat.le_of_dvd one_pos h4
    omega
  have Hq : Pts (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π) := by
    refine ⟨⟨Iq.a2, Iq.b2, ?_, Subgroup.mem_map_of_mem π H.b_mem⟩, Iq.c2, ?_, ?_, ?_⟩
    · simp only [← map_mul, braid]
    · rw [MonoidHom.map_closure, Set.image_pair]
    · rw [show ({π a, π b, π c} : Set _) = π '' {a, b, c} by
        rw [Set.image_insert_eq, Set.image_pair], ← MonoidHom.map_closure, hgen,
        Subgroup.map_top_of_surjective _ hπ]
    · rintro ⟨d, hd, h⟩
      have h4 : d⁻¹ * a ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
      have := mul_mem hd (hKD h4)
      rw [mul_inv_cancel_left] at this
      exact haD this
  let χq : G ⧸ Ker b c n →* ℤˣ := QuotientGroup.lift _ χ hKχ
  have ya : χq (π a) = -1 := xa
  have yb : χq (π b) = -1 := xb
  have yc : χq (π c) = -1 := xc
  have hord : orderOf (π b * π c) = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (least O.dvd _ ?_)
    · rw [← map_mul, ← map_pow, hK1]; exact Subgroup.mem_zpowers _
    · rw [← hK1, map_pow, map_mul]; exact pow_orderOf_eq_one _
  have hidx : Nat.card ((G ⧸ Ker b c n) ⧸ (Subgroup.closure {b, c}).map π) =
      Nat.card (G ⧸ Subgroup.closure {b, c}) := Subgroup.index_map_eq _ hπ hKD
  have hcommq : π b * π c ≠ π c * π b := by
    intro h
    have h2 : (π b * π c) ^ 2 = 1 := by
      rw [pow_two]; nth_rw 2 [h]; rw [mul_assoc, ← mul_assoc (π c) (π c), Iq.c2, one_mul, Iq.b2]
    have h4 := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h2)
    omega
  have : Finite (G ⧸ Ker b c n) := inferInstance
  have hrq : π a * π b * (π c * (π a * π b) * π c) = π c * (π a * π b) * π c * (π a * π b) := by
    simp only [← map_mul, hr]
  have hlq : (π a * π c) ^ l = 1 := by rw [← map_mul, ← map_pow, hK1]; exact hlK
  have hpts : ∀ i, pts (π a) (π b) (π c) l i = π (pts a b c l i) := fun i => by
    unfold pts x₀; split_ifs <;> simp
  obtain ⟨cq, hG⟩ := hgood Iq hrq Hq.braid hlq Hq.D_eq ya yb yc hcommq fun i j => by
    rw [hpts, hpts, mk_map_iff hKD]
  obtain ⟨S, hS, hS'⟩ := FaceAll.forest H (Z := Z) hv hZe hZ4 hd
  have hle : (nbrs a (Subgroup.closure {b, c})).ncard ≤ Nat.card (G ⧸ Subgroup.closure {b, c}) :=
    ncard_nbrs_le
  refine hamilton_of_good_quot O H I xb xc hπ hker Hq Iq hG (Z := Z) (fun x => ?_)
    (Finset.card_pos.1 (by omega)) (by omega) hS hS'
  simp only [hZ, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range, hpts,
    mk_map_iff hKD, eq_comm]

/-- **Theorem 2 of `TWO_FACES.md`.** A finite group is generated by distinct involutions `a, b, c` with
`(ab)³ = 1`, and `ab` commutes with `c(ab)c`. Let `D = ⟨b, c⟩`, let `|D ∩ aDa|` be odd, and let `d` be
the number of neighbours of a point. Let `l ≥ 3`, `(ac)^l ∈ D` and `2(2l + 2) ≤ d`, and let the `2l + 2`
points `pts a b c l i` be different. Then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_cycle_of_odd_overlap {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hr : a * b * (c * (a * b) * c) = c * (a * b) * c * (a * b))
    (hodd : Odd (Nat.card (Subgroup.closure {b, c} ⊓
      (Subgroup.closure {b, c}).map (MulAut.conj a).toMonoidHom : Subgroup G)))
    {l : ℕ} (hl : 3 ≤ l) (hlD : (a * c) ^ l ∈ Subgroup.closure {b, c})
    (hd : 2 * (2 * l + 2) ≤
      {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)}.ncard)
    (hinj : ∀ i < 2 * l + 2, ∀ j < 2 * l + 2,
      ((pts a b c l i : G) : G ⧸ Subgroup.closure {b, c}) = (pts a b c l j : G) → i = j) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  set Z := (Finset.range (2 * l + 2)).image fun i =>
    ((pts a b c l i : G) : G ⧸ Subgroup.closure {b, c}) with hZ
  have hcard : Z.card = 2 * l + 2 := by
    rw [hZ, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact hinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) h
  refine of_good a b c ha hb hc hab hac hbc hgen h3 hr hodd hlD (Z := Z)
    (fun p => by simp [hZ, eq_comm]) (by rw [hcard]; exact ⟨l + 1, by ring⟩) (by omega) (by rwa [hcard])
    fun {Q} _ _ a' b' c' D' χ Iq hrq brq hlq hD' ya yb yc hcq hiff => ?_
  have hb' : b' ∈ D' := by rw [hD']; exact Subgroup.subset_closure (by simp)
  have hc' : c' ∈ D' := by rw [hD']; exact Subgroup.subset_closure (by simp)
  have W := tog Iq hrq brq hlq hl hb' hc' fun i hi j hj h => hinj i hi j hj ((hiff i j).1 h)
  exact ⟨_, W.good Iq hD' (a' * c') (connected Iq hrq brq hlq hl hb' hc' ya yb yc hcq W)⟩

end TwoFaces

#print axioms TwoFaces.hamilton_cycle_of_odd_overlap
