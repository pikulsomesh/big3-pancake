import ReflLiftAb.Cover
import ReflLiftAb.All

/-! `|bc| = 6|x|`, `k ≡ -1`, an odd number of points in `G/N`, and `X` of even order. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift ReflAbel Classical
open scoped Pointwise
open FaceAny (Arc)

universe u

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c r : G} {k : ℤ}

/-- the points and the forests of the torus -/
lemma six_facts (S : Set' a b c r (Subgroup.closure {b, c}) k 6) (hd : 6 ∣ orderOf (c * b)) {i : ℤ} (hi : k = (6 : ℕ) * i - 1)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N) :
    ∀ E : Subgroup Q, E = (Subgroup.closure {b, c}).map φ → Odd (Nat.card (Q ⧸ E)) →
    ∃ p₀ p₁ q₀ q₁ y : Q ⧸ E, (φ 1 : Q) = p₀ ∧ (φ (a * b * a * c) : Q) = p₁ ∧ (φ a : Q) = q₀ ∧ (φ (a * b * a * c * a) : Q) = q₁ ∧
      p₀ ≠ p₁ ∧ q₀ ∉ ({p₀, p₁} : Set (Q ⧸ E)) ∧ q₁ ∉ ({p₀, p₁} : Set (Q ⧸ E)) ∧ y ∉ ({p₀, p₁} : Set (Q ⧸ E)) ∧
      q₀ ≠ q₁ ∧ q₁ ≠ y ∧ (∃ e : Q, (e : Q) = p₀ ∧ (e * φ a : Q) = q₁ ∧ (e * φ b * φ a : Q) = y) ∧
      ∀ q, q = q₀ ∨ q = q₁ ∨ q = y → ∃ T : Finset Q, JoinsAll (φ a) (φ b) ({p₀, p₁} ∪ {q} : Set (Q ⧸ E)) T ∧
        2 * T.card + 3 ≤ Nat.card (Q ⧸ E) := by
  rintro _ rfl hv
  have O := tor_neg S hd hφ hk hi
  have P := S.pts hk hφ
  have sh : ∀ x, φ b * (φ b * x) = x := fun x => by rw [← mul_assoc, P.b2, one_mul]
  have sc : ∀ x, φ c * (φ c * x) = x := fun x => by rw [← mul_assoc, P.c2, one_mul]
  have bE : φ b ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.bD
  have cE : φ c ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.cD
  have e0 : qp φ (Subgroup.closure {b, c}) 1 = Tor.pp (φ a) (φ b) (φ b * φ c * φ b) _ 0 0 := by rw [Tor.pp, Tor.tt0, qp, map_one]
  have e1 : qp φ (Subgroup.closure {b, c}) a = Tor.pp (φ a) (φ b) (φ b * φ c * φ b) _ 1 0 := O.nb0
  have e2 : qp φ (Subgroup.closure {b, c}) (b * a) = Tor.pp (φ a) (φ b) (φ b * φ c * φ b) _ 1 (-1) := by rw [← O.nb5, qp, map_mul]
  have e3 : qp φ (Subgroup.closure {b, c}) (c * a) = Tor.pp (φ a) (φ b) (φ b * φ c * φ b) _ 0 (-1) := by
    have := O.B_act 0 1
    rw [← O.nb1, Tor.smk] at this
    rw [show (-(0 + 1) : ℤ) = -1 by norm_num] at this
    rw [← this, qp, map_mul]; congr 1; simp only [mul_assoc, sh]
  have e4 : qp φ (Subgroup.closure {b, c}) ((c * b) ^ (2 : ℤ) * b * a) = Tor.pp (φ a) (φ b) (φ b * φ c * φ b) _ (-1) 0 := by
    have := O.c_act 0 (-1)
    rw [← e3] at this
    have h2 := O.B_act (0 + -1) (- -1)
    rw [← this] at h2
    rw [show (0 + -1 : ℤ) = -1 by norm_num, show (-(-1 + - -1) : ℤ) = 0 by norm_num] at h2
    rw [← h2]
    have h3 : φ ((c * b) ^ (2 : ℤ) * b * a) = φ b * (φ b * φ c * φ b * φ (c * a)) := by
      rw [zpow_two]; simp only [map_mul, mul_assoc, sh]
    rw [qp, h3]; rfl
  have hw := S.sq hi
  have hw1 : φ ((a * b * a * c) * (a * b * a * c)) = 1 := by rw [hw]; exact (S.kN hk).2 (S.ZN _)
  have w1 : qp φ (Subgroup.closure {b, c}) (b * a) = (φ (a * b * a * c) : Q) := by
    rw [S.braid, show b * a * b * c = b * a * (b * c) by simp only [mul_assoc], map_mul φ (b * a)]
    exact (QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem _ (Subgroup.mul_mem _ S.bD S.cD))).symm
  have w3 : qp φ (Subgroup.closure {b, c}) (c * a) = (φ (a * b * a * c * a) : Q) := by
    have h1 : φ (a * b * a * c) = φ (c * a * b * a) := by
      rw [map_mul] at hw1
      rw [eq_inv_of_mul_eq_one_left hw1, ← map_inv]; congr 1
      simp only [mul_inv_rev, S.ia, S.ib, S.ic, mul_assoc]
    rw [map_mul, h1, ← map_mul, show c * a * b * a * a = c * a * b * (a * a) by simp only [mul_assoc], S.a2, mul_one, map_mul φ (c * a)]
    exact (QuotientGroup.mk_mul_of_mem _ bE).symm
  obtain ⟨d1, d2, d3', d4, d5, d6⟩ := four_ne S hd hi hφ hk (by norm_num)
  have z1 : b * a = (c * b) ^ (0 : ℤ) * b * a := by simp
  have z2 : c * a = (c * b) ^ (1 : ℤ) * b * a := by rw [zpow_one, mul_assoc c b b, S.b2, mul_one]
  have y0 : qp φ (Subgroup.closure {b, c}) 1 ≠ qp φ _ ((c * b) ^ (2 : ℤ) * b * a) := S.p0 hk (Subgroup.mul_mem _ (S.sD 2) S.bD)
  have y1 : qp φ (Subgroup.closure {b, c}) (b * a) ≠ qp φ _ ((c * b) ^ (2 : ℤ) * b * a) := fun h => by
    rw [z1] at h; have := S.p3 hk hd h; omega
  have y2 : qp φ (Subgroup.closure {b, c}) (c * a) ≠ qp φ _ ((c * b) ^ (2 : ℤ) * b * a) := fun h => by
    rw [z2] at h; have := S.p3 hk hd h; omega
  have tr : ((φ ((c * b) ^ (2 : ℤ)) * φ a : Q) : Q ⧸ (Subgroup.closure {b, c}).map φ) = qp φ _ (c * a) := by
    -- `(cb)² a = c b c b a`, and `bcb` commutes with `a` modulo `N`
    have h1 : φ ((c * b) ^ (2 : ℤ)) * φ a = φ (c * a) * (φ b * φ c * φ b) := by
      rw [zpow_two, map_mul φ c a, mul_assoc (φ c), O.ac]; simp only [map_mul, mul_assoc]
    rw [h1]; exact QuotientGroup.mk_mul_of_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ bE cE) bE)
  refine ⟨qp φ _ 1, qp φ _ (b * a), qp φ _ a, qp φ _ (c * a), qp φ _ ((c * b) ^ (2 : ℤ) * b * a), rfl, w1.symm, rfl, w3.symm, d1, ?_, ?_, ?_, d6, y2,
    ⟨φ ((c * b) ^ (2 : ℤ)), ?_, tr, by rw [← map_mul, ← map_mul]⟩, ?_⟩
  · rintro (h | h); exacts [d2 h.symm, d4 h.symm]
  · rintro (h | h); exacts [d3' h.symm, d5 h.symm]
  · rintro (h | h); exacts [y0 h.symm, y1 h.symm]
  · rw [eq_comm, qp, map_one, QuotientGroup.eq, inv_one, one_mul]; exact Subgroup.mem_map_of_mem _ (S.sD 2)
  · obtain ⟨T, t1, t2⟩ := O.forest_odd hv (z := 0) (Or.inl rfl)
    obtain ⟨U, u1, u2⟩ := O.forest_odd hv (z := -1) (Or.inr rfl)
    rintro q (rfl | rfl | rfl)
    · refine ⟨_, joins_smul (φ b * (φ b * φ c * φ b)) t1 ?_, by have := Finset.card_image_le (s := T) (f := (φ b * (φ b * φ c * φ b) * ·)); omega⟩
      rw [e0, e1, e2]; rintro p (rfl | rfl | rfl) <;> rw [mul_smul, O.c_act, O.B_act] <;> simp
    · refine ⟨_, joins_smul (φ b) t1 ?_, by have := Finset.card_image_le (s := T) (f := (φ b * ·)); omega⟩
      rw [e0, e3, e2]; rintro p (rfl | rfl | rfl) <;> rw [O.B_act] <;> simp
    · refine ⟨_, joins_smul (φ b) u1 ?_, by have := Finset.card_image_le (s := U) (f := (φ b * ·)); omega⟩
      rw [e0, e4, e2]; rintro p (rfl | rfl | rfl) <;> rw [O.B_act] <;> simp

/-- **`k ≡ -1`, `d = 6`,** an odd number of points in `G/N`, `X` of even order. -/
theorem hamilton_of_neg_half_six [Fintype G] [DecidableEq G] (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (S : Set' a b c r (Subgroup.closure {b, c}) k 6) (hd' : 2 * 6 ∣ orderOf (c * b)) {i : ℤ} (hi : k = (6 : ℕ) * i - 1)
    (ht : Even (orderOf (Xx b c 6)))
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hk : φ.ker = S.N)
    (hv : Odd (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)))
    (S' : Set' a b c r (Subgroup.closure {b, c}) k (2 * 6))
    {Q' : Type u} [Group Q'] [Finite Q'] {ψ : G →* Q'} (hψ : Function.Surjective ψ) (hker : ψ.ker = S'.N) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_of_neg_half I h3 xa xb xc S hd' hi (by norm_num) ht hφ hk S' hψ hker fun Z w hw hZ _ _ => ?_
  have hd : 6 ∣ orderOf (c * b) := (Dvd.intro_left 2 rfl).trans hd'
  have hle : ψ.ker ≤ φ.ker := by rw [hker, hk]; exact S.dbl_le S'
  let θ : Q' →* Q := ψ.liftOfSurjective hψ ⟨φ, hle⟩
  have hθ : ∀ g, θ (ψ g) = φ g := fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have sθ : Function.Surjective θ := fun q => by obtain ⟨g, rfl⟩ := hφ q; exact ⟨ψ g, hθ g⟩
  have hE : ((Subgroup.closure {b, c}).map ψ).map θ = (Subgroup.closure {b, c}).map φ := by
    rw [Subgroup.map_map]; congr 1; ext g; exact hθ g
  have tw := S.two hk
  have hN : Two (ψ a) ((Subgroup.closure {b, c}).map ψ) θ := by
    intro n hn
    obtain ⟨g, rfl⟩ := hψ n
    obtain ⟨x, hx, y, hy, h⟩ := tw g (by rw [MonoidHom.mem_ker, ← hθ]; exact hn)
    refine ⟨ψ x, ⟨?_, Subgroup.mem_map_of_mem _ hx.2⟩, ψ y, ⟨?_, Subgroup.mem_map_of_mem _ hy.2⟩, by rw [h]; simp only [map_mul]⟩
    · change θ (ψ x) = 1; rw [hθ]; exact hx.1
    · change θ (ψ y) = 1; rw [hθ]; exact hy.1
  have a2 : ψ a * ψ a = 1 := by rw [← map_mul, S.a2, map_one]
  have P := S'.pts hker hψ
  have H : Hex (ψ a) (ψ b) ((Subgroup.closure {b, c}).map ψ) := P.toHex
  have hN1 : ∀ n ∈ θ.ker, n ∈ (Subgroup.closure {b, c}).map ψ → ψ a * n * ψ a ∈ (Subgroup.closure {b, c}).map ψ → n = 1 := by
    rintro _ hn ⟨e, he, rfl⟩ ⟨f, hf, h⟩
    have h1 : e ∈ S.N := by rw [← S.kN hk, ← hθ]; exact hn
    obtain ⟨m, rfl⟩ := S.N_D h1 he
    rw [S.Xpow] at h ⊢
    have h5 : a * (c * b) ^ (((6 : ℕ) : ℤ) * m) * a = f * (f⁻¹ * (a * (c * b) ^ (((6 : ℕ) : ℤ) * m) * a)) := by group
    refine (S'.kN hker).2 (S'.lap_rot hf ?_ h5)
    rw [← S'.kN hker, map_mul, map_inv, h, map_mul, map_mul, inv_mul_cancel]
  have t0 : 0 < orderOf (Xx b c 6) := orderOf_pos _
  have hdd : deg φ (Subgroup.closure {b, c}) = 2 * deg ψ (Subgroup.closure {b, c}) := by
    rw [S.deg_eq hk hφ, S'.deg_eq hker hψ, Xtwo]
    obtain ⟨m, hm⟩ := ht
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, orderOf_pow_of_dvd (x := Xx b c 6) (n := 2) (by norm_num) ⟨m, by omega⟩]; omega
  have pos : 0 < deg ψ (Subgroup.closure {b, c}) := by rw [S'.deg_eq hker hψ]; exact orderOf_pos _
  have pt1 := card_points (D := Subgroup.closure {b, c}) hφ
  have pt2 := card_points (D := Subgroup.closure {b, c}) hψ
  have pt3 := card_points (D := (Subgroup.closure {b, c}).map ψ) sθ
  rw [hE] at pt3
  have hf : deg θ ((Subgroup.closure {b, c}).map ψ) = 2 := by
    rw [pt1, pt3, hdd] at pt2
    have v0 : 0 < Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) := Nat.card_pos
    have := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos v0 pos) ((by rw [mul_assoc, mul_comm (deg ψ _) 2, pt2]; ring :
      Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) * deg ψ (Subgroup.closure {b, c}) * 2 =
      Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) * deg ψ (Subgroup.closure {b, c}) * deg θ ((Subgroup.closure {b, c}).map ψ)))
    exact this.symm
  obtain ⟨p₀, p₁, q₀, q₁, y, e0, e1, e2, e3, n1, n2, n3, n4, n5, n6, ⟨e, f0, f1, f2⟩, F⟩ :=
    six_facts S hd hi hφ hk _ hE (by rw [hE]; exact hv)
  rw [← hw] at e1 e3
  have hw1 : φ (w * w) = 1 := by rw [hw, S.sq hi]; exact (S.kN hk).2 (S.ZN _)
  have hc := card_deg (φ := θ) (D := (Subgroup.closure {b, c}).map ψ) a2 hN1
  rw [hf] at hc
  have dw : ∀ g, down θ ((Subgroup.closure {b, c}).map ψ) (qp ψ _ g) = (φ g : Q) := fun g => by
    rw [← hθ]; rfl
  rw [← hθ a, ← hθ b] at F
  rw [← hθ a] at f1 f2
  rw [← hθ b] at f2
  obtain ⟨A1, A2⟩ := two_cover H sθ hN hc hf n1 n2 n3 n4 n5 n6 f0 f1 f2 F
  let F₀ : Finset (Q' ⧸ (Subgroup.closure {b, c}).map ψ) := {qp ψ _ 1, qp ψ _ (w * w), qp ψ _ w, qp ψ _ (w * w * w)}
  have full : F₀.card = 4 → ∀ x, down θ ((Subgroup.closure {b, c}).map ψ) x = p₀ ∨ down θ ((Subgroup.closure {b, c}).map ψ) x = p₁ → x ∈ F₀ := by
    intro h4 x hx
    have h5 : (F₀ : Set (Q' ⧸ (Subgroup.closure {b, c}).map ψ)) ⊆ Fb θ _ p₀ ∪ Fb θ _ p₁ := by
      intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
      · exact Or.inl ((dw _).trans e0)
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Or.inl ((dw _).trans (by rw [hw1, ← map_one φ]; exact e0))
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Or.inr ((dw _).trans e1)
      · rw [Finset.mem_singleton] at hz; subst hz
        exact Or.inr ((dw _).trans (by rw [map_mul φ (w * w), hw1, one_mul]; exact e1))
    have h6 : (Fb θ ((Subgroup.closure {b, c}).map ψ) p₀ ∪ Fb θ _ p₁).ncard ≤ 4 :=
      (Set.ncard_union_le _ _).trans (by rw [card_above sθ, card_above sθ, hf])
    have h7 := Set.eq_of_subset_of_ncard_le h5 (by rw [Set.ncard_coe_finset, h4]; exact h6) (Set.toFinite _)
    have : x ∈ (F₀ : Set (Q' ⧸ (Subgroup.closure {b, c}).map ψ)) := by rw [h7]; exact hx
    exact Finset.mem_coe.1 this
  have fin : ∀ T : Finset Q', JoinsAll (ψ a) (ψ b) (Z : Set (Q' ⧸ (Subgroup.closure {b, c}).map ψ)) T → Z.Nonempty →
      2 * T.card + Z.card ≤ Nat.card (Q' ⧸ (Subgroup.closure {b, c}).map ψ) → 
      ∃ T : Finset Q', JoinsAll (ψ a) (ψ b) (Z : Set (Q' ⧸ (Subgroup.closure {b, c}).map ψ)) T ∧
        2 * T.card + Z.card = Nat.card (Q' ⧸ (Subgroup.closure {b, c}).map ψ) := fun T h h1 h2 => ⟨T, h, exact_card H h1 h h2⟩
  have Zne : Z.Nonempty := Finset.card_pos.1 (by omega)
  rcases hZ with ⟨rfl, h4⟩ | ⟨h6, h4⟩
  · obtain ⟨T, t1, t2⟩ := A1 (F₀ : Set _) fun x hx => Finset.mem_coe.2 (full h4 x hx)
    exact fin T t1 Zne (by rw [h4]; exact t2)
  · have h8 : Z = insert (qp ψ _ a) (insert (qp ψ _ (w * a)) F₀) := h6
    have h9 : F₀.card = 4 := by
      refine le_antisymm Finset.card_le_four ?_
      have j1 := Finset.card_insert_le (qp ψ (Subgroup.closure {b, c}) a) (insert (qp ψ _ (w * a)) F₀)
      have j2 := Finset.card_insert_le (qp ψ (Subgroup.closure {b, c}) (w * a)) F₀
      rw [h8] at h4; omega
    obtain ⟨T, t1, t2⟩ := A2 (Z : Set _) (fun x hx => Finset.mem_coe.2 (by
        rw [h8]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (full h9 x hx))))
      ⟨qp ψ _ a, Finset.mem_coe.2 (by rw [h8]; exact Finset.mem_insert_self _ _), (dw _).trans e2⟩
      ⟨qp ψ _ (w * a), Finset.mem_coe.2 (by rw [h8]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), (dw _).trans e3⟩
    exact fin T t1 Zne (by rw [h4]; exact t2)
end
end ReflLiftAb
