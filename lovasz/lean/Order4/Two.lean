import PathTheorem.CyclesA

/-! The case `aca ∈ ⟨b, c⟩`: the loop `(ac)⁴` meets two points. The forest comes from the path
theorem, moved by a group element, so this case needs neither the parity formula nor any
assumption on the degree. -/

namespace Order4

universe u

open HardCase PathTheorem Module Parity
open TheoremD hiding Good Good.const Good.connected
open Classical

variable {G : Type u} [Group G] {a b c : G}

/-- The odd elements of `⟨a, c⟩ ∩ ⟨b, c⟩` are `c` and `aca`. -/
lemma odd_inter (I : Invs a b c) (h4 : (a * c) ^ 4 = 1) (χ : G →* ℤˣ) (xa : χ a = -1)
    (xc : χ c = -1) (ha : a ∉ Subgroup.closure {b, c}) {x : G}
    (hx : x ∈ Subgroup.closure {a, c}) (hxD : x ∈ Subgroup.closure {b, c}) (h1 : χ x = -1) :
    x = c ∨ x = a * c * a := by
  have I' : Invs b a c := ⟨I.b2, I.a2, I.c2, I.b1, I.a1, I.c1, I.ab.symm, I.bc, I.ac⟩
  have hac : χ (a * c) = 1 := by rw [map_mul, xa, xc]; rfl
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  rcases ((dihedral I').2.2 x).1 hx with h | h
  · obtain ⟨i, rfl⟩ := h
    change χ ((a * c) ^ i) = -1 at h1
    rw [map_zpow, hac, one_zpow] at h1
    exact absurd h1 (by decide)
  · obtain ⟨i, hi⟩ := h
    change (a * c) ^ i = a * x at hi
    have h2 : x = a * (a * c) ^ i := by rw [hi, ← mul_assoc, I.a2, one_mul]
    have h3 : (a * c) ^ i = (a * c) ^ (i % 4) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod i 4, zpow_add, zpow_mul]
      rw [show (a * c) ^ (4 : ℤ) = 1 from by exact_mod_cast h4, one_zpow, one_mul]
    have h5 : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rw [h3] at h2
    rcases h5 with h | h | h | h <;> rw [h] at h2
    · rw [zpow_zero, mul_one] at h2
      exact absurd (h2 ▸ hxD) ha
    · left; rw [h2, zpow_one, ← mul_assoc, I.a2, one_mul]
    · exfalso
      have h6 : x = c * a * c := by
        rw [h2, show (a * c) ^ (2 : ℤ) = a * c * (a * c) from zpow_two _]
        simp only [← mul_assoc, I.a2, one_mul]
      apply ha
      have h7 : a = c * x * c := by
        rw [h6]; simp only [← mul_assoc, I.c2, one_mul]; rw [mul_assoc, I.c2, mul_one]
      rw [h7]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hcD hxD) hcD
    · right
      have h6 : (a * c) ^ (3 : ℤ) = c * a := by
        have : (a * c) ^ (3 : ℤ) = (a * c)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one]
          have : (a * c) ^ (3 : ℤ) * (a * c) = (a * c) ^ 4 := by
            rw [← zpow_add_one]; norm_cast
          rw [this, h4]
        rw [this, mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.c2]
      rw [h2, h6, mul_assoc]

/-- The points of `⟨a, c⟩`. -/
lemma points_two (I : Invs a b c) (hD : a * c * a ∈ Subgroup.closure {b, c})
    (p : G ⧸ Subgroup.closure {b, c}) :
    p = ((1 : G) : G ⧸ Subgroup.closure {b, c}) ∨ p = (a : G) ↔
      ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure {b, c}) = p := by
  constructor
  · rintro (rfl | rfl)
    exacts [⟨1, Subgroup.one_mem _, rfl⟩, ⟨a, Subgroup.subset_closure (by simp), rfl⟩]
  rintro ⟨e, he, rfl⟩
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  let Q : G → Prop := fun g => (g : G ⧸ Subgroup.closure {b, c}) = (1 : G) ∨
    (g : G ⧸ Subgroup.closure {b, c}) = (a : G)
  have step : ∀ y ∈ ({a, c} : Set G), y⁻¹ = y ∧ ∀ g, Q g → Q (y * g) := by
    have sm : ∀ y g h : G, (g : G ⧸ Subgroup.closure {b, c}) = (h : G) →
        ((y * g : G) : G ⧸ Subgroup.closure {b, c}) = (y * h : G) := fun y g h e =>
      congrArg (fun p : G ⧸ Subgroup.closure {b, c} => y • p) e
    rintro y (rfl | rfl)
    · refine ⟨ia, fun g hg => hg.elim (fun h => Or.inr ?_) fun h => Or.inl ?_⟩
      · rw [sm _ _ _ h, mul_one]
      · rw [sm _ _ _ h, I.a2]
    · refine ⟨ic, fun g hg => hg.elim (fun h => Or.inl ?_) fun h => Or.inr ?_⟩
      · rw [sm _ _ _ h, mul_one]
        exact (QuotientGroup.eq.2 (by simpa using hcD)).symm
      · rw [sm _ _ _ h]
        refine (QuotientGroup.eq.2 ?_).symm
        rw [ia, ← mul_assoc]; exact hD
  change Q e
  induction he using Subgroup.closure_induction_left with
  | one => exact Or.inl rfl
  | mul_left y hy x _ h => exact (step y hy).2 _ h
  | inv_mul_cancel y hy x _ h => rw [(step y hy).1]; exact (step y hy).2 _ h

/-- Replacing the `c`-edges of `⟨a, c⟩` by its `a`-edges makes one cycle of the two. -/
lemma good_two [Finite G] (I : Invs a b c) (h4 : (a * c) ^ 4 = 1) (χ : G →* ℤˣ) (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) (ha : a ∉ Subgroup.closure {b, c})
    (hD : a * c * a ∈ Subgroup.closure {b, c}) {Z : Set (G ⧸ Subgroup.closure {b, c})}
    (hZ : ∀ p, p ∈ Z ↔ p = ((1 : G) : G ⧸ Subgroup.closure {b, c}) ∨ p = (a : G)) :
    HardCase.Good a b c Z ∅ (gadget a c) := by
  obtain ⟨hv, hrb, hcout⟩ := gadget_edges I
  refine gadget_good_of I rfl (fun p => (hZ p).trans (points_two I hD p)) fun g hg => ?_
  set E := Subgroup.closure ({a, c} : Set G) with hE
  have haE : a ∈ E := Subgroup.subset_closure (by simp)
  have hcE : c ∈ E := Subgroup.subset_closure (by simp)
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hra : ∀ g ∈ E, (fac a b c (gadget a c)).Reachable g (g * a) := fun g hg =>
    (I.adj hv (s := a) (by simp) g (by
      rw [show gadget a c g = c from ite_eq_left hg]; exact I.ac)).reachable
  have hex : ∃ i : ℕ, (b * c) ^ i * b ∈ E := by
    refine ⟨orderOf (b * c) - 1, ?_⟩
    have h3 : (b * c) ^ (orderOf (b * c) - 1) * (b * c) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]
    rw [← mul_assoc] at h3
    rw [eq_inv_of_mul_eq_one_left h3]
    exact E.inv_mem hcE
  let k := Nat.find hex
  have hk : (b * c) ^ k * b ∈ E := Nat.find_spec hex
  have step : ∀ g ∈ E, ∀ i : ℕ, i ≤ k →
      (fac a b c (gadget a c)).Reachable g (g * (b * c) ^ i) := by
    intro g hg i
    induction i with
    | zero => intro _; rw [pow_zero, mul_one]
    | succ i ih =>
      intro hi
      have h1 := (ih (by omega)).trans (hrb _)
      have h2 : g * (b * c) ^ i * b ∉ E := by
        intro h
        rw [mul_assoc, Subgroup.mul_mem_cancel_left _ hg] at h
        exact Nat.find_min hex (by omega : i < k) h
      have h3 := h1.trans (hcout _ h2)
      rwa [mul_assoc, mul_assoc, ← pow_succ] at h3
  have key : ∀ g ∈ E, (fac a b c (gadget a c)).Reachable g (g * ((b * c) ^ k * b)) := by
    intro g hg
    rw [← mul_assoc]; exact (step g hg k le_rfl).trans (hrb _)
  have hodd : χ ((b * c) ^ k * b) = -1 := by
    rw [map_mul, map_pow, map_mul, xb, xc]; simp
  rcases odd_inter I h4 χ xa xc ha hk (Subgroup.mul_mem _ (Subgroup.pow_mem _
    (Subgroup.mul_mem _ hbD hcD) k) hbD) hodd with h | h
  · rw [h] at key; exact key g hg
  · rw [h] at key
    have h1 := (hra g hg).trans (key _ (E.mul_mem hg haE))
    have h2 : g * a * (a * c * a) = g * c * a := by
      simp only [← mul_assoc]; rw [mul_assoc g a a, I.a2, mul_one]
    rw [h2] at h1
    have h3 := hra _ (E.mul_mem (E.mul_mem hg hcE) haE)
    rw [mul_assoc (g * c) a a, I.a2, mul_one] at h3
    exact h1.trans h3

/-- A forest that joins everything to two neighbouring points. -/
lemma forest_two [Fintype G] {D : Subgroup G} (B : Base a b c D) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, JoinsAll a b ({((1 : G) : G ⧸ D), ((a : G) : G ⧸ D)} : Set (G ⧸ D)) S ∧
      2 * S.card + 2 = Nat.card (G ⧸ D) := by
  obtain ⟨S, hS, hle⟩ := B.exists_forest
  have hdim := finrank_common_zeros (pα ℚ a D) (pβ ℚ a b D) (S : Set G)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, hS] at hdim
  set W := (pairSpan ℚ (pα ℚ a D) (pβ ℚ a b D) (S : Set G)).dualCoannihilator
  let one : W := ⟨fun _ => 1, mem_common_zeros.2 fun g _ => by simp⟩
  have hone : one ≠ 0 := fun h => by
    have := congrFun (congrArg Subtype.val h) ((1 : G) : G ⧸ D)
    simp [one] at this
  have h1 : 0 < finrank ℚ W := by
    have := nontrivial_of_ne _ _ hone
    exact finrank_pos
  have h2 : finrank ℚ W = 2 := by obtain ⟨n, hn⟩ := hv; omega
  -- a step on which the values differ
  obtain ⟨g, f, hf⟩ : ∃ g : G, ∃ f : W, f.1 (g * a : G) - f.1 (g : G) ≠ 0 := by
    by_contra hn
    push Not at hn
    have : finrank ℚ W ≤ 1 := by
      refine finrank_le_one one fun f => ?_
      refine ⟨f.1 ((1 : G) : G ⧸ D), Subtype.ext (funext fun x => ?_)⟩
      have := B.const_of_steps (f := f.1) (fun g => ⟨hn g f, by
        have := hn (g * b) f
        rwa [B.hex.pb] at this⟩) ((1 : G) : G ⧸ D) x
      simp [one, this]
    omega
  let l : W →ₗ[ℚ] ℚ := (pα ℚ a D g).comp W.subtype
  have hl : ∀ f : W, l f = f.1 (g * a : G) - f.1 (g : G) := fun _ => rfl
  have hker : finrank ℚ (LinearMap.ker l) = 1 := by
    have h3 := l.finrank_range_add_finrank_ker
    have h4 : LinearMap.range l = ⊤ := LinearMap.range_eq_top.2
      (LinearMap.surjective fun h => hf (by rw [← hl, h]; rfl))
    rw [h4, finrank_top, finrank_self] at h3
    omega
  have hconst : ∀ h : G ⧸ D → ℚ, h ∈ W → h (g * a : G) = h (g : G) → ∀ x y, h x = h y := by
    intro h hW hh
    have k1 : (⟨h, hW⟩ : W) ∈ LinearMap.ker l := by
      rw [LinearMap.mem_ker, hl]; exact sub_eq_zero.2 hh
    have k2 : one ∈ LinearMap.ker l := by rw [LinearMap.mem_ker, hl]; simp [one]
    obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨one, k2⟩ : LinearMap.ker l)
      (fun h => hone (congrArg Subtype.val h))).1 hker ⟨_, k1⟩
    have hr' : ∀ x, h x = r := fun x => by
      have := congrFun (congrArg (fun z => z.1.1) hr) x
      simpa [one] using this.symm
    intro x y; rw [hr', hr']
  refine ⟨S.image fun e => g⁻¹ * e, fun R ⟨hZ, hR⟩ x y => ?_, ?_⟩
  · let h : G ⧸ D → ℚ := fun p => if R x (g⁻¹ • p) then 1 else 0
    have hR' : ∀ p q, R (g⁻¹ • p) (g⁻¹ • q) → h p = h q := by
      intro p q hpq
      have : R x (g⁻¹ • p) ↔ R x (g⁻¹ • q) := ⟨fun h => R.trans h hpq, fun h =>
        R.trans h (R.symm hpq)⟩
      simp only [h, this]
    have h3 := hconst h (mem_common_zeros.2 fun e he => by
      have := hR _ (Finset.mem_image_of_mem _ he)
      rw [pα_apply, pβ_apply, sub_eq_zero, sub_eq_zero]
      refine ⟨(hR' _ _ ?_).symm, (hR' _ _ ?_).symm⟩
      · have := this.1; rwa [mul_assoc] at this
      · have := this.2; rwa [mul_assoc, mul_assoc, ← mul_assoc e] at this) (hR' _ _ (by
      have := hZ _ (Set.mem_insert_of_mem _ rfl) _ (Set.mem_insert _ _)
      change R ((g⁻¹ * (g * a) : G) : G ⧸ D) ((g⁻¹ * g : G) : G ⧸ D)
      rwa [inv_mul_cancel_left, inv_mul_cancel])) (g • x) (g • y)
    simp only [h, inv_smul_smul] at h3
    rw [ite_eq_left (R.refl x)] at h3
    by_contra hn
    rw [ite_eq_right hn] at h3
    exact one_ne_zero h3
  · rw [Finset.card_image_of_injective _ (mul_right_injective _)]
    obtain ⟨n, hn⟩ := hv; omega

/-- **The loop meets two points.** -/
theorem hamilton_two [Fintype G] [DecidableEq G] (B : Base a b c (Subgroup.closure {b, c}))
    (h4 : (a * c) ^ 4 = 1) (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hD : a * c * a ∈ Subgroup.closure {b, c})
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨S, hS, hcard⟩ := forest_two B hv
  let Z : Finset (G ⧸ Subgroup.closure {b, c}) :=
    {((1 : G) : G ⧸ Subgroup.closure {b, c}), ((a : G) : G ⧸ Subgroup.closure {b, c})}
  have hZ : (Z : Set _) = {((1 : G) : G ⧸ Subgroup.closure {b, c}), ((a : G) : G ⧸ _)} := by
    simp [Z]
  refine B.hex.hamiltonian B.I rfl (Z := Z) ⟨_, Finset.mem_insert_self _ _⟩
    (good_two B.I h4 χ xa xb xc B.a_notMem hD fun p => by rw [hZ]; rfl) (S := S) (hZ ▸ hS) ?_
  rw [Finset.card_pair, hcard]
  intro h
  exact B.a_notMem (by simpa using QuotientGroup.eq.1 h)

end Order4
