import Klein.SpanningTree

/-! The theorem without any assumption on the graph of lines. -/

set_option linter.unusedSectionVars false

namespace Klein
open scoped Classical

universe u
variable {G : Type u} [Group G]

/-- Two involutions that generate the group. -/
lemma dihedral [Fintype G] {x y : G} (S : Set G) (hx : x * x = 1) (hy : y * y = 1) (x1 : x ≠ 1)
    (y1 : y ≠ 1) (hxy : x ≠ y) (hg : Subgroup.closure ({x, y} : Set G) = ⊤) (xS : x ∈ S)
    (yS : y ∈ S) : ∃ g, ∃ w : (SimpleGraph.mulCayley S).Walk g g, w.IsHamiltonianCycle := by
  let F : SimpleGraph G :=
    { Adj := fun u v => v = u * x ∨ v = u * y
      symm := ⟨by
        rintro u v (rfl | rfl)
        · left; rw [mul_assoc, hx, mul_one]
        · right; rw [mul_assoc, hy, mul_one]⟩
      loopless := ⟨by rintro u (h | h); exacts [x1 (by simpa using h.symm), y1 (by simpa using h.symm)]⟩ }
  refine Zigzag.ham_of_factor F _ ?_ ?_ ?_
  · intro u v h
    refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨h.ne, ?_⟩
    rcases h with h | h
    exacts [⟨x, xS, Or.inl h.symm⟩, ⟨y, yS, Or.inl h.symm⟩]
  · intro u
    have : F.neighborSet u = {u * x, u * y} := by ext v; simp [SimpleGraph.mem_neighborSet, F]
    rw [this, Set.ncard_pair fun h => hxy (mul_left_cancel h)]
  · intro g
    have : g ∈ Subgroup.closure ({x, y} : Set G) := hg ▸ Subgroup.mem_top g
    have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
    have yi : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
    induction this using Subgroup.closure_induction_right with
    | one => rfl
    | mul_right u s _ hs ih =>
      rcases hs with rfl | rfl
      exacts [ih.trans (SimpleGraph.Adj.reachable (Or.inl rfl)), ih.trans (SimpleGraph.Adj.reachable (Or.inr rfl))]
    | mul_inv_cancel u s _ hs ih =>
      rcases hs with rfl | rfl
      · rw [xi]; exact ih.trans (SimpleGraph.Adj.reachable (Or.inl rfl))
      · rw [yi]; exact ih.trans (SimpleGraph.Adj.reachable (Or.inr rfl))

namespace Setup
variable {a b c : G} {r : ℕ} (H : Setup a b c r)
include H

local notation "ρ" => b * c
local notation "z" => (b * c) ^ r

lemma ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.aa
lemma ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.cc

/-- `z` is central in `D`. -/
lemma z_comm {d : G} (hd : d ∈ Subgroup.closure ({b, c} : Set G)) : d * z = z * d := by
  obtain ⟨k, rfl | rfl⟩ := H.D_form hd
  · rw [← pow_add, ← pow_add, add_comm]
  · rw [mul_assoc, ← pow_add, add_comm k r, pow_add, ← mul_assoc, H.bz, mul_assoc]

lemma aza : a * z * a = b := by
  rw [← H.rel, ← mul_assoc, ← mul_assoc, H.aa, one_mul, mul_assoc, H.aa, mul_one]

/-- If `a ρᵏ a` lies in `D` then `r ∣ k`. -/
lemma dvd_of_conj {k : ℕ} (h : a * ρ ^ k * a ∈ Subgroup.closure ({b, c} : Set G)) : r ∣ k := by
  have h1 := H.z_comm h
  have h2 : ρ ^ k * b = b * ρ ^ k := by
    have e1 : a * (a * ρ ^ k * a * z) * a = ρ ^ k * (a * z * a) := by
      simp only [← mul_assoc, H.aa, one_mul]
    have e2 : a * (z * (a * ρ ^ k * a)) * a = (a * z * a) * ρ ^ k := by
      simp only [mul_assoc, H.aa, mul_one]
    rw [H.aza] at e1 e2; rw [← e1, h1, e2]
  have h3 := H.bρ k
  rw [← h2, H.rbb] at h3
  have h4 : ρ ^ (k + k) = 1 := by rw [pow_add]; nth_rw 1 [h3]; simp
  have h5 := orderOf_dvd_of_pow_eq_one h4
  rw [H.ord, ← two_mul] at h5
  exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h5

lemma adj_mk (g : G) : (lineGraph a b c).Adj (g : Line b c) ((g * a : G) : Line b c) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨H.line_ne g, Or.inl ⟨g, rfl, rfl⟩⟩

lemma mk_mul {g d : G} (hd : d ∈ Subgroup.closure ({b, c} : Set G)) :
    ((g * d : G) : Line b c) = g := by
  rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]; exact hd

lemma degree [Fintype G] (hr : 3 ≤ r) (p : Line b c) :
    3 ≤ ((lineGraph a b c).neighborSet p).ncard := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have inj : ∀ i j, i < j → j < 3 →
      ((g * ρ ^ i * a : G) : Line b c) ≠ (g * ρ ^ j * a : G) := by
    intro i j hij hj h
    have h1 := QuotientGroup.eq.1 h
    have e : (g * ρ ^ i * a)⁻¹ * (g * ρ ^ j * a) = a * ρ ^ (j - i) * a := by
      obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
      rw [Nat.add_sub_cancel_left, pow_add, mul_inv_rev, H.ai]; group
    rw [e] at h1
    have := Nat.le_of_dvd (by omega) (H.dvd_of_conj h1)
    omega
  have mem : ∀ i, ((g * ρ ^ i * a : G) : Line b c) ∈ (lineGraph a b c).neighborSet (g : Line b c) := by
    intro i
    have := H.adj_mk (g * ρ ^ i)
    rwa [H.mk_mul (H.ρ_mem i)] at this
  have h3 : ({((g * ρ ^ 0 * a : G) : Line b c), ((g * ρ ^ 1 * a : G) : Line b c),
      ((g * ρ ^ 2 * a : G) : Line b c)} : Set (Line b c)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨_, _, _, inj 0 1 (by omega) (by omega), inj 0 2 (by omega) (by omega),
      inj 1 2 (by omega) (by omega), rfl⟩
  rw [← h3]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro x (rfl | rfl | rfl)
  exacts [mem 0, mem 1, mem 2]

lemma connected (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤) : (lineGraph a b c).Connected := by
  have key : ∀ g : G, (lineGraph a b c).Reachable ((1 : G) : Line b c) (g : Line b c) := by
    intro g
    have : g ∈ Subgroup.closure ({a, b, c} : Set G) := hg ▸ Subgroup.mem_top g
    have st : ∀ u s : G, s ∈ ({a, b, c} : Set G) →
        (lineGraph a b c).Reachable (u : Line b c) ((u * s : G) : Line b c) := by
      rintro u s (rfl | rfl | rfl)
      · exact (H.adj_mk u).reachable
      · rw [H.mk_mul H.b_mem]
      · rw [H.mk_mul H.c_mem]
    induction this using Subgroup.closure_induction_right with
    | one => rfl
    | mul_right u _ s hs ih => exact ih.trans (st u s hs)
    | mul_inv_cancel u _ s hs ih =>
      refine ih.trans ?_
      have := st (u * s⁻¹) s hs
      rw [inv_mul_cancel_right] at this
      exact this.symm
  have : Nonempty (Line b c) := ⟨((1 : G) : Line b c)⟩
  refine ⟨fun p q => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  exact (key g).symm.trans (key h)

end Setup

/-- The case `|bc| = 4`: the lines form one cycle, of length divisible by 3. -/
lemma Setup.two_case {a b c : G} [Fintype G] (H : Setup a b c 2)
    (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  set D := Subgroup.closure ({b, c} : Set G) with hD
  set ζ := a * c with hζ
  have hzdef : (b * c) ^ 2 = b * c * (b * c) := pow_two _
  have ζi : ζ⁻¹ = c * a := by rw [hζ, mul_inv_rev, H.ai, H.ci]
  have cbc : c * b * c = b * (b * c) ^ 2 := by
    rw [hzdef]; simp only [← mul_assoc, H.bb, one_mul]
  -- conjugation by `ζ` permutes the four-group
  have invc : ∀ g u, InV b ((b * c) ^ 2) (g⁻¹ * u) → InV b ((b * c) ^ 2) ((g * c)⁻¹ * (u * c)) := by
    intro g u h
    have e : (g * c)⁻¹ * (u * c) = c * (g⁻¹ * u) * c := by rw [mul_inv_rev, H.ci]; group
    have czc : c * (b * c) ^ 2 * c = (b * c) ^ 2 := by rw [H.cz, H.rcc]
    rw [e]
    rcases h with h | h | h | h <;> rw [h]
    · left; rw [mul_one, H.cc]
    · right; right; right; exact cbc
    · right; right; left; exact czc
    · right; left
      calc c * (b * (b * c) ^ 2) * c = c * b * ((b * c) ^ 2 * c) := by simp only [mul_assoc]
        _ = c * b * c * (b * c) ^ 2 := by rw [← H.cz]; simp only [mul_assoc]
        _ = b := by rw [cbc, H.rzz]
  have conj : ∀ g u, InV b ((b * c) ^ 2) (g⁻¹ * u) → InV b ((b * c) ^ 2) ((g * ζ)⁻¹ * (u * ζ)) := by
    intro g u h
    rw [hζ, ← mul_assoc g, ← mul_assoc u]; exact invc _ _ ((H.inV_a g u).2 h)
  have hbn : ∀ n : ℕ, ((b * ζ ^ n : G) : Line b c) = (ζ ^ n : G) := by
    intro n
    have : InV b ((b * c) ^ 2) ((ζ ^ n)⁻¹ * (b * ζ ^ n)) := by
      induction n with
      | zero => right; left; simp
      | succ n ih => rw [pow_succ ζ n, ← mul_assoc b]; exact conj _ _ ih
    exact (H.line_eq this).symm
  set Z := (b * c) ^ 2 with hZ
  have m1 : ζ * Z = b * ζ := by
    calc ζ * Z = a * (c * Z) := by rw [hζ, mul_assoc]
      _ = a * Z * a * (a * c) := by rw [H.cz, ← hZ]; simp only [← mul_assoc, H.raa]
      _ = b * ζ := by rw [H.aza]
  have m2 : ζ * b = Z * b * ζ := by
    calc ζ * b = a * (c * b * c) * c := by rw [hζ]; simp only [← mul_assoc, H.rcc]
      _ = a * b * Z * c := by rw [cbc, ← mul_assoc]
      _ = (a * b * a) * (a * Z * a) * (a * c) := by simp only [← mul_assoc, H.raa]
      _ = Z * b * ζ := by rw [H.rel, H.aza]
  have m3 : ζ ^ 2 * Z = Z * b * ζ ^ 2 := by
    rw [pow_two, mul_assoc, m1, ← mul_assoc, m2, mul_assoc]
  have m4 : Commute (ζ ^ 3) Z := by
    show ζ ^ 3 * Z = Z * ζ ^ 3
    calc ζ ^ 3 * Z = ζ * (ζ ^ 2 * Z) := by rw [pow_succ', mul_assoc]
      _ = ζ * Z * b * ζ ^ 2 := by rw [m3]; simp only [mul_assoc]
      _ = b * (ζ * b) * ζ ^ 2 := by rw [m1]; simp only [mul_assoc]
      _ = b * Z * b * (ζ * ζ ^ 2) := by rw [m2]; simp only [mul_assoc]
      _ = Z * ζ ^ 3 := by rw [H.bz, H.rbb, ← pow_succ']
  have hex : ∃ n, 0 < n ∧ ζ ^ n ∈ D := ⟨orderOf ζ, orderOf_pos ζ, by
    rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  set N := Nat.find hex with hN
  obtain ⟨N0, ND⟩ : 0 < N ∧ ζ ^ N ∈ D := Nat.find_spec hex
  have Nmin : ∀ n, 0 < n → n < N → ζ ^ n ∉ D := fun n h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  have hmod : N % 3 ≠ 2 := by
    intro h
    obtain ⟨q, hq⟩ : ∃ q, N = 2 + 3 * q := ⟨N / 3, by omega⟩
    have h1 := H.z_comm ND
    have h2 : ζ ^ N = ζ ^ 2 * (ζ ^ 3) ^ q := by rw [hq, pow_add, pow_mul]
    have h3 : ((ζ ^ 3) ^ q) * Z = Z * (ζ ^ 3) ^ q := (m4.pow_left q).eq
    rw [← hZ, h2, mul_assoc, h3, ← mul_assoc, m3, mul_assoc] at h1
    have h4 : Z * b = Z := mul_right_cancel h1
    exact hb1 (by simpa using h4)
  have aconj : ∀ i : ℤ, a * ζ ^ i = ζ ^ (-i) * a := by
    intro i
    have h1 : a * ζ * a⁻¹ = ζ⁻¹ := by rw [ζi, H.ai, hζ, ← mul_assoc, H.aa, one_mul]
    have h2 : a * ζ ^ i * a⁻¹ = ζ ^ (-i) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rw [← h2, inv_mul_cancel_right]
  have cconj : ∀ i : ℤ, c * ζ ^ i = ζ ^ (-i) * c := by
    intro i
    have h1 : c * ζ * c⁻¹ = ζ⁻¹ := by
      rw [ζi, H.ci, hζ, ← mul_assoc, H.rcc]
    have h2 : c * ζ ^ i * c⁻¹ = ζ ^ (-i) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rw [← h2, inv_mul_cancel_right]
  have hall : ∀ g : G, ∃ i : ℤ, (g : Line b c) = (ζ ^ i : G) := by
    intro g
    have hm : g ∈ Subgroup.closure ({a, b, c} : Set G) := hg ▸ Subgroup.mem_top g
    have st : ∀ s ∈ ({a, b, c} : Set G), ∀ u : G, (∃ i : ℤ, (u : Line b c) = (ζ ^ i : G)) →
        ∃ i : ℤ, ((s * u : G) : Line b c) = (ζ ^ i : G) := by
      rintro s hs u ⟨i, hi⟩
      have e : ((s * u : G) : Line b c) = (s * ζ ^ i : G) := by
        rw [QuotientGroup.eq] at hi ⊢
        rwa [show (s * u)⁻¹ * (s * ζ ^ i) = u⁻¹ * ζ ^ i by group]
      rw [e]
      rcases hs with rfl | rfl | rfl
      · refine ⟨-i + 1, ?_⟩
        rw [aconj, zpow_add_one, hζ, ← mul_assoc, H.mk_mul H.c_mem]
      · obtain ⟨n, hn⟩ : ζ ^ i ∈ Submonoid.powers ζ :=
          (isOfFinOrder_of_finite ζ).mem_powers_iff_mem_zpowers.2 ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        simp only at hn
        rw [← hn]; exact hbn n
      · exact ⟨-i, by rw [cconj, H.mk_mul H.c_mem]⟩
    induction hm using Subgroup.closure_induction_left with
    | one => exact ⟨0, by simp⟩
    | mul_left s hs u _ ih => exact st s hs u ih
    | inv_mul_cancel s hs u _ ih =>
      have : s⁻¹ = s := by rcases hs with rfl | rfl | rfl; exacts [H.ai, inv_eq_of_mul_eq_one_left H.bb, H.ci]
      rw [this]; exact st s hs u ih
  have hsurj : ∀ p : Line b c, ∃ i < N, ((ζ ^ i : G) : Line b c) = p := by
    intro p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨i, hi⟩ := hall g
    obtain ⟨n, hn⟩ : ζ ^ i ∈ Submonoid.powers ζ :=
      (isOfFinOrder_of_finite ζ).mem_powers_iff_mem_zpowers.2 ⟨i, rfl⟩
    simp only at hn
    refine ⟨n % N, Nat.mod_lt _ N0, ?_⟩
    rw [show ((g : G) : Line b c) = _ from hi, ← hn]
    conv_rhs => rw [← Nat.mod_add_div n N, pow_add, pow_mul, H.mk_mul (Subgroup.pow_mem _ ND _)]
  have hlt : ∀ i j, i < j → j < N → ((ζ ^ i : G) : Line b c) ≠ (ζ ^ j : G) := by
    intro i j hij hj h
    have h1 := QuotientGroup.eq.1 h
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
    rw [pow_add, inv_mul_cancel_left] at h1
    exact Nmin k (by omega) (by omega) h1
  obtain ⟨g, T⟩ := H.tree_of (ntree_path N hmod) (fun i => ((ζ ^ i : G) : Line b c))
    (fun i hi j hj h => by
      rcases Nat.lt_trichotomy i j with h1 | h1 | h1
      exacts [absurd h (hlt i j h1 hj), h1, absurd h.symm (hlt j i h1 hi)]) hsurj
    (fun i _ => by
      have := H.adj_mk (ζ ^ i)
      rwa [← H.mk_mul (g := ζ ^ i * a) H.c_mem, mul_assoc (ζ ^ i), ← hζ, ← pow_succ] at this)
  exact H.ham_of_tree T ha1 hb1

/-- **Theorem.** Let a finite group be generated by involutions `a, b, c`, where `b * c` has order
`2 * r` and `a * b * a = (b * c) ^ r`. Then its Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_all [Fintype G] (a b c : G) (r : ℕ) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hg : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (hr : orderOf (b * c) = 2 * r) (hz : a * b * a = (b * c) ^ r) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have sq : ∀ x : G, orderOf x = 2 → x * x = 1 ∧ x ≠ 1 := fun x hx =>
    ⟨by rw [← pow_two, ← hx, pow_orderOf_eq_one], fun h1 => by rw [h1, orderOf_one] at hx; omega⟩
  obtain ⟨aa, a1⟩ := sq a ha
  obtain ⟨bb, b1⟩ := sq b hb
  obtain ⟨cc, c1⟩ := sq c hc
  have r0 : 0 < r := by have := orderOf_pos (b * c); omega
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · refine dihedral _ bb cc b1 c1 ?_ ?_ (by simp) (by simp)
    · rintro rfl; rw [bb, orderOf_one] at hr; omega
    · rw [eq_top_iff, ← hg, Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      exacts [haD, Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)]
  have H : Setup a b c r := ⟨aa, bb, cc, c1, r0, hr, hz, haD⟩
  rcases (show r = 1 ∨ r = 2 ∨ 3 ≤ r by omega) with rfl | rfl | h3
  · refine dihedral _ aa bb a1 b1 ?_ ?_ (by simp) (by simp)
    · rintro rfl; exact haD H.b_mem
    · rw [eq_top_iff, ← hg, Subgroup.closure_le]
      have ma : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
      have mb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
      rintro x (rfl | rfl | rfl)
      · exact ma
      · exact mb
      · rw [pow_one] at hz
        have : x = b * (a * b * a) := by rw [hz, ← mul_assoc, bb, one_mul]
        rw [this]
        exact Subgroup.mul_mem _ mb (Subgroup.mul_mem _ (Subgroup.mul_mem _ ma mb) ma)
  · exact H.two_case hg a1 b1
  · obtain ⟨T, hle, hT, hN⟩ := OddTree.odd_spanning_tree' (H.connected hg) (H.degree h3)
    obtain ⟨I, g, tr⟩ := H.tree_of_graph hle hT hN
    exact H.ham_of_tree tr a1 b1

end Klein
