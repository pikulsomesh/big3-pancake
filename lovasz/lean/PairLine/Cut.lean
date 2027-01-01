import PairLine.Graph
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! Edge cuts in a connected graph with an odd number of vertices whose symmetries carry every edge to every
other edge, and matchings that miss a vertex and two of its neighbours. -/

set_option linter.unusedSectionVars false

namespace PairLine

open Finset Classical

universe v
variable {V : Type v} [Fintype V]

/-- Tutte's theorem for the graph without the vertices of `R`. -/
theorem tutte_set (Γ : SimpleGraph V) (R : Finset V)
    (h : ¬ ∃ f : V → V, ∀ x, f (f x) = x ∧ (f x ≠ x → Γ.Adj x (f x)) ∧ (f x = x ↔ x ∈ R)) :
    ∃ (B : Finset V) (I : Finset (Finset V)), R ⊆ B ∧ B.card < I.card + R.card ∧
      (I.card + (Fintype.card V - B.card)) % 2 = 0 ∧
      (∀ Z ∈ I, Z.card % 2 = 1 ∧ Disjoint Z B ∧ ∀ x ∈ Z, ∀ w, Γ.Adj x w → w ∉ B → w ∈ Z) ∧
      ∀ Z ∈ I, ∀ Z' ∈ I, Z ≠ Z' → Disjoint Z Z' := by
  let W := {x // x ∉ R}
  let H : SimpleGraph W := Γ.comap Subtype.val
  have hH : ¬ ∃ M : H.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
    choose g hg hu using fun v => hM v
    have gg : ∀ v, g (g v) = v := fun v => (hu (g v) v (hg v).symm).symm
    apply h
    refine ⟨fun x => if hx : x ∈ R then x else (g ⟨x, hx⟩).1, fun x => ?_⟩
    by_cases hx : x ∈ R
    · simp [hx]
    · have h1 : (g ⟨x, hx⟩).1 ∉ R := (g ⟨x, hx⟩).2
      have h2 : Γ.Adj x (g ⟨x, hx⟩).1 := (M.adj_sub (hg ⟨x, hx⟩) : H.Adj _ _)
      simp only [hx, dite_false, h1, Subtype.coe_eta, gg, iff_false, true_and]
      exact ⟨fun _ => h2, h2.ne.symm⟩
  rw [SimpleGraph.tutte] at hH
  push Not at hH
  obtain ⟨u, hu⟩ := hH
  rw [SimpleGraph.IsTutteViolator] at hu
  set T := ((⊤ : H.Subgraph).deleteVerts u) with hT
  have mT : ∀ w : W, w ∈ T.verts ↔ w ∉ u := fun w => by simp [hT]
  let Z : T.coe.ConnectedComponent → Finset V := fun c =>
    Finset.univ.filter fun x => ∃ (h1 : x ∉ R) (h2 : (⟨x, h1⟩ : W) ∈ T.verts), (⟨⟨x, h1⟩, h2⟩ : T.verts) ∈ c.supp
  have mZ : ∀ c (w : T.verts), w.1.1 ∈ Z c ↔ w ∈ c.supp := fun c w => by
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨w.1.2, w.2, h⟩⟩
  have cZ : ∀ c, (Z c).card = c.supp.ncard := by
    intro c
    rw [← Set.ncard_coe_finset]
    symm
    refine Set.ncard_congr (fun w _ => w.1.1) (fun w hw => (mZ c w).2 hw)
      (fun w w' _ _ h => Subtype.ext (Subtype.ext h)) fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨⟨⟨x, h1⟩, h2⟩, h3, rfl⟩
  have dis : ∀ c c', c ≠ c' → Disjoint (Z c) (Z c') := by
    intro c c' hc
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨k1, k2, k3⟩ := (Finset.mem_filter.1 h1).2
    obtain ⟨_, _, k4⟩ := (Finset.mem_filter.1 h2).2
    exact hc (k3.symm.trans k4)
  have ne : ∀ c ∈ T.coe.oddComponents, (Z c).Nonempty := fun c hc => by
    rw [← Finset.card_pos, cZ]; exact hc.pos
  have inj : Set.InjOn Z T.coe.oddComponents := by
    intro c hc c' hc' h
    by_contra h'
    obtain ⟨x, hx⟩ := ne c hc
    exact Finset.disjoint_left.1 (dis c c' h') hx (h ▸ hx)
  let U : Finset V := u.toFinite.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  have mU : ∀ x, x ∈ U ↔ ∃ h : x ∉ R, (⟨x, h⟩ : W) ∈ u := fun x => by simp [U]
  have cU : U.card = u.ncard := by rw [Finset.card_map, ← Set.ncard_eq_toFinset_card]
  have RU : Disjoint R U := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact ((mU x).1 h2).1 h1
  have hI : (T.coe.oddComponents.toFinite.toFinset.image Z).card = T.coe.oddComponents.ncard := by
    rw [Finset.card_image_of_injOn (by simpa using inj), ← Set.ncard_eq_toFinset_card]
  refine ⟨R ∪ U, T.coe.oddComponents.toFinite.toFinset.image Z, Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint RU, hI, cU]; omega
  · rw [hI]
    have h1 := T.coe.odd_ncard_oddComponents
    have h2 : Nat.card T.verts = Fintype.card V - (R ∪ U).card := by
      have h3 : Nat.card T.verts = (Finset.univ \ (R ∪ U)).card := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun w _ => w.1) (fun w hw => ?_) (fun w w' _ _ h => Subtype.ext h) fun x hx => ?_
        · simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe,
            Finset.mem_union, mU, not_or, not_exists]
          exact ⟨w.2, fun _ => (mT w).1 hw⟩
        · simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_diff, Set.mem_univ, true_and, Finset.mem_coe,
            Finset.mem_union, mU, not_or, not_exists] at hx
          exact ⟨⟨x, hx.1⟩, (mT _).2 (hx.2 hx.1), rfl⟩
      rw [h3, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    rw [h2] at h1
    rcases Nat.even_or_odd T.coe.oddComponents.ncard with h | h
    · have h3 : Even (Fintype.card V - (R ∪ U).card) := by
        rw [← Nat.not_odd_iff_even, ← h1, Nat.not_odd_iff_even]; exact h
      exact Nat.even_iff.1 (h.add h3)
    · exact Nat.even_iff.1 (h.add_odd (h1.1 h))
  · intro Y hY
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hY
    have hc : Odd c.supp.ncard := by simpa using hc
    refine ⟨by rw [cZ]; exact Nat.odd_iff.1 hc, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨k1, k2, k3⟩ := (Finset.mem_filter.1 h1).2
      rcases Finset.mem_union.1 h2 with h | h
      · exact k1 h
      · exact (mT _).1 k2 ((mU x).1 h).2
    · intro x hx w hxw hw
      obtain ⟨k1, k2, k3⟩ := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_union, not_or, mU, not_exists] at hw
      have h4 : (⟨w, hw.1⟩ : W) ∈ T.verts := (mT _).2 (hw.2 hw.1)
      refine (mZ c ⟨⟨w, hw.1⟩, h4⟩).2 ?_
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at k3 ⊢
      rw [← k3, SimpleGraph.ConnectedComponent.eq]
      refine SimpleGraph.Adj.reachable ?_
      simp only [SimpleGraph.Subgraph.coe_adj, hT, SimpleGraph.Subgraph.deleteVerts_adj]
      exact ⟨trivial, (mT _).1 h4, trivial, (mT _).1 k2, hxw.symm⟩
  · intro Y hY Y' hY' hne
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hY'
    exact dis c c' fun h => hne (by rw [h])

lemma prop_one {p q p' q' : Prop} (i1 : ¬ (p ∧ p')) (i2 : ¬ (q ∧ q')) :
    (if (p ∧ ¬ q ∨ q ∧ ¬ p) ∧ ¬ (p' ∧ ¬ q' ∨ q' ∧ ¬ p') then 1 else 0) +
      (if ¬ (p ∧ ¬ q ∨ q ∧ ¬ p) ∧ ¬ ¬ (p' ∧ ¬ q' ∨ q' ∧ ¬ p') then 1 else 0) ≤
    (if ¬ q ∧ ¬ q' then 1 else 0) + (if ¬ p ∧ ¬ p' then 1 else 0) := by
  by_cases h1 : p <;> by_cases h2 : q <;> by_cases h3 : p' <;> by_cases h4 : q' <;> simp_all

lemma prop_two {j j' b b' : Prop} (n1 : j → ¬ b' → j') (n2 : j' → ¬ b → j) (n3 : j → ¬ b) (n4 : j' → ¬ b') :
    (if j ∧ ¬ j' then 1 else 0) + (if (¬ j ∧ ¬ b) ∧ ¬ (¬ j' ∧ ¬ b') then 1 else 0) =
      if ¬ b ∧ ¬ ¬ b' then 1 else 0 := by
  by_cases h1 : j <;> by_cases h2 : j' <;> by_cases h3 : b <;> by_cases h4 : b' <;> simp_all

variable (Γ : SimpleGraph V)

/-- The number of edges that leave `A`. -/
noncomputable def out (A : Finset V) : ℕ := ∑ x, ∑ y, if Γ.Adj x y ∧ x ∈ A ∧ y ∉ A then 1 else 0

lemma out_compl (A : Finset V) : out Γ Aᶜ = out Γ A := by
  rw [out, out, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [Γ.adj_comm]; simp only [Finset.mem_compl, not_not, eq_iff_iff]; tauto

lemma out_sub (A B : Finset V) : out Γ (A ∩ B) + out Γ (A ∪ B) ≤ out Γ A + out Γ B := by
  simp only [out, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases h : Γ.Adj x y <;> by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> by_cases h3 : y ∈ A <;>
    by_cases h4 : y ∈ B <;> simp [h, h1, h2, h3, h4]

lemma out_diff (A B : Finset V) : out Γ (A \ B) + out Γ (B \ A) ≤ out Γ A + out Γ B := by
  have h1 := out_sub Γ A Bᶜ
  rw [out_compl Γ B] at h1
  have h2 : A ∪ Bᶜ = (B \ A)ᶜ := by ext x; simp only [mem_union, mem_compl, mem_sdiff]; tauto
  have h3 : A ∩ Bᶜ = A \ B := by ext x; simp only [mem_inter, mem_compl, mem_sdiff]
  rwa [h2, h3, out_compl] at h1

lemma out_iso (φ : Γ ≃g Γ) (A : Finset V) : out Γ (A.image φ) = out Γ A := by
  rw [out, out, ← φ.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← φ.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have m : ∀ x, φ.toEquiv x ∈ A.image φ ↔ x ∈ A := fun x => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨y, h, e⟩ => φ.injective e ▸ h, fun h => ⟨x, h, rfl⟩⟩
  exact if_congr (and_congr φ.map_rel_iff (and_congr (m x) (not_congr (m y)))) rfl rfl

/-- The degree of a vertex. -/
noncomputable def dg (x : V) : ℕ := ∑ y, if Γ.Adj x y then 1 else 0

lemma dg_iso (φ : Γ ≃g Γ) (x : V) : dg Γ (φ x) = dg Γ x := by
  rw [dg, dg, ← φ.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun y _ => by
    congr 1; exact propext φ.map_rel_iff

/-- Edges inside `A` and edges that leave `A`. -/
lemma out_add {d : ℕ} (hd : ∀ x, dg Γ x = d) (A : Finset V) :
    out Γ A + ∑ x, ∑ y, (if Γ.Adj x y ∧ x ∈ A ∧ y ∈ A then 1 else 0) = d * A.card := by
  have : d * A.card = ∑ x, if x ∈ A then d else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [this, out, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  by_cases h : x ∈ A
  · rw [ite_eq_left h, ← hd x, dg]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : y ∈ A <;> by_cases h2 : Γ.Adj x y <;> simp [h, h1, h2]
  · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun y _ => by simp [h]

section
variable {Γ}
variable (hc : Γ.Connected) (arc : ∀ x y x' y', Γ.Adj x y → Γ.Adj x' y' → ∃ φ : Γ ≃g Γ, φ x = x' ∧ φ y = y')
  {d : ℕ} (hd : ∀ x, dg Γ x = d) (d3 : 3 ≤ d)
include hc arc hd d3

/-- A set with at least two vertices inside and outside has at least `2 d - 2` leaving edges. -/
theorem out_two (A : Finset V) (h2 : 2 ≤ A.card) (h3 : A.card + 2 ≤ Fintype.card V) : 2 * d - 2 ≤ out Γ A := by
  by_contra hA
  let S : Finset (Finset V) := Finset.univ.filter fun A => 2 ≤ A.card ∧ A.card + 2 ≤ Fintype.card V
  set n := Fintype.card V with hn
  obtain ⟨M, hM, hmin⟩ := S.exists_min_image (fun A => out Γ A * (n + 1) + A.card)
    ⟨A, by simp [S, h2, h3, ← hn]⟩
  have hM' := (Finset.mem_filter.1 hM).2
  have min : ∀ B : Finset V, 2 ≤ B.card → B.card + 2 ≤ n →
      out Γ M < out Γ B ∨ (out Γ M = out Γ B ∧ M.card ≤ B.card) := by
    intro B b1 b2
    have h := hmin B (by simp [S, b1, b2, ← hn])
    rcases lt_trichotomy (out Γ M) (out Γ B) with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', by rw [h'] at h; omega⟩
    · have : (out Γ B + 1) * (n + 1) ≤ out Γ M * (n + 1) := Nat.mul_le_mul_right _ h'
      rw [add_mul, one_mul] at this
      omega
  have hMo : out Γ M < 2 * d - 2 := by rcases min A h2 h3 with h | h <;> omega
  have cc : Mᶜ.card = n - M.card := Finset.card_compl M
  have half : 2 * M.card ≤ n := by
    rcases min Mᶜ (by omega) (by omega) with h | h
    · rw [out_compl] at h; omega
    · omega
  have tot := out_add Γ hd M
  set ins := ∑ x, ∑ y, (if Γ.Adj x y ∧ x ∈ M ∧ y ∈ M then 1 else 0) with hins
  have M3 : 3 ≤ M.card := by
    by_contra h
    have h4 : M.card = 2 := by omega
    have : ins ≤ 2 := by
      have h5 : ins ≤ ∑ x ∈ M, ∑ y ∈ M.erase x, 1 := by
        rw [hins, ← Finset.sum_subset (Finset.subset_univ M) (fun x _ hx => by simp [hx])]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ (M.erase x)) (fun y _ hy => ite_eq_right fun h =>
          hy (Finset.mem_erase.2 ⟨h.1.ne.symm, h.2.2⟩))]
        exact Finset.sum_le_sum fun y _ => by split_ifs <;> omega
      refine h5.trans ?_
      rw [Finset.sum_congr rfl fun x hx => by
        rw [Finset.sum_const, Finset.card_erase_of_mem hx, h4]]
      simp [h4]
    rw [h4] at tot; omega
  have edge : ∃ x ∈ M, ∃ y ∈ M, Γ.Adj x y := by
    by_contra h
    push Not at h
    have : ins = 0 := Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      ite_eq_right fun h' => h x h'.2.1 y h'.2.2 h'.1
    have : d * 3 ≤ d * M.card := Nat.mul_le_mul_left _ M3
    omega
  -- the images of `M` are equal to `M` or disjoint from it
  have block : ∀ φ : Γ ≃g Γ, (M ∩ M.image φ).Nonempty → M.image φ = M := by
    intro φ hφ
    by_contra hne
    have c1 : (M.image φ).card = M.card := Finset.card_image_of_injective _ φ.injective
    have o1 := out_iso Γ φ M
    have c2 := Finset.card_union_add_card_inter M (M.image φ)
    have c3 : (M ∩ M.image φ).card < M.card := by
      refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => hne ?_⟩
      exact (Finset.eq_of_subset_of_card_le (fun x hx => (Finset.mem_inter.1 (h hx)).2) c1.le).symm
    have c4 := Finset.card_pos.2 hφ
    by_cases h4 : 2 ≤ (M ∩ M.image φ).card
    · have s := out_sub Γ M (M.image φ)
      rcases min (M ∩ M.image φ) h4 (by omega) with h | h <;>
        rcases min (M ∪ M.image φ) (by omega) (by omega) with h' | h' <;> omega
    · have s := out_diff Γ M (M.image φ)
      have c5 := Finset.card_sdiff_add_card_inter M (M.image φ)
      have c6 := Finset.card_sdiff_add_card_inter (M.image φ) M
      rw [Finset.inter_comm] at c6
      rcases min (M \ M.image φ) (by omega) (by omega) with h | h <;>
        rcases min (M.image φ \ M) (by omega) (by omega) with h' | h' <;> omega
  obtain ⟨x, hx, y, hy, hxy⟩ := edge
  have closed : ∀ x' ∈ M, ∀ y', Γ.Adj x' y' → y' ∈ M := by
    intro x' hx' y' h
    obtain ⟨φ, h1, h2⟩ := arc x y x' y' hxy h
    have := block φ ⟨x', Finset.mem_inter.2 ⟨hx', h1 ▸ Finset.mem_image_of_mem φ hx⟩⟩
    rw [← this, ← h2]; exact Finset.mem_image_of_mem φ hy
  have all : ∀ w, w ∈ M := by
    have key : ∀ u w, Γ.Walk u w → u ∈ M → w ∈ M := by
      intro u w p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hu => ih (closed _ hu _ h)
    intro w
    obtain ⟨p⟩ := hc.preconnected x w
    exact key _ _ p hx
  have : M = Finset.univ := Finset.eq_univ_iff_forall.2 all
  rw [this, Finset.card_univ] at hM'
  omega

lemma out_one (A : Finset V) (h : A.card = 1) : out Γ A = d := by
  have tot := out_add Γ hd A
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
  rw [h, mul_one] at tot
  have : ∑ x', ∑ y, (if Γ.Adj x' y ∧ x' ∈ ({x} : Finset V) ∧ y ∈ ({x} : Finset V) then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ => ite_eq_right fun h => by
      rw [Finset.mem_singleton, Finset.mem_singleton] at h
      exact h.1.ne (h.2.1.trans h.2.2.symm)
  omega

lemma out_ge (A : Finset V) (h : A.Nonempty) (h' : A.card < Fintype.card V) : d ≤ out Γ A := by
  have := Finset.card_pos.2 h
  by_cases h1 : A.card = 1
  · exact (out_one hc arc hd d3 A h1).ge
  by_cases h2 : A.card + 1 = Fintype.card V
  · rw [← out_compl]
    exact (out_one hc arc hd d3 Aᶜ (by rw [Finset.card_compl]; omega)).ge
  · have := out_two hc arc hd d3 A (by omega) (by omega); omega

/-- No set of independent vertices contains almost half of the vertices. -/
theorem no_half (B J : Finset V) (hJ : Disjoint J B) (hU : J ∪ B = Finset.univ) (hc1 : J.card + 1 = B.card)
    (ind : ∀ x ∈ J, ∀ y ∈ J, ¬ Γ.Adj x y) : False := by
  have htr : ∀ u v : V, ∃ φ : Γ ≃g Γ, φ u = v := by
    have nb : ∀ u, ∃ w, Γ.Adj u w := fun u => by
      by_contra h
      push Not at h
      have := hd u
      rw [dg, Finset.sum_eq_zero fun y _ => ite_eq_right (h y)] at this; omega
    intro u v
    obtain ⟨w, hw⟩ := nb u; obtain ⟨w', hw'⟩ := nb v
    obtain ⟨φ, h, _⟩ := arc u w v w' hw hw'
    exact ⟨φ, h⟩
  have tJ := out_add Γ hd J
  have tB := out_add Γ hd B
  rw [Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero fun y _ => ite_eq_right fun h =>
    ind x h.2.1 y h.2.2 h.1), add_zero] at tJ
  have hB : B = Jᶜ := by
    ext x; rw [Finset.mem_compl]
    have := Finset.mem_univ x; rw [← hU, Finset.mem_union] at this
    exact ⟨fun h h' => Finset.disjoint_left.1 hJ h' h, fun h => this.resolve_left h⟩
  have oB : out Γ B = out Γ J := by rw [hB, out_compl]
  have cn : J.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hJ, hU, Finset.card_univ]
  set ins := ∑ x, ∑ y, (if Γ.Adj x y ∧ x ∈ B ∧ y ∈ B then 1 else 0) with hins
  have insd : ins = d := by
    rw [oB, tJ, ← hc1, mul_add, mul_one] at tB; omega
  have J2 : 2 ≤ J.card := by
    -- a vertex has at most `|V| - 1` neighbours
    have : J.card ≠ 0 := fun h => by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show B.card = 1 by omega)
      have h1 := hd x
      have : Fintype.card V = 1 := by omega
      have h2 := Fintype.card_le_one_iff_subsingleton.1 this.le
      rw [dg, Finset.sum_eq_zero fun y _ => ite_eq_right fun h => h.ne (Subsingleton.elim _ _)] at h1
      omega
    by_contra h
    have h3 : Fintype.card V = 3 := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero this)
    have h1 := hd x
    have : dg Γ x ≤ 2 := by
      rw [dg, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      have : (Finset.univ.filter fun y => Γ.Adj x y) ⊆ Finset.univ.erase x := fun y hy =>
        Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hy).2.ne.symm, Finset.mem_univ _⟩
      refine (Finset.card_le_card this).trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    omega
  -- an image of `J` is `J` or disjoint from it
  have dis : ∀ φ : Γ ≃g Γ, J.image φ ≠ J → Disjoint J (J.image φ) := by
    intro φ hne
    have c1 : (J.image φ).card = J.card := Finset.card_image_of_injective _ φ.injective
    have mφ : ∀ x, φ x ∈ J.image φ ↔ x ∈ J := fun x =>
      ⟨fun h => by obtain ⟨y, h, e⟩ := Finset.mem_image.1 h; exact φ.injective e ▸ h, Finset.mem_image_of_mem φ⟩
    have indφ : ∀ x ∈ J.image φ, ∀ y ∈ J.image φ, ¬ Γ.Adj x y := by
      intro x hx y hy h
      obtain ⟨x', h1, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', h2, rfl⟩ := Finset.mem_image.1 hy
      exact ind x' h1 y' h2 (φ.map_rel_iff.1 h)
    set J' := J.image φ with hJ'
    let T := (J \ J') ∪ (J' \ J)
    have dT : Disjoint (J \ J') (J' \ J) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
    have k1 := Finset.card_sdiff_add_card_inter J J'
    have k2 := Finset.card_sdiff_add_card_inter J' J
    rw [Finset.inter_comm] at k2
    have cT : T.card = (J \ J').card + (J' \ J).card := Finset.card_union_of_disjoint dT
    have k3 : (J ∩ J').card < J.card := by
      refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => hne ?_⟩
      exact (Finset.eq_of_subset_of_card_le (fun x hx => (Finset.mem_inter.1 (h hx)).2) c1.le).symm
    have k4 : (J ∪ J').card ≤ Fintype.card V := by rw [← Finset.card_univ]; exact Finset.card_le_card (subset_univ _)
    have k5 := Finset.card_union_add_card_inter J J'
    -- edges that leave `T` lie in the complement of `J` or of `J'`
    have le : 2 * out Γ T ≤ ins + ins := by
      have e1 : ins = ∑ x, ∑ y, (if Γ.Adj x y ∧ x ∉ J' ∧ y ∉ J' then 1 else 0) := by
        rw [hins, ← φ.toEquiv.sum_comp (fun x => ∑ y, (if Γ.Adj x y ∧ x ∉ J' ∧ y ∉ J' then 1 else 0))]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← φ.toEquiv.sum_comp (fun y => (if Γ.Adj (φ.toEquiv x) y ∧ φ.toEquiv x ∉ J' ∧ y ∉ J' then 1 else 0))]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [show Γ.Adj (φ.toEquiv x) (φ.toEquiv y) ↔ Γ.Adj x y from φ.map_rel_iff,
          show φ.toEquiv x ∈ J' ↔ x ∈ J from mφ x, show φ.toEquiv y ∈ J' ↔ y ∈ J from mφ y, hB]
        simp only [Finset.mem_compl]
      have e2 : ins = ∑ x, ∑ y, (if Γ.Adj x y ∧ x ∉ J ∧ y ∉ J then 1 else 0) := by
        rw [hins, hB]; simp only [Finset.mem_compl]
      have e3 : 2 * out Γ T = out Γ T + out Γ Tᶜ := by rw [out_compl]; ring
      rw [e3]
      nth_rewrite 1 [e1]
      rw [e2, out, out]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases h : Γ.Adj x y
      · have i := prop_one (fun h1 : x ∈ J ∧ y ∈ J => ind x h1.1 y h1.2 h)
          (fun h1 : x ∈ J' ∧ y ∈ J' => indφ x h1.1 y h1.2 h)
        simp only [T, h, true_and, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
        convert i
      · simp only [h, false_and, ite_false, le_refl]
    by_contra hnd
    have k6 : 1 ≤ (J ∩ J').card := Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 hnd)
    by_cases h : T.card + 2 ≤ Fintype.card V
    · have := out_two hc arc hd d3 T (by omega) h; omega
    · omega
  -- three disjoint images are too many
  obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (show 0 < J.card by omega)
  obtain ⟨b0, hb0⟩ := Finset.card_pos.1 (show 0 < B.card by omega)
  have nJ : ∀ x ∈ B, x ∉ J := fun x h h' => Finset.disjoint_left.1 hJ h' h
  obtain ⟨φ, hφ⟩ := htr j0 b0
  have c1 : (J.image φ).card = J.card := Finset.card_image_of_injective _ φ.injective
  have d1 := dis φ fun h => nJ b0 hb0 (by rw [← h, ← hφ]; exact Finset.mem_image_of_mem φ hj0)
  have c2 := Finset.card_union_of_disjoint d1
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 ∉ J ∪ J.image φ := by
    by_contra h
    push Not at h
    rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ] at c2
    omega
  rw [Finset.mem_union, not_or] at hx1
  obtain ⟨ψ, hψ⟩ := htr j0 x1
  have m1 : x1 ∈ J.image ψ := by rw [← hψ]; exact Finset.mem_image_of_mem ψ hj0
  have d2 := dis ψ fun h => hx1.1 (h ▸ m1)
  have c3 : (J.image ψ).card = J.card := Finset.card_image_of_injective _ ψ.injective
  have d3' : Disjoint (J.image φ) (J.image ψ) := by
    have e : J.image ψ = (J.image (ψ.trans φ.symm)).image φ := by
      rw [Finset.image_image]; congr 1; funext x; simp
    have h1 := dis (ψ.trans φ.symm) fun h => hx1.2 (by rw [e, h] at m1; exact m1)
    rw [e]; exact (Finset.disjoint_image φ.injective).2 h1
  have c4 : (J ∪ J.image φ ∪ J.image ψ).card = J.card + J.card + J.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d2, d3'⟩), c2, c1, c3]
  have c5 : (J ∪ J.image φ ∪ J.image ψ).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (subset_univ _)
  omega

/-- **Counting lemma.** The graph without a vertex and two of its neighbours has a perfect matching. -/
theorem exists_minus (hodd : ¬ Even (Fintype.card V)) {x y y' : V} (h1 : Γ.Adj x y) (h2 : Γ.Adj x y')
    (hy : y ≠ y') :
    ∃ f : V → V, ∀ v, f (f v) = v ∧ (f v ≠ v → Γ.Adj v (f v)) ∧ (f v = v ↔ v = x ∨ v = y ∨ v = y') := by
  by_contra hno
  have c3 : ({x, y, y'} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, h1.ne, h2.ne, hy, rfl⟩
  obtain ⟨B, I, RB, hcard, hpar, hI, hdis⟩ := tutte_set Γ {x, y, y'} (by
    rintro ⟨f, hf⟩; exact hno ⟨f, fun v => by simpa using hf v⟩)
  have B3 : 3 ≤ B.card := c3 ▸ Finset.card_le_card RB
  have cB : B.card ≤ Fintype.card V := by rw [← Finset.card_univ]; exact Finset.card_le_card (subset_univ _)
  rw [c3] at hcard
  rw [Nat.not_even_iff] at hodd
  have cI : B.card ≤ I.card + 1 := by omega
  have mB : x ∈ B ∧ y ∈ B ∧ y' ∈ B := ⟨RB (by simp), RB (by simp), RB (by simp)⟩
  have tB := out_add Γ hd B
  set ins := ∑ x, ∑ y, (if Γ.Adj x y ∧ x ∈ B ∧ y ∈ B then 1 else 0) with hins
  -- four edges inside `B`
  have ins4 : 4 ≤ ins := by
    have g : ∀ p ∈ ({(x, y), (x, y'), (y, x), (y', x)} : Finset (V × V)),
        1 ≤ if Γ.Adj p.1 p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B then 1 else 0 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [h1, h2, h1.symm, h2.symm, mB]
    have k : ({(x, y), (x, y'), (y, x), (y', x)} : Finset (V × V)).card = 4 := by
      have := h1.ne; have := h2.ne
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp <;> tauto
    have := Finset.sum_le_sum g
    rw [Finset.sum_const, k] at this
    rw [hins, ← Fintype.sum_prod_type']
    exact (by simpa using this : 4 ≤ _).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  -- all edges that leave a component go to `B`
  set J := I.biUnion id with hJ
  have mJ : ∀ w, w ∈ J ↔ ∃ Z ∈ I, w ∈ Z := fun w => by simp [hJ]
  have JB : Disjoint J B := by
    rw [Finset.disjoint_left]; intro w h h'
    obtain ⟨Z, hZ, hw⟩ := (mJ w).1 h
    exact Finset.disjoint_left.1 (hI Z hZ).2.1 hw h'
  have Zn : ∀ Z ∈ I, Z.Nonempty := fun Z hZ => Finset.card_pos.1 (by have := (hI Z hZ).1; omega)
  have outJ : ∑ Z ∈ I, out Γ Z = out Γ J := by
    simp only [out]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : Γ.Adj u w ∧ u ∈ J ∧ w ∉ J
    · rw [ite_eq_left h]
      obtain ⟨Z, hZ, hu⟩ := (mJ u).1 h.2.1
      rw [Finset.sum_eq_single Z, ite_eq_left ⟨h.1, hu, fun h' => h.2.2 ((mJ w).2 ⟨Z, hZ, h'⟩)⟩]
      · intro Z' hZ' hne
        exact ite_eq_right fun h' => Finset.disjoint_left.1 (hdis Z' hZ' Z hZ hne) h'.2.1 hu
      · exact fun h' => absurd hZ h'
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun Z hZ => ite_eq_right fun h' => h ⟨h'.1, (mJ u).2 ⟨Z, hZ, h'.2.1⟩, fun h3 => ?_⟩
      exact h'.2.2 ((hI Z hZ).2.2 u h'.2.1 w h'.1 (Finset.disjoint_left.1 JB h3))
  set R := Finset.univ \ (J ∪ B) with hR
  have mR : ∀ w, w ∈ R ↔ w ∉ J ∧ w ∉ B := fun w => by simp [hR]
  have outB : out Γ J + out Γ R = out Γ B := by
    have e : out Γ J + out Γ R = out Γ Bᶜ := by
      simp only [out, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h : Γ.Adj u w
      · have n1 : u ∈ J → w ∉ B → w ∈ J := fun h1 h2 => by
          obtain ⟨Z, hZ, hu⟩ := (mJ u).1 h1
          exact (mJ w).2 ⟨Z, hZ, (hI Z hZ).2.2 u hu w h h2⟩
        have n2 : w ∈ J → u ∉ B → u ∈ J := fun h1 h2 => by
          obtain ⟨Z, hZ, hu⟩ := (mJ w).1 h1
          exact (mJ u).2 ⟨Z, hZ, (hI Z hZ).2.2 w hu u h.symm h2⟩
        have n3 : u ∈ J → u ∉ B := fun h1 => Finset.disjoint_left.1 JB h1
        have n4 : w ∈ J → w ∉ B := fun h1 => Finset.disjoint_left.1 JB h1
        simp only [mR, h, true_and, Finset.mem_compl]
        have i := prop_two n1 n2 n3 n4
        convert i
      · simp only [h, false_and, ite_false]
    rw [e, out_compl]
  have cJ : J.card = ∑ Z ∈ I, Z.card := Finset.card_biUnion fun Z hZ Z' hZ' h => hdis Z hZ Z' hZ' h
  have cJB : J.card + B.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint JB, ← Finset.card_univ]; exact Finset.card_le_card (subset_univ _)
  have Zc : ∀ Z ∈ I, Z.card ≤ J.card := fun Z hZ => by
    rw [cJ]; exact Finset.single_le_sum (f := Finset.card) (fun _ _ => Nat.zero_le _) hZ
  have ge : ∀ Z ∈ I, d ≤ out Γ Z := fun Z hZ => out_ge hc arc hd d3 Z (Zn Z hZ) (by have := Zc Z hZ; omega)
  have total : d * I.card ≤ out Γ J := by
    rw [← outJ]
    have := Finset.sum_le_sum ge
    rwa [Finset.sum_const, smul_eq_mul, mul_comm] at this
  have dBI : d * B.card ≤ d * I.card + d := by
    have := Nat.mul_le_mul_left d cI; rwa [mul_add, mul_one] at this
  -- all components are single vertices
  have single : ∀ Z ∈ I, Z.card = 1 := by
    intro Z hZ
    by_contra h
    have h4 := (hI Z hZ).1
    have h5 := out_two hc arc hd d3 Z (by omega) (by have := Zc Z hZ; omega)
    have h6 : d * (I.card - 1) + out Γ Z ≤ out Γ J := by
      rw [← outJ, ← Finset.sum_erase_add _ _ hZ]
      have := Finset.sum_le_sum fun Z' (h : Z' ∈ I.erase Z) => ge Z' (Finset.mem_of_mem_erase h)
      rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_erase_of_mem hZ] at this
      omega
    have h7 : 1 ≤ I.card := Finset.card_pos.2 ⟨Z, hZ⟩
    have h8 : d * I.card = d * (I.card - 1) + d := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have cJI : J.card = I.card := by
    rw [cJ, Finset.sum_congr rfl single]; simp
  have RO : R = ∅ := by
    by_contra h
    have := out_ge hc arc hd d3 R (Finset.nonempty_iff_ne_empty.2 h) (by
      have : R.card ≤ (Finset.univ \ B).card := Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl
        Finset.subset_union_right)
      have h3 := Finset.card_sdiff_add_card_eq_card (subset_univ B)
      rw [Finset.card_univ] at h3
      exact lt_of_le_of_lt this (by omega))
    omega
  have hU : J ∪ B = Finset.univ := by
    apply Finset.eq_univ_iff_forall.2
    intro w; by_contra h
    have : w ∈ R := by rw [mR]; rw [Finset.mem_union, not_or] at h; exact h
    rw [RO] at this; exact absurd this (Finset.notMem_empty _)
  have IB : I.card + 1 = B.card := by
    by_contra h
    have : d * B.card + 0 ≤ d * I.card := by
      rw [add_zero]; exact Nat.mul_le_mul_left d (by omega)
    omega
  refine no_half hc arc hd d3 B J JB hU (by omega) fun u hu w hw h => ?_
  obtain ⟨Z, hZ, hu⟩ := (mJ u).1 hu
  have h4 := (hI Z hZ).2.2 u hu w h (Finset.disjoint_left.1 JB hw)
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (single Z hZ)
  rw [he, Finset.mem_singleton] at hu h4
  exact h.ne (hu.trans h4.symm)

end

end PairLine
