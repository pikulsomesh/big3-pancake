import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Cut obstructions to Hamilton cycles are ruled out by symmetry

For a finite connected vertex-transitive graph of valency `d`:
* `mader`: every nontrivial edge cut has at least `d` edges (Mader 1971, Watkins 1970).
* `fractional_hamilton`: weight `2/d` on every edge is a fractional Hamilton cycle.
* `one_tough`: deleting `s ≥ 1` vertices leaves at most `s` parts.
* `comb_cubic`: for `d = 3`, weight `2/3` satisfies every comb inequality.
* `comb_general`: the same for every `d ≥ 4`, weight `2/d`, if nontrivial cuts are not too small.
-/

open Finset

set_option linter.unusedSectionVars false

namespace SymmetryCuts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of ordered pairs `(u, v)`, `u ∈ A`, `v ∈ B`, that are edges. -/
def e (A B : Finset V) : ℕ := ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0

/-- Number of edges leaving `S`. -/
def cut (S : Finset V) : ℕ := e G S Sᶜ

/-- Any vertex can be moved to any other by an automorphism. -/
def VertexTransitive : Prop := ∀ u v : V, ∃ g : G ≃g G, g u = v

variable {G}

lemma e_eq (A B : Finset V) :
    e G A B = ∑ u, ∑ v, if (u ∈ A ∧ v ∈ B ∧ G.Adj u v) then 1 else 0 := by
  unfold e
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ A)]
  have h0 : ∑ u ∈ univ.filter (¬ · ∈ A), ∑ v, (if (u ∈ A ∧ v ∈ B ∧ G.Adj u v) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    simp at hu
    simp [hu]
  rw [h0, add_zero]
  have : univ.filter (· ∈ A) = A := by ext; simp
  rw [this]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [hu, true_and]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ B)]
  have h1 : ∑ v ∈ univ.filter (¬ · ∈ B), (if (v ∈ B ∧ G.Adj u v) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp at hv
    simp [hv]
  rw [h1, add_zero]
  have : univ.filter (· ∈ B) = B := by ext; simp
  rw [this]
  exact Finset.sum_congr rfl fun v hv => by simp [hv]

lemma e_comm (A B : Finset V) : e G A B = e G B A := by
  unfold e
  rw [Finset.sum_comm]
  simp only [G.adj_comm]

lemma e_union_right (A B C : Finset V) (h : Disjoint B C) :
    e G A (B ∪ C) = e G A B + e G A C := by
  simp only [e, Finset.sum_union h, Finset.sum_add_distrib]

lemma e_union_left (A B C : Finset V) (h : Disjoint A B) :
    e G (A ∪ B) C = e G A C + e G B C := by
  simp only [e, Finset.sum_union h]

lemma e_mono {A A' B B' : Finset V} (h : A ⊆ A') (h' : B ⊆ B') : e G A B ≤ e G A' B' := by
  unfold e
  calc _ ≤ ∑ u ∈ A, ∑ v ∈ B', if G.Adj u v then 1 else 0 :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset h'
    _ ≤ _ := Finset.sum_le_sum_of_subset h

lemma cut_compl (S : Finset V) : cut G Sᶜ = cut G S := by
  unfold cut; rw [compl_compl, e_comm]

lemma submodular (A B : Finset V) :
    cut G (A ∩ B) + cut G (A ∪ B) ≤ cut G A + cut G B := by
  simp only [cut, e_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  by_cases h : G.Adj u v <;> by_cases h1 : u ∈ A <;> by_cases h2 : u ∈ B <;>
    by_cases h3 : v ∈ A <;> by_cases h4 : v ∈ B <;> simp [h, h1, h2, h3, h4]

lemma sum_adj {d : ℕ} (hd : G.IsRegularOfDegree d) (u : V) :
    ∑ v, (if G.Adj u v then 1 else 0) = d := by
  rw [← hd u, ← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  congr 1
  ext; simp

lemma cut_image (g : G ≃g G) (S : Finset V) : cut G (S.image g) = cut G S := by
  simp only [cut, e_eq]
  rw [← Equiv.sum_comp g.toEquiv]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp g.toEquiv]
  refine Finset.sum_congr rfl fun v _ => ?_
  have a : ∀ w, (g.toEquiv w ∈ S.image g) ↔ w ∈ S := fun w => by simp
  have b : G.Adj (g.toEquiv u) (g.toEquiv v) ↔ G.Adj u v := g.map_rel_iff
  simp only [mem_compl, a, b]

lemma cut_pos (hc : G.Connected) {S : Finset V} (h1 : S.Nonempty) (h2 : S ≠ univ) :
    0 < cut G S := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra h; push Not at h; exact h2 (by ext; simp [h])
  obtain ⟨p⟩ := hc.preconnected u v
  obtain ⟨x, -, hx1, hx2⟩ := p.exists_boundary_dart (S : Set V) (by simpa) (by simpa)
  unfold cut e
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x.fst, by simpa using hx1, ?_⟩
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x.snd, by simpa using hx2, ?_⟩
  simp [x.adj]

/-- **Mader, Watkins.** A connected vertex-transitive graph of valency `d` is `d`-edge-connected. -/
theorem mader {d : ℕ} (hc : G.Connected) (hd : G.IsRegularOfDegree d) (ht : VertexTransitive G)
    {S : Finset V} (h1 : S.Nonempty) (h2 : S ≠ univ) : d ≤ cut G S := by
  classical
  by_contra hlt
  push Not at hlt
  -- a smallest cut, and among those a smallest set
  let F : Finset (Finset V) := univ.filter fun S => S.Nonempty ∧ S ≠ univ
  have hF : F.Nonempty := ⟨S, by simp [F, h1, h2]⟩
  obtain ⟨M, hM, hMmin⟩ := F.exists_min_image (cut G) hF
  let F' := F.filter fun S => cut G S = cut G M
  have hF' : F'.Nonempty := ⟨M, by simp [F', hM]⟩
  obtain ⟨A, hA, hAmin⟩ := F'.exists_min_image (fun B => B.card) hF'
  have hAF : A.Nonempty ∧ A ≠ univ := by
    have := (mem_filter.1 hA).1; simpa [F] using this
  have hAc : cut G A = cut G M := (mem_filter.1 hA).2
  have hAd : cut G A < d := by
    rw [hAc]; exact lt_of_le_of_lt (hMmin S (by simp [F, h1, h2])) hlt
  have hmin : ∀ B : Finset V, B.Nonempty → B ≠ univ → cut G A ≤ cut G B := fun B a b => by
    rw [hAc]; exact hMmin B (by simp [F, a, b])
  have hsmall : ∀ B : Finset V, B.Nonempty → B ≠ univ → cut G B ≤ cut G A → A.card ≤ B.card :=
    fun B a b c => hAmin B (by simp [F', F, a, b, ← hAc]; exact le_antisymm c (hmin B a b))
  have hcompl : A.card ≤ Aᶜ.card := by
    apply hsmall
    · rw [nonempty_iff_ne_empty]; intro h; exact hAF.2 (by simpa using h)
    · intro h; have := hAF.1; simp at h; simp [h] at this
    · rw [cut_compl]
  have hcard : A.card + Aᶜ.card = Fintype.card V := card_add_card_compl A
  -- translates of A are equal to A or disjoint from it
  have hblock : ∀ g : G ≃g G, (A ∩ A.image g).Nonempty → A.image g = A := by
    intro g hne
    by_contra hneq
    have hci : (A.image g).card = A.card := card_image_of_injective A g.injective
    have hun : A ∪ A.image g ≠ univ := by
      intro h
      have h3 := card_union_add_card_inter A (A.image g)
      rw [h, card_univ, hci] at h3
      have := hne.card_pos
      omega
    have h3 := submodular (G := G) A (A.image g)
    rw [cut_image] at h3
    have h4 := hmin _ (hAF.1.mono subset_union_left) hun
    have hni : A ∩ A.image g ≠ univ := fun h => hAF.2 (by
      apply eq_univ_of_forall; intro x
      have : x ∈ A ∩ A.image g := by rw [h]; simp
      exact (mem_inter.1 this).1)
    have h5 := hsmall _ hne hni (by omega)
    have h6 : A ∩ A.image g = A := eq_of_subset_of_card_le inter_subset_left h5
    have h7 : A ⊆ A.image g := fun x hx => (mem_inter.1 (h6.symm ▸ hx : x ∈ A ∩ A.image g)).2
    exact hneq (eq_of_subset_of_card_le h7 hci.le).symm
  let out : V → ℕ := fun u => ∑ v ∈ Aᶜ, if G.Adj u v then 1 else 0
  have hout : ∀ u ∈ A, ∀ w ∈ A, out u = out w := by
    intro u hu w hw
    obtain ⟨g, hg⟩ := ht u w
    have hgA := hblock g ⟨w, mem_inter.2 ⟨hw, mem_image.2 ⟨u, hu, hg⟩⟩⟩
    simp only [out]
    refine Finset.sum_bij (fun v _ => g v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [mem_compl] at hv ⊢
      rw [← hgA]; simpa using hv
    · intro a _ b _ h; exact g.injective h
    · intro b hb
      refine ⟨g.symm b, ?_, by simp⟩
      simp only [mem_compl] at hb ⊢
      intro h; apply hb; rw [← hgA]; exact mem_image.2 ⟨_, h, by simp⟩
    · intro v _
      have : G.Adj (g u) (g v) ↔ G.Adj u v := g.map_rel_iff
      rw [← hg]; simp only [this]
  obtain ⟨a, ha⟩ := hAF.1
  have hcutA : cut G A = A.card * out a := by
    unfold cut e
    rw [Finset.sum_congr rfl (fun u hu => hout u hu a ha)]; simp
  have hin : d ≤ out a + (A.card - 1) := by
    rw [← sum_adj hd a, ← Finset.sum_add_sum_compl A, add_comm]
    refine Nat.add_le_add_left ?_ _
    rw [← Finset.add_sum_erase _ _ ha, ← card_erase_of_mem ha, Finset.card_eq_sum_ones]
    simp only [SimpleGraph.irrefl, ite_false, zero_add]
    exact Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
  have hpos := cut_pos hc hAF.1 hAF.2
  have hA1 : 1 ≤ A.card := hAF.1.card_pos
  have ho : 1 ≤ out a := by
    rcases Nat.eq_zero_or_pos (out a) with h | h
    · rw [hcutA, h] at hpos; simp at hpos
    · exact h
  rw [hcutA] at hAd
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hA1
  obtain ⟨t, ht'⟩ := Nat.exists_eq_add_of_le ho
  rw [hm, ht'] at hAd hin
  have : (1 + m) * (1 + t) = 1 + m + t + m * t := by ring
  have h0 : 0 ≤ m * t := Nat.zero_le _
  rw [this] at hAd
  generalize m * t = z at *
  omega

/-- Weight `2/d` on every edge is a fractional Hamilton cycle: total weight 2 at every vertex,
and at least 2 on every edge cut. -/
theorem fractional_hamilton {d : ℕ} (hd0 : 0 < d) (hc : G.Connected) (hd : G.IsRegularOfDegree d)
    (ht : VertexTransitive G) :
    (∀ u, ∑ v, (if G.Adj u v then (2 / d : ℚ) else 0) = 2) ∧
    ∀ S : Finset V, S.Nonempty → S ≠ univ → 2 ≤ (2 / d : ℚ) * cut G S := by
  have hq : (0 : ℚ) < d := by exact_mod_cast hd0
  constructor
  · intro u
    have h := sum_adj hd u
    have : ∑ v, (if G.Adj u v then (2 / d : ℚ) else 0)
        = (2 / d : ℚ) * ((∑ v, (if G.Adj u v then 1 else 0) : ℕ) : ℚ) := by
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [this, h]; field_simp
  · intro S h1 h2
    have h : (d : ℚ) ≤ cut G S := by exact_mod_cast mader hc hd ht h1 h2
    calc (2 : ℚ) = 2 / d * d := by field_simp
      _ ≤ _ := by gcongr

/-- **Toughness.** If `S` is nonempty and `C i` are disjoint nonempty sets outside `S`, with every
edge leaving `C i` ending in `S`, then there are at most `|S|` of them. In particular
`G - S` has at most `|S|` components. -/
theorem one_tough {d : ℕ} (hd0 : 0 < d) (hc : G.Connected) (hd : G.IsRegularOfDegree d)
    (ht : VertexTransitive G) {ι : Type*} [Fintype ι] (S : Finset V) (hS : S.Nonempty)
    (C : ι → Finset V) (hne : ∀ i, (C i).Nonempty) (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hCS : ∀ i, Disjoint (C i) S) (hedge : ∀ i, ∀ u ∈ C i, ∀ v, G.Adj u v → v ∈ C i ∨ v ∈ S) :
    Fintype.card ι ≤ S.card := by
  classical
  have h1 : ∀ i, d ≤ e G S (C i) := by
    intro i
    have hu : C i ≠ univ := by
      intro h
      obtain ⟨s, hs⟩ := hS
      exact (Finset.disjoint_left.1 (hCS i)) (by rw [h]; simp) hs
    refine (mader hc hd ht (hne i) hu).trans ?_
    rw [e_comm]
    unfold cut
    rw [e_eq, e_eq]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases h : u ∈ C i ∧ v ∈ (C i)ᶜ ∧ G.Adj u v
    · have : v ∈ S := (hedge i u h.1 v h.2.2).resolve_left (by simpa using h.2.1)
      rw [ite_eq_left h, ite_eq_left ⟨h.1, this, h.2.2⟩]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have h2 : ∑ i, e G S (C i) ≤ S.card * d := by
    have : ∑ i, e G S (C i) = e G S (univ.biUnion C) := by
      unfold e
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_biUnion fun i _ j _ h => hdis i j h]
    rw [this]
    refine (e_mono (Subset.refl S) (subset_univ _)).trans ?_
    unfold e
    rw [Finset.sum_congr rfl fun u _ => sum_adj hd u]; simp
  have h3 : Fintype.card ι * d ≤ ∑ i, e G S (C i) := by
    calc _ = ∑ _i : ι, d := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
  exact Nat.le_of_mul_le_mul_right (h3.trans h2) hd0

/-! ### Comb inequalities

A comb has a handle `H` and at least three disjoint teeth `T i`, each with a vertex in `H` and a
vertex outside `H`. A Hamilton cycle with incidence vector `x` satisfies
`x(δ(H)) + ∑ x(δ(T i)) ≥ 3k + 1` when the number `k` of teeth is odd
(Chvátal 1973; Grötschel and Padberg 1979). The proofs below do not need `k` odd. -/

lemma cut_split (H T : Finset V) :
    cut G (T ∩ H) + cut G (T \ H) = cut G T + 2 * e G (T ∩ H) (T \ H) := by
  have : ∀ a b : ℕ, 2 * a = a + a := fun a _ => two_mul a
  rw [this _ 0]
  nth_rewrite 2 [e_comm]
  simp only [cut, e_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v <;> by_cases h1 : u ∈ T <;> by_cases h2 : u ∈ H <;>
    by_cases h3 : v ∈ T <;> by_cases h4 : v ∈ H <;> simp [h, h1, h2, h3, h4]

lemma handle_ge {k : ℕ} (H : Finset V) (T : Fin k → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) :
    ∑ i, e G (T i ∩ H) (T i \ H) ≤ cut G H := by
  classical
  have : ∑ i, e G (T i ∩ H) (T i \ H) ≤ ∑ i, e G (T i ∩ H) Hᶜ :=
    Finset.sum_le_sum fun i _ => e_mono (Subset.refl _) (by intro x; simp)
  refine this.trans ?_
  unfold e cut
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset (by intro x; simp)
  · intro i _ j _ h
    exact (hdis i j h).mono inter_subset_left inter_subset_left

/-- The combinatorial core, with a common lower bound `m` for `δ(T) + c(T)`. -/
lemma comb_core {k m : ℕ} (H : Finset V) (T : Fin k → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (h : ∀ i, m ≤ cut G (T i) + e G (T i ∩ H) (T i \ H)) :
    k * m ≤ cut G H + ∑ i, cut G (T i) := by
  have h1 := handle_ge (G := G) H T hdis
  have h2 : ∑ _i : Fin k, m ≤ ∑ i, (cut G (T i) + e G (T i ∩ H) (T i \ H)) :=
    Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib] at h2
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

lemma tooth_ne_univ {k : ℕ} (hk : 3 ≤ k) (H : Finset V) (T : Fin k → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hin : ∀ i, (T i ∩ H).Nonempty) (i : Fin k) :
    T i ≠ univ := by
  intro h
  obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact exists_ne i
  obtain ⟨x, hx⟩ := hin j
  exact Finset.disjoint_left.1 (hdis j i hj) (mem_inter.1 hx).1 (by rw [h]; simp)

/-- Weight `2/3` on every edge of a 3-edge-connected cubic graph satisfies every comb inequality. -/
theorem comb_of_three_edge_connected
    (h3 : ∀ S : Finset V, S.Nonempty → S ≠ univ → 3 ≤ cut G S)
    {k : ℕ} (hk : 3 ≤ k) (H : Finset V) (T : Fin k → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hin : ∀ i, (T i ∩ H).Nonempty) (hout : ∀ i, (T i \ H).Nonempty) :
    (3 * k + 1 : ℚ) ≤ (2 / 3 : ℚ) * (cut G H + ∑ i, cut G (T i) : ℕ) := by
  have key : k * 5 ≤ cut G H + ∑ i, cut G (T i) := by
    refine comb_core H T hdis fun i => ?_
    have hu := tooth_ne_univ hk H T hdis hin i
    have a := h3 (T i) ((hin i).mono inter_subset_left) hu
    have b := h3 (T i ∩ H) (hin i) fun h => hu (by
      apply eq_univ_of_forall; intro x
      exact (mem_inter.1 (h ▸ mem_univ x : x ∈ T i ∩ H)).1)
    have c := h3 (T i \ H) (hout i) fun h => hu (by
      apply eq_univ_of_forall; intro x
      exact (mem_sdiff.1 (h ▸ mem_univ x : x ∈ T i \ H)).1)
    have s := cut_split (G := G) H (T i)
    omega
  have key' : (k * 5 : ℚ) ≤ (cut G H + ∑ i, cut G (T i) : ℕ) := by exact_mod_cast key
  have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
  linarith

/-- **Cubic case.** In a connected cubic vertex-transitive graph the weight `2/3` on every edge
satisfies every comb inequality. -/
theorem comb_cubic (hc : G.Connected) (hd : G.IsRegularOfDegree 3) (ht : VertexTransitive G)
    {k : ℕ} (hk : 3 ≤ k) (H : Finset V) (T : Fin k → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hin : ∀ i, (T i ∩ H).Nonempty) (hout : ∀ i, (T i \ H).Nonempty) :
    (3 * k + 1 : ℚ) ≤ (2 / 3 : ℚ) * (cut G H + ∑ i, cut G (T i) : ℕ) :=
  comb_of_three_edge_connected (fun _ a b => mader hc hd ht a b) hk H T hdis hin hout

lemma e_singleton_le (a b : V) : e G {a} {b} ≤ 1 := by
  simp only [e, Finset.sum_singleton]; split_ifs <;> simp

/-- **Valency at least 4.** The same for the weight `2/d`, if every cut with at least two vertices
on each side has at least `d + 1` and at least `(8d - 12)/5` edges. By a published theorem of
van den Heuvel and Jackson (1999), a connected vertex-transitive graph with a smaller such cut has
a Hamilton cycle (for `d = 4` see the written note), so nothing is lost by this hypothesis. -/
theorem comb_general {d : ℕ} (hd4 : 4 ≤ d) (hc : G.Connected) (hd : G.IsRegularOfDegree d)
    (ht : VertexTransitive G)
    (hcut : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      d + 1 ≤ cut G S ∧ 8 * d ≤ 5 * cut G S + 12)
    {k : ℕ} (hk : 3 ≤ k) (H : Finset V) (T : Fin k → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hin : ∀ i, (T i ∩ H).Nonempty) (hout : ∀ i, (T i \ H).Nonempty) :
    (3 * k + 1 : ℚ) ≤ (2 / d : ℚ) * (cut G H + ∑ i, cut G (T i) : ℕ) := by
  have h2 : ∀ i, 2 ≤ (T i).card := fun i => by
    have := (hin i).card_pos
    have := (hout i).card_pos
    have := card_inter_add_card_sdiff (T i) H
    omega
  have key : ∀ i, 5 * d ≤ 3 * (cut G (T i) + e G (T i ∩ H) (T i \ H)) := by
    intro i
    have hu := tooth_ne_univ hk H T hdis hin i
    have hco : ∀ A ⊆ T i, 2 ≤ Aᶜ.card := by
      intro A hA
      obtain ⟨j, hj⟩ : ∃ j : Fin k, j ≠ i := by
        have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 (by omega)
        exact exists_ne i
      refine (h2 j).trans (card_le_card ?_)
      intro x hx
      simp only [mem_compl]
      exact fun h => Finset.disjoint_left.1 (hdis j i hj) hx (hA h)
    have a := hcut (T i) (h2 i) (hco _ (Subset.refl _))
    have side : ∀ A ⊆ T i, A.Nonempty → d ≤ cut G A ∧
        (A.card = 1 ∨ d + 1 ≤ cut G A ∧ 8 * d ≤ 5 * cut G A + 12) := by
      intro A hA hne
      refine ⟨mader hc hd ht hne fun h => hu (eq_univ_of_forall fun x => hA (h ▸ mem_univ x)), ?_⟩
      have := hne.card_pos
      by_cases h1 : A.card = 1
      · exact Or.inl h1
      · exact Or.inr (hcut A (by omega) (hco A hA))
    have b := side _ inter_subset_left (hin i)
    have c := side _ sdiff_subset (hout i)
    have s := cut_split (G := G) H (T i)
    have one : (T i ∩ H).card = 1 → (T i \ H).card = 1 → e G (T i ∩ H) (T i \ H) ≤ 1 := by
      intro h h'
      obtain ⟨x, hx⟩ := card_eq_one.1 h
      obtain ⟨y, hy⟩ := card_eq_one.1 h'
      rw [hx, hy]; exact e_singleton_le x y
    omega
  have h1 := handle_ge (G := G) H T hdis
  have hs : ∑ _i : Fin k, 5 * d ≤ ∑ i, 3 * (cut G (T i) + e G (T i ∩ H) (T i \ H)) :=
    Finset.sum_le_sum fun i _ => key i
  rw [← Finset.mul_sum univ (fun i => cut G (T i) + e G (T i ∩ H) (T i \ H)),
    Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have h5 : k * (5 * d) ≤ 3 * (cut G H + ∑ i, cut G (T i)) := by omega
  have h5' : (k * (5 * d) : ℚ) ≤ 3 * (cut G H + ∑ i, cut G (T i) : ℕ) := by exact_mod_cast h5
  have hk' : (3 : ℚ) ≤ k := by exact_mod_cast hk
  have hq : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [div_mul_eq_mul_div, le_div_iff₀ hq]
  nlinarith

end SymmetryCuts

#print axioms SymmetryCuts.mader
#print axioms SymmetryCuts.fractional_hamilton
#print axioms SymmetryCuts.one_tough
#print axioms SymmetryCuts.comb_cubic
#print axioms SymmetryCuts.comb_general
