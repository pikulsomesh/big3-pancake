import CoreLoop.Main

/-! Switching hexagons when several cycles pass through the same points (used for
Theorem 3 of CORE_LOOPS.md). The cycles of a 2-factor `col₀` are the vertices of a graph, given by a map `v` on
the group; the points `gD` play no role. -/

namespace CoreLoop

open TheoremD hiding Good Good.const Good.connected
open HardCase Module PathTheorem

universe u

variable {G : Type u} [Group G] {a b c : G}

/-- `R` relates elements on one cycle of `col₀`, and the three pairs of each hexagon of `T`. -/
def Glue (a b c : G) (col₀ : G → G) (T : Finset G) (R : Setoid G) : Prop :=
  (∀ x y, (fac a b c col₀).Reachable x y → R x y) ∧ ∀ e ∈ T, R e (e * a) ∧ R e (e * b * a)

/-- The 2-factor after switching the hexagons of `T` in `col₀`. -/
structure Sw (a b c : G) (col₀ : G → G) (T : Finset G) (col : G → G) : Prop where
  valid : Valid a b c col
  keep : ∀ x y, (fac a b c col₀).Reachable x y → (fac a b c col).Reachable x y
  rT : ∀ e ∈ T, (fac a b c col).Reachable e (e * a) ∧ (fac a b c col).Reachable e (e * b * a)
  free : ∀ g, col g = col₀ g ∨ col₀ g = a ∧ ∀ R, Glue a b c col₀ T R → R g (g * a)

lemma Sw.const (I : Invs a b c) {L : Type*} {T : Finset G} {col₀ col : G → G}
    (h0 : Valid a b c col₀) (hG : Sw a b c col₀ T col) {f : G → L}
    (hf : Glue a b c col₀ T (Setoid.ker f)) {u w : G} (h : (fac a b c col).Adj u w) : f u = f w := by
  obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
  rcases hG.free u with h2 | ⟨h2, h3⟩
  · exact hf.1 _ _ (I.adj h0 hs u (by rwa [← h2])).reachable
  · by_cases hsa : s = a
    · rw [hsa]; exact h3 _ hf
    · exact hf.1 _ _ (I.adj h0 hs u (by rwa [h2])).reachable

variable {D : Subgroup G}

open Classical in
/-- Switching one more untouched hexagon that meets three different components. -/
lemma Sw.insert_col {L : Type*} [Finite G] (H : Hex a b D) (I : Invs a b c)
    {T : Finset G} {col₀ col : G → G} (h0 : Valid a b c col₀) (hG : Sw a b c col₀ T col) (e : G)
    (he0 : ∀ x ∈ hexagon a b e, col₀ x = a)
    (f : G → L) (hf : Glue a b c col₀ T (Setoid.ker f)) (h1 : f e ≠ f (e * a))
    (h2 : f e ≠ f (e * b * a)) (h3 : f (e * a) ≠ f (e * b * a)) :
    ∃ col', Sw a b c col₀ (insert e T) col' ∧ (∀ g ∈ hexagon a b e, col' g = b) ∧
      ∀ g, g ∉ hexagon a b e → col' g = col g := by
  set O : Set G := hexagon a b e with hOdef
  have hO : ∀ g, g ∈ O ↔ g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨ g = e * b * a ∨
      g = e * b * a * b := fun g => mem_hexagon
  have hOb : ∀ g, g ∈ O → g * b ∈ O := by
    intro g hg
    rw [hO] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  have hOa : ∀ g, g ∈ O → g * a ∈ O := fun g hg => hexagon_a H hg
  have hfb : ∀ g ∈ O, f (g * b) = f g := fun g hg =>
    (hf.1 _ _ (I.adj h0 (by simp) g (by rw [he0 g hg]; exact I.ab.symm)).reachable).symm
  have b1 := hfb e ((hO _).2 (by simp))
  have b2 := hfb (e * a) ((hO _).2 (by simp))
  have b3 := hfb (e * b * a) ((hO _).2 (by simp))
  have hfO : ∀ g ∈ O, f g ≠ f (g * a) := by
    intro g hg
    rw [hO] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [H.aa, H.aba, H.bb, b1, b2, b3]) <;>
      first | exact h1 | exact h2 | exact h3 | exact h1.symm | exact h2.symm | exact h3.symm
  have hcolO : ∀ g ∈ O, col g = a := fun g hg => by
    rcases hG.free g with h | ⟨-, h⟩
    · rw [h, he0 g hg]
    · exact absurd (h _ hf) (hfO g hg)
  let col' : G → G := fun g => if g ∈ O then b else col g
  have hin : ∀ g ∈ O, col' g = b := fun g hg => by simp [col', hg]
  have hout : ∀ g, g ∉ O → col' g = col g := fun g hg => by simp [col', hg]
  have hv : Valid a b c col' := by
    intro g
    by_cases hg : g ∈ O
    · rw [hin g hg]
      exact ⟨by simp, hin _ (hOb g hg)⟩
    · rw [hout g hg]
      refine ⟨(hG.valid g).1, ?_⟩
      by_cases hg' : g * col g ∈ O
      · exfalso
        have h3 := (hG.valid g).2
        rw [hcolO _ hg'] at h3
        apply hg
        have := hOa _ hg'
        rwa [← h3, H.aa] at this
      · rw [hout _ hg', (hG.valid g).2]
  have hlost : ∀ u v, (fac a b c col).Adj u v → ¬ (fac a b c col').Adj u v →
      u ∈ O ∧ v = u * b := by
    intro u v huv hn
    obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff huv
    have h4 : s = col' u := by
      by_contra h
      exact hn (I.adj hv hs u h)
    by_cases hu : u ∈ O
    · rw [hin u hu] at h4; exact ⟨hu, by rw [h4]⟩
    · rw [hout u hu] at h4; exact absurd h4 h3
  have hsame : ∀ u ∈ O, ∀ u' ∈ O, f u = f u' → u' = u ∨ u' = u * b := by
    intro u hu u' hu' h
    rw [hO] at hu hu'
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [b1, b2, b3] at h) <;>
      first
        | exact absurd h h1
        | exact absurd h h2
        | exact absurd h h3
        | exact absurd h.symm h1
        | exact absurd h.symm h2
        | exact absurd h.symm h3
        | simp [H.bb]
  have hkeep : ∀ u v, (fac a b c col).Reachable u v → (fac a b c col').Reachable u v := by
    intro u v huv
    refine reach_of_toggle (I.isCycles hG.valid) f (fun u v h => hG.const I h0 hf h) ?_ huv
    intro u v u' v' h3 h4 h5 h6 h7
    obtain ⟨hu, rfl⟩ := hlost u v h3 h4
    obtain ⟨hu', rfl⟩ := hlost u' v' h5 h6
    rcases hsame u hu u' hu' h7 with rfl | rfl
    · rfl
    · rw [H.bb]; exact Sym2.eq_swap
  have hnew : ∀ g ∈ O, (fac a b c col').Reachable g (g * a) := fun g hg =>
    (I.adj hv (by simp) g (by rw [hin g hg]; exact I.ab)).reachable
  have hb0 : ∀ g ∈ O, (fac a b c col₀).Reachable g (g * b) := fun g hg =>
    (I.adj h0 (by simp) g (by rw [he0 g hg]; exact I.ab.symm)).reachable
  refine ⟨col', ⟨hv, fun x y h => hkeep _ _ (hG.keep x y h), ?_, ?_⟩, hin, hout⟩
  · intro e' he'
    rcases Finset.mem_insert.1 he' with rfl | he'
    · refine ⟨hnew _ ((hO _).2 (by simp)), ?_⟩
      exact (hkeep _ _ (hG.keep _ _ (hb0 e' ((hO _).2 (by simp))))).trans
        (hnew _ ((hO _).2 (by simp)))
    · exact ⟨hkeep _ _ (hG.rT e' he').1, hkeep _ _ (hG.rT e' he').2⟩
  · intro g
    by_cases hg : g ∈ O
    · refine Or.inr ⟨he0 g hg, fun R hR => ?_⟩
      obtain ⟨e1, e2⟩ := hR.2 e (Finset.mem_insert_self _ _)
      have e3 := R.trans (R.symm e1) e2
      have k1 := hR.1 _ _ (hb0 e ((hO _).2 (by simp)))
      have k2 := hR.1 _ _ (hb0 (e * a) ((hO _).2 (by simp)))
      have k3 := hR.1 _ _ (hb0 (e * b * a) ((hO _).2 (by simp)))
      rw [hO] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [H.aa, H.aba, H.bb])
      · exact e1
      · exact R.trans (R.symm k1) e2
      · exact R.symm e1
      · exact R.trans (R.symm k2) (R.trans e3 k3)
      · exact R.trans (R.symm e2) k1
      · exact R.trans (R.symm k3) (R.trans (R.symm e3) k2)
    · rw [hout g hg]
      refine (hG.free g).imp id fun h => ⟨h.1, fun R hR => h.2 R ⟨hR.1, fun e' he' => ?_⟩⟩
      exact hR.2 e' (Finset.mem_insert_of_mem he')

variable {V : Type*} {v : G → V} {S : Finset G}

/-- The triples `v e, v (ea), v (eba)`, `e ∈ S`, join all of `V`. -/
def JoinsV (a b : G) (v : G → V) (S : Finset G) : Prop :=
  ∀ R : Setoid V, (∀ e ∈ S, R (v e) (v (e * a)) ∧ R (v e) (v (e * b * a))) → ∀ x y, R x y

/-- `f` is constant on the triples of `S`. -/
def Flat (a b : G) (v : G → V) (S : Finset G) (f : V → ℚ) : Prop :=
  ∀ e ∈ S, f (v e) = f (v (e * a)) ∧ f (v e) = f (v (e * b * a))

lemma JoinsV.const (h : JoinsV a b v S) {f : V → ℚ} (hf : Flat a b v S f) (x y) : f x = f y :=
  h (Setoid.ker f) hf x y

open Classical in
/-- The values on the triples of a tree can be prescribed. -/
lemma JoinsV.free [Fintype V] [Nonempty V] (h : JoinsV a b v S)
    (hS : 2 * S.card + 1 ≤ Fintype.card V) (x y : G → ℚ) :
    ∃ f : V → ℚ, ∀ e ∈ S, f (v (e * a)) - f (v e) = x e ∧ f (v (e * b * a)) - f (v e) = y e := by
  let L : (V → ℚ) →ₗ[ℚ] (S → ℚ) × (S → ℚ) :=
    { toFun := fun f => (fun e => f (v (e.1 * a)) - f (v e.1),
        fun e => f (v (e.1 * b * a)) - f (v e.1))
      map_add' := fun f g => by
        ext e <;> simp <;> ring
      map_smul' := fun q f => by
        ext e <;> simp <;> ring }
  have hker : finrank ℚ (LinearMap.ker L) ≤ 1 := by
    let one : V → ℚ := fun _ => 1
    have : LinearMap.ker L ≤ Submodule.span ℚ {one} := by
      intro f hf
      rw [LinearMap.mem_ker] at hf
      have h1 := congrArg Prod.fst hf
      have h2 := congrArg Prod.snd hf
      have hc := h.const (f := f) fun g hg =>
        ⟨(sub_eq_zero.1 (congrFun h1 ⟨g, hg⟩)).symm, (sub_eq_zero.1 (congrFun h2 ⟨g, hg⟩)).symm⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨f (Classical.arbitrary V), funext fun x => ?_⟩
      simp [one, hc (Classical.arbitrary V) x]
    exact (Submodule.finrank_mono this).trans
      ((finrank_span_le_card ({one} : Set (V → ℚ))).trans (by simp))
  have hW : finrank ℚ (V → ℚ) = Fintype.card V := finrank_fintype_fun_eq_card ℚ
  have hrn := L.finrank_range_add_finrank_ker
  have hcod : finrank ℚ ((S → ℚ) × (S → ℚ)) = 2 * S.card := by
    rw [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_coe]; ring
  have htop : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨f, hf⟩ := LinearMap.range_eq_top.1 htop (fun e => x e.1, fun e => y e.1)
  exact ⟨f, fun e he => ⟨congrFun (congrArg Prod.fst hf) ⟨e, he⟩,
    congrFun (congrArg Prod.snd hf) ⟨e, he⟩⟩⟩

/-- "On one cycle" as a relation on `V`. -/
lemma exists_relV {col : G → G} (hsurj : Function.Surjective v)
    (h : ∀ x y, v x = v y → (fac a b c col).Reachable x y) :
    ∃ Q : Setoid V, ∀ x y : G, Q (v x) (v y) ↔ (fac a b c col).Reachable x y := by
  refine ⟨Setoid.comap (Function.surjInv hsurj) (fac a b c col).reachableSetoid, fun x y => ?_⟩
  have h1 := h _ _ (Function.surjInv_eq hsurj (v x))
  have h2 := h _ _ (Function.surjInv_eq hsurj (v y))
  exact ⟨fun h => (h1.symm.trans h).trans h2, fun h => (h1.trans h).trans h2.symm⟩

open Classical in
/-- **Part B, tree case.** `col₀` is any 2-factor. The hexagons of `S` are untouched, and as triples
of cycles they form a tree on the set `V` of cycles. Switching them gives one cycle, that is, a
Hamilton cycle (`Invs.hamiltonian`). -/
theorem one_cycle_of_tree [Fintype G] [Fintype V] (H : Hex a b D) (I : Invs a b c)
    {col₀ : G → G} (h0 : Valid a b c col₀) (hsurj : Function.Surjective v)
    (hv : ∀ x y, v x = v y ↔ (fac a b c col₀).Reachable x y)
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col₀ x = a)
    (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have hne : Nonempty V := ⟨v 1⟩
  have key : ∀ T : Finset G, T ⊆ S → ∃ col, Sw a b c col₀ T col := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨col₀, h0, fun _ _ h => h, by simp, fun _ => Or.inl rfl⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨col, h'⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have heS := hT (Finset.mem_insert_self _ _)
      obtain ⟨f, hf⟩ := h.free hS (fun e' => if e' = e then 1 else 0)
        (fun e' => if e' = e then 2 else 0)
      have h3 := hf e heS
      simp only [ite_true] at h3
      have hfT : ∀ e' ∈ T, f (v e') = f (v (e' * a)) ∧ f (v e') = f (v (e' * b * a)) := by
        intro e' he'
        have h4 := hf e' (hT (Finset.mem_insert_of_mem he'))
        have hne : e' ≠ e := fun h => he (h ▸ he')
        simp only [hne, ite_false] at h4
        exact ⟨(sub_eq_zero.1 h4.1).symm, (sub_eq_zero.1 h4.2).symm⟩
      obtain ⟨col', h4, -⟩ := h'.insert_col H I h0 e (hfree e heS) (fun x => f (v x))
        ⟨fun x y hxy => congrArg f ((hv x y).2 hxy), hfT⟩
        (by intro h; linarith [h3.1, h3.2]) (by intro h; linarith [h3.1, h3.2])
        (by intro h; linarith [h3.1, h3.2])
      exact ⟨col', h4⟩
  obtain ⟨col, hG⟩ := key S subset_rfl
  obtain ⟨Q, hQ⟩ := exists_relV hsurj fun x y hxy => hG.keep x y ((hv x y).1 hxy)
  exact ⟨col, hG.valid, fun x => (hQ _ _).1 (h Q (fun e he =>
    ⟨(hQ _ _).2 (hG.rT e he).1, (hQ _ _).2 (hG.rT e he).2⟩) _ _)⟩

open Classical in
/-- Some triple of the tree separates two vertices `z₁ ≠ z₂`. -/
lemma JoinsV.exists_separating [Fintype V] {z₁ z₂ : V} (hz : z₁ ≠ z₂) (h : JoinsV a b v S)
    (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ e ∈ S, ∃ θ : V → ℚ, Flat a b v (S.erase e) θ ∧ (∀ p, θ p = 0 ∨ θ p = 1) ∧
      θ z₁ = 1 ∧ θ z₂ = 0 := by
  have hne : Nonempty V := ⟨z₁⟩
  obtain ⟨e, he, f, hf, hne⟩ : ∃ e ∈ S, ∃ f : V → ℚ, Flat a b v (S.erase e) f ∧ f z₁ ≠ f z₂ := by
    by_contra hcon
    push Not at hcon
    let g : V → ℚ := fun p => if p = z₁ then 1 else 0
    choose F hF3 using fun e : G => h.free hS
      (fun e' => if e' = e then g (v (e * a)) - g (v e) else 0)
      (fun e' => if e' = e then g (v (e * b * a)) - g (v e) else 0)
    have hF : ∀ e ∈ S, F e z₁ = F e z₂ := fun e he => hcon e he (F e) (by
      intro e' he'
      have h3 := hF3 e e' (Finset.mem_of_mem_erase he')
      simp only [Finset.ne_of_mem_erase he', ite_false] at h3
      exact ⟨(sub_eq_zero.1 h3.1).symm, (sub_eq_zero.1 h3.2).symm⟩)
    have key := h.const (f := fun p => g p - ∑ e ∈ S, F e p) ?_ z₁ z₂
    · simp only [Finset.sum_congr rfl hF, g, hz.symm, ite_true, ite_false] at key
      linarith
    · intro e' he'
      have h3 : ∑ e ∈ S, (F e (v (e' * a)) - F e (v e')) = g (v (e' * a)) - g (v e') := by
        rw [Finset.sum_congr rfl fun e _ => (hF3 e e' he').1]; simp [he']
      have h4 : ∑ e ∈ S, (F e (v (e' * b * a)) - F e (v e')) =
          g (v (e' * b * a)) - g (v e') := by
        rw [Finset.sum_congr rfl fun e _ => (hF3 e e' he').2]; simp [he']
      rw [Finset.sum_sub_distrib] at h3 h4
      constructor <;> linarith
  refine ⟨e, he, fun p => if f p = f z₁ then 1 else 0, ?_, fun p => ?_, ?_, ?_⟩
  · intro e' he'; have h3 := hf e' he'; simp only [← h3.1, ← h3.2, and_self]
  · beta_reduce; split_ifs <;> simp
  · simp only [ite_true]
  · simp only [hne.symm, ite_false]

open Classical in
/-- A direction of the cycles, from a rule `up` that alternates along the edges that are used. -/
lemma directed_of_up' (I : Invs a b c) {col : G → G} (hv : Valid a b c col) (up : G → Prop)
    (hb : ∀ x, col x ≠ b → (up (x * b) ↔ ¬ up x)) (hc : ∀ x, col x ≠ c → (up (x * c) ↔ ¬ up x))
    (ha : ∀ x, col x ≠ a → ((up x ↔ col x = b) ↔ ¬ (up (x * a) ↔ col (x * a) = b))) :
    Directed a b c col fun x =>
      if (if up x then b else c) = col x then a else if up x then b else c := by
  have hcol : ∀ x, col x ≠ a → col (x * a) ≠ a := by
    intro x hx h
    have h1 := (hv (x * a)).2
    rw [h, mul_assoc, I.a2, mul_one] at h1
    exact hx h1
  have h0 : ∀ x, col x ≠ a → ((if up x then b else c) = col x ↔ (up x ↔ col x = b)) := by
    intro x hx
    have h1 := (hv x).1
    have h2 := I.bc
    by_cases h : up x <;> rcases h1 with h1 | h1 | h1 <;> simp_all [eq_comm]
  refine ⟨hv, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · beta_reduce; split_ifs <;> simp
  · have h2 : a ≠ (if up x then b else c) := by split_ifs; exacts [I.ab, I.ac]
    beta_reduce
    generalize (if up x then b else c) = t at h2 ⊢
    by_cases h1 : t = col x
    · rw [ite_eq_left h1, ← h1]; exact h2
    · rw [ite_eq_right h1]; exact h1
  · beta_reduce
    by_cases h1 : (if up x then b else c) = col x
    · rw [ite_eq_left h1]
      have hx : col x ≠ a := by
        rw [← h1]; split_ifs; exacts [I.ab.symm, I.ac.symm]
      have h2 : ¬ (if up (x * a) then b else c) = col (x * a) := by
        rw [h0 _ (hcol x hx)]
        exact (ha x hx).1 ((h0 x hx).1 h1)
      rw [ite_eq_right h2]
      split_ifs; exacts [I.ab.symm, I.ac.symm]
    · rw [ite_eq_right h1]
      by_cases h : up x
      · rw [ite_eq_left h] at h1 ⊢
        have h2 : ¬ up (x * b) := by rw [hb x (Ne.symm h1)]; exact not_not.2 h
        rw [ite_eq_right h2]
        split_ifs; exacts [I.ab, I.bc.symm]
      · rw [ite_eq_right h] at h1 ⊢
        have h2 : up (x * c) := by rw [hc x (Ne.symm h1)]; exact h
        rw [ite_eq_left h2]
        split_ifs; exacts [I.ac, I.bc]

lemma iff_cancel {p q r : Prop} : ((p ↔ q) ↔ p) ↔ ((r ↔ q) ↔ r) := by
  by_cases p <;> by_cases q <;> by_cases r <;> simp_all

lemma step_iff {p q r s t : Prop} (h : (q ↔ r) ↔ (s ↔ t)) :
    ((p ↔ q) ↔ r) ↔ ¬ ((¬ p ↔ s) ↔ t) := by
  by_cases p <;> by_cases q <;> by_cases r <;> by_cases s <;> by_cases t <;> simp_all

/-- The data of the one-circuit case. One cycle of `col₀` is split into two vertices `z₁`, `z₂`; all
other cycles are one vertex each. `l` says at each element whether the letter is `b`. The removed
edges are `b`-edges where `l` holds and `c`-edges where it does not, and each vertex is used by the
hexagons of `S` with one letter only. -/
structure Split (a b c : G) (col₀ : G → G) (v : G → V) (z₁ z₂ : V) (l : G → Prop) (S : Finset G) :
    Prop where
  same : ∀ x y, v x = v y → (fac a b c col₀).Reachable x y
  reach : ∀ x y, (fac a b c col₀).Reachable x y →
    v x = v y ∨ (v x = z₁ ∨ v x = z₂) ∧ (v y = z₁ ∨ v y = z₂)
  lb : ∀ x, col₀ x ≠ b → (l (x * b) ↔ l x)
  lc : ∀ x, col₀ x ≠ c → (l (x * c) ↔ l x)
  la : ∀ x, col₀ x ≠ a → (l x ↔ col₀ x = b)
  split : ∃ x y, v x = z₁ ∧ v y = z₂ ∧ (fac a b c col₀).Reachable x y
  l₁ : ∀ x, v x = z₁ → l x
  l₂ : ∀ x, v x = z₂ → ¬ l x
  agree : ∀ e ∈ S, ∀ e' ∈ S, ∀ x ∈ hexagon a b e, ∀ y ∈ hexagon a b e', v x = v y → (l x ↔ l y)
  free : ∀ e ∈ S, ∀ x ∈ hexagon a b e, col₀ x = a

namespace Split
variable {col₀ : G → G} {z₁ z₂ : V} {l : G → Prop} (P : Split a b c col₀ v z₁ z₂ l S)
  (I : Invs a b c) (h0 : Valid a b c col₀)
include P

lemma const {L : Type*} {f : V → L} (hf : f z₁ = f z₂) {x y : G}
    (h : (fac a b c col₀).Reachable x y) : f (v x) = f (v y) := by
  rcases P.reach x y h with h | ⟨h1 | h1, h2 | h2⟩
  · rw [h]
  all_goals simp only [h1, h2, hf]

include I h0

lemma vb {e x : G} (he : e ∈ S) (hx : x ∈ hexagon a b e) : v (x * b) = v x := by
  have h1 : col₀ x = a := P.free e he x hx
  have h2 : (fac a b c col₀).Reachable x (x * b) :=
    (I.adj h0 (by simp) x (by rw [h1]; exact I.ab.symm)).reachable
  have h3 := P.lb x (by rw [h1]; exact I.ab)
  rcases P.reach _ _ h2 with h | ⟨h4 | h4, h5 | h5⟩
  · exact h.symm
  · rw [h4, h5]
  · exact absurd (h3.2 (P.l₁ _ h4)) (P.l₂ _ h5)
  · exact absurd (h3.1 (P.l₁ _ h5)) (P.l₂ _ h4)
  · rw [h4, h5]

lemma hex_const {L : Type*} {f : V → L} {e x : G} (he : e ∈ S)
    (hx : x ∈ hexagon a b e) (h1 : f (v e) = f (v (e * a))) (h2 : f (v e) = f (v (e * b * a))) :
    f (v x) = f (v e) := by
  have b1 := P.vb I h0 he (mem_hexagon_self e)
  have b2 := P.vb I h0 he (x := e * a) (mem_hexagon.2 (by simp))
  have b3 := P.vb I h0 he (x := e * b * a) (mem_hexagon.2 (by simp))
  rw [mem_hexagon] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [b1, b2, b3, h1.symm, h2.symm]

/-- The letters can be exchanged on some cycles, so that they agree with `θ` on the hexagons. -/
lemma exists_sign {θ : V → ℚ} (h1 : θ z₁ = 1) (h2 : θ z₂ = 0) : ∃ ψ : G → Prop,
    (∀ x, col₀ x ≠ b → (ψ (x * b) ↔ ψ x)) ∧ (∀ x, col₀ x ≠ c → (ψ (x * c) ↔ ψ x)) ∧
    (∀ x, col₀ x ≠ a → ((ψ x ↔ col₀ x = b) ↔ (ψ (x * a) ↔ col₀ (x * a) = b))) ∧
    ∀ e ∈ S, ∀ x ∈ hexagon a b e, (ψ x ↔ θ (v x) = 1) := by
  let ε : V → Prop := fun w => ∀ e ∈ S, ∀ x ∈ hexagon a b e, v x = w → (l x ↔ θ w = 1)
  have e1 : ε z₁ = True := eq_true fun e he x hx hw => by simp [P.l₁ x hw, h1]
  have e2 : ε z₂ = True := eq_true fun e he x hx hw => by simp [P.l₂ x hw, h2]
  have hε : ∀ x y, (fac a b c col₀).Reachable x y → ε (v x) = ε (v y) := fun x y h =>
    P.const (e1.trans e2.symm) h
  have hs : ∀ s, (s = a ∨ s = b ∨ s = c) → ∀ x, col₀ x ≠ s → ε (v (x * s)) = ε (v x) :=
    fun s hs x hx => (hε _ _ (I.adj h0 hs x (Ne.symm hx)).reachable).symm
  refine ⟨fun x => l x ↔ ε (v x), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun e he x hx => ?_⟩
  · beta_reduce; rw [hs b (by simp) x hx, P.lb x hx]
  · beta_reduce; rw [hs c (by simp) x hx, P.lc x hx]
  · have h3 : col₀ (x * a) ≠ a := by
      intro h
      have h1 := (h0 (x * a)).2
      rw [h, mul_assoc, I.a2, mul_one] at h1
      exact hx h1
    beta_reduce
    rw [hs a (by simp) x hx, P.la x hx, P.la _ h3]
    exact iff_cancel
  · by_cases h3 : ε (v x)
    · have := h3 e he x hx rfl
      beta_reduce; simp only [h3, iff_true]; exact this
    · have h4 := h3
      simp only [ε] at h4
      push Not at h4
      obtain ⟨e', he', y, hy, hyx, h5⟩ := h4
      have h6 := P.agree e he e' he' x hx y hy hyx.symm
      beta_reduce; simp only [h3, iff_false]
      rcases h5 with h5 | h5 <;> tauto

open Classical in
/-- Switching the hexagons of `S` other than `e`. -/
lemma switch [Finite G] [Fintype V] (H : Hex a b D) (h : JoinsV a b v S)
    (hS : 2 * S.card + 1 ≤ Fintype.card V) {e : G} {θ : V → ℚ}
    (hθ : Flat a b v (S.erase e) θ) (h1 : θ z₁ = 1) (h2 : θ z₂ = 0) :
    ∃ col', Sw a b c col₀ (S.erase e) col' ∧
      (∀ e' ∈ S.erase e, ∀ x ∈ hexagon a b e', col' x = b) ∧
      ∀ x, (∀ e' ∈ S.erase e, x ∉ hexagon a b e') → col' x = col₀ x := by
  have hne : Nonempty V := ⟨z₁⟩
  have key : ∀ T : Finset G, T ⊆ S.erase e → ∃ col', Sw a b c col₀ T col' ∧
      (∀ e' ∈ T, ∀ x ∈ hexagon a b e', col' x = b) ∧
      ∀ x, (∀ e' ∈ T, x ∉ hexagon a b e') → col' x = col₀ x := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨col₀, ⟨h0, fun _ _ h => h, by simp, fun _ => Or.inl rfl⟩, by simp,
        fun _ _ => rfl⟩
    | insert e₁ T he ih =>
      intro hT
      obtain ⟨col', h', hb', ho'⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have he₁ := hT (Finset.mem_insert_self _ _)
      obtain ⟨f, hf3⟩ := h.free hS (fun e' => if e' = e₁ then 1 else 0)
        (fun e' => if e' = e₁ then 2 else 0)
      have h3 := hf3 e₁ (Finset.mem_of_mem_erase he₁)
      have h4 := hθ e₁ he₁
      simp only [ite_true] at h3
      let F : V → ℚ := fun p => f p + (f z₂ - f z₁) * θ p
      have hFz : F z₁ = F z₂ := by simp only [F, h1, h2]; ring
      have hFT : ∀ e' ∈ T, F (v e') = F (v (e' * a)) ∧ F (v e') = F (v (e' * b * a)) := by
        intro e' he'
        have h5 := hT (Finset.mem_insert_of_mem he')
        have h6 := hf3 e' (Finset.mem_of_mem_erase h5)
        have h7 := hθ e' h5
        have hne : e' ≠ e₁ := fun h => he (h ▸ he')
        simp only [hne, ite_false] at h6
        simp only [F, ← h7.1, ← h7.2]
        constructor <;> linarith [h6.1, h6.2]
      have hne : F (v e₁) ≠ F (v (e₁ * a)) ∧ F (v e₁) ≠ F (v (e₁ * b * a)) ∧
          F (v (e₁ * a)) ≠ F (v (e₁ * b * a)) := by
        simp only [F, ← h4.1, ← h4.2]
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith [h3.1, h3.2]
      obtain ⟨col'', h'', hb'', ho''⟩ := h'.insert_col H I h0 e₁
        (P.free e₁ (Finset.mem_of_mem_erase he₁)) (fun x => F (v x))
        ⟨fun x y hxy => P.const hFz hxy, hFT⟩ hne.1 hne.2.1 hne.2.2
      refine ⟨col'', h'', fun e' he' x hx => ?_, fun x hx => ?_⟩
      · by_cases hx' : x ∈ hexagon a b e₁
        · exact hb'' x hx'
        · rcases Finset.mem_insert.1 he' with rfl | he'
          · exact absurd hx hx'
          · rw [ho'' x hx']; exact hb' e' he' x hx
      · rw [ho'' x (hx e₁ (Finset.mem_insert_self _ _))]
        exact ho' x fun e' he' => hx e' (Finset.mem_insert_of_mem he')
  exact key _ subset_rfl

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Part B, one circuit.** `S` is a tree on the vertices of `Split`, so as triples of cycles it has
one circuit, through the cycle that was split. Switching gives one cycle. -/
theorem one_cycle [Fintype G] [Fintype V] (H : Hex a b D) (hsurj : Function.Surjective v)
    (hz : z₁ ≠ z₂) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (h : JoinsV a b v S) (hS : 2 * S.card + 1 ≤ Fintype.card V) :
    ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
  obtain ⟨e, he, θ, hθ, h01, h1, h2⟩ := h.exists_separating hz hS
  obtain ⟨col₁, hG₁, hin, hout⟩ := P.switch I h0 H h hS hθ h1 h2
  obtain ⟨Q, hQ⟩ := exists_relV hsurj fun x y hxy => hG₁.keep x y (P.same x y hxy)
  have vb : ∀ x ∈ hexagon a b e, v (x * b) = v x := fun x hx => P.vb I h0 he hx
  have hQT : ∀ e' ∈ S.erase e, Q (v e') (v (e' * a)) ∧ Q (v e') (v (e' * b * a)) :=
    fun e' he' => ⟨(hQ _ _).2 (hG₁.rT e' he').1, (hQ _ _).2 (hG₁.rT e' he').2⟩
  have hexb : ∀ x ∈ hexagon a b e, x * b ∈ hexagon a b e := fun x hx => by
    rw [mem_hexagon] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  -- a function that is constant on the triple of `e` too is constant
  have hconst : ∀ F : V → ℚ, Flat a b v (S.erase e) F → ∀ g ∈ hexagon a b e,
      F (v g) = F (v (g * a)) → F (v g) = F (v (g * b * a)) → ∀ x y, F x = F y := by
    intro F hF g hg h3 h4
    refine h.const fun e' he' => ?_
    by_cases hee : e' = e
    · subst hee
      have c1 := vb g hg
      have c2 := vb _ (hexagon_a H hg)
      have c3 := vb _ (hexagon_a H (hexb _ hg))
      have hall : ∀ y ∈ hexagon a b g, F (v y) = F (v g) := by
        intro y hy
        rw [mem_hexagon] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [c1, c2, c3, h3.symm, h4.symm]
      have h5 := hexagon_symm' H hg
      have h8 : e' * b * a ∈ hexagon a b g := hexagon_a H (hexagon_eq H h5
        (mem_hexagon.2 (by simp)))
      exact ⟨(hall _ h5).trans (hall _ (hexagon_a H h5)).symm, (hall _ h5).trans (hall _ h8).symm⟩
    · exact hF e' (Finset.mem_erase.2 ⟨hee, he'⟩)
  have hflat : ∀ F : V → ℚ, (∀ x y, Q x y → F x = F y) → Flat a b v (S.erase e) F :=
    fun F hF => fun e' he' => ⟨hF _ _ (hQT e' he').1, hF _ _ (hQT e' he').2⟩
  have hQz : Q z₁ z₂ := by
    obtain ⟨x, y, rfl, rfl, hxy⟩ := P.split
    exact (hQ _ _).2 (hG₁.keep _ _ hxy)
  -- `θ` cannot be corrected by such a function
  have hθne : ∀ F : V → ℚ, (∀ x y, Q x y → F x = F y) → ∀ g ∈ hexagon a b e,
      ¬ (θ (v g) = F (v g) ∧ θ (v (g * a)) = F (v (g * a)) ∧
        θ (v (g * b * a)) = F (v (g * b * a))) := by
    rintro F hF g hg ⟨h3, h4, h5⟩
    have h6 := hflat F hF
    have h7 := hconst (fun p => θ p - F p) (fun e' he' =>
        ⟨congrArg₂ (· - ·) (hθ e' he').1 (h6 e' he').1,
          congrArg₂ (· - ·) (hθ e' he').2 (h6 e' he').2⟩) g hg (by simp [h3, h4]) (by simp [h3, h5]) z₁ z₂
    have h8 := hF _ _ hQz
    simp only [h1, h2, h8] at h7
    linarith
  let cl : V → V → ℚ := fun p x => if Q p x then 1 else 0
  have hcl : ∀ p x y, Q x y → cl p x = cl p y := by
    intro p x y hxy
    have : Q p x ↔ Q p y := ⟨fun h => Q.trans h hxy, fun h => Q.trans h (Q.symm hxy)⟩
    simp only [cl, this]
  have hself : ∀ p, cl p p = 1 := fun p => by simp only [cl, Q.refl p, ite_true]
  by_cases hall : Q (v e) (v (e * a)) ∧ Q (v e) (v (e * b * a))
  · refine ⟨col₁, hG₁.valid, fun x => (hQ _ _).1 (h Q (fun e' he' => ?_) _ _)⟩
    by_cases hee : e' = e
    · rw [hee]; exact hall
    · exact hQT e' (Finset.mem_erase.2 ⟨hee, he'⟩)
  have m0 := mem_hexagon_self (a := a) (b := b) e
  have ma := hexagon_a H m0
  have mb := hexb _ m0
  -- two of the three vertices are on one cycle
  obtain ⟨g, hge, hg1, hg2⟩ : ∃ g ∈ hexagon a b e, Q (v g) (v (g * a)) ∧
      ¬ Q (v g) (v (g * b * a)) := by
    by_cases h3 : Q (v e) (v (e * a))
    · exact ⟨e, m0, h3, fun h4 => hall ⟨h3, h4⟩⟩
    by_cases h4 : Q (v e) (v (e * b * a))
    · refine ⟨e * b, mb, by rwa [vb _ m0], fun h5 => h3 ?_⟩
      rwa [vb _ m0, H.bb] at h5
    by_cases h5 : Q (v (e * a)) (v (e * b * a))
    · refine ⟨e * a * b, hexb _ ma, ?_, fun h6 => h3 ?_⟩
      · rwa [vb _ ma, H.aba, vb _ (hexagon_a H mb)]
      · rw [vb _ ma, H.bb, H.aa] at h6
        exact Q.symm h6
    exfalso
    refine hθne (fun p => θ (v e) * cl (v e) p + θ (v (e * a)) * cl (v (e * a)) p +
      θ (v (e * b * a)) * cl (v (e * b * a)) p) (fun x y hxy => by
        simp only [hcl _ x y hxy]) e m0 ⟨?_, ?_, ?_⟩
    all_goals
      have h3' : ¬ Q (v (e * a)) (v e) := fun h => h3 (Q.symm h)
      have h4' : ¬ Q (v (e * b * a)) (v e) := fun h => h4 (Q.symm h)
      have h5' : ¬ Q (v (e * b * a)) (v (e * a)) := fun h => h5 (Q.symm h)
      simp only [hself]
      simp only [cl, h3, h4, h5, h3', h4', h5', ite_false]
      ring
  have hθg : θ (v g) ≠ θ (v (g * a)) := by
    intro h3
    refine hθne (fun p => θ (v g) * cl (v g) p + θ (v (g * b * a)) * cl (v (g * b * a)) p)
      (fun x y hxy => by simp only [hcl _ x y hxy]) g hge ⟨?_, ?_, ?_⟩
    · have h4 : ¬ Q (v (g * b * a)) (v g) := fun h => hg2 (Q.symm h)
      rw [hself]
      simp only [cl, h4, ite_false]
      ring
    · have h4 : ¬ Q (v (g * b * a)) (v (g * a)) := fun h => hg2 (Q.symm (Q.trans h (Q.symm hg1)))
      simp [cl, h4, hg1, h3]
    · simp [cl, hg2]
  have htwo : ∀ x : G, Q (v g) (v x) ∨ Q (v (g * b * a)) (v x) := by
    intro x
    have h3 := hconst (fun p => if Q (v g) p ∨ Q (v (g * b * a)) p then 1 else 0)
      (hflat _ fun x y hxy => by
        have h4 : ∀ p, Q p x ↔ Q p y := fun p =>
          ⟨fun h => Q.trans h hxy, fun h => Q.trans h (Q.symm hxy)⟩
        simp only [h4]) g hge (by simp [hg1]) (by simp) (v g) (v x)
    by_contra h4
    simp [h4] at h3
  -- the hexagon of `e` is untouched
  have hθhex : ∀ e' ∈ S.erase e, ∀ x ∈ hexagon a b e', θ (v x) = θ (v e') :=
    fun e' he' x hx => P.hex_const I h0 (Finset.mem_of_mem_erase he') hx (hθ e' he').1
      (hθ e' he').2
  have hOe : ∀ x ∈ hexagon a b g, col₁ x = a := by
    intro x hx
    have hx' := hexagon_eq H hge hx
    rw [hout x ?_]
    · exact P.free e he x hx'
    · intro e' he' hxe
      have hge' : g ∈ hexagon a b e' := hexagon_eq H hxe (hexagon_symm' H hx)
      have h3 := hθhex e' he' g hge'
      have h4 := hθhex e' he' (g * a) (hexagon_a H hge')
      exact hθg (h3.trans h4.symm)
  -- the direction of the cycles
  obtain ⟨ψ, ψb, ψc, ψa, ψθ⟩ := P.exists_sign I h0 h1 h2
  have haa : ∀ x : G, x * a * a = x := H.aa
  have hcolne : ∀ x s, (s = b ∨ s = c) → col₁ x ≠ s → (ψ (x * s) ↔ ψ x) := by
    intro x s hs hx
    by_cases h3 : ∃ e' ∈ S.erase e, x ∈ hexagon a b e'
    · obtain ⟨e', he', h4⟩ := h3
      have h5 := P.free e' (Finset.mem_of_mem_erase he') x h4
      rcases hs with rfl | rfl
      · exact ψb x (by rw [h5]; exact I.ab)
      · exact ψc x (by rw [h5]; exact I.ac)
    · push Not at h3
      rw [hout x h3] at hx
      rcases hs with rfl | rfl
      exacts [ψb x hx, ψc x hx]
  have hstep : ∀ x, col₁ x ≠ a → (((χ x = 1 ↔ ψ x) ↔ col₁ x = b) ↔
      ¬ ((χ (x * a) = 1 ↔ ψ (x * a)) ↔ col₁ (x * a) = b)) := by
    intro x hx
    rw [sign_flip xa]
    by_cases h3 : ∃ e' ∈ S.erase e, x ∈ hexagon a b e'
    · obtain ⟨e', he', h4⟩ := h3
      have h5 := hexagon_a H h4
      have h6 := Finset.mem_of_mem_erase he'
      rw [hin e' he' x h4, hin e' he' _ h5, ψθ e' h6 x h4, ψθ e' h6 _ h5, hθhex e' he' x h4,
        hθhex e' he' _ h5]
      tauto
    · push Not at h3
      have h4 : ∀ e' ∈ S.erase e, x * a ∉ hexagon a b e' := fun e' he' h5 =>
        h3 e' he' (by have := hexagon_a H h5; rwa [haa] at this)
      rw [hout x h3] at hx ⊢
      rw [hout _ h4]
      exact step_iff (ψa x hx)
  have fin : ∀ up : G → Prop, (∀ x, col₁ x ≠ b → (up (x * b) ↔ ¬ up x)) →
      (∀ x, col₁ x ≠ c → (up (x * c) ↔ ¬ up x)) →
      (∀ x, col₁ x ≠ a → ((up x ↔ col₁ x = b) ↔ ¬ (up (x * a) ↔ col₁ (x * a) = b))) →
      up g → up (g * a) → ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
    intro up u1 u2 u3 u4 u5
    refine (directed_of_up' I hG₁.valid up u1 u2 u3).last_switch I H hOe ?_ ?_ ((hQ _ _).1 hg1)
      (fun h => hg2 ((hQ _ _).2 h)) fun x => (htwo x).imp (hQ _ _).1 (hQ _ _).1
    · have h3 := hOe g (mem_hexagon_self g)
      simp only [h3, u4, ite_true, I.ab.symm, ite_false]
    · have h3 := hOe (g * a) (hexagon_a H (mem_hexagon_self g))
      simp only [h3, u5, ite_true, I.ab.symm, ite_false]
  have hflip : (χ g = 1 ↔ ψ g) ↔ (χ (g * a) = 1 ↔ ψ (g * a)) := by
    rw [sign_flip xa, ψθ e he g hge, ψθ e he _ (hexagon_a H hge)]
    rcases h01 (v g) with h3 | h3 <;> rcases h01 (v (g * a)) with h4 | h4 <;>
      first
        | exact absurd (h3.trans h4.symm) hθg
        | (rw [h3, h4]; norm_num)
  by_cases hup : χ g = 1 ↔ ψ g
  · refine fin (fun x => χ x = 1 ↔ ψ x) (fun x hx => ?_) (fun x hx => ?_) hstep hup (hflip.1 hup)
    · rw [sign_flip xb, hcolne x b (Or.inl rfl) hx]; exact flip_one
    · rw [sign_flip xc, hcolne x c (Or.inr rfl) hx]; exact flip_one
  · refine fin (fun x => ¬ (χ x = 1 ↔ ψ x)) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_) hup (fun h => hup (hflip.2 h))
    · rw [sign_flip xb, hcolne x b (Or.inl rfl) hx]; exact not_congr flip_one
    · rw [sign_flip xc, hcolne x c (Or.inr rfl) hx]; exact not_congr flip_one
    · exact flip_props (hstep x hx)

end Split

end CoreLoop
