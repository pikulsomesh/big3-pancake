import OddTree.TwoExchanges
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.ZMod
namespace OddTree
open SimpleGraph Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V]
variable {Γ T : SimpleGraph V} {r w : V} {R : Set V}

/-- A path from `u` to the first vertex of `S`. -/
lemma first_hit (S : Set V) {u v : V} (p : T.Walk u v) (hv : v ∈ S) :
    ∃ c ∈ S, ∃ p : T.Walk u c, p.IsPath ∧ ∀ x ∈ p.support, x ∈ S → x = c := by
  induction p with
  | nil => exact ⟨_, hv, .nil, .nil, by simp⟩
  | @cons a b _ e _ ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, .nil, .nil, by simp⟩
    · obtain ⟨c, hc, p, -, h⟩ := ih hv
      refine ⟨c, hc, (Walk.cons e p).bypass, Walk.bypass_isPath _, fun x hx hxS => ?_⟩
      have := Walk.support_bypass_subset_support _ hx
      rw [Walk.support_cons, List.mem_cons] at this
      rcases this with rfl | this
      exacts [absurd hxS ha, h x this hxS]

lemma theta_exists (hT : Tr Γ r R T) (hw : w ∉ R) {v : Fin 3 → V} (hv : Function.Injective v)
    (hR : ∀ i, v i ∈ R) (ha : ∀ i, Γ.Adj w (v i)) : ∃ q m, Theta Γ T R w q m := by
  have reach : ∀ i j, T.Reachable (v i) (v j) := fun i j =>
    (hT.conn _ (hR i)).symm.trans (hT.conn _ (hR j))
  obtain ⟨p, hp⟩ := (reach 0 1).exists_isPath
  obtain ⟨p2⟩ := reach 2 0
  obtain ⟨c, hc, p3, hp3, h3⟩ := first_hit {x | x ∈ p.support} p2 p.start_mem_support
  have hc : c ∈ p.support := hc
  have dis : ∀ x, x ∈ (p.takeUntil c hc).support → x ∈ (p.dropUntil c hc).support → x = c := by
    intro x h1 h2
    have hn := hp.support_nodup
    rw [← p.take_spec hc, Walk.support_append] at hn
    rw [← Walk.cons_tail_support, List.mem_cons] at h2
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd h2 ((List.nodup_append'.1 hn).2.2 h1)
  have legs : ∃ W : ∀ i, T.Walk (v i) c, (∀ i, (W i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x, x ∈ (W i).support → x ∈ (W j).support → x = c := by
    refine ⟨fun i => match i with
      | 0 => p.takeUntil c hc
      | 1 => (p.dropUntil c hc).reverse
      | 2 => p3, ?_, ?_⟩
    · intro i; fin_cases i
      exacts [hp.takeUntil hc, (hp.dropUntil hc).reverse, hp3]
    · have d01 := dis
      have d02 : ∀ x, x ∈ (p.takeUntil c hc).support → x ∈ p3.support → x = c :=
        fun x h1 h2 => h3 x h2 (p.support_takeUntil_subset_support hc h1)
      have d12 : ∀ x, x ∈ (p.dropUntil c hc).support → x ∈ p3.support → x = c :=
        fun x h1 h2 => h3 x h2 (p.support_dropUntil_subset_support hc h1)
      intro i j hij x h1 h2
      fin_cases i <;> fin_cases j <;> simp only [Walk.support_reverse, List.mem_reverse] at h1 h2
      exacts [absurd rfl hij, d01 x h1 h2, d02 x h1 h2, d01 x h2 h1, absurd rfl hij, d12 x h1 h2,
        d02 x h2 h1, d12 x h2 h1, absurd rfl hij]
  obtain ⟨W, hW, hd⟩ := legs
  have memR : ∀ i x, x ∈ (W i).support → x ∈ R := by
    intro i x hx
    have h : T.Reachable x (v i) := ((W i).takeUntil x hx).reachable.symm
    obtain ⟨u⟩ := h
    cases u with
    | nil => exact hR i
    | cons e _ => exact hT.supp _ _ e
  let q : Fin 3 → ℕ → V := fun i s => if s = 0 then w else (W i).getVert (s - 1)
  have q0 : ∀ i, q i 0 = w := fun i => by simp [q]
  have qs : ∀ i s, q i (s + 1) = (W i).getVert s := fun i s => by simp [q]
  refine ⟨q, fun i => (W i).length + 1, ?_⟩
  exact {
    zero := q0
    pos := fun i => by omega
    last := fun i j => by simp only [qs, Walk.getVert_length]
    adj := fun i => by rw [show 1 = 0 + 1 from rfl, qs, Walk.getVert_zero]; exact ha i
    adjT := fun i s h1 h2 => by
      obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      rw [qs, qs]; exact (W i).adj_getVert_succ (by omega)
    mem := fun i s h1 h2 => by
      obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      rw [qs]; exact memR i _ ((W i).getVert_mem_support s)
    inj := fun i j s t h1 h2 h3 h => by
      obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      rw [qs] at h
      rcases Nat.eq_zero_or_pos t with rfl | h4
      · rw [q0] at h
        exact absurd (memR i _ ((W i).getVert_mem_support s)) (h ▸ hw)
      · obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rw [qs] at h
        by_cases hij : i = j
        · subst hij
          exact ⟨rfl, by rw [(hW i).getVert_injOn (by simp; omega) (by simp; omega) h]⟩
        · exfalso
          have := hd i j hij _ ((W i).getVert_mem_support s) (h ▸ (W j).getVert_mem_support t)
          have e := (hW i).getVert_injOn (x₁ := s) (x₂ := (W i).length) (by simp; omega) (by simp)
            (by rw [this, Walk.getVert_length])
          omega
    one := fun i j hij => by
      rw [show 1 = 0 + 1 from rfl, qs, qs, Walk.getVert_zero, Walk.getVert_zero]
      exact fun h => hij (hv h) }

/-- One step: a nonsingular tree on `R` can be enlarged if some vertex outside `R` with at least
three neighbours is adjacent to `R`. -/
theorem step (hT : Tr Γ r R T) (hN : NS T) {v : V} (hw : w ∉ R) (hv : v ∈ R) (a : Γ.Adj w v)
    (hd : 3 ≤ (Γ.neighborSet w).ncard) :
    ∃ (R' : Set V) (T' : SimpleGraph V), R ⊂ R' ∧ Tr Γ r R' T' ∧ NS T' := by
  have ss : R ⊂ insert w R := Set.ssubset_insert hw
  by_cases h1 : NS (T ⊔ edge w v)
  · exact ⟨_, _, ss, hT.leaf hw hv a, h1⟩
  by_cases h2 : ∃ v', Γ.Adj w v' ∧ v' ∉ R
  · obtain ⟨v', a', hv'⟩ := h2
    have hvv : v ≠ v' := fun h => hv' (h ▸ hv)
    refine ⟨insert v' (insert w R), _, ss.trans (Set.ssubset_insert ?_), ?_,
      NS_path hN (hT.isolated hw) (hT.isolated hv') a.ne a'.ne hvv h1⟩
    · rintro (h | h)
      exacts [a'.ne h.symm, hv' h]
    · rw [show edge w v' = edge v' w from edge_comm _ _]
      refine (hT.leaf hw hv a).leaf ?_ (.inl rfl) a'.symm
      rintro (h | h)
      exacts [a'.ne h.symm, hv' h]
  · push Not at h2
    by_contra hcon
    push Not at hcon
    obtain ⟨S, hS, hc⟩ := Set.exists_subset_card_eq hd
    have : Nat.card S = 3 := by rw [Nat.card_coe_set_eq, hc]
    let e : Fin 3 ≃ S := (Finite.equivFinOfCardEq this).symm
    obtain ⟨q, m, th⟩ := theta_exists (v := fun i => (e i : V)) hT hw
      (Subtype.val_injective.comp e.injective)
      (fun i => h2 _ (hS (e i).2)) (fun i => hS (e i).2)
    exact th.false hw hT hN fun T' hT' => hcon _ T' ss hT'

/-- Every connected graph has a nonsingular tree that contains all vertices of degree 3 or more. -/
theorem exists_tree (hΓ : Γ.Connected) :
    ∃ (r : V) (R : Set V) (T : SimpleGraph V), r ∈ R ∧ Tr Γ r R T ∧ NS T ∧
      ∀ w, 3 ≤ (Γ.neighborSet w).ncard → (∃ v ∈ R, Γ.Adj w v) → w ∈ R := by
  obtain ⟨r⟩ := hΓ.nonempty
  let P := {x : Set V × SimpleGraph V // r ∈ x.1 ∧ Tr Γ r x.1 x.2 ∧ NS x.2}
  have : Nonempty P := ⟨⟨({r}, ⊥), rfl, ⟨bot_le, isAcyclic_bot, by rintro u rfl; rfl, by simp⟩,
    fun f hf => funext fun u => by rw [← L_bot f u]; exact hf u⟩⟩
  have : Finite P := inferInstance
  obtain ⟨⟨⟨R, T⟩, hr, hT, hN⟩, hmax⟩ := Finite.exists_max fun x : P => x.1.1.ncard
  refine ⟨r, R, T, hr, hT, hN, fun w hd ⟨v, hv, a⟩ => ?_⟩
  by_contra hw
  obtain ⟨R', T', hs, hT', hN'⟩ := step hT hN hw hv a hd
  have := hmax ⟨(R', T'), hs.1 hr, hT', hN'⟩
  exact absurd (Set.ncard_lt_ncard hs (Set.toFinite _)) (not_lt.2 this)

lemma det_of_NS (T : SimpleGraph V) [DecidableEq V] [DecidableRel T.Adj] (h : NS T) :
    (1 + T.adjMatrix (ZMod 2)).det ≠ 0 := by
  intro h0
  obtain ⟨f, hf, hf0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hf (h f fun u => ?_)
  have := congrFun hf0 u
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, adjMatrix_mulVec_apply] at this
  refine Eq.trans ?_ this
  rw [L]; congr 1
  rw [← sum_subset (subset_univ (T.neighborFinset u))]
  · exact sum_congr rfl fun v hv => ite_eq_left ((mem_neighborFinset _ _ _).1 hv)
  · exact fun v _ hv => ite_eq_right fun a => hv ((mem_neighborFinset _ _ _).2 a)

/-- The theorem in terms of `NS`. -/
theorem odd_spanning_tree' (hΓ : Γ.Connected) (hd : ∀ v, 3 ≤ (Γ.neighborSet v).ncard) :
    ∃ T : SimpleGraph V, T ≤ Γ ∧ T.IsTree ∧ NS T := by
  obtain ⟨r, R, T, hr, hT, hN, h⟩ := exists_tree hΓ
  have all : ∀ u, T.Reachable r u := fun u => by
    obtain ⟨p⟩ := hΓ.preconnected r u
    have key : ∀ {a b : V}, Γ.Walk a b → a ∈ R → b ∈ R := by
      intro a b p
      induction p with
      | nil => exact id
      | cons e _ ih => exact fun ha => ih (h _ (hd _) ⟨_, ha, e.symm⟩)
    exact hT.conn u (key p hr)
  have := hΓ.nonempty
  exact ⟨T, hT.le, ⟨⟨fun u v => (all u).symm.trans (all v)⟩, hT.ac⟩, hN⟩

/-- **Odd spanning trees.** A connected graph with minimum degree at least 3 has a spanning tree `T`
with `det (1 + A(T))` odd. -/
theorem odd_spanning_tree (hΓ : Γ.Connected) (hd : ∀ v, 3 ≤ (Γ.neighborSet v).ncard) :
    ∃ T : SimpleGraph V, T ≤ Γ ∧ T.IsTree ∧ (1 + T.adjMatrix (ZMod 2)).det ≠ 0 := by
  obtain ⟨T, h1, h2, h3⟩ := odd_spanning_tree' hΓ hd
  exact ⟨T, h1, h2, det_of_NS T h3⟩

end OddTree
