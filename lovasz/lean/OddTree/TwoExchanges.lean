import OddTree.PathLemma
namespace OddTree
open SimpleGraph Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V]
variable {Γ T : SimpleGraph V} {r w : V} {R : Set V} {q : Fin 3 → ℕ → V} {m : Fin 3 → ℕ}

lemma sw_off {x y u : V} (h1 : u ≠ x) (h2 : u ≠ y) (f : V → ZMod 2) : sw x y f u = 0 := by
  simp [sw, h1, h2]
lemma sw_l {x y : V} (h : x ≠ y) (f : V → ZMod 2) : sw x y f x = f y := by simp [sw, h]
lemma sw_r {x y : V} (h : x ≠ y) (f : V → ZMod 2) : sw x y f y = f x := by simp [sw, h.symm]
lemma sw_zero {x y : V} {f : V → ZMod 2} (h1 : f x = 0) (h2 : f y = 0) (u : V) : sw x y f u = 0 := by
  simp [sw, h1, h2]

variable (th : Theta Γ T R w q m) (hw : w ∉ R)
variable (hT : Tr Γ r R T) (hN : NS T) (hb : ∀ T', Tr Γ r (insert w R) T' → ¬ NS T')
include th hw hT hN hb

/-- Two legs of length at least 4 give a contradiction: exchange two edges. -/
lemma Theta.absurd {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : 4 ≤ m i)
    (hk : 4 ≤ m k) : False := by
  have mi := th.mod_one hw hT hN hb i
  have mj := th.mod_one hw hT hN hb j
  have mk := th.mod_one hw hT hN hb k
  have pj := th.pos j
  -- distinct points
  have dne : ∀ {a b : Fin 3} {s t : ℕ}, 0 < s → s < m a → t ≤ m b → ¬ (a = b ∧ s = t) →
      q a s ≠ q b t := fun h1 h2 h3 h4 h => h4 (th.inj _ _ _ _ h1 h2 h3 h)
  have nw : ∀ {a : Fin 3} {s : ℕ}, 0 < s → s ≤ m a → q a s ≠ w := fun h1 h2 => th.ne_w hw h1 h2
  have t1 := th.tr hw hT hij 1 (by omega)
  set U := UU T w q i j with hU
  set T1 := U.deleteEdges {s(q i 1, q i (1 + 1))} with hT1
  have a3 : T1.Adj (q k 2) (q k 3) := by
    simp only [hT1, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨.inl (.inl (th.adjT k 2 (by omega) (by omega))), ?_⟩
    rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact dne (by omega) (by omega) (by omega) (fun h => hik h.1.symm) a
    · exact dne (by omega) (by omega) (by omega) (fun h => hik h.1.symm) a
  have t2 := t1.exch (p := w) (q := q k 1) a3 (.inl rfl) (.inr (th.mem k 1 le_rfl (th.pos k)))
    (th.adj k) (by
      have hj : ∀ t, t < m j →
          (T1.deleteEdges {s(q k 2, q k 3)}).Adj (q j t) (q j (t + 1)) := by
        intro t ht
        simp only [hT1, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨⟨th.uadj' hw i j t ht, ?_⟩, ?_⟩
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact dne (by omega) (by omega) ht.le (fun h => hij h.1) a.symm
          · exact dne (by omega) (by omega) ht.le (fun h => hij h.1) a.symm
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact dne (by omega) (by omega) ht.le (fun h => hjk h.1.symm) a.symm
          · exact dne (by omega) (by omega) ht.le (fun h => hjk h.1.symm) a.symm
      have c1 := chain (g := q j) (lo := 0) (fun t _ h => hj t h) (m j) (Nat.zero_le _) le_rfl
      have c2 := chain (G := T1.deleteEdges {s(q k 2, q k 3)}) (g := q k) (lo := 3) (hi := m k)
        (fun t h1 h2 => by
          simp only [hT1, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          refine ⟨⟨.inl (.inl (th.adjT k t (by omega) h2)), ?_⟩, ?_⟩
          · rintro (⟨a, b⟩ | ⟨a, b⟩)
            · exact dne (by omega) h2 (by omega) (fun h => hik h.1.symm) a
            · exact dne (by omega) h2 (by omega) (fun h => hik h.1.symm) a
          · rintro (⟨a, b⟩ | ⟨a, b⟩)
            · exact dne (by omega) h2 (by omega) (by omega) a
            · exact dne (by omega) (by omega) (by omega) (by omega) b.symm) (m k) (by omega) le_rfl
      rw [th.zero, th.last j k] at c1
      exact c1.trans c2.symm) (by
      refine Adj.reachable ?_
      simp only [hT1, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      refine ⟨⟨.inl (.inl (th.adjT k 1 (by omega) (by omega))), ?_⟩, ?_⟩
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact dne (by omega) (by omega) (by omega) (fun h => hik h.1.symm) a
        · exact dne (by omega) (by omega) (by omega) (fun h => hik h.1.symm) a
      · rintro (⟨a, b⟩ | ⟨a, b⟩)
        · exact dne (by omega) (by omega) (by omega) (by omega) a
        · exact dne (by omega) (by omega) (by omega) (by omega) a)
  refine hb _ t2 fun f hf => ?_
  have wk : w ≠ q k 1 := (th.adj k).ne
  have wn : ∀ v, ¬ T.Adj w v := hT.isolated hw
  have n12 : q i 1 ≠ q i 2 := dne (by omega) (by omega) (by omega) (by omega)
  have n23 : q k 2 ≠ q k 3 := dne (by omega) (by omega) (by omega) (by omega)
  -- the values of the operator of `U`
  have eU : ∀ u, L U f u = sw (q i 1) (q i 2) f u + sw (q k 2) (q k 3) f u + sw w (q k 1) f u := by
    intro u
    have h := hf u
    rw [L_sup _ wk, L_del _ a3, hT1, L_del _ (th.uadj hw i j 1 (by omega))] at h
    · have a := add_self (sw (q i 1) (q i 2) f u); have b := add_self (sw (q k 2) (q k 3) f u)
      have c := add_self (sw w (q k 1) f u)
      linear_combination h - a - b - c
    · simp only [hT1, hU, UU, deleteEdges_adj, sup_adj, edge_adj]
      rintro ⟨⟨(a | a) | a, -⟩, -⟩
      · exact wn _ a
      · rcases a.1 with ⟨-, a⟩ | ⟨a, -⟩
        exacts [th.one _ _ hik a.symm, (th.adj i).ne a]
      · rcases a.1 with ⟨-, a⟩ | ⟨a, -⟩
        exacts [th.one _ _ hjk a.symm, (th.adj j).ne a]
  have eT : ∀ {a b : Fin 3}, a ≠ b → ∀ u,
      L (UU T w q a b) f u = L T f u + sw w (q a 1) f u + sw w (q b 1) f u := by
    intro a b hab u
    rw [UU, L_sup _ (th.adj b).ne, L_sup _ (th.adj a).ne (wn _)]
    rintro (h | h)
    · exact wn _ h
    · rw [edge_adj] at h; rcases h.1 with ⟨-, h⟩ | ⟨h, -⟩
      exacts [th.one _ _ hab h.symm, (th.adj a).ne h]
  have eV : ∀ u, L (UU T w q k i) f u =
      sw (q i 1) (q i 2) f u + sw (q k 2) (q k 3) f u + sw w (q j 1) f u := by
    intro u
    have h := eU u
    rw [hU, eT hij] at h; rw [eT hik.symm]
    have a := add_self (sw w (q j 1) f u)
    linear_combination h - a + add_self (sw w (q k 1) f u)
  have offU : ∀ u, (∀ a t, t ≤ m a → u ≠ q a t) → L U f u = 0 := by
    intro u hu
    have h0 := hu i 0 (by omega); rw [th.zero] at h0
    rw [eU, sw_off (hu i 1 (by omega)) (hu i 2 (by omega)),
      sw_off (hu k 2 (by omega)) (hu k 3 (by omega)), sw_off h0 (hu k 1 (by omega))]; rfl
  have offV : ∀ u, (∀ a t, t ≤ m a → u ≠ q a t) → L (UU T w q k i) f u = 0 := by
    intro u hu
    have h0 := hu i 0 (by omega); rw [th.zero] at h0
    rw [eV, sw_off (hu i 1 (by omega)) (hu i 2 (by omega)),
      sw_off (hu k 2 (by omega)) (hu k 3 (by omega)), sw_off h0 (hu j 1 pj)]; rfl
  -- leg k
  have K : ∀ s, 0 < s → s < m k → f (q k s) + f (q k (s - 1)) + f (q k (s + 1)) =
      sw (q k 2) (q k 3) f (q k s) := by
    intro s h0 hs
    rw [← th.rel hw hT hN hb hik.symm h0 hs f offV, eV,
      sw_off (dne h0 hs (by omega) fun h => hik h.1.symm) (dne h0 hs (by omega) fun h => hik h.1.symm),
      sw_off (nw h0 hs.le) (dne h0 hs pj fun h => hjk h.1.symm)]
    simp
  have I : ∀ s, 0 < s → s < m i → f (q i s) + f (q i (s - 1)) + f (q i (s + 1)) =
      sw (q i 1) (q i 2) f (q i s) := by
    intro s h0 hs
    rw [← th.rel hw hT hN hb hij h0 hs f offU, eU,
      sw_off (dne h0 hs (by omega) fun h => hik h.1) (dne h0 hs (by omega) fun h => hik h.1),
      sw_off (nw h0 hs.le) (dne h0 hs (by omega) fun h => hik h.1)]
    simp
  have J : ∀ s, 0 < s → s < m j → f (q j s) + f (q j (s - 1)) + f (q j (s + 1)) = 0 := by
    intro s h0 hs
    have := th.rel hw hT hN hb hij.symm h0 hs f (by rw [UU_comm]; exact offU)
    rw [← this, UU_comm, eU,
      sw_off (dne h0 hs (by omega) fun h => hij h.1.symm) (dne h0 hs (by omega) fun h => hij h.1.symm),
      sw_off (dne h0 hs (by omega) fun h => hjk h.1) (dne h0 hs (by omega) fun h => hjk h.1),
      sw_off (nw h0 hs.le) (dne h0 hs (by omega) fun h => hjk h.1)]
    simp
  have k1 := K 1 (by omega) (by omega)
  rw [sw_off (dne (by omega) (by omega) (by omega) (by omega))
    (dne (by omega) (by omega) (by omega) (by omega))] at k1
  have k2 := K 2 (by omega) (by omega)
  rw [sw_l n23] at k2
  have k3 := K 3 (by omega) (by omega)
  rw [sw_r n23] at k3
  have i1 := I 1 (by omega) (by omega)
  rw [sw_l n12] at i1
  have i2 := I 2 (by omega) (by omega)
  rw [sw_r n12] at i2
  have Kr := per (x := fun s => f (q k s)) (lo := 3) (m := m k) fun s h1 h2 => by
    rw [K s (by omega) h2, sw_off (dne (by omega) h2 (by omega) (by omega))
      (dne (by omega) h2 (by omega) (by omega))]
  have Kz := per_zero (x := fun s => f (q k s)) (lo := 3) (m := m k) fun s h1 h2 => by
    rw [K s (by omega) h2, sw_off (dne (by omega) h2 (by omega) (by omega))
      (dne (by omega) h2 (by omega) (by omega))]
  have Ir := per (x := fun s => f (q i s)) (lo := 2) (m := m i) fun s h1 h2 => by
    rw [I s (by omega) h2, sw_off (dne (by omega) h2 (by omega) (by omega))
      (dne (by omega) h2 (by omega) (by omega))]
  have Iz := per_zero (x := fun s => f (q i s)) (lo := 2) (m := m i) fun s h1 h2 => by
    rw [I s (by omega) h2, sw_off (dne (by omega) h2 (by omega) (by omega))
      (dne (by omega) h2 (by omega) (by omega))]
  have Jr := per (x := fun s => f (q j s)) (lo := 0) (m := m j) J
  have Jz := per_zero (x := fun s => f (q j s)) (lo := 0) (m := m j) J
  -- the end of each leg
  have ck := Kr ((m k - 4) / 3) 4 (by omega) (by omega)
  have ci := Ir ((m i - 4) / 3) 4 (by omega) (by omega)
  have ci' := Ir ((m i - 4) / 3) 3 (by omega) (by omega)
  have cj := Jr ((m j - 1) / 3) 1 (by omega) (by omega)
  rw [show 4 + 3 * ((m k - 4) / 3) = m k by omega] at ck
  rw [show 4 + 3 * ((m i - 4) / 3) = m i by omega] at ci
  rw [show 3 + 3 * ((m i - 4) / 3) = m i - 1 by omega] at ci'
  rw [show 1 + 3 * ((m j - 1) / 3) = m j by omega] at cj
  have i3 := I 3 (by omega) (by omega)
  rw [sw_off (dne (by omega) (by omega) (by omega) (by omega))
      (dne (by omega) (by omega) (by omega) (by omega))] at i3
  simp only [Nat.reduceAdd, Nat.reduceSub, th.zero] at k1 k2 k3 i1 i2 i3
  rw [th.last k j] at ck; rw [th.last i j] at ci
  -- the equation at `w`
  have ew := eU w
  rw [hU, eT hij, sw_l (th.adj i).ne, sw_l (th.adj j).ne, sw_l wk,
    sw_off (nw (by omega) (by omega)).symm (nw (by omega) (by omega)).symm,
    sw_off (nw (by omega) (by omega)).symm (nw (by omega) (by omega)).symm] at ew
  have lw : L T f w = f w := by simp [L, wn]
  rw [lw] at ew
  have fin : f w = 0 ∧ f (q k 1) = 0 ∧ f (q k 2) = 0 ∧ f (q k 3) = 0 ∧ f (q k 4) = 0 ∧
      f (q i 1) = 0 ∧ f (q i 2) = f (q i 3) ∧ f (q j 1) = 0 := by
    clear Kr Kz Ir Iz Jr Jz I J K hf eU eT eV offU offV lw ci'
    generalize f w = x0 at *; generalize f (q k 1) = x1 at *; generalize f (q k 2) = x2 at *
    generalize f (q k 3) = x3 at *; generalize f (q k 4) = x4 at *
    generalize f (q i 1) = y1 at *; generalize f (q i 2) = y2 at *
    generalize f (q i 3) = y3 at *; generalize f (q i 4) = y4 at *
    generalize f (q j 1) = z1 at *; generalize f (q j (m j)) = z at *
    have a1 : x0 = 0 := by linear_combination k1 - k2 + add_self x3 * 0
    subst a1
    have a2 : y1 = 0 := by linear_combination i1
    subst a2
    have a3 : y3 = y2 := by have := add_self y2; linear_combination i2 - this
    subst a3
    have a4 : y4 = 0 := by have := add_self y3; linear_combination i3 - this
    rw [a4] at ci; rw [ci] at ck cj
    have a5 : z1 = 0 := cj.symm
    have a6 : x4 = 0 := ck.symm
    subst a5 a6
    have a7 : x1 = 0 := by linear_combination -ew
    subst a7
    have a8 : x2 = 0 := by linear_combination k1
    subst a8
    have a9 : x3 = 0 := by linear_combination k3
    exact ⟨rfl, rfl, rfl, a9, rfl, rfl, rfl, rfl⟩
  obtain ⟨f0, fk1, fk2, fk3, fk4, fi1, fi2, fj1⟩ := fin
  have zk : ∀ t, t ≤ m k → f (q k t) = 0 := by
    intro t ht
    rcases Nat.lt_or_ge t 3 with h | h
    · interval_cases t
      exacts [by rw [th.zero, f0], fk1, fk2]
    · exact Kz fk3 fk4 t h ht
  have zj : ∀ t, t ≤ m j → f (q j t) = 0 := fun t ht =>
    Jz (by rw [th.zero, f0]) fj1 t (Nat.zero_le _) ht
  -- the equation at the common end
  have ec := th.rel_c hw hT hN hb hij f (fun u hu _ => by
    rw [← hU, eU, sw_off (hu 1 (by omega)) (hu 2 (by omega)), sw_zero fk2 fk3, sw_zero f0 fk1]; rfl)
  have nc : ∀ {s}, 0 < s → s < m i → q i (m i) ≠ q i s := fun h1 h2 =>
    (dne h1 h2 le_rfl (by omega)).symm
  rw [← hU, eU, sw_off (nc (by omega) (by omega)) (nc (by omega) (by omega)), sw_zero fk2 fk3,
    sw_zero f0 fk1, zj _ (by omega), th.last i j, zj _ le_rfl, ci'] at ec
  have fi3 : f (q i 3) = 0 := by linear_combination -ec
  rw [fi3] at fi2
  apply hN; intro u
  have h := eU u
  rw [hU, eT hij, sw_zero f0 fi1, sw_zero f0 fj1, sw_zero f0 fk1, sw_zero fk2 fk3,
    sw_zero fi1 fi2] at h
  simpa using h

lemma Theta.false : False := by
  have big : ∀ i, m i = 1 ∨ 4 ≤ m i := fun i => by
    have := th.mod_one hw hT hN hb i; have := th.pos i; omega
  have two : ∀ i j, i ≠ j → m i = 1 → m j = 1 → False := fun i j hij h1 h2 => by
    have := th.last i j; rw [h1, h2] at this; exact th.one i j hij this
  have A := @Theta.absurd V _ Γ T r w R q m th hw hT hN hb
  rcases big 0 with a | a
  · exact A (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
      ((big 1).resolve_left fun h => two 0 1 (by decide) a h)
      ((big 2).resolve_left fun h => two 0 2 (by decide) a h)
  · rcases big 1 with b | b
    · exact A (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) a
        ((big 2).resolve_left fun h => two 1 2 (by decide) b h)
    · exact A (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) a b

end OddTree
