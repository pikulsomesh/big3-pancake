import Order4.Word

/-! A Hamilton cycle from a table. `N` is a cyclic normal subgroup of `G`, and `W` is a word of
length 48 whose beginnings run once through the 48 classes of `N` and whose value generates `N`.
Then repeating `W` gives a Hamilton cycle. The multiplication of the classes by `a, b, c` is given
by a table `T`. -/

namespace Order4

universe u

open TheoremD (fac Valid Invs)

/-- Walk through the table. -/
def walk (T : ℕ → Fin 3 → ℕ) (k : ℕ) (w : Word) : ℕ := w.foldl T k

/-- The conditions on the table that are checked by evaluation. `col k` is the letter that the
cycle does not use at `k`. -/
structure Tab (W : Word) (T : ℕ → Fin 3 → ℕ) (col : ℕ → Fin 3) : Prop where
  len : W.length = 48
  lt : ∀ k < 48, ∀ s, T k s < 48
  back : ∀ k < 48, ∀ s, T (T k s) s = k
  next : ∀ k < 48, walk T k [W.getD k 0] = (k + 1) % 48
  col1 : ∀ k < 48, col k ≠ W.getD k 0
  col2 : ∀ k < 48, col (T k (col k)) = col k

variable {G : Type u} [Group G] {x : Fin 3 → G} {N : Subgroup G} {W : Word}
  {T : ℕ → Fin 3 → ℕ} {col : ℕ → Fin 3}

/-- The table describes the classes of `N`. -/
structure Rep (x : Fin 3 → G) (N : Subgroup G) (W : Word) (T : ℕ → Fin 3 → ℕ) : Prop where
  mul : ∀ k < 48, ∀ s, ((ev x (W.take k) * x s : G) : G ⧸ N) = (ev x (W.take (T k s)) : G)
  inj : ∀ k < 48, ∀ j < 48, ((ev x (W.take k) : G) : G ⧸ N) = (ev x (W.take j) : G) → k = j

/-- If `W` runs through all classes and generates `N`, there is a Hamilton cycle. -/
theorem hamilton_of_table [Fintype G] [DecidableEq G] [N.Normal] (hT : Tab W T col)
    (hR : Rep x N W T) (I : Invs (x 0) (x 1) (x 2))
    (hgen : Subgroup.closure {x 0, x 1, x 2} = ⊤) (hN : N = Subgroup.zpowers (ev x W)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({x 0, x 1, x 2} : Set G)).Walk g g,
      w.IsHamiltonianCycle := by
  set f : ℕ → G := fun k => ev x (W.take k) with hf
  have hq : ∀ (g h y : G), (g : G ⧸ N) = h → ((g * y : G) : G ⧸ N) = (h * y : G) := by
    intro g h y e; rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, e]
  have hx2 : ∀ s, x s * x s = 1 := by intro s; fin_cases s; exacts [I.a2, I.b2, I.c2]
  have hxi : ∀ s, (x s)⁻¹ = x s := fun s => inv_eq_of_mul_eq_one_left (hx2 s)
  have hxinj : ∀ s t, x s = x t → s = t := by
    intro s t h
    have h1 := I.ab
    have h2 := I.ac
    have h3 := I.bc
    fin_cases s <;> fin_cases t <;> first | rfl | exact absurd h ‹_› | exact absurd h.symm ‹_›
  have hmem : ∀ s, x s = x 0 ∨ x s = x 1 ∨ x s = x 2 := by intro s; fin_cases s <;> simp
  -- every class is in the table
  have hsurj : ∀ g : G, ∃ k < 48, (g : G ⧸ N) = f k := by
    intro g
    have hg : g ∈ Subgroup.closure ({x 0, x 1, x 2} : Set G) := by rw [hgen]; trivial
    have hs : ∀ y ∈ ({x 0, x 1, x 2} : Set G), y⁻¹ = y ∧ ∃ s, y = x s := by
      rintro y (rfl | rfl | rfl) <;> exact ⟨hxi _, _, rfl⟩
    have key : ∀ (g : G) (s : Fin 3), (∃ k < 48, (g : G ⧸ N) = f k) →
        ∃ k < 48, ((g * x s : G) : G ⧸ N) = f k := by
      rintro g s ⟨k, hk, h⟩
      exact ⟨T k s, hT.lt k hk s, (hq _ _ _ h).trans (hR.mul k hk s)⟩
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨0, by norm_num, rfl⟩
    | mul_right g _ y hy h => obtain ⟨-, s, rfl⟩ := hs y hy; exact key _ _ h
    | mul_inv_cancel g _ y hy h =>
      obtain ⟨h1, s, rfl⟩ := hs y hy; rw [h1]; exact key _ _ h
  choose idx hidx hidx' using hsurj
  have huniq : ∀ (g : G) (k : ℕ), k < 48 → (g : G ⧸ N) = f k → idx g = k := fun g k hk h =>
    hR.inj _ (hidx g) k hk ((hidx' g).symm.trans h)
  have hstep : ∀ (g : G) (s : Fin 3), idx (g * x s) = T (idx g) s := fun g s =>
    huniq _ _ (hT.lt _ (hidx g) s) ((hq _ _ _ (hidx' g)).trans (hR.mul _ (hidx g) s))
  let cl : G → G := fun g => x (col (idx g))
  have hv : Valid (x 0) (x 1) (x 2) cl := fun g => by
    refine ⟨hmem _, ?_⟩
    change x (col (idx (g * x (col (idx g))))) = x (col (idx g))
    rw [hstep, hT.col2 _ (hidx g)]
  -- one step along the word
  have hwalk : ∀ g : G,
      (fac (x 0) (x 1) (x 2) cl).Reachable g (g * x (W.getD (idx g) 0)) := fun g =>
    (I.adj hv (hmem _) g fun h => hT.col1 _ (hidx g) (hxinj _ _ h).symm).reachable
  have hfs : ∀ k < 48, f (k + 1) = f k * x (W.getD k 0) := by
    intro k hk
    have hk' : k < W.length := by rw [hT.len]; exact hk
    change ev x (W.take (k + 1)) = _
    rw [List.take_add_one, ev_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    simp [hf]
  have hrow : ∀ n ∈ N, ∀ k ≤ 48, (fac (x 0) (x 1) (x 2) cl).Reachable n (n * f k) := by
    intro n hn k
    induction k with
    | zero => intro _; simp [hf]
    | succ k ih =>
      intro hk
      have h1 : idx (n * f k) = k := huniq _ k (by omega) (by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, one_mul])
      have h2 := hwalk (n * f k)
      rw [h1, mul_assoc, ← hfs k (by omega)] at h2
      exact (ih (by omega)).trans h2
  have h48 : f 48 = ev x W := by
    simp only [hf]; rw [← hT.len, List.take_length]
  have hWN : ev x W ∈ N := by rw [hN]; exact Subgroup.mem_zpowers _
  have hpow : ∀ i : ℕ, (fac (x 0) (x 1) (x 2) cl).Reachable 1 (ev x W ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero]
    | succ i ih =>
      have := hrow _ (N.pow_mem hWN i) 48 le_rfl
      rw [h48, ← pow_succ] at this
      exact ih.trans this
  refine I.hamiltonian hv fun g => ?_
  have h1 : g * (f (idx g))⁻¹ ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hidx' g,
      mul_inv_cancel]
  have h2 := h1
  rw [hN, ← mem_powers_iff_mem_zpowers] at h2
  obtain ⟨i, hi⟩ := h2
  have h3 := hrow _ h1 (idx g) (hidx g).le
  rw [inv_mul_cancel_right] at h3
  have h4 := hpow i
  rw [show ev x W ^ i = g * (f (idx g))⁻¹ from hi] at h4
  exact h4.trans h3

end Order4
