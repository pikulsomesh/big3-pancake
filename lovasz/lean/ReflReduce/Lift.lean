import ReflReduce.Comb
import ReflReduce.Dart

/-! **Lifting a 2-factor of a quotient by an abelian group of order `t²`, `t` odd.** -/

namespace ReflReduce

open TheoremD CoreLoop HardCase PathTheorem Classical

universe u
variable {G Q V : Type u} [Group G] [Finite G] [Group Q] {a b c : G} {D : Subgroup G} {a' b' c' : Q}

/-- the pulled back colouring -/
noncomputable def pull (a b c : G) (a' b' : Q) (φ : G →* Q) (col : Q → Q) (x : G) : G :=
  if col (φ x) = a' then a else if col (φ x) = b' then b else c

lemma pull_spec (I' : Invs a' b' c') {φ : G →* Q} (ha : φ a = a') (hb : φ b = b') (hc : φ c = c') {col : Q → Q}
    (h : Valid a' b' c' col) (x : G) :
    (pull a b c a' b' φ col x = a ∨ pull a b c a' b' φ col x = b ∨ pull a b c a' b' φ col x = c) ∧
      φ (pull a b c a' b' φ col x) = col (φ x) := by
  unfold pull
  split_ifs with h1 h2
  · exact ⟨Or.inl rfl, ha.trans h1.symm⟩
  · exact ⟨Or.inr (Or.inl rfl), hb.trans h2.symm⟩
  · refine ⟨Or.inr (Or.inr rfl), ?_⟩
    rcases (h (φ x)).1 with h3 | h3 | h3
    exacts [absurd h3 h1, absurd h3 h2, hc.trans h3.symm]

lemma pull_valid (I' : Invs a' b' c') {φ : G →* Q} (ha : φ a = a') (hb : φ b = b') (hc : φ c = c') {col : Q → Q}
    (h : Valid a' b' c' col) : Valid a b c (pull a b c a' b' φ col) := fun x => by
  have h1 := pull_spec I' ha hb hc h x
  refine ⟨h1.1, ?_⟩
  have h2 : col (φ (x * pull a b c a' b' φ col x)) = col (φ x) := by rw [map_mul, h1.2]; exact (h (φ x)).2
  unfold pull at h2 ⊢
  rw [h2]

/-- An edge of the quotient lifts. -/
lemma pull_adj (I : Invs a b c) (I' : Invs a' b' c') {φ : G →* Q} (ha : φ a = a') (hb : φ b = b') (hc : φ c = c')
    {col : Q → Q} (h : Valid a' b' c' col) {x u : G} (hu : u = a ∨ u = b ∨ u = c) (hn : φ u ≠ col (φ x)) :
    (fac a b c (pull a b c a' b' φ col)).Reachable x (x * u) :=
  (I.adj (pull_valid I' ha hb hc h) hu x fun h' => hn (by
    rw [h']; exact (pull_spec I' ha hb hc h x).2)).reachable

lemma pull_left {φ : G →* Q} {col : Q → Q} {n : G} (hn : φ n = 1) (x : G) :
    pull a b c a' b' φ col (n * x) = pull a b c a' b' φ col x := by
  unfold pull; rw [map_mul, hn, one_mul]

/-- Left multiplication. -/
lemma reach_left {col : G → G} {n : G} (hn : ∀ x, col (n * x) = col x) {x y : G} (h : (fac a b c col).Reachable x y) :
    (fac a b c col).Reachable (n * x) (n * y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | @cons x z y hadj _ ih =>
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
    obtain ⟨s, hs, h1, h2, h3, h4, h5⟩ := hadj
    exact ⟨s, hs, by rw [h1, mul_assoc], by rwa [hn], fun h => h3 (mul_left_cancel h), h4, by rwa [hn]⟩

/-- **The lift.** -/
theorem lift_cycle [Finite V] (H : Hex a b D) (I : Invs a b c) (I' : Invs a' b' c') (φ : G →* Q)
    (hφ : Function.Surjective φ) (ha : φ a = a') (hb : φ b = b') (hc : φ c = c') {col : Q → Q}
    (h0 : Valid a' b' c' col) {v : Q → V} (hsurj : Function.Surjective v)
    (hv : ∀ x y, v x = v y ↔ (fac a' b' c' col).Reachable x y) {S : Finset Q}
    (hfree : ∀ e ∈ S, ∀ x ∈ hexagon a' b' e, col x = a') (hS : JoinsV a' b' v S) (hcd : Nat.card V = 2 * S.card + 1)
    {t : ℕ} (hodd : Odd t) (hcom : ∀ x ∈ φ.ker, ∀ y ∈ φ.ker, x * y = y * x) (hK : Nat.card φ.ker = t * t)
    (hexp : ∀ x ∈ φ.ker, x ^ t = 1)
    (hst : ∀ x, ∃ n ∈ φ.ker, orderOf n = t ∧ (fac a b c (pull a b c a' b' φ col)).Reachable x (n * x))
    {f α β : G} (hf : φ f ∈ S) (hα : α ∈ φ.ker) (hβ : β ∈ φ.ker)
    (r0 : (fac a b c (pull a b c a' b' φ col)).Reachable f (α * f))
    (r1 : (fac a b c (pull a b c a' b' φ col)).Reachable (f * a) (β * (f * a)))
    (r2 : (fac a b c (pull a b c a' b' φ col)).Reachable (f * b * a) (α * β⁻¹ * (f * b * a)))
    (hg : ∀ n ∈ φ.ker, ∃ i j : ℕ, n = α ^ i * β ^ j) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have : Fintype G := Fintype.ofFinite _
  set F := fac a b c (pull a b c a' b' φ col) with hF
  have hval := pull_valid I' ha hb hc h0
  have inv : ∀ n ∈ φ.ker, ∀ x, pull a b c a' b' φ col (n * x) = pull a b c a' b' φ col x := fun n hn x => pull_left hn x
  let _ : CommGroup φ.ker := { (inferInstance : Group φ.ker) with mul_comm := fun x y => Subtype.ext (hcom _ x.2 _ y.2) }
  let W := F.ConnectedComponent
  let _ : MulAction φ.ker W :=
    { smul := fun n => Quot.lift (fun x => F.connectedComponentMk (n.1 * x))
        fun x y h => SimpleGraph.ConnectedComponent.sound (reach_left (inv n.1 n.2) h)
      one_smul := by rintro ⟨x⟩; exact congrArg F.connectedComponentMk (one_mul x)
      mul_smul := by rintro n m ⟨x⟩; exact congrArg F.connectedComponentMk (mul_assoc n.1 m.1 x) }
  have smk : ∀ (n : φ.ker) x, n • (F.connectedComponentMk x : W) = F.connectedComponentMk (n.1 * x) := fun _ _ => rfl
  have : Finite W := Quot.finite _
  -- paths go down
  have down : ∀ {x y : G}, F.Reachable x y → v (φ x) = v (φ y) := by
    rintro x y ⟨w⟩
    induction w with
    | nil => rfl
    | @cons x z y hadj _ ih =>
      rw [← ih, hv]
      obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff hadj
      rw [map_mul]
      have p := pull_spec I' ha hb hc h0 x
      have inj : ∀ p q : G, (p = a ∨ p = b ∨ p = c) → (q = a ∨ q = b ∨ q = c) → φ p = φ q → p = q := by
        have n1 := I'.ab; have n2 := I'.ac; have n3 := I'.bc
        rintro p q (rfl | rfl | rfl) (rfl | rfl | rfl) hh <;> simp only [ha, hb, hc] at hh <;>
          first | rfl | exact absurd hh n1 | exact absurd hh n2 | exact absurd hh n3 | exact absurd hh.symm n1
                | exact absurd hh.symm n2 | exact absurd hh.symm n3
      refine (I'.adj h0 ?_ (φ x) fun h' => h3 (inj _ _ hs p.1 (h'.trans p.2.symm))).reachable
      rcases hs with rfl | rfl | rfl
      exacts [Or.inl ha, Or.inr (Or.inl hb), Or.inr (Or.inr hc)]
  -- paths go up
  have up : ∀ {x y : Q}, (fac a' b' c' col).Reachable x y → ∀ x', φ x' = x → ∃ y', φ y' = y ∧ F.Reachable x' y' := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact fun x' h => ⟨x', h, .refl _⟩
    | @cons x z y hadj _ ih =>
      intro x' hx
      obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff hadj
      obtain ⟨u, hu, rfl⟩ : ∃ u, (u = a ∨ u = b ∨ u = c) ∧ φ u = s := by
        rcases hs with rfl | rfl | rfl
        exacts [⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩, ⟨c, by simp, hc⟩]
      obtain ⟨y', h1, h2⟩ := ih (x' * u) (by rw [map_mul, hx])
      exact ⟨y', h1, (pull_adj I I' ha hb hc h0 hu (by rwa [hx])).trans h2⟩
  let π : W → V := Quot.lift (fun x => v (φ x)) fun x y h => down h
  have pmk : ∀ x, π (F.connectedComponentMk x) = v (φ x) := fun _ => rfl
  have hπ : ∀ w w', π w = π w' ↔ ∃ n : φ.ker, n • w' = w := by
    rintro ⟨x⟩ ⟨y⟩
    change v (φ x) = v (φ y) ↔ ∃ n : φ.ker, F.connectedComponentMk (n.1 * y) = F.connectedComponentMk x
    constructor
    · intro h
      obtain ⟨z, h1, h2⟩ := up ((hv _ _).1 h) x rfl
      refine ⟨⟨z * y⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, h1, mul_inv_cancel]⟩, ?_⟩
      rw [inv_mul_cancel_right]
      exact SimpleGraph.ConnectedComponent.sound h2.symm
    · rintro ⟨n, h⟩
      have h1 := down (SimpleGraph.ConnectedComponent.exact h)
      rw [map_mul, MonoidHom.mem_ker.1 n.2, one_mul] at h1
      exact h1.symm
  have hsu : Function.Surjective π := fun p => by
    obtain ⟨q, rfl⟩ := hsurj p
    obtain ⟨x, rfl⟩ := hφ q
    exact ⟨F.connectedComponentMk x, rfl⟩
  have ht : 0 < t := by obtain ⟨s, hs⟩ := hodd; omega
  have oM : ∀ n : φ.ker, n ^ t = 1 := fun n => Subtype.ext (hexp n.1 n.2)
  have hstab : ∀ w : W, Nat.card (MulAction.stabilizer φ.ker w) = t := by
    rintro ⟨x⟩
    obtain ⟨w, hw⟩ : ∃ w : W, w = F.connectedComponentMk x := ⟨_, rfl⟩
    change Nat.card (MulAction.stabilizer φ.ker (show W from F.connectedComponentMk x)) = t
    change Nat.card (MulAction.stabilizer φ.ker (F.connectedComponentMk x : W)) = t
    rw [← hw]
    obtain ⟨n₀, hn₀, h1⟩ := cyc I hval inv (fun n hn x u hu h => by
      have h2 := congrArg φ h
      rw [map_mul, map_mul, MonoidHom.mem_ker.1 hn, one_mul, mul_eq_left] at h2
      rcases hu with rfl | rfl | rfl
      exacts [I'.a1 (ha ▸ h2), I'.b1 (hb ▸ h2), I'.c1 (hc ▸ h2)]) x
    obtain ⟨n, hn, h2, h3⟩ := hst x
    apply le_antisymm
    · have h4 : MulAction.stabilizer φ.ker w ≤ Subgroup.zpowers ⟨n₀, hn₀⟩ := by
        intro m hm
        rw [hw] at hm
        have h5 : F.Reachable (m.1 * x) x := SimpleGraph.ConnectedComponent.exact hm
        obtain ⟨k, hk⟩ := h1 m.1 m.2 h5.symm
        exact ⟨k, Subtype.ext (by simpa using hk)⟩
      refine (Subgroup.card_le_of_le h4).trans ?_
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd ht (orderOf_dvd_of_pow_eq_one (oM _))
    · have h4 : Subgroup.zpowers (⟨n, hn⟩ : φ.ker) ≤ MulAction.stabilizer φ.ker w := by
        rw [Subgroup.zpowers_le, hw]
        exact SimpleGraph.ConnectedComponent.sound h3.symm
      refine le_trans (le_of_eq ?_) (Subgroup.card_le_of_le h4)
      rw [Nat.card_zpowers, ← h2, ← Subgroup.orderOf_coe]
  -- a lift of every point of the quotient
  have hlift : ∃ l : Q → G, (∀ q, φ (l q) = q) ∧ l (φ f) = f := by
    choose l hl using hφ
    exact ⟨Function.update l (φ f) f, fun q => by
      by_cases h : q = φ f
      · subst h; simp
      · rw [Function.update_of_ne h, hl], by simp⟩
  obtain ⟨l, hl, hlf⟩ := hlift
  obtain ⟨T, t1, t2, t3⟩ := lift_all (M := φ.ker) (W := W) (V := V) (ι := Q) hπ hsu hK hstab ht
    (C₀ := fun e => F.connectedComponentMk (l e)) (C₁ := fun e => F.connectedComponentMk (l e * a))
    (C₂ := fun e => F.connectedComponentMk (l e * b * a)) hf
    (by
      intro R _ hR x y
      refine hS R (fun e he => ?_) x y
      have := hR e he
      simp only [pmk, map_mul, hl, ha, hb] at this
      exact this) hcd (α := ⟨α, hα⟩) (β := ⟨β, hβ⟩)
    (by rw [hlf]; exact SimpleGraph.ConnectedComponent.sound r0.symm)
    (by rw [hlf]; exact SimpleGraph.ConnectedComponent.sound r1.symm)
    (by rw [hlf]; exact SimpleGraph.ConnectedComponent.sound r2.symm) (oM _) (oM _)
    (fun n => by obtain ⟨i, j, h⟩ := hg n.1 n.2; exact ⟨i, j, Subtype.ext (by simpa using h)⟩) hodd
  have : Fintype W := Fintype.ofFinite _
  obtain ⟨col', h'⟩ := OverlapDense.done_of_tree (V := W) (v := F.connectedComponentMk)
    (S := T.image fun q => q.1.1 * l q.2) H I hval (fun w => w.exists_rep)
    (fun x y => SimpleGraph.ConnectedComponent.eq) (by
      intro e he x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 he
      have h1 : φ x ∈ hexagon a' b' q.2 := by
        have h2 : φ (q.1.1 * l q.2) = q.2 := by rw [map_mul, MonoidHom.mem_ker.1 q.1.2, one_mul, hl]
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hexagon, map_mul, ha, hb, hl, MonoidHom.mem_ker.1 q.1.2, one_mul, Set.mem_insert_iff,
            Set.mem_singleton_iff, true_or, or_true]
      have h2 := hfree _ (t2 q hq) _ h1
      unfold pull; rw [if_pos h2]) (by
      intro R hR
      refine t3 R fun q hq => ?_
      have := hR _ (Finset.mem_image_of_mem _ hq)
      rw [smk, smk, smk, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      exact this) (by
      have := Finset.card_image_le (s := T) (f := fun q => q.1.1 * l q.2)
      rw [Nat.card_eq_fintype_card] at t1
      omega)
  exact ⟨col', h'.valid, h'.one⟩

end ReflReduce
