import ReflReduce.Order
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement

/-! A tree of triples on the orbits of an abelian group lifts to a tree of triples, if the group has order `t²` with `t` odd,
all stabilisers have order `t`, and one triple has three different stabilisers. -/

namespace ReflReduce

open Classical MulAction

variable {M W V ι : Type*} [CommGroup M] [Finite M] [MulAction M W] [Finite W] [Finite V]
  {π : W → V} (hπ : ∀ w w', π w = π w' ↔ ∃ n : M, n • w' = w) (hsu : Function.Surjective π)
  {t : ℕ} (hM : Nat.card M = t * t) (hst : ∀ w : W, Nat.card (stabilizer M w) = t) (ht : 0 < t)
  {C₀ C₁ C₂ : ι → W}

include hπ hsu hM hst ht in
lemma card_W : Nat.card W = t * Nat.card V := by
  have : Fintype V := Fintype.ofFinite _
  have e : W ≃ Σ v : V, {w // π w = v} := (Equiv.sigmaFiberEquiv π).symm
  rw [Nat.card_congr e, Nat.card_sigma]
  have h : ∀ v : V, Nat.card {w // π w = v} = t := fun v => by
    obtain ⟨w, rfl⟩ := hsu v
    have h1 : {w' | π w' = π w} = orbit M w := by
      ext w'; rw [Set.mem_ofPred_eq, hπ]; rfl
    have h2 : Nat.card {w' // π w' = π w} = Nat.card (orbit M w) := by
      change Nat.card ({w' | π w' = π w} : Set W) = _
      rw [h1]
    have h3 := Nat.card_congr (orbitProdStabilizerEquivGroup M w)
    rw [Nat.card_prod, hst, hM] at h3
    rw [h2]; exact Nat.eq_of_mul_eq_mul_right ht h3
  simp [h, mul_comm]

/-- `R` respects the lifted triples in `T`. -/
def Rsp (C₀ C₁ C₂ : ι → W) (T : Finset (M × ι)) (R : Setoid W) : Prop :=
  ∀ q ∈ T, R (q.1 • C₀ q.2) (q.1 • C₁ q.2) ∧ R (q.1 • C₀ q.2) (q.1 • C₂ q.2)

include hπ hM hst ht in
lemma lift_step (U : Set V) (X₀ X₁ X₂ : W) (h0 : π X₀ ∈ U) :
    ∃ A : Finset M, A.card ≤ t ∧ ∀ R : Setoid W, (∀ n ∈ A, R (n • X₀) (n • X₁) ∧ R (n • X₀) (n • X₂)) →
      (∀ x y, π x ∈ U → π y ∈ U → R x y) →
      ∀ x y, π x ∈ U ∪ {π X₁, π X₂} → π y ∈ U ∪ {π X₁, π X₂} → R x y := by
  obtain ⟨A, h1, h2, h3⟩ := transversal (stabilizer M X₁) (stabilizer M X₂) (by rw [hst, hst])
  rw [hst, hM] at h1
  refine ⟨A, Nat.le_of_mul_le_mul_right h1 ht, fun R hA hU => ?_⟩
  have h0' : ∀ n : M, π (n • X₀) ∈ U := fun n => by
    rw [(hπ (n • X₀) X₀).2 ⟨n, rfl⟩]; exact h0
  have key : ∀ x, π x ∈ U ∪ {π X₁, π X₂} → R x X₀ := by
    rintro x (h | h | h)
    · exact hU _ _ h h0
    · obtain ⟨m, rfl⟩ := (hπ _ _).1 h
      obtain ⟨n, hn, hn'⟩ := h2 m
      have : m • X₁ = n • X₁ := by
        have h4 : (n⁻¹ * m) • X₁ = X₁ := hn'
        rw [mul_smul, inv_smul_eq_iff] at h4; exact h4
      rw [this]
      exact R.trans (R.symm (hA n hn).1) (hU _ _ (h0' n) h0)
    · obtain ⟨m, rfl⟩ := (hπ _ _).1 h
      obtain ⟨n, hn, hn'⟩ := h3 m
      have : m • X₂ = n • X₂ := by
        have h4 : (n⁻¹ * m) • X₂ = X₂ := hn'
        rw [mul_smul, inv_smul_eq_iff] at h4; exact h4
      rw [this]
      exact R.trans (R.symm (hA n hn).2) (hU _ _ (h0' n) h0)
  exact fun x y hx hy => R.trans (key x hx) (R.symm (key y hy))

include hπ hM hst ht in
lemma lift_tree : ∀ (n : ℕ) (S : Finset ι) (U : Set V), S.card = n → U.Nonempty →
    Jn (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) U S → Nat.card V = U.ncard + 2 * n →
    ∃ T : Finset (M × ι), T.card ≤ t * n ∧ (∀ q ∈ T, q.2 ∈ S) ∧ ∀ R : Setoid W, Rsp C₀ C₁ C₂ T R →
      (∀ x y, π x ∈ U → π y ∈ U → R x y) → ∀ x y, R x y := by
  intro n
  induction n with
  | zero =>
    intro S U _ _ _ hc
    refine ⟨∅, by simp, by simp, fun R _ h x y => ?_⟩
    have : U = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ]; omega)
    exact h x y (by rw [this]; trivial) (by rw [this]; trivial)
  | succ n ih =>
    intro S U hn hU hS hc
    obtain ⟨e, he, h1, h2, h3, h4⟩ := tree_step hn hU hS hc
    obtain ⟨T, t1, t2, t3⟩ := ih _ _ h2 (hU.mono Set.subset_union_left) h1 h3
    have main : ∃ A : Finset M, A.card ≤ t ∧ ∀ R : Setoid W,
        (∀ n ∈ A, R (n • C₀ e) (n • C₁ e) ∧ R (n • C₀ e) (n • C₂ e)) → (∀ x y, π x ∈ U → π y ∈ U → R x y) →
        ∀ x y, π x ∈ U ∪ cr3 (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) e →
          π y ∈ U ∪ cr3 (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) e → R x y := by
      have sub : ∀ X₀ X₁ X₂ : W, π X₀ ∈ U → cr3 (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) e ⊆
          {π X₀, π X₁, π X₂} → ∀ x, x ∈ U ∪ cr3 (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) e →
          x ∈ U ∪ {π X₁, π X₂} := by
        rintro X₀ X₁ X₂ h0 hs x (h | h)
        · exact Or.inl h
        · rcases hs h with h | h
          · exact Or.inl (by rw [h]; exact h0)
          · exact Or.inr h
      rcases h4 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · obtain ⟨A, a1, a2⟩ := lift_step hπ hM hst ht U (C₀ e) (C₁ e) (C₂ e) h
        refine ⟨A, a1, fun R r1 r2 x y hx hy => a2 R r1 r2 x y (sub _ _ _ h ?_ _ hx) (sub _ _ _ h ?_ _ hy)⟩ <;>
          exact subset_rfl
      · obtain ⟨A, a1, a2⟩ := lift_step hπ hM hst ht U (C₁ e) (C₀ e) (C₂ e) h
        have s : cr3 (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) e ⊆
          {π (C₁ e), π (C₀ e), π (C₂ e)} := cr3_sub (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        exact ⟨A, a1, fun R r1 r2 x y hx hy => a2 R (fun n hn => ⟨R.symm (r1 n hn).1,
          R.trans (R.symm (r1 n hn).1) (r1 n hn).2⟩) r2 x y (sub _ _ _ h s _ hx) (sub _ _ _ h s _ hy)⟩
      · obtain ⟨A, a1, a2⟩ := lift_step hπ hM hst ht U (C₂ e) (C₀ e) (C₁ e) h
        have s : cr3 (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) e ⊆
          {π (C₂ e), π (C₀ e), π (C₁ e)} := cr3_sub (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
        exact ⟨A, a1, fun R r1 r2 x y hx hy => a2 R (fun n hn => ⟨R.symm (r1 n hn).2,
          R.trans (R.symm (r1 n hn).2) (r1 n hn).1⟩) r2 x y (sub _ _ _ h s _ hx) (sub _ _ _ h s _ hy)⟩
    obtain ⟨A, a1, a2⟩ := main
    refine ⟨A.image (fun n => (n, e)) ∪ T, ?_, ?_, fun R hR h => t3 R (fun q hq => hR q (Finset.mem_union_right _ hq))
      (a2 R (fun n hn => hR (n, e) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))) h)⟩
    · refine (Finset.card_union_le _ _).trans ?_
      have : (A.image (fun n => (n, e))).card ≤ A.card := Finset.card_image_le
      nlinarith
    · intro q hq
      rcases Finset.mem_union.1 hq with h | h
      · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h; exact he
      · exact Finset.mem_of_mem_erase (t2 q h)

/-- **The rainbow triple**: `(3t − 1)/2` lifts of a triple with three different stabilisers join its `3t` corners. -/
lemma rainbow {X₀ X₁ X₂ : W} {α β : M} (hα : α • X₀ = X₀) (hβ : β • X₁ = X₁) (hγ : (α * β⁻¹) • X₂ = X₂)
    (hαt : α ^ t = 1) (hβt : β ^ t = 1) (hg : ∀ n : M, ∃ i j : ℕ, n = α ^ i * β ^ j) {s : ℕ} (hs : t = 2 * s + 1) :
    ∃ A : Finset M, 2 * A.card + 1 ≤ 3 * t ∧ ∀ R : Setoid W,
      (∀ n ∈ A, R (n • X₀) (n • X₁) ∧ R (n • X₀) (n • X₂)) →
      ∀ n : M, R (n • X₀) X₀ ∧ R (n • X₁) X₀ ∧ R (n • X₂) X₀ := by
  have pw : ∀ (g : M) (x : W) (i : ℕ), g • x = x → g ^ i • x = x := fun g x i h => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_smul, h, ih]
  have e0 : ∀ i j : ℕ, (α ^ i * β ^ j) • X₀ = β ^ j • X₀ := fun i j => by
    rw [mul_comm, mul_smul, pw α X₀ i hα]
  have e1 : ∀ i j : ℕ, (α ^ i * β ^ j) • X₁ = α ^ i • X₁ := fun i j => by rw [mul_smul, pw β X₁ j hβ]
  have e2 : ∀ i j : ℕ, (α ^ i * β ^ j) • X₂ = β ^ (i + j) • X₂ := fun i j => by
    have : α ^ i * β ^ j = β ^ (i + j) * (α * β⁻¹) ^ i := by
      rw [mul_pow, pow_add, inv_pow, mul_comm (α ^ i) (β ^ i)⁻¹, mul_mul_mul_comm, mul_inv_cancel, one_mul, mul_comm]
    rw [this, mul_smul, pw _ X₂ i hγ]
  refine ⟨(Finset.range t).image (fun i => α ^ i * β ^ i) ∪ (Finset.range s).image (fun l => α ^ (2 * l) * β ^ (2 * l + 2)),
    ?_, fun R hR => ?_⟩
  · have h1 := Finset.card_union_le ((Finset.range t).image (fun i => α ^ i * β ^ i))
      ((Finset.range s).image (fun l => α ^ (2 * l) * β ^ (2 * l + 2)))
    have h2 : ((Finset.range t).image (fun i => α ^ i * β ^ i)).card ≤ t := by
      simpa using Finset.card_image_le (s := Finset.range t) (f := fun i => α ^ i * β ^ i)
    have h3 : ((Finset.range s).image (fun l => α ^ (2 * l) * β ^ (2 * l + 2))).card ≤ s := by
      simpa using Finset.card_image_le (s := Finset.range s) (f := fun l => α ^ (2 * l) * β ^ (2 * l + 2))
    omega
  have d1 : ∀ i < t, R (β ^ i • X₀) (α ^ i • X₁) ∧ R (β ^ i • X₀) (β ^ (i + i) • X₂) := fun i hi => by
    have := hR _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi)))
    rwa [e0, e1, e2] at this
  have d2 : ∀ l < s, R (β ^ (2 * l + 2) • X₀) (α ^ (2 * l) • X₁) ∧
      R (β ^ (2 * l + 2) • X₀) (β ^ (2 * l + (2 * l + 2)) • X₂) := fun l hl => by
    have := hR _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hl)))
    rwa [e0, e1, e2] at this
  have ev : ∀ l ≤ s, R (β ^ (2 * l) • X₀) X₀ := by
    intro l
    induction l with
    | zero => intro _; simpa using R.refl X₀
    | succ l ih =>
      intro hl
      exact R.trans (d2 l (by omega)).1 (R.trans (R.symm (d1 (2 * l) (by omega)).1) (ih (by omega)))
  have al : ∀ i < t, R (β ^ i • X₀) X₀ := by
    intro i hi
    rcases Nat.even_or_odd' i with ⟨l, rfl | rfl⟩
    · exact ev l (by omega)
    · have h1 := (d1 (2 * l + 1) hi).2
      have h2 := (d2 l (by omega)).2
      rw [show 2 * l + 1 + (2 * l + 1) = 2 * l + (2 * l + 2) by ring] at h1
      exact R.trans h1 (R.trans (R.symm h2) (ev (l + 1) (by omega)))
  have ht0 : 0 < t := by omega
  have mα : ∀ i, α ^ i = α ^ (i % t) := fun i => pow_eq_pow_mod i hαt
  have mβ : ∀ i, β ^ i = β ^ (i % t) := fun i => pow_eq_pow_mod i hβt
  intro n
  obtain ⟨i, j, rfl⟩ := hg n
  rw [e0, e1, e2]
  refine ⟨?_, ?_, ?_⟩
  · rw [mβ]; exact al _ (Nat.mod_lt _ ht0)
  · rw [mα]; exact R.trans (R.symm (d1 _ (Nat.mod_lt _ ht0)).1) (al _ (Nat.mod_lt _ ht0))
  · obtain ⟨m, hm⟩ : ∃ m, m = (i + j) % t := ⟨_, rfl⟩
    have hm' : m < t := by rw [hm]; exact Nat.mod_lt _ ht0
    rw [mβ, ← hm]
    rcases Nat.even_or_odd' m with ⟨l, rfl | rfl⟩
    · have := d1 l (by omega)
      rw [← two_mul] at this
      exact R.trans (R.symm this.2) (al _ (by omega))
    · have := d1 (l + s + 1) (by omega)
      rw [show l + s + 1 + (l + s + 1) = (2 * l + 1) + t by omega, pow_add β _ t, hβt, mul_one] at this
      exact R.trans (R.symm this.2) (al _ (by omega))

include hπ hsu hM hst ht in
/-- **The lifted tree.** -/
theorem lift_all {S : Finset ι} {f : ι} (hf : f ∈ S)
    (hS : Jn (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) ∅ S) (hc : Nat.card V = 2 * S.card + 1)
    {α β : M} (hα : α • C₀ f = C₀ f) (hβ : β • C₁ f = C₁ f) (hγ : (α * β⁻¹) • C₂ f = C₂ f)
    (hαt : α ^ t = 1) (hβt : β ^ t = 1) (hg : ∀ n : M, ∃ i j : ℕ, n = α ^ i * β ^ j) (hodd : Odd t) :
    ∃ T : Finset (M × ι), 2 * T.card + 1 ≤ Nat.card W ∧ (∀ q ∈ T, q.2 ∈ S) ∧
      ∀ R : Setoid W, Rsp C₀ C₁ C₂ T R → ∀ x y, R x y := by
  obtain ⟨s, hs⟩ := hodd
  set c3 := cr3 (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) f with hc3
  have pos : 0 < S.card := Finset.card_pos.2 ⟨f, hf⟩
  have k1 : (S.erase f).card = S.card - 1 := Finset.card_erase_of_mem hf
  have j1 : Jn (fun e => π (C₀ e)) (fun e => π (C₁ e)) (fun e => π (C₂ e)) c3 (S.erase f) := by
    intro R h1 h2
    refine hS R (fun x hx => hx.elim) fun e he => ?_
    by_cases h : e = f
    · subst h; exact cr3_rel.2 h1
    · exact h2 e (Finset.mem_erase.2 ⟨h, he⟩)
  have ne : c3.Nonempty := ⟨_, Or.inl rfl⟩
  have k2 := card_le _ _ _ k1 ne j1
  have k3 : c3.ncard ≤ 3 := cr3_card f
  obtain ⟨T, t1, t2, t3⟩ := lift_tree hπ hM hst ht (S.card - 1) (S.erase f) c3 k1 ne j1 (by omega)
  obtain ⟨A, a1, a2⟩ := rainbow hα hβ hγ hαt hβt hg hs
  refine ⟨A.image (fun n => (n, f)) ∪ T, ?_, ?_, fun R hR => t3 R (fun q hq => hR q (Finset.mem_union_right _ hq)) ?_⟩
  · rw [card_W hπ hsu hM hst ht, hc]
    have h1 := Finset.card_union_le (A.image (fun n => (n, f))) T
    have h2 : (A.image (fun n => (n, f))).card ≤ A.card := Finset.card_image_le
    obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
    rw [hk] at t1 ⊢
    rw [Nat.add_sub_cancel] at t1
    nlinarith
  · intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h; exact hf
    · exact Finset.mem_of_mem_erase (t2 q h)
  · have a3 := a2 R fun n hn => hR (n, f) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))
    have key : ∀ x, π x ∈ c3 → R x (C₀ f) := by
      rintro x (h | h | h)
      all_goals obtain ⟨n, rfl⟩ := (hπ _ _).1 h
      exacts [(a3 n).1, (a3 n).2.1, (a3 n).2.2]
    exact fun x y hx hy => R.trans (key x hx) (R.symm (key y hy))

end ReflReduce
