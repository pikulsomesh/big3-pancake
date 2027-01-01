import PairLine.Sign
import Mathlib.Combinatorics.Colex

/-! Matchings of a graph with parallel edges, given by darts: `π q` is the start of the dart `q` and `ι q` is the
reversed dart. A matching that misses `t` is a function `m` that gives every other point its dart.
Matchings are chosen with the least weight for a generic weight, so that two of them differ in one ring only. -/

namespace PairLine

open Classical Equiv

variable {X Q : Type*} [Fintype X] [Fintype Q] {ι : Q → Q} {π : Q → X}

/-- The other end of the matching edge. -/
def mate (ι : Q → Q) (π : Q → X) (m : X → Option Q) (x : X) : X := (m x).elim x fun q => π (ι q)

/-- `m` is a matching that misses only `t`. -/
structure Miss (ι : Q → Q) (π : Q → X) (t : X) (m : X → Option Q) : Prop where
  none_iff : ∀ x, m x = none ↔ x = t
  start : ∀ x q, m x = some q → π q = x
  back : ∀ x q, m x = some q → m (π (ι q)) = some (ι q)

/-- The rest of the graph. -/
structure Darts (ι : Q → Q) (π : Q → X) : Prop where
  inv : ∀ q, ι (ι q) = q
  ne : ∀ q, π (ι q) ≠ π q

section
variable (D : Darts ι π) {t t' : X} {m m' : X → Option Q}
include D

lemma mate_some {x : X} {q : Q} (h : m x = some q) : mate ι π m x = π (ι q) := by simp [mate, h]

lemma ex_dart (hm : Miss ι π t m) {x : X} (h : x ≠ t) : ∃ q, m x = some q :=
  Option.ne_none_iff_exists'.1 fun h' => h ((hm.none_iff x).1 h')

lemma mate_t (hm : Miss ι π t m) : mate ι π m t = t := by simp [mate, (hm.none_iff t).2 rfl]

lemma mate_mate (hm : Miss ι π t m) (x : X) : mate ι π m (mate ι π m x) = x := by
  by_cases h : x = t
  · rw [h, mate_t D hm, mate_t D hm]
  · obtain ⟨q, hq⟩ := ex_dart D hm h
    rw [mate_some D hq, mate_some D (hm.back _ _ hq), D.inv, hm.start _ _ hq]

lemma mate_eq (hm : Miss ι π t m) {x : X} (h : mate ι π m x = x) : x = t := by
  by_contra h'
  obtain ⟨q, hq⟩ := ex_dart D hm h'
  rw [mate_some D hq] at h
  exact D.ne q (by rw [h, hm.start _ _ hq])

/-- Exchange on a set that both matchings map to itself. -/
lemma splice (hm : Miss ι π t m) (hm' : Miss ι π t' m') {K : Set X} (K1 : ∀ x ∈ K, mate ι π m x ∈ K)
    (K2 : ∀ x ∈ K, mate ι π m' x ∈ K) (k1 : t ∉ K) (k2 : t' ∉ K) :
    Miss ι π t fun x => if x ∈ K then m' x else m x := by
  refine ⟨fun x => ?_, fun x q h => ?_, fun x q h => ?_⟩
  · by_cases h : x ∈ K
    · simp only [h, ite_true]; rw [hm'.none_iff]
      exact ⟨fun h' => absurd h (h' ▸ k2), fun h' => absurd h (h' ▸ k1)⟩
    · simp only [h, ite_false]; exact hm.none_iff x
  · by_cases h' : x ∈ K
    · simp only [h', ite_true] at h; exact hm'.start _ _ h
    · simp only [h', ite_false] at h; exact hm.start _ _ h
  · by_cases h' : x ∈ K
    · simp only [h', ite_true] at h
      have : π (ι q) ∈ K := by rw [← mate_some D h]; exact K2 x h'
      simp only [this, ite_true]; exact hm'.back _ _ h
    · simp only [h', ite_false] at h
      have : π (ι q) ∉ K := fun h2 => h' (by
        have := K1 _ h2
        rwa [← mate_some D h, mate_mate D hm] at this)
      simp only [this, ite_false]; exact hm.back _ _ h

end

/-- A generic weight. -/
noncomputable def wt (m : X → Option Q) : ℕ :=
  ∑ x, ∑ q : Q, if m x = some q then 2 ^ (Fintype.equivFin Q q : ℕ) else 0

lemma wt_splice (m m' : X → Option Q) (K : Set X) :
    wt (fun x => if x ∈ K then m' x else m x) + ∑ x with x ∈ K, (∑ q : Q, if m x = some q then
      2 ^ (Fintype.equivFin Q q : ℕ) else 0) =
    wt m + ∑ x with x ∈ K, (∑ q : Q, if m' x = some q then 2 ^ (Fintype.equivFin Q q : ℕ) else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter, wt, wt, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ K <;> simp [h, add_comm]

lemma sum_wt {t : X} {m : X → Option Q} (hm : Miss ι π t m) (K : Set X) :
    ∑ x with x ∈ K, (∑ q : Q, if m x = some q then 2 ^ (Fintype.equivFin Q q : ℕ) else 0) =
      ∑ i ∈ (Finset.univ.filter fun q => π q ∈ K ∧ m (π q) = some q).image
        (fun q => (Fintype.equivFin Q q : ℕ)), 2 ^ i := by
  rw [Finset.sum_comm, Finset.sum_image (fun q _ q' _ h => (Fintype.equivFin Q).injective (Fin.ext h)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : π q ∈ K ∧ m (π q) = some q
  · rw [ite_eq_left h, Finset.sum_eq_single (π q), ite_eq_left h.2]
    · intro x _ hx; rw [ite_eq_right]; exact fun h' => hx (hm.start _ _ h').symm
    · intro h'; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩) h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x hx => ite_eq_right fun h' => h ?_
    rw [hm.start _ _ h']; exact ⟨(Finset.mem_filter.1 hx).2, h'⟩

/-- Two matchings that cannot be made lighter by an exchange on `K` agree on `K`. -/
lemma agree {t t' : X} {m m' : X → Option Q} (hm : Miss ι π t m) (hm' : Miss ι π t' m') {K : Set X}
    (k1 : t ∉ K) (h1 : wt m ≤ wt fun x => if x ∈ K then m' x else m x)
    (h2 : wt m' ≤ wt fun x => if x ∈ K then m x else m' x) : ∀ x ∈ K, m x = m' x := by
  have e1 := wt_splice m m' K
  have e2 := wt_splice m' m K
  have e : ∑ x with x ∈ K, (∑ q : Q, if m x = some q then 2 ^ (Fintype.equivFin Q q : ℕ) else 0) =
      ∑ x with x ∈ K, (∑ q : Q, if m' x = some q then 2 ^ (Fintype.equivFin Q q : ℕ) else 0) := by omega
  rw [sum_wt hm, sum_wt hm'] at e
  have := Finset.geomSum_injective le_rfl e
  intro x hx
  obtain ⟨q, hq⟩ : ∃ q, m x = some q :=
    Option.ne_none_iff_exists'.1 fun h' => k1 ((hm.none_iff x).1 h' ▸ hx)
  have hs := hm.start _ _ hq
  have h3 : (Fintype.equivFin Q q : ℕ) ∈ (Finset.univ.filter fun q => π q ∈ K ∧ m (π q) = some q).image
      (fun q => (Fintype.equivFin Q q : ℕ)) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hs]; exact ⟨hx, hq⟩⟩)
  rw [this, Finset.mem_image] at h3
  obtain ⟨q', h4, h5⟩ := h3
  have := (Fintype.equivFin Q).injective (Fin.ext h5)
  subst this
  rw [hq, ← hs, (Finset.mem_filter.1 h4).2.2]

lemma exists_light (C : (X → Option Q) → Prop) (h : ∃ m, C m) : ∃ m, C m ∧ ∀ m', C m' → wt m ≤ wt m' := by
  obtain ⟨m, h1, h2⟩ := Set.exists_min_image {m | C m} wt (Set.toFinite _) h
  exact ⟨m, h1, h2⟩

/-- An even ring of points through `v`. The matching `m` maps it to itself, and `t` is not on it. The ring
leaves `v` through the dart `q` and comes back through the dart `q'` at `v`. -/
structure EvenRing (ι : Q → Q) (π : Q → X) (θ : Q → ZMod 2) (t v : X) (q q' : Q) (m : X → Option Q)
    (N : ℕ) (u : ℕ → X) (d : ℕ → Q) : Prop where
  two : 2 ≤ N
  ev : N % 2 = 0
  u0 : u 0 = v
  d0 : d 0 = q
  dN : ι (d (N - 1)) = q'
  st : ∀ i, i < N → π (d i) = u i
  nx : ∀ i, i + 1 < N → π (ι (d i)) = u (i + 1)
  inj : ∀ i j, i < N → j < N → u i = u j → i = j
  out : ∀ i, i < N → u i ≠ t
  pres : ∀ i, i < N → ∃ j, j < N ∧ mate ι π m (u i) = u j
  odd : ∑ i ∈ Finset.range N, θ (d i) = 1

/-- Two light matchings that miss `t` and differ at `v`, as a signed permutation. -/
theorem pair (D : Darts ι π) (θ : Q → ZMod 2) (hθ : ∀ q, θ (ι q) = θ q + 1) {t v : X} (vt : v ≠ t)
    {m m' : X → Option Q} (hm : Miss ι π t m) (hm' : Miss ι π t m') {q q' : Q} (hq : m v = some q)
    (hq' : m' v = some q') (hqq : q ≠ q')
    (l1 : ∀ n, Miss ι π t n → n v = some q → wt m ≤ wt n)
    (l2 : ∀ n, Miss ι π t n → n v = some q' → wt m' ≤ wt n) :
    ∃ (p : Perm X) (e : X → ZMod 2), Perm.sign p = -1 ∧ p t = t ∧ e t = 0 ∧
      (∀ x, p (mate ι π m x) = mate ι π m' (p x)) ∧
      (∀ x, e (mate ι π m x) + (m x).elim 0 θ = (m' (p x)).elim 0 θ + e x) ∧
      (∑ x, e x = 0 ∨ ∃ N u d, EvenRing ι π θ t v q q' m N u d) := by
  set M := mate ι π m with hM
  set M' := mate ι π m' with hM'
  have MM : ∀ x, M (M x) = x := mate_mate D hm
  have MM' : ∀ x, M' (M' x) = x := mate_mate D hm'
  have Mt : M t = t := mate_t D hm
  have Mt' : M' t = t := mate_t D hm'
  let μ : Perm X := ⟨M, M, MM, MM⟩
  let μ' : Perm X := ⟨M', M', MM', MM'⟩
  set σ := μ' * μ with hσ
  have σx : ∀ x, σ x = M' (M x) := fun x => rfl
  have μμ : μ * μ = 1 := by ext x; exact MM x
  have μμ' : μ' * μ' = 1 := by ext x; exact MM' x
  have cj : ∀ (i : ℤ) x, M ((σ ^ i) x) = (σ ^ (-i)) (M x) := fun i x => by
    have h1 : μ * σ * μ⁻¹ = σ⁻¹ := by
      rw [hσ, mul_inv_rev, inv_eq_of_mul_eq_one_left μμ, inv_eq_of_mul_eq_one_left μμ']
      rw [mul_assoc, mul_assoc, μμ, mul_one]
    have h2 : μ * σ ^ i = σ ^ (-i) * μ := by
      rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, h1, inv_zpow, zpow_neg]
    exact congrArg (fun f : Perm X => f x) h2
  have add : ∀ (i j : ℤ) x, (σ ^ i) ((σ ^ j) x) = (σ ^ (i + j)) x := fun i j x => by
    rw [zpow_add, Perm.mul_apply]
  let A : X → Prop := fun x => ∃ i : ℤ, (σ ^ i) v = x
  let B : X → Prop := fun x => A (M x)
  have σt : ∀ i : ℤ, (σ ^ i) t = t := fun i =>
    Perm.zpow_apply_eq_self_of_apply_eq_self (by rw [σx, Mt, Mt']) i
  have tA : ¬ A t := by
    rintro ⟨i, h⟩
    exact vt ((σ ^ i).injective (by rw [h, σt]))
  have Av : A v := ⟨0, by simp⟩
  have Aσ : ∀ (i : ℤ) x, A x → A ((σ ^ i) x) := by
    rintro i x ⟨j, rfl⟩; exact ⟨i + j, (add _ _ _).symm⟩
  have AB : ∀ x, A x → ¬ B x := by
    rintro x ⟨i, hi⟩ ⟨j, hj⟩
    have e : M x = (σ ^ (j - i)) x := by rw [← hj, ← hi, add]; congr 2; ring
    obtain ⟨l, hl | hl⟩ := Int.even_or_odd' (j - i)
    · have h1 : M ((σ ^ l) x) = (σ ^ l) x := by rw [cj, e, add, hl]; congr 2; ring
      exact tA (mate_eq D hm h1 ▸ Aσ l x ⟨i, hi⟩)
    · have h0 : ∀ y, M' y = σ (M y) := fun y => by rw [σx, MM]
      have h1 : M' ((σ ^ (l + 1)) x) = (σ ^ (l + 1)) x := by
        rw [h0, cj, e, add, hl]
        have := add 1 (-(l + 1) + (2 * l + 1)) x
        rw [zpow_one] at this
        rw [this]; congr 2; ring
      exact tA (mate_eq D hm' h1 ▸ Aσ (l + 1) x ⟨i, hi⟩)
  have A1 : ∀ x, A x → B (M x) := fun x h => by change A _; rwa [MM]
  have A2 : ∀ x, A x → B (M' x) := fun x h => by
    have := Aσ (-1) x h
    have e : (σ ^ (-1 : ℤ)) x = M (M' x) := by
      rw [zpow_neg_one, Perm.inv_eq_iff_eq, σx, MM, MM']
    rwa [e] at this
  have B1 : ∀ x, B x → A (M x) := fun x h => h
  have B2 : ∀ x, B x → A (M' x) := fun x h => by
    have := Aσ 1 _ h
    rwa [zpow_one, σx, MM] at this
  have tB : ¬ B t := by change ¬ A (M t); rwa [Mt]
  -- outside the ring the matchings agree
  let K : Set X := {x | ¬ A x ∧ ¬ B x ∧ x ≠ t}
  have K1 : ∀ x ∈ K, M x ∈ K := fun x ⟨h1, h2, h3⟩ =>
    ⟨h2, fun h => h1 (by have := B1 _ h; rwa [MM] at this), fun h => h3 (by rw [← MM x, h, Mt])⟩
  have K2 : ∀ x ∈ K, M' x ∈ K := fun x ⟨h1, h2, h3⟩ =>
    ⟨fun h => h2 (by have := A2 _ h; rwa [MM'] at this), fun h => h1 (by have := B2 _ h; rwa [MM'] at this),
      fun h => h3 (by rw [← MM' x, h, Mt'])⟩
  have tK : t ∉ K := fun h => h.2.2 rfl
  have vK : v ∉ K := fun h => h.1 Av
  have ag : ∀ x ∈ K, m x = m' x := agree hm hm' tK
    (l1 _ (splice D hm hm' K1 K2 tK tK) (by simp only [vK, ite_false]; exact hq))
    (l2 _ (splice D hm' hm K2 K1 tK tK) (by simp only [vK, ite_false]; exact hq'))
  have ag' : ∀ x, ¬ A x → ¬ B x → m x = m' x := fun x h1 h2 => by
    by_cases h : x = t
    · rw [(hm.none_iff x).2 h, (hm'.none_iff x).2 h]
    · exact ag x ⟨h1, h2, h⟩
  have agM : ∀ x, ¬ A x → ¬ B x → M x = M' x := fun x h1 h2 => by
    simp only [hM, hM', mate, ag' x h1 h2]
  -- one step along the ring
  let p : Perm X :=
    { toFun := fun x => if A x then M x else if B x then M' x else x
      invFun := fun x => if A x then M' x else if B x then M x else x
      left_inv := fun x => by
        by_cases h1 : A x
        · have h3 : ¬ A (M x) := fun h => AB _ h (A1 _ h1)
          simp only [h1, ite_true, h3, ite_false, A1 _ h1, MM]
        by_cases h2 : B x
        · simp only [h1, ite_false, h2, ite_true, B2 _ h2, MM']
        · simp only [h1, h2, ite_false]
      right_inv := fun x => by
        by_cases h1 : A x
        · have h3 : ¬ A (M' x) := fun h => AB _ h (A2 _ h1)
          simp only [h1, ite_true, h3, ite_false, A2 _ h1, MM']
        by_cases h2 : B x
        · simp only [h1, ite_false, h2, ite_true, B1 _ h2, MM]
        · simp only [h1, h2, ite_false] }
  have pA : ∀ x, A x → p x = M x := fun x h => by change ite _ _ _ = _; rw [ite_eq_left h]
  have pB : ∀ x, B x → p x = M' x := fun x h => by
    change ite _ _ (ite _ _ _) = _; rw [ite_eq_right fun h' => AB _ h' h, ite_eq_left h]
  have pn : ∀ x, ¬ A x → ¬ B x → p x = x := fun x h h' => by
    change ite _ _ (ite _ _ _) = _; rw [ite_eq_right h, ite_eq_right h']
  let e : X → ZMod 2 := fun x => if A x then (m x).elim 0 θ else if B x then (m' x).elim 0 θ else 0
  have eA : ∀ x, A x → e x = (m x).elim 0 θ := fun x h => ite_eq_left h
  have eB : ∀ x, B x → e x = (m' x).elim 0 θ := fun x h => by
    change ite _ _ (ite _ _ _) = _; rw [ite_eq_right fun h' => AB _ h' h, ite_eq_left h]
  have en : ∀ x, ¬ A x → ¬ B x → e x = 0 := fun x h h' => by
    change ite _ _ (ite _ _ _) = _; rw [ite_eq_right h, ite_eq_right h']
  have flip : ∀ {n : X → Option Q}, Miss ι π t n → ∀ x, x ≠ t →
      (n (mate ι π n x)).elim 0 θ + (n x).elim 0 θ = 1 := by
    intro n hn x hx
    obtain ⟨r, hr⟩ := ex_dart D hn hx
    rw [mate_some D hr, hn.back _ _ hr, hr]
    simp only [Option.elim]
    rw [hθ]; generalize θ r = s; revert s; decide
  have At : ∀ x, A x → x ≠ t := fun x h h' => tA (h' ▸ h)
  have Bt : ∀ x, B x → x ≠ t := fun x h h' => tB (h' ▸ h)
  -- the cycle
  have same : ∀ x, A x → p.SameCycle v x := by
    rintro x ⟨i, rfl⟩
    have step : ∀ y, A y → p.SameCycle y (σ y) := fun y hy => ⟨2, by
      rw [zpow_two, Perm.mul_apply, pA y hy, pB _ (A1 y hy)]; rfl⟩
    induction i using Int.induction_on with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      refine ih.trans ?_
      have := step _ (Aσ i v Av)
      rwa [show σ ((σ ^ (i : ℤ)) v) = (σ ^ ((i : ℤ) + 1)) v by rw [add_comm, ← add, zpow_one]] at this
    | pred i ih =>
      refine ih.trans ?_
      have := step _ (Aσ (-i - 1) v Av)
      rw [show σ ((σ ^ (-(i : ℤ) - 1)) v) = (σ ^ (-(i : ℤ))) v by
        have := add 1 (-i - 1) v
        rw [zpow_one] at this; rw [this]; congr 2; ring] at this
      exact this.symm
  have same' : ∀ x, B x → p.SameCycle v x := fun x h => (same _ h).trans ⟨1, by rw [zpow_one, pA _ h, MM]⟩
  have supp : ∀ x, x ∈ p.support ↔ A x ∨ B x := by
    intro x
    rw [Perm.mem_support]
    constructor
    · intro h; by_contra h'; rw [not_or] at h'; exact h (pn x h'.1 h'.2)
    · rintro (h | h) h'
      · rw [pA x h] at h'; exact At x h (mate_eq D hm h')
      · rw [pB x h] at h'; exact Bt x h (mate_eq D hm' h')
  have cyc : p.IsCycle := ⟨v, Perm.mem_support.1 ((supp v).2 (Or.inl Av)), fun x hx => by
    rcases (supp x).1 (Perm.mem_support.2 hx) with h | h
    exacts [same x h, same' x h]⟩
  have card : Even p.support.card := by
    have h1 : p.support = (Finset.univ.filter A) ∪ (Finset.univ.filter A).image M := by
      ext x
      rw [supp, Finset.mem_union, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine or_congr Iff.rfl ⟨fun h => ⟨M x, h, MM x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩; exact A1 y hy
    rw [h1, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (show Function.Injective M from μ.injective)]
    · exact ⟨_, rfl⟩
    · rw [Finset.disjoint_left]
      intro x h2 h3
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h3
      exact AB _ (Finset.mem_filter.1 h2).2 (A1 y (Finset.mem_filter.1 hy).2)
  refine ⟨p, e, by rw [cyc.sign, card.neg_one_pow], pn t tA tB, en t tA tB, fun x => ?_, fun x => ?_, ?_⟩
  · by_cases h1 : A x
    · rw [pB _ (A1 x h1), pA _ h1]
    by_cases h2 : B x
    · rw [pA _ (B1 x h2), pB _ h2, MM, MM']
    · rw [pn x h1 h2, ← agM x h1 h2]
      exact pn _ h2 fun h => h1 (by have := B1 _ h; rwa [MM] at this)
  · by_cases h1 : A x
    · rw [eB _ (A1 x h1), pA _ h1, eA _ h1]
    by_cases h2 : B x
    · rw [eA _ (B1 x h2), pB _ h2, eB _ h2, flip hm x (Bt x h2), flip hm' x (Bt x h2)]
    · rw [pn x h1 h2, en x h1 h2, ag' x h1 h2,
        en _ h2 fun h => h1 (by have := B1 _ h; rwa [MM] at this), zero_add, add_zero]
  -- the ring
  by_cases h0 : ∑ x, e x = 0
  · exact Or.inl h0
  right
  have h1 : ∑ x, e x = 1 := by
    generalize ∑ x, e x = s at h0; revert s; decide
  set N := orderOf p with hN
  have N0 : 0 < N := orderOf_pos p
  have Nc : N = p.support.card := cyc.orderOf
  let u : ℕ → X := fun i => (p ^ i) v
  have usu : ∀ i, u (i + 1) = p (u i) := fun i => by simp only [u, pow_succ', Perm.mul_apply]
  have uAB : ∀ i, (i % 2 = 0 → A (u i)) ∧ (i % 2 = 1 → B (u i)) := by
    intro i
    induction i with
    | zero => exact ⟨fun _ => by simpa [u] using Av, fun h => by omega⟩
    | succ i ih =>
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [usu]
      · have := ih.2 (by omega); rw [pB _ this]; exact B2 _ this
      · have := ih.1 (by omega); rw [pA _ this]; exact A1 _ this
  have uor : ∀ i, A (u i) ∨ B (u i) := fun i => by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    exacts [Or.inl ((uAB i).1 h), Or.inr ((uAB i).2 h)]
  have uinj : ∀ i j, i < N → j < N → u i = u j → i = j := by
    have key : ∀ i j, i ≤ j → j < N → u i = u j → i = j := by
      intro i j hij hj h
      have h2 : (p ^ (j - i)) v = v := by
        apply (p ^ i).injective
        rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]; exact h.symm
      have h3 : p ^ (j - i) = 1 := cyc.pow_eq_one_iff.2 ⟨v, Perm.mem_support.1 ((supp v).2 (Or.inl Av)), h2⟩
      have := orderOf_dvd_of_pow_eq_one h3
      by_contra h4
      have := Nat.le_of_dvd (by omega) this
      omega
    intro i j hi hj h
    rcases le_total i j with h' | h'
    exacts [key i j h' hj h, (key j i h' hi h.symm).symm]
  have uN : u N = v := by simp [u, hN, pow_orderOf_eq_one]
  have usur : ∀ x, A x ∨ B x → ∃ i, i < N ∧ u i = x := by
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (p ^ i) v = x := (hx.elim (same x) (same' x)).exists_pow_eq' |>.imp fun _ h => h.2
    exact ⟨i % N, Nat.mod_lt _ N0, by simp only [u, hN, pow_mod_orderOf, hi]⟩
  have Nev : N % 2 = 0 := by rw [Nc]; exact Nat.even_iff.1 card
  have ed : ∀ i, ∃ r, (if i % 2 = 0 then m (u i) else m' (u i)) = some r := by
    intro i
    split_ifs with h
    · exact ex_dart D hm (At _ ((uAB i).1 h))
    · exact ex_dart D hm' (Bt _ ((uAB i).2 (by omega)))
  choose d hd using ed
  have d1 : ∀ i, i % 2 = 0 → m (u i) = some (d i) := fun i h => by have := hd i; rwa [ite_eq_left h] at this
  have d2 : ∀ i, i % 2 = 1 → m' (u i) = some (d i) := fun i h => by
    have := hd i; rwa [ite_eq_right (by omega)] at this
  have nx : ∀ i, π (ι (d i)) = u (i + 1) := by
    intro i
    rw [usu]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [pA _ ((uAB i).1 h), hM, mate_some D (d1 i h)]
    · rw [pB _ ((uAB i).2 h), hM', mate_some D (d2 i h)]
  refine ⟨N, u, d, by omega, Nev, by simp [u], ?_, ?_, fun i _ => ?_, fun i _ => nx i, uinj, fun i _ => ?_,
    fun i _ => ?_, ?_⟩
  · have := d1 0 rfl
    rw [show u 0 = v by simp [u], hq] at this
    exact (Option.some_injective _ this).symm
  · have h2 := hm'.back _ _ (d2 (N - 1) (by omega))
    rw [nx, show N - 1 + 1 = N by omega, uN, hq'] at h2
    exact (Option.some_injective _ h2).symm
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    exacts [hm.start _ _ (d1 i h), hm'.start _ _ (d2 i h)]
  · rcases uor i with h | h
    exacts [At _ h, Bt _ h]
  · obtain ⟨j, h2, h3⟩ := usur (M (u i)) ((uor i).symm.imp (B1 _) (A1 _))
    exact ⟨j, h2, h3.symm⟩
  · rw [← h1]
    have h2 : ∑ x, e x = ∑ x ∈ (Finset.range N).image u, e x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have : ¬ (A x ∨ B x) := fun h => hx (by
        obtain ⟨i, h2, h3⟩ := usur x h
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 h2, h3⟩)
      rw [not_or] at this
      exact en x this.1 this.2
    rw [h2, Finset.sum_image fun i hi j hj h => uinj i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [eA _ ((uAB i).1 h), d1 i h]; rfl
    · rw [eB _ ((uAB i).2 h), d2 i h]; rfl

/-- **Three matchings.** If matchings that miss `t` can use any of the darts `q₁, q₂, q₃` at `v`, two of these
darts lie on an even ring of the right orientation. -/
theorem three (D : Darts ι π) (θ : Q → ZMod 2) (hθ : ∀ q, θ (ι q) = θ q + 1) {t v : X} (vt : v ≠ t)
    (q : Fin 3 → Q) (hq : Function.Injective q) (h : ∀ i, ∃ m, Miss ι π t m ∧ m v = some (q i)) :
    ∃ i j, i ≠ j ∧ ∃ m, Miss ι π t m ∧ ∃ N u d, EvenRing ι π θ t v (q i) (q j) m N u d := by
  have := fun i => exists_light (fun m => Miss ι π t m ∧ m v = some (q i)) (h i)
  choose m hm l using this
  have key : ∀ i j, i ≠ j → _ := fun i j hij => pair D θ hθ vt (hm i).1 (hm j).1 (hm i).2 (hm j).2 (hq.ne hij)
    (fun n h1 h2 => l i n ⟨h1, h2⟩) (fun n h1 h2 => l j n ⟨h1, h2⟩)
  obtain ⟨p₁, e₁, s1, t1, z1, P1, E1, o1⟩ := key 0 1 (by decide)
  obtain ⟨p₂, e₂, s2, t2, z2, P2, E2, o2⟩ := key 1 2 (by decide)
  obtain ⟨p₃, e₃, s3, t3, z3, P3, E3, o3⟩ := key 2 0 (by decide)
  rcases o1 with o1 | o1
  swap; · exact ⟨0, 1, by decide, m 0, (hm 0).1, o1⟩
  rcases o2 with o2 | o2
  swap; · exact ⟨1, 2, by decide, m 1, (hm 1).1, o2⟩
  rcases o3 with o3 | o3
  swap; · exact ⟨2, 0, by decide, m 2, (hm 2).1, o3⟩
  exfalso
  have := sign_flip (mate ι π (m 0)) (mate_mate D (hm 0).1) t (mate_t D (hm 0).1)
    (fun x => (m 0 x).elim 0 θ) (fun x hx => by
      obtain ⟨r, hr⟩ := ex_dart D (hm 0).1 hx
      rw [mate_some D hr, (hm 0).1.back _ _ hr, hr]; exact hθ r)
    (p₃ * p₂ * p₁) (fun x => e₁ x + e₂ (p₁ x) + e₃ (p₂ (p₁ x)))
    (by simp [t1, t2, t3]) (by simp [z1, z2, z3, t1, t2])
    (fun x => by simp only [Perm.mul_apply]; rw [P1, P2, P3])
    (fun x => by
      simp only [Perm.mul_apply]
      rw [P1, P2]
      have h1 := E1 x; have h2 := E2 (p₁ x); have h3 := E3 (p₂ (p₁ x))
      linear_combination h1 + h2 + h3)
    (by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, o1, Equiv.sum_comp p₁ e₂, o2,
        Equiv.sum_comp p₁ (fun x => e₃ (p₂ x)), Equiv.sum_comp p₂ e₃, o3]
      simp)
  rw [map_mul, map_mul, s1, s2, s3] at this
  exact absurd this (by decide)

end PairLine
