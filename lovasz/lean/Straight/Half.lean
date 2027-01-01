import Straight.Path

/-! Cayley graphs of a group with a subgroup `K` of index two (`STRAIGHT.md`, Theorem 8). Three
elements `p, q, s` outside `K` give a bipartite cubic spanning subgraph; if `pq⁻¹` has order 3, it is
one of the graphs of `Haar.lean`. With `p = a`, `q = a⁻¹`, `s = b` this covers generators of order 6
and of any even order. -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

variable {G : Type u} [Group G]

/-- Two copies of a subgroup of index two. -/
def twoCopies (K : Subgroup G) (w : G) (x : K × Bool) : G := (x.1 : G) * bif x.2 then w else 1

lemma twoCopies_bij {K : Subgroup G} (hK : K.index = 2) {w : G} (hw : w ∉ K) :
    Function.Bijective (twoCopies K w) := by
  have m : ∀ x y : G, x * y ∈ K ↔ (x ∈ K ↔ y ∈ K) := fun x y => Subgroup.mul_mem_iff_of_index_two hK
  have mem : ∀ x : K × Bool, twoCopies K w x ∈ K ↔ x.2 = false := by
    rintro ⟨x, _ | _⟩
    · simp [twoCopies]
    · simp [twoCopies, m, hw]
  refine ⟨fun x y h => ?_, fun g => ?_⟩
  · have h2 : x.2 = y.2 := by
      have h1 := mem x
      rw [h, mem y] at h1
      cases hx : x.2 <;> cases hy : y.2 <;> simp_all
    have h3 : (x.1 : G) = y.1 := by
      have h := h
      unfold twoCopies at h
      rw [h2] at h
      exact mul_right_cancel h
    exact Prod.ext (Subtype.ext h3) h2
  · by_cases hg : g ∈ K
    · exact ⟨(⟨g, hg⟩, false), by simp [twoCopies]⟩
    · exact ⟨(⟨g * w⁻¹, (m _ _).2 (by rw [K.inv_mem_iff]; tauto)⟩, true), by simp [twoCopies]⟩

/-- Powers in a subgroup and in the group. -/
lemma mem_zpowers_sub {K : Subgroup G} {r d : K} {g : G} (h : (r : G) = g) :
    d ∈ Subgroup.zpowers r ↔ (d : G) ∈ Subgroup.zpowers g := by
  subst h
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by simpa using hk)⟩

variable [Fintype G] [DecidableEq G] {K : Subgroup G} {A : Set G} {p q s : G}

/-- The graph on two copies of `K` is a spanning subgraph of the Cayley graph. -/
lemma exists_copies (hK : K.index = 2) (hpA : p ∈ A ∨ p⁻¹ ∈ A) (hqA : q ∈ A ∨ q⁻¹ ∈ A)
    (hsA : s ∈ A ∨ s⁻¹ ∈ A) (hp : p ∉ K) (hq : q ∉ K) (hs : s ∉ K) (h3 : orderOf (p * q⁻¹) = 3)
    (hgen : Subgroup.closure {p * q⁻¹, s * p⁻¹} = K) :
    ∃ u r : K, (u : G) = p * q⁻¹ ∧ (r : G) = s * (p * q⁻¹ * p)⁻¹ ∧ orderOf u = 3 ∧
      Subgroup.closure {u, r} = ⊤ ∧ ∃ f : K × Bool → G, Function.Bijective f ∧
        ∀ x, ((mulCayley A).comap f).Adj (x, false) (x * u, true) ∧
          ((mulCayley A).comap f).Adj (x, false) (x * u⁻¹, true) ∧
          ((mulCayley A).comap f).Adj (x, false) (x * r, true) := by
  have m : ∀ x y : G, x * y ∈ K ↔ (x ∈ K ↔ y ∈ K) := fun x y => Subgroup.mul_mem_iff_of_index_two hK
  have hu : p * q⁻¹ ∈ K := (m _ _).2 (by rw [K.inv_mem_iff]; tauto)
  have hw : p * q⁻¹ * p ∉ K := by rw [m]; tauto
  have hr : s * (p * q⁻¹ * p)⁻¹ ∈ K := (m _ _).2 (by rw [K.inv_mem_iff]; tauto)
  have h33 : p * q⁻¹ * (p * q⁻¹ * (p * q⁻¹)) = 1 := by
    have := pow_orderOf_eq_one (p * q⁻¹)
    rwa [h3, pow_succ, pow_two, mul_assoc] at this
  -- a subgroup of `K` that has the two generators is all of `K`
  have hg : Subgroup.closure {(⟨_, hu⟩ : K), ⟨_, hr⟩} = ⊤ := by
    have h1 : (Subgroup.closure {(⟨_, hu⟩ : K), ⟨_, hr⟩}).map K.subtype = K := by
      refine le_antisymm (Subgroup.map_subtype_le _) ?_
      conv_lhs => rw [← hgen]
      rw [Subgroup.closure_le]
      have e1 : p * q⁻¹ ∈ (Subgroup.closure {(⟨_, hu⟩ : K), ⟨_, hr⟩}).map K.subtype :=
        ⟨⟨_, hu⟩, Subgroup.subset_closure (by simp), rfl⟩
      have e2 : s * (p * q⁻¹ * p)⁻¹ ∈ (Subgroup.closure {(⟨_, hu⟩ : K), ⟨_, hr⟩}).map K.subtype :=
        ⟨⟨_, hr⟩, Subgroup.subset_closure (by simp), rfl⟩
      rintro x (rfl | rfl)
      · exact e1
      · have := Subgroup.mul_mem _ e2 e1
        have e : s * (p * q⁻¹ * p)⁻¹ * (p * q⁻¹) = s * p⁻¹ := by group
        rwa [e] at this
    refine eq_top_iff.2 fun x _ => ?_
    have hx : (x : G) ∈ (Subgroup.closure {(⟨_, hu⟩ : K), ⟨_, hr⟩}).map K.subtype := by
      rw [h1]; exact x.2
    obtain ⟨y, hy, hxy⟩ := hx
    rwa [← Subtype.ext (a1 := y) (a2 := x) hxy]
  have hbij := twoCopies_bij hK hw
  have h1 : orderOf (⟨_, hu⟩ : K) = 3 := by rw [← h3, ← Subgroup.orderOf_coe]
  have hadj : ∀ (x g g' : G), (g ∈ A ∨ g⁻¹ ∈ A) → x * g = g' → x ≠ g' → (mulCayley A).Adj x g' := by
    rintro x g g' (hg | hg) e hne
    · exact (mulCayley_adj' _ _ _).2 ⟨hne, g, hg, Or.inl e⟩
    · exact (mulCayley_adj' _ _ _).2 ⟨hne, g⁻¹, hg, Or.inr (by rw [← e, mul_inv_cancel_right])⟩
  have hne : ∀ (x y : K), twoCopies K (p * q⁻¹ * p) (x, false) ≠
      twoCopies K (p * q⁻¹ * p) (y, true) := fun x y h => by
    have := congrArg Prod.snd (hbij.1 h)
    exact Bool.false_ne_true this
  refine ⟨⟨_, hu⟩, ⟨_, hr⟩, rfl, rfl, h1, hg, twoCopies K (p * q⁻¹ * p), hbij,
    fun x => ⟨?_, ?_, ?_⟩⟩
  · refine hadj _ q _ hqA ?_ (hne _ _)
    simp only [twoCopies, Bool.cond_false, Bool.cond_true, mul_one, Subgroup.coe_mul]
    calc (x : G) * q = x * (p * q⁻¹ * (p * q⁻¹ * (p * q⁻¹))) * q := by rw [h33, mul_one]
      _ = _ := by group
  · refine hadj _ p _ hpA ?_ (hne _ _)
    simp only [twoCopies, Bool.cond_false, Bool.cond_true, mul_one, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  · refine hadj _ s _ hsA ?_ (hne _ _)
    simp only [twoCopies, Bool.cond_false, Bool.cond_true, mul_one, Subgroup.coe_mul]
    group

/-- **Theorem 8** of `STRAIGHT.md`, the path. There is no condition on orders or overlaps. Let `K` be a
subgroup of index two of a finite group `G`, and let `p, q, s` outside `K` be different elements such
that `pq⁻¹` has order 3 and `pq⁻¹`, `sp⁻¹` generate `K`. Then every Cayley graph of `G` whose connection
set contains `p, q, s` or their inverses has a Hamilton path. -/
theorem hamilton_path_half (hK : K.index = 2) (hpA : p ∈ A ∨ p⁻¹ ∈ A) (hqA : q ∈ A ∨ q⁻¹ ∈ A)
    (hsA : s ∈ A ∨ s⁻¹ ∈ A) (hp : p ∉ K) (hq : q ∉ K) (hs : s ∉ K) (h3 : orderOf (p * q⁻¹) = 3)
    (hgen : Subgroup.closure {p * q⁻¹, s * p⁻¹} = K) (hsp : s ≠ p) (hsq : s ≠ q) :
    ∃ v w, ∃ c : (mulCayley A).Walk v w, c.IsHamiltonian := by
  obtain ⟨u, r, hu, hr', h3', hg, f, hf, hX⟩ := exists_copies hK hpA hqA hsA hp hq hs h3 hgen
  have h33 : p * q⁻¹ * (p * q⁻¹ * (p * q⁻¹)) = 1 := by
    have := pow_orderOf_eq_one (p * q⁻¹)
    rwa [h3, pow_succ, pow_two, mul_assoc] at this
  have e : s = r * (u * p) := by rw [hr', hu]; group
  have h1 : r ≠ u := fun h => hsq (by
    rw [e, h, hu]
    calc p * q⁻¹ * (p * q⁻¹ * p) = p * q⁻¹ * (p * q⁻¹ * (p * q⁻¹)) * q := by group
      _ = q := by rw [h33, one_mul])
  have h2 : r ≠ u⁻¹ := fun h => hsp (by rw [e, h, Subgroup.coe_inv, inv_mul_cancel_left])
  obtain ⟨v, w, c, hc⟩ := hamilton_path_haar u r h3' hg h1 h2 _ hX
  refine ⟨_, _, c.map (Hom.comap _ _), ?_⟩
  have := (Walk.isHamiltonian_map (f := Hom.comap f (mulCayley A)) hf).2 hc
  convert this

/-- **Theorem 8 (b)** of `STRAIGHT.md`: an odd number of points. Let `K` be a subgroup of index two of a
finite group `G`, and let `p, q, s` outside `K` be such that `pq⁻¹` has order 3 and `pq⁻¹`, `sp⁻¹`
generate `K`. Let `R` be the group generated by `s(pq⁻¹p)⁻¹`. If `pq⁻¹` is not in `R` and `R` has odd
index in `K`, then every Cayley graph of `G` whose connection set contains `p, q, s` or their
inverses has a Hamilton cycle. -/
theorem hamilton_cycle_half_odd (hK : K.index = 2) (hpA : p ∈ A ∨ p⁻¹ ∈ A) (hqA : q ∈ A ∨ q⁻¹ ∈ A)
    (hsA : s ∈ A ∨ s⁻¹ ∈ A)
    (hp : p ∉ K) (hq : q ∉ K) (hs : s ∉ K) (h3 : orderOf (p * q⁻¹) = 3)
    (hgen : Subgroup.closure {p * q⁻¹, s * p⁻¹} = K)
    (hr : p * q⁻¹ ∉ Subgroup.zpowers (s * (p * q⁻¹ * p)⁻¹))
    (hn : Odd ((Subgroup.zpowers (s * (p * q⁻¹ * p)⁻¹)).relIndex K)) :
    ∃ v, ∃ w : (mulCayley A).Walk v v, w.IsHamiltonianCycle := by
  obtain ⟨u, r, hu, hr', h3', hg, f, hf, hX⟩ := exists_copies hK hpA hqA hsA hp hq hs h3 hgen
  have e : ∀ d : K, d ∈ Subgroup.zpowers r ↔ (d : G) ∈ Subgroup.zpowers (s * (p * q⁻¹ * p)⁻¹) :=
    fun d => mem_zpowers_sub hr'
  refine Exists.elim (hamilton_cycle_haar_odd u r h3' hg (fun h => hr ?_) ?_ _ hX (1, false))
    fun w hw => ⟨_, w.map (Hom.comap _ _), hw.map hf⟩
  · have := (e u).1 h
    rwa [hu] at this
  · have : (Subgroup.zpowers (s * (p * q⁻¹ * p)⁻¹)).subgroupOf K = Subgroup.zpowers r := by
      ext d; rw [Subgroup.mem_subgroupOf, e]
    rwa [Subgroup.relIndex, this] at hn

/-- **Theorem 8 (a)** of `STRAIGHT.md`. Let `K` be a subgroup of index two of a finite group `G`, and let
`p, q, s` outside `K` be such that `u = pq⁻¹` has order 3 and `pq⁻¹`, `sp⁻¹` generate `K`. Let
`r = s(pq⁻¹p)⁻¹` and `R = ⟨r⟩`. Suppose that `u⁻¹du` is in `R` only for `d = 1`, and that `udu` is never
in `R`, for `d` in `R`. If `|r|` is at least 27, or even and at least 6, then every Cayley graph of `G`
whose connection set contains `p, q, s` or their inverses has a Hamilton cycle. -/
theorem hamilton_cycle_half (hK : K.index = 2) (hpA : p ∈ A ∨ p⁻¹ ∈ A) (hqA : q ∈ A ∨ q⁻¹ ∈ A)
    (hsA : s ∈ A ∨ s⁻¹ ∈ A)
    (hp : p ∉ K) (hq : q ∉ K) (hs : s ∉ K) (h3 : orderOf (p * q⁻¹) = 3)
    (hgen : Subgroup.closure {p * q⁻¹, s * p⁻¹} = K)
    (k1 : ∀ d ∈ Subgroup.zpowers (s * (p * q⁻¹ * p)⁻¹),
      (p * q⁻¹)⁻¹ * d * (p * q⁻¹) ∈ Subgroup.zpowers (s * (p * q⁻¹ * p)⁻¹) → d = 1)
    (k2 : ∀ d ∈ Subgroup.zpowers (s * (p * q⁻¹ * p)⁻¹),
      p * q⁻¹ * d * (p * q⁻¹) ∉ Subgroup.zpowers (s * (p * q⁻¹ * p)⁻¹))
    (hn : 27 ≤ orderOf (s * (p * q⁻¹ * p)⁻¹) ∨
      6 ≤ orderOf (s * (p * q⁻¹ * p)⁻¹) ∧ Even (orderOf (s * (p * q⁻¹ * p)⁻¹))) :
    ∃ v, ∃ w : (mulCayley A).Walk v v, w.IsHamiltonianCycle := by
  obtain ⟨u, r, hu, hr', h3', hg, f, hf, hX⟩ := exists_copies hK hpA hqA hsA hp hq hs h3 hgen
  have e : ∀ d : K, d ∈ Subgroup.zpowers r ↔ (d : G) ∈ Subgroup.zpowers (s * (p * q⁻¹ * p)⁻¹) :=
    fun d => mem_zpowers_sub hr'
  refine Exists.elim (hamilton_cycle_haar u r h3' hg (fun d hd hd' => ?_) (fun d hd hd' => ?_) ?_ _ hX
    (1, false)) fun w hw => ⟨_, w.map (Hom.comap _ _), hw.map hf⟩
  · refine Subtype.ext (k1 d ((e d).1 hd) ?_)
    have := (e _).1 hd'
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hu] at this
  · refine k2 d ((e d).1 hd) ?_
    have := (e _).1 hd'
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, hu] at this
  · have : orderOf r = orderOf (s * (p * q⁻¹ * p)⁻¹) := by rw [← hr', Subgroup.orderOf_coe]
    rwa [this]

end Straight
