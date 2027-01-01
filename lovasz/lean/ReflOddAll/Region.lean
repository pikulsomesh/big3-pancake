import ReflOddAll.Switch
import EvenLast.Carry

/-! The classes of cycles that are joined by switched hexagons, for the 2-factor of the curve: they satisfy
the conditions of `Reg`, and the number of their points. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore ReflOdd Finset
open EvenLast (rep_hex band_pt exists_el full_pt onC_long)
open Reflection (Cyl cyl cyl_eq t2 u1 nxt_nb rep_not)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {T : Finset G}

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (W : Wk a b c D χ g i neg)
  (hT : ∀ e ∈ T, ∀ x, hx a b x = hx a b e → col0 a b c g i neg x = a)
include H I xa xb xc W hT

lemma swc_valid : Valid a b c (swc a b (col0 a b c g i neg) T) := by
  have h0 := ShortChains.col0_valid H (cv H xb xc W)
  intro x
  by_cases h : ∃ e ∈ T, hx a b x = hx a b e
  · have h1 : swc a b (col0 a b c g i neg) T x = b := ite_eq_left h
    rw [h1]
    exact ⟨by simp, ite_eq_left (by obtain ⟨e, he, h2⟩ := h; exact ⟨e, he, by rw [hx_b H, h2]⟩)⟩
  · have h1 : swc a b (col0 a b c g i neg) T x = col0 a b c g i neg x := ite_eq_right h
    rw [h1]
    refine ⟨(h0 x).1, ?_⟩
    have h2 : ¬ ∃ e ∈ T, hx a b (x * col0 a b c g i neg x) = hx a b e := by
      rintro ⟨e, he, h2⟩
      have h3 := hT e he _ h2
      rw [(h0 x).2] at h3
      rw [h3, hx_a H] at h2
      exact h ⟨e, he, h2⟩
    exact (ite_eq_right h2).trans (h0 x).2

lemma swc_sd : Sd a b c g i neg (swc a b (col0 a b c g i neg) T) := by
  have C := cv H xb xc W
  have on : ∀ x, (∃ e ∈ T, hx a b x = hx a b e) → col0 a b c g i neg x = a ∧
      swc a b (col0 a b c g i neg) T x = b := fun x h =>
    ⟨by obtain ⟨e, he, h2⟩ := h; exact hT e he x h2, ite_eq_left h⟩
  have off : ∀ x, ¬ (∃ e ∈ T, hx a b x = hx a b e) →
      swc a b (col0 a b c g i neg) T x = col0 a b c g i neg x := fun x h => ite_eq_right h
  refine ⟨fun x => ?_, fun x h => ?_, fun x h => ?_⟩
  · by_cases h : ∃ e ∈ T, hx a b x = hx a b e
    · obtain ⟨h1, h2⟩ := on x h
      rw [h2]
      exact ⟨fun h => absurd h I.bc, fun h3 => absurd (h1.symm.trans (ShortChains.col_c H C h3)) I.ac⟩
    · rw [off x h]
      refine ⟨fun h1 => ?_, ShortChains.col_c H C⟩
      by_contra h2
      by_cases h3 : InB a b c g i neg x
      · rw [ShortChains.col_b H C h3] at h1; exact I.bc h1
      · rw [ShortChains.col_a h2 h3] at h1; exact I.ac h1
  · by_cases h' : ∃ e ∈ T, hx a b x = hx a b e
    · exact (on x h').2
    · rw [off x h', ShortChains.col_b H C h]
  · by_cases h' : ∃ e ∈ T, hx a b x = hx a b e
    · right
      intro y hy
      exact (on y (by obtain ⟨e, he, h2⟩ := h'; exact ⟨e, he, hy.trans h2⟩)).2
    · rw [off x h'] at h
      left
      by_contra h3
      by_cases h2 : InC b c g i x
      · rw [ShortChains.col_c H C h2] at h; exact I.bc h.symm
      · rw [ShortChains.col_a h2 h3] at h; exact I.ab h

omit hT in
/-- The elements of an exploded hexagon are on one cycle. -/
lemma exp_same {x y : G} {k : ZMod 2} {j : ℕ} (j0 : 0 < j) (hj : j ≤ i k)
    (h1 : hx a b x = hx a b (g k * (c * b) ^ j)) (h2 : hx a b y = hx a b (g k * (c * b) ^ j)) :
    cyl a b c g i neg x = cyl a b c g i neg y := by
  obtain ⟨u, -, u1, u2⟩ := rep_reach H I xa xb xc W x
  obtain ⟨v, -, v1, v2⟩ := rep_reach H I xa xb xc W y
  obtain ⟨s, hs⟩ := rep_hex H xb xc W j0 hj h1
  obtain ⟨t, ht⟩ := rep_hex H xb xc W j0 hj h2
  rw [cyl_eq]
  exact (u2.trans (band_pt H I xa xb xc W j0 hj (u1.trans hs) (v1.trans ht))).trans v2.symm

/-- The hexagons with all `a`-edges. -/
lemma al_rl {y : G} (h : Al a b (swc a b (col0 a b c g i neg) T) y) :
    rl a b (cyl a b c g i neg) T y (y * (b * a)) := by
  set cq := swc a b (col0 a b c g i neg) T with hcq
  have h0 := ShortChains.col0_valid H (cv H xb xc W)
  have F := swc_sd H I xa xb xc W hT
  have hv := swc_valid H I xa xb xc W hT
  have hy : hx a b (y * (b * a)) = hx a b y := by rw [← mul_assoc, hx_a H, hx_b H]
  by_cases hyT : ∃ e ∈ T, hx a b y = hx a b e
  · obtain ⟨e, he, h1⟩ := hyT
    have key : ∀ x, hx a b x = hx a b e → rl a b (cyl a b c g i neg) T e x := by
      intro x hx'
      have eb : ∀ x, hx a b x = hx a b e → rl a b (cyl a b c g i neg) T x (x * b) := fun x hx' =>
        rl_v (cyl_eq.2 (I.adj h0 (by simp) x (by rw [hT e he x hx']; exact I.ab.symm)).reachable)
      have h2 := rl_e (v := cyl a b c g i neg) (a := a) (b := b) he
      have m := (hx_iff H).2 hx'
      rw [mem_hexagon] at m
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Setoid.refl' _ _
      · exact eb _ rfl
      · exact h2.1
      · exact Setoid.trans' _ h2.1 (eb _ (by rw [hx_a H]))
      · exact h2.2
      · exact Setoid.trans' _ h2.2 (eb _ (by rw [hx_a H, hx_b H]))
    exact Setoid.trans' _ (Setoid.symm' _ (key y h1)) (key _ (hy.trans h1))
  have off : ∀ x, hx a b x = hx a b y → cq x = col0 a b c g i neg x := fun x hx' =>
    ite_eq_right fun ⟨e, he, h1⟩ => hyT ⟨e, he, hx'.symm.trans h1⟩
  have e1 := off y rfl
  rcases (h0 y).1 with h1 | h1 | h1
  · exact absurd (e1.trans h1) (h y rfl)
  · rcases F.ss y (e1.trans h1) with h2 | h2
    · obtain ⟨u, hu, h3⟩ := h2
      have h4 : hx a b y = hx a b u := by rcases h3 with rfl | rfl <;> simp only [hx_b H]
      rcases cut_form H hu with ⟨k, hn, rfl⟩ | ⟨k, j, s, j0, hj, -, h5, -⟩
      · exact absurd (fun x hx' => h x (hx'.trans h4.symm)) (not_al H I xa xb xc W F hv hn)
      · exact rl_v (exp_same H I xa xb xc W j0 hj (h4.trans h5) (hy.trans (h4.trans h5)))
    · -- then all `b`-edges are missing
      have h3 : ∀ x, hx a b x = hx a b y → InB a b c g i neg x := fun x hx' => by
        by_contra h5
        have h6 : ¬ InC b c g i x := fun h6 => I.bc ((h2 x hx').symm.trans ((F.cc x).2 h6))
        have h7 := off x hx'
        rw [ShortChains.col_a h6 h5] at h7
        exact I.ab (h7.symm.trans (h2 x hx'))
      obtain ⟨u, hu, h3⟩ := h3 y rfl
      have h4 : hx a b y = hx a b u := by rcases h3 with rfl | rfl <;> simp only [hx_b H]
      rcases cut_form H hu with ⟨k, hn, rfl⟩ | ⟨k, j, s, j0, hj, -, h5, -⟩
      · exact absurd (fun x hx' => h x (hx'.trans h4.symm)) (not_al H I xa xb xc W F hv hn)
      · exact rl_v (exp_same H I xa xb xc W j0 hj (h4.trans h5) (hy.trans (h4.trans h5)))
  · have h2 : cyl a b c g i neg y = cyl a b c g i neg (y * b) :=
      cyl_eq.2 (I.adj h0 (by simp) y (by rw [h1]; exact I.bc)).reachable
    have h3 : cyl a b c g i neg (y * b) = cyl a b c g i neg (y * b * a) := by
      refine cyl_eq.2 (I.adj h0 (by simp) (y * b) fun h4 => h (y * b) (hx_b H y) ?_).reachable
      rw [off _ (hx_b H y)]; exact h4.symm
    rw [← mul_assoc]; exact rl_v (h2.trans h3)

end

/-- an element of a point that is not inner -/
noncomputable def ne (b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (p : G ⧸ D) : G :=
  if h : ∃ v : G, ¬ Inner b c g i v ∧ (v : G ⧸ D) = p then h.choose else 1

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (W : Wk a b c D χ g i neg)
include H I xa xb xc W

lemma ne_spec (p : G ⧸ D) : ¬ Inner b c g i (ne b c D g i p) ∧ ((ne b c D g i p : G) : G ⧸ D) = p := by
  have h := exists_el H I xa xb xc W p
  rw [ne, dite_eq_left h]; exact h.choose_spec

/-- The cycle of an element that is not inner is the cycle of its point. -/
lemma ne_cyl {x : G} (h : ¬ Inner b c g i x) :
    cyl a b c g i neg (ne b c D g i (x : G ⧸ D)) = cyl a b c g i neg x := by
  have := ne_spec H I xa xb xc W (x : G ⧸ D)
  exact cyl_eq.2 (full_pt H I xa xb xc W this.1 h this.2)

/-- The long cycle is that of the points of the curve. -/
lemma onC_cyl {x y : G} (h : cyl a b c g i neg x = cyl a b c g i neg y) :
    OnC a b c D g i neg (rep a b c D g i x) ↔ OnC a b c D g i neg (rep a b c D g i y) := by
  obtain ⟨w⟩ := cyl_eq.1 h
  clear h
  induction w with
  | nil => rfl
  | @cons x z y h _ ih =>
    refine Iff.trans ?_ ih
    rcases EvenLast.adj_cases H xb xc W h with h1 | ⟨k, j, s, t, j0, hj, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]
    · rw [h1, h2]
      exact ⟨fun h => absurd h (exOff H xb xc W j0 hj s), fun h => absurd h (exOff H xb xc W j0 hj t)⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩

lemma ne_onC (p : G ⧸ D) : cyl a b c g i neg (ne b c D g i p) = cyl a b c g i neg (g 0) ↔
    OnC a b c D g i neg p := by
  have h := ne_spec H I xa xb xc W p
  constructor
  · intro h1
    have h2 := (onC_cyl H I xa xb xc W h1).2 (by
      rw [rep_not (g_not_inner H xb xc W 0)]; exact Or.inl ⟨0, rfl⟩)
    rwa [rep_not h.1, h.2] at h2
  · intro h1
    exact (cyl_eq.2 (onC_long H I xa xb xc W h.1 (by rw [h.2]; exact h1))).symm

/-- **The classes.** -/
lemma reg_rl (hT : ∀ e ∈ T, ∀ x, hx a b x = hx a b e → col0 a b c g i neg x = a) (x₀ : G) :
    Reg a b c D g i neg (swc a b (col0 a b c g i neg) T) (fun y => rl a b (cyl a b c g i neg) T x₀ y)
      (fun y => rl a b (cyl a b c g i neg) T x₀ (ne b c D g i (y : G ⧸ D)))
      (rl a b (cyl a b c g i neg) T x₀ (g 0)) (rl a b (cyl a b c g i neg) T x₀ (g 0)) := by
  have C := cv H xb xc W
  have cg : ∀ {x y}, cyl a b c g i neg x = cyl a b c g i neg y →
      (rl a b (cyl a b c g i neg) T x₀ x ↔ rl a b (cyl a b c g i neg) T x₀ y) := fun h =>
    ⟨fun h1 => Setoid.trans' _ h1 (rl_v h), fun h1 => Setoid.trans' _ h1 (rl_v h.symm)⟩
  have hP : ∀ k, cyl a b c g i neg (g k) = cyl a b c g i neg (g 0) := fun k =>
    cyl_eq.2 (P_reach H I xa xb xc W k).symm
  refine ⟨fun y d hd => ?_, fun y h => ?_, fun y k h => ?_, fun y k h hy => ?_, fun y h => ?_, fun k hk => ?_⟩
  · change rl a b _ T x₀ (ne b c D g i ((y * d : G) : G ⧸ D)) ↔ _
    rw [QuotientGroup.mk_mul_of_mem _ hd]
  · exact cg (ne_cyl H I xa xb xc W (not_inner H I xa xb xc W h))
  · change rl a b _ T x₀ (ne b c D g i (y : G ⧸ D)) ↔ _
    rw [h]
    exact cg ((ne_cyl H I xa xb xc W (g_not_inner H xb xc W k)).trans (hP k))
  · refine cg (Eq.trans ?_ (hP k))
    exact cyl_eq.2 (full_pt H I xa xb xc W hy (g_not_inner H xb xc W k) h)
  · have := al_rl H I xa xb xc W hT h
    exact ⟨fun h1 => Setoid.trans' _ h1 (Setoid.symm' _ this), fun h1 => Setoid.trans' _ h1 this⟩
  · exact cg ((cyl_eq.2 (ShortChains.to_nxt H I xa xb xc C k)).symm.trans (hP k))

/-- **The points of the curve only**, when no hexagon is switched: the elements at the points `U_k`. -/
lemma reg_U : Reg a b c D g i neg (swc a b (col0 a b c g i neg) ∅)
      (fun y => cyl a b c g i neg (g 0) = cyl a b c g i neg y ∧ ∀ k, (y : G ⧸ D) ≠ g k)
      (fun y => cyl a b c g i neg (g 0) = cyl a b c g i neg (ne b c D g i (y : G ⧸ D)) ∧ ∀ k, (y : G ⧸ D) ≠ g k)
      False True := by
  have C := cv H xb xc W
  have hP : ∀ k, cyl a b c g i neg (g k) = cyl a b c g i neg (g 0) := fun k =>
    cyl_eq.2 (P_reach H I xa xb xc W k).symm
  have hT : ∀ e ∈ (∅ : Finset G), ∀ x, hx a b x = hx a b e → col0 a b c g i neg x = a := by simp
  have F := swc_sd H I xa xb xc W hT
  have hv := swc_valid H I xa xb xc W hT
  -- a hexagon with all `a`-edges is exploded, and not on the curve
  have nal : ∀ y, Al a b (swc a b (col0 a b c g i neg) ∅) y → ¬ (cyl a b c g i neg (g 0) = cyl a b c g i neg y ∧
      ∀ k, (y : G ⧸ D) ≠ g k) := by
    rintro y h ⟨h1, h2⟩
    have e1 : ∀ x, swc a b (col0 a b c g i neg) ∅ x = col0 a b c g i neg x := fun x => ite_eq_right (by simp)
    have nc : ¬ InC b c g i y := fun h3 => by
      obtain ⟨k, hk⟩ := ShortChains.InC.on H C h3; exact h2 k hk
    have h3 : InB a b c g i neg y := by
      by_contra h3
      exact h y rfl (by rw [e1, ShortChains.col_a nc h3])
    obtain ⟨u, hu, h3⟩ := h3
    have h4 : hx a b y = hx a b u := by rcases h3 with rfl | rfl <;> simp only [hx_b H]
    rcases cut_form H hu with ⟨k, hn, rfl⟩ | ⟨k, j, s, j0, hj, h6, h5, -⟩
    · exact not_al H I xa xb xc W F hv hn fun x hx' => h x (hx'.trans h4.symm)
    · have h7 : (y : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G) := by
        rcases h3 with rfl | rfl
        · exact h6
        · rw [H.pb]; exact h6
      have h8 := (onC_cyl H I xa xb xc W h1).1 (by
        rw [rep_not (g_not_inner H xb xc W 0)]; exact Or.inl ⟨0, rfl⟩)
      rw [rep_not (not_inner H I xa xb xc W h2), h7] at h8
      exact exOff H xb xc W j0 hj s h8
  refine ⟨fun y d hd => ?_, fun y h => ?_, fun y k h => ?_, fun y k h hy => ?_, fun y h => ?_, fun k hk => ?_⟩
  · simp only [QuotientGroup.mk_mul_of_mem _ hd]
  · beta_reduce
    rw [ne_cyl H I xa xb xc W (not_inner H I xa xb xc W h)]
  · exact ⟨fun h1 => h1.2 k h, False.elim⟩
  · exact ⟨fun h1 => h1.2 k h, False.elim⟩
  · refine ⟨fun h1 => absurd h1 (nal _ fun x hx' => h x ?_), fun h1 => absurd h1 (nal _ h)⟩
    rw [hx', ← mul_assoc, hx_a H, hx_b H]
  · exact ⟨fun _ => trivial, fun _ => ⟨(hP k).symm.trans (cyl_eq.2 (ShortChains.to_nxt H I xa xb xc C k)),
      fun l => C.third k l hk⟩⟩

/-- The number of elements over a set of points. -/
lemma card_pts (A : G ⧸ D → Prop) : (univ.filter fun y : G => χ y = 1 ∧ A (y : G ⧸ D)).card =
    Nat.card {p // A p} * orderOf (c * b) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun y : G => (y : G ⧸ D)) (t := univ.filter fun p => A p)
      fun y hy => by
        have := (mem_filter.1 (mem_coe.1 hy)).2.2
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)]
  refine sum_const_nat fun p hp => ?_
  have hp := (mem_filter.1 hp).2
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨u, hu, hu1⟩ : ∃ v : G, (v : G ⧸ D) = u ∧ χ v = 1 := by
    rcases Int.units_eq_one_or (χ u) with h | h
    · exact ⟨u, rfl, h⟩
    · exact ⟨u * b, H.pb _, by rw [map_mul, h, xb]; decide⟩
  rw [← hu] at hp ⊢
  rw [← card_range (orderOf (c * b))]
  symm
  refine card_bij (fun j _ => u * (c * b) ^ j) (fun j _ => ?_) (fun j hj l hl h => ?_) fun y hy => ?_
  · refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [chi_pow xb xc, hu1]
    · rw [p_pow H]; exact hp
    · exact p_pow H _ _
  · exact (pow_inj (mem_range.1 hj) (mem_range.1 hl) h)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hy
    obtain ⟨j, hj, h3 | h3⟩ := mem_coset H h2
    · exact ⟨j, mem_range.2 hj, h3.symm⟩
    · have h4 := (mem_filter.1 h1).2.1
      rw [h3, map_mul, chi_pow xb xc, hu1, xc] at h4
      exact absurd h4 (by decide)

end

end ReflOddAll
