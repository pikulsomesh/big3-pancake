import OrderFiveSeven.Count
import OrderFive.Size

/-! The sum of the bounds of `Count.lean` over the points of the set `C`, and condition (Z2). -/

set_option linter.unusedSectionVars false

namespace OrderFiveSeven

universe u

open OrderSix PathTheorem HardCase Finset Classical OrderFive

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "D[" x "]" => ev a b c (dw x)

section
variable [Fintype G] (O : OkS a b c l m)
include O

/-- the exits of the point `gD` to `C` -/
noncomputable def exits (m : ℕ) (a b c : G) (C : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))) (g : G) : Finset ℕ :=
  (range (2 * m)).filter fun x => QuotientGroup.mk (g * ev a b c (dw x) * a) ∈ C

omit O [Fintype G] in
lemma mem_exits {C : Finset (G ⧸ 𝔻)} {g : G} {x : ℕ} :
    x ∈ exits m a b c C g ↔ x < 2 * m ∧ ((g * D[x] * a : G) : G ⧸ 𝔻) ∈ C := by
  rw [exits, mem_filter, mem_range]

/-- sums over points and numbers of elements of `D` are sums over `G` -/
lemma flags (C : Finset (G ⧸ 𝔻)) (P : G → Prop) [DecidablePred P] :
    ∑ p ∈ C, ((range (2 * m)).filter fun x => P (p.out * D[x])).card = (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ P g).card := by
  have hout : ∀ p : G ⧸ 𝔻, ((p.out : G) : G ⧸ 𝔻) = p := fun p => QuotientGroup.out_eq' p
  rw [← card_sigma]
  refine card_bij (fun x _ => x.1.out * D[x.2]) ?_ ?_ ?_
  · rintro ⟨p, x⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.1 h
    refine mem_filter.2 ⟨mem_univ _, ?_, (mem_filter.1 h2).2⟩
    rw [QuotientGroup.mk_mul_of_mem _ (dw_mem x), hout]; exact h1
  · rintro ⟨p, x⟩ h ⟨q, y⟩ h' e
    have hx := mem_range.1 (mem_filter.1 (mem_sigma.1 h).2).1
    have hy := mem_range.1 (mem_filter.1 (mem_sigma.1 h').2).1
    simp only at e hx hy
    have k : p = q := by
      rw [← hout p, ← hout q, ← QuotientGroup.mk_mul_of_mem _ (dw_mem x), e, QuotientGroup.mk_mul_of_mem _ (dw_mem y)]
    subst k
    rw [D_inj O hx hy (mul_left_cancel e)]
  · intro g hg
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
    have h3 : ((g : G ⧸ 𝔻).out)⁻¹ * g ∈ 𝔻 := QuotientGroup.eq.1 (hout _)
    obtain ⟨x, hx, hx'⟩ := D_ex O h3
    have h4 : (g : G ⧸ 𝔻).out * D[x] = g := by rw [hx', mul_inv_cancel_left]
    exact ⟨⟨(g : G ⧸ 𝔻), x⟩, mem_sigma.2 ⟨h1, mem_filter.2 ⟨mem_range.2 hx, by rw [h4]; exact h2⟩⟩, h4⟩

/-- the second steps `e + 2` from the exit `x`: all exits but `x` and its partner -/
lemma second (C : Finset (G ⧸ 𝔻)) (g : G) {x : ℕ} (hx : x < 2 * m) (h : x ∈ exits m a b c C g) :
    ((range (2 * m - 2)).filter fun e => ((g * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card + 1 + (if sw x ∈ exits m a b c C g then 1 else 0) =
      (exits m a b c C g).card := by
  have h1 : (exits m a b c C g).card = ((range (2 * m)).filter fun y => ((g * D[x] * D[y] * a : G) : G ⧸ 𝔻) ∈ C).card := by
    symm
    refine card_bij (fun y _ => mulD m x y) ?_ ?_ ?_
    · intro y hy
      obtain ⟨h1, h2⟩ := mem_filter.1 hy
      rw [mem_exits, ev_mulD O _ (mem_range.1 h1), ← mul_assoc]; exact ⟨mulD_lt O _ _, h2⟩
    · intro y hy z hz e
      have hy := mem_range.1 (mem_filter.1 hy).1
      have hz := mem_range.1 (mem_filter.1 hz).1
      have e' := congrArg (fun n => D[n]) e
      simp only [ev_mulD O _ hy, ev_mulD O _ hz] at e'
      exact D_inj O hy hz (mul_left_cancel e')
    · intro z hz
      obtain ⟨h1, h2⟩ := mem_exits.1 hz
      have e : D[mulD m (invD m x) z] = (D[x])⁻¹ * D[z] := D_inv_mul O hx h1
      refine ⟨mulD m (invD m x) z, mem_filter.2 ⟨mem_range.2 (mulD_lt O _ _), ?_⟩, ?_⟩
      · rw [e, mul_assoc g, mul_inv_cancel_left]; exact h2
      · refine D_inj O (mulD_lt O _ _) h1 ?_
        rw [ev_mulD O _ (mulD_lt O _ _), e, mul_inv_cancel_left]
  rw [h1, card_filter, card_filter, show 2 * m = 2 * m - 2 + 1 + 1 by omega, sum_range_succ' _ (2 * m - 2 + 1), sum_range_succ' _ (2 * m - 2)]
  have h2 : ((g * D[x] * D[0] * a : G) : G ⧸ 𝔻) ∈ C := by rw [ev_dw0, mul_one]; exact (mem_exits.1 h).2
  have h3 : sw x ∈ exits m a b c C g ↔ ((g * D[x] * D[0 + 1] * a : G) : G ⧸ 𝔻) ∈ C := by
    rw [mem_exits, D_sw O.I, zero_add, ev_dw1, ← mul_assoc]; exact ⟨fun h => h.2, fun h => ⟨sw_lt hx, h⟩⟩
  rw [if_pos h2]
  simp only [h3, add_assoc, Nat.reduceAdd, Nat.add_sub_cancel]
  rw [add_comm (1 : ℕ)]


/-- pairs of steps inside `C`, counted from the first and from the middle point -/
lemma pairs (H : Pts a b c 𝔻) (C : Finset (G ⧸ 𝔻)) :
    ∑ p ∈ C, ((exits m a b c C p.out ×ˢ range (2 * m - 2)).filter fun x =>
      ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C).card =
    ∑ p ∈ C, ∑ x ∈ exits m a b c C p.out, ((range (2 * m - 2)).filter fun e =>
      ((p.out * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card := by
  have L : ∀ (Q : G → ℕ → Prop) [∀ g e, Decidable (Q g e)], ∑ p ∈ C, ((exits m a b c C p.out ×ˢ range (2 * m - 2)).filter fun x => Q (p.out * D[x.1]) x.2).card =
      ∑ e ∈ range (2 * m - 2), (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∈ C ∧ Q g e).card := by
    intro Q _
    have h1 : ∀ e ∈ range (2 * m - 2), (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∈ C ∧ Q g e).card =
        ∑ p ∈ C, ((range (2 * m)).filter fun x => ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∈ C ∧ Q (p.out * D[x]) e).card := fun e _ =>
      (flags O C fun g => ((g * a : G) : G ⧸ 𝔻) ∈ C ∧ Q g e).symm
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter, sum_product_right]
    refine sum_congr rfl fun e _ => ?_
    rw [exits, sum_filter, card_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h1 : ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∈ C <;> simp [h1]
  have L2 : ∑ p ∈ C, ∑ x ∈ exits m a b c C p.out, ((range (2 * m - 2)).filter fun e => ((p.out * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card =
      ∑ p ∈ C, ((exits m a b c C p.out ×ˢ range (2 * m - 2)).filter fun x => ((p.out * D[x.1] * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C).card := by
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter, sum_product]; exact sum_congr rfl fun x _ => by rw [card_filter]
  rw [L2, L fun g e => ((g * a * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C, L fun g e => ((g * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C]
  refine sum_congr rfl fun e _ => ?_
  refine card_bij' (fun g _ => g * a) (fun g _ => g * a) ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hg
    exact mem_filter.2 ⟨mem_univ _, h2, by rwa [H.aa], h3⟩
  · intro g hg
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hg
    exact mem_filter.2 ⟨mem_univ _, h2, by rwa [H.aa], by rwa [H.aa]⟩
  · intro g _; exact H.aa g
  · intro g _; exact H.aa g

/-- the partner of an exit -/
noncomputable def partners (m : ℕ) (a b c : G) (C : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))) (g : G) : Finset ℕ :=
  (range (2 * m)).filter fun x => x ∈ exits m a b c C g ∧ sw x ∈ exits m a b c C g
noncomputable def lone (m : ℕ) (a b c : G) (C : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))) (g : G) : Finset ℕ :=
  (range (2 * m)).filter fun x => x ∉ exits m a b c C g ∧ sw x ∉ exits m a b c C g

/-- few neighbours in `C` leave many triples without another point of `C` -/
lemma lone_le (C : Finset (G ⧸ 𝔻)) (g : G) : 2 * m ≤ (lone m a b c C g).card + 2 * (exits m a b c C g).card := by
  set S := exits m a b c C g with hS
  have h1 : range (2 * m) ⊆ lone m a b c C g ∪ (S ∪ S.image sw) := by
    intro x hx
    have ss : ∀ y ∈ range (2 * m), sw (sw y) = y := fun y _ => sw_sw y
    by_cases h1 : x ∈ S
    · exact mem_union_right _ (mem_union_left _ h1)
    by_cases h2 : sw x ∈ S
    · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨_, h2, ss x hx⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h1, h2⟩)
  have h2 := card_le_card h1
  rw [card_range] at h2
  have h3 := card_union_le (lone m a b c C g) (S ∪ S.image sw)
  have h4 := card_union_le S (S.image sw)
  have h5 : (S.image sw).card ≤ S.card := card_image_le
  omega

/-- the exits lead to different points -/
lemma exits_lt (C : Finset (G ⧸ 𝔻)) {p : G ⧸ 𝔻} (hp : p ∈ C) : (exits m a b c C p.out).card + 1 ≤ C.card := by
  have hout : ((p.out : G) : G ⧸ 𝔻) = p := QuotientGroup.out_eq' p
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left O.I.a2
  rw [← card_erase_add_one hp]
  refine Nat.add_le_add_right (card_le_card_of_injOn (fun x => ((p.out * D[x] * a : G) : G ⧸ 𝔻)) ?_ ?_) 1
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_exits.1 (mem_coe.1 hx)
    refine mem_coe.2 (mem_erase.2 ⟨fun h => ?_, h2⟩)
    have h : ((p.out * D[x] * a : G) : G ⧸ 𝔻) = (p.out : G) := by rw [hout]; exact h
    have h3 := QuotientGroup.eq.1 h.symm
    rw [mul_assoc, inv_mul_cancel_left] at h3
    exact a_not O ((Subgroup.mul_mem_cancel_left _ (dw_mem x)).1 h3)
  · intro x hx y hy h
    have hx := (mem_exits.1 (mem_coe.1 hx)).1
    have hy := (mem_exits.1 (mem_coe.1 hy)).1
    have h1 := QuotientGroup.eq.1 h
    by_contra hne
    refine free' O (x := mulD m (invD m x) y) (fun h0 => hne ?_) (mulD_lt O _ _) ?_
    · have h4 := D_inv_mul O hx hy
      rw [h0, ev_dw0] at h4
      exact D_inj O hx hy (inv_mul_eq_one.1 h4.symm)
    · convert h1 using 1
      rw [D_inv_mul O hx hy]; simp only [mul_inv_rev, ia, mul_assoc, inv_mul_cancel_left]


omit O [Fintype G] in
lemma partners_lone (C : Finset (G ⧸ 𝔻)) (g : G) :
    (partners m a b c C g).card + 2 * m = (lone m a b c C g).card + 2 * (exits m a b c C g).card := by
  set S := exits m a b c C g with hS
  have hS' : ∀ x ∈ S, x < 2 * m := fun x hx => (mem_exits.1 hx).1
  have inj : Function.Injective sw := fun x y h => by rw [← sw_sw x, h, sw_sw]
  have h1 : partners m a b c C g = S ∩ S.image sw := by
    ext x
    rw [partners, mem_filter, mem_inter, mem_image, mem_range]
    refine ⟨fun ⟨_, h1, h2⟩ => ⟨h1, _, h2, sw_sw x⟩, fun ⟨h1, y, h2, h3⟩ => ⟨hS' x h1, h1, ?_⟩⟩
    rw [← h3, sw_sw]; exact h2
  have h2 : lone m a b c C g = range (2 * m) \ (S ∪ S.image sw) := by
    ext x
    rw [lone, mem_filter, mem_sdiff, mem_union, mem_image]
    refine and_congr_right fun _ => ?_
    rw [not_or]
    refine and_congr_right fun _ => not_congr ⟨fun h => ⟨_, h, sw_sw x⟩, fun ⟨y, h2, h3⟩ => ?_⟩
    rw [← h3, sw_sw]; exact h2
  have h3 : S ∪ S.image sw ⊆ range (2 * m) := by
    refine union_subset (fun x hx => mem_range.2 (hS' x hx)) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (sw_lt (hS' y hy))
  have h4 := card_union_add_card_inter S (S.image sw)
  have h5 := card_sdiff_add_card_eq_card h3
  rw [card_image_of_injective _ inj] at h4
  rw [card_range] at h5
  rw [h1, h2]; omega

omit O [Fintype G] [Group G] in
lemma line7 {d k : ℤ} (h0 : 0 ≤ d) (h3 : d * k ≤ d * (d - 1 + 2)) (h4 : d * k ≤ d * 10) :
    8 * d - 12 ≤ 28 + 2 * (d - 1) ^ 2 - d * k ∧ 10 * d - 26 ≤ 28 + 2 * (d - 1) ^ 2 - d * k := by
  rcases le_or_gt d 8 with h | h
  · constructor <;> interval_cases d <;> nlinarith
  · constructor <;> nlinarith

omit O [Fintype G] [Group G] in
lemma line5 {d k : ℤ} (h0 : 0 ≤ d) (h3 : d * k ≤ d * (d - 1 + 2)) (h4 : d * k ≤ d * 4) :
    6 * d - 2 ≤ 20 + 2 * (d - 1) ^ 2 - d * k ∧ 10 * d - 18 ≤ 20 + 2 * (d - 1) ^ 2 - d * k := by
  rcases le_or_gt d 6 with h | h
  · constructor <;> interval_cases d <;> linarith
  · constructor <;> nlinarith

/-- the bounds `V`, `E` that belong to `m` -/
def Bd (m V E : ℕ) : Prop := m = 7 ∧ V = 10 ∧ E = 2 ∨ m = 5 ∧ V = 4 ∧ E = 2

variable {T : Tab} {V E : ℕ} (hT : TabH a b c m T V E) (hV : Bd m V E) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
include hT X

/-- the count at one point: `2 + 2d + 2 (pairs that stay in C) ≤ 2 |C| + d min(d - 1 + E, V)` -/
lemma at_point (C : Finset (G ⧸ 𝔻)) {p : G ⧸ 𝔻} (hp : p ∈ C) :
    2 + 2 * (exits m a b c C p.out).card + 2 * ((exits m a b c C p.out ×ˢ range (2 * m - 2)).filter fun x =>
      ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C).card ≤
    2 * C.card + (exits m a b c C p.out).card * min ((exits m a b c C p.out).card - 1 + E) V := by
  have p5 := O.pos
  have hout : ((p.out : G) : G ⧸ 𝔻) = p := QuotientGroup.out_eq' p
  set S := exits m a b c C p.out with hS
  have h1 := ends_ge O hT X p.out (S := S) fun d hd => (mem_exits.1 hd).1
  set I := (S ×ˢ range (2 * m - 1)).image (pt m a b c p.out) with hI
  set Out := (S ×ˢ range (2 * m - 2)).filter fun x => ¬ ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C with hO
  have h2 : I ⊆ C.erase p ∪ Out.image (pt m a b c p.out) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
    obtain ⟨hx1, hx2⟩ := mem_product.1 hx
    have hx2 := mem_range.1 hx2
    have hne : pt m a b c p.out x ≠ p := by
      have := start_ne O p.out (x := x) (mem_exits.1 hx1).1 hx2
      rwa [hout] at this
    by_cases h : pt m a b c p.out x ∈ C
    · exact mem_union_left _ (mem_erase.2 ⟨hne, h⟩)
    · refine mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ?_))
      unfold pt at h
      split_ifs at h with h3
      · exact (h (mem_exits.1 hx1).2).elim
      · exact ⟨mem_product.2 ⟨hx1, mem_range.2 (by omega)⟩, h⟩
  have h3 := (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h4 := card_erase_add_one hp
  have h5 := card_filter_add_card_filter_not (s := S ×ˢ range (2 * m - 2)) (fun x =>
    ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C)
  have e5 : Out.card = _ := (congrArg card hO).trans (by convert rfl)
  rw [← e5] at h5
  rw [card_product, card_range] at h5
  have h6 : S.card * (2 * m - 1) = S.card * (2 * m - 2) + S.card := by
    rw [show 2 * m - 1 = 2 * m - 2 + 1 by omega]; ring
  omega

include hV
/-- the count over all points of a set: `Ds` is the number of elements that stay in `C` -/
theorem count_sums (H : Pts a b c 𝔻) (C : Finset (G ⧸ 𝔻)) {E' L' : ℕ}
    (he : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C).card ≤ E')
    (hz : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C).card ≤ L') :
    ∃ Ds Ls : ℤ, (C.card : ℤ) * (2 * m) - Ds ≤ E' ∧ Ls ≤ L' ∧ (C.card : ℤ) * (2 * m) ≤ Ls + 2 * Ds ∧ Ds + C.card ≤ (C.card : ℤ) * C.card ∧
      (m = 7 ∧ 8 * Ds - C.card * 12 ≤ 2 * (C.card : ℤ) ^ 2 + 2 * Ls ∧ 10 * Ds - C.card * 26 ≤ 2 * (C.card : ℤ) ^ 2 + 2 * Ls ∨
       m = 5 ∧ 6 * Ds - C.card * 2 ≤ 2 * (C.card : ℤ) ^ 2 + 2 * Ls ∧ 10 * Ds - C.card * 18 ≤ 2 * (C.card : ℤ) ^ 2 + 2 * Ls) := by
  have p5 := O.pos
  -- the sum of the elements that leave `C`
  have he' : ∑ p ∈ C, ((2 * m : ℕ) - (exits m a b c C p.out).card : ℤ) ≤ (E' : ℤ) := by
    rw [← flags O C fun g => ((g * a : G) : G ⧸ 𝔻) ∉ C] at he
    have h : ∀ p ∈ C, ((2 * m : ℕ) - (exits m a b c C p.out).card : ℤ) = ((range (2 * m)).filter fun x => ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∉ C).card := by
      intro p _
      have := card_filter_add_card_filter_not (s := range (2 * m)) (fun x => ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∈ C)
      rw [card_range] at this
      have h := congrArg (Nat.cast (R := ℤ)) this
      rw [exits]; push_cast at h ⊢; linarith
    rw [sum_congr rfl h]; exact_mod_cast he
  have hz' : ∑ p ∈ C, ((lone m a b c C p.out).card : ℤ) ≤ (L' : ℤ) := by
    rw [← flags O C fun g => ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C] at hz
    have h : ∀ p ∈ C, (lone m a b c C p.out).card = ((range (2 * m)).filter fun x => ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∉ C ∧
        ((p.out * D[x] * b * a : G) : G ⧸ 𝔻) ∉ C).card := by
      intro p _
      rw [lone]
      refine congrArg card (filter_congr fun x hx => ?_)
      have hx := mem_range.1 hx
      rw [mem_exits, mem_exits, D_sw O.I, ← mul_assoc]
      simp only [hx, sw_lt hx, true_and]
    rw [← sum_congr rfl h] at hz; exact_mod_cast hz
  -- the number of paths that stay in `C`
  have hP : ∀ p ∈ C, ∑ x ∈ exits m a b c C p.out, (((range (2 * m - 2)).filter fun e => ((p.out * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card : ℤ) =
      ((exits m a b c C p.out).card : ℤ) ^ 2 - (exits m a b c C p.out).card - (partners m a b c C p.out).card := by
    intro p _
    have h1 : ∀ x ∈ exits m a b c C p.out, (((range (2 * m - 2)).filter fun e => ((p.out * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card : ℤ) =
        (exits m a b c C p.out).card - 1 - (if sw x ∈ exits m a b c C p.out then 1 else 0) := by
      intro x hx
      rw [← second O C p.out (mem_exits.1 hx).1 hx]; push_cast; ring
    have h3 : (∑ x ∈ exits m a b c C p.out, (if sw x ∈ exits m a b c C p.out then 1 else 0) : ℤ) = (partners m a b c C p.out).card := by
      rw [partners, ← filter_filter, card_filter]
      have : (range (2 * m)).filter (fun x => x ∈ exits m a b c C p.out) = exits m a b c C p.out := by
        ext x; rw [mem_filter, mem_range]; exact ⟨fun h => h.2, fun h => ⟨(mem_exits.1 h).1, h⟩⟩
      rw [this]; push_cast; rfl
    rw [sum_congr rfl h1, sum_sub_distrib, h3, sum_const, nsmul_eq_mul]; ring
  have hsum : ∑ p ∈ C, (((exits m a b c C p.out ×ˢ range (2 * m - 2)).filter fun x =>
      ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C).card : ℤ) =
      ∑ p ∈ C, (((exits m a b c C p.out).card : ℤ) ^ 2 - (exits m a b c C p.out).card - (partners m a b c C p.out).card) := by
    rw [← sum_congr rfl hP]; exact_mod_cast pairs O H C
  -- the sum over the points
  set d : G ⧸ 𝔻 → ℤ := fun p => (exits m a b c C p.out).card with hd
  set lo : G ⧸ 𝔻 → ℤ := fun p => (lone m a b c C p.out).card with hlo
  set k : G ⧸ 𝔻 → ℤ := fun p => (min ((exits m a b c C p.out).card - 1 + E) V : ℕ) with hk
  have hpa : ∀ p, ((partners m a b c C p.out).card : ℤ) = lo p + 2 * d p - 2 * m := fun p => by
    have := partners_lone (m := m) (a := a) (b := b) (c := c) C p.out
    simp only [hd, hlo]; omega
  have hmain : ∑ p ∈ C, (4 * m + 2 * (d p - 1) ^ 2 - d p * k p : ℤ) ≤ 2 * C.card ^ 2 + 2 * ∑ p ∈ C, lo p := by
    have h1 := sum_le_sum fun p (hp : p ∈ C) => (Nat.cast_le (α := ℤ)).2 (at_point O hT X C hp)
    push_cast at h1
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
    rw [hsum] at h1
    have h3 : ∑ p ∈ C, (((exits m a b c C p.out).card : ℤ) ^ 2 - (exits m a b c C p.out).card - (partners m a b c C p.out).card) =
        ∑ p ∈ C, (d p ^ 2 - 3 * d p - lo p + 2 * m) := sum_congr rfl fun p _ => by rw [hpa]; simp only [hd]; ring
    rw [h3] at h1
    have h4 : ∑ p ∈ C, (4 * m + 2 * (d p - 1) ^ 2 - d p * k p : ℤ) =
        ∑ p ∈ C, (2 * (d p ^ 2 - 3 * d p - lo p + 2 * m) + 2 * d p + 2 + 2 * lo p - d p * k p) := sum_congr rfl fun p _ => by ring
    rw [h4]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1 ⊢
    simp only [hd, hk, hlo] at *
    push_cast at *
    nlinarith
  have d0 : ∀ p, 0 ≤ d p := fun p => by simp [hd]
  have k1 : ∀ p, k p ≤ V := fun p => by simp only [hk]; exact_mod_cast min_le_right _ _
  have k2 : ∀ p, d p * k p ≤ d p * (d p - 1 + E) := fun p => by
    rcases Nat.eq_zero_or_pos (exits m a b c C p.out).card with h | h
    · have : d p = 0 := by simp only [hd]; exact_mod_cast h
      rw [this]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (d0 p)
      simp only [hk, hd]
      have := min_le_left ((exits m a b c C p.out).card - 1 + E) V
      omega
  have k1' : ∀ p, d p * k p ≤ d p * V := fun p => mul_le_mul_of_nonneg_left (k1 p) (d0 p)
  have hlone : ∀ p, (2 * m : ℤ) ≤ lo p + 2 * d p := fun p => by
    have := lone_le O C p.out
    simp only [hd, hlo]; exact_mod_cast this
  have hlone' := sum_le_sum fun p (_ : p ∈ C) => hlone p
  have hsmall : ∀ p ∈ C, d p + 1 ≤ C.card := fun p hp => by
    have := exits_lt O C hp
    simp only [hd]; exact_mod_cast this
  have hsmall' := sum_le_sum hsmall
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hlone' hsmall' he'
  change (C.card : ℤ) * (2 * m : ℕ) - ∑ p ∈ C, d p ≤ _ at he'
  change ∑ p ∈ C, lo p ≤ _ at hz'
  refine ⟨∑ p ∈ C, d p, ∑ p ∈ C, lo p, by push_cast at he' ⊢; linarith, hz', hlone', by linarith, ?_⟩
  rcases hV with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine Or.inl ⟨rfl, ?_⟩
    have l1 := sum_le_sum fun p (_ : p ∈ C) => (line7 (d0 p) (k2 p) (k1' p)).1
    have l2 := sum_le_sum fun p (_ : p ∈ C) => (line7 (d0 p) (k2 p) (k1' p)).2
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at l1 l2
    rw [sum_sub_distrib] at hmain
    norm_num at hmain
    exact ⟨l1.trans (sub_le_iff_le_add.2 hmain |> fun h => by linarith), l2.trans (by linarith)⟩
  · refine Or.inr ⟨rfl, ?_⟩
    have l1 := sum_le_sum fun p (_ : p ∈ C) => (line5 (d0 p) (k2 p) (k1' p)).1
    have l2 := sum_le_sum fun p (_ : p ∈ C) => (line5 (d0 p) (k2 p) (k1' p)).2
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at l1 l2
    rw [sum_sub_distrib] at hmain
    norm_num at hmain
    exact ⟨l1.trans (by linarith), l2.trans (by linarith)⟩

/-- the count over all points of a small set -/
theorem count (H : Pts a b c 𝔻) (C : Finset (G ⧸ 𝔻)) (h2 : 2 ≤ C.card) (h22 : C.card ≤ if m = 7 then 36 else 22)
    (he : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C).card ≤ 4 * (m - 1) ^ 2)
    (hz : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C).card ≤ if m = 7 then 16 else 8) :
    False := by
  obtain ⟨Ds, Ls, h3, h4, h5, h6, ⟨rfl, h7, h8⟩ | ⟨rfl, h7, h8⟩⟩ := count_sums O hT hV X H C he hz
  · rw [if_pos rfl] at h22 h4
    generalize C.card = n at *
    clear * - h3 h4 h5 h6 h7 h8 h2 h22
    push_cast at *
    interval_cases n <;> norm_num at * <;> linarith
  · rw [if_neg (by norm_num)] at h22 h4
    generalize C.card = n at *
    clear * - h3 h4 h5 h6 h7 h8 h2 h22
    push_cast at *
    interval_cases n <;> norm_num at * <;> linarith

/-- the number of points at distance at most 2 -/
theorem ball_ge (B : Finset (G ⧸ 𝔻)) (h1 : ((1 : G) : G ⧸ 𝔻) ∈ B) (hB : ∀ x : ℕ × ℕ, x.1 < 2 * m → x.2 < 2 * m - 1 → pt m a b c 1 x ∈ B) :
    21 * (m - 1) ^ 2 < m * B.card := by
  have h := ends_ge O hT X 1 (S := range (2 * m)) fun d hd => mem_range.1 hd
  have h2 : (range (2 * m) ×ˢ range (2 * m - 1)).image (pt m a b c 1) ⊆ B.erase ((1 : G) : G ⧸ 𝔻) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
    obtain ⟨hx1, hx2⟩ := mem_product.1 hx
    exact mem_erase.2 ⟨start_ne O 1 (mem_range.1 hx1) (mem_range.1 hx2), hB x (mem_range.1 hx1) (mem_range.1 hx2)⟩
  have h3 := card_le_card h2
  have h4 := card_erase_add_one h1
  rw [card_range] at h
  generalize ((range (2 * m) ×ˢ range (2 * m - 1)).image (pt m a b c 1)).card = J at h h3
  rcases hV with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num at h ⊢ <;> omega
end

section
open Tits Tiling

variable {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable [Fintype G] {χ : G →* ℤˣ} {π : W →* G} {T : Tab} {V E : ℕ}

/-- a set of at most half of the points that few elements leave is small -/
theorem small57 (S : Qu cs a b c π) (O : OkS a b c l m) (hT : TabH a b c m T V E) (hV : Bd m V E) (X : Odd3 χ a b c) (H : Pts a b c 𝔻)
    (C : Finset (G ⧸ 𝔻)) (h3 : 2 * C.card ≤ Fintype.card (G ⧸ 𝔻)) (he : esc 𝔻 C a ≤ 4 * (m - 1) ^ 2) :
    C.card ≤ if m = 7 then 36 else 22 := by
  have hN : Nat.card 𝔻 = 2 * m := by rw [← O.hm]; exact PathTheorem.card_dihedral O.I
  have nb : ∀ {d d' : G}, d ∈ 𝔻 → d' ∈ 𝔻 → ((d * a : G) : G ⧸ 𝔻) = (d' * a : G) → d = d' := by
    intro d d' hd hd' h
    have h1 := QuotientGroup.eq.1 h
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left O.I.a2] at h1
    exact inv_mul_eq_one.1 (O.free _ (mul_mem (inv_mem hd) hd') (by simpa only [mul_assoc] using h1))
  have h71 : 21 * (m - 1) ^ 2 < m * (Ps.Ball cs b c π 2).card := by
    have fD : ∀ x, ∃ d ∈ D cs, π d = ev a b c (dw x) := fun x => S.liftD (dw_mem x)
    refine ball_ge O hT hV X _ (S.one_ball 2) fun x hx hx' => ?_
    obtain ⟨d, k, e⟩ := fD x.1
    unfold pt
    split_ifs with h
    · rw [← e]
      exact S.mem_ball.2 ⟨d * cs.simple 0, ((Few.ofD k).mul Few.s0').mono (by omega), by simp [S.πa]⟩
    · obtain ⟨f, k', e2⟩ := fD (x.2 + 2)
      rw [← e, ← e2]
      exact S.mem_ball.2 ⟨d * cs.simple 0 * f * cs.simple 0,
        ((((Few.ofD k).mul Few.s0').mul (Few.ofD k')).mul Few.s0').mono (by omega), by simp [S.πa]⟩
  have h4 := S.few_points2 H nb h71 hN C h3 he
  rcases O.h57 with rfl | rfl
  · rw [if_neg (by norm_num)]
    rcases h4 with h4 | h4
    · omega
    · by_contra h5
      have h6 : (23 : ℤ) ≤ C.card := by exact_mod_cast not_le.1 h5
      norm_num at h4
      nlinarith
  · rw [if_pos rfl]
    rcases h4 with h4 | h4
    · omega
    · by_contra h5
      have h6 : (37 : ℤ) ≤ C.card := by exact_mod_cast not_le.1 h5
      norm_num at h4
      nlinarith

/-- Condition (Z2) -/
theorem cut57 (S : Ps cs a b c χ π) (O : OkS a b c l m) (hT : TabH a b c m T V E) (hV : Bd m V E) (X : Odd3 χ a b c)
    {Z : Finset (G ⧸ 𝔻)} (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c 𝔻) (H : Pts a b c 𝔻) (B : Finset (G ⧸ 𝔻))
    (h : ∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧ (outGraph a b 𝔻 Z).Reachable x y) : Z2 a b 𝔻 Z B := by
  have hN : Nat.card 𝔻 = 2 * m := by rw [← O.hm]; exact PathTheorem.card_dihedral O.I
  refine S.cut_of hZ H hN (fun C h2 h3 he hC hf => ?_) B h
  have h22 := small57 S.toQu O hT hV X H C h3 he
  refine count O hT hV X H C h2 h22 (by simpa [esc] using he) ?_
  have h8 := S.lonely hZ H hC
  rcases O.h57 with rfl | rfl <;> norm_num <;> omega
end

end OrderFiveSeven
