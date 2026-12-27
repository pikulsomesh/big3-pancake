import OrderFive.Paths
import OrderFive.Count

/-! The sum of the bounds of `Paths.lean` over the points of the set `C`: a set with 2 to 22 points has more than 64
elements that leave it, or more than 8 elements in triples with only one point in `C`. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace OrderFive

universe u

open OrderSix PathTheorem HardCase Finset Classical

variable {G : Type u} [Group G] {a b c : G}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "D[" x "]" => ev a b c (dw x)

section
variable [Fintype G] (O : Ok a b c 5 5)
include O

/-- the exits of the point `gD` to `C` -/
noncomputable def exits (a b c : G) (C : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))) (g : G) : Finset ℕ :=
  (range 10).filter fun x => QuotientGroup.mk (g * ev a b c (dw x) * a) ∈ C

omit O [Fintype G] in
lemma mem_exits {C : Finset (G ⧸ 𝔻)} {g : G} {x : ℕ} :
    x ∈ exits a b c C g ↔ x < 10 ∧ ((g * D[x] * a : G) : G ⧸ 𝔻) ∈ C := by
  rw [exits, mem_filter, mem_range]

/-- sums over points and numbers of elements of `D` are sums over `G` -/
lemma flags (C : Finset (G ⧸ 𝔻)) (P : G → Prop) [DecidablePred P] :
    ∑ p ∈ C, ((range 10).filter fun x => P (p.out * D[x])).card = (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ P g).card := by
  have hout : ∀ p : G ⧸ 𝔻, ((p.out : G) : G ⧸ 𝔻) = p := fun p => QuotientGroup.out_eq' p
  rw [← card_sigma]
  refine card_bij (fun x _ => x.1.out * D[x.2]) ?_ ?_ ?_
  · rintro ⟨p, x⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.1 h
    refine mem_filter.2 ⟨mem_univ _, ?_, (mem_filter.1 h2).2⟩
    rw [QuotientGroup.mk_mul_of_mem _ (dw_mem O x), hout]; exact h1
  · rintro ⟨p, x⟩ h ⟨q, y⟩ h' e
    have hx := mem_range.1 (mem_filter.1 (mem_sigma.1 h).2).1
    have hy := mem_range.1 (mem_filter.1 (mem_sigma.1 h').2).1
    simp only at e hx hy
    have k : p = q := by
      rw [← hout p, ← hout q, ← QuotientGroup.mk_mul_of_mem _ (dw_mem O x), e, QuotientGroup.mk_mul_of_mem _ (dw_mem O y)]
    subst k
    rw [D_inj O hx hy (mul_left_cancel e)]
  · intro g hg
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
    have h3 : ((g : G ⧸ 𝔻).out)⁻¹ * g ∈ 𝔻 := QuotientGroup.eq.1 (hout _)
    obtain ⟨x, hx, hx'⟩ := D_ex O h3
    have h4 : (g : G ⧸ 𝔻).out * D[x] = g := by rw [hx', mul_inv_cancel_left]
    exact ⟨⟨(g : G ⧸ 𝔻), x⟩, mem_sigma.2 ⟨h1, mem_filter.2 ⟨mem_range.2 hx, by rw [h4]; exact h2⟩⟩, h4⟩

/-- the second steps `e + 2` from the exit `x`: all exits but `x` and its partner -/
lemma second (C : Finset (G ⧸ 𝔻)) (g : G) {x : ℕ} (hx : x < 10) (h : x ∈ exits a b c C g) :
    ((range 8).filter fun e => ((g * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card + 1 + (if sw x ∈ exits a b c C g then 1 else 0) =
      (exits a b c C g).card := by
  have h1 : (exits a b c C g).card = ((range 10).filter fun y => ((g * D[x] * D[y] * a : G) : G ⧸ 𝔻) ∈ C).card := by
    symm
    refine card_bij (fun y _ => mulD x y) ?_ ?_ ?_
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
      have e : D[mulD (invD x) z] = (D[x])⁻¹ * D[z] := D_inv_mul O hx h1
      refine ⟨mulD (invD x) z, mem_filter.2 ⟨mem_range.2 (mulD_lt O _ _), ?_⟩, ?_⟩
      · rw [e, mul_assoc g, mul_inv_cancel_left]; exact h2
      · refine D_inj O (mulD_lt O _ _) h1 ?_
        rw [ev_mulD O _ (mulD_lt O _ _), e, mul_inv_cancel_left]
  rw [h1, card_filter, card_filter, show (10 : ℕ) = 8 + 1 + 1 by rfl, sum_range_succ' _ (8 + 1), sum_range_succ' _ 8]
  have h2 : ((g * D[x] * D[0] * a : G) : G ⧸ 𝔻) ∈ C := by rw [ev_dw0, mul_one]; exact (mem_exits.1 h).2
  have h3 : sw x ∈ exits a b c C g ↔ ((g * D[x] * D[0 + 1] * a : G) : G ⧸ 𝔻) ∈ C := by
    rw [mem_exits, D_sw O.I, zero_add, ev_dw1, ← mul_assoc]; exact ⟨fun h => h.2, fun h => ⟨sw_lt hx, h⟩⟩
  rw [if_pos h2]
  simp only [h3, add_assoc, Nat.reduceAdd]
  rw [add_comm (1 : ℕ)]


/-- pairs of steps inside `C`, counted from the first and from the middle point -/
lemma pairs (H : Pts a b c 𝔻) (C : Finset (G ⧸ 𝔻)) :
    ∑ p ∈ C, ((exits a b c C p.out ×ˢ range 8).filter fun x =>
      ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C).card =
    ∑ p ∈ C, ∑ x ∈ exits a b c C p.out, ((range 8).filter fun e =>
      ((p.out * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card := by
  have L : ∀ (Q : G → ℕ → Prop) [∀ g e, Decidable (Q g e)], ∑ p ∈ C, ((exits a b c C p.out ×ˢ range 8).filter fun x => Q (p.out * D[x.1]) x.2).card =
      ∑ e ∈ range 8, (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∈ C ∧ Q g e).card := by
    intro Q _
    have h1 : ∀ e ∈ range 8, (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∈ C ∧ Q g e).card =
        ∑ p ∈ C, ((range 10).filter fun x => ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∈ C ∧ Q (p.out * D[x]) e).card := fun e _ =>
      (flags O C fun g => ((g * a : G) : G ⧸ 𝔻) ∈ C ∧ Q g e).symm
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter, sum_product_right]
    refine sum_congr rfl fun e _ => ?_
    rw [exits, sum_filter, card_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h1 : ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∈ C <;> simp [h1]
  have L2 : ∑ p ∈ C, ∑ x ∈ exits a b c C p.out, ((range 8).filter fun e => ((p.out * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card =
      ∑ p ∈ C, ((exits a b c C p.out ×ˢ range 8).filter fun x => ((p.out * D[x.1] * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C).card := by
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
noncomputable def partners (a b c : G) (C : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))) (g : G) : Finset ℕ :=
  (range 10).filter fun x => x ∈ exits a b c C g ∧ sw x ∈ exits a b c C g
noncomputable def lone (a b c : G) (C : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G))) (g : G) : Finset ℕ :=
  (range 10).filter fun x => x ∉ exits a b c C g ∧ sw x ∉ exits a b c C g

/-- the two inequalities at one point -/
lemma ineq_at {Dl : List ℕ} (h : ineqs Dl = true) (C : Finset (G ⧸ 𝔻)) (g : G) :
    ∃ s, (∀ d < 10, bit s d = true → d ∈ exits a b c C g) ∧
      38 + 18 * (exits a b c C g).card + 2 * (partners a b c C g).card ≤ 2 * (popc 91 (nbit (cMask Dl s)) + (exits a b c C g).card ^ 2)
        + 9 * (lone a b c C g).card ∧
      14 * (exits a b c C g).card + (partners a b c C g).card ≤ popc 91 (nbit (cMask Dl s)) + (exits a b c C g).card ^ 2
        + 2 * (lone a b c C g).card + 6 := by
  set S := exits a b c C g with hS
  have hS' : ∀ x ∈ S, x < 10 := fun x hx => (mem_exits.1 hx).1
  set s := bits S.toList with hs
  have hb : ∀ d, Nat.testBit s d = true ↔ d ∈ S := fun d => by rw [hs, testBit_bits, mem_toList]
  have hlt : s < 1024 := by
    refine Nat.lt_pow_two_of_testBit (n := 10) s fun i hi => ?_
    by_contra h
    rw [Bool.not_eq_false, hb] at h
    exact absurd (hS' i h) (by omega)
  have hn : ∀ d, nbit s d = if d ∈ S then 1 else 0 := fun d => by rw [nbit_eq]; simp only [hb]
  have h1 := allN_spec (allN_spec h (show s / 32 < 32 by omega)) (show s % 32 < 32 by omega)
  simp only [Nat.div_add_mod] at h1
  have e1 : popc 10 (nbit s) = S.card := by
    rw [popc_card 10 (fun d => d ∈ S) _ fun d _ => hn d]
    refine congrArg card (Finset.ext fun x => ?_)
    rw [mem_filter, mem_range]; exact ⟨fun h => h.2, fun h => ⟨hS' x h, h⟩⟩
  have e2 : popc 10 (fun x => Nat.mul (nbit s x) (nbit s (sw x))) = (partners a b c C g).card := by
    refine popc_card 10 (fun x => x ∈ S ∧ sw x ∈ S) _ fun d _ => ?_
    change nbit s d * nbit s (sw d) = _
    rw [hn, hn]; by_cases h1 : d ∈ S <;> by_cases h2 : sw d ∈ S <;> simp [h1, h2]
  have e3 : popc 10 (fun x => Nat.mul (1 - nbit s x) (1 - nbit s (sw x))) = (lone a b c C g).card := by
    refine popc_card 10 (fun x => x ∉ S ∧ sw x ∉ S) _ fun d _ => ?_
    change (1 - nbit s d) * (1 - nbit s (sw d)) = _
    rw [hn, hn]; by_cases h1 : d ∈ S <;> by_cases h2 : sw d ∈ S <;> simp [h1, h2]
  rw [ineq, e1, e2, e3, Bool.and_eq_true] at h1
  obtain ⟨h1, h2⟩ := h1
  replace h1 : 38 + (18 * S.card + 2 * (partners a b c C g).card) ≤ 2 * (popc 91 (nbit (cMask Dl s)) + S.card * S.card) + 9 * (lone a b c C g).card :=
    Nat.le_of_ble_eq_true h1
  replace h2 : 14 * S.card + (partners a b c C g).card ≤ popc 91 (nbit (cMask Dl s)) + S.card * S.card + (2 * (lone a b c C g).card + 6) :=
    Nat.le_of_ble_eq_true h2
  refine ⟨s, fun d _ h => by rw [bit_eq, hb] at h; exact h, ?_, ?_⟩ <;> rw [pow_two] <;> omega

/-- few neighbours in `C` leave many triples without another point of `C` -/
lemma lone_le (C : Finset (G ⧸ 𝔻)) (g : G) : 10 ≤ (lone a b c C g).card + 2 * (exits a b c C g).card := by
  set S := exits a b c C g with hS
  have h1 : range 10 ⊆ lone a b c C g ∪ (S ∪ S.image sw) := by
    intro x hx
    have ss : ∀ y ∈ range 10, sw (sw y) = y := by decide
    by_cases h1 : x ∈ S
    · exact mem_union_right _ (mem_union_left _ h1)
    by_cases h2 : sw x ∈ S
    · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨_, h2, ss x hx⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h1, h2⟩)
  have h2 := card_le_card h1
  rw [card_range] at h2
  have h3 := card_union_le (lone a b c C g) (S ∪ S.image sw)
  have h4 := card_union_le S (S.image sw)
  have h5 : (S.image sw).card ≤ S.card := card_image_le
  omega

/-- the exits lead to different points -/
lemma exits_lt (C : Finset (G ⧸ 𝔻)) {p : G ⧸ 𝔻} (hp : p ∈ C) : (exits a b c C p.out).card + 1 ≤ C.card := by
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
    exact a_not O ((Subgroup.mul_mem_cancel_left _ (dw_mem O x)).1 h3)
  · intro x hx y hy h
    have hx := (mem_exits.1 (mem_coe.1 hx)).1
    have hy := (mem_exits.1 (mem_coe.1 hy)).1
    have h1 := QuotientGroup.eq.1 h
    by_contra hne
    refine free' O (x := mulD (invD x) y) (fun h0 => hne ?_) (mulD_lt O _ _) ?_
    · have h4 := D_inv_mul O hx hy
      rw [h0, ev_dw0] at h4
      exact D_inj O hx hy (inv_mul_eq_one.1 h4.symm)
    · convert h1 using 1
      rw [D_inv_mul O hx hy]; simp only [mul_inv_rev, ia, mul_assoc, inv_mul_cancel_left]

omit O [Fintype G] [Group G] in
lemma count_arith5 {n : ℤ} (h1 : 3 ≤ n) (h2 : n ≤ 22) (h3 : 19 * n ≤ n ^ 2 + 36) (h4 : 44 * n ≤ n ^ 2 + 336) : False := by
  interval_cases n <;> omega

variable {χ : G →* ℤˣ} (X : Odd3 χ a b c) (hgen : Subgroup.closure {a, b, c} = ⊤) (hne : ¬ HC a b c)
include X hgen hne

lemma set_all : ∃ k < 11, ∀ i, Hol a b c i → bit (cliques.getD k 0) i = true := by
  obtain ⟨m, hm, h⟩ := clique O X hgen hne
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  exact ⟨k, hk, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using h⟩

omit O X hgen hne [Fintype G] [Group G] in
lemma setOk_all : ∀ k < 11, setOk k = true := by
  intro k hk
  interval_cases k
  exacts [set0_ok, set1_ok, set2_ok, set3_ok, set4_ok, set5_ok, set6_ok, set7_ok, set8_ok, set9_ok, set10_ok]

/-- **Lemma 2 (b)**, the count -/
theorem count5 (H : Pts a b c 𝔻) (C : Finset (G ⧸ 𝔻)) (h2 : 2 ≤ C.card) (h22 : C.card ≤ 22)
    (he : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C).card ≤ 64)
    (hz : (univ.filter fun g : G => (g : G ⧸ 𝔻) ∈ C ∧ ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C).card ≤ 8) :
    False := by
  obtain ⟨k, hk, hm⟩ := set_all O X hgen hne
  have hs := setOk_all k hk
  simp only [setOk, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨s3, s4⟩, hD⟩, hI⟩, -⟩ := hs
  have hout : ∀ p : G ⧸ 𝔻, ((p.out : G) : G ⧸ 𝔻) = p := fun p => QuotientGroup.out_eq' p
  -- the sum of the elements that leave `C`
  have he' : ∑ p ∈ C, (10 - (exits a b c C p.out).card : ℤ) ≤ 64 := by
    rw [← flags O C fun g => ((g * a : G) : G ⧸ 𝔻) ∉ C] at he
    have h : ∀ p ∈ C, (10 - (exits a b c C p.out).card : ℤ) = ((range 10).filter fun x => ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∉ C).card := by
      intro p _
      have := card_filter_add_card_filter_not (s := range 10) (fun x => ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∈ C)
      rw [card_range] at this
      have h := congrArg (Nat.cast (R := ℤ)) this
      push_cast at h; rw [exits]; linarith
    rw [sum_congr rfl h]; exact_mod_cast he
  have hz' : ∑ p ∈ C, ((lone a b c C p.out).card : ℤ) ≤ 8 := by
    rw [← flags O C fun g => ((g * a : G) : G ⧸ 𝔻) ∉ C ∧ ((g * b * a : G) : G ⧸ 𝔻) ∉ C] at hz
    have h : ∀ p ∈ C, (lone a b c C p.out).card = ((range 10).filter fun x => ((p.out * D[x] * a : G) : G ⧸ 𝔻) ∉ C ∧
        ((p.out * D[x] * b * a : G) : G ⧸ 𝔻) ∉ C).card := by
      intro p _
      rw [lone]
      refine congrArg card (filter_congr fun x hx => ?_)
      have hx := mem_range.1 hx
      rw [mem_exits, mem_exits, D_sw O.I, ← mul_assoc]
      simp only [hx, sw_lt hx, true_and]
    rw [← sum_congr rfl h] at hz; exact_mod_cast hz
  -- the number of paths that stay in `C`
  have hP : ∀ p ∈ C, ∑ x ∈ exits a b c C p.out, (((range 8).filter fun e => ((p.out * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card : ℤ) =
      ((exits a b c C p.out).card : ℤ) ^ 2 - (exits a b c C p.out).card - (partners a b c C p.out).card := by
    intro p _
    have h1 : ∀ x ∈ exits a b c C p.out, (((range 8).filter fun e => ((p.out * D[x] * D[e + 2] * a : G) : G ⧸ 𝔻) ∈ C).card : ℤ) =
        (exits a b c C p.out).card - 1 - (if sw x ∈ exits a b c C p.out then 1 else 0) := by
      intro x hx
      rw [← second O C p.out (mem_exits.1 hx).1 hx]; push_cast; ring
    have h3 : (∑ x ∈ exits a b c C p.out, (if sw x ∈ exits a b c C p.out then 1 else 0) : ℤ) = (partners a b c C p.out).card := by
      rw [partners, ← filter_filter, card_filter]
      have : (range 10).filter (fun x => x ∈ exits a b c C p.out) = exits a b c C p.out := by
        ext x; rw [mem_filter, mem_range]; exact ⟨fun h => h.2, fun h => ⟨(mem_exits.1 h).1, h⟩⟩
      rw [this]; push_cast; rfl
    rw [sum_congr rfl h1, sum_sub_distrib, h3, sum_const, nsmul_eq_mul]; ring
  have hpairs := pairs O H C
  have hsum : ∑ p ∈ C, (((exits a b c C p.out ×ˢ range 8).filter fun x =>
      ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C).card : ℤ) =
      ∑ p ∈ C, (((exits a b c C p.out).card : ℤ) ^ 2 - (exits a b c C p.out).card - (partners a b c C p.out).card) := by
    rw [← sum_congr rfl hP]; exact_mod_cast hpairs
  -- one point
  choose s hs1 hs2 hs3 using fun p : G ⧸ 𝔻 => ineq_at O hI C p.out
  have hn : ∀ p ∈ C, (popc 91 (nbit (cMask (dMask.getD k []) (s p))) : ℤ) ≤ C.card + (8 * (exits a b c C p.out).card -
      ((exits a b c C p.out ×ˢ range 8).filter fun x => ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C).card) := by
    intro p hp
    have h1 := colours_le O X hgen hne hm s3 s4 hD (S := exits a b c C p.out) (fun d hd => (mem_exits.1 hd).1) (hs1 p) p.out C
      (by rw [hout]; exact hp) (fun d hd => (mem_exits.1 hd).2)
    have h3 := card_filter_add_card_filter_not (s := exits a b c C p.out ×ˢ range 8)
      (fun x => ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C)
    rw [card_product, card_range] at h3
    have h4 : (popc 91 (nbit (cMask (dMask.getD k []) (s p))) : ℤ) ≤ C.card +
      ((exits a b c C p.out ×ˢ range 8).filter fun x => ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∉ C).card := by
      exact_mod_cast h1
    have h5 : ((((exits a b c C p.out ×ˢ range 8).filter fun x => ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∈ C).card : ℤ) +
      ((exits a b c C p.out ×ˢ range 8).filter fun x => ((p.out * D[x.1] * a * D[x.2 + 2] * a : G) : G ⧸ 𝔻) ∉ C).card) =
        (exits a b c C p.out).card * 8 := by exact_mod_cast h3
    linarith
  have hn' := sum_le_sum hn
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hn' hsum he'
  have hs2' := sum_le_sum fun p (_ : p ∈ C) => (Nat.cast_le (α := ℤ)).2 (hs2 p)
  have hs3' := sum_le_sum fun p (_ : p ∈ C) => (Nat.cast_le (α := ℤ)).2 (hs3 p)
  push_cast at hs2' hs3'
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs2' hs3'
  rcases Nat.lt_or_ge 2 C.card with h3 | h3
  · refine count_arith5 (n := C.card) (by exact_mod_cast h3) (by exact_mod_cast h22) ?_ ?_ <;> linarith
  · -- two points
    have h4 : ∀ p ∈ C, (8 : ℤ) ≤ (lone a b c C p.out).card := fun p hp => by
      have h5 := lone_le O C p.out
      have h6 := exits_lt O C hp
      omega
    have h5 := sum_le_sum h4
    rw [sum_const, nsmul_eq_mul] at h5
    have h6 : (2 : ℤ) ≤ C.card := by exact_mod_cast h2
    linarith

/-- at least 71 points at distance at most 2 -/
theorem ball5 (B : Finset (G ⧸ 𝔻)) (hB : ∀ i < 91, pt a b c 1 i ∈ B) : 71 ≤ B.card := by
  obtain ⟨k, hk, hm⟩ := set_all O X hgen hne
  have hs := setOk_all k hk
  simp only [setOk, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨s3, s4⟩, hD⟩, -⟩, h71⟩ := hs
  refine (Nat.le_of_ble_eq_true h71).trans ((popc_mask hD (S := range 10) fun d hd _ => mem_range.2 hd).trans ?_)
  have hlt := pathSet_lt (S := range 10) fun d hd => mem_range.1 hd
  refine (card_image_le_of _ _ _ fun i hi j hj h => compat O X hgen hne hm s3 s4 1 (hlt i hi) (hlt j hj) h).trans ?_
  exact card_le_card fun p hp => by obtain ⟨i, hi, rfl⟩ := mem_image.1 hp; exact hB i (hlt i hi)
end

end OrderFive
