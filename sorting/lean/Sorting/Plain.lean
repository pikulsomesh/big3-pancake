import Sorting.Model

/-!
# Plain stacks: the fewest Big-3 flips, up to `O(n log² n)`

Main result: `Big3Sort.plain_bounds`. The definitions to read are `flip`, `SortsPlain`, `fewestFlips`,
`CircleSwap`, `SwapChain`, `SortedCircle` and `fewestSwaps`.
-/

namespace Big3Sort
open List Letter

/-! ## Definitions -/

/-- `flip k p` reverses the top `k` pancakes of the stack `p`. -/
def flip (k : ℕ) (p : List ℕ) : List ℕ := (p.take k).reverse ++ p.drop k

/-- The flip lengths `w`, all equal to `n`, `n - 1` or `n - 2`, sort the stack `p` into `1, 2, …, n`. -/
def SortsPlain (n : ℕ) (p : List ℕ) (w : List ℕ) : Prop :=
  (∀ k ∈ w, k = n ∨ k = n - 1 ∨ k = n - 2) ∧ w.foldl (fun q k => flip k q) p = range' 1 n

/-- `d(p)`: the least number of Big-3 flips that sort `p`. -/
noncomputable def fewestFlips (n : ℕ) (p : List ℕ) : ℕ := sInf {d | ∃ w, SortsPlain n p w ∧ w.length = d}

/-- Two circles (lists up to rotation) that differ by swapping two neighbours. -/
def CircleSwap (p q : List ℕ) : Prop := ∃ x y t, p ~r x :: y :: t ∧ q ~r y :: x :: t

/-- `q` arises from `p` by `m` swaps of circular neighbours. -/
def SwapChain : ℕ → List ℕ → List ℕ → Prop
  | 0, p, q => p = q
  | m + 1, p, q => ∃ r, CircleSwap p r ∧ SwapChain m r q

/-- A rotation or reflection of the sorted circle. -/
def SortedCircle (n : ℕ) (q : List ℕ) : Prop := q ~r range' 1 n ∨ q ~r (range' 1 n).reverse

/-- `M(p)`: the least number of swaps of circular neighbours that sort the circle. -/
noncomputable def fewestSwaps (n : ℕ) (p : List ℕ) : ℕ := sInf {m | ∃ q, SwapChain m p q ∧ SortedCircle n q}

/-! ## Flip lengths and letters -/

theorem letters_of_lengths {n : ℕ} (w : List ℕ) (h : ∀ k ∈ w, k = n ∨ k = n - 1 ∨ k = n - 2) :
    ∃ v : List Letter, w = v.map (Letter.len n) := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons k w ih =>
    obtain ⟨v, rfl⟩ := ih fun x hx => h x (mem_cons_of_mem _ hx)
    rcases h k mem_cons_self with rfl | rfl | rfl
    · exact ⟨A :: v, rfl⟩
    · exact ⟨B :: v, rfl⟩
    · exact ⟨C :: v, rfl⟩

theorem lengths_ok {n : ℕ} (v : List Letter) : ∀ k ∈ v.map (Letter.len n), k = n ∨ k = n - 1 ∨ k = n - 2 := by
  intro k hk
  obtain ⟨l, _, rfl⟩ := mem_map.1 hk
  cases l <;> simp [Letter.len]

theorem foldl_len {α : Type*} {ν : α → α} {n : ℕ} (p : List α) (v : List Letter) :
    (v.map (Letter.len n)).foldl (fun q k => gflip ν k q) p = gflips ν n p v := by
  rw [foldl_map]; rfl

theorem flip_eq (k : ℕ) (p : List ℕ) : flip k p = gflip id k p := by simp [flip, gflip]

theorem flip_foldl {n : ℕ} (p : List ℕ) (v : List Letter) :
    (v.map (Letter.len n)).foldl (fun q k => flip k q) p = gflips id n p v := by
  simp only [flip_eq]; exact foldl_len p v

/-! ## The sorted circle and the circle of a stack -/

/-- The sorted plain circle on the line. -/
def plainT (n : ℕ) (x : ℤ) : ℕ := (x % n).toNat + 1

theorem mod_eq_iff {n x y : ℤ} : x % n = y % n ↔ n ∣ x - y := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

theorem plainT_line {n : ℕ} (hn : 3 ≤ n) : Line n 1 id (plainT n) := by
  refine ⟨hn, .inl rfl, fun _ => rfl, fun x => by simp [plainT], fun x y => ?_⟩
  have a := Int.emod_nonneg x (by omega : (n : ℤ) ≠ 0)
  have b := Int.emod_nonneg y (by omega : (n : ℤ) ≠ 0)
  rw [mul_one, ← mod_eq_iff]
  simp only [plainT]; omega

theorem plainT_sorted {n : ℕ} : sortedOf n (plainT n) = range' 1 n := by
  apply ext_getElem
  · simp [sortedOf]
  · intro i h1 h2
    simp only [sortedOf, length_map, length_range] at h1
    have : (i : ℤ) % n = i := Int.emod_eq_of_lt (by omega) (by omega)
    simp [sortedOf, plainT, this]; omega

/-- A lift given by its values on one window. -/
theorem aff_of_window {n : ℤ} (hn : 0 < n) (g : ℤ → ℤ)
    (h : ∀ r s, 0 ≤ r → r < n → 0 ≤ s → s < n → n ∣ g r - g s → r = s) :
    Aff n fun x => g (x % n) + n * (x / n) := by
  refine ⟨fun x => ?_, fun x y hd => ?_⟩
  · have := fl_add_mul hn x 1
    rw [mul_one] at this
    simp only [Int.add_emod_right, this]; ring
  · have : n ∣ g (x % n) - g (y % n) := by
      have a := dvd_sub hd (Dvd.intro (x / n - y / n) rfl : n ∣ n * (x / n - y / n))
      convert a using 1; ring
    exact mod_eq_iff.1 (h _ _ (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn) (Int.emod_nonneg _ hn.ne')
      (Int.emod_lt_of_pos _ hn) this)

theorem getD_lt {α : Type*} {p : List α} {i : ℕ} (h : i < p.length) (d : α) : p.getD i d = p[i] := by simp [h]

/-- The circle of a plain stack on the line. -/
def plainF (n : ℕ) (p : List ℕ) (x : ℤ) : ℕ := p.getD (x % n).toNat 0

theorem plainF_read {n : ℕ} {p : List ℕ} (hp : p.length = n) : rd n (plainF n p, -1, true) = p := by
  apply ext_getElem
  · simp [rd, hp]
  · intro i h1 h2
    have : (i : ℤ) % n = i := Int.emod_eq_of_lt (by omega) (by omega)
    simp [rd, plainF, this, h2]

theorem plainF_tw {n : ℕ} {p : List ℕ} : Tw n id (plainF n p) := fun x => by simp [plainF]

theorem plainF_lift {n : ℕ} (hn : 3 ≤ n) {p : List ℕ} (hp : p ~ range' 1 n) :
    ∃ e, Aff n e ∧ plainF n p = fun x => plainT n (e x) := by
  have hl : p.length = n := by simpa using hp.length_eq
  have hd : p.Nodup := hp.nodup_iff.2 nodup_range'
  have hv : ∀ r : ℤ, 0 ≤ r → r < n → 1 ≤ p.getD r.toNat 0 ∧ p.getD r.toNat 0 ≤ n := by
    intro r h0 h1
    have h2 : r.toNat < p.length := by omega
    have := hp.mem_iff.1 (getElem_mem h2)
    rw [getD_lt h2]
    simp at this; omega
  refine ⟨_, aff_of_window (n := n) (by omega) (fun r => (p.getD r.toNat 0 : ℤ) - 1) ?_, ?_⟩
  · intro r s h0 h1 h2 h3 h4
    have a := hv r h0 h1
    have b := hv s h2 h3
    have : p.getD r.toNat 0 = p.getD s.toNat 0 := by
      by_contra q
      exact not_dvd_window (c := 0) (n := n) (x := (p.getD r.toNat 0 : ℤ) - 1) (y := (p.getD s.toNat 0 : ℤ) - 1)
        (by omega) (by omega) (by omega) h4
    rw [getD_lt (by omega), getD_lt (by omega), hd.getElem_inj_iff] at this
    omega
  · funext x
    have a := hv (x % n) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))
    simp only [plainT, plainF, Int.add_mul_emod_self_left]
    rw [Int.emod_eq_of_lt (a := (p.getD (x % n).toNat 0 : ℤ) - 1) (by omega) (by omega)]; omega

/-! ## Swaps on the circle -/

/-- One turn of the circle, read from place `g`. -/
def win (n : ℕ) (f : ℤ → ℕ) (g : ℤ) : List ℕ := (List.range n).map fun i : ℕ => f (g + i)

theorem periodic {n : ℕ} {f : ℤ → ℕ} (hf : Tw n id f) {x y : ℤ} (h : (n : ℤ) ∣ x - y) : f x = f y := by
  obtain ⟨k, hk⟩ := h
  rw [show x = y + n * k by linarith]
  clear hk
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [show y + n * ((i : ℤ) + 1) = (y + n * i) + n by ring, hf, ih]; rfl
  | pred i ih => rw [← ih, show y + n * (-(i : ℤ)) = (y + n * (-(i : ℤ) - 1)) + n by ring, hf]; rfl

theorem win_rotate {n : ℕ} {f : ℤ → ℕ} (hf : Tw n id f) (g : ℤ) (k : ℕ) :
    (win n f g).rotate k = win n f (g + k) := by
  apply ext_getElem
  · simp [win]
  · intro i h1 h2
    simp only [win, getElem_rotate, getElem_map, getElem_range, length_map, length_range]
    refine periodic hf ⟨-(((i + k) / n : ℕ) : ℤ), ?_⟩
    have := Nat.div_add_mod (i + k) n
    zify at this ⊢
    linarith

theorem win_of_rot {n : ℕ} {f : ℤ → ℕ} (hf : Tw n id f) {g : ℤ} {q : List ℕ} (h : win n f g ~r q) :
    ∃ g', q = win n f g' := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨_, win_rotate hf g k⟩

theorem win_rot {n : ℕ} (hn : 0 < n) {f : ℤ → ℕ} (hf : Tw n id f) (g g' : ℤ) : win n f g ~r win n f g' := by
  refine ⟨((g' - g) % n).toNat, ?_⟩
  rw [win_rotate hf]
  refine map_congr_left fun i _ => periodic hf ⟨-((g' - g) / n), ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have := Int.mul_ediv_add_emod (g' - g) n
  linarith

theorem win_two {n : ℕ} (hn : 3 ≤ n) (f : ℤ → ℕ) (g : ℤ) :
    ∃ t, win n f g = f g :: f (g + 1) :: t ∧ win n (sw n (g + 1) f) g = f (g + 1) :: f g :: t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨(List.range m).map fun i : ℕ => f (g + (i + 2)), ?_, ?_⟩
  · simp [win, range_succ_eq_map, Function.comp_def, add_assoc]
  · have e1 : sw ((m + 2 : ℕ) : ℤ) (g + 1) f g = f (g + 1) := by
      have := sw_left (n := (m + 2 : ℕ)) (by omega) (g + 1) f
      rwa [add_sub_cancel_right] at this
    have e2 : sw ((m + 2 : ℕ) : ℤ) (g + 1) f (g + 1) = f g := by rw [sw_right, add_sub_cancel_right]
    have e3 : ∀ i ∈ List.range m, sw ((m + 2 : ℕ) : ℤ) (g + 1) f (g + (i + 2)) = f (g + (i + 2)) := by
      intro i hi
      rw [List.mem_range] at hi
      exact sw_window (L := g) f (by omega) (by push_cast; omega) (by omega) (by omega)
    rw [← map_congr_left e3]
    simp only [win, range_succ_eq_map, map_cons, map_map, Function.comp_def, Nat.cast_zero, add_zero, e1]
    simp only [zero_add, Nat.cast_one, Nat.succ_eq_add_one, e2]
    simp [add_assoc]

theorem mirT_rev {n : ℕ} (hn : 3 ≤ n) : win n (mir (plainT n)) 0 = (range' 1 n).reverse := by
  rw [← plainT_sorted]
  apply ext_getElem
  · simp [win, sortedOf]
  · intro i h1 h2
    simp only [win, length_map, length_range] at h1
    simp only [win, sortedOf, getElem_map, getElem_range, getElem_reverse, length_map, length_range, mir]
    exact periodic (plainT_line hn).tw ⟨-1, by omega⟩

theorem winT {n : ℕ} : win n (plainT n) 0 = range' 1 n := by
  rw [← plainT_sorted]; simp [win, sortedOf]

/-- A chain of `m` swaps gives a lift with at most `m` crossings. -/
theorem lift_of_chain {n : ℕ} (hn : 3 ≤ n) (m : ℕ) : ∀ (q q' : List ℕ) (f : ℤ → ℕ) (g : ℤ), Tw n id f →
    q = win n f g → SwapChain m q q' → SortedCircle n q' →
    ∃ T0 e, Two (plainT n) T0 ∧ Aff n e ∧ f = (fun x => T0 (e x)) ∧ N n e ≤ 2 * m := by
  have hT := plainT_line hn
  induction m with
  | zero =>
    rintro q q' f g hf rfl rfl hs
    have base : ∀ T0, Two (plainT n) T0 → win n f g ~r win n T0 0 →
        ∃ T0 e, Two (plainT n) T0 ∧ Aff n e ∧ f = (fun x => T0 (e x)) ∧ N n e ≤ 2 * ((0 : ℕ) : ℤ) := by
      intro T0 h0 hr
      have hT0 := (hT.two h0).tw
      obtain ⟨g', hg⟩ := win_of_rot hT0 hr.symm
      refine ⟨T0, fun x => x + (g' - g), h0, ⟨fun x => by ring, fun x y h => by simpa using h⟩, ?_, by
        rw [N_shift]; simp⟩
      refine hf.ext (g := fun x => T0 (x + (g' - g))) (fun x => ?_) (fun _ => rfl) (by omega) g fun i hi => ?_
      · show T0 (x + n + (g' - g)) = _
        rw [show x + n + (g' - g) = x + (g' - g) + n by ring]; exact hT0 _
      · have := map_inj_left.1 hg i (mem_range.2 hi)
        rw [this]
        show T0 _ = T0 _
        congr 1; ring
    rcases hs with hs | hs
    · exact base _ (.inl rfl) (by rwa [winT])
    · exact base _ (.inr rfl) (by rwa [mirT_rev hn])
  | succ m ih =>
    rintro q q' f g hf rfl ⟨r, ⟨x, y, t, h1, h2⟩, hc⟩ hs
    obtain ⟨g1, hg1⟩ := win_of_rot hf h1
    obtain ⟨t', a, b⟩ := win_two hn f g1
    rw [a] at hg1
    simp only [cons.injEq] at hg1
    obtain ⟨rfl, rfl, rfl⟩ := hg1
    rw [← b] at h2
    have hf' : Tw n id (sw n (g1 + 1) f) := hf.sw hn _
    obtain ⟨g2, hg2⟩ := win_of_rot hf' h2.symm
    obtain ⟨T0, e, i1, i2, i3, i4⟩ := ih r q' _ g2 hf' hg2 hc hs
    refine ⟨T0, sw n (g1 + 1) e, i1, i2.sw (by omega) _, ?_, ?_⟩
    · have := congrArg (sw (n : ℤ) (g1 + 1)) i3
      rw [sw_sw (by omega)] at this
      rw [this]; funext x
      rw [sw_eq_comp (n := n) _ (fun x => T0 (e x)), sw_eq_comp (n := n) _ e]
    · have := N_sw_le i2 (by omega) (g1 + 1)
      push_cast; linarith

/-- A lift with `m` crossings gives a chain of `m` swaps. -/
theorem chain_of_lift {n : ℕ} (hn : 3 ≤ n) {T0 : ℤ → ℕ} (h0 : Two (plainT n) T0) (m : ℕ) :
    ∀ (e : ℤ → ℤ) (g : ℤ), Aff n e → N n e = 2 * m →
    ∃ q', SwapChain m (win n (fun x => T0 (e x)) g) q' ∧ SortedCircle n q' := by
  have hT0 := ((plainT_line hn).two h0).tw
  induction m with
  | zero =>
    intro e g he hN
    refine ⟨_, rfl, ?_⟩
    rcases desc_or_sorted he (by omega) with ⟨c, hc⟩ | ⟨r, hr⟩
    · have := N_sw_desc he (by omega) hc
      have := N_nonneg (n := n) (e := sw n c e)
      simp at hN; omega
    · have : win n (fun x => T0 (e x)) g = win n T0 (g + r) := by
        rw [hr]; refine map_congr_left fun i _ => ?_
        simp only; congr 1; ring
      rw [this]
      have h2 := win_rot (by omega) hT0 (g + r) 0
      rcases h0 with rfl | rfl
      · left; rwa [winT] at h2
      · right; rwa [mirT_rev hn] at h2
  | succ m ih =>
    intro e g he hN
    rcases desc_or_sorted he (by omega) with ⟨c, hc⟩ | ⟨r, hr⟩
    · have h1 := N_sw_desc he (by omega) hc
      obtain ⟨q', h2, h3⟩ := ih (sw n c e) (c - 1) (he.sw (by omega) c) (by push_cast at hN; linarith)
      refine ⟨q', ⟨_, ?_, h2⟩, h3⟩
      have hf : Tw n id (fun x => T0 (e x)) := fun x => by simp only [he.per]; exact hT0 _
      obtain ⟨t, a, b⟩ := win_two hn (fun x => T0 (e x)) (c - 1)
      rw [sub_add_cancel] at a b
      refine ⟨_, _, t, a ▸ win_rot (by omega) hf g (c - 1), ?_⟩
      rw [← b]
      have : (fun x => T0 (sw n c e x)) = sw n c fun x => T0 (e x) := by
        funext x; rw [sw_eq_comp (n := n) _ (fun x => T0 (e x)), sw_eq_comp (n := n) _ e]
      rw [this]
    · rw [hr, N_shift] at hN; push_cast at hN; omega

/-- The bounds with everything that the proof gives; `m` is `M(p)`. -/
theorem plain_core {n : ℕ} (hn : 3 ≤ n) {p : List ℕ} (hp : p ~ range' 1 n) :
    ∃ m : ℕ, fewestSwaps n p = m ∧ (∃ q, SwapChain m p q ∧ SortedCircle n q) ∧
      (∃ T0 e, Two (plainT n) T0 ∧ Best n 1 e ∧ plainF n p = (fun x => T0 (e x)) ∧ N n e = 2 * m) ∧
      (∀ T1 e1, Two (plainT n) T1 → Aff n e1 → plainF n p = (fun x => T1 (e1 x)) → 2 * (m : ℤ) ≤ N n e1) ∧
      (∃ w, SortsPlain n p w ∧ w.length ≤ 2 * m + 172 * Nat.clog 2 n ^ 2 * n) ∧
      ∀ w, SortsPlain n p w → 2 * m ≤ w.length + 1 := by
  have hT := plainT_line hn
  have hl : p.length = n := by simpa using hp.length_eq
  obtain ⟨m, T0, e, h0, h1, h2, h3, h4, ⟨v, v1, v2, _⟩, h6⟩ := main_bounds hT (Nat.clog 2 n)
    (Nat.le_pow_clog (by omega) n) plainF_tw (plainF_lift hn hp)
  rw [plainF_read hl, plainT_sorted] at v1 h6
  have hw : win n (plainF n p) 0 = p := by
    conv_rhs => rw [← plainF_read hl]
    simp [win, rd]
  have hc : ∃ q, SwapChain m p q ∧ SortedCircle n q := by
    have := chain_of_lift hn h0 m e 0 h1.1 h3
    rwa [← h2, hw] at this
  refine ⟨m, le_antisymm (Nat.sInf_le hc) ?_, hc, ⟨T0, e, h0, h1, h2, h3⟩, h4,
    ⟨v.map (Letter.len n), ⟨lengths_ok v, by rw [flip_foldl, v1]⟩, by simpa using v2⟩, fun w ⟨a, b⟩ => ?_⟩
  · refine le_csInf ⟨m, hc⟩ ?_
    rintro m' ⟨q, c1, c2⟩
    obtain ⟨T1, e1, d1, d2, d3, d4⟩ := lift_of_chain hn m' p q (plainF n p) 0 plainF_tw hw.symm c1 c2
    have := h4 T1 e1 d1 d2 d3
    omega
  · obtain ⟨v', rfl⟩ := letters_of_lengths w a
    rw [flip_foldl] at b
    simpa using (h6 v' b).2

/-- **Near-optimal Big-3 sorting of plain stacks.** Every stack `p` of `n ≥ 3` pancakes can be sorted, and
`2 M(p) - 1 ≤ d(p) ≤ 2 M(p) + 172 n (log₂ n)²`, with the logarithm rounded up. -/
theorem plain_bounds {n : ℕ} (hn : 3 ≤ n) {p : List ℕ} (hp : p ~ range' 1 n) :
    (∃ w, SortsPlain n p w ∧ w.length = fewestFlips n p) ∧
    (∃ q, SwapChain (fewestSwaps n p) p q ∧ SortedCircle n q) ∧
    2 * fewestSwaps n p ≤ fewestFlips n p + 1 ∧
    fewestFlips n p ≤ 2 * fewestSwaps n p + 172 * n * Nat.clog 2 n ^ 2 := by
  obtain ⟨m, h1, h2, _, _, ⟨w, h3, h4⟩, h5⟩ := plain_core hn hp
  have hs : fewestFlips n p ∈ {d | ∃ w, SortsPlain n p w ∧ w.length = d} := Nat.sInf_mem ⟨_, w, h3, rfl⟩
  have hle : fewestFlips n p ≤ w.length := Nat.sInf_le ⟨w, h3, rfl⟩
  obtain ⟨w', a, b⟩ := hs
  rw [h1]
  refine ⟨⟨w', a, b⟩, h2, by rw [← b]; exact h5 w' a, hle.trans (h4.trans (le_of_eq (by ring)))⟩

end Big3Sort

#print axioms Big3Sort.plain_bounds
