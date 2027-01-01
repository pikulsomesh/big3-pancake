import PancakeBounds.ThreeRule

/-!
# Shapes given by lists of letters

`Ins.list`: a shape from its blocks and the list of its letters. `Ins.new`: the same if the last block is a pair `s, s + δ`; if two free singles lie crosswise
above it, the longer block `s + 2δ, s + δ, s, s - δ` is taken instead.
-/

namespace Pancake.Three
open Pancake.FT

instance (S : Shape) : Decidable S.Ok := by unfold Shape.Ok; infer_instance
instance (S : Shape) : Decidable S.Inn := by unfold Shape.Inn; infer_instance

theorem gd_lt (L : List ℤ) {i : ℕ} (h : i < L.length) : L.getD i 0 = L[i] := by simp [List.getD_eq_getElem?_getD, h]
theorem gd_app (L L' : List ℤ) {i : ℕ} (h : i < L.length) : (L ++ L').getD i 0 = L.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem gd_app' (L L' : List ℤ) (j : ℕ) : (L ++ L').getD (L.length + j) 0 = L'.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

section
variable {p : Equiv.Perm ℤ} {ψ : ℤ → ℤ} {m : ℤ}

/-- the block `b` consists of the letters `L` at its indices -/
def Lists (L : List ℤ) (b : Bk) : Prop := b.i₀ + b.len ≤ L.length ∧ ∀ j < b.len, L.getD (b.i₀ + j) 0 = b.at' j

theorem Lists.app {L L' : List ℤ} {b : Bk} (h : Lists L b) : Lists (L ++ L') b := by
  refine ⟨by rw [List.length_append]; have := h.1; omega, fun j hj => ?_⟩
  rw [gd_app _ _ (by have := h.1; omega)]; exact h.2 j hj

/-- **Shapes from lists of letters** -/
theorem Ins.list {S : Shape} (good : S.Good) (ok : S.Ok) (inn : S.Inn) (size : S.k ≤ 13) (bks : List Bk) (L : List ℤ) (hL : L.length = S.k)
    (hS : S.blk = bks.map fun b => List.range' b.i₀ b.len) (hg : ∀ b ∈ bks, Lists L b)
    (hdis : bks.Pairwise fun b b' => ∀ x, b.In x → b'.In x → False) (hB : ∀ b ∈ bks, Blk p ψ (fun x => ∀ b ∈ bks, ¬ b.In x) b)
    (mid : m ∈ L) (right : m + 1 ∈ L) (up : ∀ q ∈ S.up, p (L.getD q.1 0) = L.getD q.2 0) (ball : ∀ x ∈ L, Ball p 12 m x)
    (R : List (ℕ × ℕ)) (hR : ∀ r ∈ R, Ex p (fun x => rr ψ x = 0 ∧ x ∉ L) (L.getD r.1 0) (L.getD r.2 0))
    (hst : ∀ pat ∈ S.stuck, ∃ r ∈ R, (r.1, r.2, true) ∈ pat ∧ r.1 < S.k ∧ r.2 < S.k) : ∃ dir, Ins p ψ m S (fun i => L.getD i 0) dir := by
  have hmem : ∀ x, x ∈ L ↔ ∃ i < S.k, L.getD i 0 = x := fun x => by
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨i, hL ▸ hi, by rw [gd_lt _ hi, h]⟩
    · rintro ⟨i, hi, h⟩; exact ⟨i, hL ▸ hi, by rw [gd_lt _ (hL ▸ hi)] at h; exact h⟩
  have hκ : (fun x => rr ψ x = 0 ∧ x ∉ L) = Sgl ψ S (fun i => L.getD i 0) := by
    funext x; unfold Sgl; rw [hmem]; push Not; rfl
  refine Ins.of bks _ good ok inn size hS (fun b hb => (hg b hb).2) hdis hB ((hmem m).1 mid) ((hmem _).1 right) up (fun i hi => ball _ ((hmem _).2 ⟨i, hi, rfl⟩)) fun pat hpat => ?_
  obtain ⟨r, hr, h1, h2, h3⟩ := hst pat hpat
  exact ⟨r.1, r.2, h1, h2, h3, hκ ▸ hR r hr⟩

/-- what is asked of the two shapes `S` (pair `s, s + δ` at the end) and `T` (crossed pair at the end); the other letters are `0, …, k - 1`, with the letters above them `U`;
`s` lies above letter `i` -/
structure NewPair (S T : Shape) (bks : List Bk) (k i : ℕ) (U : List (ℕ × ℕ)) (R : List (ℕ × ℕ)) : Prop where
  goodS : S.Good
  goodT : T.Good
  okS : S.Ok
  okT : T.Ok
  innS : S.Inn
  innT : T.Inn
  kS : S.k = k + 2
  kT : T.k = k + 4
  le : k ≤ 9
  blkS : S.blk = (bks.map fun b => List.range' b.i₀ b.len) ++ [List.range' k 2]
  blkT : T.blk = (bks.map fun b => List.range' b.i₀ b.len) ++ [List.range' k 4]
  upS : ∀ q ∈ S.up, q ∈ U ∨ q = (i, k)
  upT : ∀ q ∈ T.up, q ∈ U ∨ q = (i, k + 2) ∨ q = (k + 2, k) ∨ q = (k + 1, k + 3)
  i : i < k
  U : ∀ q ∈ U, q.1 < k ∧ q.2 < k
  stS : ∀ pat ∈ S.stuck, ∃ r ∈ R, (r.1, r.2, true) ∈ pat ∧ r.1 < S.k ∧ r.2 < S.k
  stT : ∀ pat ∈ T.stuck, ∃ r ∈ R, (r.1, r.2, true) ∈ pat ∧ r.1 < T.k ∧ r.2 < T.k

theorem Ins.new {S T : Shape} {bks : List Bk} {k i : ℕ} {U R : List (ℕ × ℕ)} (hN : NewPair S T bks k i U R) (L : List ℤ) (hL : L.length = k) {s δ : ℤ}
    (hg : ∀ b ∈ bks, Lists L b) (hdis : bks.Pairwise fun b b' => ∀ x, b.In x → b'.In x → False) (hB : ∀ b ∈ bks, ∀ Out, Blk p ψ Out b)
    (hs : RN ψ m s δ) (hsd : ∀ b ∈ bks, ∀ x, b.In x → Bk.In ⟨k, 2, s, δ⟩ x → False)
    (mid : m ∈ L) (right : m + 1 ∈ L) (up : ∀ q ∈ U, p (L.getD q.1 0) = L.getD q.2 0) (hps : p (L.getD i 0) = s)
    (ball : ∀ x ∈ L, Ball p 12 m x) (hsb : Ball p 10 m s)
    (hR : ∀ L', (L' = L ++ [s, s + δ] ∨ (p s = s + 2 * δ ∧ L' = L ++ [s + 2 * δ, s + δ, s, s - δ])) →
      ∀ r ∈ R, Ex p (fun x => rr ψ x = 0 ∧ x ∉ L') (L'.getD r.1 0) (L'.getD r.2 0)) :
    (∃ dir, Ins p ψ m S (fun i => (L ++ [s, s + δ]).getD i 0) dir) ∨ ∃ dir, Ins p ψ m T (fun i => (L ++ [s + 2 * δ, s + δ, s, s - δ]).getD i 0) dir := by
  have hδ := hs.dir
  have g0 : ∀ L' : List ℤ, ∀ j < k, (L ++ L').getD j 0 = L.getD j 0 := fun L' j hj => gd_app _ _ (by omega)
  have g1 : ∀ (L' : List ℤ) (j : ℕ), (L ++ L').getD (k + j) 0 = L'.getD j 0 := fun L' j => by
    rw [← hL]; exact gd_app' _ _ _
  have b1 : Ball p 12 m (s + δ) := by rcases hδ with rfl | rfl; exacts [hsb.add1.mono (by omega), hsb.sub1.mono (by omega)]
  have b2 : Ball p 12 m (s - δ) := by rcases hδ with rfl | rfl; exacts [hsb.sub1.mono (by omega), by rw [sub_neg_eq_add]; exact hsb.add1.mono (by omega)]
  have b3 : Ball p 12 m (s + 2 * δ) := by
    rcases hδ with rfl | rfl
    · have := hsb.add1.add1; rw [show s + 1 + 1 = s + 2 * 1 by ring] at this; exact this
    · have := hsb.sub1.sub1; rw [show s - 1 - 1 = s + 2 * -1 by ring] at this; exact this
  by_cases hc : p s = s + 2 * δ ∧ p (s + δ) = s - δ ∧ (∀ b ∈ bks, ¬ b.In (s - δ)) ∧ ∀ b ∈ bks, ¬ b.In (s + 2 * δ)
  · right
    obtain ⟨c1, c2, c3, c4⟩ := hc
    refine Ins.list hN.goodT hN.okT hN.innT (by have := hN.kT; have := hN.le; omega) (bks ++ [⟨k, 4, s + 2 * δ, -δ⟩]) _ (by simp [hL, hN.kT]) (by rw [hN.blkT]; simp) ?_ ?_ ?_
      (List.mem_append_left _ mid) (List.mem_append_left _ right) ?_ ?_ R (hR _ (.inr ⟨c1, rfl⟩)) hN.stT
    · intro b hb
      rcases List.mem_append.1 hb with h | h
      · exact (hg b h).app
      · obtain rfl := List.mem_singleton.1 h
        refine ⟨by simp [hL], fun j hj => ?_⟩
        rw [g1]
        simp only at hj
        interval_cases j <;> simp [Bk.at'] <;> ring
    · rw [List.pairwise_append]
      refine ⟨hdis, List.pairwise_singleton _ _, fun b hb b' hb' x h1 h2 => ?_⟩
      obtain rfl := List.mem_singleton.1 hb'
      have h3 : x = s - δ ∨ x = s + 2 * δ ∨ Bk.In ⟨k, 2, s, δ⟩ x := by
        unfold Bk.In at h2 ⊢; simp only at h2 ⊢; omega
      rcases h3 with rfl | rfl | h3
      · exact c3 b hb h1
      · exact c4 b hb h1
      · exact hsd b hb x h1 h3
    · intro b hb
      rcases List.mem_append.1 hb with h | h
      · exact hB b h _
      · obtain rfl := List.mem_singleton.1 h
        exact hs.old.blkc
    · intro q hq
      rcases hN.upT q hq with h | rfl | rfl | rfl
      · rw [g0 _ _ (hN.U q h).1, g0 _ _ (hN.U q h).2]; exact up q h
      · simp only; rw [g0 _ _ hN.i, g1]; simpa using hps
      · simp only
        have := g1 [s + 2 * δ, s + δ, s, s - δ] 0
        rw [add_zero] at this
        rw [g1, this]; simpa using c1
      · simp only; rw [g1, g1]; simpa using c2
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact ball x h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        exacts [b3, b1, hsb.mono (by omega), b2]
  · left
    refine Ins.list hN.goodS hN.okS hN.innS (by have := hN.kS; have := hN.le; omega) (bks ++ [⟨k, 2, s, δ⟩]) _ (by simp [hL, hN.kS]) (by rw [hN.blkS]; simp) ?_ ?_ ?_
      (List.mem_append_left _ mid) (List.mem_append_left _ right) ?_ ?_ R (hR _ (.inl rfl)) hN.stS
    · intro b hb
      rcases List.mem_append.1 hb with h | h
      · exact (hg b h).app
      · obtain rfl := List.mem_singleton.1 h
        refine ⟨by simp [hL], fun j hj => ?_⟩
        rw [g1]
        simp only at hj
        interval_cases j <;> simp [Bk.at']
    · rw [List.pairwise_append]
      refine ⟨hdis, List.pairwise_singleton _ _, fun b hb b' hb' x h1 h2 => ?_⟩
      obtain rfl := List.mem_singleton.1 hb'
      exact hsd b hb x h1 h2
    · intro b hb
      rcases List.mem_append.1 hb with h | h
      · exact hB b h _
      · obtain rfl := List.mem_singleton.1 h
        refine hs.old.blk fun h1 h2 h3 h4 => hc ⟨h4, h3, fun b hb => h1 b (List.mem_append_left _ hb), fun b hb => h2 b (List.mem_append_left _ hb)⟩
    · intro q hq
      rcases hN.upS q hq with h | rfl
      · rw [g0 _ _ (hN.U q h).1, g0 _ _ (hN.U q h).2]; exact up q h
      · simp only
        have := g1 [s, s + δ] 0
        rw [add_zero] at this
        rw [g0 _ _ hN.i, this]; simpa using hps
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact ball x h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        exacts [hsb.mono (by omega), b1]
end
end Pancake.Three
