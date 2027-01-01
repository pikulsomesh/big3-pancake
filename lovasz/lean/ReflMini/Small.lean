import ReflMini.Faces
import EvenHalf.Alg

/-! The group facts that the tables need, and the theorem for one table. -/

namespace ReflMini

open HardCase PathTheorem CoreLoop
open ReflEvenCore (mem_rot)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- a repeated word -/
def pw (w : Word) (j : ℕ) : Word := (List.replicate j w).flatten

lemma ev_pw {M : Type u} [Monoid M] (x : Fin 4 → M) (w : Word) (j : ℕ) : ev x (pw w j) = ev x w ^ j := by
  induction j with
  | zero => simp [pw]
  | succ j ih =>
    rw [pw, List.replicate_succ, List.flatten_cons, ev_append, pow_succ']
    rw [pw] at ih; rw [ih]

/-- The relators. `r b` is the power number `k` of `c b`, and `cr` is a word with one letter `c`. -/
def relOf (m d : ℕ) (k v : ℤ) (cr : Word) : List (Word × ℤ × ℤ) :=
  [(pw [0, 1] 3, 0, 0), (pw [0, 3] 2, 0, 1), (cr, v, 0), (pw [3, 1] (m * d), k, 0), (pw (0 :: pw [3, 1] m) 2, 0, 0)]

/-- The words that are known not to be in the subgroup. -/
def ysOk (md : ℕ) (ys : List Word) : Bool := ys.all fun y =>
  (List.range 30).any (fun j => y = [0, 1] ++ pw [2, 1] j || y = [0, 3] ++ pw [2, 1] j) ||
  (List.range md).any fun j => j ≠ 0 && y = pw [2, 1] j

variable {G : Type u} [Group G] {a b c r : G}

/-- **One table.** -/
theorem of_table [Fintype G] [DecidableEq G] {χ : G →* ℤˣ} (H : Pts a b c (Subgroup.closure {b, c})) (I : Invs a b c)
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (h3 : (a * b) ^ 3 = 1) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c}) {m d : ℕ} {k v : ℤ} {cr : Word}
    (hKm : K₀ = Subgroup.zpowers ((c * b) ^ m)) (hmd : m * d ∣ orderOf (c * b))
    (r2 : r * r = 1) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) (rb : (r * b) ^ m = ((c * b) ^ m) ^ k)
    (hcr : ev ![a, b, c, r] cr = ((c * b) ^ (m * d)) ^ v) {f : ℤ} (hz : (a * r) ^ 2 = ((c * b) ^ (m * d)) ^ f)
    {D : Dat} (hrel : D.rel = relOf m d k v cr) (hg : D.good = true) (hs : D.shape = true) {ys : List Word} {L : ℕ}
    (hf : D.free ys L = true) (hys : ysOk (m * d) ys = true) {i₀ j₀ : ℤ} (hgo : D.go 4096 D.W 0 0 0 = some (0, i₀, j₀))
    {k₁ i₁ j₁ : ℕ} {s₁ : Fin 4} {i' j' p q : ℤ} (hk₁ : k₁ < D.n)
    (hR : D.around 4096 k₁ i₁ j₁ s₁ = some (D.t k₁ s₁, i', j') ∧ D.va k₁ s₁ = p ∧ D.vb k₁ s₁ = q)
    (hcop : IsCoprime (i₀ + f * j₀) ((i' - p) + f * (j' - q))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  set w := (c * b) ^ m with hw
  set o := (c * b) ^ (m * d) with ho
  have how : o = w ^ d := by rw [ho, pow_mul]
  have oK : o ∈ K₀ := by rw [hKm, how]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  set x : Fin 4 → G := ![a, b, c, r] with hx
  set N := Subgroup.zpowers o with hN
  have hNK : N ≤ K₀ := by rw [hN, Subgroup.zpowers_le]; exact oK
  have hχx : ∀ s, χ (x s) = -1 := by intro s; fin_cases s; exacts [xa, xb, xc, xr]
  have hsq : ∀ s, x s * x s = 1 := by intro s; fin_cases s; exacts [I.a2, I.b2, I.c2, r2]
  have hinv : ∀ y : G, χ y = -1 → ∀ κ ∈ K₀, y * κ = κ⁻¹ * y := fun y hy κ hκ => by
    have h := EvenHalf.conj_K H I xa xb xc hK hκ y
    rw [hy] at h
    have h' : y * κ * y⁻¹ = κ⁻¹ := by rw [h]; simp
    rw [← h', inv_mul_cancel_right]
  have hχK : K₀ ≤ χ.ker := fun κ hκ => by
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 ((hK κ).1 hκ).1
    rw [MonoidHom.mem_ker, map_zpow, map_mul, xb, xc]; simp
  have hNn : N.Normal := ⟨fun κ hκ y => by
    rw [EvenHalf.conj_K H I xa xb xc hK (hNK hκ) y]; exact N.zpow_mem hκ _⟩
  have hzo : (a * r) ^ 2 ∈ K₀ := by rw [hz]; exact Subgroup.zpow_mem _ oK _
  have R : Dat.Rules D x o ((a * r) ^ 2) := by
    refine ⟨hsq, ?_, fun s => hinv _ (hχx s) _ oK, fun s => hinv _ (hχx s) _ hzo, ?_⟩
    · rw [hz]; exact (Commute.refl o).zpow_right f
    · rw [hrel, relOf]
      have e1 : ev x [0, 1] = a * b := by simp [hx]
      have e2 : ev x [0, 3] = a * r := by simp [hx]
      have e3 : ev x [3, 1] = r * b := by simp [hx]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ev_pw, e1, h3]; simp
      · rw [ev_pw, e2]; simp
      · rw [hcr]; simp
      · rw [ev_pw, e3, pow_mul, rb, how, zpow_zero, mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      · rw [ev_pw, ev_cons, ev_pw, e3, rb]
        have h := hinv a xa (w ^ k) (by rw [hKm]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
        change (a * w ^ k) ^ 2 = _
        rw [pow_two]
        nth_rw 1 [h]
        rw [mul_assoc, ← mul_assoc a a, I.a2, one_mul, inv_mul_cancel]; simp
  -- the value of the word generates the subgroup
  have hrelN := Dat.relation R hg hs hk₁ hR.1
  rw [hR.2.1, hR.2.2, hz, ← zpow_mul, ← zpow_add] at hrelN
  have hgenN : N = Subgroup.zpowers (o ^ i₀ * ((a * r) ^ 2) ^ j₀) := by
    rw [hz, ← zpow_mul, ← zpow_add]
    obtain ⟨y, y', hy⟩ := hcop
    refine le_antisymm ?_ ?_
    · rw [hN, Subgroup.zpowers_le]
      refine Subgroup.mem_zpowers_iff.2 ⟨y, ?_⟩
      have h1 : o ^ (y' * (i' - p + f * (j' - q))) = 1 := by rw [mul_comm, zpow_mul, hrelN, one_zpow]
      rw [← zpow_mul, mul_comm]
      calc o ^ (y * (i₀ + f * j₀)) = o ^ (y * (i₀ + f * j₀)) * o ^ (y' * (i' - p + f * (j' - q))) := by rw [h1, mul_one]
        _ = o := by rw [← zpow_add, hy, zpow_one]
    · rw [Subgroup.zpowers_le]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  have hcbD : c * b ∈ Subgroup.closure ({b, c} : Set G) :=
    mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  have hND : N ≤ Subgroup.closure ({b, c} : Set G) := by
    rw [hN, Subgroup.zpowers_le]; exact Subgroup.pow_mem _ hcbD _
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have ecb : ∀ j, ev x (pw [2, 1] j) = (c * b) ^ j := fun j => by rw [ev_pw]; simp [hx]
  have hyN : ∀ y ∈ ys, ev x y ∉ N := by
    intro y hy h
    have h1 := List.all_eq_true.1 hys y hy
    rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at h1
    rcases h1 with ⟨j, -, h1⟩ | ⟨j, hj, h1⟩
    · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
      have key : ∀ y ∈ Subgroup.closure ({b, c} : Set G), a * y * (c * b) ^ j ∉ N := fun y hy h => H.a_notMem (by
        have h2 := mul_mem (hND h) (inv_mem (mul_mem hy (Subgroup.pow_mem _ hcbD j)))
        rwa [mul_assoc a, mul_inv_cancel_right] at h2)
      rcases h1 with rfl | rfl
      · exact key b bD (by rw [ev_append, ecb] at h; simpa [hx] using h)
      · exact key r rD (by rw [ev_append, ecb] at h; simpa [hx] using h)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨h0, rfl⟩ := h1
      rw [ecb] at h
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 h
      have h2 : (c * b) ^ ((m * d : ℕ) * t - j : ℤ) = 1 := by
        rw [zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, ← ho, ht, mul_inv_cancel]
      have h4 := (Int.natCast_dvd_natCast.2 hmd).trans (orderOf_dvd_iff_zpow_eq_one.2 h2)
      have h5 : ((m * d : ℕ) : ℤ) ∣ j := by
        have := (dvd_mul_right ((m * d : ℕ) : ℤ) t).sub h4
        rwa [sub_sub_cancel] at this
      have h6 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Int.natCast_dvd_natCast.1 h5)
      have := List.mem_range.1 hj
      omega
  exact Dat.hamilton (x := x) R hg hs hf I H.gen hχx (hNK.trans hχK) (Subgroup.mem_zpowers _)
    (by rw [hz]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _) hyN hgo hgenN

end ReflMini
