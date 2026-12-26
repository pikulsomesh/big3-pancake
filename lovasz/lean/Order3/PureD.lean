import Order3.PureC
import Obstructions.CliqueBlocks
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-! The pure case, part 4: a Hamilton cycle in the two groups that are left, of order 24 and 48.
One word of length 24 meets each class modulo the kernel once. It is closed in the first group,
and in the second it has to be run through twice. -/

namespace Order3

variable {G : Type*} [Group G]

namespace Small

/-- The word `ababacababacabcbababcbac`, with `a, b, c = 0, 1, 2`. -/
def word : List (Fin 3) := [0,1,0,1,0,2,0,1,0,1,0,2,0,1,2,1,0,1,0,1,2,1,0,2]

def letter (n : ℕ) : Fin 3 := word.getD (n % 24) 0

/-- The action on the four cosets of `D`. -/
def act : Fin 3 → Fin 4 → Fin 4
  | 0 => ![2, 1, 0, 3]
  | 1 => ![1, 0, 2, 3]
  | 2 => ![0, 3, 2, 1]

def run : ℕ → Fin 4 → Fin 4
  | 0 => id
  | n + 1 => fun k => act (letter n) (run n k)

lemma letter_add (n : ℕ) : letter (24 + n) = letter n := by simp [letter]

lemma run24 : ∀ k, run 24 k = k := by decide

lemma run_add (n : ℕ) (k : Fin 4) : run (24 + n) k = run n k := by
  induction n with
  | zero => exact run24 k
  | succ n ih =>
    change act (letter (24 + n)) (run (24 + n) k) = act (letter n) (run n k)
    rw [ih, letter_add]

lemma run_mod (n : ℕ) (k : Fin 4) : run (n % 24) k = run n k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 24
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [Nat.add_mod_left, ih n (by omega), run_add]

lemma run_inj : ∀ i < 24, ∀ j < 24, (∀ k, run i k = run j k) → i = j := by decide +kernel

lemma run_inj' {i j : ℕ} (h : ∀ k, run i k = run j k) : i % 24 = j % 24 :=
  run_inj _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))
    fun k => by rw [run_mod, run_mod, h]

/-- Letters as group elements. -/
def el (p b c : G) : Fin 3 → G := ![b * p * b, b, c]

def seq (p b c : G) : ℕ → G
  | 0 => 1
  | n + 1 => seq p b c n * el p b c (letter n)

lemma seq_add (p b c : G) (n : ℕ) : seq p b c (24 + n) = seq p b c 24 * seq p b c n := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    change seq p b c (24 + n) * el p b c (letter (24 + n)) = seq p b c 24 * (seq p b c n * el p b c (letter n))
    rw [ih, letter_add, mul_assoc]

/-- Representatives of the four cosets. -/
def rep (p b c : G) : Fin 4 → G := ![1, b, b * (p * c), b * (p * c) ^ (2 : ℤ)]

end Small
open Order3.Small

/-- The word of length 24 is conjugate to `(ac)²`. -/
lemma Tri.seq24 {p b c : G} {χ : G →* ℤˣ} (H : Tri p b c χ) (h : seq p b c 24 = 1) :
    (p * c) ^ (3 : ℤ) = 1 := by
  set a := b * p * b with ha
  have a2 : a * a = 1 := by rw [ha]; simp only [← mul_assoc]; rw [H.bb, H.pp, H.b2]
  have aL : ∀ x, a * (a * x) = x := fun x => by rw [← mul_assoc, a2, one_mul]
  have bL : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, H.b2, one_mul]
  have cL : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, H.c2, one_mul]
  have bab : b * a * b = p := by rw [ha]; simp only [← mul_assoc]; rw [H.b2, one_mul, H.bb]
  have aba : a * b * a = b * a * b := by
    rw [bab, ha]; simp only [← mul_assoc]; rw [H.bb, mul_assoc b, mul_assoc b, H.pbp]
    simp only [← mul_assoc]; rw [H.b2, one_mul, H.bb]
  -- three shortenings
  have s1 : ∀ x, a * (b * (a * (b * x))) = b * (a * x) := fun x => by
    have := congrArg (· * (b * x)) aba
    simp only [mul_assoc] at this; rw [this, bL]
  have s3 : ∀ x, a * (b * (a * x)) = b * (a * (b * x)) := fun x => by
    have := congrArg (· * x) aba
    simpa only [mul_assoc] using this
  have s2 : ∀ x, c * (b * (c * x)) = b * (c * (b * x)) := fun x => by
    have := congrArg (· * x) H.bcb.symm
    simpa only [mul_assoc] using this
  have e : seq p b c 24 = c * a * (b * (a * c * (a * c)) * b) * (a * c) := by
    have : seq p b c 24 = a*(b*(a*(b*(a*(c*(a*(b*(a*(b*(a*(c*(a*(b*(c*(b*(a*(b*(a*(b*(c*(b*(a*c)))))))))))))))))))))) := by
      simp only [seq, letter, word, el]
      simp [mul_assoc, ← ha]
    rw [this]
    simp only [s1, mul_assoc]
    simp only [bL, aL, s2, s3]
  rw [e] at h
  have h1 : a * c * (a * c) = 1 := by
    have h2 : b * (a * c * (a * c)) * b = 1 := by
      have := congrArg (fun x => a * c * x * (c * a)) h
      simp only [mul_assoc, aL, cL, mul_one, a2] at this
      simpa only [mul_assoc, a2, H.c2, aL, cL, mul_one] using this
    have := congrArg (fun x => b * x * b) h2
    simpa only [mul_assoc, bL, H.b2, mul_one] using this
  have hac : a * c = c * a := by
    have := congrArg (· * (c * a)) h1
    simpa only [mul_assoc, cL, a2, mul_one, one_mul] using this
  have hpc : p * c = a * (b * c) * a := by
    rw [← bab, ← aba]; simp only [mul_assoc]; rw [hac]
  have e3 : (b * c) ^ (3 : ℤ) = 1 := by
    change (b * c) ^ ((3 : ℕ) : ℤ) = 1
    rw [zpow_natCast]
    calc (b * c) ^ 3 = (b * c * b) * (c * b * c) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := by rw [H.bcb]; simp only [← mul_assoc]; rw [H.cc, H.bb, H.c2]
  have := conj_zpow (i := 3) (a := a) (b := b * c)
  rwa [inv_eq_of_mul_eq_one_left a2, ← hpc, e3, mul_one, a2] at this

namespace Per
variable {p b c : G} {χ : G →* ℤˣ} {s : ℕ} (P : Per p b c s 3) (H : Tri p b c χ)
include P H

lemma s_mod : ∃ i : ℤ, (s : ℤ) = 3 * i + 1 := by
  obtain ⟨x, hx⟩ := P.dvd H
  exact ⟨2 * x - s - 1, by push_cast at hx; linarith⟩

lemma tau6 : (p * c) ^ (6 : ℤ) = 1 := by
  obtain ⟨q, hq⟩ := P.s_mod H
  have h1 : Same p c (b * (p * c) ^ (1 : ℤ) * p) b := by
    have := (P.p' H 1).trans ((P.same_iff H _ 0).2 ⟨q, by push_cast; linarith⟩)
    simpa using this
  have h2 : b * (p * c * p) * b ∈ Dh p c := by
    unfold Same at h1; rw [H.bi, zpow_one] at h1; simpa only [mul_assoc] using h1
  obtain ⟨i, hi⟩ := H.odd_D h2 (by simp only [map_mul, H.xp, H.xb, H.xc]; decide)
  have h3 : ((3 : ℕ) : ℤ) ∣ s + 1 - i - 0 := by
    rw [← P.same_iff H]
    refine (P.c' H i).symm.trans ?_
    rw [mul_assoc, ← hi, zpow_zero, mul_one]
    simp only [← mul_assoc]; rw [H.b2, one_mul]
    exact Same.left (Subgroup.mul_mem _ (Subgroup.mul_mem _ p_mem c_mem) p_mem) b
  obtain ⟨j, hj⟩ := h3
  refine H.tau_sq (P.b_tau H) (q - j) ?_
  rw [hi, H.r_c, show i - 1 = 3 * (q - j) + 1 by push_cast at hj; linarith, zpow_add, zpow_one,
    mul_assoc]

lemma rep_inj {k k' : Fin 4} (h : Same p c (rep p b c k) (rep p b c k')) : k = k' := by
  have h0 : ∀ i : ℤ, ¬ Same p c 1 (b * (p * c) ^ i) := by
    intro i h
    unfold Same at h
    rw [one_mul, Subgroup.inv_mem_iff] at h
    exact P.bD ((Subgroup.mul_mem_cancel_right _ (r_mem _)).1 h)
  have e1 : b = b * (p * c) ^ (0 : ℤ) := by simp
  have e2 : b * (p * c) = b * (p * c) ^ (1 : ℤ) := by simp
  fin_cases k <;> fin_cases k' <;> first
    | rfl
    | (exfalso
       simp only [rep] at h
       first
        | exact h0 0 (by simpa using h)
        | exact h0 1 (by simpa using h)
        | exact h0 2 h
        | exact h0 0 (by simpa using h.symm)
        | exact h0 1 (by simpa using h.symm)
        | exact h0 2 h.symm
        | (have h := (P.same_iff H 0 1).1 (by simpa using h); revert h; decide)
        | (have h := (P.same_iff H 0 2).1 (by simpa using h); revert h; decide)
        | (have h := (P.same_iff H 1 2).1 (by simpa using h); revert h; decide)
        | (have h := (P.same_iff H 1 0).1 (by simpa using h); revert h; decide)
        | (have h := (P.same_iff H 2 0).1 (by simpa using h); revert h; decide)
        | (have h := (P.same_iff H 2 1).1 (by simpa using h); revert h; decide))

lemma rep_of (i : ℤ) : ∃ k, Same p c (b * (p * c) ^ i) (rep p b c k) := by
  have h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases h with h | h | h
  · exact ⟨1, by simpa [rep] using (P.same_iff H i 0).2 (by push_cast; omega)⟩
  · exact ⟨2, by simpa [rep] using (P.same_iff H i 1).2 (by push_cast; omega)⟩
  · exact ⟨3, by simpa [rep] using (P.same_iff H i 2).2 (by push_cast; omega)⟩

lemma act_p (k : Fin 4) : Same p c (rep p b c k * p) (rep p b c (![0, 2, 1, 3] k)) := by
  obtain ⟨q, hq⟩ := P.s_mod H
  have key : ∀ i j : ℤ, (3 : ℤ) ∣ s - i - j → Same p c (b * (p * c) ^ i * p) (b * (p * c) ^ j) :=
    fun i j h => (P.p' H i).trans ((P.same_iff H _ _).2 (by exact_mod_cast h))
  fin_cases k
  · simpa [rep] using Same.left p_mem (1 : G)
  · simpa [rep] using key 0 1 (by omega)
  · simpa [rep] using key 1 0 (by omega)
  · simpa [rep] using key 2 2 (by omega)

lemma act_c (k : Fin 4) : Same p c (rep p b c k * c) (rep p b c (act 2 k)) := by
  obtain ⟨q, hq⟩ := P.s_mod H
  have key : ∀ i j : ℤ, (3 : ℤ) ∣ s + 1 - i - j → Same p c (b * (p * c) ^ i * c) (b * (p * c) ^ j) :=
    fun i j h => (P.c' H i).trans ((P.same_iff H _ _).2 (by exact_mod_cast h))
  fin_cases k
  · simpa [rep, act] using Same.left c_mem (1 : G)
  · simpa [rep, act] using key 0 2 (by omega)
  · simpa [rep, act] using key 1 1 (by omega)
  · simpa [rep, act] using key 2 0 (by omega)

lemma act_b (k : Fin 4) : Same p c (rep p b c k * b) (rep p b c (act 1 k)) := by
  obtain ⟨q, hq⟩ := P.s_mod H
  have key : ∀ i j : ℤ, (3 : ℤ) ∣ i - j → Same p c (b * (p * c) ^ i) (b * (p * c) ^ j) :=
    fun i j h => (P.same_iff H _ _).2 (by exact_mod_cast h)
  fin_cases k
  · simpa [rep, act] using Same.refl b
  · simpa [rep, act, H.b2] using Same.refl (1 : G)
  · have := (((key 1 s (by omega)).mul b).trans (P.sb H)).trans (key s 1 (by omega))
    simpa [rep, act] using this
  · have := (((key 2 (s + 1) (by omega)).mul b).trans (P.s1b H)).trans (key (s + 1) 2 (by omega))
    simpa [rep, act] using this

lemma act_el (l : Fin 3) (k : Fin 4) : Same p c (rep p b c k * el p b c l) (rep p b c (act l k)) := by
  fin_cases l
  · have h := (((P.act_b H k).mul p).trans (P.act_p H _)).mul b |>.trans (P.act_b H _)
    have e : ∀ k, act 1 (![0, 2, 1, 3] (act 1 k)) = act 0 k := by decide
    rw [e] at h
    simpa [el, mul_assoc] using h
  · exact P.act_b H k
  · exact P.act_c H k

lemma act_seq (n : ℕ) (k : Fin 4) : Same p c (rep p b c k * seq p b c n) (rep p b c (run n k)) := by
  induction n with
  | zero => simpa [seq, run] using Same.refl _
  | succ n ih =>
    rw [seq, ← mul_assoc]
    exact (ih.mul _).trans (P.act_el H _ _)

lemma seq_inj {i j : ℕ} (h : seq p b c i = seq p b c j) : i % 24 = j % 24 := by
  refine run_inj' fun k => P.rep_inj H ?_
  exact (P.act_seq H i k).symm.trans (h ▸ P.act_seq H j k)

omit P in
lemma x_seq (n : ℕ) : χ (seq p b c n) = (-1) ^ n := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [seq, map_mul, ih, pow_succ]
    congr 1
    generalize letter n = l
    fin_cases l <;> simp [el, H.xp, H.xb, H.xc]

lemma w_eq : seq p b c 24 = 1 ∨ seq p b c 24 = (p * c) ^ (3 : ℤ) := by
  have h0 := P.act_seq H 24 0
  rw [run24] at h0
  have h1 : seq p b c 24 ∈ Dh p c := by simpa [rep, Same] using h0
  obtain ⟨i, hi⟩ := H.even_D h1 (by rw [x_seq H]; decide)
  have h2 := P.act_seq H 24 1
  rw [run24, hi] at h2
  obtain ⟨j, hj⟩ := (P.same_iff H i 0).1 (by simpa [rep] using h2)
  obtain rfl : i = ((3 : ℕ) : ℤ) * j := by rw [← hj, sub_zero]
  rw [hi]
  rcases Int.even_or_odd' j with ⟨n, rfl | rfl⟩
  · left; rw [show ((3 : ℕ) : ℤ) * (2 * n) = 6 * n by push_cast; ring, zpow_mul, P.tau6 H, one_zpow]
  · right; rw [show ((3 : ℕ) : ℤ) * (2 * n + 1) = 6 * n + 3 by push_cast; ring, zpow_add, zpow_mul, P.tau6 H,
      one_zpow, one_mul]

lemma card_le [Fintype G] : Fintype.card G ≤ 8 * orderOf (p * c) := by
  classical
  let f : Fin 4 × (Fin (orderOf (p * c)) × Bool) → G := fun x =>
    (p * c) ^ (x.2.1 : ℕ) * (if x.2.2 then c else 1) * rep p b c x.1
  have hf : Function.Surjective f := by
    intro x
    have h1 : ∃ k, Same p c x (rep p b c k) := by
      rcases P.cover H x with h | ⟨t, h⟩
      · exact ⟨0, by simpa [rep, Same] using h⟩
      · obtain ⟨k, hk⟩ := P.rep_of H t
        exact ⟨k, h.trans hk⟩
    obtain ⟨k, hk⟩ := h1
    have hpos := orderOf_pos (p * c)
    have hz : ∀ i : ℤ, ∃ n : Fin (orderOf (p * c)), (p * c) ^ (n : ℕ) = (p * c) ^ i := by
      intro i
      have h1 := Int.emod_nonneg i (b := (orderOf (p * c) : ℤ)) (by omega)
      have h2 := Int.emod_lt_of_pos i (b := (orderOf (p * c) : ℤ)) (by omega)
      refine ⟨⟨(i % (orderOf (p * c) : ℤ)).toNat, by omega⟩, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg h1, zpow_mod_orderOf]
    obtain ⟨i, hi | hi⟩ := H.mem_D hk <;> obtain ⟨n, hn⟩ := hz i
    · exact ⟨(k, n, false), by simp only [f, hn]; simp [← hi]⟩
    · exact ⟨(k, n, true), by simp only [f, hn]; simp [← hi]⟩
  have := Fintype.card_le_of_surjective f hf
  simp at this
  omega

lemma swap : Per c b p 1 3 := by
  have hr : ∀ i : ℤ, (c * p) ^ i = (p * c) ^ (-i) := fun i => by
    rw [← H.r_inv, inv_zpow, zpow_neg]
  obtain ⟨q, hq⟩ := P.s_mod H
  refine ⟨le_rfl, by rw [Dh_comm]; exact P.bD, ?_, fun t _ _ => ?_, fun t => ?_, by norm_num⟩
  · unfold Same
    rw [Dh_comm, hr]
    refine (P.c' H _).trans ?_
    have := (P.same_iff H (s + 1 - -((1 : ℕ) : ℤ)) 0).2 ⟨q + 1, by push_cast; linarith⟩
    simpa using this
  · unfold Two
    rw [Dh_comm]
    rcases P.cover H (b * (c * p) ^ t * b) with h | ⟨i, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨_, h, _, r_mem i, ?_⟩
      rw [mul_assoc _ b, inv_mul_cancel_right]
  · rw [Dh_comm, hr, P.per, dvd_neg]

/-- The Hamilton cycle in the two small groups. -/
theorem small [Fintype G] [DecidableEq G] :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({b * p * b, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hadj : ∀ i, (SimpleGraph.mulCayley ({b * p * b, b, c} : Set G)).Adj (seq p b c i) (seq p b c (i + 1)) := by
    intro i
    refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨fun h => ?_, el p b c (letter i), ?_, Or.inl rfl⟩
    · have := P.seq_inj H h; omega
    · generalize letter i = l
      fin_cases l <;> simp [el]
  have fin : ∀ N, 3 ≤ N → Fintype.card G ≤ N → seq p b c N = 1 →
      (∀ i j, i < N → j < N → seq p b c i = seq p b c j → i = j) →
      ∃ g, ∃ w : (SimpleGraph.mulCayley ({b * p * b, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
    intro N h3 hle h1 hinj
    have hc : Fintype.card G = N := by
      refine le_antisymm hle ?_
      have := Fintype.card_le_of_injective (fun i : Fin N => seq p b c i)
        (fun i j h => Fin.ext (hinj i j i.2 j.2 h))
      simpa using this
    exact ⟨_, CliqueBlocks.ham_of_seq (seq p b c) N h3 hc hadj h1 hinj⟩
  have hcard := P.card_le H
  by_cases hw : seq p b c 24 = 1
  · have h3 := H.seq24 hw
    have : orderOf (p * c) ∣ 3 := orderOf_dvd_of_pow_eq_one (by exact_mod_cast h3)
    have := Nat.le_of_dvd (by norm_num) this
    exact fin 24 (by norm_num) (by omega) hw fun i j hi hj h => by
      have := P.seq_inj H h; omega
  · have h6 : orderOf (p * c) ∣ 6 := orderOf_dvd_of_pow_eq_one (by exact_mod_cast P.tau6 H)
    have := Nat.le_of_dvd (by norm_num) h6
    have hww : seq p b c 48 = 1 := by
      rw [show 48 = 24 + 24 from rfl, seq_add, (P.w_eq H).resolve_left hw, ← zpow_add]
      exact P.tau6 H
    refine fin 48 (by norm_num) (by omega) hww ?_
    have key : ∀ i j, i < j → j < 48 → seq p b c i = seq p b c j → False := by
      intro i j hij hj h
      have h1 := P.seq_inj H h
      obtain rfl : j = 24 + i := by omega
      rw [seq_add] at h
      exact hw (mul_eq_right.1 h.symm)
    intro i j hi hj h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact (key i j h1 hj h).elim
    · exact h1
    · exact (key j i h1 hi h.symm).elim

end Per

/-- **The pure case.** If the ring of `D = ⟨p, c⟩` is the boundary of a set of hexagons, the Cayley
graph of `bpb, b, c` has a Hamilton cycle. (`|G|` is then 24 or 48.) -/
theorem hamilton_of_sep [Fintype G] [DecidableEq G] {p b c : G} {χ : G →* ℤˣ} (H : Tri p b c χ)
    (hb : b ∉ Dh p c) {A C : G → Prop} (S : Sep p b c A C) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({b * p * b, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  suffices h : ∃ s, Per p b c s 3 by obtain ⟨s, P⟩ := h; exact P.small H
  by_cases hle : (Finset.univ.filter A).card + (Finset.univ.filter C).card ≤ Fintype.card G
  · obtain ⟨s, m, P⟩ := H.exists_per S hb fun x hx => H.support S hle hx
    obtain rfl := P.m3 H
    exact ⟨s, P⟩
  · -- otherwise exchange `p` and `c`, and inside and outside
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) A
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) C
    rw [Finset.card_univ] at h1 h2
    have hb' : b ∉ Dh c p := by rwa [Dh_comm]
    obtain ⟨s, m, P⟩ := H.swap.exists_per S.swap hb' fun x hx =>
      H.swap.support S.swap (by omega) hx
    obtain rfl := P.m3 H.swap
    exact ⟨1, P.swap H.swap⟩

#print axioms hamilton_of_sep
end Order3
