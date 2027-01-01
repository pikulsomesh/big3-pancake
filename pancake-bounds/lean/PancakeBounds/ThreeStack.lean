import PancakeBounds.ThreeLay
import PancakeBounds.LayoutWeight
import PancakeBounds.CopyRate

/-!
# The last assembly, part 1: the stack

`to_line`: a stack with the largest pancake at the bottom is read as a line with the map `p` (the letter directly above). `of_common`: if a fixed share of the
pancakes already has a neighbour of the sorted stack next to it, the stack needs fewer than `4n/3` flips. `P_of_last`: it is enough to look at stacks with the largest
pancake at the bottom.
-/

namespace Pancake.Three
open Pancake.FT Pancake.FT.Long Pancake.FT.Game Pancake.Rows Pancake.Rate

/-- a stack is sorted if the signed stack is, up to signs -/
theorem sortsIn_of {n : ℕ} {s : List ℕ} {T Q' : Stack (Fin n)} {m : ℕ} (hT : (T.map Prod.fst).map Fin.val = s) (h1 : Turned ∅ (sorted n) Q') (h2 : SReach m T Q') :
    SortsIn n m s := by
  obtain ⟨ks, h4, h5⟩ := h2.reach
  refine ⟨ks, h4, ?_⟩
  have h6 := flips_map Fin.val ks (T.map Prod.fst)
  rw [hT, h5, h1.map_fst] at h6
  rw [h6]; simp [sorted, Function.comp_def]

/-- **Many neighbours.** -/
theorem of_common {κ : ℚ} (hκ : 0 < κ) : ∃ C : ℚ, 0 ≤ C ∧ ∀ (n : ℕ) (P : Stack (Fin n)), Full P → κ * n ≤ (Restart.common P (sorted n)).ncard →
    ∃ (k : ℕ) (Q' : Stack (Fin n)), Turned ∅ (sorted n) Q' ∧ SReach k P Q' ∧ (k : ℚ) ≤ (4 / 3 - κ / 3) * n + C := by
  classical
  obtain ⟨C₃, mix⟩ := Lay.mixed_two (κ / 3) (by linarith)
  have glue := Restart.glue_common (a := 4 / 3 + κ / 3) (w := 2 / 3) (C := C₃) (fun α _ _ S P Q hP hQ => by
    obtain ⟨k, Q', a1, a2, a3⟩ := mix α S P Q hP hQ
    refine ⟨k, Q', a1, a2, a3.trans (le_of_eq ?_)⟩
    rw [Restart.card_split]; ring) (by norm_num)
  refine ⟨max C₃ 0, le_max_right _ _, fun n P hP hc => ?_⟩
  have hC₃ : C₃ ≤ max C₃ 0 := le_max_left _ _
  have hQ := sorted_full n
  set E₀ := Restart.common P (sorted n) with hE₀
  obtain ⟨Q₁, q1, q2⟩ := read_signs (S := ∅) (E := E₀) hP hQ (fun l h => h.1) fun l h => h.2
  obtain ⟨k, Q', a1, a2, a3⟩ := glue _ (Fin n) ∅ P Q₁ E₀ rfl hP (q1.full hQ) (fun l h => h.1) q2
  refine ⟨k, Q', q1.trans a1, a2, a3.trans ?_⟩
  rw [Set.empty_union, Fintype.card_fin]
  have t1 : ((Restart.touched E₀).ncard : ℚ) ≤ 2 * E₀.ncard := by exact_mod_cast Restart.touched_card E₀
  have t3 : 0 ≤ κ / 3 * E₀.ncard := by positivity
  linarith

/-- **The largest pancake may lie at the bottom.** -/
theorem P_of_last {b : ℚ} {n : ℕ} (h : ∀ t : List ℕ, t.Perm (List.range (n + 1)) → (∃ s, t = s ++ [n]) → ∃ m : ℕ, SortsIn (n + 1) m t ∧ (m : ℚ) ≤ b) : (P n : ℚ) ≤ b := by
  have hp : ∀ s : List ℕ, s.Perm (List.range n) → (s ++ [n]).Perm (List.range (n + 1)) := fun s hs => by
    rw [List.range_succ]; exact hs.append_right _
  have h0 : 0 ≤ b := by
    obtain ⟨m, -, h3⟩ := h _ (hp _ (List.Perm.refl _)) ⟨_, rfl⟩
    exact (Nat.cast_nonneg m).trans h3
  refine (Nat.cast_le.2 (P_le (m := ⌊b⌋₊) fun s hs => ?_)).trans (Nat.floor_le h0)
  obtain ⟨m, h1, h2⟩ := h _ (hp s hs) ⟨s, rfl⟩
  obtain ⟨ks, h3, h4⟩ := cost_spec hs
  refine ⟨ks, h3.trans (((cost_sub hs (hp s hs) (e := id) strictMono_id (by simp)).trans (cost_le h1)).trans (Nat.le_floor h2)), h4⟩

section
variable {N : ℕ} [NeZero N]

/-- letters of `Fin N` as integers -/
def emb : Fin N ≃ {x : ℤ // 0 ≤ x ∧ x < N} where
  toFun i := ⟨(i : ℕ), by omega, by exact_mod_cast i.2⟩
  invFun x := ⟨x.1.toNat, by have := x.2; omega⟩
  left_inv i := by ext; simp
  right_inv x := by have := x.2; ext; simp; omega

/-- the letter directly above, for the stack with the letter `σ i` in position `i` -/
def abv (σ : Fin N ≃ Fin N) : Equiv.Perm ℤ := Equiv.Perm.extendDomain (σ.symm.trans ((Equiv.subRight (1 : Fin N)).trans σ)) emb

theorem abv_apply (σ : Fin N ≃ Fin N) (i : Fin N) : abv σ (((σ i : Fin N) : ℕ) : ℤ) = ((σ (i - 1) : Fin N) : ℕ) := by
  have := Equiv.Perm.extendDomain_apply_image (σ.symm.trans ((Equiv.subRight (1 : Fin N)).trans σ)) (emb (N := N)) (σ i)
  simpa [emb, abv] using this

theorem abv_pow (σ : Fin N ≃ Fin N) (i : Fin N) (k : ℕ) : (abv σ ^ k) (((σ i : Fin N) : ℕ) : ℤ) = ((σ (i - Fin.ofNat N k) : Fin N) : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, abv_apply, sub_sub]
    congr 4
    ext; simp [Fin.val_add]

omit [NeZero N] in
theorem abv_surj (σ : Fin N ≃ Fin N) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < N) : ∃ i, (((σ i : Fin N) : ℕ) : ℤ) = x :=
  ⟨σ.symm ⟨x.toNat, by omega⟩, by simp; omega⟩

theorem abv_out (σ : Fin N ≃ Fin N) {x : ℤ} (h : ¬ (0 ≤ x ∧ x < N)) : abv σ x = x := Equiv.Perm.extendDomain_apply_not_subtype _ _ h

theorem abv_mem (σ : Fin N ≃ Fin N) (x : ℤ) : 0 ≤ x ∧ x < N ↔ 0 ≤ abv σ x ∧ abv σ x < N := by
  by_cases h : 0 ≤ x ∧ x < N
  · obtain ⟨i, rfl⟩ := abv_surj σ h.1 h.2
    rw [abv_apply]
    have := (σ (i - 1)).2
    exact ⟨fun _ => by omega, fun _ => h⟩
  · rw [abv_out σ h]

theorem abv_cyc (σ : Fin N ≃ Fin N) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < N) {k : ℕ} (hk : 0 < k) (hk' : k < N) : (abv σ ^ k) x ≠ x := by
  obtain ⟨i, rfl⟩ := abv_surj σ h0 h1
  rw [abv_pow]
  intro h
  have h2 : i - Fin.ofNat N k = i := σ.injective (Fin.ext (by exact_mod_cast h))
  have h3 := congrArg Fin.val (sub_eq_self.1 h2)
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hk'] at h3
  simp at h3; omega

/-- the line of the stack -/
def lin (σ : Fin N ≃ Fin N) : Line (Fin N) N (N + 1) where
  pos := σ.symm
  kept := {a | (σ.symm a : ℕ) + 1 < N}
  inside a ha := ⟨σ ⟨σ.symm a + 1, ha⟩, by simp, by
    have h1 : (σ.symm a : ℕ) + 1 < N := ha
    simp only [Equiv.symm_apply_apply]; rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]⟩

theorem lin_stk (σ : Fin N ≃ Fin N) (hb : ∀ i : Fin N, (i : ℕ) + 1 = N → (σ i : ℕ) + 1 = N) : Stk N (N + 1) (lin σ) (abv σ) where
  pos := Nat.pos_of_ne_zero (NeZero.ne N)
  kept a := Iff.rfl
  bot a h := by have := hb (σ.symm a) h; simpa using this
  above a h := by
    replace h : (σ.symm a : ℕ) + 1 < N := h
    have h1 : (lin σ).nx a = σ ⟨σ.symm a + 1, h⟩ := (lin σ).nx_eq (by simp [lin])
    rw [h1, abv_apply]
    congr 3
    have : (⟨(σ.symm a : ℕ) + 1, h⟩ : Fin N) - 1 = σ.symm a := by
      rw [sub_eq_iff_eq_add]
      have h2 : 1 < N := by omega
      ext
      have : ((1 : Fin N) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt h2]
      rw [Fin.val_add, this, Nat.mod_eq_of_lt h]
    rw [this]; simp
end

/-- the signed stack of `σ`, all pancakes the right way up -/
def stk {N : ℕ} (σ : Fin N ≃ Fin N) : Stack (Fin N) := List.ofFn fun i => (σ i, true)

theorem stk_fst {N : ℕ} (σ : Fin N ≃ Fin N) : (stk σ).map Prod.fst = List.ofFn σ := by simp [stk, List.map_ofFn, Function.comp_def]
theorem stk_full {N : ℕ} (σ : Fin N ≃ Fin N) : Full (stk σ) := by
  refine ⟨?_, fun a => ?_⟩
  · rw [stk_fst]; exact List.nodup_ofFn.2 σ.injective
  · rw [stk_fst, List.mem_ofFn]; exact ⟨σ.symm a, by simp⟩

theorem ofFn_two {α : Type} {N : ℕ} (f : Fin N → α) {i : ℕ} (h : i + 1 < N) : ∃ A B, List.ofFn f = A ++ f ⟨i, by omega⟩ :: f ⟨i + 1, h⟩ :: B := by
  refine ⟨(List.ofFn f).take i, (List.ofFn f).drop (i + 2), ?_⟩
  have e1 : i < (List.ofFn f).length := by simp; omega
  have e2 : i + 1 < (List.ofFn f).length := by simpa using h
  conv_lhs => rw [← List.take_append_drop i (List.ofFn f), List.drop_eq_getElem_cons e1, List.drop_eq_getElem_cons e2]
  simp

/-- a neighbour directly above gives a common link -/
theorem common_of {N : ℕ} [NeZero N] (σ : Fin N ≃ Fin N) (i : ℕ) (hi : i + 1 < N)
    (h : (σ ⟨i, by omega⟩ : ℕ) = σ ⟨i + 1, hi⟩ + 1 ∨ (σ ⟨i, by omega⟩ : ℕ) + 1 = σ ⟨i + 1, hi⟩) :
    s((σ ⟨i, by omega⟩, false), (σ ⟨i + 1, hi⟩, true)) ∈ Restart.common (stk σ) (sorted N) := by
  obtain ⟨A, B, e⟩ := ofFn_two (fun i => (σ i, true)) hi
  have key : ∀ a b : Fin N, (a : ℕ) + 1 = b → FT.Game.Below (sorted N) a b := fun a b hab => by
    obtain ⟨A, B, e⟩ := ofFn_two (id : Fin N → Fin N) (i := a) (by omega)
    refine ⟨A, B, ?_⟩
    have : (sorted N).map Prod.fst = List.ofFn (id : Fin N → Fin N) := by simp [sorted, Function.comp_def, List.ofFn_id]
    rw [this, e]
    congr 3
    exact Fin.ext hab
  refine ⟨⟨_, _, rfl, A, _, _, B, e, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rcases h with h | h
  · exact ⟨_, _, Sym2.eq_swap, key _ _ h.symm, by simp, by simp⟩
  · exact ⟨_, _, rfl, key _ _ h, by simp, by simp⟩

theorem common_card {N : ℕ} [NeZero N] (σ : Fin N ≃ Fin N) :
    {x : ℤ | 0 ≤ x ∧ x < N ∧ (abv σ x = x + 1 ∨ abv σ x = x - 1)}.ncard ≤ (Restart.common (stk σ) (sorted N)).ncard + 1 := by
  classical
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  let t : ℤ := ((σ 0 : Fin N) : ℕ)
  let f : ℤ → Sym2 (End (Fin N)) := fun x => s((fz hN (abv σ x), false), (fz hN x, true))
  have h1 : {x : ℤ | 0 ≤ x ∧ x < N ∧ (abv σ x = x + 1 ∨ abv σ x = x - 1)} \ {t} ⊆ {x | f x ∈ Restart.common (stk σ) (sorted N)} := by
    rintro x ⟨⟨h0, h1, h2⟩, h3⟩
    obtain ⟨⟨i, hi⟩, rfl⟩ := abv_surj σ h0 h1
    obtain _ | i := i
    · exact absurd rfl h3
    have e : (⟨i + 1, hi⟩ : Fin N) - 1 = ⟨i, by omega⟩ := by
      rw [sub_eq_iff_eq_add]
      ext
      have : ((1 : Fin N) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, this, Nat.mod_eq_of_lt hi]
    rw [abv_apply, e] at h2
    have hz : ∀ a : Fin N, fz hN ((a : ℕ) : ℤ) = a := fun a => Fin.ext (by exact_mod_cast fz_val hN (x := ((a : ℕ) : ℤ)) (by omega) (by exact_mod_cast a.2))
    show f _ ∈ Restart.common (stk σ) (sorted N)
    simp only [f, abv_apply, e, hz]
    exact common_of σ i hi (by omega)
  have h2 : Set.InjOn f ({x : ℤ | 0 ≤ x ∧ x < N ∧ (abv σ x = x + 1 ∨ abv σ x = x - 1)} \ {t}) := by
    rintro x ⟨⟨h0, h1, -⟩, -⟩ y ⟨⟨h0', h1', -⟩, -⟩ h
    have := Sym2.eq_iff.1 h
    simp only [Prod.mk.injEq, Bool.false_eq_true, and_false, and_true, or_false, reduceCtorEq] at this
    have h3 := congrArg (fun a : Fin N => ((a : ℕ) : ℤ)) this.2
    simpa only [fz_val hN h0 h1, fz_val hN h0' h1'] using h3
  have h3 := Set.ncard_le_ncard_of_injOn (t := Restart.common (stk σ) (sorted N)) f (fun x hx => h1 hx) h2 (Set.toFinite _)
  have h4 := Set.ncard_le_ncard_sdiff_add_ncard {x : ℤ | 0 ≤ x ∧ x < N ∧ (abv σ x = x + 1 ∨ abv σ x = x - 1)} {t}
  rw [Set.ncard_singleton] at h4
  omega

/-- a list with the letters `0, …, N - 1` is given by a permutation -/
theorem perm_of {N : ℕ} {t : List ℕ} (ht : t.Perm (List.range N)) : ∃ σ : Fin N ≃ Fin N, (List.ofFn σ).map Fin.val = t := by
  have hl : t.length = N := by simpa using ht.length_eq
  subst hl
  have hlt : ∀ i : Fin t.length, t[i] < t.length := fun i => List.mem_range.1 (ht.mem_iff.1 (List.getElem_mem _))
  have hinj : Function.Injective fun i : Fin t.length => (⟨t[i], hlt i⟩ : Fin t.length) := fun i j h => by
    have h1 : t[(i : ℕ)] = t[(j : ℕ)] := congrArg Fin.val h
    exact Fin.ext ((ht.nodup_iff.2 List.nodup_range).getElem_inj_iff.1 h1)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), ?_⟩
  rw [List.map_ofFn]
  exact List.ofFn_getElem

/-- **The stack as a line.** -/
theorem to_line {n : ℕ} {t : List ℕ} (ht : t.Perm (List.range (n + 1))) (hb : ∃ s, t = s ++ [n]) :
    ∃ σ : Fin (n + 1) ≃ Fin (n + 1), (List.ofFn σ).map Fin.val = t ∧ Stk (n + 1) (n + 1 + 1) (lin σ) (abv σ) := by
  obtain ⟨σ, h⟩ := perm_of ht
  refine ⟨σ, h, lin_stk σ fun i hi => ?_⟩
  obtain ⟨s, rfl⟩ := hb
  have h2 : s.length = n := by simpa using ht.length_eq
  have h1 : ((List.ofFn σ).map Fin.val)[(i : ℕ)]? = some n := by rw [h, show (i : ℕ) = s.length by omega]; simp
  rw [List.getElem?_map, List.getElem?_ofFn, dite_eq_left i.2] at h1
  simp at h1; omega
end Pancake.Three
