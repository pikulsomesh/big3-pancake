import PancakeBounds.AttachOrder

/-!
# The recorded run as a plan in classes

One order of the agents is fixed; `R i` are the rows that agent `i` runs. The `good` agents start at the ticks `s i`. Their rows form a plan in
classes on the links that are left when the cuts of the other agents and the broken links `X` are taken out.
-/

namespace Pancake.FT.Att
open Pancake.Rows Pancake.FT.Restart

variable {α : Type} {N : ℕ}

open Classical in
/-- the rows at tick `t` -/
noncomputable def tick (R : Fin N → List (Row α)) (s : Fin N → ℕ) (good : Set (Fin N)) (t : ℕ) : List (Row α) :=
  (List.finRange N).filterMap fun i => if i ∈ good ∧ s i ≤ t then (R i)[t - s i]? else none

theorem mem_tick {R : Fin N → List (Row α)} {s : Fin N → ℕ} {good : Set (Fin N)} {t : ℕ} {r : Row α} :
    r ∈ tick R s good t ↔ ∃ i ∈ good, s i ≤ t ∧ (R i)[t - s i]? = some r := by
  simp only [tick, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, h⟩
    split_ifs at h with h1
    exact ⟨i, h1.1, h1.2, h⟩
  · rintro ⟨i, h1, h2, h3⟩
    exact ⟨i, by rw [ite_eq_left ⟨h1, h2⟩]; exact h3⟩

/-- lists instead of functions on `Fin N` -/
theorem as_list (R : Fin N → List (Row α)) : ∃ ops : List (List (Row α)), ∃ hN : ops.length = N, ∀ i : Fin ops.length, ops[i] = R (Fin.cast hN i) :=
  ⟨List.ofFn R, by simp, fun i => by simp; rfl⟩

/-- a recorded run of all agents, see `Rec` -/
structure Run (G : Links α) (R : Fin N → List (Row α)) (B : ℕ) (bef : Fin N → Fin N → Prop) : Prop where
  real : ∃ T, Full T ∧ Realizes T G
  once : ((List.ofFn R).flatten.flatten.map cut).Nodup
  sub : ∀ i, ∀ r ∈ R i, ∀ v ∈ r, cut v ∈ G
  len : ∀ i, (R i).length ≤ B
  ne : ∀ i, ∀ r ∈ R i, r ≠ []
  seq : ∀ i k r, (R i)[k]? = some r → Works (now G R {j | bef j i} i k) r

variable {G : Links α} {R : Fin N → List (Row α)} {B : ℕ} {bef : Fin N → Fin N → Prop}

theorem Run.uniq (O : Run G R B bef) {i j : Fin N} {k k' : ℕ} {r r' : Row α} (h : (R i)[k]? = some r) (h' : (R j)[k']? = some r')
    {v v' : Visit α} (hv : v ∈ r) (hv' : v' ∈ r') (e : cut v = cut v') : i = j ∧ k = k' := by
  have h1 := O.once
  have c1 : (List.ofFn R)[(⟨i, by simp⟩ : Fin (List.ofFn R).length)] = R i := by simp
  have c2 : (List.ofFn R)[(⟨j, by simp⟩ : Fin (List.ofFn R).length)] = R j := by simp
  obtain ⟨h2, h3⟩ := rowAt_unique h1 (i := ⟨i, by simp⟩) (j := ⟨j, by simp⟩) (show RowAt _ _ k r by unfold RowAt; rw [c1]; exact h)
    (show RowAt _ _ k' r' by unfold RowAt; rw [c2]; exact h') hv hv' e
  exact ⟨Fin.ext (Fin.mk.inj h2), h3⟩

theorem Run.nd (O : Run G R B bef) {i : Fin N} {r : Row α} (hr : r ∈ R i) : (r.map cut).Nodup :=
  List.Nodup.sublist ((List.sublist_flatten_of_mem (List.mem_flatten.2 ⟨_, by simp [List.mem_ofFn], hr⟩)).map _) O.once

theorem Run.visit (O : Run G R B bef) {i : Fin N} {r : Row α} (hr : r ∈ R i) {v v' : Visit α} (hv : v ∈ r) (hv' : v' ∈ r)
    (e : cut v = cut v') : v = v' := List.inj_on_of_nodup_map (O.nd hr) hv hv' e

/-- **The good agents run in classes.** -/
theorem Run.classes (O : Run G R B bef) {X : Links α} {m : ℕ} {f : Fin N → Fin m} {s : Fin N → ℕ} {good : Set (Fin N)}
    (hb1 : ∀ i j, f j < f i → bef j i) (hb2 : ∀ i j, bef j i → f j ≤ f i) (hb3 : ∀ i, ¬ bef i i)
    (hs : ∀ i j, f j < f i → s j + B ≤ s i)
    (hcut : ∀ i ∈ good, ∀ r ∈ R i, (∀ l ∈ cuts r, l ∉ X) ∧ ∀ l ∈ contacts r, l ∉ X)
    (hap : ∀ i ∈ good, ∀ i', i' ≠ i → f i' = f i →
      ¬ ∃ v ∈ (R i).flatten, ∃ v' ∈ (R i').flatten, SamePiece (st G (rowsIn R {k | f k < f i}) \ X) v.1.1 v'.1.1)
    {G' : Links α} (h1 : G' ⊆ G) (h2 : ∀ l ∈ G', l ∉ X)
    (h3 : ∀ i ∉ good, ∀ r ∈ R i, ∀ l ∈ cuts r, l ∉ G') (h4 : ∀ i ∈ good, ∀ r ∈ R i, cuts r ⊆ G') (M : ℕ) :
    Classes G' ((List.range' 0 M).map (tick R s good)) := by
  obtain ⟨ops, hN, hR⟩ := as_list R
  subst hN
  obtain rfl : R = fun i => ops[i] := funext fun i => (hR i).symm
  have he : List.ofFn (fun i : Fin ops.length => ops[i]) = ops := by apply List.ext_getElem <;> simp
  have O' : Rec G ops B bef := by
    refine ⟨O.real, by have := O.once; rwa [he] at this, fun v hv => ?_, O.len, fun i k r h => ?_⟩
    · obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
      obtain ⟨o, ho, hr⟩ := List.mem_flatten.1 hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      exact O.sub ⟨i, hi⟩ r hr v hv
    · exact O.seq i k r h
  have := lockstep O' hb1 hb2 hb3 hs hcut hap h1 h2 h3 h4 M
  convert this using 3
  unfold tick tk
  congr 1

/-- **The good agents' rows as a plan.** `E` are the kept links. -/
theorem Run.plan (O : Run G R B bef) {E X : Links α} {s : Fin N → ℕ} {good : Set (Fin N)} 
    (hall : ∀ l, l ∈ G \ E ↔ ∃ i, ∃ r ∈ R i, l ∈ cuts r) {M : ℕ} (hM : ∀ i, s i + B ≤ M) :
    IsPlan ((E \ X) ∪ {l | ∃ i ∈ good, ∃ r ∈ R i, l ∈ cuts r}) (E \ X) {l | ∃ i ∈ good, ∃ r ∈ R i, l ∈ contacts r}
      ((List.range' 0 M).map (tick R s good)) := by
  classical
  have hmem : ∀ r, r ∈ ((List.range' 0 M).map (tick R s good)).flatten ↔ ∃ i ∈ good, r ∈ R i := by
    intro r
    simp only [List.mem_flatten, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, -, rfl⟩, h⟩
      obtain ⟨i, h1, -, h3⟩ := mem_tick.1 h
      exact ⟨i, h1, List.mem_of_getElem? h3⟩
    · rintro ⟨i, h1, h2⟩
      obtain ⟨k, hk, h3⟩ := List.getElem_of_mem h2
      have := O.len i; have := hM i
      refine ⟨_, ⟨s i + k, by simp; omega, rfl⟩, mem_tick.2 ⟨i, h1, by omega, ?_⟩⟩
      rw [Nat.add_sub_cancel_left, ← h3]; exact List.getElem?_eq_getElem hk
  refine ⟨Set.subset_union_left, ?_, ?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_map, List.pairwise_flatten, List.pairwise_flatten]
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · obtain ⟨i, -, h⟩ := (hmem r).1 hr
      have := O.nd h
      rwa [List.Nodup, List.pairwise_map] at this
    · intro c hc
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
      unfold tick
      rw [List.pairwise_filterMap]
      refine (List.nodup_finRange N).imp ?_
      intro i j hij r hr r' hr' v hv v' hv' e
      split_ifs at hr with a1
      split_ifs at hr' with a2
      exact hij (O.uniq hr hr' hv hv' e).1
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_range' (s := 0) (n := M)).imp ?_
      intro t t' ht r hr r' hr' v hv v' hv' e
      obtain ⟨i, -, a1, a2⟩ := mem_tick.1 hr
      obtain ⟨j, -, b1, b2⟩ := mem_tick.1 hr'
      obtain ⟨rfl, h⟩ := O.uniq a2 b2 hv hv' e
      omega
  · intro l
    constructor
    · rintro ⟨h1 | ⟨i, h1, r, h2, v, hv, rfl⟩, h3⟩
      · exact absurd h1 h3
      · exact ⟨v, List.mem_flatten.2 ⟨r, (hmem r).2 ⟨i, h1, h2⟩, hv⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
      obtain ⟨i, h1, h2⟩ := (hmem r).1 hr
      exact ⟨.inr ⟨i, h1, r, h2, cut_mem hv⟩, fun h => ((hall _).2 ⟨i, r, h2, cut_mem hv⟩).2 h.1⟩
  · intro l
    constructor
    · rintro ⟨i, h1, r, h2, h3⟩; exact ⟨r, (hmem r).2 ⟨i, h1, h2⟩, h3⟩
    · rintro ⟨r, hr, h3⟩; obtain ⟨i, h1, h2⟩ := (hmem r).1 hr; exact ⟨i, h1, r, h2, h3⟩
  · intro r hr
    obtain ⟨i, -, h⟩ := (hmem r).1 hr
    exact O.ne i r h

end Pancake.FT.Att
