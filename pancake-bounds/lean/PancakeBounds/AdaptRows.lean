import PancakeBounds.AdaptState

/-!
# The first half with rows chosen from the state: the rows

`Lay.Todo`: rows that do what an operation has to do. `Lay.Poss`: in every state of the other operations there are such rows that work. Then
for all given windows there are rows for a plan in which every operation is made for the state that it meets (`Lay.windowed`), and this is a plan (`Lay.plan`).
-/

namespace Pancake.FT.Adapt
open Pancake.Rows Long
variable {n K N : ℕ} {d : Line (Fin n) n K}
namespace Lay
variable (L : Lay d N)

/-- `rows` cut all links below the blocks of the operation `i`, and join each of these blocks as `σ` says -/
structure Todo (σ : Fin n → Bool) (i : Fin N) (rows : List (Row (Fin n))) : Prop where
  nodup : (rows.flatten.map cut).Nodup
  cuts : ∀ l, (∃ v ∈ rows.flatten, l = cut v) ↔ ∃ a, L.Bl a ∧ L.own a = i ∧ l = d.lk a
  nonempty : ∀ r ∈ rows, r ≠ []
  contacts : ∀ l, (∃ r ∈ rows, l ∈ contacts r) ↔
    ∃ x ∈ L.gl, L.own x = i ∧ ∃ y : Fin n, (y : ℕ) = x + 1 ∧ l = s((x, !σ x), (y, σ y))

/-- every operation can be carried out in every state of the others -/
def Poss : Prop := ∀ (i : Fin N) (S : Set (Fin N)) (σ : Fin n → Bool), L.Sg σ → i ∉ S →
  ∃ σ' rows, L.Sg σ' ∧ L.Todo σ' i rows ∧ WorkAll (L.sta S σ) rows

variable {L}

theorem Todo.congr {σ σ' : Fin n → Bool} {i : Fin N} {rows : List (Row (Fin n))} (h : L.Todo σ i rows)
    (e : ∀ x, L.own x = i → σ x = σ' x) : L.Todo σ' i rows where
  nodup := h.nodup
  cuts := h.cuts
  nonempty := h.nonempty
  contacts l := by
    rw [h.contacts]
    refine exists_congr fun x => and_congr_right fun hx => and_congr_right fun hi => exists_congr fun y =>
      and_congr_right fun hy => ?_
    rw [e x hi, e y ((L.own_eq x hx y hy).trans hi)]

theorem sta_congr {σ σ' : Fin n → Bool} {S : Set (Fin N)} (e : ∀ x, L.own x ∈ S → σ x = σ' x) : L.sta S σ = L.sta S σ' := by
  have : con (L.A S) σ = con (L.A S) σ' := by
    ext l
    refine exists_congr fun x => and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy => ?_
    rw [e x hx.2, e y (by rw [L.own_eq x hx.1 y hy]; exact hx.2)]
  rw [sta, sta, this]

theorem sta_empty (σ : Fin n → Bool) : L.sta ∅ σ = d.G := by
  ext l
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨x, hx, -⟩)
    · exact ⟨a, by by_contra h; exact ha (.inl h), rfl⟩
    · exact absurd hx.2 (by simp)
  · rintro ⟨a, ha, rfl⟩
    exact .inl ⟨a, fun h => h.elim (fun h => h ha) fun h => absurd h.2 (by simp), rfl⟩

theorem Todo.cut_mem {σ : Fin n → Bool} {i : Fin N} {rows : List (Row (Fin n))} (h : L.Todo σ i rows) {v : Visit (Fin n)}
    (hv : v ∈ rows.flatten) : ∃ a, L.Bl a ∧ L.own a = i ∧ cut v = d.lk a := (h.cuts _).1 ⟨v, hv, rfl⟩

theorem Todo.cut_sta {σ σ' : Fin n → Bool} {i : Fin N} {rows : List (Row (Fin n))} (h : L.Todo σ i rows) {S : Set (Fin N)}
    (hi : i ∉ S) {v : Visit (Fin n)} (hv : v ∈ rows.flatten) : cut v ∈ L.sta S σ' := by
  obtain ⟨a, h1, h2, h3⟩ := h.cut_mem hv
  rw [h3]
  refine .inl ⟨a, ?_, rfl⟩
  rintro (h4 | h4)
  · exact h4 (L.kept a h1)
  · exact hi (h2 ▸ h4.2)

/-- the state after one more operation -/
theorem perform_op {σ : Fin n → Bool} (hσ : L.Sg σ) {S : Set (Fin N)} {i : Fin N} (hi : i ∉ S) {rows : List (Row (Fin n))}
    (h : L.Todo σ i rows) : performAll (L.sta S σ) rows = L.sta (insert i S) σ := by
  have hM : Matching (L.sta S σ) := .of_real (L.real hσ S)
  rw [performAll_eq hM rows ?_ ?_]
  rotate_left
  · rintro r hr _ ⟨v, hv, rfl⟩
    exact h.cut_sta hi (List.mem_flatten.2 ⟨r, hr, hv⟩)
  · exact fun r hr => List.Nodup.sublist ((List.sublist_flatten_of_mem hr).map _) h.nodup
  have hcut : ∀ l, (∃ r ∈ rows, l ∈ cuts r) ↔ ∃ a, L.Bl a ∧ L.own a = i ∧ l = d.lk a := by
    intro l; rw [← h.cuts]
    constructor
    · rintro ⟨r, hr, v, hv, rfl⟩; exact ⟨v, List.mem_flatten.2 ⟨r, hr, hv⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
      exact ⟨r, hr, v, hv, rfl⟩
  ext l
  constructor
  · rintro (⟨h1, h2⟩ | h1)
    · have h3 : ∀ a, L.Bl a → L.own a = i → l ≠ d.lk a := fun a h3 h4 h5 => by
        obtain ⟨r, hr, hl⟩ := (hcut l).2 ⟨a, h3, h4, h5⟩
        exact h2 r hr hl
      rcases h1 with ⟨a, ha, rfl⟩ | ⟨x, hx, y, hy, rfl⟩
      · refine .inl ⟨a, ?_, rfl⟩
        rintro (h4 | ⟨h4, h5⟩)
        · exact ha (.inl h4)
        · rcases h5 with h5 | h5
          · exact h3 a h4 h5 rfl
          · exact ha (.inr ⟨h4, h5⟩)
      · exact .inr ⟨x, ⟨hx.1, .inr hx.2⟩, y, hy, rfl⟩
    · obtain ⟨x, hx, h2, y, hy, rfl⟩ := (h.contacts l).1 h1
      exact .inr ⟨x, ⟨hx, .inl h2⟩, y, hy, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨x, hx, y, hy, rfl⟩)
    · refine .inl ⟨.inl ⟨a, fun h1 => ha ?_, rfl⟩, fun r hr hl => ?_⟩
      · exact h1.imp id fun h2 => ⟨h2.1, .inr h2.2⟩
      · obtain ⟨b, h1, h2, h3⟩ := (hcut _).1 ⟨r, hr, hl⟩
        obtain rfl := d.lk_inj h3
        exact ha (.inr ⟨h1, .inl h2⟩)
    · rcases hx.2 with h1 | h1
      · exact .inr ((h.contacts _).2 ⟨x, hx.1, h1, y, hy, rfl⟩)
      · refine .inl ⟨.inr ⟨x, ⟨hx.1, h1⟩, y, hy, rfl⟩, fun r hr hl => ?_⟩
        obtain ⟨b, -, h2, h3⟩ := (hcut _).1 ⟨r, hr, hl⟩
        have h4 : L.own y ∈ S := by rw [L.own_eq x hx.1 y hy]; exact h1
        rcases Sym2.eq_iff.1 h3 with ⟨h5, -⟩ | ⟨-, h5⟩
        · obtain rfl := (Prod.mk.inj h5).1; exact hi (h2 ▸ h1)
        · obtain rfl := (Prod.mk.inj h5).1; exact hi (h2 ▸ h4)

/-- the state after some operations, in any order -/
theorem perform_ops {σ : Fin n → Bool} (hσ : L.Sg σ) (R : Fin N → List (Row (Fin n))) :
    ∀ (J : List (Fin N)) (S : Set (Fin N)), J.Nodup → (∀ j ∈ J, j ∉ S ∧ L.Todo σ j (R j)) →
      performAll (L.sta S σ) (J.map R).flatten = L.sta (S ∪ {j | j ∈ J}) σ := by
  intro J
  induction J with
  | nil => intro S _ _; simp [performAll]
  | cons j J ih =>
    intro S hJ h
    rw [List.nodup_cons] at hJ
    obtain ⟨h1, h2⟩ := h j List.mem_cons_self
    have e : performAll (L.sta S σ) ((j :: J).map R).flatten = performAll (performAll (L.sta S σ) (R j)) (J.map R).flatten := by
      simp [performAll, List.foldl_append]
    rw [e, perform_op hσ h1 h2, ih _ hJ.2]
    · congr 1; ext x; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]; tauto
    · intro k hk
      obtain ⟨h3, h4⟩ := h k (List.mem_cons_of_mem _ hk)
      exact ⟨fun h5 => h5.elim (fun h5 => hJ.1 (h5 ▸ hk)) h3, h4⟩

variable (L) in
/-- there are letters inside the blocks that lie in some way -/
theorem exists_sg : ∃ σ, L.Sg σ := by
  classical
  refine ⟨fun x => decide (x ∉ L.gl), fun x hx _ => by simp [hx], fun y hy _ => by simp [hy]⟩

theorem Sg.glue {τ : Fin N → Fin n → Bool} (h : ∀ i, L.Sg (τ i)) : L.Sg fun x => τ (L.own x) x :=
  ⟨fun x h1 h2 => (h _).1 x h1 h2, fun x h1 h2 => (h _).2 x h1 h2⟩

/-- **Rows made for given windows.** -/
theorem exists_rows (hP : L.Poss) (w : ℕ → ℕ) (kept : Set ℕ) : ∃ (σ : Fin n → Bool) (R : Fin N → List (Row (Fin n))), L.Sg σ ∧
    (∀ i, L.Todo σ i (R i)) ∧ ∀ i : Fin N, (i : ℕ) ∈ kept → WorkAll (L.sta {j | (j : ℕ) ∈ kept ∧ w j < w i} σ) (R i) := by
  classical
  have key : ∀ a : ℕ, ∃ (σ : Fin n → Bool) (R : Fin N → List (Row (Fin n))), L.Sg σ ∧ (∀ i, L.Todo σ i (R i)) ∧
      ∀ i : Fin N, (i : ℕ) ∈ kept → w i < a → WorkAll (L.sta {j | (j : ℕ) ∈ kept ∧ w j < w i} σ) (R i) := by
    intro a
    induction a with
    | zero =>
      obtain ⟨σ₀, h0⟩ := L.exists_sg
      choose τ R h1 h2 h3 using fun i => hP i ∅ σ₀ h0 (by simp)
      exact ⟨fun x => τ (L.own x) x, R, Sg.glue h1, fun i => (h2 i).congr fun x hx => by rw [hx], fun i _ h => absurd h (by omega)⟩
    | succ a ih =>
      obtain ⟨σ, R, h1, h2, h3⟩ := ih
      choose τ R' g1 g2 g3 using fun i : Fin N => hP i {j | (j : ℕ) ∈ kept ∧ w j < w i} σ h1 (by simp)
      let p : Fin N → Prop := fun i => w i = a
      let τ' : Fin N → Fin n → Bool := fun i => if p i then τ i else σ
      have hτ : ∀ i, L.Sg (τ' i) := fun i => by by_cases h : p i <;> simp only [τ', h, ite_true, ite_false]; exacts [g1 i, h1]
      have same : ∀ i : Fin N, w i ≤ a → L.sta {j | (j : ℕ) ∈ kept ∧ w j < w i} (fun x => τ' (L.own x) x) =
          L.sta {j | (j : ℕ) ∈ kept ∧ w j < w i} σ := fun i hi => sta_congr fun x hx => by
        have : ¬ p (L.own x) := fun h => by have h4 := hx.2; have h5 : w (L.own x) = a := h; omega
        simp only [τ', this, ite_false]
      refine ⟨fun x => τ' (L.own x) x, fun i => if p i then R' i else R i, Sg.glue hτ, fun i => ?_, fun i hi hw => ?_⟩
      · by_cases h : p i
        · simp only [h, ite_true]
          exact (g2 i).congr fun x hx => by simp only [hx, τ', h, ite_true]
        · simp only [h, ite_false]
          exact (h2 i).congr fun x hx => by simp only [hx, τ', h, ite_false]
      · rw [same i (by omega)]
        by_cases h : p i
        · simp only [h, ite_true]; exact g3 i
        · simp only [h, ite_false]
          have : w i ≠ a := h
          exact h3 i hi (by omega)
  obtain ⟨σ, R, h1, h2, h3⟩ := key ((Finset.univ.sup fun i : Fin N => w i) + 1)
  exact ⟨σ, R, h1, h2, fun i hi => h3 i hi (Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin N => w i) (Finset.mem_univ i)))⟩

/-! ### Operations that can meet -/

variable (L) in
/-- a fixed graph: going from a cut of `i` to one of `j`, one changes the interval at most at one block -/
def Conf (i j : Fin N) : Prop := ∃ a b u v, (L.Bl a ∧ L.own a = i) ∧ (L.Bl b ∧ L.own b = j) ∧ Ops.int d a = Ops.int d u ∧
  Ops.int d b = Ops.int d v ∧ (u = v ∨ L.own u = L.own v ∧ L.Bl u ∧ L.Bl v)

theorem Conf.symm {i j : Fin N} (h : L.Conf i j) : L.Conf j i := by
  obtain ⟨a, b, u, v, h1, h2, h3, h4, h5⟩ := h
  exact ⟨b, a, v, u, h2, h1, h4, h3, h5.imp Eq.symm fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

theorem conf_of_meet {σ σ₁ σ₂ : Fin n → Bool} {S : Set (Fin N)} {i j : Fin N} {rows rows' : List (Row (Fin n))} (h : L.Todo σ₁ i rows) (h' : L.Todo σ₂ j rows')
    (hm : ∃ r ∈ rows, ∃ r' ∈ rows', Meet (L.sta S σ) r r') : L.Conf i j := by
  obtain ⟨r, hr, r', hr', v, hv, v', hv', hm⟩ := hm
  have key : ∀ {τ i rows}, L.Todo τ i rows → ∀ r ∈ rows, ∀ v ∈ r, ∃ a, (L.Bl a ∧ L.own a = i) ∧ Ops.int d a = Ops.int d v.1.1 := by
    intro τ i rows h r hr v hv
    obtain ⟨a, h1, h2, h3⟩ := h.cut_mem (List.mem_flatten.2 ⟨r, hr, hv⟩)
    refine ⟨a, ⟨h1, h2⟩, ?_⟩
    rcases Sym2.eq_iff.1 h3 with ⟨h4, -⟩ | ⟨h4, -⟩ <;> rw [h4]
    exact (d.int_nx (L.kept a h1)).symm
  obtain ⟨a, h1, h2⟩ := key h r hr v hv
  obtain ⟨b, h3, h4⟩ := key h' r' hr' v' hv'
  obtain ⟨u, hu⟩ := Line.exists_stop (d := d) (R := L.R S) (R_walls S) _ v.1.1 rfl
  obtain ⟨u', hu'⟩ := Line.exists_stop (d := d) (R := L.R S) (R_walls S) _ v'.1.1 rfl
  exact ⟨a, b, u, u', h1, h3, h2.trans (Ops.stop_int (R_walls S) _ _ rfl hu).symm,
    h4.trans (Ops.stop_int (R_walls S) _ _ rfl hu').symm, own_run (piece hm hu hu')⟩

theorem card_int (hK : 0 < K) (q : ℕ) : (Finset.univ.filter fun b : Fin n => Ops.int d b = q).card ≤ K := by
  have : (Finset.Ico (q * K) (q * K + K)).card = K := by simp
  refine (Finset.card_le_card_of_injOn (fun b => (d.pos b : ℕ)) ?_ ?_).trans this.le
  · intro b hb
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
    have h1 := Nat.div_add_mod (d.pos b) K
    have h2 := Nat.mod_lt (d.pos b) hK
    have h3 : (d.pos b : ℕ) / K = q := hb
    rw [h3, Nat.mul_comm] at h1
    simp only [Finset.coe_Ico, Set.mem_Ico]
    omega
  · exact fun b _ c _ h => d.pos_inj h

open Classical in
theorem conf_degree {B : ℕ} (hB : ∀ i, (Finset.univ.filter fun a => L.Bl a ∧ L.own a = i).card ≤ B) (hK : 0 < K) (i : Fin N)
    (S : Finset (Fin N)) (hS : ∀ j ∈ S, L.Conf i j) : S.card ≤ B * K * (1 + B) * K := by
  let T1 := Finset.univ.filter fun a => L.Bl a ∧ L.own a = i
  let T2 := T1.biUnion fun a => Finset.univ.filter fun u => Ops.int d u = Ops.int d a
  let T3 := T2.biUnion fun u => {u} ∪ Finset.univ.filter fun v => L.Bl v ∧ L.own v = L.own u
  let T4 := T3.biUnion fun v => Finset.univ.filter fun b => Ops.int d b = Ops.int d v
  have c2 : T2.card ≤ B * K := (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => card_int hK _).trans (Nat.mul_le_mul_right _ (hB i))
  have c3 : T3.card ≤ B * K * (1 + B) := (Finset.card_biUnion_le_card_mul _ _ _ fun a _ =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add (by simp) (hB _))).trans (Nat.mul_le_mul_right _ c2)
  have c4 : T4.card ≤ B * K * (1 + B) * K := (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => card_int hK _).trans (Nat.mul_le_mul_right _ c3)
  refine (Finset.card_le_card fun j hj => ?_).trans ((Finset.card_image_le (s := T4) (f := L.own)).trans c4)
  obtain ⟨a, b, u, v, h1, h2, h3, h4, h5⟩ := hS j hj
  refine Finset.mem_image.2 ⟨b, ?_, h2.2⟩
  simp only [T4, T3, T2, T1, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
  refine ⟨v, ⟨u, ⟨a, h1, h3.symm⟩, ?_⟩, h4⟩
  exact h5.imp Eq.symm fun h => ⟨h.2.2, h.1.symm⟩

/-! ### The plan -/

variable (L) in
/-- the links below the kept singles -/
def F : Links (Fin n) := {l | ∃ a ∈ d.kept, ¬ L.Bl a ∧ l = d.lk a}

open Classical in
theorem Todo.length {σ : Fin n → Bool} {i : Fin N} {rows : List (Row (Fin n))} (h : L.Todo σ i rows) :
    rows.flatten.length = (Finset.univ.filter fun a => L.Bl a ∧ L.own a = i).card := by
  rw [← List.length_map (f := cut), ← List.toFinset_card_of_nodup h.nodup, ← Finset.card_image_of_injective _ fun a b h => d.lk_inj h]
  congr 1; ext l
  rw [List.mem_toFinset, List.mem_map, Finset.mem_image]
  have := h.cuts l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm (b := l)]
  rw [this]
  exact exists_congr fun a => by tauto

open Classical in
theorem windowed {B : ℕ} (hB : ∀ i, (Finset.univ.filter fun a => L.Bl a ∧ L.own a = i).card ≤ B) {w : ℕ → ℕ} {kept : Set ℕ}
    (hw : ∀ i j : Fin N, (i : ℕ) ∈ kept → (j : ℕ) ∈ kept → i ≠ j → L.Conf i j → w i ≠ w j)
    {σ : Fin n → Bool} (hσ : L.Sg σ) {R : Fin N → List (Row (Fin n))} (hR : ∀ i, L.Todo σ i (R i))
    (hW : ∀ i : Fin N, (i : ℕ) ∈ kept → WorkAll (L.sta {j | (j : ℕ) ∈ kept ∧ w j < w i} σ) (R i)) :
    Windowed d.G (List.ofFn R) B w kept := by
  have hlen : (List.ofFn R).length = N := List.length_ofFn
  have hget : ∀ i : Fin (List.ofFn R).length, (List.ofFn R)[i] = R (i.cast hlen) := fun i => by simp; rfl
  have hst : ∀ (S : List (Fin (List.ofFn R).length)) (i : Fin (List.ofFn R).length), S.Nodup →
      (∀ j, j ∈ S ↔ (j : ℕ) ∈ kept ∧ w j < w i) →
      performAll d.G (S.map ((List.ofFn R)[·])).flatten = L.sta {j | (j : ℕ) ∈ kept ∧ w j < w (i.cast hlen)} σ := by
    intro S i hS h
    have e : S.map ((List.ofFn R)[·]) = (S.map (Fin.cast hlen)).map R := by
      rw [List.map_map]; exact List.map_congr_left fun k _ => hget k
    rw [e, ← L.sta_empty σ, perform_ops hσ R _ ∅ (hS.map (Fin.cast_injective hlen)) fun j _ => ⟨by simp, hR j⟩]
    congr 1; ext j
    simp only [Set.empty_union, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact (h k).1 hk
    · intro hj; exact ⟨j.cast hlen.symm, (h _).2 hj, by simp⟩
  refine ⟨fun o ho => ?_, fun S i hS hi h => ?_, fun S i j hS hi hj hij hwij h hm => ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' R o).1 ho
    rw [(hR i).length]; exact hB i
  · rw [hst S i hS h, hget]; exact hW _ hi
  · rw [hst S i hS h, hget, hget] at hm
    refine hw (i.cast hlen) (j.cast hlen) hi hj (fun e => hij ?_) (conf_of_meet (hR _) (hR _) hm) hwij
    exact Fin.cast_injective hlen e

theorem plan {σ : Fin n → Bool} {R : Fin N → List (Row (Fin n))} (hR : ∀ i, L.Todo σ i (R i)) :
    IsPlan d.G L.F (con L.gl σ) (List.ofFn R) := by
  have hmem : ∀ r, r ∈ (List.ofFn R).flatten ↔ ∃ i, r ∈ R i := fun r => by simp [List.mem_flatten, List.mem_ofFn']
  have hmemv : ∀ v, v ∈ (List.ofFn R).flatten.flatten ↔ ∃ i, v ∈ (R i).flatten := fun v => by
    rw [List.mem_flatten]
    constructor
    · rintro ⟨r, hr, hv⟩; obtain ⟨i, hi⟩ := (hmem r).1 hr; exact ⟨i, List.mem_flatten.2 ⟨r, hi, hv⟩⟩
    · rintro ⟨i, hi⟩; obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hi; exact ⟨r, (hmem r).2 ⟨i, hr⟩, hv⟩
  refine ⟨?_, ?_, fun l => ?_, fun l => ?_, fun r hr => ?_⟩
  · rintro l ⟨a, ha, -, rfl⟩; exact ⟨a, ha, rfl⟩
  · have e : (List.ofFn R).flatten.flatten.map cut = (List.ofFn fun i => (R i).flatten.map cut).flatten := by
      rw [show (List.ofFn fun i => (R i).flatten.map cut) = (List.ofFn R).map fun o => o.flatten.map cut by rw [List.map_ofFn]; rfl]
      induction List.ofFn R with
      | nil => rfl
      | cons o os ih => simp only [List.flatten_cons, List.flatten_append, List.map_append, List.map_cons, ih]
    rw [e, List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
      exact (hR i).nodup
    · rw [List.pairwise_ofFn]
      intro i j hij l h1 h2
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1
      obtain ⟨v', hv', e'⟩ := List.mem_map.1 h2
      obtain ⟨a, -, h3, h4⟩ := (hR i).cut_mem hv
      obtain ⟨b, -, h5, h6⟩ := (hR j).cut_mem hv'
      have := d.lk_inj (h4.symm.trans (e'.symm.trans h6))
      subst this
      exact hij.ne (h3.symm.trans h5)
  · constructor
    · rintro ⟨⟨a, ha, rfl⟩, h2⟩
      have h3 : L.Bl a := by by_contra h3; exact h2 ⟨a, ha, h3, rfl⟩
      obtain ⟨v, hv, h4⟩ := ((hR (L.own a)).cuts _).2 ⟨a, h3, rfl, rfl⟩
      exact ⟨v, (hmemv v).2 ⟨_, hv⟩, h4⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, hi⟩ := (hmemv v).1 hv
      obtain ⟨a, h1, h2, h3⟩ := (hR i).cut_mem hi
      rw [h3]
      refine ⟨⟨a, L.kept a h1, rfl⟩, ?_⟩
      rintro ⟨b, -, h4, h5⟩
      exact h4 (d.lk_inj h5 ▸ h1)
  · constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨r, hr, h1⟩ := ((hR (L.own x)).contacts _).2 ⟨x, hx, rfl, y, hy, rfl⟩
      exact ⟨r, (hmem r).2 ⟨_, hr⟩, h1⟩
    · rintro ⟨r, hr, hl⟩
      obtain ⟨i, hi⟩ := (hmem r).1 hr
      obtain ⟨x, hx, -, y, hy, rfl⟩ := ((hR i).contacts l).1 ⟨r, hi, hl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  · obtain ⟨i, hi⟩ := (hmem r).1 hr; exact (hR i).nonempty r hi
end Lay
end Pancake.FT.Adapt
