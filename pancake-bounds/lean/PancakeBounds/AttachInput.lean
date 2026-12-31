import PancakeBounds.AttachRestart
import PancakeBounds.LayoutInput

/-!
# The start side of a layout is a start side of the game

`lay_start`: let `d` be the data of an input plan (`LayIn`). The arrows are the used links that no pair cuts. For every set `F` of arrows
there is a plan that makes the pairs, keeps `F` and cuts the other links one by one, in any order. The rows of the pairs are the same for all `F`.
`Policy.of_plan`: a target plan that works in every order is a policy that ignores the past; all its contacts are made (`mean_const`).
-/

namespace Pancake.FT.Att
open Pancake.Rows Finset

variable {t K : ℕ}

/-- the used links that no pair cuts -/
def arrows (d : LayIn t K) : Links (Lt t) := {l | ∃ a ∈ d.kept, (∀ i, ¬ d.C (.inl i) a) ∧ l = d.lk a}

/-- the same pairs; the single cuts are the arrows outside `F` -/
def keepF (d : LayIn t K) (F : Links (Lt t)) : LayIn t K where
  __ := d
  sing := {a | a ∈ d.kept ∧ (∀ i, ¬ d.C (.inl i) a) ∧ d.lk a ∉ F}
  sing_kept := fun _ h => h.1
  sing_pair := fun _ h i hi => ⟨fun e => h.2.1 i ⟨hi, .inl e⟩, fun e => h.2.1 i ⟨hi, .inr (.inl e)⟩⟩
  ex_sing := fun i j h => ⟨fun h' => h'.2.1 i ⟨d.ex_pair _ _ h, .inr (.inr ⟨j, h, .inl rfl⟩)⟩,
    fun h' => h'.2.1 i ⟨d.ex_pair _ _ h, .inr (.inr ⟨j, h, .inr rfl⟩)⟩⟩

variable {d : LayIn t K} {F : Links (Lt t)}

theorem keepF_F (hF : F ⊆ arrows d) : (keepF d F).F = F := by
  ext l
  constructor
  · rintro ⟨a, ha, h, rfl⟩
    by_contra h1
    exact h (.inr a) ⟨⟨ha, fun i => h (.inl i), h1⟩, rfl⟩
  · intro hl
    obtain ⟨a, ha, h, rfl⟩ := hF hl
    refine ⟨a, ha, ?_, rfl⟩
    rintro (i | b) h1
    · exact h i h1
    · obtain ⟨h2, rfl⟩ := h1; exact h2.2.2 hl

/-- **The start side of a layout.** -/
theorem lay_start (hK : 0 < K) (d : LayIn t K) : Disjoint d.E (arrows d) ∧ ∀ B, 4 ≤ B → ∃ UV ops, Start d.G d.E (arrows d) B (4 * K * 4 * K) UV ops := by
  classical
  choose row hrow using LayIn.exists_spec (d := d)
  constructor
  · rw [Set.disjoint_left]
    rintro l ⟨o, h1⟩ ⟨a, -, -, h2⟩
    exact LayIn.contact_not_G (hrow o) ((hrow o).mem_contacts.2 h1) a h2
  intro B hB
  let rowF : Links (Lt t) → Op t → Row (Lt t) := fun F o => match o with
    | .inl i => row (.inl i)
    | .inr b => if b ∈ (keepF d F).sing then [((b, true), (d.nx b, false))] else []
  have hrowF : ∀ F o, (keepF d F).Spec o (rowF F o) := by
    rintro F (i | b)
    · exact hrow (.inl i)
    · by_cases h : b ∈ (keepF d F).sing
      · exact .inl ⟨h, by simp only [rowF, h, ite_true]; rfl⟩
      · exact .inr ⟨h, by simp only [rowF, h, ite_false]⟩
  let ops : Links (Lt t) → List (List (Row (Lt t))) := fun F => (keepF d F).acts.map fun o => [rowF F o]
  have mem : ∀ F r, r ∈ (ops F).flatten ↔ ∃ o, (keepF d F).Act o ∧ r = rowF F o := by
    intro F r
    simp only [ops, List.mem_flatten, List.mem_map, exists_exists_and_eq_and, List.mem_singleton, LayIn.mem_acts]
  refine ⟨univ.filter fun x => ∃ r ∈ (ops ∅).flatten, 2 ≤ r.length ∧ ∃ v w, r.head? = some v ∧ r.getLast? = some w ∧ x = (v.1, w.2), ops, ?_, ?_, ?_, ?_⟩
  · rintro l ⟨a, ha, -, rfl⟩; exact LayIn.mem_G.2 ⟨a, ha, rfl⟩
  · intro F hF
    have := (lay_input_rows hK (keepF d F) (rowF F) (hrowF F)).1
    rwa [keepF_F hF] at this
  · intro F _
    have := (lay_input_rows hK (keepF d F) (rowF F) (hrowF F)).2
    exact ⟨fun o ho => (this.size o ho).trans hB, this.order, this.conflict⟩
  · -- the long rows are the rows of the pairs
    have long : ∀ F F' r, r ∈ (ops F).flatten → 2 ≤ r.length → r ∈ (ops F').flatten := by
      intro F F' r hr h2
      obtain ⟨o, h1, rfl⟩ := (mem F r).1 hr
      rcases o with i | b
      · exact (mem F' _).2 ⟨.inl i, h1, rfl⟩
      · exfalso; revert h2; simp only [rowF]; split_ifs <;> simp
    intro F _ x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, h1, h2⟩; exact ⟨r, long _ _ r hr h1, h1, h2⟩
    · rintro ⟨r, hr, h1, h2⟩; exact ⟨r, long _ _ r hr h1, h1, h2⟩

/-- **A plan that works in every order is a policy.** There is one phase. -/
theorem Policy.of_plan {α : Type} {G E A X : Links α} {ops : List (List (Row α))} {B D : ℕ} (hG : ∃ T, Full T ∧ Realizes T G) (h : IsPlan G E X ops)
    (hf : Flexible G ops B D) (hne : ∀ o ∈ ops, o ≠ []) (hX : X ⊆ A) :
    Policy G E A B (fun _ : Fin ops.length => (0 : Fin 1)) (fun _ i => ops[i]) := by
  have e : List.ofFn (fun i : Fin ops.length => ops[i]) = ops := by apply List.ext_getElem <;> simp
  have O : Restart.Ops G ops B := ⟨hG, h.once, fun v hv => ((h.all _).2 ⟨v, hv, rfl⟩).1, h.nonempty, hf.size, hf.order⟩
  have mem : ∀ i : Fin ops.length, ∀ r ∈ ops[i], r ∈ ops.flatten := fun i r hr => List.mem_flatten.2 ⟨_, List.getElem_mem i.2, hr⟩
  refine ⟨h.keep, fun σ l => (h.all l).trans ?_, fun σ => by rw [e]; exact h.once, fun _ _ _ _ h => h, fun σ i => hf.size _ (List.getElem_mem i.2),
    fun σ i => hne _ (List.getElem_mem i.2), fun σ i r hr => h.nonempty r (mem i r hr), fun σ i r hr l hl => hX ((h.contacts l).2 ⟨r, mem i r hr, hl⟩),
    fun σ i k r hr => ?_, fun _ _ _ _ _ => rfl⟩
  · constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
      obtain ⟨i, k, h1⟩ := mem_ops.1 hr
      exact ⟨i, r, h1.mem, cut_mem hv⟩
    · rintro ⟨i, r, hr, v, hv, rfl⟩; exact ⟨v, List.mem_flatten.2 ⟨r, mem i r hr, hv⟩, rfl⟩
  · exact (O.state {j | Bef (fun _ => (0 : Fin 1)) σ j i}).2 i (fun h1 => Bef.irr i (show Bef (fun _ => (0 : Fin 1)) σ i i from h1)) k r hr

theorem mean_const {α : Type} {N : ℕ} (R : Fin N → List (Row α)) :
    mean (fun _ : Equiv.Perm (Fin N) => R) = ({l | ∃ i, ∃ r ∈ R i, l ∈ contacts r}.ncard : ℕ) := by
  unfold mean made
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

end Pancake.FT.Att
