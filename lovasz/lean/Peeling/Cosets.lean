import Peeling.Group

/-!
# Hamilton cycles from the graph of cosets
-/

namespace Peeling

open SimpleGraph

universe u

variable {G : Type u} [Group G] [Fintype G] {S : Set G} {H : Subgroup G}

/-- A Hamilton cycle of a graph as a list. -/
lemma exists_list {Q : Type*} [Fintype Q] [DecidableEq Q] {Γ : SimpleGraph Q}
    (h3 : 3 ≤ Fintype.card Q) (h : Γ.IsHamiltonian) :
    ∃ (a b : Q) (l : List Q), (a :: l).Nodup ∧ (a :: l).IsChain Γ.Adj ∧ (∀ x, x ∈ a :: l) ∧
      (a :: l).getLast? = some b ∧ Γ.Adj b a := by
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3] at h
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card Q = m + 2 := ⟨Fintype.card Q - 2, by omega⟩
  have hc := hm
  rw [hm] at h
  obtain ⟨f⟩ := h
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, by simp [hm]⟩
  have hadj : ∀ i : Fin (m + 2), Γ.Adj (f i) (f (i + 1)) := by
    intro i
    apply f.toHom.map_rel
    rw [SimpleGraph.cycleGraph_adj]
    right; abel
  have e : List.ofFn f = f 0 :: List.ofFn (fun i : Fin (m + 1) => f i.succ) := List.ofFn_succ
  refine ⟨f 0, f (Fin.last _), List.ofFn (fun i : Fin (m + 1) => f i.succ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e]; exact List.nodup_ofFn.2 f.injective
  · rw [← e, List.isChain_iff_getElem]
    intro i hi
    rw [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    have := hadj ⟨i, by omega⟩
    have e' : (⟨i, by omega⟩ + 1 : Fin (m + 2)) = ⟨i + 1, hi⟩ := by
      ext; rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hi]
    rwa [e'] at this
  · intro x
    rw [← e, List.mem_ofFn]
    exact hbij.2 x
  · rw [← e, List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_eq_getElem (by simp)]
    simp only [List.getElem_ofFn]; rfl
  · have := hadj (Fin.last _)
    rwa [Fin.last_add_one] at this

omit [Fintype G] in
lemma cosetGraph_adj (hinv : ∀ s ∈ S, s⁻¹ ∈ S) {q q' : G ⧸ H} (h : (cosetGraph S H).Adj q q') :
    ∃ g : G, ∃ s ∈ S, s ∉ H ∧ (g : G ⧸ H) = q ∧ ((g * s : G) : G ⧸ H) = q' := by
  obtain ⟨hne, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  have out : ∀ g s : G, (g : G ⧸ H) ≠ ((g * s : G) : G ⧸ H) → s ∉ H := fun g s h1 h2 =>
    h1 (QuotientGroup.eq.2 (by simpa using h2))
  rcases h with ⟨g, s, hs, rfl, rfl⟩ | ⟨g, s, hs, rfl, rfl⟩
  · exact ⟨g, s, hs, out _ _ hne, rfl, rfl⟩
  · exact ⟨g * s, s⁻¹, hinv s hs, fun h1 => out _ _ hne.symm (by simpa using H.inv_mem h1), rfl,
      by simp⟩

variable {OK : G → G → Prop}

theorem hamiltonian_of_cosets [DecidableEq G] [DecidableEq (G ⧸ H)] [Fintype (G ⧸ H)]
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hmul : ∀ g u v, OK u v → OK (g * u) (g * v))
    (hclose : ∀ g, ∀ s ∈ S, s ∉ H → OK (g * s) g)
    (hfree : ∀ s ∈ S, s ∉ H → Free H OK s)
    (h : ∀ u ∈ H, ∀ v ∈ H, OK u v → HamPath (Arc S) H u v)
    (h3 : 3 ≤ Fintype.card (G ⧸ H)) (hQ : (cosetGraph S H).IsHamiltonian) :
    (mulCayley S).IsHamiltonian := by
  obtain ⟨a, b, l, h1, h2, hall, hb, hba⟩ := exists_list h3 hQ
  obtain ⟨g, s, hs, hsH, rfl, rfl⟩ := cosetGraph_adj hinv hba
  have hc := concat (R := Arc S) (π := (QuotientGroup.mk : G → G ⧸ H)) (OK := OK) l _ h1
    (h2.imp fun q q' hqq => by
      obtain ⟨x, t, ht, htH, rfl, rfl⟩ := cosetGraph_adj hinv hqq
      exact link_of hmul ht (hfree t ht htH))
    (fun r _ => good_of hmul h r) (g * s) g rfl hb (hclose g s hs hsH)
  have hc' : HamPath (Arc S) Set.univ (g * s) g := by
    convert hc using 1
    ext x; simp only [Set.mem_univ, true_iff]; exact hall _
  have hcard : 3 ≤ Fintype.card G := h3.trans
    (Fintype.card_le_of_surjective _ (QuotientGroup.mk_surjective (s := H)))
  refine isHamiltonian_of_hamPath hcard hc' ?_ (by simpa [Arc] using hs)
  intro e
  exact hsH (by have : s = 1 := by simpa using e
                rw [this]; exact H.one_mem)

/-- **Reduction theorem.** If the part of the Cayley graph on a subgroup `H` is Hamilton-connected
and overlaps have at least three elements, a Hamilton cycle of the graph of cosets lifts. -/
theorem Connected.lift [DecidableEq G] [DecidableEq (G ⧸ H)] [Fintype (G ⧸ H)]
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hover : ∀ s ∈ S, s ∉ H → 3 ≤ Nat.card (overlap H s))
    (h : Connected S H) (h3 : 3 ≤ Fintype.card (G ⧸ H)) (hQ : (cosetGraph S H).IsHamiltonian) :
    (mulCayley S).IsHamiltonian := by
  refine hamiltonian_of_cosets (OK := fun u v => u ≠ v) hinv (fun g u v h => by simpa using h) ?_
    (fun s h1 h2 => free_ne (hover s h1 h2)) h h3 hQ
  intro g s _ hsH e
  have : s = 1 := by simpa using e
  exact hsH (this ▸ H.one_mem)

/-- The same for Hamilton-laceable graphs. -/
theorem Laceable.lift [DecidableEq G] [DecidableEq (G ⧸ H)] [Fintype (G ⧸ H)] {χ : G →* ℤˣ}
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hodd : ∀ s ∈ S, χ s = -1)
    (hover : ∀ s ∈ S, s ∉ H → ∃ m ∈ overlap H s, χ m = -1)
    (h : Laceable S χ H) (h3 : 3 ≤ Fintype.card (G ⧸ H)) (hQ : (cosetGraph S H).IsHamiltonian) :
    (mulCayley S).IsHamiltonian := by
  refine hamiltonian_of_cosets (OK := fun u v => χ u ≠ χ v) hinv (fun g u v h => by simpa using h)
    ?_ (fun s h1 h2 => free_colour (hodd s h1) (hover s h1 h2)) h h3 hQ
  intro g s hs _
  rw [map_mul, hodd s hs]
  rcases Int.units_eq_one_or (χ g) with h | h <;> rw [h] <;> decide

omit [Fintype G] in
/-- The graph of cosets is connected if `S` generates `G`. -/
theorem cosetGraph_connected (hgen : Subgroup.closure S = ⊤) : (cosetGraph S H).Connected := by
  have hr : ∀ g x : G, (cosetGraph S H).Reachable ((x : G) : G ⧸ H) ((x * g : G) : G ⧸ H) := by
    intro g
    have hg : g ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      intro x
      by_cases he : (x : G ⧸ H) = ((x * s : G) : G ⧸ H)
      · rw [← he]
      · exact ((SimpleGraph.fromRel_adj _ _ _).2 ⟨he, Or.inl ⟨x, s, hs, rfl, rfl⟩⟩).reachable
    | one => intro x; rw [mul_one]
    | mul a b _ _ ha hb => intro x; rw [← mul_assoc]; exact (ha x).trans (hb (x * a))
    | inv a _ ha => intro x; simpa using (ha (x * a⁻¹)).symm
  have : Nonempty (G ⧸ H) := ⟨((1 : G) : G ⧸ H)⟩
  refine SimpleGraph.Connected.mk ?_
  intro p q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  simpa using hr (x⁻¹ * y) x

/-- Multiplication by `g` as an automorphism of the graph of cosets. -/
def cosetAut (S : Set G) (H : Subgroup G) (g : G) : cosetGraph S H ≃g cosetGraph S H where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    have key : ∀ g : G, ∀ a b : G ⧸ H, (cosetGraph S H).Adj a b →
        (cosetGraph S H).Adj (g • a) (g • b) := by
      intro g a b h
      obtain ⟨hne, h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hne (MulAction.injective g e), ?_⟩
      rcases h with ⟨x, s, hs, rfl, rfl⟩ | ⟨x, s, hs, rfl, rfl⟩
      · exact Or.inl ⟨g * x, s, hs, rfl, by rw [mul_assoc]; rfl⟩
      · exact Or.inr ⟨g * x, s, hs, rfl, by rw [mul_assoc]; rfl⟩
    intro a b
    refine ⟨fun h => ?_, key g a b⟩
    simpa using key g⁻¹ _ _ h

omit [Fintype G] in
/-- `G` permutes the cosets transitively and preserves the graph. -/
theorem cosetGraph_transitive (p q : G ⧸ H) :
    ∃ φ : cosetGraph S H ≃g cosetGraph S H, φ p = q := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G p q
  exact ⟨cosetAut S H g, hg⟩

omit [Fintype G] in
/-- If all elements of `S` outside `H` are equal to `s`, the graph of cosets is arc-transitive. -/
theorem cosetGraph_arcTransitive (hinv : ∀ s ∈ S, s⁻¹ ∈ S) {s : G}
    (hone : ∀ t ∈ S, t ∉ H → t = s) {p q p' q' : G ⧸ H} (h : (cosetGraph S H).Adj p q)
    (h' : (cosetGraph S H).Adj p' q') :
    ∃ φ : cosetGraph S H ≃g cosetGraph S H, φ p = p' ∧ φ q = q' := by
  obtain ⟨x, t, ht, htH, rfl, rfl⟩ := cosetGraph_adj hinv h
  obtain ⟨y, r, hr, hrH, rfl, rfl⟩ := cosetGraph_adj hinv h'
  obtain rfl := hone t ht htH
  obtain rfl := hone r hr hrH
  refine ⟨cosetAut S H (y * x⁻¹), ?_, ?_⟩
  · change (((y * x⁻¹) * x : G) : G ⧸ H) = y
    rw [inv_mul_cancel_right]
  · change (((y * x⁻¹) * (x * r) : G) : G ⧸ H) = ((y * r : G) : G ⧸ H)
    congr 1; group

/-- **What a counterexample looks like.** If a connected Cayley graph has no Hamilton cycle, then for
every subgroup `H` of index at least three on which it is Hamilton-connected, with overlaps of at
least three elements, the graph of cosets is a connected graph with a transitive group of
automorphisms and has no Hamilton cycle either. -/
theorem counterexample [DecidableEq G] [DecidableEq (G ⧸ H)] [Fintype (G ⧸ H)]
    (hgen : Subgroup.closure S = ⊤) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hno : ¬ (mulCayley S).IsHamiltonian) (h : Connected S H)
    (hover : ∀ s ∈ S, s ∉ H → 3 ≤ Nat.card (overlap H s)) (h3 : 3 ≤ Fintype.card (G ⧸ H)) :
    (cosetGraph S H).Connected ∧ (∀ p q, ∃ φ : cosetGraph S H ≃g cosetGraph S H, φ p = q) ∧
      ¬ (cosetGraph S H).IsHamiltonian :=
  ⟨cosetGraph_connected hgen, cosetGraph_transitive, fun hQ => hno (h.lift hinv hover h3 hQ)⟩

/-! ### Hamilton paths -/

/-- The graph has a Hamilton path. -/
def Traceable {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.IsChain Γ.Adj ∧ ∀ x, x ∈ l

omit [Fintype G] in
lemma traceable_of_cosets (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hmul : ∀ g u v, OK u v → OK (g * u) (g * v))
    (hends : ∀ a b : G, ∃ u v : G, (u : G ⧸ H) = a ∧ (v : G ⧸ H) = b ∧ OK u v)
    (hfree : ∀ s ∈ S, s ∉ H → Free H OK s)
    (h : ∀ u ∈ H, ∀ v ∈ H, OK u v → HamPath (Arc S) H u v)
    (hQ : Traceable (cosetGraph S H)) : Traceable (mulCayley S) := by
  obtain ⟨l, h1, h2, hall⟩ := hQ
  rcases l with _ | ⟨q, l⟩
  · exact absurd (hall ((1 : G) : G ⧸ H)) (by simp)
  obtain ⟨b, hb⟩ : ∃ b, (q :: l).getLast? = some b :=
    ⟨(q :: l).getLast (by simp), List.getLast?_eq_getLast_of_ne_nil _⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨u, v, hu, hv, ho⟩ := hends x y
  obtain ⟨m, m1, m2, -, -, m5⟩ := concat (R := Arc S) (π := (QuotientGroup.mk : G → G ⧸ H))
    (OK := OK) l _ h1
    (h2.imp fun q q' hqq => by
      obtain ⟨x, t, ht, htH, rfl, rfl⟩ := cosetGraph_adj hinv hqq
      exact link_of hmul ht (hfree t ht htH))
    (fun r _ => good_of hmul h r) u v hu (hb.trans (congrArg some hv.symm)) ho
  refine ⟨m, m1, ?_, fun z => (m5 z).2 (hall _)⟩
  have m1' : m.IsChain (· ≠ ·) := List.Pairwise.isChain m1
  rw [List.isChain_iff_getElem] at m1' m2 ⊢
  exact fun i hi => (mulCayley_adj _ _ _).2 ⟨m1' i hi, Or.inl (m2 i hi)⟩

/-- **Reduction for Hamilton paths.** -/
theorem Connected.lift_path (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hover : ∀ s ∈ S, s ∉ H → 3 ≤ Nat.card (overlap H s)) (hH : H ≠ ⊥)
    (h : Connected S H) (hQ : Traceable (cosetGraph S H)) : Traceable (mulCayley S) := by
  refine traceable_of_cosets (OK := fun u v => u ≠ v) hinv (fun g u v h => by simpa using h)
    ?_ (fun s h1 h2 => free_ne (hover s h1 h2)) h hQ
  intro a b
  obtain ⟨⟨k, hk⟩, hk'⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hH
  have hk1 : k ≠ 1 := fun e => hk' (Subtype.ext e)
  by_cases hab : a = b
  · subst hab
    exact ⟨a, a * k, rfl, (QuotientGroup.eq.2 (by simpa using hk)).symm, by simpa using hk1⟩
  · exact ⟨a, b, rfl, rfl, hab⟩

/-- **What a counterexample to the Lovász conjecture looks like.** If a connected Cayley graph has no
Hamilton path, then for every subgroup `H ≠ 1` on which it is Hamilton-connected, with overlaps of
at least three elements, the graph of cosets is a smaller connected graph with a transitive group of
automorphisms and has no Hamilton path either. -/
theorem counterexample_path [Fintype (G ⧸ H)] (hgen : Subgroup.closure S = ⊤)
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hno : ¬ Traceable (mulCayley S)) (hH : H ≠ ⊥) (h : Connected S H)
    (hover : ∀ s ∈ S, s ∉ H → 3 ≤ Nat.card (overlap H s)) :
    (cosetGraph S H).Connected ∧ (∀ p q, ∃ φ : cosetGraph S H ≃g cosetGraph S H, φ p = q) ∧
      ¬ Traceable (cosetGraph S H) ∧ Fintype.card (G ⧸ H) < Fintype.card G := by
  refine ⟨cosetGraph_connected hgen, cosetGraph_transitive,
    fun hQ => hno (h.lift_path hinv hover hH hQ), ?_⟩
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
  have h2 : 1 < Nat.card H := Subgroup.one_lt_card_iff_ne_bot H |>.2 hH
  have h3 : 0 < Fintype.card G := Fintype.card_pos
  rw [h1] at h3 ⊢
  exact lt_mul_of_one_lt_right (Nat.pos_of_mul_pos_right h3) h2

/-! ### One involution outside the subgroup: no condition on overlaps -/

omit [Fintype G] in
/-- If the involution `s` is the only element of `S` outside `H`, entry and exit of a coset differ
because they lead to different cosets. -/
lemma concat_involution {s : G} (hs : s ∈ S) (hs2 : s * s = 1)
    (h : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → HamPath (Arc S) H u v) :
    ∀ (qs : List (G ⧸ H)) (q q' : G ⧸ H), (q :: q' :: qs).Nodup →
      (q :: q' :: qs).IsChain (fun a b => ∃ g : G, (g : G ⧸ H) = a ∧ ((g * s : G) : G ⧸ H) = b) →
      ∀ u v : G, (u : G ⧸ H) = q → (q :: q' :: qs).getLast? = some (v : G ⧸ H) →
      ((u * s : G) : G ⧸ H) ≠ q' →
      (∀ l a b, q :: q' :: qs = l ++ [a, b] → ((v * s : G) : G ⧸ H) ≠ a) →
      HamPath (Arc S) {x : G | (x : G ⧸ H) ∈ q :: q' :: qs} u v := by
  have good := fun q => good_of (OK := fun u v => u ≠ v) (fun g u v h => by simpa using h) h q
  intro qs
  induction qs with
  | nil =>
    intro q q' hn hc u v hu hv h1 h2
    rw [List.isChain_cons_cons] at hc
    obtain ⟨y, hy, hy'⟩ := hc.1
    have hv' : (v : G ⧸ H) = q' := by simpa using hv.symm
    have hvs := h2 [] q q' rfl
    have p1 := good q u y hu hy (fun e => h1 (by rw [e]; exact hy'))
    have p2 := good q' (y * s) v hy' hv' (fun e => hvs (by
      rw [← e, mul_assoc, hs2, mul_one]; exact hy))
    have := p1.append p2 (by simpa [Arc] using hs) (by
      intro x hx hx'
      have e1 : (x : G ⧸ H) = q := hx
      have e2 : (x : G ⧸ H) = q' := hx'
      simp [← e1, ← e2] at hn)
    convert this using 1
    ext x; simp
  | cons q'' qs ih =>
    intro q q' hn hc u v hu hv h1 h2
    rw [List.isChain_cons_cons] at hc
    obtain ⟨y, hy, hy'⟩ := hc.1
    have hn' := List.nodup_cons.1 hn
    have p1 := good q u y hu hy (fun e => h1 (by rw [e]; exact hy'))
    have p2 := ih q' q'' hn'.2 hc.2 (y * s) v hy' (by simpa using hv) (by
      rw [mul_assoc, hs2, mul_one]
      rw [hy]; rintro rfl; simp at hn) (fun l a b e => h2 (q :: l) a b (by rw [e]; rfl))
    have := p1.append p2 (by simpa [Arc] using hs) (by
      intro x hx hx'
      have e1 : (x : G ⧸ H) = q := hx
      have e2 : (x : G ⧸ H) ∈ q' :: q'' :: qs := hx'
      exact hn'.1 (e1 ▸ e2))
    convert this using 1
    ext x; simp

/-- **Reduction to arc-transitive graphs.** Let the involution `s` be the only element of `S` outside
`H`, and let the part of the Cayley graph on `H` be Hamilton-connected. Then a Hamilton cycle of the
graph of cosets lifts, whatever the overlap is. -/
theorem Connected.lift_involution [DecidableEq G] [DecidableEq (G ⧸ H)] [Fintype (G ⧸ H)] {s : G}
    (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hs : s ∈ S) (hs2 : s * s = 1) (hone : ∀ t ∈ S, t ∉ H → t = s)
    (h : Connected S H) (h3 : 3 ≤ Fintype.card (G ⧸ H)) (hQ : (cosetGraph S H).IsHamiltonian) :
    (mulCayley S).IsHamiltonian := by
  obtain ⟨a, b, l, h1, h2, hall, hb, hba⟩ := exists_list h3 hQ
  obtain ⟨g, t, ht, htH, rfl, rfl⟩ := cosetGraph_adj hinv hba
  obtain rfl := hone t ht htH
  have hlen : 3 ≤ ((((g * t : G) : G ⧸ H)) :: l).length := by
    refine h3.trans ?_
    rw [← List.toFinset_card_of_nodup h1, ← Finset.card_univ]
    exact Finset.card_le_card fun x _ => List.mem_toFinset.2 (hall x)
  obtain ⟨q', q'', l, rfl⟩ : ∃ q' q'' l', l = q' :: q'' :: l' := by
    rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨x, y, l, rfl⟩
  have hcard : 3 ≤ Fintype.card G := h3.trans
    (Fintype.card_le_of_surjective _ (QuotientGroup.mk_surjective (s := H)))
  have hc := concat_involution hs hs2 h (q'' :: l) _ q' h1
    (h2.imp fun q q' hqq => by
      obtain ⟨x, r, hr, hrH, rfl, rfl⟩ := cosetGraph_adj hinv hqq
      rw [hone r hr hrH]; exact ⟨x, rfl, rfl⟩) (g * t) g rfl hb ?_ ?_
  · have hc' : HamPath (Arc S) Set.univ (g * t) g := by
      convert hc using 1
      ext x; simp only [Set.mem_univ, true_iff]; exact hall _
    refine isHamiltonian_of_hamPath hcard hc' ?_ (by simpa [Arc] using hs)
    intro e
    exact htH (by have : t = 1 := by simpa using e
                  rw [this]; exact H.one_mem)
  · -- the first block is entered from the last one, which is not the second one
    rw [mul_assoc, hs2, mul_one]
    intro e
    have h1' := (List.nodup_cons.1 (List.nodup_cons.1 h1).2).1
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hb
    exact h1' (e ▸ List.mem_of_getLast? hb)
  · -- the last block leads to the first one, which is not the last but one
    intro m a b e hga
    rcases m with _ | ⟨c, m⟩
    · simp at e
    · rw [List.cons_append, List.cons.injEq] at e
      have h1' := (List.nodup_cons.1 h1).1
      rw [e.2] at h1'
      exact h1' (by rw [hga]; simp)

/-- **A counterexample with one involution outside `H`** gives a smaller arc-transitive graph
without a Hamilton cycle. -/
theorem counterexample_involution [DecidableEq G] [DecidableEq (G ⧸ H)] [Fintype (G ⧸ H)] {s : G}
    (hgen : Subgroup.closure S = ⊤) (hinv : ∀ s ∈ S, s⁻¹ ∈ S) (hs : s ∈ S) (hs2 : s * s = 1)
    (hone : ∀ t ∈ S, t ∉ H → t = s) (hno : ¬ (mulCayley S).IsHamiltonian) (h : Connected S H)
    (h3 : 3 ≤ Fintype.card (G ⧸ H)) :
    (cosetGraph S H).Connected ∧
      (∀ p q p' q', (cosetGraph S H).Adj p q → (cosetGraph S H).Adj p' q' →
        ∃ φ : cosetGraph S H ≃g cosetGraph S H, φ p = p' ∧ φ q = q') ∧
      ¬ (cosetGraph S H).IsHamiltonian :=
  ⟨cosetGraph_connected hgen, fun _ _ _ _ h h' => cosetGraph_arcTransitive hinv hone h h',
    fun hQ => hno (h.lift_involution hinv hs hs2 hone h3 hQ)⟩

end Peeling
