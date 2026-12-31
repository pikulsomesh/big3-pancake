import PairLine.Arms
import PairLine.Forest
import PairLine.Build

/-! One extra 8-cycle. When `a * b * a` commutes with `c`, the word `c a b a c a b a` is a relation. If
the number of blocks is odd, this 8-cycle is switched at one block `r`, and octagons join all other
blocks to `r` and the two neighbours of `r` that the 8-cycle meets. -/

set_option linter.unusedSectionVars false

namespace PairLine

open Classical

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

namespace Arms
variable (P : Arms a b z E) (H : Base a b c z E)
include H

/-- **The 2-factor with changed edges in `W`.** `K` is a set of vertices whose `c`-edges are dropped;
the `b`-edges at the other end of the `a`-edges of `K` are dropped too. If every function that is constant
along the 2-factor is constant on `W`, there is a Hamilton cycle. -/
theorem ham [Fintype G] (K : Set G) (hKc : ∀ y ∈ K, y * c ∈ K) (hKb : ∀ y ∈ K, y * z * b ∈ K)
    (hKW : ∀ y ∈ K, (y : G ⧸ E) ∈ P.W ∧ ((y * a : G) : G ⧸ E) ∈ P.W) (hKa : ∀ y ∈ K, y * a ∉ K)
    (hW : ∀ f : G → Prop, P.Inv c f → (∀ x : G, x ∉ K → f (x * c) = f x) →
      (∀ x ∈ K, f (x * a) = f x) → (∀ x : G, ¬ P.Sw x → x * a ∉ K → f (x * b) = f x) →
      ∃ u, ∀ x : G, (x : G ⧸ E) ∈ P.W → f x = u)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have swK : ∀ x, P.Sw x → x ∉ K ∧ x * a ∉ K := fun x hx => by
    constructor <;> intro h
    · exact (P.sw_out H hx).elim (fun h' => h' (hKW x h).1) fun h' => h' (hKW x h).2
    · have := hKW _ h
      rw [H.ra] at this
      exact (P.sw_out H hx).elim (fun h' => h' this.2) fun h' => h' this.1
  let F : SimpleGraph G :=
    { Adj := fun u v => (v = u * a ∧ (P.Sw u ∨ u ∈ K ∨ u * a ∈ K)) ∨ (v = u * c ∧ u ∉ K) ∨
        (v = u * b ∧ ¬ P.Sw u ∧ u * a ∉ K)
      symm := ⟨by
        rintro u v (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h1, h2⟩)
        · refine Or.inl ⟨(H.ra u).symm, ?_⟩
          rw [H.ra]
          rcases h with h | h | h
          exacts [Or.inl (P.sw_a H h), Or.inr (Or.inr h), Or.inr (Or.inl h)]
        · refine Or.inr (Or.inl ⟨(H.rc u).symm, fun h' => h ?_⟩)
          have := hKc _ h'
          rwa [H.rc] at this
        · refine Or.inr (Or.inr ⟨(H.rb u).symm, P.sw_v4' H (by simp [V4]) h1, fun h' => h2 ?_⟩)
          have := hKb _ h'
          rwa [← H.aba, H.ra, H.rb] at this⟩
      loopless := ⟨fun u h => by
        have n1 : u ≠ u * a := fun h => ha (by simpa using h.symm)
        have n2 : u ≠ u * b := fun h => hb (by simpa using h.symm)
        have n3 : u ≠ u * c := fun h => hc (by simpa using h.symm)
        tauto⟩ }
  have ncard : ∀ (u x y : G), x ≠ y → ({u * x, u * y} : Set G).ncard = 2 := fun u x y h =>
    Set.ncard_pair fun h' => h (mul_left_cancel h')
  have nb : ∀ u v : G, F.Adj u v ↔ (v = u * a ∧ (P.Sw u ∨ u ∈ K ∨ u * a ∈ K)) ∨
    (v = u * c ∧ u ∉ K) ∨ (v = u * b ∧ ¬ P.Sw u ∧ u * a ∉ K) := fun u v => Iff.rfl
  refine ham_of_factor F _ ?_ ?_ ?_
  · intro u v h
    refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨h.ne, ?_⟩
    have : v = u * a ∨ v = u * b ∨ v = u * c := by have := (nb u v).1 h; tauto
    rcases this with h | h | h
    exacts [⟨a, by simp, Or.inl h.symm⟩, ⟨b, by simp, Or.inl h.symm⟩, ⟨c, by simp, Or.inl h.symm⟩]
  · intro u
    by_cases h1 : u ∈ K
    · have h2 := hKa u h1
      have h3 : ¬ P.Sw u := fun h => (swK u h).1 h1
      have : F.neighborSet u = {u * a, u * b} := by
        ext v; simp [SimpleGraph.mem_neighborSet, nb, h1, h2, h3]
      rw [this, ncard u a b hab]
    by_cases h2 : P.Sw u ∨ u * a ∈ K
    · have : F.neighborSet u = {u * a, u * c} := by
        ext v
        simp only [SimpleGraph.mem_neighborSet, nb, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [this, ncard u a c hac]
    · have : F.neighborSet u = {u * c, u * b} := by
        ext v
        simp only [SimpleGraph.mem_neighborSet, nb, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [this, ncard u c b hbc.symm]
  · intro v
    have step : ∀ u w, F.Adj u w → F.Reachable 1 w = F.Reachable 1 u := by
      intro u w h
      exact propext ⟨fun h' => h'.trans h.symm.reachable, fun h' => h'.trans h.reachable⟩
    have inv : P.Inv c (fun u => F.Reachable 1 u) := by
      refine ⟨fun x hx => step _ _ (Or.inr (Or.inl ⟨rfl, fun h => hx (hKW x h).1⟩)),
        fun x hx ht => step _ _ (Or.inl ⟨rfl, Or.inl ht⟩),
        fun x hx ht => step _ _ (Or.inr (Or.inr ⟨rfl, ht, fun h => hx ?_⟩))⟩
      have := (hKW _ h).2
      rwa [H.ra] at this
    obtain ⟨u, hu⟩ := hW _ inv (fun x hx => step _ _ (Or.inr (Or.inl ⟨rfl, hx⟩)))
      (fun x hx => step _ _ (Or.inl ⟨rfl, Or.inr (Or.inl hx)⟩))
      (fun x h1 h2 => step _ _ (Or.inr (Or.inr ⟨rfl, h1, h2⟩)))
    have h1 := P.down H inv (orderOf_pos _) u hu 1
    have h2 := P.down H inv (orderOf_pos _) u hu v
    exact (h2.trans h1.symm).mpr (SimpleGraph.Reachable.refl _)

variable {α : Type*} {f : G → α} (F : P.Inv c f)
include F

/-- A block of `W` whose partner is outside `W` and in which one `b`-edge is dropped, at `h`. -/
lemma side (hm : 0 < orderOf (b * c)) {h : G} (hQ : (h : G ⧸ E) ∈ P.W) (hM : P.M (h : G ⧸ E) ∉ P.W)
    (hs : ¬ P.Sw h) (hz1 : z ≠ 1) (hzb : z ≠ b)
    (hc : ∀ x : G, (x : G ⧸ E) = h → f (x * c) = f x)
    (hb : ∀ x : G, (x : G ⧸ E) = h → ¬ P.Sw x → x ≠ h → x ≠ h * b → f (x * b) = f x) :
    ∀ x : G, (x : G ⧸ E) = h → f x = f h := by
  set u := P.M (h : G ⧸ E) with hu
  have pu : P.par u = P.M u := by
    refine (P.sp u hM).resolve_right fun h' => h'.1 ?_
    rw [hu, P.MM]; exact hQ
  have Mu : P.M u = h := P.MM _
  set g := P.rep u * a * b with hgdef
  have cg : Plan.CR b z f g := P.partner H F hm hM pu
  have hg : (g : G ⧸ E) = h := by rw [hgdef, H.mk_mul H.bE, P.rep2 u hM, pu, Mu]
  have S : ∀ x : G, (x : G ⧸ E) ∈ ({(h : G ⧸ E)} : Set (G ⧸ E)) → f (x * c) = f x := hc
  have sg : P.Sw g := P.sw_ab H (P.sw_rep H hM)
  have ne : ¬ ∃ t, V4 b z t ∧ h = g * t := fun ⟨t, ht, e⟩ => hs (e ▸ P.sw_v4 H ht sg)
  have Z : ∀ x : G, (x : G ⧸ E) = h → (¬ ∃ t, V4 b z t ∧ x = g * t) →
      (¬ ∃ t, V4 b z t ∧ x = h * t) → Plan.Z0 b z f x := by
    intro x hx h1 h2
    by_cases tg : P.Sw x
    · rcases P.cls H hx tg with ⟨h3, -⟩ | ⟨v, h3, h4, t, ht, rfl⟩
      · exact absurd hQ h3
      · refine Plan.Z0_v4 H ht (P.child H F hm h3 fun h5 => h1 ⟨t, ht, ?_⟩)
        have : v = u := by rw [hu, ← h4, h5, P.MM]
        rw [this]
    · refine ⟨hb x hx tg (fun e => h2 ⟨1, by simp [V4], by simp [e]⟩)
        (fun e => h2 ⟨b, by simp [V4], e⟩), ?_⟩
      refine hb _ (by rw [H.mk_mul H.zE, hx]) (P.sw_v4' H (by simp [V4]) tg)
        (fun e => h2 ⟨z, by simp [V4], by rw [← e, H.rz]⟩)
        (fun e => h2 ⟨z * b, by simp [V4], ?_⟩)
      rw [← mul_assoc, H.zb, ← e, H.rz]
  have ch : Plan.CR b z f h := two H S (g := g) hg (by rw [hg]) hm ne
    (fun x hx => Z x (hx.trans hg)) cg
  have e1 : f (h * z * b) = f (h * z) := by
    refine hb _ (H.mk_mul H.zE h) (P.sw_v4' H (by simp [V4]) hs) (fun e => hz1 (by simpa using e))
      fun e => hzb (mul_left_cancel e)
  have z0h : Plan.Z0 b z f h := ⟨by rw [ch.2, ch.1, e1], e1⟩
  have oth : ∀ x : G, (x : G ⧸ E) = h → (¬ ∃ t, V4 b z t ∧ x = g * t) → Plan.Z0 b z f x := by
    intro x hx h1
    by_cases h2 : ∃ t, V4 b z t ∧ x = h * t
    · obtain ⟨t, ht, rfl⟩ := h2
      exact Plan.Z0_v4 H ht z0h
    · exact Z x hx h1 h2
  have all : ∀ x : G, (x : G ⧸ E) = h → Plan.Z0 b z f x := by
    intro x hx
    by_cases h1 : ∃ t, V4 b z t ∧ x = g * t
    · obtain ⟨t, ht, rfl⟩ := h1
      exact Plan.Z0_v4 H ht (last H S hg hm fun y hy => oth y (hy.trans hg))
    · exact oth x hx h1
  exact block_const H S hm rfl all rfl (by rw [← e1, ← ch.1])

/-- A block of `W` without partner: all strands are constant. -/
lemma root_zero (hm : 0 < orderOf (b * c)) {r : G ⧸ E} (hr : r ∈ P.W) (hM : P.M r = r)
    (hb : ∀ x : G, (x : G ⧸ E) = r → ¬ P.Sw x → f (x * b) = f x) (x : G) (hx : (x : G ⧸ E) = r) :
    Plan.Z0 b z f x := by
  by_cases tg : P.Sw x
  · rcases P.cls H hx tg with ⟨h3, -⟩ | ⟨v, h3, h4, t, ht, rfl⟩
    · exact absurd hr h3
    · refine Plan.Z0_v4 H ht (P.child H F hm h3 fun h5 => h3 ?_)
      have : v = r := by rw [← hM, ← h4, h5, P.MM]
      rwa [this]
  · exact ⟨hb x hx tg, hb _ (by rw [H.mk_mul H.zE, hx]) (P.sw_v4' H (by simp [V4]) tg)⟩

end Arms

section
variable (H : Base a b c z E)
include H

/-- **The 8-cycle.** `M` is a matching of the blocks that misses only the block of `x`. -/
theorem ham_of_cell [Fintype G] (hcb : c * (z * b) = z * b * c) (hm : 3 ≤ orderOf (b * c))
    (hconn : (blocks a E H.aa H.aE).Connected) (x : G) (M : G ⧸ E → G ⧸ E)
    (hM : ∀ v, M (M v) = v) (hadj : ∀ v, M v ≠ v → (blocks a E H.aa H.aE).Adj v (M v))
    (hfix : ∀ v, M v = v ↔ v = x) (h1 : ((x * a : G) : G ⧸ E) ≠ ((x * c * a : G) : G ⧸ E))
    (h2 : M ((x * a : G) : G ⧸ E) ≠ ((x * c * a : G) : G ⧸ E))
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Fintype (G ⧸ E) := Fintype.ofFinite _
  have hm0 : 0 < orderOf (b * c) := by omega
  have cE : c ∈ E := by
    have := E.mul_mem H.bE H.rE
    rwa [← mul_assoc, H.bb, one_mul] at this
  have mc : ∀ u : G, ((u * c : G) : G ⧸ E) = u := fun u => H.mk_mul cE u
  have mzb : ∀ u : G, ((u * z * b : G) : G ⧸ E) = u := fun u => by rw [H.mk_mul H.bE, H.mk_mul H.zE]
  set r : G ⧸ E := (x : G ⧸ E) with hr
  set Q : G ⧸ E := ((x * a : G) : G ⧸ E) with hQ
  set Q' : G ⧸ E := ((x * c * a : G) : G ⧸ E) with hQ'
  have Qr : Q ≠ r := H.ne_a x
  have Qr' : Q' ≠ r := by have := H.ne_a (x * c); rwa [mc] at this
  have Mr : M r = r := (hfix r).2 rfl
  have MQr : M Q ≠ r := fun h => Qr (by rw [← hM Q, h, Mr])
  have MQr' : M Q' ≠ r := fun h => Qr' (by rw [← hM Q', h, Mr])
  have MQ' : M Q' ≠ Q := fun h => h2 (by rw [← h, hM])
  have MQQ : M Q ≠ Q := fun h => Qr ((hfix Q).1 h)
  have MQQ' : M Q' ≠ Q' := fun h => Qr' ((hfix Q').1 h)
  obtain ⟨par, rk, hp⟩ := exists_forest hconn {r, Q, Q'} ⟨r, by simp⟩ M hM hadj
    (fun v hv h => hv (by simp [(hfix v).1 h]))
  have hrep : ∀ v, ∃ y : G, v ∉ ({r, Q, Q'} : Finset (G ⧸ E)) →
      (y : G ⧸ E) = v ∧ ((y * a : G) : G ⧸ E) = par v := by
    intro v
    by_cases h : v ∉ ({r, Q, Q'} : Finset (G ⧸ E))
    · obtain ⟨y, hy⟩ := (hp v h).1
      exact ⟨y, fun _ => hy⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose rep hrep using hrep
  let P : Arms a b z E :=
    { W := {v | v ∈ ({r, Q, Q'} : Finset (G ⧸ E))}
      M := M
      par := par
      rk := rk
      N := ∑ v, rk v
      rep := rep
      rep1 := fun v h1 => (hrep v h1).1
      rep2 := fun v h1 => (hrep v h1).2
      rkl := fun v h1 => (hp v h1).2.1
      rkN := fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      MM := hM
      sp := fun v h1 => (hp v h1).2.2 }
  have memW : ∀ v, v ∈ P.W ↔ v = r ∨ v = Q ∨ v = Q' := fun v => by
    change v ∈ ({r, Q, Q'} : Finset (G ⧸ E)) ↔ _; simp
  have cb : ∀ y : G, y * c * z * b = y * z * b * c := fun y => by
    have := congrArg (y * ·) hcb
    simpa only [← mul_assoc] using this
  have zbzb : ∀ y : G, y * z * b * z * b = y := fun y => by rw [H.zb y, H.rz, H.rb]
  set K : Set G := {y | y = x ∨ y = x * c ∨ y = x * z * b ∨ y = x * c * z * b} with hK
  have Kr : ∀ y ∈ K, (y : G ⧸ E) = r := by
    rintro y (rfl | rfl | rfl | rfl)
    exacts [rfl, mc _, mzb _, by rw [mzb, mc]]
  -- an element of `K` with its neighbour in one of the two blocks
  have Ka : ∀ y : G, y * a ∈ K → ((y = x * a ∨ y = x * a * b) ∨ (y = x * c * a ∨ y = x * c * a * b)) := by
    intro y hy
    have e : ∀ w : G, w * z * b * a = w * a * b := fun w => by rw [← H.aba, H.ra]
    rcases hy with h | h | h | h
    · left; left; rw [← h, H.ra]
    · right; left; rw [← h, H.ra]
    · left; right; rw [← e, ← h, H.ra]
    · right; right; rw [← e, ← h, H.ra]
  have hKc : ∀ y ∈ K, y * c ∈ K := by
    rintro y (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (H.rc _)
    · exact Or.inr (Or.inr (Or.inr (cb x).symm))
    · exact Or.inr (Or.inr (Or.inl (by rw [cb, H.rc])))
  have hKb : ∀ y ∈ K, y * z * b ∈ K := by
    rintro y (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl (zbzb _)
    · exact Or.inr (Or.inl (zbzb _))
  have zbV : V4 b z (z * b) := by simp [V4]
  have hKW : ∀ y ∈ K, (y : G ⧸ E) ∈ P.W ∧ ((y * a : G) : G ⧸ E) ∈ P.W := by
    intro y hy
    refine ⟨(memW _).2 (Or.inl (Kr y hy)), (memW _).2 (Or.inr ?_)⟩
    rcases hy with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · left; rw [mul_assoc x z b, Plan.mk_ta H zbV]
    · right; rw [mul_assoc (x * c) z b, Plan.mk_ta H zbV]
  have hz1 : z ≠ 1 := fun h => H.aE (by
    have h3 := congrArg (· * b) h
    simp only [H.hz, H.rb, one_mul] at h3
    -- `a * b * a = b`, so `c` commutes with `b`
    exfalso
    have h4 : c * b = b * c := by rw [h, one_mul] at hcb; exact hcb
    have : (b * c) ^ 2 = 1 := by
      rw [pow_two, mul_assoc, ← mul_assoc c, h4, mul_assoc b c c, H.cc, mul_one, H.bb]
    have := orderOf_le_of_pow_eq_one (by norm_num) this
    omega)
  have hzb : z ≠ b := fun h => by
    have h3 := congrArg (· * b) H.hz
    simp only [H.rb] at h3
    rw [h, H.bb] at h3
    have h4 : a * b * a * a = a := by rw [← h3, one_mul]
    rw [H.ra] at h4
    exact hb (by simpa using h4)
  refine P.ham H K hKc hKb hKW (fun y hy h => H.ne_a y ((Kr _ h).trans (Kr y hy).symm)) ?_ ha hb hc hab
    hac hbc
  intro f F fc fa fb
  refine ⟨f x, ?_⟩
  have rW : r ∈ P.W := (memW _).2 (Or.inl rfl)
  have QW : Q ∈ P.W := (memW _).2 (Or.inr (Or.inl rfl))
  have QW' : Q' ∈ P.W := (memW _).2 (Or.inr (Or.inr rfl))
  have x1 : x ∈ K := Or.inl rfl
  have x2 : x * c ∈ K := Or.inr (Or.inl rfl)
  have x3 : x * z * b ∈ K := Or.inr (Or.inr (Or.inl rfl))
  have x4 : x * c * z * b ∈ K := Or.inr (Or.inr (Or.inr rfl))
  have nsw : ∀ y ∈ K, ¬ P.Sw (y * a) := fun y hy h => by
    have := hKW y hy
    rcases P.sw_out H h with h' | h'
    · exact h' this.2
    · rw [H.ra] at h'; exact h' this.1
  -- the two neighbours
  have q1 : ∀ y : G, (y : G ⧸ E) = Q → f y = f x := by
    intro y hy
    rw [← fa x x1]
    refine P.side H F hm0 QW (by rw [memW]; push Not; exact ⟨MQr, MQQ, h2⟩) (nsw x x1) hz1 hzb
      (fun w hw => fc w fun h => Qr (hw.symm.trans (Kr w h))) (fun w hw s n1 n2 => fb w s fun h => ?_) y hy
    rcases Ka w h with (h | h) | (h | h)
    · exact n1 h
    · exact n2 h
    · exact h1 (by rw [hQ', ← h]; exact hw.symm)
    · exact h1 (by rw [hQ', ← H.mk_mul H.bE (x * c * a), ← h]; exact hw.symm)
  have q2 : ∀ y : G, (y : G ⧸ E) = Q' → f y = f (x * c) := by
    intro y hy
    rw [← fa (x * c) x2]
    refine P.side H F hm0 QW' (by rw [memW]; push Not; exact ⟨MQr', MQ', MQQ'⟩) (nsw _ x2) hz1 hzb
      (fun w hw => fc w fun h => Qr' (hw.symm.trans (Kr w h))) (fun w hw s n1 n2 => fb w s fun h => ?_) y hy
    rcases Ka w h with (h | h) | (h | h)
    · exact h1 (by rw [hQ', ← hw, h])
    · exact h1 (by rw [hQ', ← hw, h, H.mk_mul H.bE])
    · exact n1 h
    · exact n2 h
  -- the block `r`
  have zr : ∀ y : G, (y : G ⧸ E) = r → Plan.Z0 b z f y := P.root_zero H F hm0 rW Mr
    fun y hy s => fb y s fun h => H.ne_a y ((Kr _ h).trans hy.symm)
  have line : ∀ i : ℕ, i < orderOf (b * c) → f (x * (b * c) ^ i) = f x := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hy : ((x * (b * c) ^ i : G) : G ⧸ E) = r := H.mk_mul (E.pow_mem H.rE i) x
      have e : x * (b * c) ^ (i + 1) = x * (b * c) ^ i * b * c := by
        rw [pow_succ]; simp only [mul_assoc]
      rw [e, fc _ ?_, (zr _ hy).1, ih (by omega)]
      have key : ∀ t, V4 b z t → (b * c) ^ i * b * c = t → False := fun t ht e => by
        have e' : (b * c) ^ (i + 1) = t := by rw [pow_succ, ← mul_assoc, e]
        have := H.ind (i + 1 : ℕ) (by rw [zpow_natCast, e']; exact ht)
        rw [zpow_natCast] at this
        exact pow_ne_one_of_lt_orderOf (by omega) hi this
      have key' : ∀ t, V4 b z t → (b * c) ^ i = t → t = 1 := fun t ht e => by
        have := H.ind (i : ℕ) (by rw [zpow_natCast, e]; exact ht)
        rwa [zpow_natCast, e] at this
      have can : ∀ s, x * (b * c) ^ i * b = x * s → (b * c) ^ i * b = s := fun s h => by
        rw [mul_assoc x] at h
        exact mul_left_cancel h
      rintro (h | h | h | h)
      · have h4 := can 1 (by rw [mul_one]; exact h)
        have h5 : (b * c) ^ i = b := by
          have := congrArg (· * b) h4
          simpa only [H.rb, one_mul] using this
        exact hb (key' b (by simp [V4]) h5)
      · exact key 1 (by simp [V4]) (by rw [can c h, H.cc])
      · exact hz1 (key' z (by simp [V4]) (mul_right_cancel (can (z * b) (by rw [h, mul_assoc]))))
      · refine key (z * b) zbV ?_
        rw [can (c * (z * b)) (by rw [h]; simp only [mul_assoc]), hcb, H.rc]
  have e1 : f (x * c) = f x := by
    have h3 := line (orderOf (b * c) - 1) (by omega)
    have hy : ((x * (b * c) ^ (orderOf (b * c) - 1) : G) : G ⧸ E) = r := H.mk_mul (E.pow_mem H.rE _) x
    rw [← (zr _ hy).1] at h3
    rw [← h3]; congr 1
    have h4 : (b * c) ^ (orderOf (b * c) - 1) * (b * c) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_orderOf_eq_one]
    have h5 : (b * c) ^ (orderOf (b * c) - 1) * b = c := by
      have := congrArg (· * c) h4
      simpa only [← mul_assoc, H.rc, one_mul] using this
    rw [mul_assoc, h5]
  have e3 : f (x * z * b) = f x := by
    rw [← fa _ x3]; exact q1 _ (by rw [mul_assoc x z b, Plan.mk_ta H zbV])
  have e4 : f (x * c * z * b) = f x := by
    rw [← fa _ x4, ← e1]; exact q2 _ (by rw [mul_assoc (x * c) z b, Plan.mk_ta H zbV])
  have S : ∀ y : G, (y : G ⧸ E) ∈ ({r} : Set (G ⧸ E)) → f (y * c) = f y := by
    intro y _
    by_cases hy : y ∈ K
    · have kk : ∀ w ∈ K, f w = f x := by
        rintro w (rfl | rfl | rfl | rfl)
        exacts [rfl, e1, e3, e4]
      rw [kk _ hy, kk _ (hKc _ hy)]
    · exact fc y hy
  intro y hy
  rcases (memW _).1 hy with h | h | h
  · exact block_const H S hm0 rfl zr rfl (by rw [← (zr x rfl).2, e3]) y h
  · exact q1 y h
  · rw [q2 y h, e1]

end
end PairLine
