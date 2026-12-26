import HardCase.OneLarge
import SmallOrders.Mirror
import SmallOrders.Edge

/-! Reduction modulo the primes of degree one of a number field: a word that is not a scalar matrix is not 1
in `PGL(2, p)` for all but finitely many primes, and the image of `⟨ab, ac⟩` expands. -/

open Finset
open Classical

namespace SmallOrders

open Matrix MatrixGroups HardCase NoShort

variable {K : Type} [Field K] [NumberField K] {N₀ : ℕ}

/-- An element that is not 0 vanishes at finitely many primes. -/
lemma zeros_finite (hN₀ : 1 ≤ N₀) {z : SInt K N₀} (hz : z ≠ 0) :
    {e : Place (SInt K N₀) | e.1.Prime ∧ e.2 z = 0}.Finite := by
  obtain ⟨N, hN, M, hM, h⟩ := exists_height N₀ hN₀ {z}
  obtain ⟨z1, z2⟩ := h z (by simp)
  exact (prime_count (n := 1) hN₀ hN hM (z := z) (fun h0 => hz (Subtype.ext h0))
    ⟨by rwa [pow_one], fun τ => by simpa using z2 τ⟩).1

/-- There are finitely many primes of degree one over small prime numbers. -/
lemma small_finite (hN₀ : 1 ≤ N₀) (P : ℕ) : {e : Place (SInt K N₀) | e.1.Prime ∧ e.1 ≤ P}.Finite := by
  have h0 : ((P.factorial : ℕ) : SInt K N₀) ≠ 0 := by
    intro h
    have h1 := congrArg (SInt K N₀).subtype h
    rw [map_natCast, map_zero] at h1
    exact P.factorial_ne_zero (by exact_mod_cast h1)
  refine (zeros_finite hN₀ h0).subset ?_
  rintro e ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial h1.pos h2)

/-- a scalar matrix -/
def Sc {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : Prop := ∃ s : R, M = s • 1

lemma sc_iff {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Sc M ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 - M 1 1 = 0 := by
  constructor
  · rintro ⟨s, rfl⟩; simp
  · rintro ⟨h1, h2, h3⟩
    exact ⟨M 0 0, mat_ext (by simp) (by simp [h1]) (by simp [h2]) (by simp; linear_combination -h3)⟩

/-- A matrix that is not scalar is scalar modulo finitely many primes only. -/
lemma sc_finite (hN₀ : 1 ≤ N₀) {g : GL (Fin 2) (SInt K N₀)} (hg : ¬ Sc g.1) :
    {e : Place (SInt K N₀) | e.1.Prime ∧ Sc (rd e.2 g).1}.Finite := by
  have key : ∀ e : Place (SInt K N₀), Sc (rd e.2 g).1 → e.2 (g.1 0 1) = 0 ∧ e.2 (g.1 1 0) = 0 ∧
      e.2 (g.1 0 0 - g.1 1 1) = 0 := fun e he => by
    have := (sc_iff _).1 he
    simpa [rd_val] using this
  rw [sc_iff] at hg
  by_cases h1 : g.1 0 1 = 0
  · by_cases h2 : g.1 1 0 = 0
    · exact (zeros_finite hN₀ (fun h3 => hg ⟨h1, h2, h3⟩)).subset fun e he => ⟨he.1, (key e he.2).2.2⟩
    · exact (zeros_finite hN₀ h2).subset fun e he => ⟨he.1, (key e he.2).2.1⟩
  · exact (zeros_finite hN₀ h1).subset fun e he => ⟨he.1, (key e he.2).1⟩

variable {a b c : GL (Fin 2) (SInt K N₀)}

/-- **Short words modulo primes.** For all but finitely many primes, a word of length at most `n` that is 1
in `PGL(2, p)` is a scalar matrix already. -/
lemma words_finite (hN₀ : 1 ≤ N₀) (a b c : GL (Fin 2) (SInt K N₀)) (n : ℕ) :
    {e : Place (SInt K N₀) | e.1.Prime ∧ ∃ L : List (Fin 3), L.length ≤ n ∧ ¬ Sc (val a b c L).1 ∧
      Sc (rd e.2 (val a b c L)).1}.Finite := by
  have h1 : {L : List (Fin 3) | L.length ≤ n}.Finite := List.finite_length_le _ _
  refine (h1.biUnion (t := fun L => {e : Place (SInt K N₀) | e.1.Prime ∧ ¬ Sc (val a b c L).1 ∧
      Sc (rd e.2 (val a b c L)).1}) fun L _ => ?_).subset ?_
  · by_cases h : Sc (val a b c L).1
    · convert Set.finite_empty using 1
      ext e; simp [h]
    · exact (sc_finite hN₀ h).subset fun e he => ⟨he.1, he.2.2⟩
  · rintro e ⟨h2, L, h3, h4, h5⟩
    exact Set.mem_biUnion h3 ⟨h2, h4, h5⟩

/-- A word in the classes is the class of the word. -/
lemma val_cl {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] (ψ : R →+* ZMod p) (a b c : GL (Fin 2) R) (L : List (Fin 3)) :
    val (cl (rd ψ a)) (cl (rd ψ b)) (cl (rd ψ c)) L = 1 ↔ Sc (rd ψ (val a b c L)).1 := by
  rw [← val_map, ← val_map, cl_one_iff]; rfl

/-! ### Expansion -/

lemma wset_le {Q : Type*} [Group Q] {w C : Q} {H : Subgroup Q} (hw : w ∈ H) (hC : C ∈ H) :
    Subgroup.closure (wset w C : Set Q) ≤ H := by
  rw [Subgroup.closure_le]
  have hb : ∀ i, bl w C i ∈ H := by
    intro i
    fin_cases i
    · exact H.mul_mem hw (H.pow_mem hC _)
    · exact H.mul_mem (H.mul_mem (H.mul_mem hw hC) hw) (H.pow_mem hC _)
    · exact H.mul_mem (H.mul_mem (H.mul_mem hw (H.pow_mem hC _)) hw) (H.pow_mem hC _)
    · exact H.mul_mem (H.mul_mem (H.mul_mem hw (H.pow_mem hC _)) hw) hC
  intro x hx
  obtain ⟨⟨j, s⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  have := H.mul_mem (H.inv_mem (hb 0)) (hb j.succ)
  cases s
  · simpa using H.inv_mem this
  · simpa using this

variable {β γ : SInt K N₀}

lemma swap_mir {R : Type*} [CommRing R] {a b c : GL (Fin 2) R} {β γ : R} (h : Mir a b c β γ) :
    Mir b a c γ β :=
  ⟨h.tB, h.tA, h.tC, h.dB, h.dA, h.dC, (trace_mul_comm _ _).trans h.ab, h.ac, h.bc⟩

/-- The group `⟨ab, ac⟩` is Zariski dense if the mirrors of `a` and `c` are disjoint. -/
lemma dense_gset (h : Mir a b c β γ) (σ : K →+* ℝ) (hβ : 0 < σ β) (hγ : 2 < σ γ) :
    ZDense ((Complex.ofRealHom.comp σ).comp (SInt K N₀).subtype)
      (Subgroup.closure (gset h.w h.v : Set (SpecialLinearGroup (Fin 2) (SInt K N₀)))) := by
  have h' := swap_mir h
  have h1 := h'.dense ((Complex.ofRealHom.comp σ).comp (SInt K N₀).subtype)
    (β' := σ γ) (γ' := σ β) rfl rfl hγ hβ
  have kw : h.w ∈ Subgroup.closure (gset h.w h.v : Set (SpecialLinearGroup (Fin 2) (SInt K N₀))) :=
    Subgroup.subset_closure (by simp [gset])
  have kv : h.v ∈ Subgroup.closure (gset h.w h.v : Set (SpecialLinearGroup (Fin 2) (SInt K N₀))) :=
    Subgroup.subset_closure (by simp [gset])
  have e1 : h.w * h'.w = 1 := Subtype.ext (by
    change (a.1 * b.1) * (b.1 * a.1) = 1
    rw [mul_assoc, ← mul_assoc b.1, sq_one h.tB h.dB, one_mul, sq_one h.tA h.dA])
  have e2 : h.w * h'.v = h.v := Subtype.ext (by
    change (a.1 * b.1) * (b.1 * c.1) = a.1 * c.1
    rw [mul_assoc, ← mul_assoc b.1, sq_one h.tB h.dB, one_mul])
  have kw' : h'.w ∈ Subgroup.closure (gset h.w h.v : Set (SpecialLinearGroup (Fin 2) (SInt K N₀))) := by
    rw [eq_inv_of_mul_eq_one_right e1]; exact Subgroup.inv_mem _ kw
  have kv' : h'.v ∈ Subgroup.closure (gset h.w h.v : Set (SpecialLinearGroup (Fin 2) (SInt K N₀))) := by
    rw [eq_inv_mul_of_mul_eq e2]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ kw) kv
  exact fun P hP g => h1 P (fun x hx => hP x (wset_le kw' kv' hx)) g

/-- Expansion of the reductions, from the theorem of Salehi Golsefidy and Varjú. -/
lemma expand (hSV : SalehiVarju) (h : Mir a b c β γ) (σ : K →+* ℝ) (hβ : 0 < σ β) (hγ : 2 < σ γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (ψ : SInt K N₀ →+* ZMod p),
      P₀ ≤ p → CayExpands (gset (cl (rd ψ a) * cl (rd ψ b)) (cl (rd ψ a) * cl (rd ψ c))) ε := by
  obtain ⟨ε, hε, P₀, hexp⟩ := hSV K ((Complex.ofRealHom).comp σ) (SInt K N₀) 2 le_rfl (gset h.w h.v)
    gset_symm (dense_gset h σ hβ hγ)
  refine ⟨ε / (4 : ℕ), by positivity, P₀, ?_⟩
  intro p hp ψ hP
  have h1 := (hexp p hp.out hP ψ).quot (SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod p))
    (k := 4) (card_image_le.trans (gset_card _ _)) (by norm_num)
  convert h1 using 1
  have e2 : cl (rd ψ a) * cl (rd ψ b) =
      SpecialLinearGroup.toPGL (SpecialLinearGroup.map (n := Fin 2) ψ h.w) := by
    rw [← map_mul, ← map_mul]
    change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
    congr 1
    exact Units.ext rfl
  have e3 : cl (rd ψ a) * cl (rd ψ c) =
      SpecialLinearGroup.toPGL (SpecialLinearGroup.map (n := Fin 2) ψ h.v) := by
    rw [← map_mul, ← map_mul]
    change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
    congr 1
    exact Units.ext rfl
  rw [e2, e3, ← gset_map SpecialLinearGroup.toPGL, ← gset_map (SpecialLinearGroup.map (n := Fin 2) ψ)]
  congr!

end SmallOrders
