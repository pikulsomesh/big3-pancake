import EvenHalf.Sheet
import ReflEvenCore.Parity

/-! A Hamilton cycle of `G/⟨ζ⟩` whose preimage in `G` is not one cycle: for a prime `p` that divides the order
of `ζ` there is a function `f` with values modulo `p` that is constant on the cycles of the preimage and
satisfies `f (ζx) = f x + 1`. -/

namespace ReflOdd

open HardCase PathTheorem CoreLoop Finset
open OddOverlap (pull pull_valid pull_iff pull_ker pull_same reach_mul)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q}

/-- The numbering of the cycles modulo `p`. -/
lemma exists_sheet [Finite G] (I : Invs a b c) (Iq : Invs (π a) (π b) (π c)) {cq : Q → Q}
    (h0 : Valid (π a) (π b) (π c) cq) (h1 : ∀ q, (fac (π a) (π b) (π c) cq).Reachable 1 q) {ζ : G}
    (hk : π.ker = Subgroup.zpowers ζ)
    (hn : ¬ ∀ x, (fac a b c (pull π a b c cq)).Reachable 1 x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ orderOf ζ ∧ ∃ f : G → ZMod p,
      (∀ x y, (fac a b c (pull π a b c cq)).Reachable x y → f x = f y) ∧
      ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i := by
  set F := fac a b c (pull π a b c cq) with hF
  have tr : ∀ (i : ℤ) {x y}, F.Reachable x y → F.Reachable (ζ ^ i * x) (ζ ^ i * y) := fun i x y h =>
    reach_mul (pull_ker (by rw [← MonoidHom.mem_ker, hk]; exact Subgroup.zpow_mem_zpowers _ _)) h
  have ex : ∀ x, ∃ i : ℤ, F.Reachable (ζ ^ i) x := by
    intro x
    obtain ⟨κ, h2, h3⟩ := pull_same (x := 1) (y := x) Iq h0 I (by rw [map_one]; exact h1 _)
    rw [hk] at h2
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 h2
    exact ⟨i, by rwa [mul_one] at h3⟩
  -- the numbers `i` with `1` and `ζ^i` on one cycle
  let J : AddSubgroup ℤ :=
    { carrier := {i | F.Reachable 1 (ζ ^ i)}
      zero_mem' := by simp
      add_mem' := fun {i j} hi hj => by
        have h2 := tr i hj
        rw [mul_one, ← zpow_add] at h2
        exact SimpleGraph.Reachable.trans hi h2
      neg_mem' := fun {i} hi => by
        have h2 := tr (-i) hi
        rw [mul_one, ← zpow_add, neg_add_cancel, zpow_zero] at h2
        exact h2.symm }
  obtain ⟨d, hd⟩ : ∃ d : ℤ, J = AddSubgroup.zmultiples d := by
    obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic J).exists_zsmul_surjective
    exact ⟨d, AddSubgroup.ext fun x => ⟨fun hx => by
      obtain ⟨n, hn⟩ := hd ⟨x, hx⟩
      exact ⟨n, congrArg Subtype.val hn⟩, fun hx => by
      obtain ⟨n, rfl⟩ := hx
      exact J.zsmul_mem d.2 n⟩⟩
  have hJ : ∀ i : ℤ, F.Reachable 1 (ζ ^ i) ↔ d ∣ i := fun i => by
    change i ∈ J ↔ _
    rw [hd, Int.mem_zmultiples_iff]
  have hdo : d.natAbs ∣ orderOf ζ := by
    have h2 := (hJ (orderOf ζ)).1 (by rw [zpow_natCast, pow_orderOf_eq_one])
    simpa using Int.natAbs_dvd_natAbs.2 h2
  have hd1 : d.natAbs ≠ 1 := fun h => hn fun x => by
    obtain ⟨i, hi⟩ := ex x
    exact ((hJ i).2 ((Int.isUnit_iff_natAbs_eq.2 h).dvd)).trans hi
  have pp := Nat.minFac_prime hd1
  refine ⟨d.natAbs.minFac, pp, (Nat.minFac_dvd _).trans hdo, ?_⟩
  set p := d.natAbs.minFac
  have hpd : (p : ℤ) ∣ d := Int.natCast_dvd.2 (Nat.minFac_dvd _)
  have un : ∀ {i j : ℤ}, F.Reachable (ζ ^ i) (ζ ^ j) → (i : ZMod p) = j := by
    intro i j h
    have h2 := tr (-i) h
    rw [← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero] at h2
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub i j p).2 (hpd.trans ?_)
    have := (hJ _).1 h2
    rwa [neg_add_eq_sub] at this
  have val : ∀ {i : ℤ} {x}, F.Reachable (ζ ^ i) x → (((ex x).choose : ℤ) : ZMod p) = i := fun {i x} h =>
    un ((ex x).choose_spec.trans h.symm)
  refine ⟨fun x => (((ex x).choose : ℤ) : ZMod p), fun x y h => ?_, fun i x => ?_⟩
  · exact val ((ex y).choose_spec.trans h.symm)
  · have h2 := tr i (ex x).choose_spec
    rw [← zpow_add] at h2
    have h3 := val h2
    push_cast at h3 ⊢
    rw [h3, add_comm]

section
variable {p : ℕ}

/-- The difference of `f` along a right multiplication, as a function on the quotient. -/
noncomputable def dif (hπ : Function.Surjective π) (f : G → ZMod p) (t : G) (y : Q) : ZMod p :=
  f (Function.surjInv hπ y * t) - f (Function.surjInv hπ y)

variable (hπ : Function.Surjective π) {f : G → ZMod p} {ζ : G} (hk : π.ker = Subgroup.zpowers ζ)
  (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i)
include hk hf

lemma dif_eq (t x : G) : dif hπ f t (π x) = f (x * t) - f x := by
  have h1 : x * (Function.surjInv hπ (π x))⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hπ, mul_inv_cancel]
  rw [hk] at h1
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h1
  have hx : x = ζ ^ i * Function.surjInv hπ (π x) := by rw [hi, inv_mul_cancel_right]
  have e1 := hf i (Function.surjInv hπ (π x))
  have e2 := hf i (Function.surjInv hπ (π x) * t)
  rw [← mul_assoc, ← hx] at e2
  rw [← hx] at e1
  unfold dif
  rw [e1, e2]; ring

lemma dif_mul (s t : G) (y : Q) : dif hπ f (s * t) y = dif hπ f s y + dif hπ f t (y * π s) := by
  obtain ⟨x, rfl⟩ := hπ y
  rw [← map_mul, dif_eq hπ hk hf, dif_eq hπ hk hf, dif_eq hπ hk hf, mul_assoc]; ring

lemma dif_inv {s : G} (hs : s * s = 1) (y : Q) : dif hπ f s (y * π s) = - dif hπ f s y := by
  obtain ⟨x, rfl⟩ := hπ y
  rw [← map_mul, dif_eq hπ hk hf, dif_eq hπ hk hf, mul_assoc, hs, mul_one]; ring

lemma dif_sum (t x : G) (k : ℕ) :
    ∑ i ∈ range k, dif hπ f t (π x * π t ^ i) = f (x * t ^ k) - f x := by
  have h := sum_range_sub (fun i => f (x * t ^ i)) k
  simp only [pow_zero, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_pow, ← map_mul, dif_eq hπ hk hf, mul_assoc, ← pow_succ]

end

end ReflOdd
