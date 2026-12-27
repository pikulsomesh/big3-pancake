import Pgl2.FamilyFin

/-! The sums of the distances for `p = 43, 47, 59`, by evaluation in the kernel. -/

namespace Pgl2

/-- the squares modulo `43`, `47`, `59` -/
def mask43 : ℕ := 3678700564050
def mask47 : ℕ := 4626135339998
def mask59 : ℕ := 156326468341437114

lemma mask43_good : goodMask mask43 43 = true := by decide +kernel
lemma mask47_good : goodMask mask47 47 = true := by decide +kernel
lemma mask59_good : goodMask mask59 59 = true := by decide +kernel

lemma dist43 : distOk mask43 43 = true := by decide +kernel
lemma dist47 : distOk mask47 47 = true := by decide +kernel
lemma dist59 : distOk mask59 59 = true := by decide +kernel

end Pgl2
