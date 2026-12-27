import PancakeBounds.BatchingProof
import PancakeBounds.Joining

/-!
# Lemma 3 of Qin, Sun and Wang

`Batching` (their Proposition 9) is proved in `BatchingProof.lean`, and `Joining.lean` derives `Joining`
from it. Together they give their Lemma 3 with nothing assumed. The theorem is theirs (arXiv 2612.29200).
-/

namespace Pancake.FT

theorem joining : Joining := batching_joining batching

end Pancake.FT
