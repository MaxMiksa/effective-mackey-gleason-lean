import EffectiveMackeyGleason.FineCellsA
import EffectiveMackeyGleason.FineCellsB
import EffectiveMackeyGleason.FineCellsC
import EffectiveMackeyGleason.FineCellsD

namespace EffectiveMackeyGleason.FineGrid

theorem checked_rows (j : Nat) (hj : j < 1024) : Valid j :=
  join (join rows0to256 rows256to512) (join rows512to768 rows768to1024)
    j (Nat.zero_le _) hj

end EffectiveMackeyGleason.FineGrid
