import Mathlib.Tactic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
namespace EMG.TightCharge.Pairing
def L (x : ℝ) := x * Real.log x
def H (a b : ℝ) := L a - L b - L (a-b)
def cost (x y : ℝ) := 6*Real.log 12 - L (y-x)/2 - L (12-y-x)/2 - L x
def excess (x y : ℝ) := 2*(H 12 y - H 2 x - cost x y)
end EMG.TightCharge.Pairing
