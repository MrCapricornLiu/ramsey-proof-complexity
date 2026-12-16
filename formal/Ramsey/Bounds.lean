module
public import Ramsey.Sampling

@[expose] public section
noncomputable section
namespace Ramsey

/-- Uniform single-step rank loss rate at all levels up to r. -/
def gamma (r : ℕ) (L : ℝ) : ℝ := ((4:ℝ)^r * L * 3^r)⁻¹

/-- A (loose) upper bound for a single detection failure at level s.
N bounds the dimension of the full space of arrays. -/
def levelErr (r d : ℕ) (L N : ℝ) (s : ℕ) : ℝ :=
  (1 - gamma r L)^d * (2 * (d:ℝ) * 3^r * N)^s

/-- Union bound over all triples of color sets, pivot and low subset. -/
def totalErr (k r d : ℕ) (L N : ℝ) : ℝ :=
  (2:ℝ)^k * (k:ℝ) * 2^k * levelErr r d L N r

def cubeErr (b k : ℕ) : ℝ :=
  totalErr k (b/8) (2^(b-b/32)) (2^(b/4)) ((2^b)^k)

end Ramsey
