module
public import Ramsey.Sampling

@[expose] public section
noncomputable section
namespace Ramsey

/-- Two fair bits per unordered pair. Their XOR is the edge bit. -/
abbrev BitsGraph (V : Type) := V → V → Bool

variable {V ι X : Type}

def edge (g : BitsGraph V) (u v : V) : Bool := xor (g u v) (g v u)

def restrictRows (p : ι → X → V) (g : BitsGraph V) : Sample ι X Unit :=
  fun i x => ((), fun j y => g (p i x) (p j y))

def alwaysOn (ι : Type) : ι → Unit → Prop := fun _ _ => True

/-- A monochromatic tuple is required to have distinct entries. -/
def MonoTuple (g : BitsGraph V) (x : ι → V) (y : Bool) : Prop :=
  Function.Injective x ∧ ∀ i j, i ≠ j → edge g (x i) (x j) = y

def RamseyBad (ι : Type) (g : BitsGraph V) : Prop :=
  ∃ (x : ι → V) (y : Bool), MonoTuple g x y

end Ramsey
