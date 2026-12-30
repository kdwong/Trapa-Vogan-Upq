import ClassicalFPP.RationalFirstLevel
import Mathlib.Data.Finset.Card

/-! Numerical notation for the statements of Theorems 3.1 and 3.2.
The block conventions are those of Wong, Definitions 4.1, 4.2, 4.7 and 5.1
(arXiv:2210.08684). Contents are ordered increasingly. -/

noncomputable section

namespace ClassicalFPP

/-- The two rows of a compact highest weight for U(p) × U(q). -/
structure UnitaryWeight (p q : ℕ) where
  top : Fin p → ℝ
  bottom : Fin q → ℝ

namespace UnitaryWeight

def IsDominantIntegral {p q : ℕ} (μ : UnitaryWeight p q) : Prop :=
  Antitone μ.top ∧ Antitone μ.bottom ∧
    (∀ i, ∃ a : ℤ, μ.top i = a) ∧ (∀ j, ∃ a : ℤ, μ.bottom j = a)

/-- Squared norm of μ + 2ρ_c for the standard compact positive roots. -/
def cost {p q : ℕ} (μ : UnitaryWeight p q) : ℝ :=
  (∑ i : Fin p, (μ.top i + (p : ℝ) - 1 - 2 * (i : ℕ)) ^ 2) +
    ∑ j : Fin q, (μ.bottom j + (q : ℝ) - 1 - 2 * (j : ℕ)) ^ 2

end UnitaryWeight

inductive UnitaryDirection
  | plus
  | minus
  deriving DecidableEq

/-- Addition of e_i − f_j, or its negative. -/
def UnitaryWeight.shift {p q : ℕ} (μ : UnitaryWeight p q)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q) : UnitaryWeight p q :=
  let s : ℝ := if ε = .plus then 1 else -1
  ⟨fun k ↦ μ.top k + if k = i then s else 0,
   fun k ↦ μ.bottom k - if k = j then s else 0⟩

/-- A raised coordinate is strictly below every preceding coordinate. -/
def UnitaryWeight.RaiseStrict {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : Prop :=
  ∀ k, k < i → a i < a k

/-- A lowered coordinate is strictly above every following coordinate. -/
def UnitaryWeight.LowerStrict {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : Prop :=
  ∀ k, i < k → a k < a i

def UnitaryWeight.DirectionalStrict {p q : ℕ} (μ : UnitaryWeight p q)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q) : Prop :=
  match ε with
  | .plus => RaiseStrict μ.top i ∧ LowerStrict μ.bottom j
  | .minus => LowerStrict μ.top i ∧ RaiseStrict μ.bottom j

inductive UnitaryBlockShape
  | rectangle
  | parallelogramPlus
  | parallelogramMinus
  | trapezoid
  deriving DecidableEq

/-- A block with its half-integral content and nonnegative paired exponents.
The inequalities on the exponents are imposed by `IsValid`. -/
structure UnitaryBlock where
  topSize : ℕ
  bottomSize : ℕ
  twiceContent : ℤ
  shape : UnitaryBlockShape
  exponent : Fin (min topSize bottomSize) → ℝ

namespace UnitaryBlock

def content (b : UnitaryBlock) : ℝ := (b.twiceContent : ℝ) / 2

def IsParallelogram (b : UnitaryBlock) : Prop :=
  b.shape = .parallelogramPlus ∨ b.shape = .parallelogramMinus

def IsValid (b : UnitaryBlock) : Prop :=
  0 < b.topSize + b.bottomSize ∧
    (match b.shape with
     | .rectangle | .parallelogramPlus | .parallelogramMinus =>
         b.topSize = b.bottomSize
     | .trapezoid => b.topSize + 1 = b.bottomSize ∨ b.bottomSize + 1 = b.topSize) ∧
    Antitone b.exponent ∧ ∀ i, 0 ≤ b.exponent i

def orientationOffset (b : UnitaryBlock) : ℝ :=
  match b.shape with
  | .parallelogramPlus => 1 / 2
  | .parallelogramMinus => -(1 / 2)
  | _ => 0

def reversed (b : UnitaryBlock) : UnitaryBlock :=
  { b with shape := match b.shape with
    | .parallelogramPlus => .parallelogramMinus
    | .parallelogramMinus => .parallelogramPlus
    | s => s }

end UnitaryBlock

/-- A finite ordered block datum, with the compact row coordinates assigned
to their blocks. The validity conditions are stated separately. -/
structure UnitaryBlockDatum (p q : ℕ) where
  length : ℕ
  block : Fin length → UnitaryBlock
  topBlock : Fin p → Fin length
  bottomBlock : Fin q → Fin length

namespace UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- Half the sum of all off-block roots, on a coordinate of the block. -/
def rhoRadical (k : Fin d.length) : ℝ :=
  (∑ j : Fin d.length, if j < k then
      ((d.block j).topSize + (d.block j).bottomSize : ℝ) else 0) / 2 -
    (∑ j : Fin d.length, if k < j then
      ((d.block j).topSize + (d.block j).bottomSize : ℝ) else 0) / 2

/-- The two coordinates of 2ρ(u ∩ p), constant on each block row. -/
def noncompactShift (topRow : Bool) (k : Fin d.length) : ℝ :=
  let size := fun j ↦ if topRow then (d.block j).bottomSize else (d.block j).topSize
  (∑ j : Fin d.length, if j < k then (size j : ℝ) else 0) -
    ∑ j : Fin d.length, if k < j then (size j : ℝ) else 0

/-- The lowest weight prescribed by the block datum:
subtract ρ(u), make the parallelogram adjustment, and add 2ρ(u ∩ p).
This is Wong, Proposition 4.5. -/
def lowestWeight : UnitaryWeight p q :=
  ⟨fun i ↦ let k := d.topBlock i
     (d.block k).content - d.rhoRadical k + (d.block k).orientationOffset +
       d.noncompactShift true k,
   fun j ↦ let k := d.bottomBlock j
     (d.block k).content - d.rhoRadical k - (d.block k).orientationOffset +
       d.noncompactShift false k⟩

def IsValid : Prop :=
  (∀ k, (d.block k).IsValid) ∧ StrictMono (fun k ↦ (d.block k).content) ∧
    (∀ k, (Finset.univ.filter fun i ↦ d.topBlock i = k).card = (d.block k).topSize) ∧
    (∀ k, (Finset.univ.filter fun j ↦ d.bottomBlock j = k).card = (d.block k).bottomSize) ∧
    Antitone d.topBlock ∧ Antitone d.bottomBlock ∧ d.lowestWeight.IsDominantIntegral

def IsFundamental : Prop :=
  0 < d.length ∧ ∀ i j : Fin d.length, (i : ℕ) + 1 = (j : ℕ) →
    (d.block j).content - (d.block i).content ≤ 1

/-- The signed infinitesimal-character coordinates, including an unmatched
central coordinate in every trapezoidal block. -/
def spectrum : Set ℝ :=
  {x | ∃ k : Fin d.length,
    (∃ i, x = (d.block k).content + (d.block k).exponent i ∨
          x = (d.block k).content - (d.block k).exponent i) ∨
    ((d.block k).topSize ≠ (d.block k).bottomSize ∧ x = (d.block k).content)}

def HasGap (ℓ h : ℝ) : Prop :=
  1 < h - ℓ ∧ ℓ ∈ d.spectrum ∧ h ∈ d.spectrum ∧
    ∀ x ∈ d.spectrum, x ≤ ℓ ∨ h ≤ x

/-- A gap of the ambient spectrum need not have either endpoint in the
spectrum of a particular block or subchain. -/
def AvoidsGap (ℓ h : ℝ) : Prop :=
  1 < h - ℓ ∧ ∀ x ∈ d.spectrum, x ≤ ℓ ∨ h ≤ x

def Reaches (k : Fin d.length) (h : ℝ) : Prop :=
  ∃ i, h ≤ (d.block k).content + (d.block k).exponent i

/-- Reversal changes the orientation, with all exponents and other blocks fixed. -/
def reversed (k : Fin d.length) : UnitaryBlockDatum p q :=
  { d with block := fun j ↦ if j = k then (d.block j).reversed else d.block j }

/-- A semi-spherical interval has one constant compact row. -/
def IsSemisphericalOn (a b : Fin d.length) (ε : UnitaryDirection) : Prop :=
  a ≤ b ∧ match ε with
  | .plus => ∀ i i', a ≤ d.topBlock i → d.topBlock i ≤ b →
      a ≤ d.topBlock i' → d.topBlock i' ≤ b →
        d.lowestWeight.top i = d.lowestWeight.top i'
  | .minus => ∀ j j', a ≤ d.bottomBlock j → d.bottomBlock j ≤ b →
      a ≤ d.bottomBlock j' → d.bottomBlock j' ≤ b →
        d.lowestWeight.bottom j = d.lowestWeight.bottom j'

/-- The endpoints of the displayed directional type on a semi-spherical chain. -/
def IsChainDirection (a b : Fin d.length) (ε : UnitaryDirection)
    (i : Fin p) (j : Fin q) : Prop :=
  match ε with
  | .plus => d.topBlock i = b ∧ d.bottomBlock j = a
  | .minus => d.topBlock i = a ∧ d.bottomBlock j = b

/-- The two strict alternatives for the inward parallelogram witness. -/
def ParallelogramExponents (k : Fin d.length) : Prop :=
  (∀ i, 1 / 2 < (d.block k).exponent i) ∨
    ∃ H : Finset (Fin (min (d.block k).topSize (d.block k).bottomSize)),
      H.Nonempty ∧ (∀ i ∈ H, 1 < (d.block k).exponent i) ∧
        ∀ i ∈ H, ∀ j ∉ H, 1 < (d.block k).exponent i - (d.block k).exponent j

end UnitaryBlockDatum
end ClassicalFPP
