import FifteenDASDist

/-
https://github.com/makai891124-prog/das-distinction-foundations/blob/83dc66f68072ac3293dd6c72ab621de7d8373044/lean/DistinctionCore.lean
Extracted lines 31-75. Namespace and module wrapper only.

MIT License

Copyright (c) 2026 Ma Kai

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace DASFoundations.Dist

/-- The unique non-trivial involutive flip on a single distinction. -/
def flip : Dist → Dist
  | .lo => .hi
  | .hi => .lo

/-- Binary XOR group law on `Dist` (`ℤ₂`), derived solely from `flip`. -/
def xor : Dist → Dist → Dist
  | .lo, b => b
  | .hi, b => flip b

/-- Canonical integer occupancy indicator (`lo ↦ 0`, `hi ↦ 1`). -/
def toNat : Dist → Nat
  | .lo => 0
  | .hi => 1

/-- Canonical bipolar spin character (`lo ↦ +1`, `hi ↦ -1`). -/
def toSign : Dist → Int
  | .lo => 1
  | .hi => -1

theorem flip_involutive (b : Dist) : flip (flip b) = b := by
  cases b <;> rfl

theorem flip_ne_self (b : Dist) : flip b ≠ b := by
  cases b <;> intro h <;> cases h

theorem xor_lo_left (b : Dist) : xor .lo b = b := rfl

theorem xor_lo_right (b : Dist) : xor b .lo = b := by
  cases b <;> rfl

theorem xor_self (b : Dist) : xor b b = .lo := by
  cases b <;> rfl

theorem xor_comm (a b : Dist) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_assoc (a b c : Dist) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem toSign_xor (a b : Dist) : toSign (xor a b) = toSign a * toSign b := by
  cases a <;> cases b <;> rfl

theorem toSign_sq (b : Dist) : toSign b * toSign b = 1 := by
  cases b <;> rfl

end DASFoundations.Dist
