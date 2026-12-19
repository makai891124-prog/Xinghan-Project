import Mathlib

namespace Xinghan.Shape
set_option autoImplicit false
set_option maxHeartbeats 5000000

-- Gram matrix of the two uniform columns, with one optional exceptional row.
def check (B D K E : ℕ) : Bool := Id.run do
  let b : ℤ := B
  let d : ℤ := D
  let k : ℤ := K
  let e : ℤ := E
  let s := 12 - b - d - (if K == 0 then 0 else 1)
  if s < 0 then return true
  let A := s + 16*(b+d) + k*k
  let F := 36*b+9*d+e*e
  let G := 24*b+12*d+k*e
  let U := s+4*(b+d)+k
  let V := 6*b+3*d+e
  let det := A*F-G*G
  if det ≤ 0 then return false
  let x := G*V-F*U
  let y := G*U-A*V
  let J := 10*det+x*U+y*V
  if J < 0 then return true
  let masks := ((List.range (if E == 0 then 1 else 2)).product
    ((List.range (D+1)).product (List.range (B+1)))).filter fun t =>
      let u : ℤ := t.1
      let v : ℤ := t.2.1
      let w : ℤ := t.2.2
      let h := u+v+w
      let m := k*u+4*(v+w)
      let n := e*u+3*v+6*w
      let den := h*det-(F*m*m-2*G*m*n+A*n*n)
      let num := h*det+x*m+y*n
      decide (2 ≤ h ∧ num*num ≤ J*den)
  if !(masks.all fun t => t.2.1 != 0 && t.2.2 != 0) then return false
  if masks.isEmpty || (E != 0 && !(masks.any fun t => t.1 == 1)) then return true
  if !(masks.any fun t => t.1 == 0) then return true
  return (B == 1 && K == 0 && 3 ≤ D && D ≤ 5) ||
    (B == 2 && D ≤ 4) || (B == 3 && D ≤ 3)

def pass (b : ℕ) : Bool :=
  (List.range 13).all fun d =>
    [(0,0),(2,0),(2,1),(3,2),(3,3),(4,4),(4,5)].all fun t => check b d t.1 t.2

theorem one : pass 1 = true := by decide +kernel
theorem two : pass 2 = true := by decide +kernel
theorem three : pass 3 = true := by decide +kernel
theorem four : pass 4 = true := by decide +kernel

end Xinghan.Shape


