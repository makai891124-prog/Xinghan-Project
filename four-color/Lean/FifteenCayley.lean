import FifteenCapacity

/-!
核对独立的整数坐标实现，避免把想要的符号规律写进八元数定义。
约定与 das-hypercomplex-matrix-agi 的 CayleyDicksonLadder.lean 一致。
这里检验固定基元的乘法，再由任意长度归纳把结果接到位编码。
-/

namespace Xinghan.Marked

structure Ladder (A : Type) where
  plus : A → A → A
  minus : A → A
  times : A → A → A
  bar : A → A

def intBase : Ladder Int := ⟨Int.add,Int.neg,Int.mul,id⟩

def twice {A : Type} (r : Ladder A) : Ladder (A × A) :=
  ⟨fun u v => (r.plus u.1 v.1,r.plus u.2 v.2),
   fun u => (r.minus u.1,r.minus u.2),
   fun u v => (r.plus (r.times u.1 v.1) (r.minus (r.times (r.bar v.2) u.2)),
               r.plus (r.times v.2 u.1) (r.times u.2 (r.bar v.1))),
   fun u => (r.bar u.1,r.minus u.2)⟩

abbrev Pair4 := (Int × Int) × (Int × Int)
abbrev Whole8 := Pair4 × Pair4
def oct : Ladder Whole8 := twice (twice (twice intBase))

def vector8 (x : Signed) : Whole8 :=
  let i := if x.2 then (-1 : Int) else 1
  let p := if x.1.lo then (0,i) else (i,0)
  let q := if x.1.mid then ((0,0),p) else (p,(0,0))
  let z : Pair4 := ((0,0),(0,0))
  if x.1.hi then (z,q) else (q,z)

theorem basis_coordinate (i : Trio) (w : Signed) :
    oct.times (vector8 (i,false)) (vector8 w) = vector8 (basisMul (i,false) w) := by
  rcases i with ⟨_|_,_|_,_|_⟩ <;> rcases w with ⟨⟨_|_,_|_,_|_⟩,_|_⟩ <;> rfl

def coordRun : List Trio → Whole8 → Whole8
  | [], w => w
  | i::s, w => coordRun s (oct.times (vector8 (i,false)) w)

theorem coord_action (s : List Trio) (v : Signed) :
    coordRun s (vector8 v) = vector8 (rephase (act (code7 s) (rephase v))) := by
  rw [← run_exact]
  induction s generalizing v with
  | nil => rfl
  | cons i s ih => rw [coordRun,basis_coordinate,ih,run7]

/-- The two CNOTs used in the hardware experiment, with least significant bit first. -/
def cn01 (v : Bool × Bool) := (v.1,v.1 ^^ v.2)
def cn10 (v : Bool × Bool) := (v.1 ^^ v.2,v.2)
def circuit (v : Bool × Bool) := cn10 (cn01 v)
def bitsPlus (v w : Bool × Bool) := (v.1 ^^ w.1,v.2 ^^ w.2)

theorem circuit_exp (q : Q) : circuit (bits q) = bits (Q.exp .a * q) := by
  rcases q with _|(_|_|_) <;> rfl

theorem circuit_three (v : Bool × Bool) : circuit (circuit (circuit v)) = v := by
  rcases v with ⟨_|_,_|_⟩ <;> rfl

theorem circuit_linear (v w : Bool × Bool) :
    circuit (bitsPlus v w) = bitsPlus (circuit v) (circuit w) := by
  rcases v with ⟨_|_,_|_⟩ <;> rcases w with ⟨_|_,_|_⟩ <;> rfl

theorem affine_control (v : Bool × Bool) :
    circuit (bitsPlus v (true,false)) = bitsPlus (circuit v) (false,true) := by
  rw [circuit_linear]; rfl

end Xinghan.Marked
