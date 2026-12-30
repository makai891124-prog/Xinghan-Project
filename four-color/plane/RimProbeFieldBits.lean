import RimProbeFieldOrder

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin

/-- The coefficient of x is stored second, with x² = x + 1. -/
structure TwoBits where
  lo : Bool
  hi : Bool
deriving DecidableEq

namespace TwoBits

def naming : Hue ≃ TwoBits :=
  ⟨fun a => ⟨a.1,a.2⟩,fun v => (v.lo,v.hi),fun _ => rfl,fun _ => rfl⟩

instance : Fintype TwoBits := Fintype.ofEquiv _ naming

def plus (a b : TwoBits) : TwoBits :=
  ⟨a.lo ^^ b.lo, a.hi ^^ b.hi⟩

def times (a b : TwoBits) : TwoBits :=
  ⟨(a.lo && b.lo) ^^ (a.hi && b.hi),
    (a.lo && b.hi) ^^ (a.hi && b.lo) ^^ (a.hi && b.hi)⟩

instance : Add TwoBits := ⟨plus⟩
instance : Zero TwoBits := ⟨⟨false,false⟩⟩
instance : Neg TwoBits := ⟨id⟩
instance : Mul TwoBits := ⟨times⟩
instance : One TwoBits := ⟨⟨true,false⟩⟩

instance : CommRing TwoBits where
  nsmul := nsmulRec
  zsmul := zsmulRec nsmulRec
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide

instance : Nontrivial TwoBits := ⟨0,1,by decide⟩

instance : NoZeroDivisors TwoBits where
  eq_zero_or_eq_zero_of_mul_eq_zero := by decide

instance : IsDomain TwoBits := NoZeroDivisors.to_isDomain TwoBits

end TwoBits
end Frontier

end Xinghan.Plane
